#!/usr/bin/env python3
"""Build the working manuscript with XeLaTeX; standard-library only.

Requires a local TeX installation and the fonts/packages used in manuscript.tex.
No packages are downloaded. An unformatted but installed TeX tree can be used
by generating a local format in .build. Build products stay in that directory.
"""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys


ROOT = Path(__file__).resolve().parent
BUILD = ROOT / ".build"


def located_file(name: str, env: dict[str, str]) -> str:
    probe = subprocess.run(
        ["kpsewhich", name], env=env, text=True, capture_output=True, check=False
    )
    return probe.stdout.strip()


def run_logged(command: list[str], log: Path, cwd: Path, env: dict[str, str]) -> None:
    with log.open("w") as output:
        result = subprocess.run(
            command, cwd=cwd, env=env, stdout=output, stderr=subprocess.STDOUT,
            check=False,
        )
    if result.returncode:
        tail = "\n".join(log.read_text(errors="replace").splitlines()[-40:])
        raise RuntimeError(f"Build failed ({result.returncode}); log: {log}\n{tail}")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, default=ROOT / "manuscript.pdf")
    args = parser.parse_args()
    for executable in ("xetex", "kpsewhich"):
        if shutil.which(executable) is None:
            raise RuntimeError(f"Required local executable is missing: {executable}")
    BUILD.mkdir(exist_ok=True)
    env = os.environ.copy()
    if not located_file("scrartcl.cls", env):
        candidates = [
            "/etc/texmf", "/var/lib/texmf", "/usr/share/texmf",
            "/usr/share/texlive/texmf-dist",
        ]
        available = [entry for entry in candidates if Path(entry).is_dir()]
        if available:
            env["TEXMF"] = "{" + ",".join(available) + "}"
    if not located_file("scrartcl.cls", env):
        raise RuntimeError("The installed TeX tree does not provide scrartcl.cls.")

    system_format = located_file("xelatex.fmt", env)
    local_format = BUILD / "xelatex.fmt"
    if system_format:
        fmt = system_format
    else:
        if not local_format.is_file():
            run_logged(
                [
                    "xetex", "-ini", "-etex", "-jobname=xelatex",
                    "-progname=xelatex", "-interaction=nonstopmode",
                    "-halt-on-error", "xelatex.ini",
                ],
                BUILD / "format-build.txt", BUILD, env,
            )
        fmt = str(local_format)

    command = [
        "xetex", f"-fmt={fmt}", "-progname=xelatex",
        "-interaction=nonstopmode", "-halt-on-error",
        f"-output-directory={BUILD}", "manuscript.tex",
    ]
    for pass_number in range(1, 5):
        run_logged(command, BUILD / f"build-{pass_number}.txt", ROOT, env)
        log = (BUILD / "manuscript.log").read_text(errors="replace")
        rerun_needed = any(marker in log for marker in (
            "Rerun to get", "Label(s) may have changed", "Rerun LaTeX",
            "Table widths have changed",
        ))
        if pass_number >= 2 and not rerun_needed:
            break
    else:
        raise RuntimeError("Cross-references did not settle after four passes.")
    faults = [line for line in log.splitlines() if any(
        marker in line for marker in (
            "Overfull ", "Missing character:", "undefined references",
            "multiply defined", "Undefined control sequence",
        )
    )]
    if faults:
        raise RuntimeError("PDF needs layout/reference correction:\n" + "\n".join(faults))
    output = args.output.resolve()
    output.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(BUILD / "manuscript.pdf", output)
    print(f"Built {output}")
    print(f"Compiler passes in this build: {pass_number}")
    print("No overfull boxes, missing characters, or unresolved references in final log.")
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except (RuntimeError, OSError) as exc:
        print(str(exc), file=sys.stderr)
        raise SystemExit(1)
