#!/usr/bin/env python3
"""Reproduce all eight exact result families from the published inputs."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
CASES = (
    ("v02", "manuscript_v02/checks/verify_bounded_examples.py", "manuscript_v02/checks/computation_contract.json", "manuscript_v02/evidence/results.json", "manuscript_v02/evidence"),
    ("v03", "manuscript_v03/checks/verify_continuation.py", "manuscript_v03/checks/continuation_contract.json", "manuscript_v03/evidence/continuation_results.json", "manuscript_v03/evidence"),
    ("v04", "manuscript_v04/checks/verify_integrated.py", "manuscript_v04/checks/integrated_contract.json", "manuscript_v04/evidence/integrated_results.json", None),
    ("v05", "manuscript_v05/checks/verify_uncertainty.py", "manuscript_v05/checks/uncertainty_contract.json", "manuscript_v05/evidence/run_01/uncertainty_results.json", None),
    ("v06", "manuscript_v06/checks/verify_sequential.py", "manuscript_v06/checks/sequential_contract.json", "manuscript_v06/evidence/run_01/sequential_results.json", None),
    ("agency", "manuscript_v10/checks/agency_verify.py", "manuscript_v10/checks/agency_contract.json", "manuscript_v10/evidence/agency_run_02/agency_results.json", None),
    ("reproduction", "manuscript_v10/checks/reproduction_time_verify.py", "manuscript_v10/checks/reproduction_time_contract.json", "manuscript_v10/evidence/reproduction_time_run_02/results.json", None),
    ("adversarial", "manuscript_v10/checks/adversarial_verify.py", "manuscript_v10/checks/adversarial_contract.json", "manuscript_v10/evidence/adversarial_run_01/adversarial_results.json", None),
)
EXTRA = (
    "source_v01/HANDOFF.md",
    "source_v01/SHA256SUMS.txt",
    "source_v01/machine_labor_four_slot_verifier.py",
    "manuscript_v02/checks/machine_labor_four_slot_verifier.py",
)


NOTES = {
    "v04": ("TARGET.md", "BASE_CHECKPOINT.json", "CONVENTION_REVISIONS.md"),
    "v05": ("TARGET.md", "BASE_CHECKPOINT.json"),
    "v06": ("TARGET.md", "BASE_CHECKPOINT.json"),
}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True, help="new run directory")
    args = parser.parse_args()
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=False)
    env = dict(os.environ, PYTHONUTF8="1", PYTHONDONTWRITEBYTECODE="1")
    failed = False
    for name, script, contract, expected, fixed in CASES:
        case = output / name
        work = case / "work"
        work.mkdir(parents=True)
        inputs = [script, contract]
        inputs.extend(f"manuscript_{name}/notes/{note}" for note in NOTES.get(name, ()))
        if name == "v02":
            inputs.extend(EXTRA)
        if name == "v03":
            inputs.extend(EXTRA[:3])
        for rel in inputs:
            target = work / rel
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / rel, target)
        before = {rel: digest(work / rel) for rel in inputs}
        result_dir = fixed or "fresh"
        command = ["-X", "utf8", "-B", script]
        if fixed is None:
            command.extend(["--output", result_dir])
        timeout = 30 if name in ("v02", "v03") else 60
        start = time.monotonic()
        try:
            with (case / "stdout.txt").open("wb") as stdout, (case / "stderr.txt").open("wb") as stderr:
                proc = subprocess.run([sys.executable, *command], cwd=work, env=env, stdout=stdout, stderr=stderr, timeout=timeout)
            status = "finished"
            returncode = proc.returncode
        except subprocess.TimeoutExpired:
            status = "timeout"
            returncode = None
        actual = work / result_dir / Path(expected).name
        identical = False
        if status == "finished" and returncode == 0 and actual.is_file():
            identical = json.loads(actual.read_bytes()) == json.loads((ROOT / expected).read_bytes())
        after = {rel: digest(work / rel) for rel in inputs}
        passed = identical and before == after
        failed |= not passed
        receipt = {
            "case": name,
            "status": "passed" if passed else "failed",
            "execution": status,
            "returncode": returncode,
            "python": platform.python_version(),
            "platform": platform.system() + " " + platform.machine(),
            "argv": ["python", *command],
            "wall_seconds": round(time.monotonic() - start, 3),
            "wall_limit_seconds": timeout,
            "inputs_before": before,
            "inputs_after": after,
            "baseline": expected,
            "baseline_sha256": digest(ROOT / expected),
            "result_sha256": digest(actual) if actual.is_file() else None,
            "logs_sha256": {log: digest(case / log) for log in ("stdout.txt", "stderr.txt")},
            "json_equal": identical,
        }
        (case / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
        print(f"{name}: {receipt['status']}", flush=True)
    return int(failed)


if __name__ == "__main__":
    raise SystemExit(main())
