#!/usr/bin/env python3
"""Verify every file listed in the release's SHA-256 manifest."""
import hashlib
from pathlib import Path, PurePosixPath

ROOT = Path(__file__).resolve().parents[1]
manifest = ROOT / "SHA256SUMS.txt"
seen = set()
for row in manifest.read_text(encoding="utf-8").splitlines():
    digest, name = row.split("  ", 1)
    path = PurePosixPath(name)
    if path.is_absolute() or ".." in path.parts or ":" in name or name in seen:
        raise SystemExit(f"Invalid checksum entry: {name}")
    file = ROOT.joinpath(*path.parts)
    if not file.is_file() or file.is_symlink() or hashlib.sha256(file.read_bytes()).hexdigest() != digest:
        raise SystemExit(f"Checksum mismatch: {name}")
    seen.add(name)
if not seen:
    raise SystemExit("Empty checksum manifest")
print(f"Verified {len(seen)} release files.")
