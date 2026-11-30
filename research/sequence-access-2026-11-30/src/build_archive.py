"""Reproduce a literal Stage22 formula-reader projection. Author: Komorebi P.

Python 3.10+ standard library only. The source is opened mode=ro/query_only.
This is a delivery projection, not a new formula census or proof computation.
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
import io
import json
from pathlib import Path
import sqlite3
import time

SCHEMA = "sequence-archived-formulas-v2"
EXPECTED_DATABASE_SHA256 = "90a2d5253b0a4e7992675b3959fc1c7c7a4e8bec4f995facd94cb0487859a532"
EXPECTED_DATABASE_BYTES = 255770624
EXPECTED_SEQUENCES = 401918
EXPECTED_LABELS = 193545
EXPECTED_FORMULAS = 547653
SOURCE_PATH = "workspaces/Komorebi_Stage22_Recovered/research/sequence-proof-stage22/data/oeis_formula_catalogue.sqlite"
RECEIPT_PATH = "recovery/STAGE22_RECOVERY_VERIFIED.json"
NON_CLAIM = (
    "Archived %F lines, with selected bylines withheld, including other attribution and continuation lines; "
    "not a count of distinct mathematical formulas, executable expressions, or proofs. "
    "parse_status records parsing only. Notation masks are overlapping lexical tags. "
    "No OEIS source identity or infinite identity is independently established by this projection."
)



# Keep the dated formula and source credit link. Withhold selected personal bylines.
_WITHHELD = {'32:263': 'c008ebc9d7b83705f5e56daebfbc0fd3128a17dda472b55418ba658627edafde', '45:657': 'b1824a11c7be02d7cc3bb7a83fca7a2495cd8780da8180d79f93d71a6c3ab194', '73:153': '7d037b9a6ae33b600b42b668f717b02794a6002ff6ae31ad1277c655a6d76290', '78:101': '7c86c8a3d88a0c4eec698477aee34e89f1cd6bb9b5b719e668a1ba730a0ed3c8', '931:191': 'b860f7c1536689e38e40b66011d8b5347ac174cb04908aa14b347e6445fe8378', '1045:384': 'cecf5599c7068e35e3933394ca5af0e8de3586ea07a211184fd9b99d9ffe88e6', '1076:101': '721b33ad33dbfd91b2fbd8906db60e6e3fac7fa44ba84b5976b5e3e9150f4a43', '1077:56': 'f33260e8eb570f28bb0e25a04eda82503fd61b0bdb10a4bead1052bc5388d5af', '1333:219': '7592589d994ca6cf9d4ce66d136c10e8f83bbd5fa12e74e2c02ffba57c2aaa7c', '1591:59': '29610ded3ceb2c13163d962afaa88a4d862999fd4715debb5bb5e82b906708b7', '14551:106': '9db8d96a1bd3e564984ec551a93dc038312761b00c07375a503591c981632eca', '34943:44': '160646d0e3411cf099cf006ac7bf1ffd922e560ac721a273f423671aebd5d393', '163865:13': '9d70251250643100046caaf1f5f5ab6692e0cf3737c8fe928770ee20f0a3df37'}
def publish_line(identifier,line,body):
    import hashlib, re
    pin=_WITHHELD.get(str(identifier)+":"+str(line))
    if pin is None:return body
    if hashlib.sha256(body.encode()).hexdigest()!=pin:raise ValueError("Source line changed")
    text,count=re.subn(r"_[^_]+_, (?=[A-Z][a-z]{2} [0-9]{2} [0-9]{4})","_author withheld_, ",body,count=1)
    if count!=1:raise ValueError("Unrecognized attribution")
    return text

def canonical(value):
    return (json.dumps(value, ensure_ascii=False, separators=(",", ":")) + "\n").encode("utf-8")


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def packed(raw):
    # GzipFile fixes the OS header as well as mtime across supported Python versions.
    buffer = io.BytesIO()
    with gzip.GzipFile(fileobj=buffer, mode="wb", filename="", mtime=0, compresslevel=9) as stream:
        stream.write(raw)
    return buffer.getvalue()


def build(root=None, output=None, max_seconds=120):
    root = Path(root or Path(__file__).resolve().parents[3]).resolve()
    output = Path(output or Path(__file__).resolve().parents[1] / "data/archive-v2").resolve()
    if not isinstance(max_seconds, (int, float)) or isinstance(max_seconds, bool) or not 1 <= max_seconds <= 600:
        raise ValueError("max_seconds must be between 1 and 600")
    started = time.monotonic()

    def budget():
        if time.monotonic() - started > max_seconds:
            raise TimeoutError("Literal formula projection reached its declared wall-time cap")

    receipt = json.loads((root / RECEIPT_PATH).read_bytes())
    if receipt.get("status") != "PASS" or receipt.get("source_database_sha256") != EXPECTED_DATABASE_SHA256:
        raise ValueError("The exact verified Stage22 recovery receipt is required")
    source = root / SOURCE_PATH
    if source.stat().st_size != EXPECTED_DATABASE_BYTES:
        raise ValueError("Recovered source database size changed")
    hasher = hashlib.sha256()
    with source.open("rb") as stream:
        for raw in iter(lambda: stream.read(1 << 20), b""):
            budget()
            hasher.update(raw)
    if hasher.hexdigest() != EXPECTED_DATABASE_SHA256:
        raise ValueError("Recovered source database SHA256 changed")

    output.mkdir(parents=True, exist_ok=True)
    if any(output.iterdir()):
        raise ValueError("Use a fresh output directory; existing delivery bytes are never overwritten")
    database = sqlite3.connect(source.resolve().as_uri() + "?mode=ro", uri=True)
    database.execute("PRAGMA query_only=ON")
    database.set_progress_handler(lambda: int(time.monotonic() - started > max_seconds), 100000)
    shards = []
    labels = formulas = 0
    provenance_hash = hashlib.sha256()
    provenance_bytes = 0
    provenance_path = output / "provenance.jsonl.gz"
    try:
        counts = dict(database.execute("SELECT key,value FROM metadata"))
        origin = json.loads(counts["provenance"])
        expected = origin["counts"]
        if (expected["records"], expected["formula_records"], expected["formula_lines"]) != (
            EXPECTED_SEQUENCES, EXPECTED_LABELS, EXPECTED_FORMULAS
        ):
            raise ValueError("Pinned source metadata count contract changed")
        notation = [dict(zip(("bit", "name", "pattern", "line_count", "sequence_count"), row))
                    for row in database.execute("SELECT bit,name,pattern,line_count,sequence_count FROM notation ORDER BY bit")]
        rows = database.execute(
            "SELECT f.id,f.line,f.body,f.notation_mask,s.name,s.offset_first,s.offset_second,"
            "s.parse_status,s.sha256,s.git_blob,s.formula_count "
            "FROM formula AS f JOIN sequence AS s ON s.id=f.id ORDER BY f.id,f.line"
        )
        current_bucket = None
        records = []
        current = None
        prior = (-1, -1)

        def flush():
            if not records:
                return
            value = dict(schema=SCHEMA, record_id=f"SOURCE-ACCESS-01:literal-formulas:{current_bucket:02d}:v2",
                         source_database_sha256=EXPECTED_DATABASE_SHA256, bucket=current_bucket, records=records)
            raw = canonical(value)
            compressed = packed(raw)
            name = f"{current_bucket:02d}.json.gz"
            (output / name).write_bytes(compressed)
            shards.append(dict(path=name, bucket=current_bucket, first_id=records[0]["id"],
                               last_id=records[-1]["id"], labels=len(records),
                               formula_lines=sum(len(r["formulas"]) for r in records),
                               bytes=len(raw), sha256=digest(raw), gzip_bytes=len(compressed),
                               gzip_sha256=digest(compressed)))

        with provenance_path.open("wb") as fd:
            with gzip.GzipFile(fileobj=fd, mode="wb", filename="", mtime=0, compresslevel=9) as provenance:
                for row in rows:
                    rid, line, body, mask, name, offset_first, offset_second, status, sha, blob, count = row
                    if (rid, line) <= prior or not isinstance(body, str):
                        raise ValueError("Source formula key order/type changed")
                    prior = (rid, line)
                    if current is None or current["id"] != rid:
                        if current is not None and len(current["formulas"]) != current.pop("_expected_count"):
                            raise ValueError("Per-label formula count disagrees with source metadata")
                        bucket = rid // 10000
                        if current_bucket is not None and bucket != current_bucket:
                            flush()
                            records = []
                        current_bucket = bucket
                        # SQLite INTEGER may exceed JavaScript's exact Number range.
                        # Preserve both offsets uniformly as signed decimal text/null.
                        current = dict(id=rid, name=name,
                                       offset_first=None if offset_first is None else str(offset_first),
                                       offset_second=None if offset_second is None else str(offset_second),
                                       parse_status=status, formulas=[], _expected_count=count)
                        records.append(current)
                        item = canonical(dict(id=rid, source_sha256=sha, git_blob=blob))
                        provenance.write(item)
                        provenance_hash.update(item)
                        provenance_bytes += len(item)
                        labels += 1
                        if labels > EXPECTED_LABELS:
                            raise ValueError("Formula-bearing label cap exceeded")
                    current["formulas"].append(dict(line=line, body=publish_line(rid,line,body), notation_mask=mask))
                    formulas += 1
                    if formulas > EXPECTED_FORMULAS:
                        raise ValueError("Literal formula row cap exceeded")
                    if formulas % 4096 == 0:
                        budget()
                if current is not None and len(current["formulas"]) != current.pop("_expected_count"):
                    raise ValueError("Final per-label formula count disagrees with source metadata")
                flush()
        if (labels, formulas) != (EXPECTED_LABELS, EXPECTED_FORMULAS):
            raise ValueError("Exact pinned projection counts did not match")
        if sum(r["labels"] for r in shards) != labels or sum(r["formula_lines"] for r in shards) != formulas:
            raise ValueError("Shard partition lost source rows")
        budget()
        provenance_raw = provenance_path.read_bytes()
        manifest = dict(
            schema=SCHEMA, record_id="SOURCE-ACCESS-01:literal-formula-corpus:v2", author="Komorebi P.",
            source_identity="CONDITIONAL", non_claim=NON_CLAIM,
            source_database=dict(path=SOURCE_PATH, bytes=EXPECTED_DATABASE_BYTES, sha256=EXPECTED_DATABASE_SHA256,
                                 recovery_receipt=RECEIPT_PATH, recovery_receipt_sha256=digest((root / RECEIPT_PATH).read_bytes())),
            upstream_provenance=origin,
            sequence_population=EXPECTED_SEQUENCES, formula_bearing_labels=labels, formula_lines=formulas,
            bucket_width=10000, records_order="Ascending integer sequence.id, then archived physical formula.line",
            reader_fields=["id", "name", "offset_first", "offset_second", "parse_status", "formulas"],
            offset_encoding="Exact canonical signed decimal strings or null; never JavaScript Number. "
                            "Both archived offset components are retained without shifting any local model.",
            formula_fields=["line", "body", "notation_mask"],
            omitted_fields="Terms, comments, programs, links and complete raw .seq records are not projected. "
                           "Per-label SHA256 and git_blob are retained in the separate provenance sidecar; "
                           "the exact DB SHA256 plus (sequence.id,formula.line) binds each reader formula line.",
            notation=notation, shards=shards,
            reader_gzip_bytes=sum(r["gzip_bytes"] for r in shards), reader_uncompressed_bytes=sum(r["bytes"] for r in shards),
            provenance=dict(path="provenance.jsonl.gz", role="Downloadable audit companion; excluded from browser Pages payload",
                            labels=labels, bytes=provenance_bytes, sha256=provenance_hash.hexdigest(),
                            gzip_bytes=len(provenance_raw), gzip_sha256=digest(provenance_raw)),
        )
        (output / "manifest.json").write_bytes(canonical(manifest))
        return dict(status="PASS", formula_bearing_labels=labels, formula_lines=formulas, shards=len(shards),
                    reader_gzip_bytes=manifest["reader_gzip_bytes"], provenance_gzip_bytes=len(provenance_raw),
                    manifest_sha256=digest(canonical(manifest)), elapsed_seconds=round(time.monotonic() - started, 3))
    finally:
        database.close()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--max-seconds", type=float, default=120)
    args = parser.parse_args()
    print(json.dumps(build(args.root, args.output, args.max_seconds), sort_keys=True))


if __name__ == "__main__":
    main()
