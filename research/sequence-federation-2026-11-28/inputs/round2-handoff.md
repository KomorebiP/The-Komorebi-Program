# Handoff
Author: Komorebi P.

Extract archive. Start with STATUS.json, PROOFS.md, GAPS.md. SQL examples:
```
SELECT count(*) FROM rational_models;
SELECT count(DISTINCT canonical_object_id) FROM rational_models;
SELECT status,count(*) FROM coverage GROUP BY status;
SELECT sum(label_nonself),sum(canonical_distinct) FROM fixed_bank_pairs;
SELECT archive,member,line,local_id,row_sha256 FROM records WHERE local_id='R2.01:GF:00001';
PRAGMA integrity_check;
```

Record locations point into unchanged original archives, not regenerated files. Original gzip line numbers are decompressed line numbers. Use `archives/` for actual row payload; original source IDs in records remain scoped. `baseline/` is the Round I receipt and proof subset, not a substitute for the previous complete registry. Keep `Komorebi_Consolidated_Round_I.zip` and the seven original Round I packages for full historical replay.

Round II independent replay commands are in `src/replay.sh` and each original README/HANDOFF. The executed scripts in `src/` use the original /mnt/data/r2work workspace; to run there, extract unique ZIPs to /mnt/data/r2work/programs/<archive stem>, extract Round I consolidated archive to programs/Komorebi_Consolidated_Round_I, put original `Komorebi_OEIS_Coverage_Expansion.zip` in /mnt/data, and copy src/bridge2.py and src/fixed_bank.py into workspace. Run python bridge2.py followed by fixed_bank.py. These create bridge/*.json and compressed exact inputs/edge outputs. Python 3.13, SymPy 1.14, C++ compiler (modular gcd); no network needed. `bridge2.py` fallback fixes documented in GAPS. The data in `bridge/rational_models.jsonl.gz` suffices for independent verification of all subsequent counts without old registry, although exact original label binding is independently checked against the prior archive by the full script. Reproducible tests use package code on copies, not altering sealed originals. The indexing scripts `package.py`, `finish_registry.py` and `compact.py` preserve the executed two-stage build; original indexing source includes full database, compact export removes redundant text hashes and duplicate indexes. Verification logs from current session in audit/replays. No prompts included.
