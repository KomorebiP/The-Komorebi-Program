# KPA-01: independent source parser audit

Author: Komorebi P.

This accepted edition is a separate audit of the 133 published KCE-03
declarations, with no new coverage admissions. The accepted union remains
89,624/401,918 and the admission catalogue remains 978. Original archives and
master notes are unchanged. INPUT_SHA256.json records copied exact inputs.

The parser has its own scanner, precedence grammar, suffix handling and
structural constant substitution. PROOFS.md specifies its language and limits.
Python 3.12.14 and the already installed SymPy 1.14.0 are used; no dependency
downloads are needed. The parser unit suite runs with Python -I -S.

Portable audit command from this directory:

```text
python -B src/audit.py --out results/replay_unique_name
```

Use a fresh output name. Add --database with the exact external Stage 22 SQLite
path to repeat all source-row and formula-row bindings. The portable mode
explicitly inherits that database binding rather than claiming it was rerun.
Local provenance runs use recovery/run_kpa01.py from the federation root.
The accepted validation_v2 completed. Its portable projection and exact results
are in results/. Full local run manifests and superseded pilots are retained
locally. The compact MANIFEST_SHA256.json covers the portable payload set.

The audit checked 133 source trees, 3358 tokens, 77 aliases, 17 index qualifiers,
1428 deterministic differential cases, 7001 source positions and 9446
inequalities. Twelve isolated standard-library unit methods passed. Database
binding checked 133 sequence rows and all 187 formula rows. Each of six
changed-input/tree categories accounts for 133 detected or rejected mutations.
Three malformed END tails reproduce one preserved legacy sentinel defect class;
the separate parser rejects them, and none is an accepted declaration.

The strongest exact statement is closed, capture-free constant substitution
under the strict partial-function assumptions in PROOFS.md. Universal parser
software verification and all-index OEIS identity remain outside this audit.

Source declarations, names, offsets and terms are from OEIS Foundation Inc.,
under CC BY-SA 4.0. Individual attributions and the original license are retained.
Network use, if this edition is published, is limited to authorized GitHub CI,
download transport and direct live verification.
