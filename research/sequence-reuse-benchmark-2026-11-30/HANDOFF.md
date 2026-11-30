# SRB-01 handoff

Author: Komorebi P.

This delta completes the first preregistered reusable-operator cost benchmark
after accepted SBC-01. Read INTERFACE.md, README.md, PROOFS.md,
PROOFS_CODEC.md, GAPS.md and the two bounded-run manifests before interpreting
results. It is a codec experiment on fixed archived models, not new coverage.

The main run has128 training/512 held-out/8 known-positive calibration tasks.
Both implementations agree on all5,184 exact eight-word decisions. All blind
tasks use charged fallback; calibration checks the known words. At512 held-out
tasks complete bank encoding is22,524 bytes larger than literal in both source
contexts. No bank compression or new runtime bank-control claim is made.

Run python -B src/replay.py for portable authenticated reproduction and
python -B -m unittest discover -s tests -v for rejection/edge checks. No network
or dependencies are required. Do not rerun the selection or benchmark in place:
sealed inputs/results are immutable; use a new working copy or delta. The
independent decoder never accesses the evaluator's full reference corpus.

Publication integrates a collapsed measured-cost report into the existing
Connections desk and keeps the constructor, saved pair state and source access.
The parent recovery directory holds separate CI, Pages and direct-live receipts.
Do not equate the sealed local research packet with a verified deployment.

Next: define a useful task distribution and a richer target-independent operator
family before evaluation; compare complete decodable costs with literal/cached
targets. Source-bound coverage expansion remains separate. Keep formula rows,
models, labels, endpoint pairs, bank words, certificates and assertion events
distinct. Root master notes and all predecessor inputs remain unchanged.
