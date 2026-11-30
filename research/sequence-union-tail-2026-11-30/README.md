# SUT-01: deduplicated modular union and certified tails

Author: Komorebi P.

This compact edition follows the independently replayed SOV-01 predecessor.
It deduplicates all sixteen declared modular endpoint scopes and constructs
bounded tail operators with explicit finite boundary DATA. Source identities
remain CONDITIONAL. Coverage stays 89,624 / 401,918 labels, with no new admission.

The modular union has 1,438,179,518 ordered nonself model-label pairs. Combining
it with the full rational union gives 1,475,409,038 typed endpoint pairs; the
alternative tail total is 1,484,507,673. Do not sum those alternatives or treat
them as formula counts. Admission means at least one listed modulus, not all
moduli and not exact integer equality. All sixteen sets reduce to prime scopes
2,3,5,7, with every projection checked by independent source/target recounts.

The declared tail pilot has ten full-union-negative/tail-positive label pairs:
six nonfinite improper targets and four finite targets. All ten certificates
pass forty exact residual identities and independent raw boundary checks. Two
further attempts return bounded unavailable. This is a selected demonstration,
not a construction census or success-rate estimate.

From a clean extracted packet, independent replay requires Python 3.11+ and
its standard library only:

```text
python -B src/replay_packet.py
python -B src/replay_packet.py --output ../sut01-replay.json
```

Keep outputs outside the sealed packet; existing reports are never overwritten.
Discovery alone needs the already available SymPy 1.14.0. No dependencies are
downloaded by these commands. Construct a nonfinite tail example and verify it:

```text
python -B src/construct_tail.py --models inputs/rational-models.jsonl.gz --source 35 --target 338 --output ../sut01-A000035-A000338.json
python -B src/check_tail.py ../sut01-A000035-A000338.json --models inputs/rational-models.jsonl.gz
python -B -m unittest discover -s tests -v
```

The checker without --models explicitly reports archived_bindings=false.
With the pinned model archive it checks complete source P/Q and offset bindings.
Boundary residuals are charged data, not source-derived information. The
source-only operator is eventual; its corrected identity holds at all local
indices. Disjoint source/target/operator/boundary/other JSON value costs sum to
the complete serialized certificate, including the cost field itself. No
compression optimum or gain is claimed.

Bounds, quantified proofs and missing obligations are in PROOFS.md,
PROOFS_TAIL.md and GAPS.md. The independent union and tail checkers never import
the synthesis solver. Frozen predecessor inputs and source copies are pinned
in INPUT_SHA256.json, and every packet member is in MANIFEST_SHA256.json.

Public run receipts replace only machine-local path prefixes. Their original
local hashes and changes are recorded in PUBLICATION_REDACTIONS.json; raw
receipts remain in the local delta. No mathematical data, source attribution,
input hash or tested bound is redacted. No network supplied mathematical
inputs. GitHub publication and live verification use the network separately;
their receipts are outside the sealed research packet.
