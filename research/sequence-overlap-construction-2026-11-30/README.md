# SOV-01: overlap and construction edition

Author: Komorebi P.

This delta starts the accepted consolidation plan. It computes exact endpoint
intersections against the frozen UWS-01 classification indexes, then constructs
bounded polynomial forward-shift operators between fixed four-lane rational
models. All source identities remain CONDITIONAL. No new labels are admitted.

The independent recount covers all 41,013 labels and all 16 declared moduli.
Modulo 900: 984,131,333 modular pairs, 984,119,173 in each rational union,
and 12,160 outside each. The earlier 27,041 increment was relative to the
smaller causal class. Do not sum moduli, full/tail sets or formula records.

The selected pilot constructs 12 operators, proves 48 lane identities and
rejects 24 changed certificates. Three further attempts return unavailable.
The complete finite selection and every outcome are retained. A local
adversarial review also compares 576 raw-recurrence coefficients in nine hand
cases and records the initial input/cap defects and their accepted fixes.
This is local review, not external or formal verification.

From the extracted packet, run the independent full replay with Python 3.11+
and its standard library only:

```text
python -B src/replay_packet.py --output replay.json
```

Discovery requires the already available SymPy 1.14.0; the packet does not
install dependencies. To construct and check the worked example:

```text
python -B src/construct.py --models inputs/rational-models.jsonl.gz --source 35 --target 69476 --max-shift 3 --max-degree 3 --output operator.json
python -B src/check_operator.py operator.json
python -B -m unittest discover -s tests -v
```

Standalone checking proves the embedded endpoint identities and explicitly
reports archived_bindings=false. The full replay additionally binds every
endpoint, offset and P/Q to the hash-checked model input. Inputs are the frozen
UWS-01 indexes and rational models, included for portable replay; the historical
database is not regenerated. See INPUT_SHA256.json, PROOFS.md and GAPS.md.

Public run receipts redact machine-local path prefixes. Their raw local
predecessor hashes and the exact redactions are recorded in
PUBLICATION_REDACTIONS.json; original logs remain in the local delta. No
mathematical data, hashes, source attribution or tested bounds are redacted.
No internet was used for mathematical inputs. GitHub publication and direct
live verification use the network separately and are recorded outside this
packet. Public author: Komorebi P.
