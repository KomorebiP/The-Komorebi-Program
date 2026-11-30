# SBC-01: construct and check the selected sequence pair

Author: Komorebi P.

This edition adds bounded exact construction to the existing Connections desk.
It shares its selected archived pair, grammar, fragment links and notebooks.
The producer uses rational BigInt arithmetic in a separate worker. A separate
checker must accept every certificate against both loaded raw presentations.
Cancel terminates the worker. Input, polynomial, bit, operation and time caps
produce an explicit unavailable outcome, never a general impossibility claim.

Choose regular rational multiplier, full four-lane polynomial operator, or
tail four-lane polynomial operator. Full mode requires zero finite residual.
Tail mode records the residual polynomial as DATA, verifies every retained
boundary value, and reports the cutoff for that printed word. Original offsets
remain visible; formulas use aligned local indices, not absolute OEIS indices.
Exported certificates can be imported and independently checked against the
archived raw models before the shared selected pair is updated.

The predeclared archive pilot contains 24 requests: 17 constructions, five
bounded algebra controls and two resource controls. Both checkers accepted all
17 constructions: 62 exact identity assertion events and 52 raw boundary checks.
Seventeen changed offsets and two changed operator words were rejected.
The successful requests comprise two causal, four full and eleven tail cases,
including one zero self-pair and alternative modes for one pair. This is not an
exhaustive construction census or a success-rate estimate.

Examples: causal A000079 to A000045; full A000035 to A004766; tail A000035 to
A000338. All 17 JSON certificates are in data/certificates. Seven unavailable
receipts are retained in data/obstructions.json, with their exact bounds/reasons.

Portable replay (Python 3.10+ standard library, no package installation):

    python -B src/replay.py
    python -B -m unittest discover -s tests -p test_replay.py -v

Optional JavaScript construction replay requires installed Node.js 24:

    python -B src/replay.py --node

The optional SymPy 1.14 discovery comparison was run only in the recorded bounded
pilot. The browser and default portable verification do not use SymPy. No
dependency is downloaded. Read INTERFACE.md, PROOFS.md, PROOFS_CORE.md,
PROOFS_CHECKER.md and GAPS.md for exact assumptions and resource semantics.

Source identities remain CONDITIONAL. This edition admits zero new OEIS labels
and changes no predecessor census. The prior 1,475,409,038 full and 1,484,507,673
tail typed unions are alternative counts of ordered model-label connection
predicates, not literal formulas, and are not added. No compression gain,
unrestricted completeness, universal solution-space transfer, integer-valued
realization, external review, historical novelty or Lean verification is claimed.

Evidence is a local author self-review and independent implementation checking.
INPUT_SHA256.json pins predecessor inputs; MANIFEST_SHA256.json seals the packet.
Public receipts replace only machine-local path prefixes, with original and
public hashes recorded in PUBLICATION_REDACTIONS.json. Original local receipts
and all predecessor editions remain preserved.
