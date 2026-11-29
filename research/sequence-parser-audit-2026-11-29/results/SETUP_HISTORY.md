# Setup and pilot history

pilot_v1 was not launched. The installed bounded runner rejected its absolute
Windows output path with `path must stay inside project`. The contract and
launcher snapshot `runner_launch_v1.py` are retained locally. No mathematical result or
run manifest was produced. The launcher now supplies a project-relative output
path; a fresh pilot name is required.

Before the first pilot, code inspection found two incomplete-source hazards in
the new draft: a plain-word end sentinel could collide with literal source text,
and a bare `for` or trailing alias comma could bypass a required domain suffix.
The sentinel is now a character that the lexer forbids in input, suffix parsing
tracks whether a domain is required, and explicit negative tests cover both.
These are new implementation self-review findings, not failures in KCE-03.

pilot_v2 completed: all 133 trees, 7001 positions, 9446 inequalities, 1428
differential cases and all initial negative controls passed. Its audit and test
source snapshots are preserved before adding the historical-sentinel controls.

pilot_v3 completed with unchanged accepted trees and the same measured scope.
It additionally reproduces one historical defect class using three malformed
END tails accepted by the frozen producer and rejected by the separate parser.
This is an observed predecessor failure outside the accepted record set.
The final run follows the documented proof restriction in PROOF_REVIEW.md.

validation_v1 and validation_v2 completed after the proof restriction. The
second run adds namespaced synthetic record IDs; all measured mathematical
counts and accepted source trees remain unchanged. Local earlier snapshots and
full manifests are preserved; the compact packet contains their scope summary.
