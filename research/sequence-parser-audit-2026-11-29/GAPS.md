# KPA-01 remaining gaps

The independent parser audit passed for all 133 frozen KCE-03 declarations.
It is a finite implementation audit, not formal verification of every input,
an independent human review, or Lean verification. The older 845 admissions use
other grammars and were not reparsed here. The KCE-03 guard/compiler proof is
retained; this edition audits the source parser rather than independently
reimplementing every all-index guard. OEIS identities remain CONDITIONAL.

The frozen producer has one known END sentinel defect class outside the accepted
133 records. Three malformed controls are preserved, rejected by the new parser.
Future admissions require the separate source gate. Do not edit or silently
replace the old packet to conceal this finding.

Coverage remains 89,624/401,918, with 312,294 labels outside the union. Variable
aliases, general finite sums and other source grammar extensions require new
typed rules, proofs and independent parser coverage in a new delta. The 802
rejected-label candidates in the prior profile are not expected admissions.

Raw upstream oeisdata-main.zip remains unavailable. The exact Stage 22 database
is pinned externally and was checked in the accepted local run; portable mode
inherits that binding unless the same database is supplied. All historical
missing-input hashes and source/provenance limitations remain in predecessor
records. No missing historical bytes are regenerated.
