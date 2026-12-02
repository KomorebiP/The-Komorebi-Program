# Calculator contract
Author: Komorebi P.

Fix one retained SFA-08 declaration, its domain n >= N, expanded expression f,
and its verified model B(x)=P(x)/Q(x), where b(m)=f(N+m) for m>=0. The inherited
SFA-08:T3 theorem gives this identity in Q[[x]] and Q(0) != 0. It concerns f,
not an independently established all-index identification with an OEIS label.

Write P(x)=sum p_i x^i and Q(x)=sum q_j x^j, extending p_i by zero. Formal
multiplication determines each coefficient uniquely:

    b(m) = (p_m - sum(j=1..min(m,deg Q)) q_j b(m-j)) / q_0.

Induction on m proves the coefficient algorithm: the right side uses only
earlier coefficients, and is exactly the degree-m identity in QB=P. Arithmetic
uses reduced rational numbers with integer numerators and positive integer
denominators, never floating approximations. A requested actual start s>=N
corresponds to local start s-N;
the output index is s+i, not the archived offset plus s+i. The archived offset
is retained as separate provenance. No values before N are synthesized.

Runtime checks bind the expanded AST, N, period and P/Q to the retained model
SHA-256 and certificate ID, check initial numerator/seed identities through
coefficient generation, and compare the retained source window including its
holdouts. Trust originates in the authenticated SFA-08 catalogue and its offline
symbolic checker. Hash consistency and finite agreement cannot certify arbitrary
user-authored models, infer a recurrence, or replace that checker. The browser
does not accept pasted certificates as new trusted catalogue entries.

Software scope: model order <=64, coefficient input <=128 decimal digits,
AST <=4096 nodes/depth64/32768 serialized ASCII bytes, local start <=4096 and
1..64 returned values. The inherited coefficient engine limits arithmetic to
1,000,000 nonzero recurrence operations and 10,000 decimal digits per checked
intermediate numerator/denominator. The worker has a 12-second UI time limit.
Resource failure produces no value report and is not mathematical exclusion.

Every result is tied to a declaration ID and model binding, not merely its
owner label. Input edits, cancellation, a new declaration/sequence, tools-off
and worker timeout invalidate the pending ticket and disable stale exports.
Saved workspaces retain bounded settings; restoration does not calculate.

Evidence grades: inherited parsed-expression identity EXACT under SFA-08;
finite source and implementation comparisons COMPUTATIONAL; external OEIS
identity CONDITIONAL. No new mathematical identity, minimal recurrence,
semantic transfer, modular statement, novelty or Lean verification is asserted.
