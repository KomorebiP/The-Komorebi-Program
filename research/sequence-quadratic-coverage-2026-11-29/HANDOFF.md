# KCE-03 accepted research handoff

Predecessor KCE-02 and SINS-01 are verified and preserved. The current accepted
coverage is now 89,624/401,918 after the disjoint 133-label extension. All 845
prior records are preserved, giving 978 admissions over the 88,646 baseline.
The final bounded validation_v2 completed with nine unit methods, 7,001 source
positions, 9,446 signed-square inequalities and all mutation categories rejected.
The database audit bound 133 exact rows and all 187 formula rows at those labels.

Current work: src/independent.py evaluates the original unnormalized source AST
using exact Fraction intervals, with exact rational simplification for integer
boundaries, and separately checks exported floors by signed-square inequalities.
src/check_quadratic.py checks every source position and source/offset/AST/guard/
term mutations. Parser replay shares the producer; theorem review is self-review.

The strongest theorem is exact signed quadratic flooring and total guarded
integer models on the full archived domain. Source identification is CONDITIONAL.
PROOFS.md and results/PROOF_REVIEW.md contain the statement and focused self-review.
Next: integrate the sealed delta into the coverage reader and unified search,
preserving all historical source URLs, then complete CI/deployment/live checks.
All pilot and setup failures are retained in results/. Never modify master notes.
