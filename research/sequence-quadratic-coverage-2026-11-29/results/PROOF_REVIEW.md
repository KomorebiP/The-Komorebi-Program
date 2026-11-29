# Focused proof self-review

Target: PROOFS.md, KCE03-T01--T03, before final bounded acceptance.
Primary verdict: proved as written for the stated guarded mathematical models.
OEIS identification remains CONDITIONAL. This is same-agent adversarial
self-review, not an independent theorem referee or Lean verification.

Claim card: for every integer n>=the recorded offset, integer A,B,C,D with
C>=0 and D>0 give the stated exact floor/ceiling. The normalizer must preserve
the principal real branch and every internal division/domain obligation.
Guarded outer closure then gives a total integer sequence.

Dependencies: Euclidean integer division -> floor-through-integer-denominator
lemma -> signed sqrt formula -> guarded quadratic field arithmetic -> outer
integer closure. Newton/binomial polynomial identities and inherited elementary
integer functions supply the domain leaves. Source bindings are separate inputs.

Obligations passed: negative A and B; B=0; C=0; exact-square boundaries; nonunit
positive D; sign normalization of a globally negative D; conjugate division
with nonzero norm; rejection of norm-zero cases; retaining internal undefined
divisions before cancellation; complete source offset; n/k alias restrictions;
nonnegative integer powers including exponent zero; Newton guards on integer
indices rather than arbitrary real n; no source identity inferred from terms.

Source/code checks: nine unit methods, including 241,395 signed integer cases
checked by independent squared inequalities, 144 large near-square cases,
denominator zeros outside the short term window, and the A188011 rational
boundary regression. checker_v2 independently checked 7,001 original source-AST
positions and 9,446 normalized inequalities for 133 candidates. These finite
checks audit implementation; they are not the universal proof.

Out of scope: independent parser, independent proof referee, modular reductions,
universal solution-space maps, transcendental constants and novel theorem claims.
Smallest source gap: prove each original OEIS declaration and full index binding
independently; that obligation is not discharged here.

Proofreading self-review: the new PROOFS.md and this report were checked for
notation, quantifiers, denominators, source/full-index distinctions and signs.
Routine edits: explicit Newton identity justification and inherited proof links.
Mathematical-token correction during proofreading: the Newton difference rule
is explicitly restricted to j>=1 and its j=0 constant case is stated. No unresolved typo
is known within this reviewed scope.
