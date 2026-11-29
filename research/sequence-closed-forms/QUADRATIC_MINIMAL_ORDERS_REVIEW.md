# Quadratic-order proof audit

Primary verdict: **proved as written**.
Provenance: a separate adversarial pass by the project authoring agent;
project self-review, not independent mathematical review.
Audited proof: local PROOF.md, SHA-256
8664c03b01173921f0d562e661389e9a8ae5bc6caf9221725f080123dbe66263.

## Claim cards

1. Over every characteristic-zero field, for all a,b,c, the quadratic
   central-binomial Hankel sequence has minimal eventual order deg(V) in
   (O1)-(O2). The reciprocal of V is its monic minimal annihilator, from N>=1.
2. On a=0 the five ordered rows give every minimal order and annihilator,
   including b=c=0, c=0, b=0 and the confluent root 3c=2b.
3. Seven successive gcds with the reversed degree-nine polynomial give
   exactly the same cancellation as a gcd with its seventh power.

## Dependency graph

Defining moments -> pinned Theorem K -> exact GF numerator -> reduced
denominator divisibility -> eventual minimality.

Pinned K.2 norms and K.2 polynomial evaluation -> fresh two-root Vandermonde
derivation -> O4 and its four initial values -> generic/endpoint/confluent/
constant-multiplier formulas -> elementary exponential-polynomial minimality
-> complete a=0 table -> global start at one.

Irreducible factor valuations -> seven small-divisor gcd cancellation.
Finite computations check the implementation; they are not universal leaves.
Theorem M is used only as an independent c=0 benchmark, not in the new proof.

## Obligation matrix

| Obligation | Status | Decisive check |
|---|---|---|
| Exact sequence and field | passed | Even moments, zero odd moments, empty determinant one; characteristic zero retained |
| Degree-drop GF numerator | passed | Uniform shift order is 63 even if reversed denominator has smaller degree; truncate through 63, not through its dropped degree |
| Minimality with zero-root transients | passed | Every eventual annihilator has a reversed multiplier of degree at most its order; coprimality forces V to divide it |
| a!=0 start index | passed | Gamma(0)=-512a^9, so deg(D)=63 and deg(U)<=deg(V) |
| Two-root transformation sign | passed | Evaluation determinant divided by Delta(r,-r) equals (-1)^N p_N(r)p_(N+1)(r)/r |
| Norm cancellation | passed | H_N(nu)/(d_N*d_(N+1)) = 2^(N-5)(N-1)(N-2)/144 |
| Initial indices | passed | N=1,2 vanish; P3=12r, P4=24 and P5=2r(r^4-10r^2+30) give the exact W3,W4 |
| Algebraic confluence | passed | P_n has parity n, so P_N*P_(N+1) is divisible by r; specialization is a polynomial quotient |
| Generic a=0 lower bound | passed | Three distinct nonzero bases have nonzero degree-six coefficients |
| Endpoint c=0 | passed | O5 has nonzero degree-two coefficient |
| Double root r=0 | passed | Polynomial degrees are six at -4b and seven at +4b, giving multiplicities seven and eight |
| b=0 | passed | O7 has degree-six coefficient, and zeros at N=1,2,3,4 match the singular initial block |
| Exhaustive a=0 cases | passed | b=0 is separate; for b!=0, r^2=4 iff c=0 and r^2=0 iff 3c=2b |
| Field descent | passed | Explicit minimal annihilators lie in the base field; extension lower bounds and base-field upper bounds agree |
| Seven-gcd algorithm | passed | Each irreducible valuation removed is min(h,7m), with multiplicity m in J |
| Rational scaling | passed | W_int[N]=L^N W[N], so A_original(X)=L^(-d)A_int(LX) |
| Code and finite population | passed | 97 integer cases +4 rational cases; 1111 full-matrix checks; 4569 residuals; 97 independent SymPy gcds |
| External theorem leaves | out of scope | No new external theorem is invoked; Theorem K is a pinned internal written proof |
| Historical novelty / independent review / Lean | not addressed | No corresponding claim is made |

The original candidate, computation contract and input hashes are retained
unchanged. PROOF_REVISION.json records the final presentation changes, including
the local reuse of z and clearer base-field descent prose. No hypothesis,
formula, recurrence index or conclusion was changed during that revision.

## Proofreading self-review

Coverage: the newly authored proof only. Reviewed mathematical delimiters,
equation labels O1-O7, table cases, initial indices, signs and local notation.
Routine authoring edits: table TeX, explicit local notation and review status.
Proofreading mathematical-token corrections: none.
Unresolved correctness issue in the stated scope: none identified.

A compact collision classification on a*c!=0 and higher families remain open.
The all-parameter finite gcd rule is proved; the finite audit is evidence about
its implementation. These are distinct claims.

## Browser arithmetic validation

The Python and browser BigInt implementations matched all full recurrence and
generating-function coefficient vectors, cancellation factors, and eight
defining terms on 101 explicit integer/rational inputs. Three invalid inputs
were rejected. This is a finite cross-language check, not independent review.
