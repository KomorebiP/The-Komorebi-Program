# Weighted partial sums and exact rational simplification
Author: Komorebi P.

These are maintained constructions, using classical formal power-series
operations. Historical novelty, global distinctness, external OEIS identities,
minimal recurrence orders and universal solution-space transfers are unassessed.
All sequence indices below start at zero.

## SFA-12:T1 — weighted partial sums

Let K be a field of characteristic zero, t in K, and a_n in K for all n>=0.
Define b_n=sum(k=0..n)t^(n-k)a_k, with 0^0=1 and auxiliary b_(-1)=0.
Then, as formal series in K[[x]],

    B(x)=A(x)/(1-t*x),       a_n=b_n-t*b_(n-1), n>=0.

Proof. The coefficient of x^n in A(x) sum(j>=0)t^j x^j is exactly
the defining finite sum. Multiplying by 1-t*x gives the difference identity,
including n=0. Both operations are mutually inverse because 1-t*x has constant
term one. No convergence, nonzero sequence value, or inverse of t is required.
Rearranging also gives the readable update b_n=t*b_(n-1)+a_n for n>=0,
with b_(-1)=0; equivalently seed b_0=a_0 and update for n>=1.
Thus t=0 and the zero sequence are included. These are identities of declared
fixed sequences; no assertion about every solution of a separate recurrence
space is needed.

## SFA-12:T2 — rational models and full-index recurrence

Specialize a to any SFA-11 recurrence-channel construction with d>=1 and its
original polynomials P,Q. Then Q(0)=1, deg P<=2d-1 and deg Q<=2d. Put
R(x)=(1-t*x)Q(x). Consequently B=P/R, R(0)=1 and deg R<=2d+1. Coefficient
comparison gives, with coefficients extended by zero,

    b_n + sum(ell=1..min(n,2d+1)) R_ell*b_(n-ell)=P_n, n>=0.

For n>=2d+1 the right side is zero, so the first 2d+1 defining values and
the homogeneous recurrence determine the same sequence uniquely by induction.
This retains every initial term, including degenerate polynomial cases.
The order and start are safe bounds, not minimality assertions. Integer
channel parameters and integer t give integer values, by either T1 or the
coefficient recurrence. The source channel formula and its different binomial
index remain exactly as stated in RECURRENCE_CHANNELS.md.

## SFA-12:T3 — exact rational presentation certificates

Let P,Q in Z[x], Q(0)!=0. Suppose integer polynomials G,U,V satisfy

    P=G*U,    Q=G*V,    V(0)!=0.

Then P/Q=U/V in Q(x) and in Q[[x]]. In particular P*V=U*Q, and the coefficient
sequences agree at every local index. The archived offset is retained as
metadata; no shift or external sequence identification follows.

Proof. Q(0)=G(0)V(0)!=0 implies G(0)!=0. Thus all three denominators or
cancelled factors are units in Q[[x]]. Cancelling G gives the identity.
Uniqueness of coefficients gives the all-index conclusion. P=0 is covered
by U=0,V=1,G=Q. Common integer content can be included in G, and its sign can
be chosen so V(0)>0. Reduction over Q does not license cancelling a nonunit
after reduction modulo a prime or changing an archived integral presentation.

The reader computes a primitive polynomial gcd by exact pseudo-remainders,
then performs exact integer divisions. Its separate checker validates the two
factor identities and cross-product using the original coefficient arrays and
unchanged offset. Failure or resource exhaustion preserves the original display.
The certificate establishes equality, not a proof of minimal recurrence order.
No finite-prefix match is used to justify cancellation. Any homogeneous
recurrence displayed for U/V begins at max(deg V,deg U+1); earlier coefficients
still come from full P/Q (or the equal U/V), including all polynomial transients.

## Scope, tools and reproduction

The finite catalogue SFA12-PS-01 through SFA12-PS-12 takes the twelve retained
SFA-11 inputs and the declared weights (1,1,-1,-1,2,2,1,1,-2,-2,1,1).
It supplies five representations per record and two directed relationships per
source/partial-sum pair. These are record/representation counts, not a global
count of distinct rational functions or newly identified OEIS sequences.

The optional calculator accepts d=1..8, scalar and vector integers -12..12,
and up to 64 values within n=0..127, with exact BigInt arithmetic and operation
and digit caps. Rational simplification has separate degree, coefficient and
operation caps; larger inputs retain their original exact models. No dependency
download or external mathematical source was needed.

    python -B tools/check_sequence_prefix_sums.py --output prefix-audit.json
    node --test tools/test_sequence_prefix_sums.mjs tools/test_sequence_rational_reduction.mjs

Finite arithmetic and browser checks validate bounded implementations. The
unrestricted identities are justified by the separate proofs above.
