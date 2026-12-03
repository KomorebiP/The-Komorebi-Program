# Interleaving declared rational sources — SFA-14
Author: Komorebi P.

These are classical formal power-series constructions. The explicit records
are authored parameter instances. Historical novelty, global distinctness,
external sequence identities and minimal recurrence orders are unassessed.

## SFA-14:T1 — interleaving and coefficient sections

Let K be a commutative ring, and let a_n,b_n in K for every integer n>=0.
Define c_(2n)=a_n and c_(2n+1)=b_n. In K[[x]],

    C(x)=A(x^2)+x B(x^2).

Indeed, the first summand has coefficient a_n at degree 2n and zero at
odd degrees; the second has coefficient b_n at degree 2n+1 and zero at
even degrees. Thus the even and odd sections recover both inputs at every
local index. The ordered pair of input sequences and the output sequence
determine each other uniquely. No convergence or division by 2 is needed.
This does not assert a scalar multiplier identity on every possible input.

## SFA-14:T2 — the declared source and its weighted partial sum

Take the SFA-11 recurrence-channel construction a with d>=1 and integer
parameters, and its SFA-12 partial sum b_n=sum(k=0..n)t^(n-k)a_k, t in Z.
Use 0^0=1. Its original rational model is A=P/Q, Q(0)=1,
deg P<=2d-1 and deg Q<=2d. By the proved SFA-12 identity,
B=A/(1-tx). Substitution into T1 gives, in Z[[x]],

    C(x)=P(x^2)(1+x-tx^2) / ((1-tx^2)Q(x^2)).

Both denominator factors have constant term 1. The integer numerator N
has degree at most 4d; the denominator D has degree at most 4d+2 and D_0=1.
Coefficient comparison, with missing polynomial coefficients set to zero, gives

    c_n + sum(j=1..min(n,4d+2)) D_j c_(n-j)=N_n, n>=0.

For n>=4d+2 the right side vanishes. The first 4d+2 defining values,
together with this homogeneous recurrence, uniquely determine all later
values by induction. This bound retains polynomial transients and includes
t=0, zero sources, signed parameters and degenerate recurrences. It is not
a claim of minimal order. The original unreduced P/Q arrays are retained.

## SFA-14:T3 — source binding and finite checks

SFA14-IL-01 through SFA14-IL-12 alternate the corresponding SFA11-RC and
SFA12-PS records, with every channel parameter and partial-sum weight retained.
Each adds five representations, one two-input relationship and two parity
sections. These are record, representation and relationship counts; they
are not counts of globally distinct rational functions or OEIS admissions.

The exact calculator accepts d=1..8 and scalar/vector integers from -12 to 12,
up to 64 output values within local indices 0..127. Even and odd output
positions use their explicitly named inputs and indices. It uses BigInt,
with a 1,000-digit guard and a 2,000,000-operation cap. Saved settings retain
the complete parameter description. The shared causal pair checker accepts
the twelve fixed models with separate record and model receipts; its existing
fixed-model Q criterion does not turn a parity section into a universal
recurrence-space transfer or enlarge any archived census or modular scope.

Reproduction in the maintained repository:

    node --test tools/test_sequence_interleaved.mjs
    python -B tools/check_sequence_interleaved.py --output interleaved-audit.json

The finite audit compares independent coefficient expansions, direct
constructions, JavaScript windows and index maps in its stated range.
Finite agreement validates bounded implementations; T1 and T2 supply the
unrestricted identities. No external mathematics or new dependencies are needed.
