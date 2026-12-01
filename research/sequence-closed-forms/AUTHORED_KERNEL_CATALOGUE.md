# Authored algebraic kernels and weighted blocks
Author: Komorebi P.

This catalogue brings 25 existing authored worked constructions into the
Sequence Library. Each record has 24 exact integer values beginning at zero,
a finite formula, a coefficient formula and an algebraic generating function.
These are additions to the maintained catalogue, not claims of historically
new identities, pairwise distinct sequences or new OEIS identifications.

The source proofs are Sections 8–10 of
[Weighted binomial sums and algebraic generating functions](CENTRAL_BINOMIAL_RECURRENCE.md).
The fixed specializations are Examples 3–6 and 12–32 of
[Algebraic-kernel examples](ALGEBRAIC_KERNEL_EXAMPLES.md).
The original source documents are retained unchanged.

## Exact coefficient transfer

Let K be a field of characteristic zero. Let Phi(t) be a polynomial with
Phi(0) nonzero, and let F(t) be a rational function regular at zero. For
every integer n>=0, set a_n=[t^n]F(t)Phi(t)^n. The unique formal series
T=x Phi(T), T(0)=0 satisfies

    sum(n>=0) a_n x^n = F(T)/(1-x Phi'(T)).

For completeness, substitute x=t/Phi(t) into the formal residue for the
coefficient of x^n on the right. The Jacobian cancels 1-x Phi'(T), leaving
Res F(t)Phi(t)^n t^(-n-1) dt, exactly the defining coefficient. All series
denominators are units at the origin. The solution T is algebraic, and the
right side is rational in T. Thus the generating function is algebraic.
This is a formal identity, with no analytic convergence requirement.

## Weighted blocks

Fix d>=1, r,q in K, weights w_0,...,w_(d-1), and W(t)=sum(j=0..d-1)w_j t^j.
For k>=0 write m=floor(k/d), j=k-dm. For every n>=0 define

    A_n = sum(k=0..n) w_j q^m binomial(n,m) (-r)^(n-k).

The convention is 0^0=1. Grouping by k=dm+j gives

    A_n = [t^n] W(t)(1+qt^d)^n/(1+rt).

Consequently, with T_q=x(1+qT_q^d), T_q(0)=0,

    H(q;x) = W(T_q)/((1+rT_q)(1-dqxT_q^(d-1))).

Each denominator has constant term one, including at r=0 and q=0.
For an additional polynomial block weight P(m), apply P(q partial_q) to
H at fixed x, then substitute q. Each coefficient is a polynomial in q,
so this operation is coefficientwise and finite. Differentiating the
algebraic auxiliary equation keeps the result algebraic.

Fibonacci, Lucas and Pell weights follow by their exact characteristic-root
formulas. The two Fibonacci roots are phi=(1+sqrt(5))/2 and
psi=(1-sqrt(5))/2; their difference is sqrt(5). The Pell roots are
1+sqrt(2) and 1-sqrt(2), whose difference is 2sqrt(2).
The periodic weight selecting m divisible by three follows from
(1+zeta^m+zeta^(2m))/3, where zeta is a primitive cube root of unity.
These operations are finite sums of algebraic series. Their combination
does not inherit the degree bound of a single auxiliary branch.

Independent weights s_j(m) on each residue use

    A_n = [t^n] (1/(1+rt)) sum(m=0..n) binomial(n,m)t^(dm)
          * sum(j=0..d-1) s_j(m)t^j.

This includes the Fibonacci/Lucas two-channel example. A finitely supported
weight contributes a finite sum of rational generating functions; it need
not give a finitely supported output when r is nonzero.

## Catalogue slice

Each suffix below is an original example number; it is not an OEIS label.

| Record | Construction |
| --- | --- |
| KFOR-AK-03 | binomial(3n,n) |
| KFOR-AK-04 | Phi=1+t+t^2 |
| KFOR-AK-05 | Phi=1+t^2+t^3 |
| KFOR-AK-06 | Phi=1+t+t^2, F=1/(1-t) |
| KFOR-AK-12 | d=2, r=0, q=1, w=(1,-1) |
| KFOR-AK-13 | d=2, r=0, q=2, w=(1,1) |
| KFOR-AK-14 | d=3, r=0, q=1, w=(1,1,1) |
| KFOR-AK-15 | d=3, r=1, q=1, w=(1,1,1) |
| KFOR-AK-16 | d=3, r=2, q=1, w=(1,0,-1) |
| KFOR-AK-17 | d=4, r=0, q=1, w=(1,1,1,1) |
| KFOR-AK-18 | d=4, r=0, q=1, w=(1,0,0,0) |
| KFOR-AK-19 | d=5, r=0, q=2, w=(1,1,1,1,1) |
| KFOR-AK-20 | d=3, r=1, q=2, w=(1,2,3) |
| KFOR-AK-21 | d=3, extra weight m+1 |
| KFOR-AK-22 | d=2, extra weight m |
| KFOR-AK-23 | d=3, Fibonacci block weights |
| KFOR-AK-24 | d=2, extra weight m^2 |
| KFOR-AK-25 | d=3, w=(1,0,0), extra weight m(m-1) |
| KFOR-AK-26 | d=2, Lucas block weights |
| KFOR-AK-27 | d=3, Pell block weights |
| KFOR-AK-28 | d=2, only block numbers divisible by three |
| KFOR-AK-29 | d=3, r=1, weights 1,2,0,0,... on blocks |
| KFOR-AK-30 | Fibonacci on residue zero, Lucas on residue one |
| KFOR-AK-31 | d=3, r=1, block weight F_m+2^m |
| KFOR-AK-32 | d=2, r=1, q=2, extra weight m+1 |

Parameters omitted in the weighted-block rows are r=0, q=1 and all residue
weights one. The companion generator stores every parameter explicitly.
Example 7 is symbolic; Examples 1,2,8,9,10,11 already have indexed numerical
specializations and are not copied into this batch.

## Reproduction and evidence

Run `python -B -m unittest discover -s tools -p test_sequence_authored_kernels.py -v`.
The separate finite audit compares all 600 stored values with formal-series
composition, rational expansion and exact quadratic-field calculations, and
rejects changed-sign, residue, weight and index mutations. The all-index
identity is justified above and in the retained sources, independently of
these finite tests. General OEIS semantic parsing and external sequence
binding are outside this catalogue addition.
