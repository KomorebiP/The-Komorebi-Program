# Explicit authored formulas and matched residue connections
Author: Komorebi P.

These representations extend existing fixed constructions, with no new OEIS admission, historical novelty, distinctness or minimal-order claim. Indices begin at zero. Work over a field K of characteristic zero; the chosen integer specializations are checked by exact arithmetic. Original source definitions, offsets, seeds and earlier representations are retained.

## Binomial and trinomial recurrences

For KFOR-AK-03 the retained definition is a_n=binomial(3n,n). Factorial cancellation gives

    2(n+1)(2n+1)a_(n+1) = 3(3n+1)(3n+2)a_n, n>=0; a_0=1.

The coefficient (27/4)^n(1/3)_n(2/3)_n/((1/2)_n n!) has the same initial value and consecutive ratio. All factors divided out are nonzero in characteristic zero. Thus its formal generating series is 2F1(1/3,2/3;1/2;27x/4). This is a formal series identity, without an analytic convergence assertion.

For KFOR-AK-04, let T=x(1+T+T^2), T(0)=0. The retained coefficient-transfer proof gives G=1/(1-x-2xT). Substitution of the equation for T shows

    (1-x-2xT)^2=1-2x-3x^2.

The denominator has constant term one, so G=(1-2x-3x^2)^(-1/2) on the unique formal branch with constant term one. Differentiation gives

    (1-2x-3x^2)G'=(1+3x)G.

Coefficient comparison at x^n gives (n+1)a_(n+1)=(2n+1)a_n+3n a_(n-1) for n>=1, with a_0=a_1=1. Its leading coefficient is nonzero throughout this range.

For KFOR-AK-06 the retained palindromic-row proof gives 2b_n=3^n+a_n. Substitution into this recurrence gives

    (n+1)b_(n+1)=(2n+1)b_n+3n b_(n-1)+3^n, n>=1;
    b_0=1, b_1=2.

Subtracting three times this equation from the next eliminates the forcing term. Reindexing yields

    (n+3)b_(n+3)=(5n+11)b_(n+2)-3(n+1)b_(n+1)-9(n+1)b_n,
    n>=0; (b_0,b_1,b_2)=(1,2,6).

These regular recurrences determine their fixed sequences over K. Neither order minimality nor uniqueness after reduction modulo a nonunit leading coefficient is asserted.

## Explicit dyadic generating functions

For the retained d=2 block construction with constant block weight and W(t)=w_0+w_1 t, put

    Delta_q=(1-4qx^2)^(1/2), Delta_q(0)=1,
    T_q=2x/(1+Delta_q).

All expressions are formal over K[q][[x]]. Then T_q=x(1+qT_q^2) and 1-2qxT_q=Delta_q, including at q=0. The retained transfer identity therefore becomes

    H(q;x)=(w_0(1+Delta_q)+2w_1 x)/((1+Delta_q+2rx)Delta_q).

Every denominator has a nonzero constant term. The choices (r,q,w_0,w_1)=(0,1,1,-1) and (0,2,1,1) prove the displayed radical formulas for KFOR-AK-12 and13.

For r=0 and w_0=w_1=1, write Delta=Delta_q, theta=q partial_q,

    A=2qx^2/Delta^3,
    B=2x(1+2Delta)/(1+Delta)^2.

Direct differentiation at fixed x gives

    theta H=A(1+B),
    theta A=A+12q^2x^4/Delta^5,
    theta B=8qx^3/(1+Delta)^3,
    theta^2 H=(A+12q^2x^4/Delta^5)(1+B)
               +16q^2x^5/(Delta^3(1+Delta)^3).

The coefficient of x^n in H is a polynomial in q, so these derivatives are coefficientwise. Multiplication of q^m by m or m^2 proves the new KFOR-AK-22 and24 formulas upon setting q=1. No differentiation after specializing q, analytic branch selection, or singular division by x is used.

## Matched residue identities

For integers d>=1 and 0<=j<d, the retained r=0 definition gives

    A_(dm+j)=q^m s_m w_j binomial(dm+j,m), m>=0.

For two fixed constructions U_(dm+i)=u_i q^m s_m binomial(dm+i,m) and V_(em+j)=v_j q^m s_m binomial(em+j,m), cross-multiplication gives

    u_i binomial(dm+i,m) V_(em+j)
    = v_j binomial(em+j,m) U_(dm+i).

This holds for every m>=0, 0<=i<d and 0<=j<e. No sequence value or weight is divided out, so zero values and zero weights are included. When all residue weights equal one, this proves the dyadic/quintic geometric connection (records13 and19, common weight2^m), and the ternary/quaternary connection (records14 and17, common weight1). The known factors for recovery over K in these two specializations are positive integer binomials. Modular recovery is not asserted.

The same fixed definitions give record24(n)=floor(n/2)*record22(n). The even channel of record30 and residue zero of record23 both contain F_m, giving

    binomial(3m,m)*record30(2m)=binomial(2m,m)*record23(3m).

Their common zero at m=0 is retained. The odd channels of records26 and30 are equal, record30(2m+1)=record26(2m+1). These last two identities apply only on the displayed channels. They do not identify the complete sequences, invert sampling, or define universal solution-space transfers.

Sources: [original construction catalogue](AUTHORED_KERNEL_CATALOGUE.md), [residue proof](AUTHORED_KERNEL_RESIDUES.md), and [retained weighted-block theorem](CENTRAL_BINOMIAL_RECURRENCE.md), Sections8–10. All are local retained sources; no new external theorem or internet source is required.
