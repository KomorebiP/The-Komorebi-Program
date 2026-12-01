# Cubic kernels, shifted blocks and worked connections
Author: Komorebi P.

All identities below concern the stated retained constructions over a field K of characteristic zero. Indices start at zero. Generating functions are ordinary formal series, with no analytic convergence assertion. The source definitions, initial values and earlier representations are retained. No historical novelty, minimal-order, distinctness, new OEIS admission or modular decoding claim is made.

## Mixed cubic-step kernel

The retained definition of KFOR-AK-05 is

    a_n=[t^n](1+t^2+t^3)^n.

Set Phi=1+T^2+T^3, F=T-x Phi, D=1-x partial_T Phi. The retained coefficient-transfer theorem gives F=0, T(0)=0 and G=1/D. D has constant term one. With K(x)=31x^3+18x^2-x-4, exact elimination gives

    K(x)G^3+(x+3)G+1=0, G(0)=1.

The derivative of this polynomial in G at (x,G)=(0,1) is -9. Consequently the constant-one formal branch is unique: after the constant term, each coefficient is determined by a linear equation with this nonzero coefficient. This elementary coefficient induction is over K, where -9 is a unit.

The differential identity is

    P G''+Q G'+R G=0,
    P=x(9x+1)K(x),
    Q=1116x^4+560x^3+54x^2+16x-2,
    R=558x^3+174x^2+24x.

Here is an explicit algebraic certificate procedure for both identities. Use the derivation delta=partial_x+(Phi/D)partial_T, so delta T=Phi/D. Put

    N1=(partial_T Phi)D+x(partial_T^2 Phi)Phi,
    N2=D^2 partial_x N1+D Phi partial_T N1+3N1^2.

Direct differentiation gives G'=N1/D^3 and G''=N2/D^5. The fixture `tools/fixtures/sequence-authored-algebraic-certificates.json` provides integer-polynomial quotients for

    D^3 M(x,1/D)=F U,
    R D^4+Q N1 D^2+P N2=F V,

where M(x,y)=K(x)y^3+(x+3)y+1. The independent standard-library checker expands both sides as sparse integer polynomials in x,T and compares every coefficient. After F(T(x),x)=0, the right sides vanish; D is a formal unit, so the displayed identities follow. Symbolic derivation used the already installed SymPy runtime, but certificate replay does not depend on it.

Coefficient comparison in the differential identity gives, for n>=3,

    2(n+1)(2n+1)a_(n+1)
      =n(53-37n)a_n+(9n^2+27n-12)a_(n-1)
       +(193n^2-405n+212)a_(n-2)
       +279(n-1)(n-2)a_(n-3).

The four seeds are (a_0,a_1,a_2,a_3)=(1,0,2,3), directly from the retained coefficient definition. The leading coefficient is nonzero at every stated index, so the recurrence with these seeds determines this fixed sequence over K. P vanishes at the origin; no ordinary-point uniqueness theorem is being invoked for the differential equation.

## Completing a shifted block

For the retained block definition, allow an arbitrary fixed block weight s_m and put n=dM+s, 0<=s<d. Define

    c=sum(j=0..d-1) w_j(-r)^(d-1-j),
    h_s=sum(j=0..s) w_j(-r)^(s-j).

Grouping the original sum into complete blocks and its last partial block proves

    A_n=c sum(m=0..M-1) s_m q^m binomial(n,m)
                         *(-r)^(n-dm-d+1)
        +s_M q^M binomial(n,M)h_s.

An empty sum is zero. Every exponent in the complete-block sum is at least s+1, so the identity divides by no power of r and remains valid at r=0 with 0^0=1. It is an identity of the defining finite sums, not a fit. The displayed specializations use d=3:

| Record | r | q | s_m | c | (h_0,h_1,h_2) |
| --- | --- | --- | --- | --- | --- |
| KFOR-AK-15 | 1 | 1 | 1 | 1 | (1,0,1) |
| KFOR-AK-16 | 2 | 1 | 1 | 3 | (1,-2,3) |
| KFOR-AK-20 | 1 | 2 | 1 | 2 | (1,1,2) |
| KFOR-AK-31 | 1 | 1 | F_m+2^m | 1 | (1,0,1) |

Here F_0=0, F_1=1 and F_(m+2)=F_(m+1)+F_m. In particular, the r=0 single-residue shortcut must not be substituted for any of these nonzero-r definitions.

## Cubic equations for three shifted constructions

For records 15, 16 and 20 use T=x(1+qT^3), T(0)=0, and the retained expression

    G=W(T)/B, B=(1+rT)(1-3qxT^2).

B has constant term one. Their explicit polynomials M(x,G)=0 are the equations displayed in the corresponding library records. The certificate fixture gives all coefficients and a quotient U for each identity

    B^3 M(x,W(T)/B)=(T-x(1+qT^3))U(x,T).

The checker clears the denominator and compares integer-polynomial coefficients. Both sides are polynomial expressions; this does not require a numerical root choice. The derivatives M_y(0,1) are respectively 1,1,-9, so each constant-one formal branch is unique by the same coefficient induction. Common powers of x in the initial resultants were cancelled in the integral formal-series domain. The unreduced derivation and corrected normalization receipts are preserved separately; no inverse of x in K[[x]] is used in the final certificate.

## Repeated-root dyadic construction

For KFOR-AK-32, d=2,r=1,w=(1,1). Write Delta=(1-4qx^2)^(1/2), Delta(0)=1, and T=2x/(1+Delta). The retained unweighted expression simplifies exactly:

    H(q;x)=(1+T)/((1+T)(1-2qxT))=1/Delta.

The block weight m+1 applies 1+q partial_q before q=2 is substituted. Thus

    G(x)=(1-4x^2)/(1-8x^2)^(3/2).

The retained parity formula is a_(2m)=2^m(m+1)binomial(2m,m) and a_(2m+1)=0. Consecutive ratios on the even channel give

    (n+2)^2 a_(n+2)=8(n+4)(n+1)a_n, n>=0;
    a_0=1, a_1=0.

For odd n both sides vanish. No sequence value is divided out to establish the final equation. The nonzero leading coefficient and the two parity seeds determine the fixed sequence over K.

## Three fixed-object generating-function connections

Let A and B denote the source and target ordinary generating functions at offset zero. With the common ternary auxiliary series T=x(1+T^3), the retained formulas immediately give

    source15 -> target14: B=(1+T)A,
    source14 -> target16: (1+2T)(1+T+T^2)B=(1-T^2)A.

With T=x(1+T^4), source18 -> target17 gives B=(1+T+T^2+T^3)A. In all three cases T(0)=0, and every denominator used is a unit. The identities therefore hold at every coefficient, including index zero. They are not universal transfers between arbitrary recurrence solution spaces. In particular, the last relation does not invert masking for an arbitrary input sequence.

For d>=2 the same local formal coefficient-transfer argument, applied to the derivative of T=x(1+T^d), gives

    [x^n]T=(1/n)binomial(n,(n-1)/d)

when n>=1 and d divides n-1; the coefficient is zero otherwise. One may also obtain this by the formal residue substitution x=t/(1+t^d). The coefficient is integral because the auxiliary equation recursively constructs T over Z[[x]]. For d=3 it yields T=x+x^4+3x^7+..., hence the first relation has the coefficient form

    b_n=a_n+sum(3m+1<=n) binomial(3m,m)/(2m+1)*a_(n-3m-1).

For example, at n=4 the source15 values give b_4=a_4+a_3+a_0=1+2+1=4. At n=7, b_7=a_7+a_6+a_3+3a_0=6+10+2+3=21. The reader's worked rows use exact stored values and are checked before display. They illustrate the all-index derivation rather than proving it.

Sources: retained [construction catalogue](AUTHORED_KERNEL_CATALOGUE.md), [residue identities](AUTHORED_KERNEL_RESIDUES.md), [explicit reading formulas](AUTHORED_KERNEL_READING.md), [worked examples](ALGEBRAIC_KERNEL_EXAMPLES.md), and Sections 8–10 of [the weighted-block proof](CENTRAL_BINOMIAL_RECURRENCE.md). No external mathematical source or dependency download was required.
