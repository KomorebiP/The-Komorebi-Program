# Residue formulas and declared construction relationships
Author: Komorebi P.

These additions extend the existing authored-kernel records. Their original
terms, three source representations, offsets and evidence grades are retained.
They add 39 representations and 15 named relationships between fixed library
definitions. They make no new OEIS identity, novelty or distinctness claim.

## Direct residue values

The retained [weighted-block proof](CENTRAL_BINOMIAL_RECURRENCE.md), Section 9,
defines A_n by the finite sum with factor (-r)^(n-k). At r=0 only k=n
contributes, including at exponent zero. Thus, for integers d>=1, m>=0,
0<=j<d, and characteristic-zero parameters q,w_j,

    A_(dm+j) = w_j q^m s_m binomial(dm+j,m).

For independent residue weights replace w_j s_m by s_j(m). Every n>=0
has exactly one decomposition n=dm+j. This proves the 15 added direct
residue formulas, including zero weights, Fibonacci/Lucas/Pell seeds,
polynomial factors and the indicator selecting block numbers divisible by
three. Use 0^0=1. All stored specializations have integer parameters.

## Regular recurrences on each residue

Work over a field K of characteristic zero. Let d>=1 and 0<=j<d be
integers, and let q,w be in K. Suppose h>=1 and

    s_(m+h) = sum(ell=0..h-1) c_ell s_(m+ell),  m>=0.

Define C_m=binomial(dm+j,m), B_m=w q^m s_m C_m, and

    U_m = product(t=1..d) (dm+j+t),
    L_m = (m+1) product(t=1..d-1) ((d-1)m+j+t),
    R_m = U_m/L_m.

The finite products have value one when empty. Factorial cancellation gives
C_(m+1)=R_m C_m. Each L_m is a positive integer, hence nonzero in K. For
all m>=0,

    B_(m+h) = sum(ell=0..h-1) c_ell q^(h-ell)
              product(t=ell..h-1) R_(m+t) B_(m+ell).

Proof: multiply the recurrence for s by w q^(m+h) C_(m+h) and use
C_(m+h)/C_(m+ell)=product(t=ell..h-1)R_(m+t). This reasoning divides
neither by q, w, nor any s_m or B_m. In particular it includes zero sources,
zero residue weights and zero initial values. The h initial values are
B_i=w q^i s_i binomial(di+j,i), 0<=i<h.

Equivalently, multiply the displayed recurrence by product(t=0..h-1)L_(m+t).
The coefficient of B_(m+ell) becomes

    c_ell q^(h-ell) product(t=ell..h-1)U_(m+t)
    * product(t=0..ell-1)L_(m+t).

This is a polynomial-coefficient identity. The implementation uses this
denominator-cleared form with exact division and checks zero remainder.
The displayed rational recurrence is regular at every stated local index
over K. Its denominators need not be units after modular reduction; no
modular uniqueness or semantic-transfer completeness is inferred.

The catalogue uses these fixed weight recurrences (coefficients ascend from
s_m to s_(m+h-1)):

| Weight | c | Seeds |
| --- | --- | --- |
| 1 | (1) | (1) |
| m+1 | (-1,2) | (1,2) |
| m | (-1,2) | (0,1) |
| m^2 | (1,-3,3) | (0,1,4) |
| m(m-1) | (1,-3,3) | (0,0,2) |
| F_m | (1,1) | (0,1) |
| L_m | (1,1) | (2,1) |
| P_m | (1,2) | (0,1) |
| [3 divides m] | (1,0,0) | (1,0,0) |

The two-channel construction uses Fibonacci seeds on residue zero and Lucas
seeds on residue one. These are given recurrences, not minimal-order claims
on residues or consecutive source indices.

## Explicit kernel forms

For KFOR-AK-03, Phi(t)=(1+t)^3, so coefficient extraction is binomial(3n,n).
For KFOR-AK-04, the coefficient of t^n in (1+t+t^2)^n is

    T_n = sum(k=0..floor(n/2)) n!/(k!^2 (n-2k)!).

The factorial identity (-n)_(2k)=2^(2k)(-n/2)_k((1-n)/2)_k
identifies this with the terminating 2F1(-n/2,(1-n)/2;1;4). The upper
parameter that is a nonpositive integer terminates at floor(n/2); lower
(1)_k=k! is never zero. No analytic convergence statement at argument 4
is needed.

For KFOR-AK-05, multinomial expansion of (1+t^2+t^3)^n gives

    sum(2u+3v=n; u,v>=0) n!/(u! v! (n-u-v)!).

The constraint implies u+v<=n, so all factorials are defined.

For KFOR-AK-06, the coefficients of (1+t+t^2)^n are palindromic. The
sum through the middle coefficient is (3^n+T_n)/2. Thus its generating
series is

    (1/(1-3x) + 1/sqrt(1-2x-3x^2))/2.

To check the square root formally, T=x(1+T+T^2) implies
(1-x-2xT)^2=1-2x-3x^2. Its constant term is one, fixing the branch.

## Finite corrections and the even specialization

For KFOR-AK-29 the retained Example 29 gives G=N(x)/(1+x)^2 with
N=1+2x+2x^2+7x^3+12x^4+16x^5+8x^6. Direct polynomial multiplication shows

    N = 1+3x + (1+x)^2(-x+4x^2+8x^4).

Since sum(n>=0)(-1)^n(1-2n)x^n=(1+3x)/(1+x)^2, its full-index formula is

    a_n=(-1)^n(1-2n)-[n=1]+4[n=2]+8[n=4],  n>=0.

Dropping those finite corrections would only give the tail at n>=5.

For KFOR-AK-32, retained Example 32 gives
G=(1-4x^2)/(1-8x^2)^(3/2), on the formal branch normalized to one.
The binomial expansion yields zero odd coefficients. For m>=1 the even
coefficient is

    8^m (3/2)_m/m! - 4*8^(m-1)(3/2)_(m-1)/(m-1)!
    = 2^m(m+1) binomial(2m,m).

The same last expression equals the constant coefficient one at m=0.

## Declared relationships

The machine-readable relationships use explicit library IDs and index maps.
They are not inferred from lexical mentions or shared A-numbers. The source
KFOR-CF-CB-0 is its defined sequence binomial(n,floor(n/2)), independently
of any external sequence identification.

Eight targets are weights or masks of that source: KFOR-AK-12,13,22,24,26,
28,30,32. The ternary source KFOR-AK-14 gives its residue-zero section
KFOR-AK-03 and its weighted/masked targets KFOR-AK-21,23,25,27. The
quaternary source KFOR-AK-17 gives its residue-zero mask KFOR-AK-18.
Finally KFOR-AK-04 gives the affine formula for KFOR-AK-06 proved above.
These are 15 declared relationships, with no census or novelty inference.

Every equality concerns the stated fixed constructions. Sampling and masks
discard source values, and the affine formula includes its 3^n term. They
are not automatically rational multipliers or universal solution-space
transfer certificates. The original rational/modular endpoint censuses are
unchanged.
