# Reciprocal powers as connected coefficient formulas
Author: Komorebi P.

## Definitions and scope

Let K be a field of characteristic zero, N an integer at least two, and

    D_N(z) = sum(m>=0) (-1)^m z^(Nm)/(Nm)!.
    A_(N,r)(n) = (Nn)! [z^(Nn)] D_N(z)^(-r),  n>=0, r>=1.

These are the reciprocal constructions already retained in the authored
special-function registry and `tools/sequence_atlas.py`. The constant term of
D_N is one. Its inverse and every positive integer power of that inverse exist
uniquely as formal series. The local index n is compressed: its source Taylor
degree is Nn. There is no analytic convergence assumption.

## Exact product identity

For positive integers r,s and every integer n>=0,

    A_(N,r+s)(n)
      = sum(k=0..n) binomial(Nn,Nk) A_(N,r)(k) A_(N,s)(n-k).

Indeed D_N(z)^(-r) D_N(z)^(-s)=D_N(z)^(-(r+s)). Each series is supported
on powers divisible by N, since its defining denominator is a series in z^N
with unit constant term. In the coefficient of z^(Nn), the Cauchy product
therefore has precisely the terms z^(Nk) z^(N(n-k)), 0<=k<=n. Multiplying
by (Nn)! gives the displayed binomial factor. All coefficient sums are finite.
This proves the identity for all stated indices over K.

At n=0 both input values and the output are one. When r=s the two input roles
refer to the same sequence; they are still two factors. There is no factor of
one half, and the two terms with indices k and n-k are both present. For N=2,
r=s=1, the n=2 calculation is 5 + 6*1*1 + 5 = 16.

For the maintained slice N=2..16 and target power t=2..8, the reader records
the particular decomposition (r,s)=(t-1,1). This supplies 105 explicit formula
representations and 105 typed two-input connections on 120 existing records.
The definitions, IDs, offsets, stored values and source attributions are
retained. Other decompositions follow from the same identity but are not counted
as additional stored representations in this batch.

## Verification and interpretation

The independent checker expands the ordinary series

    H_N(u)=sum(m>=0) (-1)^m u^m/(Nm)!

over Q. It forms H_N(u)^t by multiplication, then obtains its inverse by
coefficient division and multiplies coefficient n by (Nn)!. This path does not
call the maintained reciprocal generator or use the product relation to produce
its target values. The bounded audit checks all 120 retained parameter records
at n=0..23 and all 105 product identities at those indices. Eight exact worked
rows per identity are checked separately before display.

Those finite checks are COMPUTATIONAL implementation evidence. The all-index
identity is established by the preceding formal Cauchy-product argument, with
EXACT scope and self-review only. No independent proof audit or Lean kernel
verification is claimed. No new OEIS identity, sequence distinctness, historical
novelty, modular inverse or universal linear solution-space transfer follows.
The two-input identities are excluded from searches for a path of one-input
directed relations; a missing additional input cannot be supplied by an arrow.
