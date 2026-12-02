# Binomial transforms of recurrence channels
Author: Komorebi P.

These are authored constructions and derivations for the maintained library.
The elementary recurrence and binomial-transform machinery is classical;
historical novelty and global distinctness are unassessed. No OEIS identity,
modular admission, optimal order or universal recurrence-space transfer is claimed.

## SFA-11:T1 — definition and rational generating function

Let K be a field of characteristic zero, d>=1 an integer, and
r,q,u,v,w_j,alpha_j,beta_j in K for 0<=j<d. For each channel define

    h_j(0)=alpha_j, h_j(1)=beta_j,
    h_j(m+2)=u*h_j(m+1)+v*h_j(m), m>=0.

For k=dm+j with m>=0 and 0<=j<d put c_k=w_j*q^m*h_j(m), using 0^0=1.
For every n>=0 define

    a_n(r)=sum(k=0..n) binomial(n,k)*(-r)^(n-k)*c_k.

The binomial index is k. This is a different definition from the earlier
weighted kernel blocks, which use binomial(n,floor(k/d)); their records and
proofs are retained unchanged.

Write s=1+r*x. The ordinary generating function A_r(x)=sum(n>=0)a_n(r)x^n is
P(x)/Q(x), where

    Q(x)=s^(2d)-u*q*x^d*s^d-v*q^2*x^(2d),
    P(x)=sum(j=0..d-1) w_j*x^j*s^(d-j-1)
            *(alpha_j*s^d+(beta_j-u*alpha_j)*q*x^d).

Proof. The recurrence and its two seeds give

    sum(m>=0) h_j(m)t^m =
      (alpha_j+(beta_j-u*alpha_j)t)/(1-u*t-v*t^2).

Thus C(z)=sum(k>=0)c_k z^k is the sum over j of
w_j*z^j*(alpha_j+(beta_j-u*alpha_j)*q*z^d)
/(1-u*q*z^d-v*q^2*z^(2d)). Its denominator has constant term one.
For fixed k, the formal binomial series identity is

    sum(n>=k) binomial(n,k)*t^(n-k) = (1-t)^(-k-1).

It follows, for example, by induction on k using the finite hockey-stick
identity for binomial coefficients; no analytic interchange is required.
Every coefficient in the double sum has finitely many summands. Consequently
A_r(x)=C(x/s)/s. Substitution and multiplication by s^(2d) give the displayed
P,Q. The exponent d-j-1 is nonnegative. All cancelled powers of s are units,
since s(0)=1; no inverse of x, r, q, a seed or a sequence value is used.
In particular the proof includes r=0, q=0, zero weights, zero seeds,
u=v=0, repeated characteristic roots and negative integer parameters.

## SFA-11:T2 — full-index recurrence and integer specializations

The displayed polynomials have Q(0)=1, degree Q<=2d and degree P<=2d-1.
Extend their coefficient arrays by zero. Formal multiplication gives

    a_n + sum(ell=1..min(n,2d)) Q_ell*a_(n-ell) = P_n, n>=0.

Therefore, for every n>=2d,

    a_n = -sum(ell=1..2d) Q_ell*a_(n-ell).

The first 2d defining values and this regular recurrence determine the same
fixed sequence uniquely by induction. Cancellations in P/Q may reduce its
denominator degree; 2d is a safe start/order bound, not a minimality claim.
For integer parameters the defining finite sums and all recurrence operations
are integral. The identity is full-index from zero, with no omitted transient.

## SFA-11:T3 — connections between shifts

Keep d,q,u,v,w,alpha,beta fixed and let r_1,r_2 be any scalars in K. Then

    a_n(r_2)=sum(k=0..n) binomial(n,k)*(r_1-r_2)^(n-k)*a_k(r_1), n>=0.

Proof. Substitute the defining finite sum for a_k(r_1), use
binomial(n,k)binomial(k,i)=binomial(n,i)binomial(n-i,k-i), and apply the finite
binomial theorem to the inner sum. Its factor is
((r_1-r_2)-r_1)^(n-i)=(-r_2)^(n-i), giving the original definition for r_2.
Reversing r_1,r_2 gives the inverse identity. These are identities between the
declared fixed constructions, not a completeness or admissibility result for
arbitrary recurrence solution spaces. No external sequence label is inferred.

## Catalogue and exact tools

The finite slice SFA11-RC-01 through SFA11-RC-12 contains six pairs of
unshifted/shifted choices: Jacobsthal-type, Pell-type, signed periodic,
repeated-root, asymmetric and finite-memory channels. Each record retains all
parameters and 24 exact values. Four representations and two directed shift
connections per pair are supplied. Record counts, representation counts,
canonical rational functions and external labels have different units.

The browser supports integer parameters from -12 to12, d=1..8, and windows
of at most64 values within n=0..127, with exact BigInt arithmetic and resource
caps. The theorem itself is not restricted to this finite tool range.
Finite verification compares independent rational-series expansion, defining
sums, browser calculations and adversarial mutations. It illustrates and
checks the implementation of the separate all-index proofs above.

Reproduce with Python 3.10+ and Node.js24:

    python -B tools/check_sequence_recurrence_channels.py --output channels-audit.json
    node --test tools/test_sequence_recurrence_channels.mjs

No external mathematical source or dependency download was needed for this
derivation. Existing source attributions and predecessor archives are preserved.
