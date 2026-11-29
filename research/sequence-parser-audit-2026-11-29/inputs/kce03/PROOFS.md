# KCE-03: exact guarded quadratic floors

Author: Komorebi P.

EXACT mathematical constructions under the stated guards; CONDITIONAL OEIS
source identification. Finite source comparisons do not prove label identity.

## KCE03-T01: signed quadratic floor

For integers A,B,C,D with C>=0 and D>0, put R=B^2*C and s=floor(sqrt(R)).
The principal real square root is used. Then

```text
floor((A+B*sqrt(C))/D) = floor((A+s)/D),       if B>=0;
floor((A+B*sqrt(C))/D) = floor((A-s-e)/D),     if B<0,
e = 0 if s^2=R, and 1 otherwise.
```

For any real t, integer A and positive integer D,
floor((A+t)/D)=floor((A+floor(t))/D). Indeed write A+floor(t)=D*q+r
with 0<=r<D; the remaining fractional part of t is in [0,1), so r plus
that fraction remains in [0,D). For B>=0, floor(B*sqrt(C))=s. For B<0,
floor(B*sqrt(C))=-ceil(sqrt(R))=-s-e. This proves both branches, including
negative A, B=0, C=0 and exact-square boundaries. Ceil(x)=-floor(-x).
If an integer denominator is everywhere negative, negate its numerator and
denominator first. The resulting formula uses only integer arithmetic and isqrt.

## KCE03-T02: guarded normal forms

Every compiled floor/ceiling argument has a normal form
(A(n)+B(n)*sqrt(C(n)))/D(n), where the four quantities are integer-valued
on every integer n>=o, C(n)>=0 and D(n)>0. These hypotheses are proved by
the recorded expression and domain certificates, not inferred from terms.

Addition and multiplication follow from (sqrt(C))^2=C. Distinct radicands are
combined only when their exact polynomial coefficient vectors or their literal
expression trees agree. A divisor E+F*sqrt(C) is rationalized by its conjugate;
the compiler requires E^2-F^2*C to be everywhere nonzero. That sufficient guard
also makes the divisor nonzero. Every internal divisor guard is retained before
any cancellation, so an undefined source expression cannot acquire a valid
model by cancellation. This test can reject a defined expression whose norm
vanishes; such a rejection is not an impossibility result.

For a nonradical argument P/Q with positive integer Q and P*Q>=0,
sqrt(P/Q)=sqrt(P*Q)/Q. Both sides are nonnegative and their squares agree.
Nested irrational radicals are outside this grammar. Nonnegative fixed integer
powers preserve the normal form by repeated multiplication. Variable powers
are accepted only for already nonradical integer numerators and denominators,
with a proved nonnegative integer exponent. Every preceding domain obligation
is preserved, including when the final exponent is zero.

The inherited integer-expression rules and exact finite differences certify
integer-valued polynomials. For a rational polynomial P of degree d,

```text
P(o+t) = sum_{j=0}^d Delta^j P(o) * binomial(t,j).
```

This identity holds as a polynomial. Integral finite differences prove integer
values for integer t>=0. Nonnegative finite differences prove P(o+t)>=0;
a positive constant coefficient proves strict positivity. Independently,
the square of a real integer expression is nonnegative. Inherited sufficient
expression lower bounds are used only after the expression's domain is checked.
For the displayed identity, Delta binomial(t,j)=binomial(t,j-1) for j>=1
and Delta binomial(t,0)=0 give the
claimed forward differences; agreement at t=0,...,d then identifies two
polynomials of degree at most d. For j>t the combinatorial binomial is zero.

## KCE03-T03: total integer models and source boundary

Apply T01 pointwise to each guarded normal form in T02. Each floor or ceiling
is a total integer-valued sequence on n>=o. The accepted outer arithmetic uses
the inherited guarded integer closure: sums, differences, products, nonnegative
integer powers, positive integer remainders and supported integer functions.
Any nonunit outer division needs a separate integer-valued polynomial proof;
an unproved quotient remains rational and is not admitted as an integer model.

The source parser accepts complete explicit declarations and a single literal
constant alias. A qualified start after the archived offset is rejected rather
than patched with stored initial terms. Unsupported alias chains, parents,
independent radical fields, transcendental constants and informal conditions
are rejected. Surrounding conjectural/empirical source contexts remain excluded.
Source labels, attributions, offsets and hashes are preserved. The formal model
construction is exact; its identification with an OEIS sequence is CONDITIONAL.

No Lean compilation, historical novelty or universal recurrence-space transfer
is claimed. The final finite audit scope and label union are separate executable
results in STATUS.json; they do not replace the arguments above. The inherited
integer-expression conventions and proofs are preserved in inputs/KCE01_PROOFS.md
and inputs/KCE02_PROOFS.md.
