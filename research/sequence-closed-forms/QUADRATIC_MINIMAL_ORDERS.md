# Exact orders for quadratic weighted central-binomial Hankel determinants

Author: Komorebi P. Checkpoint: SEQ-QO-2026-11-29-001.
Parent: final edition 1.0, e980df445745b365b08f47eef889105f596b39ce.
Status: proved as written in a separate project self-review; see QUADRATIC_MINIMAL_ORDERS_REVIEW.md.
Independent review, novelty and formalization are unassessed.

## 1. An all-parameter decision rule

Let K be any characteristic-zero field and let a,b,c belong to K. Define
\[
 P(m)=a+bm+cm(m-1),\qquad
 \mu_{2m}=P(m)\binom{2m}{m},\quad \mu_{2m+1}=0,
 \qquad W_N=\det(\mu_{i+j})_{0\leq i,j<N},\quad W_0=1.
\]
The order below is the minimal eventual scalar constant-coefficient order.
Order zero means eventual vanishing. Let Gamma(X) be the monic degree-nine
polynomial of Theorem K, recalled explicitly in section 5 below. Put
\[
 D(z)=z^{63}\Gamma(z^{-1})^7,\qquad
 H(z)=\sum_{j=0}^{63}\left(\sum_{i=0}^{j}D_iW_{j-i}\right)z^j,
 \quad D_i=[z^i]D.
\tag{O1}
\]
Missing coefficients D_i are zero. In particular D(0)=H(0)=1 even when
the degree of D drops. Let C=gcd(D,H), normalized by C(0)=1, and let
\[
 U=H/C,\qquad V=D/C,\qquad d=\deg V.
\tag{O2}
\]

**Theorem O.** The minimal eventual order of W_N is d. Its monic minimal
annihilator is \(X^dV(X^{-1})\). It holds for every \(N\ge1\); \(W_0\) remains separate.
Thus the rule uses at most 64 defining determinants and polynomial gcds of
degree at most 63, with no root choices or parameter exclusions.

**Proof of the decision rule.** Theorem K gives Gamma(S)^7 W_N=0 for N>=1.
Consequently the coefficient of z^(N+63) in D(z) sum(W_j z^j) vanishes for
every N>=1. Therefore the formal generating function is exactly H/D=U/V.
All divisions are allowed because the constant terms equal one.

Any eventual monic order-e recurrence gives a reversed polynomial E with
E(0)=1 and degree at most e, for which E U/V is a polynomial. Since U,V are
coprime, V divides E. Hence e>=deg(V). Conversely V times the generating
function is a polynomial, so its reciprocal gives an eventual recurrence
of order deg(V). This includes d=0 and proves minimality and uniqueness.

If \(a\ne0\), \(\Gamma(0)=-512a^9\) is nonzero, so \(\deg D=63\). Cancellation then gives
deg(U)<=deg(V), proving the stated start index. If a=0, section 3 gives an
explicit minimal annihilator from N>=1 in every case. Uniqueness identifies
it with the reciprocal of V, completing the start-index assertion.

This is a finite algebraic decision rule, not a short root-stratum table on
a*c!=0. A faster uniform description by root multiplicities and spectral
collisions remains a separate objective.

## 2. An elementary minimality fact

For distinct nonzero bases lambda_i, a nonzero exponential polynomial
sum_i p_i(N) lambda_i^N has monic minimal annihilator
product_i (X-lambda_i)^(deg(p_i)+1), over a splitting field of characteristic
zero. To see this, S-mu preserves the degree and nonzero leading coefficient
of a branch with base lambda!=mu, while S-lambda takes one forward difference
and lowers its degree by one. Isolate each branch by killing the others.
A nonzero polynomial cannot vanish at all sufficiently large integers in
characteristic zero. Thus every stated root multiplicity is necessary and
sufficient. When the resulting polynomial has coefficients in K, the same
minimal order holds over K: every K-recurrence also holds over the extension,
and the displayed K-polynomial supplies the matching upper bound.

## 3. The complete boundary a=0

The following table is exhaustive, with its rows read in order.

| Condition on b,c | Minimal order | Monic minimal annihilator |
|---|---|---|
| \(b=c=0\) | 0 | \(1\) |
| \(b=0,\ c\ne0\) | 7 | \((X-24c)^7\) |
| \(b\ne0,\ c=0\) | 3 | \((X+4b)^3\) |
| \(b\ne0,\ 3c=2b\) | 15 | \((X-4b)^8(X+4b)^7\) |
| \(b\ne0,\ c\ne0,\ 3c\ne2b\) | 21 | \(((X+4b)(X^2+(8b-24c)X+16b^2))^7\) |

All recurrences in the table hold for N>=1.

### 3.1. Reduction to two transformed roots

The variable z in this section is a local root parameter, distinct from the
generating-function variable used in section 1.

Use Theorem K's formal functional nu[f]=[x^(-1)]f(x)(x^2-4)^(-5/2).
For a=0 the moment functional is (2b(x^2-4)+12c)nu. When b!=0, put
\[
 r^2=4-6c/b,\qquad r=z+z^{-1},\qquad \lambda=-4b.
\]
For generic r the polynomial multiplier is 2b(x-r)(x+r). The same augmented-
Vandermonde expansion as in K.3, now with two added roots, gives
\[
 W_N=(-2b)^N H_N(\nu)\,p_N(r)p_{N+1}(r)/r\quad(N\ge5).
\tag{O3}
\]
Indeed the evaluation determinant at (r,-r) divided by their Vandermonde
is (-1)^N p_N(r)p_{N+1}(r)/r. Define
\[
 \begin{aligned}
 \ell_n(z)&=(n-3)(n-4)-2n(n-4)z^{-2}+n(n-1)z^{-4},\\
 P_n(r)&=z^n\ell_n(z)+z^{-n}\ell_n(z^{-1}).
 \end{aligned}
\]
K.2 and K.3 give P_n=(n-3)(n-4)p_n for n>=5 and
\[
 \frac{H_N(\nu)}{(N-3)(N-4)(N-2)(N-3)}
 =\frac{2^{N-5}(N-1)(N-2)}{144}.
\]
Thus
\[
 W_N=\frac{\lambda^N(N-1)(N-2)}{4608r}P_N(r)P_{N+1}(r).
\tag{O4}
\]
This identity also holds for N=1,2,3,4. The first two values vanish;
P_3=12r, P_4=24 and P_5=2r(r^4-10r^2+30) give
\[
 W_3=-8b^3,\qquad W_4=96b^2(b^2+2bc+6c^2),
\]
which are the direct defining determinants. P_n(r) is a polynomial in r,
as follows from symmetric Laurent powers; its parity is n. Therefore the
product in (O4) is divisible by r, and its specialization at r=0 is an
algebraic polynomial quotient, requiring no analytic limit.

### 3.2. Three distinct bases

Suppose \(r^2\) differs from zero and four. Expanding (O4) gives three bases
lambda*z^2, lambda, lambda*z^(-2), each with a polynomial coefficient of
degree exactly six. For the outer bases the leading coefficients before
the factor (N-1)(N-2) are z(1-z^(-2))^4 and its inverse counterpart,
divided by 4608r; they are nonzero. For the middle base the leading term
is r(1-z^(-2))^2(1-z^2)^2 before division by 4608r, also nonzero.
The three bases are distinct: z^2=1 would give r^2=4, and z^2=z^(-2)
with z^2!=1 would give r=0. Their characteristic polynomial is
\[
 (X+4b)(X^2+(8b-24c)X+16b^2).
\]
Section 2 proves exact order 21 and the final row of the table.

### 3.3. Endpoint c=0

Here r^2=4, and substitution z=1, r=2 gives P_n=24 for every n.
Consequently
\[
 W_N=\lambda^N(N-1)(N-2)/16\quad(N\ge1).
\tag{O5}
\]
The degree-two coefficient is nonzero, so the exact order is three.

### 3.4. Confluent root 3c=2b

Now r=0. With i^2=-1, direct differentiation of P_n at r=0 gives
\[
 P_n(0)=8i^n(n-1)(n-3)\quad(n\text{ even}),\qquad
 P_n'(0)=4i^{n-1}n(n-2)(n-4)\quad(n\text{ odd}).
\]
For example, dz/dr=1/2 at z=i; inserting the displayed ell_n gives these
identities. The other value in each parity vanishes. Define polynomials
\[
 E(n)=(n+1)(n-1)^3(n-2)(n-3)^2,\qquad
 O(n)=-n^2(n-1)(n-2)^3(n-4).
\]
Specializing the polynomial quotient in (O4) therefore gives
\[
 W_N=\begin{cases}
 \lambda^N E(N)/144,&N\text{ even},\\
 \lambda^N O(N)/144,&N\text{ odd}.
 \end{cases}
\tag{O6}
\]
Equivalently,
\[
 W_N=\lambda^N(E(N)+O(N))/288
       +(-\lambda)^N(E(N)-O(N))/288.
\]
The degree-seven terms cancel in E+O, whose degree-six coefficient is one.
The polynomial E-O has degree seven and leading coefficient two. The two
bases are nonzero and distinct. Their required multiplicities are seven
and eight, proving exact order 15 and its stated annihilator.

### 3.5. Constant multiplier b=0

When c!=0, W_N=(12c)^N H_N(nu), so K.2 gives
\[
 W_N=\frac{(24c)^N}{4608}(N-1)(N-2)^2(N-3)^2(N-4)
 \quad(N\ge1).
\tag{O7}
\]
The formula vanishes at N=1,2,3,4, as do their defining determinants, and
has a nonzero degree-six coefficient. Thus its exact order is seven.
The remaining zero multiplier gives W_N=0 for N>=1 and order zero.

## 4. An implementation using only small gcd divisors

Let J(z)=z^9 Gamma(z^(-1)), with trailing zero coefficients removed, so
D=J^7. Starting with H_0=H, repeat seven times:
\[
 C_j=\gcd(H_{j-1},J),\qquad H_j=H_{j-1}/C_j.
\]
Normalize every C_j at zero. Then C=product(C_j) is gcd(H,D). For each
irreducible f with multiplicities h in H and m in J, the seven steps remove
min(h,7m) copies. This proves equivalence to (O2), even when J has repeated
roots or its degree drops. Each gcd can first reduce H modulo J, whose
degree is at most nine.

The rational-input implementation clears a common denominator L. It computes
the generating function for L^N W_N. If A_int is its monic degree-d minimal
annihilator, the original annihilator is L^(-d) A_int(LX). Integer Bareiss
determinants are split into the even/odd row-index blocks, with row and column
permutations applied together. No determinant sign is introduced by this split.

## 5. The pinned uniform polynomial and scope

For completeness, the polynomial used in (O1) is
\[
 \begin{aligned}
 A&=4a^2,&p&=-8a+8b-24c,&q&=24a^2-32ab-96ac+16b^2,\\
 g(X)&=X^4+pX^3+qX^2+ApX+A^2,\\
 k(X)&=X^4+4(b-2a)X^3+(24a^2-16ab+48ac)X^2
          +16a^2(b-2a)X+16a^4,\\
 \Gamma(X)&=(X-2a)g(X)k(X).
 \end{aligned}
\]
This note relies on the written all-parameter proof of Theorem K. Finite
checks below validate its implementation and selected algebraic leaves;
they do not replace that dependency or establish historical novelty.
The closed table is complete on a=0. Formula (O2) determines every remaining
point, while a shorter collision-based stratification and higher families
remain separate research objectives. Final edition 1.0 is preserved unchanged.
