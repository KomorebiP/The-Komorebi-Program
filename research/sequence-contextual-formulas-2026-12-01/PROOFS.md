# Contextual formulas and exact models of parsed expressions
Author: Komorebi P.

## SFA-08:T1 — scalar substitution (EXACT, scoped grammar)

Let n range over integers n >= N, with N the maximum of the retained integer
sequence offset and the literal lower bound (increase a strict bound by one).
The expression language has rational constants, n, scalar names, arithmetic,
integer powers, positive integer remainder, and the explicitly supported
functions floor, ceil, binomial, factorial, Fibonacci and rational square root.
Operations have their usual partial domains. Evaluation is strict: every
operand must be defined, even in 0*g or g^0. No binders or implicit functions
are present. Syntax is fully consumed; unsupported prose is rejected.

Suppose each scalar name has exactly one definition, their dependency graph
is acyclic, every referenced name is defined, and every declared name is used
transitively by the main expression. Recursively substituting fresh copies of
the definitions preserves both the value and the domain of the expression.
Proof: order the dependency graph topologically. Each substitution replaces a
scalar by its defining expression under the same n. Structural induction on
the surrounding strict expression preserves definedness and value. There are
no binders, so capture cannot occur. Iterating the finite order proves the
claim. This is an identity of these definitions, not an OEIS identity theorem.

Parser precedence is factorial, right-associated powers, unary signs,
left-associated multiplication/division (including implicit multiplication),
then addition/subtraction. Thus -2^2=-4, 2^3^2=512 and 2/3n=(2/3)*n.
Finite arithmetic is over Q. In this release square roots must be rational;
unsupported irrational expressions are deferred rather than approximated.
Binomial top indices must be nonnegative integers; a lower index outside
0..top returns zero. 0^0=1, while negative powers of zero are undefined.
Remainder has positive integer modulus and values in 0..modulus-1.

## SFA-08:T2 — phase algebra (EXACT for accepted expressions)

Fix integers N, q>=1 and 0<=r<q. Substitute n=N+r+qt, t>=0.
The independent checker represents an expression as a finite sum

    sum_c P_c(t) c^t,  with P_c in Q[t] and c a nonzero integer.

Constants and n have such forms. Sums and products preserve this class by
polynomial arithmetic and c^t d^t=(cd)^t. Division is permitted only by a
verified nonzero phase constant. Every child is checked before an enclosing
operation, including zero multiplications and zero powers.

For floor/ceil the checker requires a polynomial whose nonconstant
coefficients are integers. Its nonconstant part is integer-valued on integer
t, so only its constant coefficient needs rounding. For remainder it requires
integer coefficients, positive modulus M, and every nonconstant coefficient
divisible by M; hence the remainder is the constant coefficient modulo M.
For binomial(A+Bt,k), it verifies integral A,B>=0 and fixed 0<=k<=10;
the falling-product polynomial divided by k! agrees for all t>=0, including
top<k. Constant binomials are evaluated directly. Nonconstant factorial,
Fibonacci and square root are outside this phase grammar.

Integer polynomial powers use closure; nonzero integer constant bases to
integral affine exponents use a^(A+Bt)=a^A(a^B)^t. Negative A is allowed in Q,
and a!=0 is essential. Every accepted branch has its domain checked by these
rules. Resource limits narrow the implementation and are not impossibility
results. The producer proposes periods and degree bounds; the checker derives
all phase polynomials from the AST without importing those producer rules.

## SFA-08:T3 — rational generating function and recurrence (EXACT)

Let f be a parsed expression accepted by T2 for all q residues. Suppose each
phase coefficient P_c has degree < e_c, with e_c a positive integer. Define

    b(m)=f(N+m), m>=0,
    Q(x)=product_c (1-c*x^q)^e_c, H=degree Q.

On each residue, E^q acts as t->t+1. The operator (E^q-c) sends
P(t)c^t to c^(t+1)(P(t+1)-P(t)), lowering its polynomial degree. Its e_c-th
power kills that component. These constant-coefficient factors commute, so
their product kills every component on every residue, for all m>=0.
Equivalently, if Q(x)=sum_j q_j x^j, then

    sum(j=0..H) q_j b(m-j)=0 for all m>=H.

Set p_i=sum(j=0..i) q_j b(i-j), 0<=i<H, and P(x)=sum_i p_i x^i.
Formal multiplication in Q[[x]] gives Q(x)B(x)=P(x), where
B(x)=sum(m>=0)b(m)x^m. Since q_0!=0, division and recurrence solution from
the first H values are unique. Multiplying P,Q by a common nonzero rational
scalar does not change B. The checker verifies the factored Q, every phase
degree, the first H values from its own phase forms, and all numerator
identities. Q is prescribed structurally, not fitted to source terms.

No minimal denominator or recurrence order is asserted; zero and cancelling
expressions can have redundant factors. This theorem concerns exactly f on
its retained starting domain. It is not a universal solution-space transfer,
a modular decoder, or a proof that OEIS has the same all-index sequence.

## Source evidence (COMPUTATIONAL and CONDITIONAL)

The read-only full scan pins the original Stage22 SQLite bytes by SHA-256.
Each lead retains its owner, physical source lines, original connected block,
archived offset, literal condition, local definitions, attribution and source
record SHA. The retained subset includes all formula rows of each accepted
owner, so context guards can be replayed without the whole database.
Uncertainty and unconsumed condition headers cause deferral, including headers
across physical gaps. We do not invent line adjacency or erase qualifiers.

The candidate must agree with 20..24 original integer source values at N,
including 12 initial checks and 8..12 holdout checks. A separate postfix
arithmetic interpreter compares the original aliases, substituted AST and
source values. This is finite corroboration, not proof of external identity.
The parser is derived from KPA-01 and reused by the source audit, not an
independent parser. The phase algebra checker is an independent algorithm.
Both checkers are same-agent work, not independent human review.

No historical novelty, new OEIS admission, kernel-verified Lean result,
catalogue exhaustiveness or additional billion-scale endpoint count is claimed.
