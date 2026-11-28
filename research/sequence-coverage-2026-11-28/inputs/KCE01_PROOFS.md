# KCE-01 compiler theorems

Author: Komorebi P.

These are exact statements about the declared mathematical models. Identifying
one of these models with an OEIS label remains CONDITIONAL on the archived
declaration, its scope, and the recorded index convention. Stored terms test an
interpretation; they do not prove that identity for every index. Proof review is
same-agent adversarial self-review. No historical novelty or formal-kernel claim
is made.

## KCE-T01: total integer expressions and finite triangular sums

Let o be a nonnegative integer. Suppose every referenced parent is a total
integer-valued sequence on its recorded domain. Every expression assigned type
Z by `expressions.validate` defines an integer at every integer n >= o. This
assertion concerns the mathematical expression, independently of evaluator caps.

Proof. Induct on the expression tree. Integer constants and n are integral;
addition, subtraction, multiplication and negation preserve integrality. A power
has an integral nonnegative exponent, and modulo has an integral positive
divisor. Rational intermediate expressions have type Q. Each division is guarded
by a proof that its denominator is nonzero throughout the domain. Floor and
ceiling therefore produce integers. The supported arithmetic functions have
their usual exact integer definitions, with positive arguments for divisor
functions and nonnegative arguments for factorial, Fibonacci, Catalan, square
root floor, and binomial. Here binomial(t,k)=0 for k>t>=0.

A polynomial denominator guard translates P(n) into P(o+t). Nonnegative
coefficients, with positive constant term when strict positivity is required,
prove the guard for all t>=0. The other accepted positivity rules are products
of already proved nonnegative/positive quantities, factorials, and powers of
positive constants. Lower bounds for parent values are inherited hypotheses,
and only nonnegative products are multiplied as lower bounds. A parent index
is itself a total integer expression whose lower bound is at least the parent's
offset. Hence every parent application lies in its actual domain.

For a rational polynomial P, the compiler derives its exact coefficients from
the expression and computes the forward differences at o through its degree d.
The polynomial identity

    P(o+t) = sum_{j=0}^d Delta^j P(o) * binomial(t,j)

shows that integer Newton coefficients imply integer values for all t>=0.
These are symbolic polynomial differences, not a fit to archived sequence terms.
Divisions assigned type Z use this identity in addition to denominator guards.

The finite-sum extension has constant integer L>=0 and c, and sums an integral
body over L<=k<=n+c. Empty sums are zero. On a nonempty triangular domain, write
an affine argument as A*n+B*k+C and set n0=max(o,L-c). Its values at the k
endpoints are A*n+B*L+C and (A+B)*n+B*c+C. If both slopes are nonnegative and
both values at n0 are at least the required bound, every value is at least that
bound. This proves every accepted summand argument, index, exponent, and divisor
guard. Finite addition preserves integrality. Products with a prefactor are
handled by the preceding expression induction. QED.

Elementary parent constructions used here are divisor count/sum and Catalan
numbers. Divisor count/sum are finite integer sums on positive integers. Catalan
integrality follows from

    C(n) = binomial(2*n,n) - binomial(2*n,n+1), n>=0.

Their attachment to the archived parent labels is still conditional. Other
parent-model theorems are inherited from the pinned predecessor proofs; they
are not re-proved by this delta's finite parent checks.

## KCE-T02: causal recurrence existence and uniqueness

Fix an offset o, a finite integer prefix a(o),...,a(t-1), and a recurrence
a(n)=E(n,a(n-l_1),...,a(n-l_r),parents) for n>=t, where every self-reference has
constant lag 1<=l_j<=24 and t>=o+max(l_j). Suppose E passes KCE-T01 on this
domain. Then there is exactly one total integer sequence extending the prefix
and satisfying the recurrence.

Proof. At n=t all referenced self-values lie in the prefix. At each subsequent
n they have already been defined because their indices are smaller than n and
at least o. KCE-T01 supplies an integer right side. Induction constructs the
sequence and, at the same time, proves uniqueness. If a nonnegative self-value
bound is needed, the compiler separately checks every initial value and proves
that E has lower bound zero. Induction then establishes that invariant before
it is used to justify an exponent or function argument. QED.

The source's explicit lower range is retained; otherwise the first usable
index is o+maximum lag. Initial values are carried as model parameters. A source
initial declaration must agree with those parameters. Source terms used as
initial conditions are not counted as recurrence checks: every admission has at
least five further positions, and the final delta has 441 such positions.
No recurrence coefficient is inferred from numerical values.

## KCE-T03: integral formal generating functions

For an ordinary generating function P(x)/Q(x) with P,Q in Z[x] and Q(0)=1,
there is a unique series A in Z[[x]] satisfying Q*A=P. Comparing coefficients
gives a triangular recurrence with integer coefficients and leading coefficient
one. This proves existence, uniqueness and integrality by induction. Rational
syntax normalization is performed in Q(x); any common zero monomial is removed
before checking regularity at the origin. A mathematical-index deletion of o
coefficients is the exact identity

    local_A(x) = (A(x)-sum_{j<o} a(j)*x^j)/x^o.

Local versus mathematical indexing is recorded as a source convention. Checking
which recorded convention matches the finite window does not prove source
identity or resolve all possible conventions.

For exponential generating functions, define the integer Hurwitz ring

    H_Z = {sum_{n>=0} a_n*x^n/n! : a_n in Z}.

Products are integral because their coefficients are
sum_k binomial(n,k)*a_k*b_(n-k). If a_0=1 or -1, the same triangular coefficient
equations give an inverse in H_Z. A rational polynomial belongs to H_Z whenever
each ordinary coefficient p_n satisfies n!*p_n in Z; this is checked exactly.

If H belongs to H_Z and H(0)=0, then H^m/m! belongs to H_Z for every m>=0.
Indeed its n-th coefficient sums over partitions of an n-element labelled set
into m nonempty unordered blocks, weighting a block of size j by the integer
h_j. This finite interpretation also permits signed weights. It directly proves
integrality. Equivalently the coefficient formula groups ordered block sizes by
their multiplicities, yielding the corresponding integer partition counts.

Consequently exp(H), sin(H), cos(H), sinh(H), and cosh(H) belong to H_Z: each
coefficient is a finite integer combination of the divided powers. The inverse
unit rule then gives sec, sech, tan, and tanh. If F(0)=1 and F belongs to H_Z,
put H=F-1; the identity

    log(1+H) = sum_{m>=1} (-1)^(m-1)*(m-1)! * H^m/m!

proves integral exponential coefficients of the formal logarithm. Negative
integer powers require a unit constant. These arguments prove all rules in
`egf_sources.certify`. Analytic convergence is neither needed nor asserted.

The EGF convention here is a(n)=(stride*n)!*[x^(stride*n)]F(x) at the recorded
mathematical n. Stride two is admitted only for the exact explicit phrase
"even powers only" and offset zero. A subsequence of integral coefficients is
integral. Evaluator coefficient limits affect execution, not the theorem.

## KCE-T04: dependency closure and distinct-label census

Let B be the fixed set of 88,646 predecessor labels. Each new expression may
refer only to an already available parent; recurrence self-edges are handled
separately by KCE-T02 and must have strict positive lag. The admission order
therefore gives an acyclic graph after recurrence self-edges are removed.
Induction along that order, applying KCE-T01--T03, defines a total integer
mathematical model for each new label. This conclusion is conditional on the
explicit source-identification hypotheses and any inherited parent theorem.

The final file `data/new_ids.json` contains 128 distinct integers, disjoint from
B. Hence the union has 88,774 labels in the fixed 401,918-label population.
This set calculation counts labels. It does not count formulas, canonical
objects, parameter cases, transfer pairs, or term comparisons as labels. The
compiler scan is exhaustive only over its stated eligible archived windows and
strict grammars. It is not an exhaustive search over all mathematical methods.

## Adversarial self-review

The critical leaf for all-index expression guards is the symbolic bound, not
successful prefix evaluation. The nonconstant denominator n-7 and the sum
denominator n-k are rejected even when an early prefix might look harmless.
The moving triangular endpoint is tested against affine functions that become
negative later. Nonintegral Newton coefficients are rejected. Recurrence
self-edges written with the explicit OEIS ID are subjected to the same positive
lag check as a(n-k). Nested parent indices contribute every dependency, rather
than only the outermost label. Nonunit reciprocal constants and nonzero
composition constants are rejected in the Hurwitz grammar.

Source-to-AST and type-certificate replay shares the compilers and is not an
independent parser audit. The separate arithmetic checker uses SymPy for scalar
functions, an ordinary-power-series composition engine for EGFs, an Euler
product for rooted trees, and explicit group-cycle counts for necklace parents.
It imports no producer evaluator or source-term fixture. Its finite agreement
supports implementation correctness in the recorded range, not a universal
OEIS identity. Parent theorem correctness remains inherited where specified.
