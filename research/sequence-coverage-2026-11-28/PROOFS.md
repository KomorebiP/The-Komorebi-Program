# Integer models from restored sequence sources

Author: Komorebi P.

Evidence: EXACT mathematical constructions under their stated parent hypotheses;
CONDITIONAL attachment to OEIS labels. Review: same-agent adversarial self-review.
No independent theorem referee, Lean compilation or historical novelty claim.

The preserved `inputs/KCE01_PROOFS.md` supplies KCE-T01--T04: guarded integer
expressions, causal recurrence existence and uniqueness, integral ordinary and
Hurwitz generating functions, and acyclic dependency closure. Its numerical
counts describe KCE-01 only. The present extension retains those assumptions.

## KCE02-T01: scaled finite sums

Let o,L,c,d be integers, o,L>=0 and 1<=d<=64. Define

    S(n) = sum_{k=L}^{floor((n+c)/d)} E(n,k), n>=o,

with an empty sum equal to zero. Suppose every parent is integer-valued on its
recorded domain and the expression rules establish that E is an integer on
each nonempty summation domain. Then S is a total integer-valued mathematical
sequence. Evaluator resource caps do not restrict this mathematical assertion.

Here is the guard used for affine arguments A*n+B*k+C, with integer A,B,C.
Set n0=max(o,d*L-c). Require A>=0, A+B/d>=0 and

    A*n0+B*L+C >= m,
    (A+B/d)*n0+B*c/d+C >= m.

For n>=n0 the continuous endpoints k=L and k=(n+c)/d both have value at
least m: their slopes in n are nonnegative and their starting values satisfy
the inequalities. An affine function of k attains its minimum at an endpoint.
Every permitted integer k lies between those endpoints. Thus its value is at
least m. For n<n0 the sum is empty. Taking m=0 establishes nonnegative
factorial/binomial arguments and exponents; m=1 establishes positive arithmetic
arguments and divisors. Taking m equal to a parent's offset proves the actual
parent index domain. Induction on the summand tree and finite addition prove
the assertion. Rational intermediate values require the inherited guards;
the accepted summand must have type Z. This is a sufficient test, not a
characterization of all admissible sums.

The unscaled AST is preserved when d=1. No coefficients or bounds are inferred
from archived terms. The upper bound is compiled from the complete literal
clause. Fibonacci's sum of binomial(n-k,k) over 0<=k<=floor(n/2) is a positive
control; n-3*k with this bound is a rejected nonnegative-argument control.

## KCE02-T02: recovered elementary baseline parents

Seventeen definitions are restored for labels already in the baseline set.
They add no labels by themselves. Their exact names, offsets, terms, lower
bounds and source hashes are in `inputs/recovered_parent_models.json`.

On positive integers, valuations at 2 and 3 terminate by repeated division;
the odd part is positive. Unique prime factorization defines the radical,
distinct-prime sum and sum of squarefree divisors. For n=prod p^e, the last
quantity is prod(1+p), an integer at least one. Replacing each prime p_j in
that factorization with p_(j+1) defines a positive integer. The existence of
every p_j follows from Euclid's infinitude argument. Finite initial products
and sums of primes exist at every nonnegative index. The least prime strictly
larger than n exists by the same fact; it is at least 2.

Base-10 digit sum/count and the integer whose decimal digits are n's binary
digits use unique finite expansions. The digit count of zero is one. Integer
square root exists by the well-ordering of nonnegative integers. Binary Gray
code n xor floor(n/2) is nonnegative. For 2^j<=n<2^(j+1), the block reversal
3*2^j-1-n lies in [2^j,2^(j+1)-1]. The central entry binomial(n,floor(n/2)) is
a positive integer. These establish the declared lower bounds on the recorded
domains. All source-label identifications remain conditional. Finite source
comparisons do not supply these all-index proofs.

## KCE02-T03: separate rational coefficient checker

Let P,Q be integer polynomials with Q(0)=1. In Z[[x]], put
R(x)=P(x)Q(-x) and Q(x)Q(-x)=D(x^2). The product on the left is even and
D(0)=1. Write R(x)=R0(x^2)+x*R1(x^2). Then

    [x^n] P(x)/Q(x) = [y^floor(n/2)] R_(n mod 2)(y)/D(y).

This follows by multiplying by Q(-x) and taking even or odd powers. Iteration
halves n until the constant coefficient is reached. It handles nonproper
rational functions as well as proper ones. This is the independent arithmetic
algorithm, contrasting with the producer's triangular coefficient recurrence.
Both implement the same formal series theorem; agreement is an implementation
check, not an independent proof of source identity.

## KCE02-T04: exact census

Let B be the pinned set of 88,646 original labels, P the prior 128 additions
and N the accepted 845 admissions in this edition. Executable set checks show
P is a subset of N, B and N are disjoint, and |N minus P|=717. Hence
|B union N|=89,491 in the fixed 401,918-label population; 312,427 remain outside
this union. Counts concern distinct labels, not formulas, objects, parameter
instances, source windows or comparisons. The 17 parents are already in B.

## Source scope and review

The scan rejects explicit conjecture/empirical clauses and surrounding warning
blocks, including standalone conjecture headings. The final contextual audit
excludes the apparent candidates A257956, A272266, A272267 and A272398. Earlier
pilot totals of 849 admissions are superseded by the accepted total 845.
Independent later attributed clauses are treated as separate declarations.

Models are exact constructions under the declared assumptions. Their source
bindings, initial conventions and inherited parent identifications remain
CONDITIONAL. The 23,601 term comparisons and 2,044 noninitial recurrence
positions are COMPUTATIONAL evidence in those finite windows. They are not
proofs of an all-index OEIS identity. Source-to-AST and type-certificate replay
share compilers; arithmetic in `independent_math.py` imports no producer
evaluator. The source parser has no independent implementation. This review
examined endpoints, empty sums, denominator signs, positive domains, dependency
cycles, source warning scope, unit constants and cohort intersections.
