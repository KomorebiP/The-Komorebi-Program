# Exact named anchors, Expansion VI
Author: Komorebi P.

## Claim and source contract

This packet gives 147 total integer constructions, of which 141 source labels
are new relative to the exact 86,174-label Expansion V exclusion set and six
recover usable models for already-covered labels. The claims are conditional
on the identified literal source declarations, not identifications inferred
from initial terms. Every record contains its original name, offset, terms,
record SHA-256, keywords and selected literal name or formula. Formula line
numbers are archived line numbers. `declarations` and `source_evidence` always
identify their subject with `id`, including cross-ID definitions. The model's
`dependencies` are semantic source dependencies implemented by the proved
primitives in this packet; they are not imports of inherited evaluators.

All indices are integers n at least the recorded offset. The coefficient
domain is Z. Except for Mertens's function, the constructions are nonnegative;
the stronger recorded lower bounds follow below. A lower bound is a proved
bound, not an estimate from the archived minimum. No lower bound is recorded
for Mertens's function. Two isolated conventions are explicit finite premises:
A071178(1)=0 and A034699(1)=1. They are recorded in `initial_conditions` and
checked against the source. Other empty cases follow the definitions, or an
explicit source clause: empty products are 1, empty sums 0, the empty word has
one mapping to itself, and a numeral for zero is `0` unless the declaration
explicitly counts nonleading binary digits.

The all-index arguments below establish the constructions. Replaying the
archived coefficients tests implementations and the compatibility of their
source interpretations; it does not prove an infinite statement. No Mersenne,
twin-prime, perfect-number or Collatz infinitude/termination claim is assumed.
No external theorem citation or internet evidence is used for these new proofs.

## Primitive correctness and termination

Trial division removes every prime factor and terminates: after candidates up
to the square root of the remaining integer, any remainder greater than 1 is
prime. Divisors are exactly the products of independent prime powers whose
exponents lie between zero and the input exponents. This proves the divisor,
radical, sigma, tau and Möbius primitives. The formula for sigma is the finite
geometric sum at each prime; tau is the product of exponent counts. Möbius is
zero if an exponent exceeds 1 and otherwise the parity sign of the number of
prime factors. Its divisor sum is zero off 1 by expanding a product of factors
(1-1), so the independent divisor-recursion implementation is justified.

The prime generator tests successive integers against all smaller generated
primes up to their square root. Induction proves that no composite is accepted
and no prime is skipped. There are arbitrarily many primes: a prime divisor
of one plus the product of any proposed finite list lies outside that list.
Thus the k-th-prime search terminates for every finite positive k. Prime rank
of a supplied prime is a finite count. Moving a prime index upward preserves
positive integers; moving it downward and deleting prime index zero strictly
decreases every integer greater than 1. These are the explicit meanings of
A003961 and A064989 used here.

Euclidean division by a fixed base b>=2 yields a unique finite digit expansion.
Repeated division by successive radices b_1,b_2,..., each at least 2, similarly
gives digits 0<=d_j<b_j and weights w_1=1, w_{j+1}=b_j*w_j. The quotient
strictly decreases until zero. Factorial radices are 2,3,4,... and primorial
radices are 2,3,5,.... These elementary facts justify the digit primitives.

## Binary, decimal and mixed-radix constructions

Binary length is 1 at zero and otherwise the unique L with 2^(L-1)<=n<2^L.
Therefore floor(log_2(n))=L-1 for n>=1, and ceil(log_2(n)) is the bit length
of n-1. No floating logarithm is evaluated. Reversing a numeral has the
single-digit base case R(d)=d for 0<=d<b. For q>=1 and 0<=d<b, it uses the
identity R(b*q+d)=d*b^length(q)+R(q), with leading zeroes discarded in the
integer result. The first digit, digit product, digit power sum, digit count
and largest digit are finite functions of the unique numeral. Writing the
digits of bases 4 through 8 in base 10 is unambiguous because each digit is
less than 10. Counting digits in n! first uses a finite integer product;
decimal length compares to successive powers of 10, never a floating logarithm.
Reversing all bits below the leading bit keeps their full fixed width, so
zeroes in that suffix are retained.

For inverse Gray code, write g(x)=x XOR (x>>1). The XOR of n,n>>1,n>>2,... is
finite, and applying g makes all shifted copies except n cancel in pairs.
Thus it is the unique inverse, also obtained by cumulative parity from the
most significant bit. For blue code, binary digits are coefficients of a
polynomial f over GF(2). Horner evaluation at x+1 uses multiplication by x+1
as mask XOR shifted-mask. The independent implementation uses binomial
coefficients modulo 2. Polynomial substitution is defined at every finite
degree; substituting x+1 twice gives x, proving the involution, and linearity
proves compatibility with XOR.

The identity sum_{k>=0} floor(n/2^k)=2*n-popcount(n) follows by summing each
binary digit's geometric contribution 2^(j+1)-1. A run of 1's contributes
exactly one bit to n AND NOT(n>>1), proving the run count. The weighted-position
operation sums j+1 for each bit at index j of n, exactly the exponents in the
binary expansion of 2n.

For the factorial flip, a digit d of radix k is replaced by zero if d=0 and
by k-d otherwise. The replacement remains a legal digit, and a second flip
restores d. Weights do not change; this is a total involution of N_0. Digit
sums and nonzero-digit counts in mixed radix are immediate finite sums.
The sum of factorial digits is also the minimum number of factorials summing
to n: replacing k+1 copies of k! by one (k+1)! strictly reduces the number of
summands. Repeated carrying terminates and produces the unique factorial
digits, proving minimality. The identical carrying argument applies to
primorial weights with prime radices.

The factorial-base prime-exponent encoding multiplies the j-th prime to the
j-th factorial digit. The additive encoding sum e_i*i! is a finite sum over
prime factors. Their stated domains include their natural empty cases. The
factorial floor search terminates since factorials grow at least geometrically
from 2! onward; its special value at zero is explicitly in the source.

For the reversal preserving trailing base-b zeroes, write n=b^z*u with b not
dividing u. Reversal of u has the same width and is again not divisible by b.
It follows that this operation is an involution and retains z. This proves
the base-2 and base-3 models. For base 3, ordinary reversal of an L-digit
integer u satisfies R(u)=(-1)^(L-1)*u modulo 4 because 3=-1 modulo 4. It also
preserves parity. Consequently the base-3 reversal preserves the multiples
of 2 and of 4. Applying it to 2n or 4n and dividing by that same factor is
therefore integer-valued and involutory, including zero. These are A263272
and A264974; the division has been proved, not rounded.

## Prime-factor encodings and structural recurrences

### Partition conjugation: A122111

A112798 says that row n is the factorization of n with each prime p_i replaced
by i. Thus it defines the multiset of prime indices, independently of how a
row is printed. Sorting gives a partition lambda. The empty factorization
at n=1 is the empty partition. Unique prime factorization gives a bijection
between positive integers and these finite partitions. Conjugation replaces
lambda by column lengths lambda'_j=#{parts of lambda >= j}. Encode those
column lengths back as prime indices and multiply the resulting primes.
This is precisely the permutation in the literal A122111 name. Conjugation
twice restores each cell of the Ferrers diagram, proving the involution.

The implementation groups consecutive columns of equal length: if occupied
row lengths are i_1<...<i_r, the remaining number of rows is constant in the
gap after i_(j-1) and through i_j. It multiplies prime(remaining) to the gap
length. This is a finite positive integer construction with lower bound 1.
The independent recurrence removes the first column, whose length is
bigOmega(n), and shifts every row length down by one. It gives
a(n)=prime(bigOmega(n))*a(A064989(n)), with a(1)=1, exactly source formula
lines 29 and 31. The argument strictly decreases n. The potentially confusing
indexing in archived formula line 28 is not used as a premise.

### Prime-bit transpose: A225546

Express each prime exponent e_i uniquely as sum_j b_(i,j)*2^(j-1), with bits
b_(i,j). Only finitely many entries are nonzero. The source operation sends
prime(i)^(2^(j-1)) to prime(j)^(2^(i-1)); consequently the output exponent
of prime(j) is sum_i b_(i,j)*2^(i-1). This is matrix transposition of a finite
bit matrix. It proves integrality, positivity and involution at every index.
The reference calculation groups the same factors into the squarefree prime
encoding of e_i and then raises that encoding to 2^(i-1). The archived source
formula line 22 is an equivalent description, though the name suffices.

### Prime-index difference involution: A241909

For sorted prime indices i_1<=...<=i_k, k>1, the output exponents are
i_1-1, i_2-i_1,...,i_(k-1)-i_(k-2),1+i_k-i_(k-1). All are nonnegative.
The one-factor case is 2^i_1 and the empty case is 1. This is the literal
source construction. A second expression uses the dense prime-exponent
vector x_1,...,x_r of n: multiply prime(1+x_1+...+x_j) for j<r and finally
prime(x_1+...+x_r), with the separate pure-power-of-2 case prime(x_1).
To verify equality, let k=sum x_j. The exponent of prime(b) in the second
expression counts j<r with sum_(t<=j) x_t=b-1, plus one when b=k. These
counts are exactly the successive differences of the ordered prime-index
list in the first expression. The cumulative sums of those differences
recover each i_j (adding one except for the last). The two expressions are
inverse as well as equal, proving the claimed involution.

### Minimum encoding: A181821

The condition product prime(e_i)=n determines the multiset of positive e_i:
replace each prime factor of n by its prime index, with multiplicity. For a
minimum, use the first k primes as bases, since replacing a skipped smaller
base reduces the product. Assign the exponents in decreasing order: if p<q
and e<f, swapping p^e*q^f to p^f*q^e decreases the product by a factor
(q/p)^(f-e)>1. Repeated swaps prove the minimum and the explicit construction.
The independent bounded check exhausts all assignments of this multiset.

### Binary gaps, Stern polynomials and unary recurrences

A163511 is computed from the zero gaps preceding successive 1-bits, read
from the right: multiply prime(number of 1-bits) by prime(j) to gap j.
Appending a zero multiplies by 2; appending a one shifts all prime indices
upward. With a(0)=1 and a(1)=2, these are precisely source line 48, and the
independent implementation follows that recurrence. Recurrences apply after
the explicitly stated base cases, so a(1) is not overwritten by an odd rule
whose smaller index would be zero.

For A260443, use exponent vectors: the even rule shifts the vector by one,
and the odd rule adds vectors at n and n+1. The given a(0)=1 and a(1)=2 start
the induction. Every recursive argument is smaller outside those base cases.
Exponent addition corresponds exactly to integer multiplication and shifting
to A003961, proving every coefficient positive and integral.

For A243071 and A252464, each step either halves an even input or shifts
prime indices of an odd input down. Both strictly decrease positive n>1.
A243071's explicit a(1)=0 and a(2)=1 override the generic even recurrence at
that base; its later rules append a binary digit. A252464 counts the finite
length of the same decreasing path to 1. The implementation is iterative,
so mathematical descent is not confused with Python recursion depth.

The prime-shift half is an integer because shifting every prime upward
produces an odd number, including the empty product 1. Its value is at least
1. The least inverse-prime-shift model subtracts as many prime-index levels
as possible without crossing index 1: min occupied index minus one. Each
extra legal downward shift strictly reduces n>1, so that final product is
the least possible predecessor.

## Factorization statistics, divisor operations and searches

Minimum, first and last prime exponents, their gcd, largest prime power,
least odd prime, deletion of the largest prime, and deletion of the entire
least-prime power are finite operations on unique prime factorization.
An integer n>1 is a k-th power iff all its prime exponents are divisible by
k; hence their gcd is the largest such k. A052409 explicitly sets a(1)=0.
The empty conventions for the largest exponent and prime-power statistics
are separately pinned when needed. Mangoldt's exponential is the sole prime
when there is exactly one prime factor, and 1 otherwise, matching its name.

A unitary divisor chooses either all or none of each prime-power factor,
because gcd(d,n/d)=1 forbids splitting a positive exponent. To maximize a
unitary divisor satisfying independent restrictions, include every allowed
prime-power factor. This proves the square (even exponent), exponentially
odd (odd exponent), cubefree (exponent below 3) and cubefull (exponent at
least 3) filters. For cubefull divisors, a prime whose full exponent is at
least 3 can always be taken in full; other primes cannot occur, so the same
formula also gives the largest arbitrary cubefull divisor.

For infinitary sigma, source line 17 is an explicit product over set bits
of each prime exponent. Expanding it chooses a subset of those bits, giving
exactly the corresponding divisors. Every factor is 1+p^(2^j), proving
positivity and integrality without using division in the executable model.
The special local multiplicative model A344875 uses the finite local
integers 2^(e+1)-1 at 2 and p^e-1 at odd primes. The odd-predecessor model
uses the odd part of p-1. Their products are finite and at least 1.

The prime-exponent characteristic function tests e<p for every occupied
prime p, with its explicit value zero at n=0. Odd squarefree characteristic
tests oddness and exponents at most 1. Semiprimality means the exponent sum
is 2. A010055 includes 1 as p^0. Summing this characteristic function gives
A065515, which is explicitly the partial-sum source declaration. Counting
composites and semiprimes through n is also a finite count. The least-prime
occurrence count tests the smallest prime of every integer through n and
uses the stated a(0)=0, a(1)=1. Thus no asymptotic statement is required.

For n=product p^e, the arithmetic derivative is sum e*n/p, by repeated use
of the given product rule. Dividing by product p^(e-1)=n/rad(n) gives the
integer sum e*rad(n)/p, the formula chosen for A342001. The rational sum
sum e/p has uniquely reduced integer numerator and positive denominator;
the numerator/denominator models use exact rational arithmetic. Likewise
sum_(d|n) 1/d=sigma(n)/n, so its reduced numerator and denominator are exact.
Summing divisors divisible by every occupied prime is the explicit finite
filter rad(n)|d. Applying sigma after a prime shift is a finite composition.

The ordered-prime-factor count is the multinomial coefficient
(sum e)!/product e!, counting words with repeated prime letters. The ordered
factorization count has a(0)=0 and a(1)=1 exactly as source line 67. For n>1,
choose a first factor d>1 dividing n and recurse on n/d. The argument
strictly decreases, and any factorization has length at most floor(log_2 n).
Every factorization has exactly one such first factor, proving the recurrence.

The largest divisor at most sqrt(n) is a finite maximum. For d<=sqrt(n),
the pair sum d+n/d decreases as d increases: for d<e<=sqrt(n), its difference
is (e-d)*(n/(de)-1)>=0. The pair difference n/d-d strictly decreases too.
Thus this divisor gives the smallest semiperimeter and the smallest gap
between factor-pair sides, respectively. The semiperimeter is at least 2.
The largest square at most n is isqrt(n)^2 by the defining inequalities.

The least nondivisor is at most n+1 and at least 2. The triangular multiple
search stops by m=2n, and the oblong multiple search by m=n. Kempner's search
uses v_p(m!)=sum_(j>=1) floor(m/p^j), obtained by counting successive extra
prime factors in the factorial. This is monotone; p*e is an upper bound
for the threshold v_p(m!)>=e. Binary search finds each threshold and their
maximum is the least positive m with n|m!. At n=1 it is 1.

The next-prime search terminates because primes are unbounded. In the map
k -> k-k/p for greatest prime p, k>1 strictly decreases and stays positive.
Hence iteration reaches 1, a power of 2, in finitely many steps; stopping
at an earlier power of 2 exactly matches the source. No related increasing
map or Collatz conjecture is used.

For reduced residues, k maps to n-k and has the same gcd with n. Summing
both sides gives twice the residue sum equal to n*phi(n); this remains true
at n=2 even though its unique residue is fixed. The stated n=1 convention
is 1. The residue product is a finite positive product.

For roots of unity modulo an odd prime power p^e, the factors x-1 and x+1
have gcd dividing 2, so all p-adic divisibility lies in one of them; the
only roots are +1 and -1. Modulo 2 there is one root, modulo 4 two. For
2^e, e>=3, one of x-1,x+1 has valuation exactly one and the other must be
divisible by 2^(e-1); the resulting four residues all work. Coprime moduli
combine independently by the elementary Chinese-remainder construction
using Bezout coefficients. Multiplying the local counts proves A060594,
including one residue class modulo 1.

## Factorials, rational sums, partitions and finite coefficient counts

n^n counts functions from an n-element set to itself; the empty set has
one function. Hyperfactorials, products of prime predecessors, Chernoff's
weighted prime products, adjacent-prime sums, prime digit sums, left
factorials, triple factorials and descending decimal concatenations all
perform finitely many specified integer operations. They use the exact
source offsets, so no negative factorial or zero-th prime is invoked.
Harmonic numerator and denominator use a finite sum of exact fractions,
equivalently a common denominator n! followed by gcd reduction.

The product of row n of Pascal's triangle is an integer. Writing it as
(n!)^(n+1)/product_(k=0..n) (k!)^2 gives exponent 2j-1-n for each j from
1 to n, exactly the rational-looking product in A001142's name. Thus its
integrality is proved by binomial coefficients, not presumed. The factorial
divisor count is product_(p<=n)(v_p(n!)+1), by the divisor parametrization.

For partitions, the unbounded coin recurrence adds allowed parts one size
at a time, and its coefficient at n counts each partition exactly once.
Summing these coefficients gives A000070. For total parts in partitions of
n, fix a part size k: marking one of its occurrences gives generating series
P(x)*x^k/(1-x^k). Summing k makes the coefficient of x^j equal tau(j).
Hence the total is sum_(j=1..n) tau(j)*p(n-j), an integer, including zero
at n=0. The reference recursively enumerates multiplicities and carries
both counts and total lengths, rather than using this convolution.

Flattening Pascal's triangle or the symmetric XOR array identifies the
unique row r by r(r+1)/2<=n<(r+1)(r+2)/2 and position k=n-r(r+1)/2.
This gives binomial(r,k) and k XOR(r-k), respectively. No row is skipped.
For A006047, write n in base 3. Over GF(3), (1+x)^3=1+x^3, so
(1+x)^n=product_j(1+x^(3^j))^(d_j). Each possible exponent has a unique
base-3 digit selection e_j<=d_j. All small binomial coefficients for d_j
in {0,1,2} are nonzero modulo 3. Therefore exactly product(d_j+1) entries
of row n are not divisible by 3. This derives the required digit rule.

Goldbach counts enumerate all unordered pairs (p,n-p) with p<=n/2 and
both entries prime. They count solutions and do not assert a solution
exists. For two and three squares, each coordinate lies between
-floor(sqrt n) and floor(sqrt n). The evaluator enumerates all but the last
coordinate, checks whether the remaining value is a square, and counts one
sign for zero or two for a positive square. This is exactly the exhaustive
signed, ordered lattice-point count; the reference enumerates every tuple.

## Finite-state and greedy recurrences

For Fibonacci residues modulo n, the pair map (u,v)->(v,u+v) is invertible,
with inverse (u,v)->(v-u,u). On its n^2 states, the initial pair (0,1)
therefore lies on a cycle, not a transient path. It returns within n^2
steps. Its first return is the Pisano period. A zero first coordinate occurs
no later, so the first positive Fibonacci index divisible by n exists and
is found by the same search. Modulo 1 the single state returns after one
step. Powers of 2 modulo an odd modulus also form a finite invertible orbit,
which proves termination of the binary reciprocal period search. The
modulus-one convention is period 1 for the repeating zero tail.

For the continued fraction of sqrt(N), squares have period zero. Otherwise
a complete quotient has form (sqrt(N)+m)/d and the exact update is
m'=d*a-m, d'=(N-m'^2)/d, a'=floor((sqrt(N)+m')/d'). The floor equals
(isqrt(N)+m')//d'. Divisibility of N-m^2 by d is preserved by the update.
After the first step the quotient is greater than 1 and its conjugate lies
strictly between -1 and 0: initially the conjugate is -1/(sqrt(N)+isqrt(N)),
and subtraction of a positive integer followed by inversion preserves the
interval. Those two inequalities imply 0<m<sqrt(N) and 0<d<2*sqrt(N).
There are finitely many integer (m,d) states. Exact repeated-state detection
therefore terminates and yields a period. The standard continued-fraction
nested intervals have lengths tending to zero, since their denominator
recurrences grow at least as Fibonacci numbers, so an infinite digit tail
determines a unique quotient. A shorter digit period would therefore repeat
the state sooner; the first state-cycle length is the minimal period.
The separate reference performs generic exact quadratic-surd inversion and
normalization, without the specialized (m,d) update.

Recamán's rule makes one finite membership test per index and is total;
repetitions on the addition branch are allowed, as the definition states.
For Hofstadter-Conway, prove by induction that 1<=a(k)<=k-1 for k>=2,
with a(1)=1. For n>=3, m=a(n-1) lies between 1 and n-2. Both m and n-m
are prior positive indices, and their values sum to at most n-1 and at
least 1. Thus the recurrence is well-founded. This does not transfer to
the different Hofstadter Q recurrence, which is deferred.

For EKG, after the initial 1,2 every current term exceeds 1. Choose any
prime divisor p of the previous term. Infinitely many multiples of p exist,
and only finitely many terms have been used, so there is an unused eligible
next integer. Taking the least unused multiple for each occupied prime and
then the least of those candidates equals the global least eligible number.
This proves the greedy construction is total; no surjectivity claim for the
resulting list is needed to establish its sequence values.

## Infinite enumerations and their exact scope

All enumerations are in increasing numerical order, beginning at the stated
start value and interpreted using the archived offset. Predicates are finite
decisions. The following witnesses prove infinitely many accepted values:

| Predicate | Infinite witness or proof |
|---|---|
| Zero and nonprimes | Every even integer at least 4. |
| Odd nonprimes / odd composites | 9 times each positive odd integer. |
| Decimal palindromes | 10^j+1 for every j>=1. |
| Cubefull numbers | 2^(3j) for every j>=1. |
| Fourth-power-free numbers | Every prime; Euclid's argument proves infinitely many. |
| Abundant numbers | Every 12m: its divisors include m times all divisors of 12, summing to 28m>24m. |
| Numbers that are not prime powers | 3*2^j for every j>=1. |
| 1 and proper prime powers | 2^(j+2) for every j>=0. |
| Exponentially odd numbers | 2^(2j+1) for every j>=0. |
| Totally balanced binary words | 1^j 0^j for every j>=1, together with the empty word encoded by 0. |

For exponentially odd numbers, the chosen literal source is the Dirichlet
generating function. Its local factor is
(1+t-t^2)/(1-t^2)=1+t+t^3+t^5+... . Unique prime factorization shows that
the coefficient is exactly 1 when every positive exponent is odd and 0
otherwise. This proves the predicate from an explicit formula; the bare
phrase "exponentially odd" is not the only evidence used.

Primes congruent to 3 modulo 4 are infinite: from a proposed finite product
P, the integer 4P-1 has a prime factor congruent to 3 modulo 4, and none of
the listed primes divides it. For primes congruent to 1 modulo 4, a prime
divisor q of (2P)^2+1 is odd, is absent from P, and has -1 as a quadratic
residue. Multiplication by a nonzero residue permutes the nonzero classes,
giving x^(q-1)=1 modulo q. Applied to x^2=-1, this forces (q-1)/2 even,
so q is 1 modulo 4. These elementary arguments justify both searches.

For balanced binary words the left-to-right prefix test is exactly the
source condition, and the equality of total counts is explicit. Increasing
integer order first orders their bit lengths and then lexicographically at
fixed length, so the scanner implements the declared list. None of the
other enumerations in the deferred file is admitted by extrapolating a
finite fixture.

## Implementation budgets and exact arithmetic

The mathematical models above have unbounded domains. The implementation
has a default 200,000-bit output budget and a 1,000,000-unit work budget.
`ResourceLimit`, a subclass of `RuntimeError`, means this implementation
declined an evaluation; it never returns a substitute term or changes a
model's domain. Powers test exponent times a lower bound on log2(base)
before allocation. Prime-bit transposition rejects excessive bit positions
before shifting or exponentiating. Factorials have a pre-allocation growth
bound; multiplication checks bit sizes. Binomial coefficients first use
symmetry k<=n/2 and the lower bound binomial(n,k)>=floor(n/k)^k, obtained
by comparing each factor (n-j)/(k-j) to n/k, to reject oversized results
before calling `math.comb`. Divisor lists check their complete
cardinality and size estimate before constructing the list. Large indexed
loops and state searches have work checks. `configure_limits` may change
these implementation budgets without changing any mathematical definition.

There are no floating reciprocals, no `/` operators used for integer
construction, no source-prefix fallbacks and no runtime imports from V.
Exact fractions use `fractions.Fraction`. Thus the inherited reciprocal bug
cannot be introduced through this packet; its preservation in the complete
VI bundle remains the coordinator's separate integration obligation.

## Construction map

`anchor_models.json` records every operation, source label, offset, parameters,
proved lower bound, semantic dependencies and coverage classification.
The code branches correspond directly to the constructions above:

- Digit and radix operations: `binary_length`, `reverse`, `first_digit`,
  `inverse_gray`, `floor_log2`, `ceil_log2`, `factorial_flip`, `blue_code`,
  `sum_halves`, `preserve_reverse`, `scaled_preserve_reverse`,
  `below_msb_reverse`, `digit_product`, `digit_power_sum`, `digit_count`,
  `max_digit`, `base_written_decimal`, `factorial_digit_count`,
  `factorial_length`, `binary_one_runs`, `binary_weighted_positions`,
  `factorial_digit_sum`, `primorial_digit_sum`, `primorial_nonzero`,
  `factorial_prime_exp`, `prime_index_factorial_sum`, `factorial_floor`.
- Prime encodings and recurrences: `prime_shift_half`, `prime_bit_transpose`,
  `partition_conjugate`, `binary_gap_prime`, `stern_prime`,
  `unary_permutation`, `factor_width`, `prime_index_difference`,
  `min_prime_exponent_encoding`, `prime_shift_min`.
- Valuations and divisor statistics: `valuation`, `valuation_power`,
  `remove_base`, `mangoldt_exp`, `arith_derivative_reduced`,
  `largest_prime_removed`, `min_exponent`, `first_exponent`, `last_exponent`,
  `remove_lpf_power`, `gcd_exponents`, `largest_prime_power`,
  `least_odd_prime`, `unitary_filter`, `infinitary_sigma`,
  `prime_exponent_char`, `odd_squarefree_char`, `semiprime_char`,
  `divisor_le_sqrt`, `factor_pair_gap`, `factor_pair_sum`,
  `ordered_prime_factors`, `ordered_factors`, `reciprocal_divisor_numerator`,
  `reciprocal_divisor_denominator`, `reduced_residue_product`,
  `fullprime_divisor_sum`, `sigma_prime_shift`,
  `odd_predecessor_multiplicative`, `derivative_ratio_num`,
  `derivative_ratio_den`, `lpf_occurrences`, `least_nondivisor`, `kempner`,
  `composite_count`, `semiprime_count`, `primepower_char`, `primepower_count`,
  `next_prime_gap`, `square_floor`, `triangle_multiple`, `oblong_multiple`,
  `phi_residue_sum`, `roots_unity`, `subtract_gpf_steps`, `two_special_local`.
- Finite products, sums and coefficient counts: `self_power`,
  `prime_minus_one_product`, `chernoff`, `adjacent_prime_sum`,
  `prime_digit_sum`, `harmonic_num`, `harmonic_den`, `hyperfactorial`,
  `binomial_row_product`, `factorial_divisors`, `left_factorial`,
  `triple_factorial`, `concat_descending`, `pascal_flat`,
  `xor_antidiagonal`, `pascal_nondiv3`, `goldbach_count`, `two_squares`,
  `three_squares`, `partition_sum`, `partition_total_parts`, `mertens`.
- State, greedy and enumeration operations: `pisano`, `fib_entry`,
  `binary_reciprocal_period`, `sqrt_cf_period`, `recaman`,
  `hofstadter_conway`, `ekg`, `enumerate`.

All of these operations have independent finite reference implementations.
The comparison domain is every archived index of every model, with additional
orthogonal checks and their exact counts in the replay receipt. Randomness is
not used. The review in this packet is author self-review; independent-agent
review, if performed by the coordinator, must be recorded separately.
