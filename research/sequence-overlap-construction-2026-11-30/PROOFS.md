# SOV-01: overlap and bounded construction

Author: Komorebi P.

## SOV01-T01. Typed endpoint accounting (EXACT set identities)

Let L be the 41,013 archived model labels, and U={(a,b) in L²:a!=b}.
Labels remain distinct when their rational functions coincide. All models use
aligned local index zero; archived offsets remain attached to their labels.
Let C be full causal rational membership, P_f and P_t the inherited full and
tail polynomial four-lane predicates, F=C union P_f, T=C union P_t. In
particular, the C branch remains full-index inside T. Let M_m be modular
causal membership at the declared modulus m, with ineligible endpoints absent.
These are the frozen UWS-01 predicates and hypotheses, not new definitions of
arbitrary operator reachability. F is contained in T.

For R in {C,F,T}, |M_m outside R|=|M_m|-|M_m intersection R|, and
|R union M_m|=|R|+|M_m outside R|. The latter is a union of typed endpoint
predicates in alternative arithmetic scopes. It does not assert that a
modular witness gives an exact rational or integer operator. Different m
are alternative overlapping sets; neither their counts nor their increments
are added here. The containment of F in T gives the required monotonicity of
all three intersection counts.

The producer groups targets by valuation, transient height, radical class and
prime-power class. The independent checker transposes every class relation,
groups complete target signatures, sums source incidences with their target
multiplicities and subtracts the diagonal explicitly. Both therefore count
every member of U through exact finite partitions, without enumerating or
storing 1.68 billion rows. A miniature direct all-pair oracle also checks the
implementation on zero, transient, excluded and unequal-valuation endpoints.
The index classifications depend on the exact algebra and complete finite
checks in the immutable UWS-01 packet. This delta does not replace that proof.

## SOV01-T02. Exact lane extraction (EXACT)

Let P,Q,D be rational polynomials, Q(0)D(0) nonzero, and suppose Q(x)
divides D(x^4). Put U(x)=P(x)D(x^4)/Q(x), a polynomial. Uniquely write
U(x)=sum_{r=0}^3 x^r U_r(x^4). Then the four lanes of A(x)=P(x)/Q(x)
have generating functions A_r(z)=U_r(z)/D(z). Indeed substitute the
decomposition in the polynomial identity Q U=P D(x^4), divide by the
formal units and compare coefficients of x^(4n+r). This proves all indices,
including improper P/Q and finite-support transients. No minimality or
reducedness of D is needed. P=0 gives four zero lanes.

The producer obtains D by applying the even-lcm dyadic map twice. Each
lcm(Q(x),Q(-x)) is even up to a nonzero rational scalar, hence its map has
nonzero constant term. Iteration ensures Q(x) divides D(x^4). Acceptance
does not trust this construction: the independent checker verifies the
single polynomial cross-product against the raw endpoint for both packets.

## SOV01-T03. Full-index operator certificate (EXACT soundness)

For any formal rational series f(z)=sum_{n>=0} a(n)z^n regular at zero,
the generating function of a(n+1) is (f(z)-f(0))/z. Its numerator has
zero constant coefficient, so division by z is an exact polynomial shift.
Iterating gives S^k f for every nonnegative k. Also theta f=z f'(z) is
the generating function of n a(n), so theta^d S^k f generates
n^d a(n+k). The order of these operations matters: the weight is the
output lane index n, not n+k or the absolute OEIS index.

For each r=0,1,2,3, a certificate specifies finitely many rational c_{rjkd}
and asserts B_r=sum c_{rjkd} theta^d S^k A_j. The checker derives every
summand from the certified lane rational functions using independent
standard-library Fraction polynomial arithmetic, then checks polynomial
cross-products after clearing denominators with nonzero constant term.
Thus acceptance proves b(4n+r)=sum c_{rjkd} n^d a(4(n+k)+j) for every
n>=0. Reinterleaving the four identities proves the full fixed-model
identity. Empty sums handle zero target lanes.

No finite-prefix agreement is used as a proof. No universal map between
recurrence solution spaces is asserted. The implemented search has input
degree 32, input coefficient digits 256, forward shifts 0..3, polynomial
weights 0..3, at most 64 basis columns and polynomial identity degree 512.
An inconsistent bounded linear system or a cap returns unavailable. This
is not nonmembership in the complete inherited packet grammar. This
compiler constructs full-index identities only; it does not construct
tail-only operators or their boundary corrections.

## Evidence and interpretation

The algebraic implications above are EXACT; the all-cohort intersection
recounts and the declared finite operator pilot are COMPUTATIONAL evidence.
OEIS source identities remain CONDITIONAL. Name/offset joins and preserved
P/Q bindings do not strengthen those identities. Costs are UTF-8 compact
JSON description bytes, reported separately for source, target, operator
and certificate; no compression optimum or historical novelty is claimed.
No new OEIS labels, universal singular modular semantics or Lean
kernel verification is delivered by SOV-01.
