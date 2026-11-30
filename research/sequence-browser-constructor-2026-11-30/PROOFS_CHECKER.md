# SBC-01: independent certificate checking

Author: Komorebi P.

This is a bounded certificate checker, separate from the browser discovery
solver. Source identities remain CONDITIONAL. A successful check concerns the
displayed fixed rational presentations at aligned local indices. It proves no
universal map between recurrence solution spaces, new source identity, coverage
increase, formula total, compression benefit, minimum cost or Lean theorem.

## SBC01-C01. Causal polynomial certificate (EXACT soundness)

Let A=P/Q and B=R/S over Q, with Q(0) and S(0) nonzero. A causal certificate
contains integer polynomials N,D with D(0) nonzero. The checker verifies

    N P S = D R Q

as an exact polynomial identity. Since Q,S,D are units in Q[[x]], multiplication
by their inverses proves (N/D)A=B at every local index. This includes zero
sources and targets; a zero denominator constant is rejected even when both
sides of the cross-product vanish. It is a fixed-object statement, not a claim
about all solutions of an annihilating recurrence. Causal mode has no packet,
residual or boundary fields, and has `basis=null`.

## SBC01-C02. Packet and operator certificates (EXACT soundness)

For each raw endpoint P/Q, the certificate provides D(z) and four polynomials
U_j(z). The independent checker verifies Q(0)D(0) nonzero and

    Q(x) sum_j x^j U_j(x^4) = P(x) D(x^4).

Comparing coefficients after division by the formal units proves that U_j/D
is the exact lane series sum_n a(4n+j)z^n. This check retains improper parts,
initial conditions and nonreduced presentations. Stored raw arrays, including
trailing zeros, are preserved; arithmetic trimming does not rewrite bindings.

For f(z)=sum_n a(n)z^n, (f-f(0))/z is the full-index forward shift and z f'
has coefficients n a(n). Applying theta after the shift therefore represents
n^d a(n+k), including n^0=1 at zero. The checker derives these operations with
its own BigInt rational and polynomial arithmetic. It does not import the
producer or any producer arithmetic module.

For each output lane r, acceptance requires the exact rational identity

    B_r = sum_(j,k,d) c_(r,j,k,d) theta^d S^k A_j + E_r.

Rational functions are normalized by exact polynomial Euclidean division.
Polynomial gcds and denominator lcms prevent gratuitous denominator growth;
no floating-point evaluation or finite-prefix fit is used as an identity test.
Every division is in Q or is an explicitly checked exact polynomial division.

Full mode requires canonical zero residuals and zero cutoffs, so these identities
are source-only full-index identities. Tail mode treats each finite E_r as DATA,
not as an operation on the source. It implies source-only equality eventually;
the full-index identity also requires the printed DATA correction.

## SBC01-C03. Printed cutoff and boundary checks (EXACT soundness)

With deg(0)=-1, put N_r=deg(E_r)+1, N=max_r N_r and

    L=max({4 deg(E_r)+r+1 : E_r nonzero} union {0}).

The residual vanishes on lane r for n>=N_r. Its last nonzero coefficient proves
that this cutoff cannot be lowered for this printed operator. Interleaving gives
the exact last failed original-local index L-1. Thus N and L are minimal for
this certificate, while 4N is a safe local cutoff. They need not minimize any
cost or transient over other operators. Zero residuals give N=L=0.

The checker recomputes every cutoff and all four boundary arrays. At every
printed boundary index it expands the raw P/Q by its coefficient recurrence,
evaluates the printed source operator and compares the difference with both the
residual coefficient and stored DATA. This recurrence oracle uses neither lane
extraction nor the rational shift/theta implementation. Finite boundary checks
supplement the exact rational identity; they are not its all-index proof.

## SBC01-C04. Binding and mode separation

Schema, author, fixed model hash, index interpretation, mode-specific scope,
interpretation text, basis and namespaced certificate ID are checked. Full and
causal modes cannot carry a tail correction. Words, cutoffs, offsets, counts and
IDs must have the specified integer types; booleans and floating metadata are
rejected. Rational wires are canonical reduced fractions with positive
denominators; exponents, leading plus signs and unreduced fractions are rejected.

When both loaded raw models are supplied, browser `bindingsChecked=true` means
that their IDs, offsets and complete raw coefficient arrays match the printed
bindings. It does not authenticate those models against an archive. A fixed hash
string inside a certificate alone does not authenticate its displayed data.

The Python adapter's hash-checking `read_models` loader authenticates bytes of
the frozen model archive; only that pinned model type yields
`archived_bindings=true`. Without it, the adapter reports false. Even authenticated
archive bindings do not strengthen the inherited CONDITIONAL OEIS interpretation.

## SBC01-C05. Disjoint canonical description bytes

Canonical JSON uses recursively sorted object keys, compact separators and UTF-8
without ASCII escaping. The checker recomputes the actual source and target
value bytes. Operator bytes are the `causal` value or the four operator arrays.
Packet boundary bytes are the sum of the residual value and boundary-object
value bytes. Causal mode has no such fields, so its boundary charge is zero.

The remaining payload includes field names, punctuation, lane proofs, other
metadata and the cost field itself. Thus

    source + target + operator + boundary + other_payload = full_payload

with all five parts disjoint serialized occurrences. The complete payload is
not added to its own components. The producer's size fixed point is untrusted:
acceptance recomputes the serialized sizes, cost text and partition independently.
Target descriptions and redundant proof/DATA fields are charged.

## Independent Python replay adapter

`src/check_browser_certificate.py` uses only the standard library. It first checks
the strict SBC frame, schema, modes, raw-input limits, rational syntax, words,
residual/cutoff metadata and original SBC byte accounting. Causal mode uses a
separate integer polynomial cross-product implementation.

For packet modes it creates an old SUT view only after those checks. It preserves
the source/target, lane proofs, operators, residuals, boundary, basis and identity.
Only the schema, record ID, scope and interpretation are translated, and adapter
byte costs are recomputed for that view. The pinned SUT Fraction checker then
verifies its exact identities, raw boundary recurrence and archive bindings.
Full mode has already required E=0 and N=L=0 before this tail-shaped view exists;
the adaptation cannot promote a nonzero tail correction to full mode.

The adapter imports no discovery solver and verifies both frozen checker hashes
before use. It does not alter either predecessor file. Its CLI accepts a raw
certificate JSON path and optional `--models` path, prints one JSON result and
writes no files. A failed check exits nonzero.

## Engineering bounds and interpretation

Browser bounds are input degree 16 and 64 decimal digits; rational numerator and
denominator bits 4096; intermediate polynomial degree 128; shifts and weights
0..3; residual degree at most 4; 64 operator words; 3,000,000 counted arithmetic
operations; and an 8-second deadline. JSON is additionally bounded by 1 MiB,
20,000 visited nodes, depth 16 and bounded arrays, keys and strings. Rational
arithmetic uses BigInt; Number is restricted to safe integer indices and sizes.

A browser resource failure returns `{valid:false,unavailable:true,...}`. A false
identity or malformed schema returns `{valid:false,...}`. Neither is a theorem
of nonmembership or an assertion that no other operator exists. Checking a valid
certificate can itself exceed these bounds; completeness of certificate
acceptance under arbitrary resource limits is not claimed.

The Python adapter enforces the SBC input/wire/frame bounds. Packet arithmetic
retains the frozen checker's own bounded intermediate polynomial and Fraction
bit guards; it does not claim the browser's operation/deadline guarantee. Its
full archive pilot is separately protected by the parent bounded-run manifest.
No dependencies are fetched or installed by either verifier.
