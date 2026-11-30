# SBC-01: bounded exact browser construction

Author: Komorebi P.

This new producer has no imports, dependency downloads, floating arithmetic or
numerical fitting. Arithmetic uses normalized BigInt rationals. The separate
checker must accept the returned certificate against both loaded raw models
before the worker publishes it. Browser presentation matching does not itself
authenticate a historical archive or strengthen CONDITIONAL source identities.

## Construction contract and reproducible design checks

The interface is `INTERFACE.md`. `constructBrowserOperator(source,target,options)`
supports alternative modes `causal`, `full` and `tail`. Source and target input
coefficients are integer strings, with nonempty arrays and Q(0) nonzero. Labels
may be A-prefixed six-digit strings, SINS-prefixed labels or integer IDs;
offsets are safe integers. Complete raw coefficient arrays, including trailing
zeros and their original string presentations, are copied into the certificate.
Their internal arithmetic copies may be trimmed. Offsets remain metadata, not
instructions to shift absolute OEIS indices.

Default caps are input degree16, input coefficient digits64, normalized
coefficient bits4096, intermediate polynomial degree128, shifts0..3,
weight degrees0..3, tail residual degree4, at most64 operator columns,
3000000 counted operations and an 8000ms deadline. `options.limits` may
lower documented caps only; it cannot raise them. Caller-specified basis
bounds must also respect the lowered caps. Input/basis/resource failures
return `unavailable`, never unrestricted nonmembership. Counted operations
include rational operations, normalization/gcd steps, polynomial arithmetic,
pivot searches and bounded serialization charges. Deadline checks occur
throughout arithmetic and before returning. Telemetry records measured time,
operation counts, rational-operation counts, peak normalized coefficient bits,
peak polynomial degree and effective limits.

Temporary integer products used to normalize a rational can have roughly twice
the normalized coefficient bit cap; their operand sizes are already bounded.
Cross-cancellation limits growth before rational multiplication. No large
integer is parsed before checking the input string length and syntax.

The design tests use synthetic inputs only:

```powershell
node --test workspaces/continuation_12_browser_constructor/tests/test_constructor_core.mjs
```

The archive pilot is separately contracted and executed by the parent bounded
runner after source freeze. The design suite is not an archive-wide census.

## SBC01-C01. Causal rational certificate (EXACT soundness)

Let A=P/Q and B=R/S be fixed rational formal series over Q with Q(0)S(0)
nonzero. If B=0 choose multiplier H=0. If A=0 and B!=0, no regular quotient
is produced. Otherwise let v be the order of P and w the order of R.
When w>=v, form N=RQ/x^v and D=SP/x^v. Both are integer polynomials
for integer endpoint presentations, and D(0)!=0. Their exact cross-product
identity NPS=DRQ proves H A=B with H=N/D regular at zero. When w<v,
this constructor returns unavailable. This test does not depend on a finite
prefix or a cached valuation. No denominator minimization is required.

The checker independently verifies the same complete polynomial cross-product.
Causal certificates have `basis=null`, a `causal` payload and no residual or
boundary payload. Their boundary cost is zero. An unrestricted rational
multiplier can encode target information; its existence is not a compression
or novelty theorem.

## SBC01-C02. Exact nonminimal packet extraction (EXACT)

For Q(x) in Q[x] with Q(0)!=0, define T(Q)(y) by

    T(Q)(x^2)=Q(x)Q(-x)/Q(0)^2.

The product is even and its constant is nonzero, so this is a rational
polynomial with constant1. Set D=T(T(Q)). Substitution shows Q(x) divides
D(x^4) in Q[x]. This remains true for constant or unreduced Q.

Compute U=P D(x^4)/Q by exact polynomial division and split it uniquely as
U(x)=sum_r x^r U_r(x^4). The identity

    Q(x) sum_r x^r U_r(x^4) = P(x)D(x^4)

proves that each full source or target lane has OGF U_r(z)/D(z). This
includes every index of an improper rational series or a finite polynomial,
as well as the zero series. D need not be minimal. Opposite roots can cause
unnecessary multiplicity in this norm construction. Consequently these
denominators are valid synthesis tools, **not membership signatures**.
The checker verifies the raw extraction cross-products and needs no
minimality claim or shared denominator-construction implementation.

## SBC01-C03. Polynomial columns and rational elimination (EXACT soundness)

Fix a source packet denominator D and source lane numerator V. The full
forward shift changes the numerator to

    V_next=(V-(V(0)/D(0))*D)/z,

an exact polynomial because its constant vanishes. Thus the original finite
source boundaries are retained. For a fixed shifted numerator W_0, define

    W_(d+1)=z*(W_d' D-(d+1)W_d D').

Induction gives theta^d S^k A_j=W_d/D^(d+1), where theta=z*d/dz.
Its coefficient at lane index m is m^d a(4(m+k)+j), with m^0=1 at m=0.
The weight is applied after the shift and is m^d, not (m+k)^d.

Let dmax be the declared maximum weight and D_t the target denominator.
Use the common denominator M=D^(dmax+1)D_t. Each source column is
W_d D^(dmax-d)D_t, and target lane RHS is U_target D^(dmax+1).
Full mode contains no residual columns. Tail mode adds the DATA columns
z^e M for e=0..emax. Equal nonzero polynomial columns are deduplicated;
since M is nonzero, this preserves their rational-function span. Identical
column keys use complete canonical rational coefficient arrays, not hashes.

Exact rational row reduction solves all four right-hand sides simultaneously.
It compares every coefficient through the maximum complete polynomial degree,
so it is not a Taylor-prefix fit. Free variables are set to zero. An
inconsistent row returns unavailable for the declared finite basis. A returned
solution therefore proves the four exact residual identities

    B_r - sum c*theta^d*S^k A_j = E_r in Q(z).

Full mode has E_r=0 and proves a source-only identity at every local index.
Tail mode has a printed polynomial E_r, labelled finite DATA. Its source-only
identity is eventual; its corrected identity holds at every local index.
These are fixed endpoint statements, not universal maps of recurrence solution
spaces. Independent checking is required even after successful production.

## SBC01-C04. Residual bounds, cutoffs and boundary DATA

With input degree<=16, polynomial parts of all four source and target lanes
have degree<=4. Proper rational lane parts remain proper under S and theta;
polynomial parts do not increase in degree under either operation. Thus any
polynomial residual of this grammar has degree<=4, as in SUT01-T05 with the
smaller input cap. Zero source to target x^16 attains residual z^4 in lane0.
Lower residual caps restrict the finite search further.

Set deg(0)=-1, N_r=1+deg(E_r), N=max N_r. The common source-only lane
cutoff N is sufficient and minimal for the **printed residuals**, not for all
possible operators. The safe original local-sequence cutoff is 4N, and the
minimal cutoff for this printed operator is

    L=max({4*deg(E_r)+r+1 : E_r!=0} union {0}).

Boundary values include each r=0..3 and m=0..N-1, including zero entries.
They are DATA, not a formula producing the target from the source alone.
The independent checker derives these values from the raw P/Q recurrences
and checks the printed residuals, cutoffs and rational identities. Matching
a finite boundary alone would not prove eventual equality.

## SBC01-C05. Complete disjoint byte accounting

Canonical bytes use UTF-8 compact JSON with recursively sorted object keys.
Source and target count their complete raw binding values. Operator bytes
count the `causal` value or the `operators` value, according to mode. In
packet modes, boundary bytes sum the `residuals` and `boundary` value bytes;
in causal mode both are absent and the boundary component is zero.
`other_payload` charges all remaining bytes, including proof packets, field
names, punctuation, metadata and the cost field itself. A bounded fixed point
determines the complete serialized size. The disjoint components satisfy

    source + target + operator + boundary + other_payload = full_payload.

The checker recomputes the actual bytes. The total is not added to its own
components. Redundant source/target or boundary information is charged where
it is actually serialized; no free target encoding or optimality claim follows.

## Interpretation limits

Success establishes only the particular exact certificate after independent
acceptance. Resource or finite-basis failure establishes no broad impossibility.
Raw model matching is separate from archive authentication, and source
semantics remain CONDITIONAL. No new source coverage, literal formula total,
unrestricted operator synthesis, global minimum, universal transfer, historical
novelty or proof-assistant kernel verification is delivered by this module.
