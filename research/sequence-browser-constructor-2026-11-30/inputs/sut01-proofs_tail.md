# SUT-01: bounded tail operators and explicit finite DATA

Author: Komorebi P.

This is a new delta. `inputs/` and `src/full_construct.py`,
`src/full_checker.py` are frozen predecessor copies. All endpoint source
interpretations remain CONDITIONAL. Algebraic soundness statements below are
EXACT; finite tests and the separately executed pilot are COMPUTATIONAL.
No historical novelty, new label coverage, universal recurrence-space transfer,
integer-coefficient operator realization or formal kernel verification is claimed.

## Contract established before archive pilot execution

Inputs are the frozen 41,013-label aligned-local rational model archive with
SHA256 `6ddf5cced9392db4fcda6f550727dff113cb94fbd7d84fdc926dce00319fd7a8`
and the inherited lane index with SHA256
`2469c06edbd5bc8a88607cb27e42690a32a70421cff51fd35933a380a5c4b2c7`.
The explicit selection is `data/tail-pairs.json`: ten ordered nonself label
pairs, all inherited full-union-negative and polynomial-tail-positive. Six
have nonfinite improper targets and proper sources; four have finite targets.
Two further pairs are bounded negative controls. Labels, certificate records
and operator expressions remain different counting units. This selection is
not a sample intended to estimate archive-wide construction success.

The producer accepts nonempty integer P/Q presentations with degrees at most
32, coefficient digits at most 256, Q(0) nonzero, and integer offsets/IDs.
It uses shifts k=0..3 and weights d=0..3, at most 64 source columns,
plus at most nine residual DATA columns. Identity-polynomial degree is capped
at 512. Search failure or a resource cap means **unavailable**, not complete
packet nonmembership. Malformed presentations raise a validation error.
The Fraction checker also bounds polynomial/bit sizes using the frozen
predecessor kernel; no wall-clock or coefficient-operation guarantee is claimed.
The parent executes the archive pilot through its bounded manifest runner.

From the federation root, the exact inner pilot command is:

```powershell
python -B workspaces/continuation_11_union_tail/src/run_tail_pilot.py --models workspaces/continuation_11_union_tail/inputs/rational-models.jsonl.gz --lane-index workspaces/continuation_11_union_tail/inputs/lane-index.json --pairs workspaces/continuation_11_union_tail/data/tail-pairs.json --output workspaces/continuation_11_union_tail/results/tail-pilot-v1.json
```

The output path must not already exist. Both construction and independent
checking require the hash-bound model archive in this pilot. A standalone
checker without `--models` reports `archived_bindings=false` explicitly:

```powershell
python -B workspaces/continuation_11_union_tail/src/check_tail.py certificate.json --models workspaces/continuation_11_union_tail/inputs/rational-models.jsonl.gz
python -B -m unittest discover -s workspaces/continuation_11_union_tail/tests -p test_tail.py -v
```

Unit-test design uses synthetic models and does not execute the archive pilot.
The standalone constructor refuses an output inside its packet root when that
root contains `MANIFEST_SHA256.json`, before reading models or doing synthesis;
portable sealed extractions should use an output such as `../sut01-operator.json`.
The checker emits its result only on standard output and creates no output file.
The pilot checks each printed selection predicate against the frozen index,
checks every constructed certificate, and retains bounded unavailable controls.
It refuses to overwrite an existing result. An incomplete selected pilot exits
nonzero; its partial result remains evidence of that incomplete execution.

## SUT01-T03. Exact residual identity and eventual source-only equality

Let A=P_s/Q_s and B=P_t/Q_t be rational formal series over Q, regular at
zero. Use local indices n>=0 and lanes A_j(m)=a(4m+j), B_r(m)=b(4m+r).
Offsets are retained metadata, not an instruction to shift absolute indices.
The frozen lane-extraction proof applies without reducedness or properness:
Q(x) sum_r x^r U_r(x^4) = P(x)D(x^4), D(0)Q(0) nonzero, proves
each full lane OGF U_r(z)/D(z), including every finite transient.

Write S f=(f-f(0))/z and theta f=z f'. Then theta^d S^k A_j has
coefficients m^d a(4(m+k)+j), with m^0=1 also at m=0. Shifts are
nonnegative and weight the output lane index m, not m+k. For each target
lane, the certificate asserts the exact identity

    B_r(z) - sum_(j,k,d) c_(r,j,k,d) theta^d S^k A_j(z) = E_r(z),

where E_r is a printed polynomial. The producer solves a finite Q-linear
system after adding z^e times its common denominator as residual columns.
These columns are DATA corrections, not operations applied to A. It retains
the full source rational functions while solving; it never silently discards
their polynomial parts or initial conditions.

The independent checker imports no SymPy and no producer. It verifies the
raw endpoint lane cross-products, derives every shift and theta with the
frozen standard-library Fraction kernel, and clears independently derived
nonzero denominators. It verifies B_r = sum terms + E_r as a polynomial
identity. Since all denominator constants are nonzero, this proves coefficient
equality at every local index m. Finite testing is not the all-index proof.

## SUT01-T04. Sharp cutoffs for the printed residuals

Define deg(0)=-1, N_r=deg(E_r)+1 and N=max_r N_r. The source-only operator
therefore equals B_r for every m>=N_r, and all four lanes agree for m>=N.
For each nonzero E_r its coefficient at N_r-1 is nonzero, so that N_r is
the minimal lane cutoff for this printed operator/residual. Consequently N
is the minimal common lane cutoff for this same certificate. This is not
minimum lookahead, minimum transient, or cost optimality over other operators.

A safe original local-sequence cutoff is 4N. The exact minimal local-sequence
cutoff for the printed operator is

    L=max({4*deg(E_r)+r+1 : E_r!=0} union {0}).

The checker recomputes all these values, including the zero-residual N=L=0
case. It also checks every displayed boundary value for r=0..3, m=0..N-1
using the raw endpoint recurrence

    a(n)=(P_s[n]-sum_(j=1..min(n,deg Q_s)) Q_s[j] a(n-j))/Q_s[0],

and the analogous recurrence for B. It evaluates the printed operator directly
on these raw coefficients and compares the difference to both E_r[m] and
the displayed boundary DATA. This check uses neither the extracted packets
nor the rational shift/theta implementation as its coefficient oracle.

## SUT01-T05. Why residual degree eight is sufficient in this input scope

Divide an input P/Q into its polynomial part H and proper part R/Q.
Because deg P<=32, deg H<=32. Each of its four polynomial lanes has
degree at most floor(32/4)=8. A proper rational function has proper lane
OGFs: in the extraction identity, deg U=deg R+4deg D-deg Q<4deg D,
so every U_r has degree less than deg D. For a proper rational function,
both (f-f(0))/z and z f' remain proper by their numerator/denominator
degree bounds. On the polynomial part these operations never increase degree.

Thus all printed operator outputs and the target have polynomial parts of
degree at most eight per lane. If their difference is polynomial, its proper
part must vanish, and its degree is at most eight. The default residual cap
eight loses no polynomial residual for these input presentations and this
operator grammar. It is attained by source zero and target x^32, whose lane
zero residual is z^8. Lower user-selected residual caps deliberately restrict
the finite search further and cannot support unrestricted nonmembership claims.

## DATA and byte accounting

The full identity requires the finite E_r values at the boundary. They are
labelled DATA; a nonzero residual is not a source-only full-index construction.
Zero source to finite target is allowed eventually and simply carries that
finite target as DATA. No compression claim follows from this example.

`description_bytes` uses UTF-8 compact JSON with sorted keys. Source, target,
operator and boundary components are disjoint JSON value bytes; boundary
includes both residual arrays and displayed boundary values. `other_payload`
charges packet proofs, field names, punctuation, metadata and cost metadata.
These five components sum exactly to `full_payload`, the complete certificate
including its cost field. The producer computes the size fixed point; the
checker recomputes the actual serialization sizes. The total is never added
to its own components. Target DATA, redundant proof fields and boundary
corrections are therefore charged rather than treated as free information.

## Remaining limits

These are fixed endpoint identities over Q. Source-model interpretation remains
CONDITIONAL even when archive hashes and offsets match. No unrestricted operator
construction completeness, all-archive construction census, minimal global
operator/certificate cost, integer-valued realization, or universal transfer
between recurrence solution spaces is established. Browser membership checking
and this downloadable bounded constructor have different roles; arbitrary
browser operator synthesis is not implemented here.
