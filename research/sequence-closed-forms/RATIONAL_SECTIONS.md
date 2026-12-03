# Exact local-index models for retained sections — SFA-16
Author: Komorebi P.

The statements below are CLASSICAL / EXACT identities of declared sequences.
They do not establish an external OEIS identity, novelty, minimality, global
canonical distinctness or enlargement of an archived census. The source
definitions are retained in `tools/sequence_atlas.py` (Fibonacci) and
`tools/sequence_atlas_reference.py` (the seven other families).

## SFA-16:T1 — second-order recurrence sections

Let a(m+2)=c*a(m+1)+a(m) for m>=0, with integer seeds a(0),a(1).
Put M=[[c,1],[1,0]]. Then [a(m+1),a(m)]^T=M^m[a(1),a(0)]^T,
by induction. For any integer d>=1 and 0<=j<d put b(n)=a(dn+j).
Let B=M^d, T=trace(B), E=det(B)=(-1)^d. Expansion of a two by two
matrix gives B^2-T*B+E*I=0. Multiply this identity by B^n M^j and
the seed vector. Its second coordinate gives, for all n>=0,

    b(n+2)=T*b(n+1)-E*b(n).

Thus the ordinary local-index series is

    sum(n>=0) b(n)x^n = [b(0)+(b(1)-T*b(0))*x]/[1-T*x+E*x^2].

Coefficient comparison proves this full-index identity in Z[[x]], since the
denominator has constant term one. Fibonacci uses c=1 and seeds(0,1), Lucas
uses c=1 and seeds(2,1), and Pell uses c=2 and seeds(0,1). The trace is also
determined by t(0)=2,t(1)=c,t(d+2)=c*t(d+1)+t(d), as follows by applying
the same two by two identity to M and taking traces of its powers. The
Python constructor uses this trace recurrence; the JavaScript constructor
multiplies the matrices. Neither determines a denominator by prefix fitting.

## SFA-16:T2 — polynomial and geometric sections

For a polynomial f(m) of degree p over Q with integer values at nonnegative
integers, f(dn+j) is a polynomial of degree at most p in n. Subtracting its
value at n from its value at n+1 lowers positive degree by at least one;
therefore its (p+1)-st finite difference is zero. Consequently
Q(x)=(1-x)^(p+1) annihilates the coefficient stream for n>=p+1.
Set s=p+1, b(n)=f(dn+j), and

    P_h=sum(v=0..h) Q_v*b(h-v), 0<=h<s.

Then Q(x)*sum(n>=0)b(n)x^n=P(x) in Z[[x]]. The first s values supply a
complete seed vector. We use p=2 for triangular numbers f(m)=m(m+1)/2
and squares, and p=3 for cubes. Integer-valuedness of the triangular
polynomial follows because one of two consecutive integers is even.

For a(m)=g^m, g=2 or 3, b(n)=g^j*(g^d)^n. Summing the formal geometric
series gives P=g^j, Q=1-g^d*x, with homogeneous recurrence from n=1.
These are safe orders; no minimality assertion is needed.

## SFA-16:T3 — population, indices and receipts

The retained population contains eight source families, d=2..12 and j=0..d-1:
8*sum(d=2..12)d=616 existing records. Each gains two representations, its
ordinary local-index P/Q formula and constant recurrence, for 1232 new record
representations. All original formulas, stored terms, offsets, source links,
finite OEIS comparisons and raw P/Q arrays are retained. No sequence record,
family, typed library relationship, OEIS admission or archived endpoint is added.

Local n starts at zero. The original source index is d*n+j. Leading zeros
in P and complete seed vectors are retained, including j=0 Fibonacci/Pell
and polynomial sections. The original root-of-unity formula uses source
powers z^(dn+j), whereas the new ordinary series uses local powers x^n.
These two generating functions must not be silently substituted for one another.

Before extension the worker verifies the complete constructor, parameter-encoded
ID, source family and parent ID, original P/Q, seeds and recurrence start. It
rehashes [id,collection,offset,index_symbol,terms,source_degrees], requires all
24 source degrees to equal d*n+j, and checks the full stored prefix with the
unchanged rational series engine. A separate model hash binds ID, origin and
original P/Q. Extension uses integer coefficient comparison, which is exact
by T1/T2 and uniqueness for Q_0=1. Receipts and CSV retain both local and source
indices, parameters, original polynomials, proof links and both hashes.

The existing reader, optional tools, family explorer, saved workspaces, CSV and
fixed-model causal checker are reused. Reading the original parent stays in
the same workspace. The causal checker concerns fixed aligned local models
over Q; the source-index selection itself is not an ordinary causal multiplier.
It is not a universal transfer between recurrence solution spaces.

## SFA-16:T4 — bounded calculation and finite audit

Windows use start 0..4096, count 1..64, at most 10000 digits per completed
coefficient and at most 1000000 nonzero coefficient products, including prefix
verification. The recurrence order is at most 4. Unlike the earlier k-step
slice, some exponential sections exceed the digit cap before index 4096.
Such a request is an unavailable bounded calculation, not nonmembership or
an identity counterexample. Previous coefficients have at most10000 digits;
the constructor bounds all |Q_j| below 10^7: use the maximum matrix row sum 3,
stride at most 12, and the geometric coefficient at most 3^12. All seed source
indices are at most 47. The second-order seeds have absolute value at most
2*3^47<10^25, and the polynomial and geometric seeds obey the same loose
bound. Therefore |P_j|<10^33. Partial integer sums then have fewer than
10010 digits before the completed-coefficient check. These are resource
bounds for this retained constructor slice, not for arbitrary rational models.

Independent tests compare every retained record against direct source-index
evaluation, check full denominators and seeds, reject changed sources/models
and index maps, and exercise safe boundary windows and a digit-limit refusal.
The pair audit is the deduplicated union of: every ordered pair within one
source family and stride; every ordered pair sharing stride and residue;
and both directions between every new model and the retained unit-origin
KFOR-LR-02-01-01 anchor. It checks this stated grammar, not all ordered pairs
among every retained model or any archived census.

Reproduction:

    node --test tools/test_sequence_section_models.mjs
    python -B tools/check_sequence_section_models.py --output sections-audit.json

Finite checks audit the implementation. T1/T2 provide the unrestricted formal
identities. All predecessor gaps, external source identities and global
intersections remain separate obligations.
