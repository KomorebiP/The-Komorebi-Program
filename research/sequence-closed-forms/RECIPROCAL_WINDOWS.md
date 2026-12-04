# Exact normalized reciprocal EGF windows — SFA-20
Author: Komorebi P.

These identities concern declared integer sequences and formal generating
functions over Q. The source definition is retained in
`docs/demonstrations/SEQUENCE_SHAPES.md` and `tools/sequence_atlas.py`.
Existing source attributions, parameter IDs, offsets, terms, OEIS comparisons
and all earlier representations remain intact.

## SFA-20:T1 — direct normalized recurrence

For integers N>=1 and r>=1, define

    D_N(t)=sum(q>=0) (-1)^q t^(Nq)/(Nq)!,
    D_N(t)^(-r)=sum(n>=0) a(n) t^(Nn)/(Nn)!.

The identities are formal; no analytic convergence is needed. Put x=t^N,
E(x)=sum(k>=0) d(k)x^k, d(k)=(-1)^k/(Nk)!, and H(x)=E(x)^(-r).
Since E(0)=1, its inverse and every positive integral inverse power exist
uniquely in Q[[x]]. Formal differentiation gives E H'=-r E' H. Write
H(x)=sum(n>=0) h(n)x^n and compare x^(n-1). For every n>=1,

    n h(n)=-sum(k=1..n) (n+(r-1)k) d(k) h(n-k).

Multiply by (Nn)! and use a(n)=(Nn)! h(n). Then a(0)=1 and

    n a(n)=sum(k=1..n) (-1)^(k+1)
             (n+(r-1)k) binom(Nn,Nk) a(n-k).

Conversely, this recurrence and a(0)=1 uniquely determine h(n) over Q, by
division by the positive integer n. Thus the recurrence identifies every term
of the declared source sequence, not only its stored finite prefix.

The values a(n) are integers. An EGF product with integer normalized
coefficients has integer normalized coefficients by binomial convolution.
D_N(t) has such coefficients and constant coefficient one. Comparing
coefficients in D_N(t) B(t)=1 recursively constructs B(t) with integer
normalized coefficients, without division by n. Taking the r-fold EGF product
B(t)^r preserves integrality. Division by n in the direct recurrence is
therefore exact. The implementation also checks zero remainder before division.

The index n is compressed. The ordinary source degree is Nn, and the returned
integer includes the factor (Nn)!. It is not the ordinary coefficient h(n).
This EGF declaration supplies no rational P/Q ordinary generating function or
universal solution-space transfer. No new external OEIS identity is admitted.

## SFA-20:T2 — retained population and binding

There are 15*8=120 retained parameter records: N=2..16 and r=1..8.
The 21 atlas records use N=2..8, r=1..3 and retain all 64 original terms;
the 99 complementary parameter records retain all 24 terms. No record or
family is added. Each receives one namespaced explicit recurrence
representation and a separate typed EGF constructor. These are representations
of existing declarations, not claims of 120 new or pairwise distinct sequences.
Some r=1 recurrences were already recorded in prose; their explicit formula
cards retain that mathematical content with the normalized convention.

Before extension, the worker checks the full parameter grammar, encoded ID,
collection, defining source, offset, degree convention, definition, complete
prefix and indexed source receipt. The unchanged source receipt hashes

    [id, collection, offset, index_symbol, terms, source_degrees_or_null].

Atlas receipts originally had no explicit degree array. It remains null in
their original payloads; the new calculation separately records the exact
ordinary source degrees Nn. A separate constructor digest hashes

    [id, collection, 0, N, r, defining_source, proof_source,
     constructor_type, initial_value, normalization].

Every stored coefficient is recomputed from the declared constructor. Forging
a prefix and recomputing its source digest therefore still fails. Receipts and
CSV retain both compressed indices and ordinary source degrees, with no
fabricated rational-model digest or archived endpoint admission.

## SFA-20:T3 — finite implementation audit

The independent primary checker first computes the EGF denominator D_N(t)^r
by repeated binomial convolution, then inverts that denominator. Production
uses the direct differentiated recurrence. For r=1 those inverse recurrences
coincide algebraically. A second check evaluates the finite ordered-composition
formula, independently of either recurrence, at n=0..10 for every retained
parameter pair. The actual source records are also checked in the generated
reader and its real worker.

The audit compares all 120 constructors at n=0..95, two boundary windows and
three rejected mutations per record. These finite checks audit implementation;
the formal derivation establishes the identity. No historical novelty, global
canonical distinctness or new Lean/kernel verification is claimed.

## SFA-20:T4 — resource bounds

Browser requests use local indices 0..127 and 1..64 values, with last index at
most 127. Source degree is at most 16*127=2032. Completed values are limited
to 10000 decimal digits, with at most 3000000 counted integer operations and
an 8-second cooperative arithmetic deadline checked within 1024 counted steps.
These are application limits, not OS CPU or memory limits. Asynchronous source
and constructor hashing are outside the arithmetic deadline; worker cancellation
remains available.

Intermediate sizes have a uniform bound. For n>=1, the finite composition
formula bounds |h(n)| by 2^(n+r-1) times the number 2^(n-1) of ordered positive
compositions of n. Thus |h(n)|<=2^(2n+r-2)<=2^260<10^79 in the retained range.
For m=Nn<=2032<2048, m!<=2048^2048<10^8192, so |a(n)|<10^8271.
Each recurrence summand has at most an additional factor 8n<10^4 and a
binomial coefficient at most 2^2032<10^612. Summing at most 127 summands keeps
every partial sum below 10^8890 in absolute value. The binomial row is generated
one coefficient at a time; its temporary product is bounded by 2032*2^2032.
Only the selected multiples of N and at most 128 sequence values are retained.

The counted loops use at most 3*16*sum(n=1..127)n for binomial rows,
5*sum(n=1..127)n for recurrence summands and 2*127 for exact division: fewer
than 431040 counted operations. Syntax, hashing and output serialization are
not charged as integer arithmetic. A deadline may still make a valid request
unavailable on a slow device. Unavailable computation is not nonmembership,
a zero term or a mathematical counterexample.
