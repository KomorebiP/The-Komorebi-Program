# Exact constructors for the remaining classical sections — SFA-19
Author: Komorebi P.

The identities below are CLASSICAL / EXACT identities of declared integer
sequences. They supply no external OEIS identity, novelty, minimality or
archived census admission. Original definitions are retained in
`tools/sequence_atlas_reference.py`; the Stirling definitions and counting
argument also appear in `docs/demonstrations/STIRLING_BELL_FUBINI.md`.

## SFA-19:T1 — factorial and binomial-ratio sections

For every integer d>=1 and integer j with 0<=j<d, put m=dn+j and a(n)=b(m)
for n>=0. The three source definitions are

    factorial:        b(m)=m!,
    central binomial: b(m)=(2m)!/(m!)^2,
    Catalan:          b(m)=(2m)!/[m!(m+1)!].

Cancellation of finite factorial products gives, for all n>=0,

    D(m)*a(n+1)=U(m)*a(n),

where

| Source | U(m) | D(m) | a(0) |
| --- | --- | --- | --- |
| factorial | product(h=1..d)(m+h) | 1 | j! |
| central binomial | product(h=1..2d)(2m+h) | product(h=1..d)(m+h)^2 | binom(2j,j) |
| Catalan | product(h=1..2d)(2m+h) | product(h=1..d)((m+h)(m+h+1)) | binom(2j,j)/(j+1) |

All denominator factors are positive at m>=0. Thus the stated initial value
and recurrence uniquely determine the entire sequence over Q, and the
displayed factorial formulas identify its integer values. For completeness,
the Catalan quotient is integral because

    binom(2m,m)/(m+1)=binom(2m,m)-binom(2m,m+1).

The last equality follows from binom(2m,m+1)=m*binom(2m,m)/(m+1), including
m=0 under binom(0,1)=0. These are recurrences with index-dependent
coefficients. No constant-coefficient recurrence or rational P/Q ordinary
generating function is inferred.

## SFA-19:T2 — Bell and Fubini sections

Let S(m,k) count partitions of an m-element labelled set into k nonempty
unlabelled blocks. Set S(0,0)=1 and S(m,k)=0 outside 0<=k<=m. The final
element either joins one of k existing blocks or forms its own singleton;
these disjoint alternatives give

    S(m+1,k)=k*S(m,k)+S(m,k-1).

Summing the disjoint classes by their number of blocks gives the Bell number
B(m)=sum(k=0..m)S(m,k). Ordering the k blocks in k! ways gives the Fubini
number F(m)=sum(k=0..m)k!*S(m,k). Both have value 1 at m=0. Consequently
the two section formulas are, for integers d>=1, 0<=j<d and every n>=0,

    a(n)=sum(k=0..dn+j) w(k)*S(dn+j,k),
    w(k)=1 for Bell, and w(k)=k! for Fubini.

This triangle and its initial row determine every value by integer
operations. The local index is n; both the sum limit and the Stirling row
use the original source index dn+j. The original EGF coefficient formulas
and root-of-unity source-power formulas remain unchanged.

Independent finite checks use different constructions. Choose k of the other
m labels to lie outside the last label's block, and partition those k labels.
The last block consists of the remaining labels together with the last label, so

    B(m+1)=sum(k=0..m) binom(m,k)*B(k).

For m>=1, choose a nonempty first block of k labels in an ordered partition;
the remainder is an ordered partition of the other m-k labels. Thus

    F(m)=sum(k=1..m) binom(m,k)*F(m-k).

Together with B(0)=F(0)=1, these binomial recurrences supply independent
references for the production Stirling construction. Finite agreement is
evidence for implementation, while the arguments above give the identities.

## SFA-19:T3 — binding and population

The maintained population is five existing parents, strides d=2..12 and
residues j=0..d-1: 5*sum(d=2..12)d=385 existing records. Each gains one
representation: a local-index recurrence for the three ratio families, or
an explicitly indexed finite Stirling sum for Bell/Fubini. No sequence
record, family, typed library relationship, P/Q model, OEIS admission or
archived endpoint is added. Different parameter records are not asserted
to define pairwise distinct sequences.

Before extension the worker validates the exact parameter grammar, the
parameter-encoded ID, source and parent, offset zero, source-index map,
constructor type, initial value, complete 24-term source prefix and its
indexed SHA-256 receipt. The receipt hashes

    [id, collection, offset, index_symbol, terms, source_degrees].

A separate constructor digest hashes

    [id, 0, source, stride, residue, parent, proof_source,
     constructor_type, initial_value, weights_or_null].

The complete prefix is recomputed from the constructor, including when a
request begins beyond it. A forged prefix with a recomputed record digest
therefore still fails. Receipts and CSV retain both local and source indices
and the constructor digest; they contain no fabricated rational-model hash.
Selection, family tools, saved workspaces, export and optional tool controls
use the existing reader. Non-P/Q constructors are not rational connection
endpoints and do not alter the archived modular population.

## SFA-19:T4 — resource bounds and interpretation

Requests use start 0..4096 and count 1..64. The largest source index is at
most 8192 for ratio families and 1024 for Stirling families. Completed
coefficients are limited to 10000 decimal digits. The engine counts at most
3000000 BigInt arithmetic steps and checks an 8-second cooperative arithmetic
deadline at intervals of at most 1024 counted steps. This is not an OS CPU
limit or a bound on asynchronous hashing. Worker cancellation remains available.

For the ratio families, each product has at most 24 factors, each at most
16384. Hence U(m)<=16384^24<10^102. Multiplying a retained coefficient of
at most 10000 digits by U uses fewer than 10103 decimal digits. Division
is by a positive integer and is checked for zero remainder before updating.
The next completed value is checked before it can be returned or reused.

For 1<=m<=1024, a set partition injects into functions from its label set to
itself by mapping each label to the least element of its block. Thus
B(m)<=m^m, and F(m)<=m!*B(m)<=m^(2m). These bounds have fewer than 6167
decimal digits at m<=1024. Every Stirling entry, factorial weight, weighted
summand and nonnegative partial sum obeys the same loose bound. At m=0
the sole entry and output are 1. Only two rows, factorial weights and the
requested/prefix values are retained; the full infinite triangle is not stored.

These bounds constrain intermediate size without asserting that every
syntactically allowed request finishes within its deadline. A rejected
source-index, digit, operation or time request is an unavailable bounded
calculation, not nonmembership, a zero value or an identity counterexample.

## Reproduce

    python -B tools/check_sequence_classical_sections.py --output classical-audit.json
    node --test tools/test_sequence_classical_sections.mjs

The Node unit suite needs Python on PATH, or its executable in PYTHON. Both
commands use standard libraries. Browser checks additionally need the existing
Playwright/browser setup; no dependency is installed by these commands.
The finite audit checks all 385 constructors at local indices 0..71, five
boundary windows and 1155 rejected mutations. Its exact tested scope is in
the machine-readable result; it is not an unrestricted theorem test.
