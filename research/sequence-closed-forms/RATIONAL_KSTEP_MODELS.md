# Retained rational models for k-step declarations — SFA-15
Author: Komorebi P.

This phase integrates existing formula records. It adds no sequence record,
family, OEIS admission, archived census endpoint or global distinctness claim.
The following are CLASSICAL / EXACT formal identities under their assumptions.

## SFA-15:T1 — the original rational model and complete recurrence

Fix integers k>=2, r>=1, c>=1 and put D(x)=1-c(x+...+x^k).
The retained weighted declaration is A(x)=D(x)^(-r). Since D(0)=1,
its formal expansion exists uniquely in Z[[x]]: expand each of the r
inverse factors as a geometric series. Every coefficient uses only finitely
many integer terms. Put P=1, Q=D^r and s=kr. Then Q_0=1, deg Q=s, and

    a_n + sum(j=1..min(n,s)) Q_j*a_(n-j)=P_n, n>=0.

This is coefficient comparison in QA=P, with missing polynomial coefficients
zero. In particular, from n>=s the recurrence is homogeneous and has only
nonnegative source indices. Its first s defining values determine every later
value uniquely by induction. This is a safe recurrence order and start; no
minimality claim is required. Original integer P/Q arrays are retained.

For the conventional zero-seeded k-bonacci declaration, take r=c=1 and
P=x^(k-1), Q=D, s=k. The first k-1 values are zero and the next is one.
Coefficient comparison gives the same full-index statement and the usual
homogeneous recurrence for n>=k. The local origin remains zero. Replacing
this P by 1 would remove the zero prefix and is not an allowed simplification.

These identities instantiate the maintained source definition and finite
binomial construction in `research/sequence-connections/IDENTITIES.md`,
section "Generalized k-step coefficients". Its finite hypergeometric cutoff
and source attributions are preserved unchanged.

## SFA-15:T2 — precise retained population and new views

The population comprises the existing 120 KFOR-LR records with k=2..16,
r=1..4, c=1,2, and the ten KFOR-KB records with k=7..16 and conventional
zero seeds. Every parameter is retained explicitly. The 90 weighted records
with r>1 gain a constant-coefficient recurrence view. Records whose existing
recurrence already has that form gain no duplicate representation.

The original 2,394 records, stored terms, offsets, four original k-step
representations, attributions and finite OEIS comparison receipts are retained.
Adding P/Q metadata does not establish an external OEIS identity. Record
receipts bind indexed stored data; separate model receipts bind ID, origin and
original P/Q. The shared checker continues to concern fixed models over Q,
with its original causal valuation criterion. Its archived cohort, modular
rules and census totals are separate and unchanged.

## SFA-15:T3 — exact windows and provenance

Before extending a selected record, the worker checks its complete constructor
against the ID and all parameters, original P/Q, recurrence start and complete
seed vector. It rehashes the indexed record receipt and checks every stored
value against the model: 24 values for weighted records and 48 for standard
zero-seeded records. It then computes the requested window by exact rational
coefficient recurrence. Every retained declaration here gives integers by T1.

Indexed windows, CSV, downloadable calculation receipts, saved selections and
comparison plots use the existing reader. Parameter exploration reuses the
existing family calculator. Calculation receipts retain both hashes, the
original model, all parameters, proof URLs, index origin and receipt payload.
Hashes alone are not proofs of external source identity.

The exact window bounds start to 0..4096, count to 1..64, and integer
coefficients to 10,000 digits. The prefix and requested expansions together
are capped at 1,000,000 coefficient products. Constructor
validation is separately bounded by k<=16, r<=4, c<=2 and degree<=64. An
unavailable bounded computation is not a negative mathematical result.

The stored prefix is also checked using the unchanged rational series engine.
The requested extension uses integer coefficient comparison from T1: start
with P_n and subtract Q_j*a_(n-j), then retain the resulting integer. Induction
in n proves that this computes the same unique expansion as the rational
engine. It counts every nonzero coefficient product and checks the size of
each completed coefficient, without reducing rational fractions after every
integer product. Only the checked retained constructors use this path.

For these constructors intermediate integers are bounded as well. The base
inverse of D has b_0=1 and 0<=b_n<=3^n when c<=2. Indeed b_n is c times a
partial sum of preceding b_j, and comparison with the full sum gives the
bound by induction. Its r-fold product therefore has
0<=a_n<=binomial(n+r-1,r-1)*3^n <= (n+r)^(r-1)*3^n.
For n<=4159 and r<=4 this is less than 10^2092: use 3^2<10,
3^4159<10^2080 and 4163^3<10^12. The conventional zero prefix
only shifts a base coefficient to a smaller index. Also sum_j |Q_j| <=
(1+kc)^r <= 33^4 < 10^7, so every partial coefficient-comparison sum has
absolute value at most 1+33^4*10^2092 < 10^2100. Thus neither a completed coefficient
nor an intermediate integer can reach the 10,000-digit bound within this
retained population. This is a constructor-specific bound, not a new bound
for arbitrary archived rational models.

Reproduction in the maintained repository:

    node --test tools/test_sequence_kstep_models.mjs
    python -B tools/check_sequence_kstep_models.py --output kstep-model-audit.json

Finite coefficient, prefix, export, binding and rejected-mutation checks audit
the bounded implementation. T1 supplies the unrestricted formal identities.
Global canonical intersections, external identities, historical novelty,
minimality and broader singular/modular semantics remain unassessed.
