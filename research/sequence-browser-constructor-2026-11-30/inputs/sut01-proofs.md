# SUT-01: deduplicated modular scope and tail certificates

Author: Komorebi P.

## SUT01-T01. Projection and reduction to four prime scopes (EXACT)

Fix integer endpoint presentations A=P/Q and B=R/S, with their archived
labels and offsets. Membership in M_m means Q(0), S(0) are units modulo m
and there are integer polynomials N,D with D(0) a unit modulo m and
N P S = D R Q modulo m. Both endpoints use aligned local index zero.
This is the fixed-model rational causal grammar of UWS-01, not a universal
operator between recurrence solution spaces.

If p is prime and p divides m, reduce every coefficient modulo p. A unit
modulo m remains a unit modulo p: reducing its multiplicative inverse proves
this directly. Thus all three unit guards and the polynomial identity remain
valid, and M_m is contained in M_p on the same label universe. Ineligible
endpoints are absent; no alternate integral presentation is silently supplied.

Let D={2,3,4,5,6,7,8,9,12,16,25,27,30,72,432,900}. Every m in D has a
prime divisor in P={2,3,5,7}, and every p in P belongs to D. Projection gives
union_{m in D} M_m contained in union_{p in P} M_p; the reverse containment
follows from P contained in D. Hence the two unions are equal. No CRT gluing
or common operator is required for this existential union. In particular it
means admitted at **at least one** listed modulus, not at every listed modulus.

## SUT01-T02. Exact finite union accounting (EXACT set identities)

Use L, U={(a,b) in L²:a!=b}, C, F=C union P_f and T=C union P_t exactly
as in SOV01-T01. The cohort has 41,013 labels and 1,682,025,156 ordered
nonself pairs. Coincident rational functions with different labels remain
distinct endpoints. Let M_* be the union in T01. For each R in {C,F,T},

|M_* outside R|=|M_*|-|M_* intersection R|,
|R union M_*|=|R|+|M_* outside R|.

These are unions of endpoint predicates in alternative typed arithmetic
scopes. They are not unique formula counts and do not convert modular
identities into exact rational or integer identities. The full causal C
branch remains full-index in T. The F and T alternatives are not added.

The producer forms source-oriented target bitsets for all sixteen M_m,
checks each containment in every prime divisor scope, and compares the OR
of all sixteen with the OR of the four primes. It clears the diagonal before
counting. The separate checker transposes the relations and counts incoming
source bitsets by target. Exact finite partitions cover all label pairs;
neither program stores billions of individual pair records. Acceptance
requires both complete recounts, predecessor count reproduction, rejection
controls and fixed input hashes. Computation is finite evidence for this
cohort; it is not a proof of OEIS source identities.

## Tail construction

PROOFS_TAIL.md contains SUT01-T03 (exact residual identities), SUT01-T04
(cutoffs for the printed residuals) and SUT01-T05 (the degree-eight residual
bound for degree-32 endpoint presentations). The independent checker verifies
the polynomial identities, raw boundary values, cutoffs and complete costs.
Boundaries are data, and an eventual identity is never silently promoted to
a source-only full identity. No new label admission or novelty claim is made.
