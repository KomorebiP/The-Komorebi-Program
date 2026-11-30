# SRB-01: soundness, finite decisions and complete costs

Author: Komorebi P.

## SRB01-T01. Accepted raw-model decoding (EXACT, conditional input semantics)

Let A=P/Q in Q[[x]], with Q(0) nonzero. For fixed c in{-2,-1,1,2} and
k in{1,2}, subtract the exact initial polynomial sum_{j<k}a(j)x^j and divide by
x^k. Then B(x)=c*(A(x)-sum_{j<k}a(j)x^j)/x^k has coefficients c*a(n+k)
at every aligned local n>=0. No Laurent boundary terms are discarded.

The independent decoder normalizes B=P_c/Q_c with Q_c(0)=1. For an entry
constructed from a given raw target, its restoration polynomial H satisfies
the literal identities P_t=H*P_c and Q_t=H*Q_c. Q_t(0) nonzero
implies H nonzero. Raw integer coefficients, stored lengths, ID, offset and
complete-model digest are checked. The encoder/decoder round trip therefore
recovers that raw presentation and the exact full-index fixed-object identity.
Zero output, finite inputs and nonunit raw denominator constants are included.
See PROOFS_CODEC.md SRB01-C01 through C03 for the separate acceptance proof.

For an arbitrary input record, decoding defines a raw output model and proves
its printed word identity. Identifying that output with a particular archived
record additionally requires literal comparison with the expected raw record,
as performed throughout this benchmark and its calibration audit. SHA256 is an
integrity/commitment convention, not an injectivity axiom or a substitute for
that literal comparison. This clarifies the word 'committed' in the charged
codec proof without changing its bytes or the recorded cost experiment.

Raw offsets are retained as metadata; k acts on local indices. Matching archive
bytes does not establish a new source-to-model identity. No recurrence solution
space, modular reduction, tail correction or source-coverage conclusion follows.

## SRB01-T02. Complete declared cost (EXACT encoding convention)

Let J be sorted compact UTF8 JSON. For each bundle, the JSON values of sources,
bank, targets and tasks are disjoint. Define other_envelope=|J(bundle)| minus
their lengths. The five components sum exactly to bundle_bytes. Add each raw
support file once and the explicit common source dictionary once. These are
complete logical bytes under the specified codec. The same explicit common
dictionary is charged to the literal and bank encodings. Repeated target IDs
are deduplicated on both sides. Used and unused frozen bank entries are charged.

The codec does not use the reference archive during decoding. That archive,
evaluation drivers and the research ZIP are separate reproducibility material.
Whole-corpus side information permits a different, stronger ID-lookup baseline.
These conventions prove the reported accounting identities, not a minimum
description length, global greedy optimum or unrestricted compression bound.

## SRB01-T03. Selected eight-word decision (COMPUTATIONAL exact arithmetic)

The frozen split has128 training tasks and512 held-out tasks, each half
same-denominator and half cross-denominator. For all640 blind tasks, every one
of the eight fixed words fails its exact rational polynomial cross-product.
Both implementations agree on all5,184 word decisions including8 positive
calibration tasks. There are no resource refusals. This is a complete finite
bank check for these selected fixed models, not an unrestricted impossibility
theorem or success-rate estimate for other task distributions. Historical
coverage already included this bank; held out is relative to the new evaluation.

All32 encoded literal/bank bundles across six held-out prefixes and full
training/calibration sets decode to their exact requested raw targets and have
independently equal complete cost partitions. At512 held-out tasks the bank
costs22,524 bytes more in each context. There is no positive held-out saving
at any retained prefix. Separate calibration-forced advance decoding exercises
the word path without replacing the greedy measured choices.

The producer tests also compare1,280 finite recurrence values across zero,
finite, nonunit, repeated-pole and large-integer fixtures. These supplementary
finite checks are not the proof of the all-index identities. Checker mutations
cover source/bank IDs, shifts/gains, digests, offsets, restorer/lengths, forbidden
scope fields and support-cost declarations. Local author reviews remain local;
no external review or formal-kernel grade is implied.
