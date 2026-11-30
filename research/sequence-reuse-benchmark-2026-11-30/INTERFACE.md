# SRB-01 frozen codec and evaluation contract

Author: Komorebi P.

This contract precedes task selection and evaluation. No bank outcome, new cost
result or witness has been computed for this delta. Network is needed only for
authorized GitHub publication, CI/Pages and live verification. Local mathematics
and portable replay require no internet or new dependencies.

## Population, selection and scope

Use the hash-pinned 41,013 archived rows /40,989 aligned canonical rational
objects from the SBC/Round II input. Keep aliases in one canonical hash group;
use the smallest numeric label as that group's representative, retaining its
offset and literal integer coefficient arrays (including trailing zeros).
Eligibility uses raw degrees<=16 and coefficient decimal digits<=64, with
nonempty P,Q, Q(0)!=0. It does not use operator success or costs.

For canonical ID h, bucket=integer(SHA256('SRB01:split:v1|'+h)) mod4.
Bucket0 is training validation, bucket1 held out. No endpoint crosses these
partitions. Buckets2/3 are reserved for calibration. The bank already scanned
the historical cohort: held out means for this new codec evaluation, not
historically unseen data. The eight bank entries are fixed before either split.

Within each bucket, group eligible representatives by their literal Q tuple.
Order models by SHA256('SRB01:order:v1|'+canonical_id). Select the first64
training sources and first256 held-out sources whose Q group has another
canonical object. Each source has two tasks: (1) the next member of its Q group
in that hash order, wrapping; (2) the first member after the source's hash in
the complete bucket's circular order with a different Q. Tasks alternate
same-denominator/cross-denominator, giving128 training and512 held-out tasks.
No bank-pair success ledger is read for this blind selection. Repeated targets
are retained as distinct tasks and deduplicated in both encoded target pools.

Eight calibration tasks are separately selected by smallest
SHA256('SRB01:calibration:v1|source_canonical+'|'+target_canonical) among archived
distinct-canonical G-class edges, eligible at both ends in buckets2/3. They are
known-positive controls, not held-out evidence or part of a success-rate claim.
Retain all blind failures and engineering unavailability; never replace tasks.

## Exact grammar and decoder

Only B(n)=c*A(n+k), c in{-2,-1,1,2}, k in{1,2}, n>=0 over Q. This is the frozen
eight signed-advance subset of the earlier56-bank, not the full bank. IDs:
SRB01:G:m2:k1, m2:k2, m1:k1, m1:k2, p1:k1, p1:k2, p2:k1, p2:k2.
Each descriptor has exactly {id,gain,shift}, with gain an integer string.
All are full-index fixed-object maps. No tail, modular or universal-solution
scope is inferred. Original source and target offsets remain metadata; the
shift acts on aligned local indices, not absolute OEIS indices.

For A=P/Q compute its first k coefficients exactly by the raw recurrence.
Then c*S^k A=c*(P-Q*sum_{j<k}a_j*x^j)/(x^k*Q). Remove the forced x^k factor;
this proves a complete rational identity, not a finite-prefix fit.

Model wire shape: {id:'A000035',offset:0,p:['0','1'],q:['1','0','-1']}.
Define model digest SHA256(canonical compact UTF8 JSON of that complete model).
Canonicalization C(P/Q) cancels the monic polynomial gcd over Q and scales its
denominator constant to1; zero uses0/1. For a matching target raw P_t/Q_t,
store H=Q_t/Q_c as an exact rational polynomial and the original two array
lengths. Require H*P_c=P_t and H*Q_c=Q_t. Decoder multiplies, verifies integer
coefficients and pads only to the stored lengths, recovering the literal raw
presentation, label and offset exactly. H is charged restoration DATA; it is
neither a tail correction nor an uncharged normalization. Rational strings are
canonical signed integers or reduced numerator/positive-denominator strings.

## Bundle shape (SRB01-bundle-v1)

    {
      schema,author,profile,dataset_sha256,index_scope,support,
      tasks:[{id,source,target}],
      sources:{A_id:model},
      bank:{operator_id:{id,gain,shift}},
      targets:{A_id:entry}
    }

profile is literal or bank. support is an ordered list of
{path,sha256,bytes}; the corresponding raw files are part of the logical
description. source_identity='CONDITIONAL' belongs in index_scope, a fixed
string shared by both profiles. tasks are preserved in declared order.
Entries have one of these exact shapes:

    {kind:'literal',sha256,model}
    {kind:'source',sha256,source}
    {kind:'advance',sha256,source,operator,offset,p_length,q_length,restorer}

Target key supplies the id for advance entries. source entries may refer only
to an explicitly available source model, never another target or the evaluator's
full corpus. Literal entries retain the complete model. Decoder validates all
digests, IDs, offsets, bank descriptors, unit assumptions and raw array lengths.
No external archive lookup is allowed during decoding. Output is the ordered
list of task target models (including repeated requests).

The literal profile transmits only literal targets or references to already
provided source models. Its sources and bank fields remain empty. Bank profile
always transmits all eight frozen entries, including unused ones. A greedy
encoder processes target IDs numerically, considers matching operators only on
sources appearing in tasks for that target, and chooses the smallest incremental
canonical JSON bytes of an entry plus any not-yet-transmitted source model.
Tie: literal, then source id, then operator id. No global optimum is claimed.
Record cost must include the new source dictionary key and delimiter charge.
All retained source models are explicit; no hidden source access or dependency
cycle is permitted. If a source is already in the explicit input dictionary,
a source-reference entry is allowed. No later optimization passes are used.

## Costs and profiles

Canonical wire JSON: sorted ASCII field keys, compact separators, UTF8, no ASCII
escaping of values. Disjoint components of each bundle are sources value,
bank value, targets value, tasks value, and other envelope bytes. Their sum is
exactly bundle_bytes; do not add that total to the components.

Complete logical bytes=bundle_bytes+all raw support bytes+explicit common-input
bytes. Baseline support: src/literal_codec.py and data/literal-proof.md. Bank
support: src/reuse_codec.py, src/check_reuse.py and PROOFS_CODEC.md. Charge all
these fixed descriptions even if the bank is unused. Evaluation/selection
drivers and the reference archive are separately reported reproducibility
material, not secretly available to either decoder.

Two source contexts: standalone (no common models) and source-preloaded (the
unique task source models in this exact prefix are transmitted once as a
canonical JSON dictionary, identically charged to both encodings). A baseline
target already in that dictionary uses a source reference too. No zero-cost
source premise is used in the complete totals. Report also the stronger
full-corpus-available lookup baseline: if every target is already available,
its additional model payload is zero and operator reconstruction is unnecessary.

Evaluate held-out prefixes1,8,32,128,256,512 in fixed task order, with no repeated
synthetic batches or duplicated records counted as new reuse. Report exact
total savings literal-minus-bank, percentages only with their denominator,
matched-task count, encoded target count, literal fallbacks, unique sources,
unused operators and restoration bytes. The complete research ZIP is measured
separately and is not a codec compression ratio. An optional provenance-inclusive
comparison adds the pinned reference archive and audit/selection artifacts
equally to both totals; it must not make them available as decoder side data.

## Bounds, controls and interpretation

Default exact integers/Fraction only; input degree16/digits64, intermediate
polynomial degree64 and rational numerator/denominator bits8192. At most8
operator tests per task,128 training/512 held-out/8 calibration tasks, outer
wall180seconds, combined logs1MiB. A cap is unavailable, not a bank exclusion.
An exact eight-word failure excludes only those eight printed words for those
fixed models. Literal fallback is always retained and charged.

Independent decoder/checker must not import producer arithmetic. Verify every
decoded output against the pinned raw archive, independently reserialize all
costs, and reject changed bank/source IDs, gain/shift, target digest/offset,
restorer, array lengths, false full/tail metadata and support-cost mutations.
Include zero, finite, nonunit Q(0), forward-shift boundary and large-integer
synthetic cases; finite prefixes are supplementary only.

No browser bank controls are added unless measured total held-out savings or a
separate task benefit supports them. A null result is retained and published
with its scope. No new OEIS labels, global bank count, unrestricted compression,
historical novelty, external review or Lean verification is established.
