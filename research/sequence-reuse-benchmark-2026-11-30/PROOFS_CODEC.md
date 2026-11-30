# SRB-01: independent exact codec and complete cost checking

Author: Komorebi P.

The fixed scope string is:

`Aligned local indices n>=0 over Q; archived offsets retained as metadata; source identities CONDITIONAL.`

This decoder uses only the standard library and imports no encoder, producer
arithmetic, selector or archive search. It handles exactly the eight frozen
signed advances. Correct decoding and exact cost accounting do not themselves
establish held-out savings, general compression or new source identities.

## SRB01-C01. Canonical rational functions and one-sided shifts

Let P,Q be polynomials over Q with Q(0) nonzero. For P nonzero, Euclidean
division computes the monic gcd G. Exact division yields coprime P/G,Q/G;
scaling both by the reciprocal denominator constant gives Q_c(0)=1. This
representation is unique: cross multiplication of coprime fractions forces
a common nonzero scalar, removed by the constant normalization. Zero is 0/1.
The checker uses an independent Fraction polynomial implementation.

For A(x)=sum a(n)x^n, a(0)=P(0)/Q(0). The numerator P-a(0)Q has zero constant
term, so exact division by x gives (A-A(0))/x, the generating function of
a(n+1) on every local n>=0. Iterating this operation k times and multiplying
by the fixed integer c proves the displayed c*S^k identity, including finite
inputs, nonunit integer Q(0), zero inputs and every initial boundary. A raw
x^-k multiplication without these subtractions is not accepted. No finite
prefix agreement is used as the identity proof. Offsets are preserved metadata;
they do not modify these local shifts.

`verify_word(source,target,op)` compares exact polynomial cross-products with
the target's raw P/Q after deriving c*S^k A. It returns false for an exact
inequality within this finite bank; malformed input and engineering caps raise
ValueError, with ResourceLimit distinguishing a cap. No result quantifies over
operators outside the eight frozen descriptors.

## SRB01-C02. Exact raw-presentation restoration

An advance record names an explicitly available source and one frozen word.
Let P_c/Q_c be the independently derived canonical output. Its restorer H is
a rational polynomial, not a new operator and not a tail correction. The
decoder computes H*P_c and H*Q_c exactly, requires integer coefficients and a
nonzero constant denominator, and pads only with zero coefficient strings to
the declared original array lengths. Truncation is forbidden. It retains the
target dictionary ID and stored integer offset.

The target SHA-256 is checked against canonical JSON of this complete raw
model, including ID, offset and both padded arrays. Consequently an accepted
record recovers its committed literal presentation, including trailing zeros
and common polynomial factors. A restorer cannot change the rational function:
it multiplies numerator and denominator by the same nonzero H. For zero output,
P_c/Q_c=0/1; H still charges the entire restored raw denominator when needed.

A digest commits to the displayed raw model but is not external archive
authentication by itself. When expected_models is supplied, every available
source and every output is also compared literally with its audit model. That
mapping is never used to recover a missing source or target. Source identities
remain CONDITIONAL even after a successful pinned-archive audit.

## SRB01-C03. No hidden inputs, target chains or scope promotion

Only explicit common inputs and the bank profile's transmitted source
dictionary are available for an advance. Its source must also occur as a
declared task input for that target. A source-reference entry must name the
same target ID, with no alias renaming; it cannot refer to another target
entry. No dependency cycle or external model lookup is available to decoding.
Repeated task targets share a single encoded target entry and are returned
in declared task order, with multiplicity retained.

Literal profile has empty source and bank dictionaries. It permits literal
targets and same-ID references to explicitly supplied common models. Bank
profile carries all eight exact descriptors, including unused ones. Unknown
fields are rejected; no full/tail, modular, residual or unrestricted operator
metadata can silently enter this codec. The checker does not certify encoder
greediness, the selection split or global cost optimality; these are separately
audited benchmark obligations.

## SRB01-C04. Disjoint complete logical costs

Canonical bytes are compact UTF-8 JSON with recursively sorted ASCII object
keys and no ASCII escaping of values. The complete bundle partitions into
the sources, bank, targets and tasks JSON value bytes plus the remaining
envelope bytes. Keys, delimiters, support declarations, hashes and scope
metadata therefore remain charged in the actual enclosing object. The four
value parts plus other_envelope equal bundle_bytes; the total is not added
again to its parts.

Support paths and their order are fixed:

- Literal: src/literal_codec.py, data/literal-proof.md.
- Bank: src/reuse_codec.py, src/check_reuse.py, PROOFS_CODEC.md.

With root supplied, every support declaration is checked against the actual
file length and SHA-256. Support is charged as raw file bytes, not as JSON
strings with escape expansion. Without root, decoding still checks the
mathematical payload but support authentication is unavailable and the cost
report explicitly sets support_authenticated=false. Such a report is not an
authenticated complete-cost measurement.

Complete logical bytes are bundle_bytes + support_bytes + common_input_bytes.
An empty common dictionary means no common-input transmission and costs zero;
a nonempty dictionary is charged once as its complete canonical JSON, including
all model IDs, offsets, arrays, keys and delimiters. No already-available-source
assumption is silently made. The benchmark's source-preloaded context must use
its exact declared source dictionary equally on both sides; decoder acceptance
alone does not certify this evaluation policy.

The research distribution and ZIP, reference archive, selection/evaluation
drivers and expanded audit reports are separate reproducibility material.
They cannot be supplied to the decoder as hidden side information, and their
distribution size is not the logical codec compression ratio. A full-corpus
lookup baseline has a different declared information premise and must remain
separate.

## Bounds and claim limits

Raw source and restored target arrays have at most 17 integer strings, at most
64 decimal digits each, with nonzero denominator constant. Fraction numerator
and denominator bit lengths are capped at 8192; intermediate polynomial degree
is capped at 64. The bundle has at most 512 tasks. Invalid types, booleans in
integer fields, noncanonical rational strings, invalid lengths, absent sources,
altered frozen descriptors and inconsistent raw digests are rejected. A resource
cap is unavailable evidence, never a proof that no bank word or larger grammar
could work. The parent bounded benchmark supplies the outer wall/log limits.

The codec preserves fixed formal rational models, their raw presentations and
metadata. It supplies no universal recurrence-solution-space transfer, integer
coefficient operator theorem beyond the printed identities, source-coverage
growth, unique formula count, historical novelty or formal-kernel verification.
