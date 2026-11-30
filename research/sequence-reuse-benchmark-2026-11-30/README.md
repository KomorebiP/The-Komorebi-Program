# SRB-01: complete costs for a frozen signed-advance bank

Author: Komorebi P.

This delta benchmarks the eight target-independent words c*S^k, with
c in{-2,-1,1,2} and k in{1,2}, on fixed archived rational models over Q.
It adds a decodable, independently checked raw-model codec and an honest
literal fallback. It does not enlarge the historical bank or label census.

The task list was frozen before evaluation:128 training checks,512 held-out
checks and8 separately labelled known-positive calibration controls, using629
archived models. Alias-equivalent endpoints stay together; the three sets have
no endpoint overlap. Blind selection did not read the historical success ledger.
Half of each blind split shares literal denominators; the other half crosses
them. Read INTERFACE.md and results/selection.json for exact selection/caps.

Result:0/128 training and0/512 held-out tasks match any of these eight words;
8/8 calibration controls match. All5,184 word tests agree between two separate
exact polynomial implementations. No resource refusals occurred. This excludes
only the eight frozen words on those fixed selected models; it says nothing
about the full56-bank, unrestricted operators or the billion-pair predicates.

At512 held-out tasks, the445 distinct requested targets have these complete
logical costs in compact UTF8 JSON plus raw decoder/checker/proof support:

| Context | Literal | Bank plus fallback | Bank excess |
| --- | ---: | ---: | ---: |
| Standalone |134,535 bytes|157,059 bytes|22,524 bytes|
| Sources explicitly preloaded |143,334 bytes|165,858 bytes|22,524 bytes|

The preloaded case charges all27,634 common input bytes equally to both sides;
both also reuse214 already-present targets by reference. The bank still
transmits all eight entries and its fixed support even when unused. Source,
operator, target, lookup, restoration DATA, proof and checker descriptions are
charged. There is no held-out saving in this codec. No new browser bank controls
are justified by this result; the existing constructor and literal fallback
remain available. All six fixed prefixes are retained, not only the final row.

An advance entry can omit literal target P/Q: the decoder independently derives
the rational output, multiplies by the charged restoration polynomial and restores
the original array lengths, ID and offset. Its digest must match the complete
raw target record. Thus this is a genuine decoding format, not a small operator
field attached to an uncharged target. The greedy measured bundles choose
literal/source-reference entries here. Separate forced calibration audit checks
the advance path without changing that policy or its negative cost result.

Portable replay, Python3.10+ standard library, no network/package installation:

    python -B src/replay.py
    python -B -m unittest discover -s tests -v

The replay authenticates source bytes, selection, all word outcomes, complete
bundle round trips and cost partitions. The standalone decoder is
src/check_reuse.py; src/literal_codec.py supplies the literal baseline.
INTERFACE.md fixes the contract. PROOFS_CODEC.md proves shift/restoration/cost
soundness; PROOFS.md reports the measured scope. GAPS.md states remaining work.

The research ZIP includes evaluator truth, selected tasks, expanded bundles,
logs and proofs. Its distribution size is reported separately and is not a
codec compression ratio. Neither decoder can search the full reference corpus.
If that corpus is already available as decoder side information, target-ID
lookup is a stronger baseline and needs zero additional target-model payload.

Source identities remain CONDITIONAL. Coverage stays89,624/401,918; no new OEIS
labels, literal formula totals, universal solution-space transfer, general
compression bound, novelty, external review or Lean verification is claimed.

Predecessor replay: SBC17-certificate replay and312 root master members pass.
The older operator archive was extracted into a disposable directory. Its
original manifest program compares Windows backslashes to POSIX member names
and failed; an independent portable byte checker verified all82 original sealed
files before documented kernel checks and13 unit tests passed. The original
failure and archive hash are preserved; no predecessor source was edited.
