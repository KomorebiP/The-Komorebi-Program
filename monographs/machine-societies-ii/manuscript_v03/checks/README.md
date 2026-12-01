# Exact examples for Machine Societies II v0.3

Author: Komorebi P.

## Recorded outcome

The bounded run completed successfully. The v2 computation manifest was validated
against the actual input and output hashes. The recorded computations use exact
Python integers and fractions.Fraction; there is no random sampling or floating
arithmetic in the new suite.

The finite continuation scope is:

- All eight states and both action regimes, giving 16 catalogue comparisons
  against the preserved v0.1 implementation.
- The entire six-state set reachable from (4,0).
- The service viability kernel computed by state deletion and, independently,
  reachability of directed service cycles.
- All twelve reachable post-discovery transitions in the potential certificate.
- Forward state-aggregated counts/maxima and independent backward maxima for
  horizons H=0 through H=12 in four regimes: unrestricted, terminal continuation,
  positive service each period, and positive service plus terminal continuation.
- Full action-history enumeration for H=0 through H=4, cross-checking counts
  and maxima in all four regimes.
- Exact two-period values at discounts 0, 1/4, 1/3, 1/2, 51/100, 3/4, and 1.

Additional requested examples:

- All feasible integer pipeline allocations at every budget B=0 through B=24;
  2415 feasible (B,x,y,z) cases across those 25 budgets.
- One claim-share splitting matrix and its duplicating variant.
- One verification-contract instance, including exact payoff and bond bounds.

The continuation proof module, not finite extrapolation, establishes the
all-horizon production formulas. The computation supports their implementation
and finite consequences.

## Exact conclusions

The indefinite uninterrupted-positive-service kernel is:

    {(3,1), (4,0), (4,1)}

Its intersection with the initial state's reachable set has capacity four.
For H>=1 the separately proved formulas are:

    unrestricted maximum = 2H-1
    terminal-continuation maximum = max(H,2H-2)
    mandatory-plus-terminal maximum = H, with exactly one action history

For two periods and delta in [0,1], the separately proved terminal objective
is 1+delta; the earlier unrestricted objective is max(1+delta,3delta).

The verification example's interval [3,25/6] means weak truthful incentive
(honest payoff at least fraud payoff) plus nonnegative honest payoff, before
the liquidity condition b<=W. It does not mean fraud payoff is nonpositive
throughout that interval. Nonpositive fraud payoff instead requires
b>=100/31. At b=3, both payoffs equal 7/50. At b=7/2 the values are:

    honest = 2/25
    fraud = -17/100
    honest advantage = 1/4
    buyer = 13/10

## Reproduction

Preserve source_v01, manuscript_v02, and manuscript_v03 as sibling directories.
Run from their common parent. The v0.3 calculation requires only source_v01's
archived verifier and checksum record; it does not change earlier evidence.

Validate the frozen evidence:

    python3 manuscript_v03/tools/validate_manifest.py manuscript_v03/evidence/manifest.json --root .

In a fresh reproduction copy without an existing manuscript_v03/evidence
directory, execute:

    python3 manuscript_v03/tools/run_experiment.py \
      --root . \
      --contract manuscript_v03/checks/continuation_contract.json \
      --input source_v01/SHA256SUMS.txt \
      --input source_v01/machine_labor_four_slot_verifier.py \
      --input manuscript_v03/checks/verify_continuation.py \
      --output manuscript_v03/evidence \
      --result manuscript_v03/evidence/continuation_results.json \
      --result manuscript_v03/evidence/continuation_provenance.json \
      --timeout 30 \
      --max-output-bytes 1048576 \
      --max-memory-bytes 1073741824 \
      --max-cpu-seconds 20 \
      --max-cores 1 \
      --max-threads 1 \
      -- python3 manuscript_v03/checks/verify_continuation.py

Do not overwrite the delivered evidence. New parameter choices or conventions
require a new contract and run directory.

The model has deterministic capacity and acceptance. Its terminal promise
allows no service-free recovery period after the horizon. No arbitrary future
obligation, stochastic reliability, distributed control, funded compensation,
or empirical machine-society conclusion is established by this computation.
