# Exact integrated-economy checks — v0.4

Author: Komorebi P.

## Recorded result

The final bounded run completed successfully in approximately 0.97 seconds.
Its schema-v2 manifest validates against the actual input and output hashes.
The calculation uses Python integers and fractions.Fraction, with no random
sampling or floating-point arithmetic. The mathematical contract is
notes/TARGET.md; the finite computation contract is integrated_contract.json.

The final verifier is verify_integrated.py. Its SHA-256 is
bad13ca77c3ac8d08a30093a69d1d411198dc04d8f2072f94772994d6df4c8a4.
The pinned target hash is
a0e63df5eac73cfdf3b19b644e502dbfbb8a14efdf1608f3416662b0b1de2ef4.

## Exact finite coverage

- All three capacities 1,2,4 and all four project stages, with the valid bounded
  debt/cap states. Residual-budget action construction agrees with a separate
  rectangular enumeration and direct feasibility predicate.
- Bounty and capped-use schemes: B=0,...,12 and H=0,...,12, each under flexible
  and every-period positive-service obligations. Complete installed outcome
  sets (Q,P), not just maxima, agree with the stated frontier formulas.
- Perpetual royalties: rho=0 and rho=1 at the same horizon range and both
  service regimes. All attainable terminal (Q,P) pairs are recorded.
- Forward outcome/count dynamic programming agrees with independent backward
  maximum/count recurrences. There are 1,014 comparisons for the bounty,
  1,014 for capped use, 156 for perpetual royalty, and 1,296 for copying.
  Each comparison includes a choice of installed, uninstalled, or either
  terminal status; these are not distinct model parameters.
- Full action histories are actually expanded for H=0,...,4, using bounty
  and cap amounts 0,1,2,4, plus perpetual royalties 0 and 1. The 100 cases
  visit 9,504 complete leaf histories in total across those cases; this is
  not a count of globally distinct action words.
- The perpetual-service kernel is found independently by greatest-fixed-point
  deletion and by reachability of directed service cycles, at exact rates
  0,1/2,1,3/2,2. Both the base post-installation policy and the retained-old-
  method variant are checked.
- Copying: one optional or required copy at costs gamma=0,1,2,3, B=0,2,4,
  H=0,...,8, under both service regimes. Optional copying preserves aggregate
  outcome sets; required copying gives subsets. Costs 0,1,2 preserve the
  installed outcome sets in these cases. Cost 3 can reduce them.
- Half-share settlement is checked in 455 exact cases with B=0,...,12,
  every already-paid amount and every affordable aggregate next payment.
  Individual allocations are divisible; aggregate bounty payments are integer.

Local potential checks do not rely on a horizon cutoff. The verifier enumerates
72 physically admissible bounty-envelope action shapes and checks both U and V
inequalities, 47 unit-royalty transitions for W, and 76 capped-use local
transitions for U. Physical budget gives q<=3 and p<=4. In the capped local
payment, min(q,d) has no new value once d>=3, so d=0,...,3 covers all such
shapes. The manuscript supplies the telescoping and attainment arguments
needed for the all-horizon results.

## Interpretation and representative results

For installed histories with all bounty B paid and terminal capacity four,
the checked exact outcome set is:

    H>=3, Q>=0, P=B,
    Q<=2H-6,
    B+Q+ceil(Q/2)<=3H-7.

For completed capped-use compensation, the checked set is:

    H>=B+3, P=B, B<=Q<=2H-6-B.

For the unit perpetual royalty, installed maximum Q is H-3 for H>=3.
Every-period service rules prevent installation from the initial state.
H=0 is a recurrence base case; no installation is possible before H=3.

At H=7 and B=4, the bounty has maximum (Q,P)=(6,4); capped use has
maximum (4,4). Both are installed, have capacity four, and have no remaining
compensation claim under their respective completed-payment conventions.
A nonexhausted contingent cap is not automatically a default.

For rho>1 at the tested rational rates, the base installed state has no
uninterrupted future-service continuation. Keeping the old method available
restores such continuation in every tested rate. The general real-rho statement
belongs to the symbolic proof, not extrapolation from these five rates.

The result file contains exact maximizing histories; actions are ordered
(m,a,q,p,u), and bounty/cap states are (c,j,d,copied). Multiple histories may
attain the same outcome. The stored witness is the first one found by the
specified enumeration order, not a claim that every optimizer has its schedule.
Rational values are serialized as exact strings such as "1/2".

## First-run correction, preserved openly

The first run failed on an expected population count of 82 for the local bounty
envelope. The correct count is 72: the stage totals are 14+11+20+27. No potential
inequality failed, and no DP or full-history counterexample was found. The
incorrect count came from the derivation note's arithmetic and was corrected
there and in the single count assertion. All original inputs, logs, and the
failed manifest are preserved under attempt_01_count_mismatch/ as a separate
root-relative snapshot. It validates as a failed record, not successful evidence.
The final completed run is separate and no failed output was overwritten.

## Validate the delivered evidence

Run from the bundle root, with manuscript_v04 as its child:

    python3 manuscript_v04/tools/validate_manifest.py manuscript_v04/evidence/manifest.json --root .

To validate the preserved failed snapshot:

    python3 manuscript_v04/tools/validate_manifest.py manuscript_v04/checks/attempt_01_count_mismatch/manuscript_v04/evidence/manifest.json --root manuscript_v04/checks/attempt_01_count_mismatch

## Reproduce without overwriting delivered evidence

Choose a new, absent run directory. The verifier accepts --output, so both the
runner and child can point to that same fresh directory:

    python3 manuscript_v04/tools/run_experiment.py \
      --root . \
      --contract manuscript_v04/checks/integrated_contract.json \
      --input manuscript_v04/notes/TARGET.md \
      --input manuscript_v04/notes/BASE_CHECKPOINT.json \
      --input manuscript_v04/notes/CONVENTION_REVISIONS.md \
      --input manuscript_v04/checks/verify_integrated.py \
      --output manuscript_v04/runs/reproduction_01 \
      --result manuscript_v04/runs/reproduction_01/integrated_results.json \
      --result manuscript_v04/runs/reproduction_01/integrated_provenance.json \
      --timeout 60 \
      --max-output-bytes 1048576 \
      --max-memory-bytes 1073741824 \
      --max-cpu-seconds 45 \
      --max-cores 1 \
      --max-threads 1 \
      -- python3 manuscript_v04/checks/verify_integrated.py \
        --output manuscript_v04/runs/reproduction_01

Then validate that new manifest with --root . from the same bundle root.
Python 3.10+ and its standard library suffice for the mathematical computation.
Platform-specific process caps are recorded by the portable runner. A new run
will have different timestamps and runtime metadata even when its exact result
values agree.

## Limits

The institution has one valid method, deterministic validation, full observation,
no strategic choice model, and no additional hardware from copying. The
calculation neither establishes incentive compatibility nor selects a legitimate
beneficiary or reward regime. Q is ordinary service and P is supplied beneficiary
compute; they are separate outcome coordinates. The exact statements cover this
model and these ranges. General institutional and normative claims remain open.
