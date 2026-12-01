# Exact sequential-discovery computation — v0.6

Author: Komorebi P.

## Recorded result

The first recorded run completed successfully in **4.080411 seconds**, exit
status zero. `evidence/run_01/manifest.json` validates with status `completed`.
There was no failed recorded computation in this increment. No broader sweep
was run after the declared contract passed.

| Check | Recorded result |
| --- | --- |
| Independent action catalogues | 1,548 catalogues agree, containing 7,686 action shapes across the parameterized catalogues. |
| Complete committed branch sets | 398 cases agree between backward branching, independent forward observation-event decomposition, and the proposed product sets. |
| Branch vectors | 80,165 vectors across those parameterized cases; these are output vectors, not policy counts. |
| Full optional expected optimum | 2,122 probability cases agree with the proposed maximum over feasible committed prefixes, including prefix zero. |
| Committed expected optimum | The same 2,122 cases agree with the proposed formula; 1,990 positive-attempt cases additionally agree with direct weighted maxima over complete branch sets. |
| Explicit short policy trees | 62 parameter cases expand and replay 31,255 accepted policy trees. |
| Local certificates | 492 bounty-envelope edges, 546 capped-use edges, and 240 noninstalling old-service edges pass. |

The expected-value checks share parameter cases. They are not thousands of
additional distinct physical systems. The 132 N=0 cases use the empty
probability vector once; the 398 N>0 cases use five distinct probability
vectors each, giving 132+5(398)=2,122.

The exact declared illustration has H=12, B=4, and conditional success
probabilities (1/4,3/4):

| Rule | One committed attempt | Two committed attempts | Optional optimum |
| --- | ---: | ---: | ---: |
| Bounty | 23/2 | 49/4 | 49/4 |
| Capped use | 11 | 85/8 | 12 |

The no-project output is 12. A bounty-funded first attempt alone is therefore
unattractive under the Q-only objective, while preserving the declared second
opportunity raises expected output above the baseline. The two-attempt
committed installation probability is 13/16 and its expected award is 13/4
for both reward rules. Optional optimizers need not preserve those other
coordinates when one chooses no project.

## Frozen contract and exact ranges

The mathematical target is `../notes/TARGET.md`. `sequential_contract.json`
fixes the finite assertion, conventions, ranges, exclusions, and software.
`verify_sequential.py` is the reusable implementation.

- Both reward rules; H=0,...,10; B=0,...,5; N=0,...,3.
- Complete committed vectors use positive K=N=1,2,3. N=0 supplies the
  optional and committed-zero baseline.
- One additional case H=12,B=4,N=2, for both rules.
- For each positive N, five vector families truncated to N: all zero,
  all one, all 1/2, (1/4,3/4,1/3), and (3/4,1/4,2/3).
- Explicit policy trees use H=0,...,4; B in {0,4}; N=0,1,2; both rules.
  The additional H=5,B=0,N=2 case, for both rules, reaches a completed
  second installation.
- Rectangular action enumeration uses m,a,new in {0,1}, q=0,...,3,
  p=0,...,4. These q,p bounds follow from physical capacity at most four,
  unit service cost at least one, and the one-unit positive-service setup.
- Local certificate checks use every admissible altered/reset edge for
  N=1,2,3, a bounty envelope admitting every affordable p, and cap states
  d=0,...,3. The all-N reduction belongs to the proof, not this finite run.

There is no random sampling or floating-point mathematical arithmetic.
Conditional transition probabilities are specified even on counterfactual
zero-probability histories. The model does not derive those probabilities,
choose candidate order, or introduce extra signals after failure.

## Independent constructions and endpoint treatment

The residual-budget action generator and direct rectangular oracle implement
eligibility, capacity, method choice, and failure reset separately. An old
method remains available after installation. For q=0 the redundant new-method
label is omitted. Before installation d=0 and p=0; installation can pay a bounty
immediately, while a cap opens only at period end and pays only on later new
uses. All installed terminal branches exhaust the award.

Backward recursion constructs the full vector of first-success outputs and
all-failure output. At each validation node it prepends one success-tail total
to a recursively constructed failure continuation. Earlier service is added
to every descendant coordinate. No operation pairs separate pre-observation
histories.

The second construction enumerates each common spine forward to every possible
validation time, using only the rectangular oracle. It then combines an
independently generated success tail with a recursively generated later
observation event. Complete sets, not just maxima, agree with the backward
construction.

Bellman optimization uses the full physical action domain. Optional terminal
states allow an unfinished candidate or an observed successful candidate that
was not installed. Thus abandonment is included before comparison with the
prefix formula; the formula is not used to constrain the optimizer. Both
successor values must be feasible before probability weights are applied,
including weights zero and one.

Explicit small trees are generated without memoization or state aggregation
and replayed against the other action construction. The generator makes
20,800 raw terminal visits, including rejected endpoints. It combines
success/failure tails into 31,255 accepted whole trees; replay visits 63,377
terminal branches of those trees. Tail products can exceed raw generation
leaf visits. These counters measure different operations and are not counts
of globally distinct policies across parameter choices.

## Reproduce in a new directory

Run from the common bundle root, preserving all versioned directories as
siblings. The recorded command was:

    python3 manuscript_v06/tools/run_experiment.py \
      --root . \
      --contract manuscript_v06/checks/sequential_contract.json \
      --input manuscript_v06/notes/TARGET.md \
      --input manuscript_v06/notes/BASE_CHECKPOINT.json \
      --input manuscript_v06/checks/verify_sequential.py \
      --output manuscript_v06/evidence/run_01 \
      --result manuscript_v06/evidence/run_01/sequential_results.json \
      --result manuscript_v06/evidence/run_01/sequential_provenance.json \
      --timeout 60 \
      --max-output-bytes 1048576 \
      --max-memory-bytes 1073741824 \
      --max-cpu-seconds 45 \
      --max-cores 1 \
      --max-threads 1 \
      -- python3 manuscript_v06/checks/verify_sequential.py \
        --output manuscript_v06/evidence/run_01

For a reproduction replace every occurrence of `evidence/run_01` with a
fresh path such as `runs/reproduction_01`. Do not overwrite the delivered
run. The child refuses to replace its result JSON files. Python 3.10+ and
its standard library suffice. Recorded software was Python 3.12.14.

Validate the delivered receipt separately:

    python3 manuscript_v06/tools/validate_manifest.py manuscript_v06/evidence/run_01/manifest.json --root .

The run uses a 60-second wall limit, 45-second CPU limit, 1-GiB address-space
limit, one core, and conventional one-thread environment. The log cap is
1 MiB; it is not a claim that the complete result JSON is smaller than that.
The result file retains every enumerated committed branch vector.

## Identities and interpretation

- Target SHA-256: `aac341ccf763f5c535df18376309615e79cf114bd95ebb45e16fe367763a8af7`.
- Contract SHA-256: `86273443686d4a8ad84cd586520f09ef201c2fcdcb7e5b672b3c8ac23cf4513d`.
- Verifier SHA-256: `948302cbe9ae87f45e73f1d98d1cd132b376c9fe1ae199bd8a5a3798eef3a0d5`.

The run establishes the listed finite assertions about the implemented model.
The universal branch and optimal-stopping statements require their separate
proof. Independent algorithms in one contributor's implementation are not
external replication. No result assigns welfare weights, establishes consent
or legitimate ownership, learns a success probability, or validates an
empirical machine society. Earlier frozen source and evidence remain unchanged.
