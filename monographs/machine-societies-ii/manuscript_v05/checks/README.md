# Exact uncertain-validation computation — v0.5

Author: Komorebi P.

## Recorded outcome

The first recorded run completed successfully in 2.023779 seconds, exit status
zero. evidence/run_01/manifest.json validates against the actual input/output
hashes with run.status=completed. No failed computation attempt occurred in
this increment, and no wider follow-up sweep was needed.

- 486 complete action catalogues agree between the two constructions, containing
  2,507 action shapes across those parameterized catalogues.
- 200 complete optional-policy outcome Counters and their exact policy counts
  agree between the backward and forward/event constructions.
- All 200 committed branch-pair sets agree with the proposed rectangles.
- 2,800 expected-value comparisons agree with separate Bellman recurrences:
  200 cases times seven probabilities times two policy classes. The same number
  of formula comparisons passes; these are not 5,600 distinct model cases.
- 30 selected short cases explicitly expand 2,961 accepted completed policy
  trees. Deterministic-tail enumeration visits 3,572 leaves across those cases,
  including leaves rejected by terminal conditions. These counts are not counts
  of globally distinct histories across different parameter settings.
- All 33 local failure-potential transitions pass: 14 at stage zero, 11 at
  candidate stage, and eight in the failed-project stage.
- The single declared expected-funding counterexample is verified.

At H=12,B=4, the committed maxima are exactly 10+6*theta for the bounty and
10+4*theta for capped use at every tested rate. Optional development compares
each with ordinary output 12. The symbolic proofs supply the corresponding
all-probability statement; the computation does not extrapolate it.

Current verifier SHA-256:
3f020b31ee4ec17be12876113f7a9e5837bda0d024244ef6a57b4aec7b857ef8

Pinned mathematical target SHA-256:
2219bfbc25732d9f8e94bde289d5cd2b51470a57a401af4ba5591ea0dc3ec8d0

## Contract and intended finite assertion

The mathematical contract is ../notes/TARGET.md. uncertainty_contract.json
declares the finite ranges, conventions, software, exclusions, and exact inputs.
The reusable verifier is verify_uncertainty.py. It admits only nonanticipating
policies: one common action history precedes validation, and separate successor
histories begin only after its observed result. Both contingent branches are
certified even at probability zero or one.

The main grid is H=0,...,10 and B=0,...,8 for fixed bounties and capped use.
One additional named illustration has H=12,B=4. Probabilities are exactly
0,1/4,1/3,1/2,2/3,3/4,1. Complete branch outcome sets and exact policy counts are
compared, not merely a selection of maximizing schedules. Explicit short policy
trees are expanded through H=4 at B=0,1,4. There is no random sampling.

The comparison includes the old method after installation. A completed capped
endpoint exhausts its cap; a remaining contingent cap is not called default.
Failure pays validation's cost and creates no installation award. No retry,
second method, adversarial test error, additional hardware, or copying action is
introduced. Optional development is evaluated only by expected ordinary Q;
beneficiary compute remains a separate coordinate.

## Implementation design

1. Residual-budget action generation is compared against a separate rectangular
   enumeration and direct feasibility predicate over q=0..3 and p=0..4. These
   bounds follow from capacity at most four, setup cost one for positive q, and
   unit service cost at least one. Every valid bounded debt/cap state is included.
2. A backward counter records full optional-policy outcomes
   (Q_s,Q_f,P_s,P_f,z_s,z_f), branching only at observed validation. Its committed
   subset is selected by successful-branch installation z_s=1.
3. An independent forward calculation enumerates shared prefixes until each
   possible validation event and then combines separately computed deterministic
   successor histories. It agrees on complete outcome counters and policy counts.
4. Separate Bellman recurrences using the rectangular oracle compute expected
   Q optima for optional and committed development. They require both branch
   values to be feasible before weighting them, including at theta=0 or 1.
5. Direct small policy-tree expansion uses no memoization or state aggregation.
   Both complete branch action words carry the same explicit prefix.
6. The local failure potential is checked on every feasible physical action in
   stages 0,1,F, taking the failure edge at validation. This local check has no
   horizon cutoff; the manuscript supplies any telescoping/attainment argument.

## Recorded command

From the bundle root, with the versioned source directories as siblings:

    python3 manuscript_v05/tools/run_experiment.py \
      --root . \
      --contract manuscript_v05/checks/uncertainty_contract.json \
      --input manuscript_v05/notes/TARGET.md \
      --input manuscript_v05/notes/BASE_CHECKPOINT.json \
      --input manuscript_v05/checks/verify_uncertainty.py \
      --output manuscript_v05/evidence/run_01 \
      --result manuscript_v05/evidence/run_01/uncertainty_results.json \
      --result manuscript_v05/evidence/run_01/uncertainty_provenance.json \
      --timeout 60 \
      --max-output-bytes 1048576 \
      --max-memory-bytes 1073741824 \
      --max-cpu-seconds 45 \
      --max-cores 1 \
      --max-threads 1 \
      -- python3 manuscript_v05/checks/verify_uncertainty.py \
        --output manuscript_v05/evidence/run_01

The output directory must be new. For a reproduction, replace every occurrence
of evidence/run_01 in that command by a new path such as runs/reproduction_01.
Do not overwrite a delivered run. The child refuses to replace existing result
JSON files. Python 3.10+ and its standard library suffice.

Validate the receipt separately:

    python3 manuscript_v05/tools/validate_manifest.py manuscript_v05/evidence/run_01/manifest.json --root .

## Interpretation

A completed valid run supports only the declared finite assertions and local
certificates. All-horizon conclusions require the manuscript's proof. Exact
feasibility and expected-Q optimization do not select legitimate beneficiaries,
show voluntary acceptance, establish an equilibrium, or aggregate welfare.
Policy counts refer to concrete action trees under this declared finite model;
counts across parameter cases are not globally distinct physical histories.

The counterexample H=3,B=3,theta=1/2 targets an incorrectly averaged funding
rule: substituting theta*B=3/2 into the conditional two-unit payment bound passes,
while the actual success branch cannot pay three units. It does not contradict
the correctly stated branchwise model.
