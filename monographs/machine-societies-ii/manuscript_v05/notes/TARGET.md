# MSII-V05-RISK-DESIGN — exact target

Author: Komorebi P.  
Base checkpoint: BASE_CHECKPOINT.json, v0.4 PDF and research archive.

## Requested outcome

Continue the paper and improve the PDF's format and appearance. Preserve the
earlier source/evidence. Develop one uncertain-validation extension, audit the
result, and integrate it into a more readable, professionally typeset edition.
The author's unanswered institutional questions remain parameters. No external
theorem, literature priority claim, or empirical machine-economy claim is needed.

## Physical system and timing

Use the v0.4 capacity law and one candidate. H is a nonnegative integer;
c is in {1,2,4}. Stages are j=0 (no candidate), 1 (candidate), 2 (validated),
3 (installed), and F (observed failed validation). Initially (c,j)=(4,0).
The stage-advance costs are g0=1, g1=2, g2=1; no advance at j=3 or F.
Maintenance m and advance a are binary, ordinary service q and aggregate
beneficiary compute p are nonnegative integers.

    m + g(j)*a + 1[q>0] + service_cost + p <= c
    c' = 4 if m=1 else max(1,c-2).

The old service method has service_cost=2*q and is always available.
The new service method has service_cost=q and is available only in periods
beginning at j=3. For q=0 the method choice is canonicalized to avoid duplicate
actions. No other hardware, agent-creation action, disturbance, or project is
added in this extension.

Stage 0 advances deterministically to 1. A stage-1 advance pays its two-unit
cost before observing validation. At period end it reaches j=2 with probability
theta and j=F with probability 1-theta. The parameter theta is fixed and known
in [0,1]. Stage F is absorbing as a project state; maintenance and the old
service remain available. There is no retry or second candidate. Stage 2 advances
deterministically to 3. The new method affects service only from the next period.

This is uncertainty in the candidate's usable outcome, not an imperfect test:
the result is observed correctly, and success yields a usable method. It is
not an adversarial verification mechanism. The two possible outcomes are the
only source of exogenous randomness. Policies are deterministic and
nonanticipating: every choice before the result is identical on both branches;
after observation, actions can depend on that result. Optional external
randomization can be discussed only as convexification and is not silently
used to fill gaps in the deterministic expected-outcome set.

## Compensation and endpoints

Fixed bounty: integer B>=0; outstanding d initially zero. Installation creates
B once. The same-period bound is 0<=p<=d+B*e, with e=1[j=2,a=1], and
d'=d+B*e-p. Payment before installation is forbidden. On every branch end with
c_H=4 and d_H=0. New and old service may be selected after installation; bounty
eligibility does not depend on that choice.

Capped use: installation opens cap d=B at the end of its period and pays zero
there. At j=3, a new-method service pays p=min(q,d), with d'=d-p. An old-method
service pays p=0 and leaves d unchanged. The aggregate budget charges whichever
method is used. A completed-compensation installed endpoint requires d_H=0.
An unexhausted contingent cap is not automatically matured debt or default.

For the committed comparison, attempt validation once, install on its success
branch, completely deliver B on that branch, and make no project payment on
failure. Both branches must be physically feasible and end at full capacity.
Certification of this contingency policy includes both branches even at
theta=0 or 1; those boundary probabilities only change their expected weights.
The success-branch endpoint is (4,3,0); the failure endpoint is (4,F,0).
Each endpoint can sustain old-method ordinary service indefinitely without a
remaining project reward. Failure costs cannot be refunded or transferred to
the counterfactual success world.

Record separate branch totals Q_s,Q_f; expected ordinary service
E Q=theta*Q_s+(1-theta)*Q_f; expected beneficiary compute E P=theta*B;
and installation probability theta in this committed class. The amount B is
matched conditional on success, not substituted by theta*B in pathwise budgets.

Also study the optional-development Q-only optimum. The controller may avoid
the project, abandon it, or choose a completed installed path on success, with
the same pathwise terminal/settlement requirements. No worker utility, consent,
bargaining, or welfare aggregation is inferred from this objective.

## Exact objectives and routes

R1 (structural): characterize the complete set of feasible branch totals
(Q_s,Q_f) in the committed comparison for each reward rule, and derive the
expected-output maximum and adoption thresholds. Seek a failure-branch bound
that holds for all horizons and a construction with one shared feasible prefix.

R2 (obstructions): test whether independently optimal branch schedules can
actually share a prefix; examine theta=0,1, short horizons, high awards, cap zero,
and the error of substituting expected compensation into branchwise budgets.
A failure of a proposed formula must be retained, not hidden by changing the
model. Retained-old-method access must not be silently removed.

R3 (exact implementation): build a nonanticipating finite-state policy recursion
and an independently structured check. Use exact rational theta; compare complete
branch outcome sets where feasible, not merely a few maxima. Freeze the final
computation contract before the recorded run. Finite checks do not replace the
all-horizon proof.

The format work has a separate design scope: typographic hierarchy, table
spacing, theorem presentation, navigation, figure legibility, and page flow.
It must not change a mathematical statement by accident. Preserve existing
proposition/proof blocks when restyling; record any mathematical correction
separately with its reason and review.
