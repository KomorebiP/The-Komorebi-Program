# MSII-V06-FINAL-DRAFT — exact target and model

Author: Komorebi P.  
Base: BASE_CHECKPOINT.json, the verified v0.5 PDF/archive and pinned sources.

## Requested edition outcome

Continue toward a coherent final draft. Review the whole manuscript, strengthen
the thesis, remove obsolete roadmap prose, resolve consequential editorial
ambiguities, and preserve the improved typography. Finish one natural
continuation of the solved uncertainty model: sequential discovery attempts.
Audit any new result before manuscript integration. Preserve all earlier
sources and recorded evidence. The author's unanswered normative choices
remain explicit parameters. No historical novelty or empirical claim follows
from this work.

## Physical model and observation law

Retain the v0.5 per-period budget and timing. H,B,N are nonnegative integers;
N is the finite maximum number of ordered attempts. Capacity c is in {1,2,4},
initially four. Let i count failed validations. Before installation the local
stage j is 0 (no candidate), 1 (candidate), or 2 (validated success). Stage 3
means installed. Candidate generation, validation, and installation cost
g0=1,g1=2,g2=1. Maintenance m and advance a are binary; ordinary service q and
beneficiary compute p are nonnegative integers. At most one stage advances
per period. No new attempt is allowed after a validated success.

    m + g(j)*a + 1[q>0] + ell*q + p <= c,
    c' = 4 if m=1, otherwise max(1,c-2).

The old method ell=2 remains available always. The new method ell=1 is
available only when the period begins installed. At q=0 the method label
is canonicalized in the computation. No copying, additional hardware,
parallel stage, salvage payment, test error, or unobserved strategic action
is introduced.

At stage0 and i<N, generation reaches stage1 deterministically. A validation
advance at stage1 pays its two-unit cost before observing its result. On
attempt i+1 it succeeds with specified probability theta_(i+1) in [0,1] and
reaches stage2; failure increments i and resets the project to stage0 if
i<N. After N failures, the project is exhausted (stage F), retaining old
service and maintenance. Every transition uses the same capacity law above.
Installation from stage2 reaches stage3 deterministically and benefits
service beginning next period. No additional candidate can be generated
after success, whether or not installation is eventually chosen.

Each theta_k is the transition probability after the previous k-1 observed
failures, specified even on counterfactual histories of probability zero.
Independent outcomes are one allowed case, not an assumption. The sequence
may represent a declared update after failure; this model does not derive
that update or contain further signals. Candidate order is fixed. Choosing
between methods, learning the probabilities, and adversarial observations
are different extensions.

Policies are deterministic and nonanticipating. One history is shared before
the first result; after each failure, the still-possible later outcomes share
their choices until the next result. Both results at every attempted node
must be feasible even when theta_k is zero or one. Randomized policy mixtures
are not silently added to fill an expected-outcome interval.

## Compensation and endpoints

The common integer award is B, payable only upon installation. Failed
attempts do not create this project award; this does not decide worker
remuneration or whether their activity counts as labor.

Bounty: debt d starts at zero. Installation creates B once, allows same-period
settlement 0<=p<=d+B*e, and updates d'=d+B*e-p. Old/new method choice does not
change bounty eligibility. Capped use: installation opens d=B at period end,
pays zero then, and subsequent new-method service pays p=min(q,d); old-method
service pays zero and leaves d unchanged. A remaining contingent cap is not
redefined as matured debt.

Every terminal branch has capacity4. Every installed branch completes its
compensation: d_H=0, total beneficiary compute B. An uninstalled branch pays
no project award. No resources pass between mutually exclusive outcomes.
Full capacity certifies continued old service; it is not a claim about a
broader institution or future research entitlement.

## Committed and optional policy classes

For a fixed positive K<=N, committed K-attempt policies try successive
candidates until the first success or K failures. They install on every
success branch, complete B, and stop research after K failures. For this
comparison, the policy promises no further attempt; unused opportunities
when K<N remain unvalued beyond the measured horizon. Branches are first
success on attempt k=1,...,K and failure of all K. Record their ordinary totals
(Q_1,...,Q_K,Q_F), total award B on each success, and zero on all-failure.
The terminal stage/unused-opportunity information must not be identified
across distinct K merely because capacity and debt match.

Optional development may choose no project, stop after a failure, abandon
unfinished work, or decline installation after success. The ordinary-output
objective counts Q only. The terminal capacity and installed compensation
conditions above still apply. Any reduction of this full optional class to
a maximum over committed prefixes requires proof; it is not assumed.

## Exact objectives and routes

R1 — uniform bounds and attainment: derive or refute complete branch outcome
sets for committed K and expected maxima for arbitrary H,B,K and theta vector.
Inspect the altered validation-failure edge rather than importing the prior
potential table unchanged. Construct one genuinely compatible history tree.
The proposed horizon shift H -> H-2(k-1) on success branch k is a conjecture
to test, not an axiom.

R2 — stopping, information, and obstructions: characterize the full optional
Q-only optimum, including abandoning success. Test whether it reduces to
choosing a committed prefix. Seek an exact example where one attempt is
unattractive but preserving a later opportunity improves Q. Record the
conditional probability law and the fixed-order restriction. Give an exact
boundary of shared-prefix compatibility, or explain why this model preserves
it instead of claiming a nonexistent incompatibility.

R3 — exact independent computation: compare full branch sets on a bounded
small grid using genuinely nonanticipating recurrences and a separate oracle
or construction; check expected maxima and edge cases with fractions. Freeze
the finite computation contract before recorded execution. Preserve any failed
assertion and its inputs. No finite sample proves an all-horizon claim.

R4 — final-draft editorial consolidation: review the complete manuscript for
the controlling thesis, definition consistency, worker/control/beneficiary
distinctions, implicit welfare claims, duplication, and a conclusion supported
by the proved models. Distinguish a definition, stipulated convention,
mathematical proposition, and open institutional choice. Preserve earlier
proposition/proof blocks unless an actual error is documented and corrected.

Complete this phase with audited mathematics, a coherent revised PDF, a full
reproducibility package, one current STATUS, and a scoped handoff. Do not make
unanswered normative questions a reason to stop authorized production work.
