# MSII-V04-INTEGRATED — target and model contract

Author: Komorebi P.
Base: manuscript v0.3, PDF SHA-256
40898b695d08a36b1c7814f85cca4390e79de8e4730e74237cf7d4bde3bdbbb6.
Base source ancestry is recorded in BASE_CHECKPOINT.json. Earlier source and
frozen evidence must not be edited. This is an authorized continuation of the
paper. Author decisions remain explicit parameters. No external theorem or
novelty claim is required.

## Goal of this increment

Construct and solve one finite operational economy in which staged discovery,
validation, installation, ordinary service, actual compute compensation, and
maintenance compete for the same capacity. Compare a fixed installation bounty
with payment on each use, and flexible scheduling with an every-period service
mandate. Add a bounded copying extension that separates worker creation from
hardware capacity and claim issuance. Prove universal claims; distinguish exact
finite checks from proofs. This does not close the general economic or normative
program.

## Common physical model

Time t=0,...,H-1, H a nonnegative integer. Beginning state (c,j), with
c in {1,2,4}, j in {0,1,2,3}. Initially (4,0). Stages are 0=no candidate,
1=candidate, 2=validated, 3=installed. The sole candidate is valid; verification
and installation succeed deterministically. The stage records an institutional
project, not one permanent worker. Roles may be supplied by different temporary
episodes. A beneficiary account is a parameter and need not keep executing.

Choose m in {0,1}, a in {0,1} with a=0 at j=3, q a nonnegative integer,
and p nonnegative integer compute units delivered to tasks charged to the
designated beneficiary account during this period. Those tasks may be executed
by other workers; the beneficiary account need not itself be an executing episode. The stage-advance costs are g(0)=1, g(1)=2,
g(2)=1, g(3)=0. At most one stage advances in a period.

    m + g(j)*a + 1[q>0] + (2-1[j=3])*q + p <= c
    c' = 4 if m=1 else max(1,c-2)
    j' = j+a

Ordinary service uses the beginning-of-period method; installation only changes
its cost next period. All activities and settlement use this one budget.
Compensation p is a delivered compute allocation, not newly issued tokens and
not a second charge on a resource already counted. It is kept separate from q
in the outcome vector. It could have value to its recipient; maximizing q alone
is a declared service objective, not a claim of social welfare maximization.

Maintenance replenishes available per-period capacity as in v0.3; it is not a
claim to an energy-closed system. This is a capacity model, not stored physical
energy accounting. Endpoints require c_H=4. For a bounty they also require no
unpaid bounty. For royalties, continuation must keep meeting the same royalty
rule while supplying at least one ordinary service in each future period.

## Fixed installation bounty, B in nonnegative integers

Outstanding amount d starts at zero. Let e=1[j=2 and a=1]. A single bounty B
is earned by successful installation. Require 0<=p<=d+B*e and update

    d' = d + B*e - p.

Thus settlement may use spare capacity in the installation period. This is an
explicit same-period convention: after successful stage work the payment is
settled within the period's aggregate budget. Finite subperiod latency is not
modeled. Before installation no payment is eligible. End with d_H=0. The reward
may pass to a specified successor account; its amount is not multiplied.
If installation is not completed, no bounty is earned or payable.

Record whether installation occurred, ordinary total Q=sum q, beneficiary
compute P=sum p, terminal state, and a maximizing history. For an installed
history with all claims settled, P=B.

## Use royalty

For rho>=0, impose p=rho*q if j=3, and p=0 otherwise, settled within
the same period. In this royalty branch, compensation is divisible: p is a
nonnegative real resource amount, overriding the integer p domain of the bounty
branch. Finite checks use exact rational amounts. No bounty is generated and
no arrears are allowed. The universal continuation boundary permits any
nonnegative real rho. The principal royalty instance is rho=1.
Ending c_H=4 is only physical capacity; contract-aware continuation also has to
support the perpetual same-rule service promise. Do not identify these tests.
The base royalty model has no old-method action once installed: all ordinary
service then bears the royalty. A separate retained-method variant permits an
old-method action with cost 2*q+1[q>0] and p=0 even at j=3. Do not infer loss of
optional-knowledge value from a model whose contract removes the old policy.

## Capped use royalty (matching total compensation)

Let B be a nonnegative integer cap. Successful installation opens a remaining
entitlement cap d=B; before installation d=0. While j=3, require
p=min(q,d), then d'=d-p. During the installation period p=0 (no installed use
occurs yet), and the new cap is set at the end. B is the cap on contingent
payments, not an unconditional matured debt. To compare completed compensation,
restrict the measured endpoint to installed j_H=3, c_H=4, and exhausted cap
d_H=0, so P=B and no further royalty is due. This is an explicit comparison
condition; a nonexhausted cap is not automatically a default. Once d=0,
installed service is uncharged. This variant isolates payment timing while
matching total P and terminal productive/claim state to a settled bounty.

## Obligation regimes

Flexible: q may be zero during the measured horizon.
Mandatory: q>=1 in every measured period.
Both retain the declared terminal conditions. The mandatory comparison is an
institutional service promise, not a claim that every worker must work all day.

## Copying extension

An optional one-time action u in {0,1}, with total u<=1, consumes gamma*u units
in the same budget (gamma a positive integer). It creates one additional task-
capable episode but adds no hardware capacity, independent evidence, extra
stage-advance opportunity, or authority. It can occur before or after claim
creation. Under the stipulated succession rule, one beneficiary share is split
into two halves; the aggregate bounty or royalty amount is unchanged. Individual half-share
allocations are divisible, even when aggregate B and p are integer. No rounding
or additional issuance occurs. Liable institution unchanged. A pure copy with cost zero is a relabeling for aggregate
feasibility; cost-positive copying may use slack or displace other work. General
productive copying is outside this special case.

## Routes and evidence plan

R1: structural characterization. Derive attainable installed terminal (Q,P)
pairs and possible potential certificates; seek all-H closed forms.
R2: exact counterexample and implementation route. Enumerate finite actions,
independent forward/backward dynamic programs, and short full histories. Check
claims against all relevant pairs, not just maximizing witnesses.
R3: institutional-composition obstruction. Determine when physical viability
fails to imply contract-aware viability, including royalties and copying.
Distinguish total compute given to beneficiaries from ordinary service totals.

A proof must hold under this contract without adding an implicit scheduling,
observation, funding, or identity assumption. A finite counterexample refutes
only the particular claim. A finite pass does not prove the all-H statement.
