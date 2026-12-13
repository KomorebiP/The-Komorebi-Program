# Verification of Version 4.2

The theorem statements in [Check.lean](Check.lean) are the targets of the
local axioms audit on Lean 4.34.1 with mathlib revision
`d13f23b723b8a846827a245b89c10fc7d3f11612`. The
[optional upstream checks](upstream/) were run in separate Lake
workspaces against the same toolchain and mathlib.

| Manuscript obligation | Lean coverage |
|---|---|
| Sections 2 and 7, specialize bounded-degree residue equations | The determinant proof, polynomial reconstruction, and descent on the affine chart are checked. |
| Sections 3–5, auxiliary degrees and finite target | Lean proves the derivative-ideal identity at \(a_{j+1}=a_j(1+a_j)\) with the stated derivative weight and multiplier bounds. A finite positive-slot count gives one nonzero auxiliary polynomial for the original, pair, and normalized coordinates. The common-divisor scaling, unit-root lift, and two-increment order are checked in pair coordinates. Lean also constructs the fixed Taylor blocks and the congruent integer helper labels, including their uniform height. |
| Sections 5–7, actual high failures and finite probes | Lean constructs the contact divisors, target label, helper primes and labels at every allowed scale of a high four-pair failure. It checks the Taylor inputs, both representatives, and the obstruction. The sixteen chart-specific residue equations give a rational exceptional equation. |
| Section 8, count positive additions | The exact-radical, partial-support at proportion $4/5$, and extra-prime counts are bounded by $T_6(407)$ at the published numerical parameters. |
| Section 10, numerical Belyi pullback | `belyi_projective_pullback` instantiates the height and radical estimates for the selected integral cover. It constructs the primitive image representatives, uses the integral form of degree \(n+2-d\) for the extra marks, and returns a nonzero separately homogeneous polynomial of the stated degree with that cover's content and coefficient norm. Its inputs include the marked root set and the three-marked exceptional equation. |
| Section 11.1, elliptic denominator radicals | `elliptic_normalized_denominator_count` transfers the affine bound from the marked-radical cut to the rational finite chart of the regular proper cubic function-field model. A separate theorem counts the unique degree-one place at infinity. In the worked example, the tower absorbs the small-height count once the large-height bound has been supplied. |
| Section 11.3, superelliptic rational points | Lean constructs the degree-\(m\) field and computes its canonical divisor degree \(m(d-1)-d-\gcd(m,d)\). The affine chart of the normalized function-field model injects into the rational solutions by evaluating the coordinates. The proof uses a unit derivative away from the branch points and total ramification at the simple zeros. `powerCurve_normalized_count_of_genus_cut` bounds the degree-one points from the genus hypothesis and the marked-radical cut, including the \(\gcd(m,d)\) contribution at infinity. |

## The Witt bridge

The pinned Lean theorem `OAI.NumberTheory.EffectiveVojta.Obstruction.no_jet_agreement`
works with `JetAgreement`. Its conditions include
\(K\geq\exp^{[20]}C\) and \(H\geq\exp^{[30]}K\).
The lower-level obstruction in that proof uses `Inputs.GivesProbes`,
which requires probes at arbitrarily large \(T\), and `ProbeParameters`,
which includes \(H\geq\exp(\exp n)\). Sections 5--7 of this manuscript
instead use data at \(T=\lceil H_o\rceil\) and a bound in terms of
\(H_*=2^{2(nB)^2}\). The finite theorem in the preprint has a proof at its
stated thresholds. The cutoff adapter below constructs the Lean transport
using the manuscript's powers and finite packet degree.

The pinned preprint gives the [fixed-target theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L1345-L1409)
and the [explicit thresholds](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L2788-L2814).

The local theorem `finiteWitt_channels_lt_exp` proves \(K^6<e^K\) for
\(K>5040\), which holds for the paper's choice of \(K\). Thus the exact choice
\(n=K^6\) cannot satisfy `ProbeParameters.n_lo`. The checked fixed-\(T\) cost
contradiction still takes an upstream `ProbeParameters` as input. The local
modulus product estimate uses the paper's own \(e^{900X}\) prime count,
\(\log \ell\ge e^{-400X}H\), and \(H>2^{X^2}\).

There is also a separate obstruction to reusing `PrimeTransport.Setup` at
the manuscript's scales. The theorem `finiteWitt_upstream_packet_incompatible`
proves that its premises \(q\geq e^{H^2}\) and \(\gamma n q\leq T\) are
inconsistent with \(T\leq 2H\) when \(H\geq 2\) and \(\gamma n\geq 1\).
The preprint instead chooses \(q=\lfloor T/(\gamma n)\rfloor\).
The local checks `finiteWitt_packet_window` and `finiteWitt_packet_interpolation`
verify the bounds on this finite packet choice and the two interpolation
conditions \(W\le q\sigma\) and \(2/\sigma\le q\) from the lower aperture
and height assumptions.

The checked adapter `upstream_box_exceeds_finite_packets` takes the actual
upstream type `Box s L`. A single root coordinate gives at least \(e^L\)
entries in the box. If \(L\ge cH\), \(c^2H>4R\), and \(q\le 2RH\),
its cardinality exceeds \(q\). The same result is checked at the skeleton
scale \(L\ge e^{-388X}H\) under \(H>2^{X^2}\) and \(R\le X\). This
identifies a specific transport estimate that needs a different argument
at finite packet degree.

The finite arithmetic in `FiniteWittBounds` budgets the list length by
\(\log D\le H\) and checks the target and joint helper heights from
the expansion and shift bounds. `FiniteExpansion` constructs the ordinary
expansion at the finite packet degree for a funded geometric grid. At the
cutoff, under its stated scale and aperture assumptions, a path starting at
\(L\) and ending at \(Y\) has row-height charge \(qY e^L\),
leakage at most \(e^{-L/(64s)}\), and a list of logarithmic length at most
\(100s^4Y+18s(\log H)^2\). The last estimate uses \(q\le 2RH\).

`FiniteTransportLayer` applies integral Hermite interpolation and the
prime-power correction at finite precision, and constructs the simultaneous
target and helper matrices on the same slots. Each correction adds at most
\(e^{-8X}\) to leakage and \(\log m+\log\nu+b\log\ell\) to row height.
When \(\sigma\ge e^{-X}\), the finite slot choice gives
\(\nu\ge qe^{-X}/2\), \(m\le e^{3X}\), and \(m\nu\le3q/\sigma\).
The buffer repair composes these matrices along the short word for
\(x^{-1}y\) with zero-height matching corrections. It acts between the
repeated box lists translated by \(x\) and \(y\) and reduces to the
identity modulo \(\ell^b\) when their mask reductions agree modulo \(\ell^s\).
The buffer clearance estimate checks the word truncation
\(e^{-370X}H\) and the lower buffer scale \(e^{-300X}H\) for masks
bounded by \(e^{-380X}H\), given \(s,\mathrm{wordLength}(s)\le X\).
`FiniteFoldedMove` constructs the folded elementary moves from the
same corrected Hermite slots, least representatives modulo \(\ell^s\),
and the pad repair. `FiniteShiftedSchedule` checks the budget for a path
starting at a scale \(L\) above the base scale \(A\). The target height
uses \(qY e^{A/32}\), where \(Y\) is the final scale, and adding the finite
aperture floor changes only the leakage allowance. `FiniteSkeleton`
chooses the actual slots and constructs the whole folded path and
central round trip. `FiniteWittNetwork` joins those matrices to the
ordinary expansions. The assembled list has exactly \(m_1m_2|I|\)
indices, where \(m_1,m_2\) are the ordinary expansion lengths and \(I\)
is the middle list. Both endpoint maps have equal fibers and the round
trip preserves each helper's prime-power congruence.
`finiteWitt_network_budgeted` uses the stated finite simulation and
scale inequalities to obtain \(\log|D|\le H\), leakage allowances
\(e^{-\lambda B}\) and \(e^{-\kappa B}\), a target height allowance
\(\zeta TH/4\), and a uniform helper height allowance \(e^{-200X}TH\).
The transport is built on the pinned Lean library's nonnegative
unitriangular boxes. The endpoint cardinality estimate uses the sum of
the root steps in these boxes.

`FiniteDecoderCheck` proves the common-kernel splitting for a common
initial transport and individual legs and uses it to verify the decoder
rank bounds and rectangle cost. `FiniteDecoderPackets` instantiates
moment polarization and frame realization at the finite packet degree and
obtains the decoder from the distinguished target's certificate.
`FiniteWittDecoder` derives the split discrepancy from the network.
`FiniteAdelicComparison` proves the terminal price gap and applies the
generic activation theorem without an upstream `ProbeParameters`. Its
numerical margin includes the explicit recovery toll in that theorem.

[FiniteProbes](upstream/FiniteProbes.lean) constructs the two supported
Taylor blocks with the chosen multipliers. It checks row degrees, row
aspect, entry bounds, target divisibility, and translation through the
fixed deep and shallow orders. [FiniteHelpers](upstream/FiniteHelpers.lean)
selects \(\lceil e^{901X}\rceil\) distinct primes in the required log
interval outside the fixed excluded factors. The helper construction
uses bounded CRT lifts and proves the linear quotient equations and
complementary-product Bézout identity. It preserves all component
residues, gives explicit sizes for the lifted coordinates, quotients,
and corrected Bézout coefficients. [FiniteHelperLabel](upstream/FiniteHelperLabel.lean)
assembles those values on the target's original digit slots, proves the
defining equations and every congruence modulo \(\ell^s\), and bounds
every slot by \(\ell^{K^4}\). The checked numerical specialization uses
\(U=Z_c^3\) and \(F=KZ_c^8\) and converts the slot bound into the
transport height allowance. [FiniteProbeEntryBudget](upstream/FiniteProbeEntryBudget.lean)
combines the Taylor coefficient, column count, helper label height,
and residue bounds into \(TK^8\log\ell\) and converts this to the
required simulation estimate.

[FiniteDigitEncoding](upstream/FiniteDigitEncoding.lean) constructs
signed target digits with the prescribed lengths and checks their
integer decoding and the per-block degree.
[FiniteDigitTarget](upstream/FiniteDigitTarget.lean) fixes the auxiliary
and elimination polynomials before choosing the target. At a nonzero
evaluation of the elimination polynomial, it selects a single
invariant derivative using the original digit slots. The two
representatives have the same nonzero target value and agree through
weight \(P/2\) at every label satisfying the integer quotient and Bézout
identities. The first representative has weighted degree at most
\(1.001AP\sum_j\deg x_j\) and energy at most \(9(s-1)AP\).
[FiniteDigitCoefficientBounds](upstream/FiniteDigitCoefficientBounds.lean)
checks the joint weight of the label and difference variables in each
chart. [FiniteDigitWeights](upstream/FiniteDigitWeights.lean) preserves
the coefficient budgets through division, and the Bézout combination
adds only base-slot degree. With digit degree at most \(L\), the second
representative has degree at most
\((18009A+1)LP+P\deg m_0\) and energy at most \(9(s-1)AP\).
[FiniteDigitNumerics](upstream/FiniteDigitNumerics.lean) places these
bounds within \(KCP/2\) and \(CP\) at the cutoff.

[FiniteCutoffPlan](upstream/FiniteCutoffPlan.lean) verifies the threshold
powers, Taylor-independent packet floor and precision, word-length
majorant, hub height and leakage, and the four grid crossings.
[FiniteCutoffNetwork](upstream/FiniteCutoffNetwork.lean) instantiates
`finiteWitt_network_budgeted` with these witnesses. Its inputs still
include the packet-system strength and dimension at the chosen packet
degree and the concrete target and helper label height and congruence
bounds.

[FiniteMarkedTensor](upstream/FiniteMarkedTensor.lean) forms the
transported entries as the product of the channel entries times the
probe entry. It derives the propagated congruences, the height of
the difference and first blocks, and the remaining three quarters of
the target gain. The price theorem uses the simulation modulus mass,
the word-size bound, and a local readout at the marking site to prove
the two transfers for all permitted word lengths. The recovery theorem
fixes a rational height price with recovery and chooses a common
certificate and recovery prime, with budget \(p^{1+2en}\) when the packet
and ambient dimensions are at most \(p^e\).
[FinitePlaneRectangle](upstream/FinitePlaneRectangle.lean) verifies the
two-rank midpoint estimate with the manuscript's horizontal side
length \(1/100\). [FiniteStack](upstream/FiniteStack.lean) checks the
benchmark interval, the two marked transfers, and the
two-site test with the masks and probes on the same layout. The lower
benchmark is expressed using the row reference and the explicit
mirror and probe-aspect loss from the pinned Lean stack theorem.
[FiniteStackCutoff](upstream/FiniteStackCutoff.lean) applies the
finite split-rank bounds and charges the wires and the midpoint toll.
[FinitePriceGeometry](upstream/FinitePriceGeometry.lean) computes the
exact widths of the four-site layout and its triangle, proves the
partial direct-sum bonus, and checks the width and gap inequalities
used by the activation margin.
[FiniteStackNumerics](upstream/FiniteStackNumerics.lean) bounds the
mirrored benchmark loss by eight times the width excess times the
scale, including the probe-row wire. The triangle supplies ninety
times that width excess times the scale, leaving eighty-two for the
terminal comparison. The same proof budgets the packet wire and the
marking, summation, and recovery tolls.
[FiniteStackActivation](upstream/FiniteStackActivation.lean) applies
the inequality on the assembled rational stacks and identifies their
residue reductions with the stacks used by the rectangle test.
[FiniteStackCutoffMark](upstream/FiniteStackCutoffMark.lean) pays both
marked transfers with the actual probe and channel entries.
[FiniteStackResidue](upstream/FiniteStackResidue.lean) selects one prime
for the decoder, split rank bounds, rectangle test, and recovery.
[FiniteObstructionAtCutoff](upstream/FiniteObstructionAtCutoff.lean)
constructs the packet system and transport from the input bounds and
excludes recurring certificates at the fixed finite degree.

[FiniteProbeCutoffCertificate](upstream/FiniteProbeCutoffCertificate.lean)
turns a nonzero elimination value into a certificate of degree at
most \((C+4)TP\) and radius \(\rho TP\). The same integer translation
matrices occur in
[the certificate transfer](upstream/FiniteProbeTransportCertificate.lean)
and [the Taylor obstruction](upstream/FiniteTaylorObstruction.lean).
[FiniteDigitResidue](upstream/FiniteDigitResidue.lean) uses the
obstruction to derive eventual vanishing of the uniform elimination
polynomials at the prepared targets, with the characteristic threshold
allowed to depend on the target.
[FiniteResidueEquation](upstream/FiniteResidueEquation.lean) identifies
the pair variables with the coordinates of scaled additions and
specializes the eventual equations to a rational high-cut equation.

## Actual high failures and split markings

[ContactFactors](RadicalMultiplicity/ContactFactors.lean) groups the
prime powers into pairwise coprime divisors and bounds the logarithmic
loss from rounding and truncating their coefficients.
[AdditionContact](RadicalMultiplicity/AdditionContact.lean) instantiates
these factors with the valuations of the actual positive additions. Its
cutoff theorem proves $A\le D_0\le4A$ and
$D_0\ge(1+10^{-3})A W_x/H+A/32$ for every allowed scale. The normalized
pair uses the smaller of $a$ and $b$ and a signed denominator. The
same module supplies the exponent sum bound and helper primes that
avoid all the contact divisors via
[HelperPrimes](RadicalMultiplicity/HelperPrimes.lean).

[FiniteAdditionTarget](upstream/FiniteAdditionTarget.lean) constructs
the unimodular mark matrices, exact quotient and Bézout values, and the
common signed digit label. It proves the coordinate degree inequality
required for the first representative and bounds the size of every
target digit.
[FiniteAdditionProbe](upstream/FiniteAdditionProbe.lean) bounds the
actual shallow first-block entries by the second-block gain at the
specified target height.
[ContactSaving](RadicalMultiplicity/ContactSaving.lean) shows that the
elimination recurrence, with the factor of sixteen for the normalized
charts, satisfies the degree premise of the
$T_6(407)$ counting reduction.
[AdditionCharts](RadicalMultiplicity/AdditionCharts.lean) proves the
linear pullback and combines chart-specific eventual residue equations
into one rational high-cut equation of that degree.

[FiniteAdditionSizing](upstream/FiniteAdditionSizing.lean) checks the
slot-length bounds, the total number of digit slots, and the weighted
degree and coefficient norm estimates for the auxiliary product.
[FiniteDigitHelperAssembly](upstream/FiniteDigitHelperAssembly.lean)
constructs a helper on the exact target slots and proves the decoded
quotient and Bézout equations there, the congruence modulo $\ell^s$,
and the common slot-height bound.
[FiniteTaylorParameters](upstream/FiniteTaylorParameters.lean) exhibits
the cutoff transport constants, with working width $2s^3$.
[FiniteTaylorLabel](upstream/FiniteTaylorLabel.lean) constructs the
sign matrix and verifies the channel heights at the target and helpers.
[FiniteTaylorMatrix](upstream/FiniteTaylorMatrix.lean) checks the row
cutoffs and matrix dimensions, both absolute target entry bounds, and
the helper entry and translation budgets.
[FiniteTaylorAssembly](upstream/FiniteTaylorAssembly.lean) uses these
bounds to apply the obstruction at the fixed height.
[FiniteDigitTargetResidue](upstream/FiniteDigitTargetResidue.lean)
constructs the helper primes and all their labels from one sized
target, then obtains eventual vanishing of the uniform elimination
polynomials.
[FourPairNumerics](upstream/FourPairNumerics.lean) proves the
parameter comparisons symbolically at the published tower seed.

[SplitContact](RadicalMultiplicity/SplitContact.lean) bounds the
discarded logarithmic mass by the sum over unordered pairs of marks
of the logs of their absolute determinants. It proves the archimedean
estimate for a nonminimizing mark and transfers the combined error
estimates to the general normalized saving.

[FiniteAdditionCutoffResidue](upstream/FiniteAdditionCutoffResidue.lean)
constructs the sized, indexed target for every scaled high failure and
combines its residue equations across the sixteen charts.
[FiniteAdditionExactBound](upstream/FiniteAdditionExactBound.lean)
proves the rational exceptional equation and the three counts at
$T_6(407)$. The terminal axioms audit reports only `propext`,
`Classical.choice`, and `Quot.sound`.

For general split markings, [FiniteSplitNumerics](upstream/FiniteSplitNumerics.lean)
checks the rounding, concentration, dimension, and increment margins
at the stated Witt length. [FiniteSplitAuxiliary](upstream/FiniteSplitAuxiliary.lean)
constructs a single nonzero polynomial with the required degrees and
jet divisibility for every contact pattern.
[SplitContactPatterns](RadicalMultiplicity/SplitContactPatterns.lean),
[SplitCharts](RadicalMultiplicity/SplitCharts.lean), and
[SplitHeights](RadicalMultiplicity/SplitHeights.lean) give the retained
valuations, integral chart matrices, and archimedean bounds.
[FiniteSplitSaving](upstream/FiniteSplitSaving.lean) applies these estimates
to the scaled points at the cutoff.
[FiniteSplitIntegerTarget](upstream/FiniteSplitIntegerTarget.lean) and
[FiniteSplitDigitEncoding](upstream/FiniteSplitDigitEncoding.lean)
construct the exact quotient and Bézout values and encode them on a
shared digit label. [FiniteSplitTargetResidue](upstream/FiniteSplitTargetResidue.lean)
constructs the helpers and establishes eventual residue vanishing for
the sized split-marked targets.
[FiniteSplitFailureResidue](upstream/FiniteSplitFailureResidue.lean)
derives the size and saving inequalities for every scaled high failure
and applies that residue theorem to its actual digit label.
[FiniteSplitCompletion](upstream/FiniteSplitCompletion.lean) gives the
separately homogeneous rational equation from the chart residue
equations and handles the finite low-height box.
[FiniteSplitExactBound](upstream/FiniteSplitExactBound.lean) proves
`split_exceptionalEquation` for arbitrary primitive split markings,
with degree strictly below $T_6(V_0^2+5)$. The proof multiplies the chart
pullbacks over each residue field before specializing and removing the
pair scales. The height estimates cover every scale used in that grid.
The terminal audit reports only `propext`, `Classical.choice`, and
`Quot.sound`.

[Pinned Lean jet-agreement statement](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/JetAgreement.lean) ·
[Pinned Lean probe statement](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/CertifiedProbes.lean) ·
[Pinned Lean parameters](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/ProbeParameters.lean) ·
[Pinned transport setup](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean)

The transport adapters follow the geometry of the pinned proof and use
products of finite list lengths in the cutoff bounds.
[Pinned preprint transport estimates](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L2844-L2949)

## Upstream modules rebuilt in this pass

- OpenAI math revision `0a7d702ba75db81ba09de7600adeefcd637588c1`, module
  `OAI.NumberTheory.ABC.Split.Pairing`. The axioms audit of
  `hasCert_pairing` returned `propext`, `Classical.choice`, and `Quot.sound`.
- The same revision's `OAI.NumberTheory.EffectiveVojta.Jacobian.DerivativeIdealIdentity`
  built and passed the same axioms audit. Its public elimination theorem uses
  derivatives of weight at most \(P/4\) with a triple-exponential degree bound.
  [FiniteDerivativeIdentity](upstream/FiniteDerivativeIdentity.lean)
  instead starts with the manuscript's larger derivative budget. This
  allows the Wronskian eliminations and Frobenius descents to preserve the
  exact degree recurrence with one step per removed slot. It yields the
  stated multiplier bound and requires the characteristic to exceed
  the final degree majorant. [Pinned Lean statement](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/DerivativeIdealIdentity.lean#L118-L132)
- [FiniteAuxiliary](upstream/FiniteAuxiliary.lean) checks the finite
  kernel step for all forbidden coefficients.
  [FiniteAuxiliaryGrid](upstream/FiniteAuxiliaryGrid.lean) and
  [FiniteAuxiliaryGridBudget](upstream/FiniteAuxiliaryGridBudget.lean)
  apply a finite tilt and variance bound to select the energy sublevel.
  [FiniteAuxiliaryCount](upstream/FiniteAuxiliaryCount.lean) attaches the
  independent base exponents and checks the dimension comparison.
  [FiniteAuxiliaryFourPair](upstream/FiniteAuxiliaryFourPair.lean)
  specializes the bound to eight variables with the paper's
  \(\tau=2^{-40}\) and exceptional fraction \(2^{-700}\).
  [Pinned finite tilt](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Count/Tilt.lean)
- [FiniteAuxiliaryPatterns](upstream/FiniteAuxiliaryPatterns.lean)
  constructs a single polynomial for the pair charts and normalized
  substitutions. [FiniteAuxiliaryWitt](upstream/FiniteAuxiliaryWitt.lean)
  proves the truncated Witt unit-root lift and coefficient scaling.
  [FiniteAuxiliarySubstitution](upstream/FiniteAuxiliarySubstitution.lean)
  restores the omitted quotient over arbitrary coefficient algebras.
  [FiniteAuxiliaryJet](upstream/FiniteAuxiliaryJet.lean) and
  [FiniteAuxiliaryDivisibility](upstream/FiniteAuxiliaryDivisibility.lean)
  prove the two-increment divisibility in one pair chart and check the
  four-pair arithmetic at the claimed loss.
  [FiniteAuxiliaryPolynomial](upstream/FiniteAuxiliaryPolynomial.lean)
  combines these results for the same nonzero polynomial, with total
  degree \(9AP\), degree at most \(1.001AP\) in each variable, and
  divisor order \(b_\nu P\) on the two increments in every pair chart.
- [FiniteProbeGluing](upstream/FiniteProbeGluing.lean) checks the
  integer Bézout identity on the Witt jets and combines the resulting
  factors. [FiniteProbeCertificate](upstream/FiniteProbeCertificate.lean)
  uses truncated binomial amplification and ordinary-variable
  displacement encoding to construct a `HasCert` at \(\rho TP\)
  on the actual two Taylor blocks. Its hypotheses give the two
  bounded representatives with a common jet at \(P/2\), the nonzero
  target value, and the row bounds.
  [FiniteCertificateDescent](upstream/FiniteCertificateDescent.lean)
  projects the coefficients of an extension-field certificate to
  the prime field while retaining its full degree and radius bounds.
- The same revision's `OAI.NumberTheory.EffectiveVojta.Obstruction.CostContradiction`
  built and the fixed-stage check passed the same axioms audit.
- Its `OAI.NumberTheory.ABC.Transport.BoxSpec` module was used to check
  the transport box cardinality bound. [Lean adapter](upstream/FinitePacketCheck.lean)
- The finite transport adapters use the pinned Hermite, expansion,
  integral word, and folded transport modules. Their axiom checks
  returned `propext`, `Classical.choice`, and `Quot.sound`.
- The fixed-probe, integer-helper, cutoff-network, and marked-tensor
  adapters use the pinned integer Taylor, simulation-prime, congruence
  price, and upper-recovery modules. Their axiom checks returned the
  same three axioms.
- LANA Belyi revision `9ce4d3f793d3bc831f2fc7214b7dbad90ea012d8`, module
  `Belyi.NoncriticalP1.Main`. The axioms audit of both
  `exists_isNoncriticalBelyi` and `exists_isNoncriticalBelyi_of_poly`
  returned the same three axioms. The module was built against the
  companion's mathlib revision.

The curve-field fiber check uses the upstream fundamental identity and
Riemann–Hurwitz theorem. Its replay on Lean 4.34.1 applies the
[compatibility patch](upstream/belyi-lean-4.34.patch).
For higher-order ramification the intermediate field is generated by a
rescaled power of \(y\) whose defining right-hand side is a local unit.
[KummerGenus](upstream/KummerGenus.lean) uses the dimension of regular
differentials over the full constant field as the function-field genus.
Lean checks its independence of the separating parameter. The
Riemann–Roch space bound and the evenness of the computed canonical
degree give the implication from genus at least two to canonical degree
at least two required by the count.

The optional checks import the pinned libraries. The default companion
build imports mathlib and the local modules only.
