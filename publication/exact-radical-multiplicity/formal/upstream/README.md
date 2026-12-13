# Upstream Lean checks

These files use Lean 4.34.1 and mathlib revision
`d13f23b723b8a846827a245b89c10fc7d3f11612`, matching the local companion.
Replay them in separate Lake projects with the companion's `lean-toolchain`.

- For the Witt, transport, decoder, and adelic checks, check out [OpenAI math at `0a7d702b`](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1)
  and put its `lean/OAI` directory at the new project's `OAI` source root.
  Declare `[[lean_lib]]` with `name = "OAI"` in its `lakefile.toml`.
- For `BelyiExistence.lean`, `BelyiHomogeneous.lean`, `KummerFibers.lean`, and `KummerGenus.lean`, check out [LANA Belyi at `9ce4d3f7`](https://github.com/lana-agents/belyi/tree/9ce4d3f793d3bc831f2fc7214b7dbad90ea012d8)
  and put its `Belyi` directory at the new project's `Belyi` source root.
  Declare `[[lean_lib]]` with `name = "Belyi"` in its `lakefile.toml`.

Use this dependency in both Lake projects.

```toml
[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4.git"
rev = "d13f23b723b8a846827a245b89c10fc7d3f11612"
```

Run `lake update` and `lake exe cache get` in each project. Then run the
corresponding pair of commands with the check file in that project.

```sh
lake build +OAI.NumberTheory.ABC.Split.Pairing:olean
lake env lean PairingCheck.lean
lake build +OAI.NumberTheory.EffectiveVojta.Jacobian.DerivativeIdealIdentity:olean
lake env lean DerivativeIdealCheck.lean
lake build +OAI.NumberTheory.EffectiveVojta.Obstruction.CostContradiction:olean
lake env lean FiniteStageCheck.lean
```

```sh
lake build +Belyi.NoncriticalP1.Main:olean
lake env lean BelyiExistence.lean
```

Build the local companion first and append its absolute `.lake/build/lib/lean`
path to `LEAN_PATH` before checking the finite packet, decoder, and transport
layer files in the OpenAI math project or checking `BelyiHomogeneous.lean` and
`KummerFibers.lean` in the Belyi project.

```sh
lake build +OAI.NumberTheory.ABC.Transport.BoxSpec:olean
lake env lean FinitePacketCheck.lean
lake build +OAI.NumberTheory.ABC.Cost.TailCuts:olean +OAI.NumberTheory.ABC.Cost.TailRectangle:olean +OAI.NumberTheory.ABC.Transport.Matrix:olean
lake build +OAI.NumberTheory.EffectiveVojta.Obstruction.TransportCosts:olean +OAI.NumberTheory.ABC.Decoder.Main:olean +OAI.NumberTheory.ABC.Polar:olean
lake env lean FiniteDecoderPackets.lean
lake build +OAI.NumberTheory.ABC.Transport.HermiteMain:olean +OAI.NumberTheory.EffectiveVojta.Obstruction.HighPrecisionTransport:olean +OAI.NumberTheory.ABC.Effective.Fold.IntegralWord:olean +OAI.NumberTheory.ABC.Effective.Fold.FoldableTransport:olean
lake build +OAI.NumberTheory.ABC.Transport.ExpansionMain:olean
lake build +OAI.NumberTheory.ABC.Cost.FocusResult:olean
lake env lean FiniteAdelicComparison.lean
```

For the checks that import other adapters, place the following source files
at the OpenAI Lake project's root and build them in dependency order. The
companion's absolute build path must already be in `LEAN_PATH`.

```sh
mkdir -p .lake/finite-adapters
export LEAN_PATH="$(pwd)/.lake/finite-adapters:$LEAN_PATH"
for module in FiniteShiftedSchedule FiniteExpansion FiniteTransportLayer \
  FiniteFoldedNetwork FiniteFoldedMove FiniteSkeleton FiniteNetworkAssembly \
  FiniteWittNetwork FiniteDecoderCheck FiniteWittDecoder
do
  lake env lean -o ".lake/finite-adapters/$module.olean" "$module.lean" || exit
done

lake build +OAI.NumberTheory.Vojta.Geometry.Jacobian.IntegerProbes:olean +OAI.NumberTheory.EffectiveVojta.Obstruction.TaylorTranslation:olean +OAI.NumberTheory.ABC.Rational.ProbesDimensions:olean
lake build +OAI.NumberTheory.EffectiveVojta.Obstruction.SimulationPrimes:olean +OAI.NumberTheory.EffectiveVojta.Obstruction.CongruenceCost:olean +OAI.NumberTheory.ABC.Cost.UpperRecovery:olean +OAI.NumberTheory.ABC.HeightPrice.Close:olean
for module in FiniteProbes FiniteHelpers FiniteCutoffPlan FiniteCutoffNetwork FiniteMarkedTensor
do
  lake env lean -o ".lake/finite-adapters/$module.olean" "$module.lean" || exit
done

lake build +OAI.NumberTheory.EffectiveVojta.Jacobian.DerivativeIdealIdentity:olean +OAI.NumberTheory.ABC.Cost.TailRectangle:olean +OAI.NumberTheory.ABC.Cost.StackBoundApply:olean +OAI.NumberTheory.ABC.Cost.RestoreTest:olean
for module in FiniteHelperLabel FiniteAuxiliary FiniteDerivativeFiltration \
  FiniteDerivativeIdentity FinitePlaneRectangle FiniteStack FiniteStackCutoff
do
  lake env lean -o ".lake/finite-adapters/$module.olean" "$module.lean" || exit
done

lake build +OAI.NumberTheory.ABC.Count.Tilt:olean +OAI.NumberTheory.ABC.Witt.Bounds:olean +OAI.NumberTheory.ABC.Witt.TranslateBounds:olean
for module in FiniteAuxiliaryGrid FiniteAuxiliaryGridBudget FiniteAuxiliaryWitt \
  FiniteAuxiliaryCount FiniteAuxiliarySubstitution FiniteAuxiliaryJet \
  FiniteAuxiliaryFourPair FiniteAuxiliaryDivisibility FiniteAuxiliaryPatterns \
  FiniteAuxiliaryPolynomial
do
  lake env lean -o ".lake/finite-adapters/$module.olean" "$module.lean" || exit
done

lake build +OAI.NumberTheory.Vojta.Geometry.Jacobian.PowerSplitting:olean +OAI.NumberTheory.EffectiveVojta.Obstruction.AmplifiedAgreement:olean +OAI.NumberTheory.ABC.Cost.Copy:olean
for module in FiniteProbeGluing FiniteProbeCertificate FiniteCertificateDescent \
  FiniteProbeEntryBudget FinitePriceGeometry FiniteStackNumerics \
  FiniteAdelicComparison FiniteStackActivation FiniteStackResidue FiniteStackCutoffMark \
  FiniteDecoderPackets FinitePacketResidueBudget FiniteObstructionAtCutoff \
  FiniteDigitJets FiniteDigitWeights FiniteDigitRepresentatives FiniteDigitChart \
  FiniteDigitCoefficientBounds FiniteDigitTarget FiniteDigitNumerics FiniteDigitEncoding \
  FiniteAdditionTarget FiniteAdditionProbe \
  FiniteProbeTransportCertificate FiniteProbeCutoffCertificate FiniteTaylorObstruction \
  FiniteResidueEquation FiniteDigitResidue
do
  lake env lean -o ".lake/finite-adapters/$module.olean" "$module.lean" || exit
done

lake build +OAI.NumberTheory.ABC.Polar.Signs:olean
for module in FiniteAdditionSizing FiniteDigitHelperAssembly FiniteTaylorParameters \
  FiniteTaylorLabel FiniteTaylorMatrix FiniteTaylorAssembly FiniteDigitTargetResidue FourPairNumerics \
  FiniteAdditionCutoffResidue FiniteAdditionExactBound FiniteSplitNumerics FiniteSplitAuxiliary \
  FiniteSplitCutoffNumerics FiniteSplitTargetResidue FiniteSplitDigitEncoding \
  FiniteSplitIntegerTarget FiniteSplitSaving FiniteSplitFailureResidue FiniteSplitCompletion \
  FiniteSplitExactBound
do
  lake env lean -o ".lake/finite-adapters/$module.olean" "$module.lean" || exit
done
```

On Windows, use `;` as the separator for the two directories in
`LEAN_PATH`. The order of the Lean invocations is the same.

Apply [the compatibility patch](belyi-lean-4.34.patch) to the pinned Belyi
checkout before building the curve-field modules.

```sh
lake env lean BelyiHomogeneous.lean
lake build +Belyi.CurveField.KummerStep:olean +Belyi.CurveField.Rational:olean +Belyi.CurveField.Hurwitz:olean +Belyi.CurveField.RiemannRochSpace:olean
mkdir -p .lake/finite-adapters
export LEAN_PATH="$(pwd)/.lake/finite-adapters:$LEAN_PATH"
lake env lean -o .lake/finite-adapters/KummerFibers.olean KummerFibers.lean
lake env lean KummerGenus.lean
```

See [the verification record](../VERIFICATION.md) for the hypotheses
needed to apply these checks to the manuscript.

The derivative adapters, the coefficient encoding in
`FiniteProbeCertificate`, and the width proof in `FinitePriceGeometry`
are derived from the corresponding files at the pinned OpenAI revision.
The [Apache 2.0 license](OPENAI-APACHE-2.0.txt) accompanies those files.
