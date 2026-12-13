# Exact radical multiplicity in Lean

The companion uses Lean 4.34.1 and mathlib revision
`d13f23b723b8a846827a245b89c10fc7d3f11612`.

With Elan installed, run these commands from this directory.

```sh
lake exe cache get
lake build
lake env lean Check.lean
```

The [end-to-end four-pair check](upstream/FiniteAdditionExactBound.lean)
proves the exceptional equation and the $T_6(407)$ counts for exact
radical multiplicity, partial support at proportion $4/5$, and the
extra-prime budget. The [upstream replay](upstream/README.md) builds
this theorem against the pinned OpenAI Lean revision. The
[general split-marking check](upstream/FiniteSplitExactBound.lean)
proves the separately homogeneous exceptional equation of total
degree strictly below $T_6(V_0^2+5)$ at the stated general parameters.

- [Specialization](RadicalMultiplicity/Specialization.lean) reduces the problem to one integral determinant.
- [Polynomials](RadicalMultiplicity/Polynomials.lean) specializes bounded-degree equations from fields of unbounded characteristic and descends along the pairwise scaling grid to affine and separately homogeneous rational equations.
- [Counting](RadicalMultiplicity/Counting.lean) encodes ordered primitive additions, proves the radical and height estimates, and bounds exact-radical and partial prime-support counts via interpolation. The results concern all additions in a fiber and use `Set.encard`.
- [Bounds](RadicalMultiplicity/Bounds.lean) proves the tower comparison symbolically in the threshold parameters. Substituting `q = 404` gives the six-level tower starting at 407.
- [Completion](RadicalMultiplicity/Completion.lean) connects eventual residue equations to a rational cut for high failures on the positive-addition chart. It absorbs the finite height box and proves the two bounds starting at 407 from that cut and the stated parameter inequalities.
- [Prime support with extra primes](RadicalMultiplicity/PrimeCore.lean) proves the same four-factor count when additions may omit some of the allowed primes and introduce extra primes within the stated weight budget. It includes the case where the whole common core is present and the extra logarithmic weight is at most one eleventh of the core's weight.
- [Contact rounding](RadicalMultiplicity/ContactRounding.lean) checks the determinant divisibility and the valuation rounding budget in the construction of a Witt target.
- [Elimination bound](RadicalMultiplicity/EliminationBound.lean) checks the growth of the degree recurrence used for the auxiliary equation.
- [Finite Witt scales](RadicalMultiplicity/FiniteWittScales.lean) checks the parameter powers, the simulation-modulus product, and the packet degree and aperture bounds at a single finite degree. It also checks the incompatibility of the upstream Lean channel and packet requirements with the manuscript's parameter choice.
- [Finite Witt bounds](RadicalMultiplicity/FiniteWittBounds.lean) checks the packet degree, decoder degree and radius, transport list length and height, and repair precision at the finite scales. The optional checks construct the [target decoder](upstream/FiniteDecoderPackets.lean) from a Witt certificate, prove the [rank and cost estimates](upstream/FiniteDecoderCheck.lean), and construct the [congruence-corrected Hermite layers and buffer repair](upstream/FiniteTransportLayer.lean).
- [Finite transport paths](upstream/FiniteExpansion.lean) construct the ordinary box expansion at the finite packet degree and bound its actual logarithmic list length. The [shifted schedule](upstream/FiniteShiftedSchedule.lean) retains the hub-scale height bound along the much larger skeleton. [Finite folded moves](upstream/FiniteFoldedMove.lean) construct congruent moves on canonical masks, and the [finite skeleton](upstream/FiniteSkeleton.lean) supplies the slots, repairs, and common central round trip. [The network](upstream/FiniteWittNetwork.lean) joins this with the ordinary expansions and checks the size, height, and leakage budgets under the finite scale hypotheses.
- [The network-to-decoder check](upstream/FiniteWittDecoder.lean) obtains the split discrepancy directly from the network at sufficiently large residue primes. The [adelic comparison check](upstream/FiniteAdelicComparison.lean) proves the terminal price inequality and applies activation with explicit tensor and recovery hypotheses.
- [Fixed Taylor probes](upstream/FiniteProbes.lean) construct both Taylor blocks, their target divisibility, and a bounded common helper simulation. [The helper probe budget](upstream/FiniteProbeEntryBudget.lean) checks the bound on the translated entries at the simulation primes. [Finite helpers](upstream/FiniteHelpers.lean) choose the simulation primes and construct congruent integer divisors, coordinates, quotients, and corrected Bézout coefficients. [Assembled helper labels](upstream/FiniteHelperLabel.lean) put all those values into the existing digit slots with the uniform height bound.
- [The four-pair auxiliary construction](upstream/FiniteAuxiliaryPolynomial.lean) gives one polynomial with the prescribed degrees and Witt divisibility in all the chosen pair charts. [The derivative-ideal identity](upstream/FiniteDerivativeIdentity.lean) checks the recurrence and multiplier degrees.
- [The fixed-probe certificate](upstream/FiniteProbeCertificate.lean) amplifies a common jet at order \(P/2\) and constructs a certificate at order \(\rho TP\). [The Bézout gluing step](upstream/FiniteProbeGluing.lean) combines the individual pattern factors on those jets. [Certificate descent](upstream/FiniteCertificateDescent.lean) takes the certificate from an extension field to the prime field.
- [Digit jets](upstream/FiniteDigitJets.lean) decode the actual integer label slots and construct a common quotient for all labels satisfying the quotient equations. [Pair charts](upstream/FiniteDigitChart.lean) check that the derivative is extracted in the original coordinates after the forward and inverse pair changes. [The target theorem](upstream/FiniteDigitTarget.lean) constructs both representatives with a common nonzero target value and agreement at all helper labels. It checks the degree and energy of both representatives.

- [Cutoff certificates](upstream/FiniteProbeCutoffCertificate.lean) verify the numerical degree and energy budgets and construct the certificate at degree \((C+4)TP\) and radius \(\rho TP\). [The certificate transfer](upstream/FiniteProbeTransportCertificate.lean) uses the same shallow columns and integer helper translations as the stack and descends to the prime field.
- [Cutoff scales](upstream/FiniteCutoffPlan.lean) choose the finite degrees and geometric grid crossings. [The cutoff network](upstream/FiniteCutoffNetwork.lean) uses those scales to construct the budgeted network from finite packet and integer label data.
- [Marked tensors and recovery](upstream/FiniteMarkedTensor.lean) check the transported entry bounds and both price transfers, and select one certificate prime at which the rational price recovers with adequate focal and rectangle budgets.
- [The rectangle](upstream/FinitePlaneRectangle.lean) allows the manuscript's horizontal side of length (1/100). [Stacks](upstream/FiniteStack.lean) and [the cutoff test](upstream/FiniteStackCutoff.lean) use that geometry with the actual mask, transport, tag, and probe indices. [The activation geometry](upstream/FinitePriceGeometry.lean) computes the widths and proves the triangle bonus on the same sites.
- [Stack activation](upstream/FiniteStackActivation.lean) applies the contradiction to the assembled stacks, with [numerical budgets](upstream/FiniteStackNumerics.lean) for the benchmark loss, packet wire, and recovery tolls.

- [The fixed-cutoff obstruction](upstream/FiniteObstructionAtCutoff.lean) constructs the decoder and common-list transport from the prepared integer inputs and excludes recurring certificates. [The Taylor obstruction](upstream/FiniteTaylorObstruction.lean) chooses the helper translations and applies the same result to the actual Taylor blocks. [The residue equations](upstream/FiniteDigitResidue.lean) give eventual vanishing of the fixed elimination polynomials at prepared targets.
- [Belyi arithmetic](RadicalMultiplicity/BelyiArithmetic.lean) checks the normalized height comparison from the two Sylvester adjugate identities and the joint radical budget from the factor support. [Height margins](RadicalMultiplicity/HeightMargins.lean) checks the joint logarithmic inequalities for the Belyi, elliptic, and superelliptic arguments.
- [Belyi factors](RadicalMultiplicity/BelyiFactors.lean) derives the integral prime-support bound from geometric coverage, with the content of the image form as the coefficient factor. It also proves the coefficient-sum evaluation bound. [Bézout identities](RadicalMultiplicity/BelyiBezout.lean) constructs bounded-degree integral identities for the coordinate powers from the absence of a common geometric zero, giving a uniform normalized height bound.
- [Numerical Belyi transfer](RadicalMultiplicity/BelyiTransfer.lean) constructs the primitive image pairs, derives their height and radical inequalities, and checks the degree and separate homogeneity of the pullback from the target exceptional equation. The [selected-cover check](upstream/BelyiHomogeneous.lean) applies it to the integral forms of the marked Belyi cover.
- [Polynomial pullback](RadicalMultiplicity/Pullback.lean) checks substitution, nonvanishing under surjectivity over an infinite extension field, degree control, and the correction by factors for the extra marks and the finite projective height box.
- [Homogeneous covers](RadicalMultiplicity/HomogeneousCover.lean) checks surjectivity on pairs and clearing a common denominator. [Polynomial preimages](RadicalMultiplicity/PolynomialHurwitz.lean) counts the points above a set of values containing the finite critical values. The [optional Belyi check](upstream/BelyiHomogeneous.lean) applies these results to the upstream elementary maps.
- [Curve denominators](RadicalMultiplicity/CurveDenominators.lean) checks the denominator powers, the numerator identity, and the resulting radical divisibility for rational solutions of monic power equations.
- [Curve counts](RadicalMultiplicity/CurveCounts.lean) checks the rational boxes and the point counts from the stated affine cuts, including the degree-two bound for elliptic fibers.
- [Curve heights](RadicalMultiplicity/CurveHeights.lean) links the superelliptic affine count to the marked-radical cut under the canonical degree criterion. It also checks how a bound on the infinity fiber contributes to the total count.
- [Elliptic counts](RadicalMultiplicity/EllipticCounts.lean) links the elliptic point count to the marked-radical cut by establishing the joint inside and outside prime budget for the actual points.
- [Power-curve field](RadicalMultiplicity/PowerCurveField.lean) constructs the degree-\(m\) extension by Eisenstein's criterion. The [optional Kummer check](upstream/KummerFibers.lean) computes the exact ramification and canonical divisor degree, proves the affine coordinate injection on rational points of the normalized model, and checks the elliptic and superelliptic counts from the respective cuts.
- [The genus link](upstream/KummerGenus.lean) uses regular differentials on the function-field model to give the normalized superelliptic bound from the manuscript's genus hypothesis.

The exact status of the manuscript's geometric and analytic dependencies is
recorded in [VERIFICATION.md](VERIFICATION.md).
