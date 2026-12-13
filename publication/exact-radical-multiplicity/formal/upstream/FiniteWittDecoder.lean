import FiniteWittNetwork
import FiniteDecoderCheck

/-! The common-list network supplies the split discrepancy used by the
finite decoder at all sufficiently large certificate primes. -/

namespace RadicalMultiplicity

open OAI.NumberTheory.ABC.Decoder OAI.NumberTheory.ABC.Transport
open OAI.NumberTheory.ABC.Cost Filter
open OAI.NumberTheory.Transcendence.MatrixApprox

/-- The matrices used by the decoder are the products of the two legs.
Their prime-power congruences hold for these products. -/
theorem FiniteWittNetwork.composite_congruence {I J : Type} {s : ℕ} [NeZero s]
    {P : PacketSys (G s ℤ)} {Q : I → ℕ} {y : Option I → J → ℤ}
    {L U hVia eVia eLeg : ℝ} {hLeg : Option I → ℝ}
    (N : FiniteWittNetwork P Q y L U hVia eVia eLeg hLeg) (i : I) (j : J) :
    red (Q i) (N.leg (some i) j * N.via) = red (Q i) (N.leg none j * N.via) := by
  rw [red_mul, red_mul, N.congruence i j]

/-- The target product has nonzero determinant and the full row-height
charge, by composition of the certified legs. -/
theorem FiniteWittNetwork.composite_good {I J : Type} {s : ℕ} [NeZero s]
    {P : PacketSys (G s ℤ)} {Q : I → ℕ} {y : Option I → J → ℤ}
    {L U hVia eVia eLeg : ℝ} {hLeg : Option I → ℝ}
    (N : FiniteWittNetwork P Q y L U hVia eVia eLeg hLeg) (i : Option I) (j : J) :
    Good P (fun d => (N.minus d).val) (fun d => central s (y i j) * (N.plus d).val)
      (N.leg i j * N.via) (hVia + hLeg i) (eVia + eLeg) :=
  N.goodVia.trans (N.goodLeg i j)

/-- The discrepancy of the total transport has the common-kernel and
label-specific rank bounds required by the decoder. -/
theorem FiniteWittNetwork.eventually_split {I : Type} [Fintype I] {s n : ℕ} [NeZero s]
    {P : PacketSys (G s ℤ)} {Q : I → ℕ} {y : Option I → Fin n → ℤ}
    {L U hVia eVia eLeg lam κ B : ℝ} {hLeg : Option I → ℝ}
    (N : FiniteWittNetwork P Q y L U hVia eVia eLeg hLeg)
    (hv : eVia ≤ Real.exp (-lam * B)) (he : eLeg ≤ Real.exp (-κ * B)) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      HasSplit lam κ B (fun i j =>
        discrepancy ((P p).F ∘ fun d => (N.minus d).val)
          ((P p).F ∘ fun d => central s (y i j) * (N.plus d).val)
          (red p (N.leg i j * N.via))) := by
  classical
  have legs : ∀ᶠ p : ℕ in atTop, ∀ (i : Option I) (j : Fin n) [Fact p.Prime],
      Leaks (P p) (fun d => (N.plus d).val) (fun d => central s (y i j) * (N.plus d).val)
        (N.leg i j) (Real.exp (-κ * B)) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      ((N.goodLeg i j).mono le_rfl he).eventually_leaks
  filter_upwards [((N.goodVia).mono le_rfl hv).eventually_leaks, legs] with p hp₀ hp
  intro _
  simp_rw [red_mul]
  refine finiteTransport_split lam κ B
    (fun d => (P p).F (N.minus d).val) (fun d => (P p).F (N.plus d).val)
    (fun i j d => (P p).F (central s (y i j) * (N.plus d).val))
    (red p N.via) (fun i j => red p (N.leg i j)) ?_ ?_
  · simpa only [Leaks, Fintype.card_prod, Nat.cast_mul, mul_assoc, Function.comp_def] using hp₀
  · intro i j
    simpa only [Leaks, Fintype.card_prod, Nat.cast_mul, mul_assoc, Function.comp_def] using hp i j

#print axioms FiniteWittNetwork.eventually_split
#print axioms FiniteWittNetwork.composite_congruence
#print axioms FiniteWittNetwork.composite_good

end RadicalMultiplicity
