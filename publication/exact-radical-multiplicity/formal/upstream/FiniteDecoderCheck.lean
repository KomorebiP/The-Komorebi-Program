import OAI.NumberTheory.ABC.Cost.TailCuts
import OAI.NumberTheory.ABC.Cost.TailRectangle
import OAI.NumberTheory.ABC.Transport.Matrix
import RadicalMultiplicity.FiniteWittBounds

/-! Finite transport leakage implies the two decoder rank savings before
the probe and mask wires are inserted. -/

namespace RadicalMultiplicity

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.Transcendence.MatrixApprox
open OAI.NumberTheory.Transcendence.Tensor
open Fintype (card)
open Real (exp log)

variable {I D b V A C F : Type} [Field F] {n : ℕ}
variable [Fintype I] [Fintype D] [Fintype b] [Fintype V] [Fintype A] [Fintype C]

open scoped Kronecker in
omit [Fintype I] in
/-- Composing a common initial transport with the individual legs gives
the common-kernel splitting used in the horizontal rank bound. -/
theorem finiteTransport_split [DecidableEq V] [DecidableEq b]
    (lam κ B : ℝ) (initial mid : D → Matrix V b F)
    (final : I → Fin n → D → Matrix V b F)
    (via : Matrix D D F) (leg : I → Fin n → Matrix D D F)
    (hvia : LowRank (exp (-lam * B) * card (D × b)) (Transport.discrepancy initial mid via))
    (hleg : ∀ i j, LowRank (exp (-κ * B) * card (D × b)) (Transport.discrepancy mid (final i j) (leg i j))) :
    HasSplit lam κ B (fun i j => Transport.discrepancy initial (final i j) (leg i j * via)) := by
  intro j
  let δ := Transport.discrepancy initial mid via
  let left (i : I) := leg i j ⊗ₖ (1 : Matrix V V F)
  refine ⟨fun i => left i * δ,
    fun i => Transport.discrepancy mid (final i j) (leg i j) * (via ⊗ₖ (1 : Matrix b b F)),
    fun i => Transport.discrepancy_mul initial mid (final i j) via (leg i j), ?_, ?_⟩
  · change LowRank _ (vcat left * δ)
    exact hvia.mul_left _
  · exact fun i => (hleg i j).mul_right _

/-- The two flattenings at the finite parameters. Use the product of the
two alphabets on the vertical cut. Its log is still within the budget. -/
theorem finiteDecoder_rank_bounds (β lam B mask : ℝ)
    (m : D → A) (l : D → C) (R : I → Fin n → Matrix D D F)
    (f : A → Matrix V b F) (g : I → Fin n → C → Matrix V b F)
    (hB : 0 ≤ B) (hβ : 0 < β) (hlam : 0 ≤ lam) (hbetaLam : β * lam ≤ 1)
    (hgap : 8 ≤ β * lam * B)
    (hI : (card I : ℝ) ≤ exp (999 * ((n : ℝ) * B)))
    (hA : (card A : ℝ) ≤ exp B) (hC : (card C : ℝ) ≤ exp (mask * B))
    (hsplit : HasSplit lam (10000 / β) B
      (fun i j => Transport.discrepancy (f ∘ m) (g i j ∘ l) (R i j))) :
    LowRank (exp (-(β * lam * ((n : ℝ) * B) / 4)) * (card (D × b) : ℝ) ^ n)
        (hcut (tailTensor β m l R f g)) ∧
      LowRank (exp ((1000 + mask) * ((n : ℝ) * B))) (vcut (tailTensor β m l R f g)) := by
  have hβn : 2 * (β * (n : ℝ) / 2) ≤ β * n := by ring_nf; exact le_rfl
  have hrank := rank_hcut_tail β m l R f g (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam) hB)
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hB) hβn
    (finiteWitt_decoder_label_budget hB hβ hbetaLam hI) hsplit
  refine ⟨hrank.mono ?_, (rank_vcut_tail β m l R f g).mono ?_⟩
  · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (finiteWitt_decoder_pattern_budget hgap))
      (by positivity)
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]
    calc
      _ ≤ exp (999 * ((n : ℝ) * B)) * (exp B ^ n * exp (mask * B) ^ n) := by
        exact mul_le_mul hI (mul_le_mul (pow_le_pow_left₀ (by positivity) hA _)
          (pow_le_pow_left₀ (by positivity) hC _) (by positivity) (by positivity))
          (by positivity) (by positivity)
      _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring

/-- Apply the four-point rectangle estimate before reinserting the probes.
The geometric ratio hypotheses express the required asymmetry of the scene. -/
theorem finiteDecoder_rectangle_bound [Nonempty D] [Nonempty b]
    (β lam B mask : ℝ)
    (m : D → A) (l : D → C) (R : I → Fin n → Matrix D D F)
    (f : A → Matrix V b F) (g : I → Fin n → C → Matrix V b F)
    (hB : 0 ≤ B) (hβ : 0 < β) (hlam : 0 ≤ lam) (hbetaLam : β * lam ≤ 1)
    (hgap : 8 ≤ β * lam * B)
    (hI : (card I : ℝ) ≤ exp (999 * ((n : ℝ) * B)))
    (hA : (card A : ℝ) ≤ exp B) (hC : (card C : ℝ) ≤ exp (mask * B))
    (hsplit : HasSplit lam (10000 / β) B
      (fun i j => Transport.discrepancy (f ∘ m) (g i j ∘ l) (R i j)))
    (P : UpperPrice F) (s : Scene) (ht : 0 ≤ s.t) {w : ℝ} {k : ℕ}
    (hmid : P.HasMid w k) (hw : 2 ≤ w) (hk : Nat.card (TailIdx n I D b V) ≤ k)
    (hgeom : s.t * ((1000 + mask) * ((n : ℝ) * B)) + log 2 ≤ β * lam * ((n : ℝ) * B) / 8) :
    P.Cheap ((Layout.atom s.A (Fin n → b)).prod ((Layout.atom s.L (Fin n → D)).prod
      ((Layout.atom s.M (I × (Fin n → D))).prod (.atom s.T (Fin n → V)))))
      (tailTensor β m l R f g)
      ((n : ℝ) * log (card (D × b)) + (log (card (Fin n → b)) + s.g * log (card (Fin n → V)))
        - β * lam * ((n : ℝ) * B) / 8) := by
  obtain ⟨hh, hv⟩ := finiteDecoder_rank_bounds β lam B mask m l R f g hB hβ hlam hbetaLam hgap hI hA hC hsplit
  have hh' : (hcut (tailTensor β m l R f g)).rank ≤
      exp (-(β * lam * ((n : ℝ) * B) / 4) + (n : ℝ) * log (card (D × b))) := by
    rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by positivity)]
    exact hh
  exact (P.cheap_rectangle s ht hmid hw hk hh' hv).mono (by linarith only [hgeom])

#print axioms finiteDecoder_rank_bounds
#print axioms finiteDecoder_rectangle_bound
#print axioms finiteTransport_split

end RadicalMultiplicity
