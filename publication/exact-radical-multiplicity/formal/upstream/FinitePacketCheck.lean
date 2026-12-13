import OAI.NumberTheory.ABC.Transport.BoxSpec
import RadicalMultiplicity.FiniteWittScales

/-! The upstream transport box size at a packet degree linear in height. -/

namespace RadicalMultiplicity

open OAI.NumberTheory.ABC.Decoder OAI.NumberTheory.ABC.Transport

theorem upstream_box_exp_le_card {s : ℕ} (r : Root s) {L : ℝ} (hL : 0 ≤ L) :
    Real.exp L ≤ (Fintype.card (Box s L) : ℝ) := by
  classical
  have hsurj : Function.Surjective (fun b : Box s L => b.coord r) := by
    intro j
    let z (t : Root s) : Fin (boxWidth L t) := ⟨0, Nat.ceil_pos.mpr (Real.exp_pos _)⟩
    refine ⟨⟨Function.update z r j⟩, ?_⟩
    change Function.update z r j r = j
    exact Function.update_self r j z
  have hcard : (boxWidth L r : ℝ) ≤ (Fintype.card (Box s L) : ℝ) := by
    exact_mod_cast (show boxWidth L r ≤ Fintype.card (Box s L) by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective _ hsurj)
  have hstep : (1 : ℝ) ≤ r.step := by
    exact_mod_cast (show 1 ≤ r.step from Nat.sub_pos_of_lt r.lt)
  refine (Real.exp_le_exp.mpr ?_).trans ((Nat.le_ceil _).trans hcard)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hstep hL

/-- At a box scale linear in height, the upstream `card_box` conclusion
fails for packet degrees bounded by `2 * R * H` once `c² H > 4R`. -/
theorem upstream_box_exceeds_finite_packets {s q : ℕ} (r : Root s) {L R H c : ℝ}
    (hH : 0 < H) (hc : 0 < c) (hL : c * H ≤ L) (hroom : 4 * R < c ^ 2 * H)
    (hq : (q : ℝ) ≤ 2 * R * H) : q < Fintype.card (Box s L) := by
  have hL₀ : 0 ≤ L := (mul_nonneg hc.le hH.le).trans hL
  have hexp := Real.pow_div_factorial_le_exp (c * H) (mul_nonneg hc.le hH.le) 2
  norm_num [Nat.factorial] at hexp
  have hquad : 2 * R * H < (c * H) ^ 2 / 2 := by
    have h := mul_lt_mul_of_pos_right hroom hH
    nlinarith only [h]
  exact_mod_cast hq.trans_lt (hquad.trans_le (hexp.trans ((Real.exp_le_exp.mpr hL).trans
    (upstream_box_exp_le_card r hL₀))))

/-- At the preprint's skeleton scale, the finite height cutoff already
makes the box larger than the entire finite packet degree. -/
theorem upstream_skeleton_box_exceeds_finite_packets {s q X : ℕ} (r : Root s)
    (hX : 20000 ≤ X) {H R L : ℝ} (hH : (2 : ℝ) ^ (X ^ 2) < H)
    (hR : R ≤ (X : ℝ)) (hL : Real.exp (-388 * (X : ℝ)) * H ≤ L)
    (hq : (q : ℝ) ≤ 2 * R * H) : q < Fintype.card (Box s L) := by
  let c := Real.exp (-388 * (X : ℝ))
  have hc : 0 < c := Real.exp_pos _
  have hheight := finiteWitt_height_room hX hH
  refine upstream_box_exceeds_finite_packets r ((Real.exp_pos _).trans hheight) hc hL ?_ hq
  calc
    4 * R ≤ 9224 * (X : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) X]
    _ ≤ Real.exp (9224 * (X : ℝ)) := Real.add_one_le_exp _
    _ = c ^ 2 * Real.exp (10000 * (X : ℝ)) := by
      dsimp only [c]
      rw [pow_two, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    _ < _ := mul_lt_mul_of_pos_left hheight (sq_pos_of_pos hc)

#print axioms upstream_box_exp_le_card
#print axioms upstream_box_exceeds_finite_packets
#print axioms upstream_skeleton_box_exceeds_finite_packets

end RadicalMultiplicity
