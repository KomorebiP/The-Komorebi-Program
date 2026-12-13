import FiniteAdditionTarget
import FiniteProbes

/-! The fixed target's gain follows from the logarithmic saving and
the size of the actual signed digits. -/

namespace RadicalMultiplicity

open MvPolynomial
open OAI.NumberTheory.Transcendence.PolyAction (Mon)
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

set_option autoImplicit false

theorem finiteAddition_target_gain_margin {C D₀ : ℝ} (hC : 1 ≤ C) (hD : D₀ ≤ C) :
    let ρ : ℝ := (10000*C)⁻¹
    ρ*(C+1) ≤ (1-3*ρ)*D₀-(D₀-1/2+1/50) := by
  intro ρ
  have hC₀ : 0 < C := by linarith
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hc : ρ*C = 1/10000 := by dsimp [ρ]; field_simp
  have hd := mul_le_mul_of_nonneg_left hD hρ
  have hρ₁ : ρ ≤ ρ*C := by
    simpa using mul_le_mul_of_nonneg_left hC hρ
  rw [mul_add, sub_mul]
  linarith only [hc, hd, hρ₁]

/-- A target digit label of the manuscript's size gives the shallow
first-block saving relative to the gain of the second block. -/
theorem finiteAddition_shallow_target_gain {σ : Type} [Finite σ]
    {C k H D₀ : ℝ} (hC : 1 ≤ C) (hk : 1000 ≤ k) (hD : 1 ≤ D₀) (hD' : D₀ ≤ C)
    (hH : 2000*(k*C+1) ≤ H) (z : σ → ℤ) (m₀ : MvPolynomial σ ℤ)
    (hz : ∀ j, |(z j:ℝ)|+1 ≤ 3*Real.exp (H/k))
    (hW : D₀*H ≤ Real.log |(eval z m₀:ℝ)|) :
    let Hₒ := (C+1)*H
    let T := ⌈Hₒ⌉₊
    let ρ : ℝ := (10000*C)⁻¹
    let J := ⌊ρ*(T:ℝ)⌋₊
    let rate (a : Bool) := if a then k*C else k*(D₀-1/2)
    let L := finiteProbeDegree m₀ T J rate
    let gain := eval z m₀ ^ (T-3*J)
    ∀ i j, |(finiteProbeBlock L (finiteProbeMultiplier m₀ T J) z false (J/2) i j:ℝ)| ≤
      Real.exp (Real.log |(gain:ℝ)|-ρ*((T:ℝ)*Hₒ)) := by
  intro Hₒ T ρ J rate L gain
  have hk₀ : 0 < k := by linarith
  have hC₀ : 0 < C := by linarith
  have hc₁ : 1 ≤ k*C+1 := by linarith only [mul_nonneg hk₀.le hC₀.le]
  have hHH : 2 ≤ H := by linarith only [hH,hc₁]
  have hH₁ : 0 ≤ H := by linarith
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρ' : ρ ≤ 1/2 := by
    change (10000*C)⁻¹ ≤ _
    rw [← one_div]
    exact (div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ)<2)).mpr (by linarith)
  have hT' : (2:ℝ) ≤ T := by
    have hc : H ≤ Hₒ := le_mul_of_one_le_left hH₁ (by linarith)
    exact (hHH.trans hc).trans (Nat.le_ceil _)
  have hJ : (J:ℝ) ≤ ρ*T := Nat.floor_le (by positivity)
  have hJT : J+1 ≤ T := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_add, Nat.cast_one]
    have h := mul_le_mul_of_nonneg_right hρ' (Nat.cast_nonneg (α := ℝ) T)
    linarith only [h,hT',hJ]
  have hr : 0 ≤ rate false := by
    change 0 ≤ k*(D₀-1/2)
    exact mul_nonneg hk₀.le (by linarith)
  have hfalse : ((finiteProbeMultiplier m₀ T J false).totalDegree : ℝ) ≤ rate false*T := by
    simp only [finiteProbeMultiplier, totalDegree_one, Nat.cast_zero]
    exact mul_nonneg hr (Nat.cast_nonneg _)
  have hrow := (finiteProbe_row_degrees m₀ hJT rate false hr hfalse).2
  let V := H/k+Real.log 3
  have hv : 0 ≤ V := add_nonneg (div_nonneg hH₁ hk₀.le) (Real.log_nonneg (by norm_num))
  have hze (j : σ) : |(z j:ℝ)|+1 ≤ Real.exp V := by
    dsimp [V]
    rw [Real.exp_add, Real.exp_log (by norm_num : (0:ℝ)<3), mul_comm]
    exact hz j
  have hbound : (rate false+1)*V ≤ H*(D₀-1/2+1/50) := by
    have hrowC : rate false+1 ≤ k*C+1 := by
      change k*(D₀-1/2)+1 ≤ _
      linarith only [mul_le_mul_of_nonneg_left (show D₀-1/2 ≤ C by linarith) hk₀.le]
    have hlog3 : Real.log 3 ≤ 2 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
    have hlog := mul_le_mul_of_nonneg_left hlog3 (show 0 ≤ rate false+1 by linarith)
    have hk' : 1/k ≤ 1/1000 := one_div_le_one_div_of_le (by norm_num) hk
    have hkH := mul_le_mul_of_nonneg_left hk' hH₁
    have he : (rate false+1)*V =
        H*(D₀-1/2) + H*(1/k) + (rate false+1)*Real.log 3 := by
      change (k*(D₀-1/2)+1)*(H/k+Real.log 3) =
        H*(D₀-1/2) + H*(1/k) + (k*(D₀-1/2)+1)*Real.log 3
      field_simp
    rw [he]
    linarith only [hkH,hlog,hrowC,hH,hH₁]
  have hfirst (i : FiniteProbeRow σ L) (j : Mon σ (J/2)) :
      |(finiteProbeBlock L (finiteProbeMultiplier m₀ T J) z false (J/2) i j:ℝ)| ≤
      Real.exp ((T:ℝ)*H*(D₀-1/2+1/50)) := by
    have hn : ‖finiteProbeMultiplier m₀ T J false‖ ≤ Real.exp 0 := by
      simp [finiteProbeMultiplier]
    apply (finiteProbe_entry_bound hv hze hn i j).trans
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right hrow hv
    have h' := mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg (α := ℝ) T)
    linarith only [h,h']
  have hm := mul_le_mul_of_nonneg_right (finiteAddition_target_gain_margin hC hD') hH₁
  have hm' : ρ*Hₒ ≤ ((1-3*ρ)*D₀-(D₀-1/2+1/50))*H := by
    simpa only [Hₒ, mul_assoc] using hm
  exact (finiteProbe_target_gain hρ (mul_nonneg (by linarith only [hD]) hH₁) L z hW hm' hfirst).2

#print axioms finiteAddition_shallow_target_gain

end RadicalMultiplicity
