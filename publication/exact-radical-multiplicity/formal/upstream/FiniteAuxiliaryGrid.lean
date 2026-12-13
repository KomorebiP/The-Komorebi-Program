import FiniteAuxiliary
import OAI.NumberTheory.ABC.Count.Tilt
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Harmonic.Bounds

/-! Joint concentration of the positive-slot degrees by finite tilted
summation. The energy level is selected by the proof. -/

namespace RadicalMultiplicity

open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count.Tilt
open Finsupp (weight)
open scoped BigOperators Classical

noncomputable section

/-- All degree statistics lie in the specified window. -/
def auxiliaryTypical {ι κ : Type} (w : κ → ι → ℝ) (D δ : ℝ) (x : ι →₀ ℕ) : Prop :=
  ∀ j, |weight (w j) x-D| ≤ 2*δ

/-- Select an unweighted energy sublevel with the desired fraction of
atypical points. The simultaneously controlled statistics use the
same box and the same tilt. -/
theorem finiteAuxiliary_concentrate {ι κ : Type} [Fintype κ] [DecidableEq ι]
    {N : ι →₀ ℕ} {slots : Finset ι} {en : ι → ℝ} {w : κ → ι → ℝ}
    {r D δ γ V : ℝ}
    (hN : N.support ⊆ slots) (hr : 0 < r) (he : ∀ i ∈ slots, 0 < en i)
    (hw : ∀ j i, 0 ≤ w j i) (hδ : 0 < δ)
    (boxLarge : ∀ j i, i ∈ slots → 0 < w j i → center slots en (w j) r ≤ N i*w j i)
    (bias : ∀ j, |center slots en (w j) r-D| ≤ δ)
    (var : ∀ j, varianceProxy slots en (w j) r ≤ V)
    (separation : (Fintype.card κ:ℝ)*V < γ*δ^2) :
    ∃ L : ℝ, let S := (Finset.Iic N).filter fun x => weight en x ≤ L
      0 < S.card ∧
      ((S.filter fun x => ¬ auxiliaryTypical w D δ x).card:ℝ) < γ*S.card := by
  classical
  let mass' := mass en r
  let dev (j : κ) (x : ι →₀ ℕ) := weight (w j) x-center slots en (w j) r
  let bad (x : ι →₀ ℕ) := if auxiliaryTypical w D δ x then 0 else δ^2
  let S₀ := Finset.Iic N
  have hmass (x : ι →₀ ℕ) : 0 < mass' x := Real.exp_pos _
  have oneVar (j : κ) :
      (∑ x ∈ S₀, mass' x * (dev j x ^ 2-V)) ≤ 0 := by
    have v := variance hN hr he (hw j) (boxLarge j)
    exact (Finset.sum_le_sum (fun x _ =>
      mul_le_mul_of_nonneg_left (sub_le_sub_left (var j) _) (hmass x).le)).trans v
  have combined : (∑ x ∈ S₀, mass' x * ((∑ j, dev j x^2)-(Fintype.card κ:ℝ)*V)) ≤ 0 := by
    have eq (x : ι →₀ ℕ) : (∑ j : κ, (dev j x^2-V)) =
        (∑ j, dev j x^2)-(Fintype.card κ:ℝ)*V := by
      simp [Finset.sum_sub_distrib]
    simp_rw [← eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_nonpos (fun j _ => oneVar j)
  have bad_le (x : ι →₀ ℕ) : bad x ≤ ∑ j, dev j x^2 := by
    by_cases h : auxiliaryTypical w D δ x
    · simpa only [bad, ite_eq_left h] using Finset.sum_nonneg (fun j _ => sq_nonneg (dev j x))
    · have hex : ∃ j, 2*δ < |weight (w j) x-D| := by
        simpa only [auxiliaryTypical, not_forall, not_le] using h
      obtain ⟨j,hj⟩ := hex
      have hdev : δ < |dev j x| := by
        have hsum : |weight (w j) x-D| ≤ |dev j x|+|center slots en (w j) r-D| := by
          simpa only [dev, sub_add_sub_cancel] using
            (abs_add_le (weight (w j) x-center slots en (w j) r)
              (center slots en (w j) r-D))
        linarith only [hsum,hj,bias j]
      dsimp only [bad]
      rw [ite_eq_right h]
      exact ((pow_le_pow_left₀ hδ.le hdev.le 2).trans_eq (sq_abs _)).trans
        (Finset.single_le_sum (fun k _ => sq_nonneg (dev k x)) (Finset.mem_univ j))
  have hmassGain : 0 < ∑ x ∈ S₀, mass' x*(γ*δ^2-(Fintype.card κ:ℝ)*V) := by
    apply Finset.sum_pos (fun x _ => mul_pos (hmass x) (sub_pos.mpr separation))
    exact ⟨0, Finset.mem_Iic.mpr bot_le⟩
  have bound :
      0 < ∑ x ∈ S₀, mass' x*(γ*δ^2-bad x) := by
    refine (sub_pos.mpr (combined.trans_lt hmassGain)).trans_le ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have hh := mul_le_mul_of_nonneg_left (bad_le x) (hmass x).le
    linarith only [hh]
  obtain ⟨L,hL⟩ := sublevel hr bound
  let S := S₀.filter fun x => weight en x ≤ L
  change 0 < ∑ x ∈ S, (γ*δ^2-bad x) at hL
  have hS : 0 < S.card := Finset.card_pos.mpr (by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro h
    simp [h] at hL)
  have hSum : ∑ x ∈ S, bad x = ((S.filter fun x => ¬ auxiliaryTypical w D δ x).card:ℝ)*δ^2 := calc
    _ = ∑ x ∈ S, if ¬ auxiliaryTypical w D δ x then δ^2 else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : auxiliaryTypical w D δ x <;> simp [bad,hx]
    _ = ∑ _x ∈ S.filter (fun x => ¬ auxiliaryTypical w D δ x), δ^2 :=
      (Finset.sum_filter ..).symm
    _ = _ := by simp
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hSum] at hL
  refine ⟨L,hS,?_⟩
  exact lt_of_mul_lt_mul_right (by linarith only [hL]) (pow_nonneg hδ.le 2)

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s p : ℕ}

def auxiliaryPositive (σ : Type) [Fintype σ] (s : ℕ) : Finset (σ×Fin s) :=
  Finset.univ ×ˢ (Finset.univ.filter fun j : Fin s => 0 < j.val)

def auxiliaryHarmonic (s : ℕ) : ℝ :=
  ∑ j ∈ (Finset.univ.filter fun j : Fin s => 0 < j.val), (j.val:ℝ)⁻¹

theorem finiteAuxiliary_log_le_harmonic (hs : 2 ≤ s) : Real.log s ≤ auxiliaryHarmonic s := by
  have h := log_add_one_le_harmonic (s-1)
  have eq : Finset.Icc 1 (s-1) = Finset.Ioo 0 s := by
    ext j
    rw [Finset.mem_Icc,Finset.mem_Ioo]
    omega
  rw [harmonic_eq_sum_Icc, Nat.sub_add_cancel (by omega), eq] at h
  push_cast at h
  refine h.trans_eq ?_
  unfold auxiliaryHarmonic
  refine Finset.sum_bij' (fun j _ => (⟨j,(Finset.mem_Ioo.mp ‹j ∈ _›).2⟩ : Fin s))
    (fun j _ => j.val) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_Ioo.mp hj).1⟩
  · intro j hj
    exact Finset.mem_Ioo.mpr ⟨(Finset.mem_filter.mp hj).2,j.isLt⟩
  · intros
    rfl
  · intros
    rfl
  · intros
    rfl

private theorem auxiliaryHarmonic_squares (s : ℕ) :
    ∑ j ∈ (Finset.univ.filter fun j : Fin s => 0 < j.val), ((j.val:ℝ)^2)⁻¹ ≤ 2 := by
  have eq :
      ∑ j ∈ (Finset.univ.filter fun j : Fin s => 0 < j.val), ((j.val:ℝ)^2)⁻¹ =
        ∑ j ∈ Finset.Ioo 0 s, ((j:ℝ)^2)⁻¹ := by
    refine Finset.sum_bij' (fun j _ => j.val) (fun j hj => ⟨j,(Finset.mem_Ioo.mp hj).2⟩) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_Ioo.mpr ⟨(Finset.mem_filter.mp hj).2,j.isLt⟩
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_Ioo.mp hj).1⟩
    all_goals intros; rfl
  rw [eq]
  simpa using (sum_Ioo_inv_sq_le (α := ℝ) 0 s)

private theorem auxCenter_formula (i : σ) (r : ℝ) :
    center (auxiliaryPositive σ s) (energy p) (finiteAuxiliary_variable_weight p i) r =
      ∑ j ∈ (Finset.univ.filter fun j : Fin s => 0 < j.val),
        μ r ((j.val:ℝ)*(p:ℝ)^j.val)*(p:ℝ)^j.val := by
  classical
  simp only [center,auxiliaryPositive,Finset.sum_product]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [finiteAuxiliary_variable_weight,energy,wt]
  · intro k _ hk
    simp [finiteAuxiliary_variable_weight,hk]
  · simp

theorem auxCenter_window (i : σ) (hp : 0 < p) {r : ℝ} (hr : 0 < r) :
    r*auxiliaryHarmonic s-(s:ℝ)*(p:ℝ)^(s-1) ≤
      center (auxiliaryPositive σ s) (energy p) (finiteAuxiliary_variable_weight p i) r ∧
    center (auxiliaryPositive σ s) (energy p) (finiteAuxiliary_variable_weight p i) r ≤
      r*auxiliaryHarmonic s := by
  rw [auxCenter_formula,auxiliaryHarmonic,Finset.mul_sum]
  let S := Finset.univ.filter fun j : Fin s => 0 < j.val
  have factor (j : Fin s) (hj : j ∈ S) :
      r*(j.val:ℝ)⁻¹ = r/((j.val:ℝ)*(p:ℝ)^j.val)*(p:ℝ)^j.val := by
    rw [← div_div, div_mul_cancel₀ _ (by positivity)]
    rfl
  constructor
  · have h (j : Fin s) (hj : j ∈ S) :
        r*(j.val:ℝ)⁻¹ ≤ μ r ((j.val:ℝ)*(p:ℝ)^j.val)*(p:ℝ)^j.val+(p:ℝ)^(s-1) := by
      have hj' : 0 < (j.val:ℝ) := Nat.cast_pos.mpr (Finset.mem_filter.mp hj).2
      rw [factor j hj]
      have hh := mul_le_mul_of_nonneg_right (le_μ hr (show 0 < (j.val:ℝ)*(p:ℝ)^j.val by positivity))
        (show 0 ≤ (p:ℝ)^j.val by positivity)
      rw [add_mul,one_mul] at hh
      have hindex : j.val ≤ s-1 := by have := j.isLt; omega
      exact hh.trans (add_le_add_right (pow_le_pow_right₀ (Nat.one_le_cast.mpr hp) hindex) _)
    have hsum := Finset.sum_le_sum fun j hj => h j hj
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at hsum
    have hc : (S.card:ℝ) ≤ s := by exact_mod_cast
      (Finset.card_le_univ S).trans_eq (Fintype.card_fin _)
    linarith only [hsum,mul_le_mul_of_nonneg_right hc (show 0 ≤ (p:ℝ)^(s-1) by positivity)]
  · apply Finset.sum_le_sum
    intro j hj
    have hj' : 0 < (j.val:ℝ) := Nat.cast_pos.mpr (Finset.mem_filter.mp hj).2
    rw [factor j hj]
    exact mul_le_mul_of_nonneg_right (μ_le hr (by positivity)) (by positivity)

theorem auxVariance_bound (i : σ) (hp : 0 < p) {r : ℝ} (hr : 0 < r) :
    varianceProxy (auxiliaryPositive σ s) (energy p) (finiteAuxiliary_variable_weight p i) r ≤ 6*r^2 := by
  classical
  have he :
      varianceProxy (auxiliaryPositive σ s) (energy p) (finiteAuxiliary_variable_weight p i) r =
        ∑ j ∈ (Finset.univ.filter fun j : Fin s => 0 < j.val),
          μ r ((j.val:ℝ)*(p:ℝ)^j.val)*(μ r ((j.val:ℝ)*(p:ℝ)^j.val)+1)*((p:ℝ)^j.val)^2 := by
    simp only [varianceProxy,auxiliaryPositive,Finset.sum_product]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single i]
    · simp [finiteAuxiliary_variable_weight,energy,wt]
    · intro k _ hk
      simp [finiteAuxiliary_variable_weight,hk]
    · simp
  rw [he, show 6*r^2 = (3*r^2)*2 by ring]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (auxiliaryHarmonic_squares s) (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' : 0 < (j.val:ℝ) := Nat.cast_pos.mpr (Finset.mem_filter.mp hj).2
  have hp' : 0 < (p:ℝ)^j.val := by positivity
  refine (mul_le_mul_of_nonneg_right (μ_var_le hr (mul_pos hj' hp')) (by positivity)).trans_eq ?_
  rw [mul_assoc, ← mul_pow, ← div_div, div_mul_cancel₀ _ hp'.ne', div_pow, div_eq_mul_inv]
  ring

/-- A common finite box, with the base slots set to zero. -/
def auxiliaryBox (σ : Type) [Fintype σ] (s cap : ℕ) : σ×Fin s →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => if j.2.val = 0 then 0 else cap

omit [DecidableEq σ] in
@[simp] theorem auxiliaryBox_apply (cap : ℕ) (j : σ×Fin s) :
    auxiliaryBox σ s cap j = if j.2.val = 0 then 0 else cap := rfl

def auxiliaryGrid (p : ℕ) (σ : Type) [Fintype σ] (s cap : ℕ) (L : ℝ) :
    Finset (σ×Fin s →₀ ℕ) :=
  letI : DecidableEq (σ×Fin s) := Classical.decEq _
  (Finset.Iic (auxiliaryBox σ s cap)).filter fun x => weight (energy p) x ≤ L

theorem mem_auxiliaryGrid_iff {cap : ℕ} {L : ℝ} {a : σ×Fin s →₀ ℕ} :
    a ∈ auxiliaryGrid p σ s cap L ↔ a ≤ auxiliaryBox σ s cap ∧ weight (energy p) a ≤ L := by
  letI : DecidableEq (σ×Fin s) := Classical.decEq _
  simp only [auxiliaryGrid,Finset.mem_filter,Finset.mem_Iic]



#print axioms finiteAuxiliary_concentrate
#print axioms finiteAuxiliary_log_le_harmonic
#print axioms auxCenter_window
#print axioms auxVariance_bound

end
end RadicalMultiplicity
