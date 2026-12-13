import FiniteAuxiliaryGrid

namespace RadicalMultiplicity

open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Count.Tilt
open Finsupp (weight)
open scoped BigOperators Classical

noncomputable section

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s p : ℕ}

/-- The simultaneous count on the actual Witt weight and energy
functions. The choice of the common energy level can depend on the
characteristic, while the two real inequalities are uniform. -/
theorem finiteAuxiliary_witt_grid [Nonempty σ] (hp : 0 < p) (hs : 2 ≤ s)
    {D cap : ℕ} (hD : 0 < D) (hcap : D ≤ cap) {τ γ : ℝ} (hτ : 0 < τ)
    (rounding : (s:ℝ)*(p:ℝ)^(s-1) ≤ τ*D/(8*Fintype.card σ))
    (spread : 6*(Fintype.card σ:ℝ) < γ*(τ*auxiliaryHarmonic s/(8*Fintype.card σ))^2) :
    ∃ L : ℝ, let S := auxiliaryGrid p σ s cap L
      0 < S.card ∧
      ((S.filter fun x => ¬ auxiliaryTypical (finiteAuxiliary_variable_weight p) (D:ℝ)
        (τ*D/(8*Fintype.card σ)) x).card:ℝ) < γ*S.card := by
  let r : ℝ := (D:ℝ)/auxiliaryHarmonic s
  let δ : ℝ := τ*D/(8*Fintype.card σ)
  have hH : 0 < auxiliaryHarmonic s :=
    (Real.log_pos (by exact_mod_cast hs : (1:ℝ) < s)).trans_le (finiteAuxiliary_log_le_harmonic hs)
  have hm : (0:ℝ) < Fintype.card σ := Nat.cast_pos.mpr Fintype.card_pos
  have hr : 0 < r := div_pos (by exact_mod_cast hD) hH
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hrD : r*auxiliaryHarmonic s = D := div_mul_cancel₀ _ hH.ne'
  have hb' (i : σ) :
      (D:ℝ)-(s:ℝ)*(p:ℝ)^(s-1) ≤
        center (auxiliaryPositive σ s) (energy p) (finiteAuxiliary_variable_weight p i) r ∧
      center (auxiliaryPositive σ s) (energy p) (finiteAuxiliary_variable_weight p i) r ≤ D :=
    hrD ▸ auxCenter_window i hp hr
  have hN : (auxiliaryBox σ s cap).support ⊆ auxiliaryPositive σ s := by
    intro j hj
    have hne := Finsupp.mem_support_iff.mp hj
    by_cases h : j.2.val = 0
    · simp [auxiliaryBox_apply,h] at hne
    · exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,Nat.pos_of_ne_zero h⟩⟩
  have henergy (j : σ×Fin s) (hj : j ∈ auxiliaryPositive σ s) :
      0 < energy p j := by
    have hj' := (Finset.mem_filter.mp (Finset.mem_product.mp hj).2).2
    unfold energy wt
    positivity
  have wnn (i : σ) (j : σ×Fin s) : 0 ≤ finiteAuxiliary_variable_weight p i j := by
    unfold finiteAuxiliary_variable_weight wt
    split <;> positivity
  have room (i : σ) (j : σ×Fin s) (hj : j ∈ auxiliaryPositive σ s)
      (hw : 0 < finiteAuxiliary_variable_weight p i j) :
      center (auxiliaryPositive σ s) (energy p) (finiteAuxiliary_variable_weight p i) r ≤
        ((auxiliaryBox σ s cap j:ℕ):ℝ)*finiteAuxiliary_variable_weight p i j := by
    have hj' := (Finset.mem_filter.mp (Finset.mem_product.mp hj).2).2
    have hw' : (1:ℝ) ≤ finiteAuxiliary_variable_weight p i j := by
      by_cases heq : j.1 = i
      · simpa only [finiteAuxiliary_variable_weight,ite_eq_left heq,wt] using
          (one_le_pow₀ (Nat.one_le_cast (α := ℝ).mpr hp) : 1 ≤ (p:ℝ)^j.2.val)
      · rw [finiteAuxiliary_variable_weight,ite_eq_right heq] at hw
        exact (lt_irrefl _ hw).elim
    rw [auxiliaryBox_apply, ite_eq_right hj'.ne']
    exact (hb' i).2.trans ((Nat.cast_le.mpr hcap).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) hw'))
  have bias (i : σ) :
      |center (auxiliaryPositive σ s) (energy p) (finiteAuxiliary_variable_weight p i) r-D| ≤ δ := by
    exact abs_le.mpr ⟨by linarith only [(hb' i).1,rounding], by linarith only [(hb' i).2,hδ]⟩
  have hδr : δ = r*(τ*auxiliaryHarmonic s/(8*Fintype.card σ)) := by
    dsimp [δ,r]
    field_simp
  have sep : (Fintype.card σ:ℝ)*(6*r^2) < γ*δ^2 := by
    rw [hδr,mul_pow]
    linarith only [mul_lt_mul_of_pos_right spread (pow_pos hr 2)]
  have result := @finiteAuxiliary_concentrate (σ×Fin s) σ _ (Classical.decEq _)
    (auxiliaryBox σ s cap) (auxiliaryPositive σ s) (energy p) (finiteAuxiliary_variable_weight p)
    r D δ γ (6*r^2) hN hr henergy wnn hδ room bias (fun i => auxVariance_bound i hp hr) sep
  obtain ⟨L, hL, hbad⟩ := result
  refine ⟨L, ?_, ?_⟩
  · exact hL
  · exact hbad

#print axioms finiteAuxiliary_witt_grid

end
end RadicalMultiplicity
