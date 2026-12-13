import FiniteAdditionCutoffResidue
import FourPairNumerics
import RadicalMultiplicity.PrimeCore

/-! The unconditional four-pair bound at the manuscript's numerical parameters. -/

namespace RadicalMultiplicity

private theorem fourPair_exceptionalEquation_at_seed {v : ℕ} (hv : 401 ≤ v) :
    ExceptionalEquation 4 (tower 6 (v+5)) := by
  let s := fourPairWittLength v
  let A := fourPairAuxiliaryDegree v
  let Z := fourPairParameterCap v
  let B : ℕ := 2^(Z^6)
  let K : ℕ := 2^(2*B^4)
  let X := K^6*B
  let H : ℕ := 2^(2*X^2)
  let D := eliminationStep^[8*(s-1)] (9*A)
  obtain ⟨hs,hlog,hA₁,hZ,hsZ,hAZ,hNZ,hbound⟩ := fourPair_calibration hv
  let _ : NeZero s := ⟨((show 0 < (10:ℕ)^6 by decide).trans_le hs).ne'⟩
  have hcut := finiteAddition_high_cut (A := A) (s := s) (Z := Z) hs hlog le_rfl hA₁ hZ hsZ hAZ hNZ
  have hjump : OAI.NumberTheory.ABC.Zero.jump = eliminationStep := by
    funext a
    unfold OAI.NumberTheory.ABC.Zero.jump eliminationStep
    ac_rfl
  rw [hjump] at hcut
  have hZ' : 1000 ≤ Z := (by decide : 1000 ≤ (10:ℕ)^6).trans hZ
  have hA₀ : 0 < A := (by decide : 0 < (1000:ℕ)).trans_le hA₁
  have hdeg : 16*D ≤ 2^(4*H+2) := four_elimination_degree_fits_height hZ' hA₀ hAZ hsZ
  have hcap : 16*D + (2^(2*H)+1)^2 < 2^(8*H) := cutoff_degree_budget (by positivity) hdeg
  have hcompare : 2^(8*H) < tower 6 (v+5) :=
    finite_threshold_below_tower Z (v+2) (by omega) hbound
  exact exceptionalEquation_of_highCut hcut (hcap.trans hcompare)

/-- A rational exceptional equation at the actual published cutoff. -/
theorem fourPair_exceptionalEquation_407 : ExceptionalEquation 4 (tower 6 407) :=
  fourPair_exceptionalEquation_at_seed (v := 402) (by decide)

/-- Exact radical multiplicity, partial support, and the extra-prime
budget in the four-pair theorem. -/
theorem fourPair_T6_407 :
    (∀ R : ℕ, {t : Addition | t.rad = R}.encard < tower 6 407) ∧
      (∀ budget : ℕ, 0 < budget → {t : Addition | Covers budget 4 5 t}.encard < tower 6 407) ∧
      (∀ budget : ℕ, 0 < budget → {t : Addition | FitsPrimeBudget budget t}.encard < tower 6 407) :=
  ⟨fun _ => exact_radical_encard _ fourPair_exceptionalEquation_407,
    fun _ hb => partial_support_encard fourPair_exceptionalEquation_407 (by decide) hb (by decide) (by decide),
    fun _ hb => primeBudget_encard hb fourPair_exceptionalEquation_407⟩

#print axioms fourPair_exceptionalEquation_407
#print axioms fourPair_T6_407

end RadicalMultiplicity
