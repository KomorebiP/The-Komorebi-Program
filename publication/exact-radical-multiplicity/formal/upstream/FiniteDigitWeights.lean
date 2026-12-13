import FiniteDigitJets

/-! A quotient of a nonzero weighted polynomial by a nonzero
factor loses at least the weighted degree of that factor. -/

namespace RadicalMultiplicity

open OAI.NumberTheory.ABC.Witt MvPolynomial
open Finsupp (weight)
open scoped Classical

noncomputable section

variable {ν R : Type} [CommRing R]

private def weightPart (w : ν → ℝ) (d : ℝ) (F : MvPolynomial ν R) :=
  ∑ a ∈ F.support.filter (fun m => weight w m = d), monomial a (F.coeff a)

private theorem coeff_weightPart (w : ν → ℝ) (d : ℝ) (F : MvPolynomial ν R) (m : ν →₀ ℕ) :
    (weightPart w d F).coeff m = if weight w m = d then F.coeff m else 0 := by
  by_cases hm : m ∈ F.support <;> by_cases h : weight w m = d <;>
    simp [weightPart,coeff_monomial,Finset.sum_ite_eq',hm,h,MvPolynomial.notMem_support_iff.mp]

private theorem weightPart_homog (w : ν → ℝ) (d : ℝ) (F : MvPolynomial ν R) :
    Homog w d (weightPart w d F) := by
  intro m hm
  by_contra h
  exact mem_support_iff.mp hm (by rw [coeff_weightPart,ite_eq_right h])

private theorem coeff_mul_top (w : ν → ℝ) {a b : ℝ} {F G : MvPolynomial ν R}
    (hF : Deg w a F) (hG : Deg w b G) (m : ν →₀ ℕ) (hm : weight w m = a+b) :
    (F*G).coeff m = (weightPart w a F*weightPart w b G).coeff m := by
  rw [coeff_mul,coeff_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [coeff_weightPart]
  by_cases h₁ : F.coeff j.1 = 0
  · rw [h₁]
    split <;> simp
  by_cases h₂ : G.coeff j.2 = 0
  · rw [h₂]
    split <;> simp
  have h₃ := hF _ (mem_support_iff.mpr h₁)
  have h₄ := hG _ (mem_support_iff.mpr h₂)
  have eq : weight w j.1+weight w j.2 = a+b := by
    rw [← map_add,Finset.mem_antidiagonal.mp hj,hm]
  rw [ite_eq_left (show weight w j.1 = a by linarith only [h₃,h₄,eq]),
    ite_eq_left (show weight w j.2 = b by linarith only [h₃,h₄,eq])]

/-- The quotient has no larger weighted degree than the product,
provided weights are nonnegative and the factor is nonzero. -/
theorem finiteDigit_quotient_degree [IsDomain R] {w : ν → ℝ} {d : ℝ}
    (hw : ∀ i, 0 ≤ w i) {F G : MvPolynomial ν R} (hf : F ≠ 0)
    (hd : Deg w d (F*G)) :
    Deg w d G := by
  by_cases hg : G = 0
  · rw [hg]; exact Deg.zero
  obtain ⟨i,hi,hmaxi⟩ := Finset.exists_max_image F.support (weight w)
    (support_nonempty.mpr hf)
  obtain ⟨j,hj,hmaxj⟩ := Finset.exists_max_image G.support (weight w)
    (support_nonempty.mpr hg)
  let a := weight w i
  let b := weight w j
  have hp : weightPart w a F ≠ 0 := by
    intro h
    apply mem_support_iff.mp hi
    have eq : (weightPart w a F).coeff i = 0 := by
      rw [h]
      rfl
    rwa [coeff_weightPart,ite_eq_left (show weight w i = a from rfl)] at eq
  have hq : weightPart w b G ≠ 0 := by
    intro h
    apply mem_support_iff.mp hj
    have eq : (weightPart w b G).coeff j = 0 := by
      rw [h]
      rfl
    rwa [coeff_weightPart,ite_eq_left (show weight w j = b from rfl)] at eq
  obtain ⟨m,hm⟩ := support_nonempty.mpr (mul_ne_zero hp hq)
  have hwt := ((weightPart_homog w a F).mul (weightPart_homog w b G)) m hm
  have hm' : m ∈ (F*G).support := by
    rw [mem_support_iff,coeff_mul_top w hmaxi hmaxj m hwt]
    exact mem_support_iff.mp hm
  intro v hv
  have hm'' := hd m hm'
  have h₀ : 0 ≤ a := weight_nonneg hw i
  have hv' := hmaxj v hv
  linarith only [h₀,hv',hm'',hwt]

#print axioms finiteDigit_quotient_degree

variable {J σ K L : Type} [Field K] {p s : ℕ} [Fact p.Prime] [NeZero s]

/-- The common quotient can satisfy multiple weighted budgets at once.
The coefficient budgets pay the weight of the retained increment monomial,
and each difference must fit the weight assigned to its slot. -/
theorem finiteDigit_bounded_quotient
    (D : J → MvPolynomial σ (W p s K)) (r : ℝ)
    (F : WP J s (WP σ s K)) (a : WP σ s K) (ha : a ≠ 0)
    (h : ∀ m, weight (wt p) m ≤ r → a ∣ F.coeff m)
    (v : L → σ×Fin s → ℝ) (w : L → J×Fin s → ℝ) (budget : L → ℝ)
    (hv : ∀ l i, 0 ≤ v l i)
    (hc : ∀ l m, weight (wt p) m ≤ r → Deg (v l) (budget l-weight (w l) m) (F.coeff m))
    (hD : ∀ l j, Deg (v l) (w l j) ((expandW (D j.1)).slot j.2)) :
    ∃ U : WP σ s K, (∀ l, Deg (v l) (budget l) U) ∧
      ∀ z : σ → W p s K, (∀ i, eval z (D i) = 0) →
        Jet z r (finiteDigitEval D F) (a*U) := by
  obtain ⟨Q,high⟩ := finiteDigit_factor_truncation (wt p) r F a h
  -- We may keep only the low-weight terms of the witness supplied by truncation.
  let tail := Q.support.filter (fun m => weight (wt p) m ≤ r)
  let Q' : WP J s (WP σ s K) := ∑ m ∈ tail, monomial m (Q.coeff m)
  have coeffQ (m : J×Fin s →₀ ℕ) :
      Q'.coeff m = if weight (wt p) m ≤ r then Q.coeff m else 0 := by
    by_cases hm : m ∈ Q.support <;> by_cases hr : weight (wt p) m ≤ r <;>
      simp [Q',tail,coeff_monomial,Finset.sum_ite_eq',hm,hr,notMem_support_iff.mp]
  have high' : High (wt p) r (F-C a*Q') := by
    intro m hm
    apply lt_of_not_ge
    intro hr
    apply mem_support_iff.mp hm
    simpa only [coeff_sub,coeff_C_mul,coeffQ,ite_eq_left hr] using high.coeff_eq_zero hr
  refine ⟨finiteDigitEval D Q', ?_, ?_⟩
  · intro l
    apply Deg.subst_of_coeff (w := w l) (φ := finiteDigitEval D)
    · intro m hm
      have hr : weight (wt p) m ≤ r := by
        by_contra hn
        exact mem_support_iff.mp hm (by rw [coeffQ,ite_eq_right hn])
      have eq := high'.coeff_eq_zero hr
      rw [coeff_sub,coeff_C_mul,sub_eq_zero] at eq
      rw [finiteDigitEval,eval₂Hom_C,RingHom.id_apply]
      apply finiteDigit_quotient_degree (hv l) ha
      rw [← eq]
      exact hc l m hr
    · intro j
      rw [finiteDigitEval,eval₂Hom_X']
      exact hD l j
  · intro z hz
    have hj := finiteDigit_discard_high D z hz high'
    rw [map_mul] at hj
    simpa only [show finiteDigitEval D (C a) = a from eval₂Hom_C ..] using hj

#print axioms finiteDigit_bounded_quotient

end
end RadicalMultiplicity
