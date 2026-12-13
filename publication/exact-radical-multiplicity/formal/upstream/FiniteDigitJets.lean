import FiniteHelperLabel
import FiniteProbeGluing
import OAI.NumberTheory.ABC.Witt.Expand

/-! Digit polynomials for the assembled integer labels, and the
substitution of differences vanishing at those labels. -/

namespace RadicalMultiplicity

open OAI.NumberTheory.ABC.Witt MvPolynomial
open scoped Classical BigOperators

noncomputable section

abbrev FiniteDigitAxis {I : Type} (Digit : I → Type) :=
  Option ((i : I) × Option (Digit i))

variable {I : Type} {Digit : I → Type} [∀ i, Fintype (Digit i)]

/-- The polynomial decoding a units digit and the prescribed higher
digits of an assembled label. All blocks use the same base slot. -/
def finiteDigitCode (order : ∀ i, Digit i → ℕ) (i : I) :
    MvPolynomial (FiniteDigitAxis Digit) ℤ :=
  X (.some ⟨i,none⟩) + ∑ j, X (.some ⟨i,some j⟩) * X none ^ order i j

@[simp] theorem finiteDigitCode_eval (order : ∀ i, Digit i → ℕ)
    (z : FiniteDigitAxis Digit → ℤ) (i : I) :
    eval z (finiteDigitCode order i) =
      z (.some ⟨i,none⟩) + ∑ j, z (.some ⟨i,some j⟩)*z none^order i j := by
  simp [finiteDigitCode]

theorem finiteDigitCode_at_helper (order : ∀ i, Digit i → ℕ)
    (base : ℤ) (unit : I → ℤ) (digit : ∀ i, Digit i → ℤ) (i : I) :
    eval (finiteHelperLabel base unit digit) (finiteDigitCode order i) =
      unit i + ∑ j, digit i j*base^order i j := by
  simp [finiteHelperLabel]

theorem finiteDigitCode_degree (order : ∀ i, Digit i → ℕ) (i : I) {d : ℕ}
    (hd : 1 ≤ d) (hj : ∀ j, order i j+1 ≤ d) :
    (finiteDigitCode order i).totalDegree ≤ d := by
  apply (totalDegree_add _ _).trans (max_le (by simpa using hd) ?_)
  apply totalDegree_finsetSum_le
  intro j _
  apply (totalDegree_mul ..).trans
  rw [totalDegree_X,add_comm]
  exact (Nat.add_le_add_right ((totalDegree_pow ..).trans (by simp)) 1).trans (hj j)

section Jets

variable {K σ J : Type} [Field K] {p s : ℕ} [Fact p.Prime] [NeZero s]

omit [NeZero s] in
/-- The integer decoder commutes with evaluating its Witt lift on
an integer label. -/
theorem finiteDigit_witt_eval (z : σ → ℤ) (f : MvPolynomial σ ℤ) :
    eval (fun j => (z j : W p s K)) (map (Int.castRingHom (W p s K)) f) =
      (eval z f : W p s K) := by
  simpa only [Function.comp_def,Int.coe_castRingHom] using
    (map_eval (Int.castRingHom (W p s K)) z f).symm

def finiteDigitEval (D : J → MvPolynomial σ (W p s K)) : WP J s (WP σ s K) →+* WP σ s K :=
  eval₂Hom (RingHom.id (WP σ s K)) (fun j => (expandW (D j.1)).slot j.2)

/-- Throwing away high increment weights is valid simultaneously
at every label where the Witt differences vanish. -/
theorem finiteDigit_discard_high
    (D : J → MvPolynomial σ (W p s K)) (z : σ → W p s K)
    (hz : ∀ i, eval z (D i) = 0) {r : ℝ}
    {F G : WP J s (WP σ s K)} (hi : High (wt p) r (F-G)) :
    Jet z r (finiteDigitEval D F) (finiteDigitEval D G) := by
  rw [Jet,← map_sub,finiteDigitEval]
  have hh := hi.eval₂Hom (c := (shift z).toRingHom.comp (RingHom.id (WP σ s K)))
    (x := fun j : J×Fin s => shift z ((expandW (D j.1)).slot j.2))
    (v := wt p) (fun _ => Low.any (wt_nonneg _))
    (fun j => by simpa only [one_mul,wt,W.slot_map] using WLow.expandW_shift (hz j.1) j.2)
  rw [show shift z (eval₂Hom (RingHom.id (WP σ s K))
    (fun j : J×Fin s => (expandW (D j.1)).slot j.2) (F-G)) = _ from
      map_eval₂Hom _ _ (shift z).toRingHom (F-G)]
  exact hh

private def finiteDigit_truncate {R : Type} [CommRing R] {ν : Type}
    (w : ν → ℝ) (r : ℝ) (F : MvPolynomial ν R) : MvPolynomial ν R :=
  ∑ a ∈ F.support.filter (fun a => Finsupp.weight w a ≤ r), monomial a (F.coeff a)

private theorem finiteDigit_coeff_truncate {R : Type} [CommRing R] {ν : Type}
    (w : ν → ℝ) (r : ℝ) (F : MvPolynomial ν R) (a : ν →₀ ℕ) :
    (finiteDigit_truncate w r F).coeff a = if Finsupp.weight w a ≤ r then F.coeff a else 0 := by
  by_cases ha : a ∈ F.support <;> by_cases h : Finsupp.weight w a ≤ r <;>
    simp [finiteDigit_truncate,coeff_monomial,Finset.sum_ite_eq',ha,h,
      MvPolynomial.notMem_support_iff.mp]

theorem finiteDigit_factor_truncation {R ν : Type} [CommRing R] (w : ν → ℝ)
    (r : ℝ) (F : MvPolynomial ν R) (a : R)
    (h : ∀ m, Finsupp.weight w m ≤ r → a ∣ F.coeff m) :
    ∃ Q : MvPolynomial ν R, High w r (F-C a*Q) := by
  let support := F.support.filter (fun m => Finsupp.weight w m ≤ r)
  let quotient (m : ↥support) := (h m.1 (Finset.mem_filter.mp m.2).2).choose
  let Q : MvPolynomial ν R := ∑ m : ↥support, monomial m.1 (quotient m)
  have factored : finiteDigit_truncate w r F = C a * Q := by
    dsimp only [finiteDigit_truncate,Q]
    rw [← Finset.sum_attach,Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [C_mul_monomial]
    exact congrArg (monomial m.1) (h m.1 (Finset.mem_filter.mp m.2).2).choose_spec
  refine ⟨Q,?_⟩
  rw [← factored]
  intro m hm
  apply lt_of_not_ge
  intro hlow
  exact mem_support_iff.mp hm (by rw [coeff_sub,finiteDigit_coeff_truncate,ite_eq_left hlow,sub_self])

/-- Given the coefficient divisibilities in the increment polynomial,
construct a single quotient that serves all the labels. -/
theorem finiteDigit_quotient (D : J → MvPolynomial σ (W p s K))
    (r : ℝ) (F : WP J s (WP σ s K)) (a : WP σ s K)
    (h : ∀ m, Finsupp.weight (wt p) m ≤ r → a ∣ F.coeff m) :
    ∃ U : WP σ s K, ∀ z : σ → W p s K, (∀ i, eval z (D i) = 0) →
      Jet z r (finiteDigitEval D F) (a*U) := by
  obtain ⟨Q,high⟩ := finiteDigit_factor_truncation (wt p) r F a h
  refine ⟨finiteDigitEval D Q,fun z hz => ?_⟩
  have hj := finiteDigit_discard_high D z hz high
  rw [map_mul] at hj
  have ha : finiteDigitEval D (C a) = a := eval₂Hom_C ..
  rwa [ha] at hj

/-- Substitution preserving the increment lower weights preserves
the divisibilities through the same jet order. -/
theorem finiteDigit_substitute_coefficients {R μ ν : Type} [CommRing R]
    {w : ν → ℝ} {v : μ → ℝ} {r : ℝ} (a : R) (F : MvPolynomial ν R)
    (x : ν → MvPolynomial μ R) (hx : ∀ i, Low v (w i) (x i))
    (h : ∀ m, Finsupp.weight w m ≤ r → a ∣ F.coeff m) :
    ∀ m, Finsupp.weight v m ≤ r → a ∣ (aeval x F).coeff m := by
  obtain ⟨Q,hQ⟩ := finiteDigit_factor_truncation w r F a h
  intro m hm
  have eq := (hQ.aeval hx).coeff_eq_zero hm
  rw [map_sub,map_mul,aeval_C,MvPolynomial.algebraMap_apply,Algebra.algebraMap_self,
    coeff_sub,coeff_C_mul,sub_eq_zero] at eq
  exact ⟨_,eq⟩

#print axioms finiteDigitCode_at_helper
#print axioms finiteDigitCode_degree
#print axioms finiteDigit_quotient
#print axioms finiteDigit_substitute_coefficients

end Jets
end
end RadicalMultiplicity
