import RadicalMultiplicity.Pullback
import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Localization.Integral

/-! Homogeneous lifts of projective covers and surjectivity on their affine cones. -/

namespace RadicalMultiplicity

open scoped BigOperators

set_option autoImplicit false

/-- The affine coordinate of a projective pair, with `none` for infinity. -/
def projectiveCoordinate {K : Type*} [Field K] [DecidableEq K] (x : Fin 2 → K) : Option K :=
  if x 1 = 0 then none else some (x 0 / x 1)

theorem first_ne_zero_of_second_eq_zero {K : Type*} [Field K] {x : Fin 2 → K}
    (hx : x ≠ 0) (h : x 1 = 0) : x 0 ≠ 0 := by
  intro h₀
  apply hx
  funext i
  fin_cases i <;> assumption

theorem projectiveCoordinate_scale {K : Type*} [Field K] [DecidableEq K]
    (x : Fin 2 → K) {c : K} (hc : c ≠ 0) :
    projectiveCoordinate (fun i => c * x i) = projectiveCoordinate x := by
  simp [projectiveCoordinate, hc, mul_div_mul_left]

/-- The value of a homogenization at the canonical point at infinity. -/
theorem eval_homogenize_infinity {K : Type*} [CommSemiring K] (p : Polynomial K) (n : ℕ) :
    (p.homogenize n).eval ![1, 0] = p.coeff n := by
  classical
  unfold Polynomial.homogenize
  rw [MvPolynomial.eval_sum, Finset.sum_eq_single (n, 0)]
  · simp [MvPolynomial.eval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two]
  · rintro ⟨a, b⟩ hab hne
    have hb : b ≠ 0 := by
      intro hb
      subst b
      have ha : a = n := by simpa using Finset.mem_antidiagonal.mp hab
      exact hne (by simp [ha])
    simp [MvPolynomial.eval_monomial, Finsupp.prod_fintype, Fin.prod_univ_two, zero_pow hb]
  · simp

/-- Two nonzero pairs in the same projective chart differ by a scalar. -/
theorem exists_scale_of_projectiveCoordinate_eq {K : Type*} [Field K] [DecidableEq K]
    {x y : Fin 2 → K} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : projectiveCoordinate x = projectiveCoordinate y) :
    ∃ a : K, a ≠ 0 ∧ ∀ i, a * x i = y i := by
  by_cases hx₁ : x 1 = 0
  · have hy₁ : y 1 = 0 := by
      by_contra h'
      simp [projectiveCoordinate, hx₁, h'] at h
    have hx₀ := first_ne_zero_of_second_eq_zero hx hx₁
    have hy₀ := first_ne_zero_of_second_eq_zero hy hy₁
    refine ⟨y 0 / x 0, div_ne_zero hy₀ hx₀, ?_⟩
    intro i
    fin_cases i
    · exact div_mul_cancel₀ _ hx₀
    · change y 0 / x 0 * x 1 = y 1
      rw [hx₁, hy₁, mul_zero]
  · have hy₁ : y 1 ≠ 0 := by
      intro h'
      simp [projectiveCoordinate, hx₁, h'] at h
    have he : x 0 / x 1 = y 0 / y 1 := by
      simpa [projectiveCoordinate, hx₁, hy₁] using h
    refine ⟨y 1 / x 1, div_ne_zero hy₁ hx₁, ?_⟩
    intro i
    fin_cases i
    · change y 1 / x 1 * x 0 = y 0
      calc
        _ = x 0 / x 1 * y 1 := by simp only [div_eq_mul_inv]; ac_rfl
        _ = _ := by rw [he, div_mul_cancel₀ _ hy₁]
    · exact div_mul_cancel₀ _ hx₁

/-- Evaluating a homogeneous polynomial after scaling its inputs. -/
theorem eval_homogeneous_scale {σ K : Type*} [CommSemiring K] {n : ℕ}
    {p : MvPolynomial σ K} (hp : p.IsHomogeneous n) (x : σ → K) (a : K) :
    p.eval (fun i => a * x i) = a ^ n * p.eval x := by
  classical
  nth_rw 1 2 [p.as_sum]
  simp only [MvPolynomial.eval_sum, MvPolynomial.eval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg := hp.degree_eq_sum_deg_support hm
  unfold Finsupp.prod
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← Finsupp.degree_apply, hdeg]
  ac_rfl

/-- A positive-degree homogeneous lift of a surjection of projective lines
is surjective on pairs over an algebraically closed field. -/
theorem homogeneousPair_surjective {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K]
    {n : ℕ} (hn : 0 < n) (p : Fin 2 → MvPolynomial (Fin 2) K)
    (hp : ∀ i, (p i).IsHomogeneous n)
    (f : Option K → Option K) (hsurj : Function.Surjective f)
    (hlift : ∀ x : Fin 2 → K, x ≠ 0 →
      (fun i => (p i).eval x) ≠ 0 ∧
        projectiveCoordinate (fun i => (p i).eval x) = f (projectiveCoordinate x)) :
    Function.Surjective fun x : Fin 2 → K => fun i => (p i).eval x := by
  intro y
  by_cases hy : y = 0
  · refine ⟨0, funext fun i => ?_⟩
    have h := eval_homogeneous_scale (hp i) 0 0
    simpa [zero_pow hn.ne', hy] using h
  · obtain ⟨z, hz⟩ := hsurj (projectiveCoordinate y)
    have hsource : ∃ x : Fin 2 → K, x ≠ 0 ∧ projectiveCoordinate x = z := by
      cases z with
      | none => exact ⟨![1, 0], (fun h => one_ne_zero (congrFun h 0)), by simp [projectiveCoordinate]⟩
      | some z => exact ⟨![z, 1], (fun h => one_ne_zero (congrFun h 1)), by simp [projectiveCoordinate]⟩
    obtain ⟨x, hx, hxz⟩ := hsource
    obtain ⟨hpx, hquot⟩ := hlift x hx
    obtain ⟨a, _, ha⟩ := exists_scale_of_projectiveCoordinate_eq hpx hy (hquot.trans (hxz ▸ hz))
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq a hn
    exact ⟨fun i => b * x i, funext fun i => (eval_homogeneous_scale (hp i) x b).trans (hb ▸ ha i)⟩

/-- Clear a common denominator while preserving the homogeneous degree and
the projective map. -/
theorem clearHomogeneousPair {n : ℕ} (p : Fin 2 → MvPolynomial (Fin 2) ℚ)
    (hp : ∀ i, (p i).IsHomogeneous n) :
    ∃ (c : ℤ) (q : Fin 2 → MvPolynomial (Fin 2) ℤ), c ≠ 0 ∧
      (∀ i, (q i).IsHomogeneous n) ∧
      ∀ i, MvPolynomial.map (Int.castRingHom ℚ) (q i) = MvPolynomial.C (c : ℚ) * p i := by
  let R (i : Fin 2) : Polynomial ℚ := MvPolynomial.aeval ![Polynomial.X, 1] (p i)
  let P (i : Fin 2) := IsLocalization.integerNormalization (nonZeroDivisors ℤ) (R i)
  have hp' (i : Fin 2) : (R i).homogenize n = p i :=
    Polynomial.homogenize_eq_of_isHomogeneous (hp i) rfl
  have hP (i : Fin 2) : ∃ d : ℤ, d ≠ 0 ∧
      (P i).map (Int.castRingHom ℚ) = Polynomial.C (d : ℚ) * R i := by
    obtain ⟨d, hd, h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (R i)
    rw [← Int.cast_smul_eq_zsmul ℚ, Polynomial.qsmul_eq_C_mul] at h
    exact ⟨d, nonZeroDivisors.ne_zero hd, h⟩
  obtain ⟨d₀, h₀, e₀⟩ := hP 0
  obtain ⟨d₁, h₁, e₁⟩ := hP 1
  let Q : Fin 2 → Polynomial ℤ := ![Polynomial.C d₁ * P 0, Polynomial.C d₀ * P 1]
  refine ⟨d₀ * d₁, fun i => (Q i).homogenize n, mul_ne_zero h₀ h₁,
    fun i => Polynomial.isHomogeneous_homogenize _, ?_⟩
  intro i
  have hQ : (Q i).map (Int.castRingHom ℚ) = Polynomial.C ((d₀ * d₁ : ℤ) : ℚ) * R i := by
    fin_cases i
    · change (Polynomial.C d₁ * P 0).map (Int.castRingHom ℚ) = _ * R 0
      rw [Polynomial.map_mul, Polynomial.map_C, e₀, ← mul_assoc, ← Polynomial.C_mul]
      change Polynomial.C ((d₁ : ℚ) * (d₀ : ℚ)) * R 0 = _
      rw [mul_comm (d₁ : ℚ), ← Int.cast_mul]
    · change (Polynomial.C d₀ * P 1).map (Int.castRingHom ℚ) = _ * R 1
      rw [Polynomial.map_mul, Polynomial.map_C, e₁, ← mul_assoc, ← Polynomial.C_mul]
      change Polynomial.C ((d₀ : ℚ) * (d₁ : ℚ)) * R 1 = _
      rw [← Int.cast_mul]
  rw [← Polynomial.homogenize_map, hQ, Polynomial.homogenize_C_mul, hp']

end RadicalMultiplicity
