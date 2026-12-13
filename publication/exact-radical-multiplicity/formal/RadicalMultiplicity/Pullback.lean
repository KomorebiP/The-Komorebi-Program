import RadicalMultiplicity.Polynomials
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Int.Interval

/-! Polynomial pullback, degree control, and the projective height box. -/

namespace RadicalMultiplicity

open scoped BigOperators

set_option autoImplicit false

/-- Substitute a tuple of polynomials for the coordinate variables. -/
noncomputable def substitute {σ τ R : Type*} [CommSemiring R]
    (images : σ → MvPolynomial τ R) (p : MvPolynomial σ R) : MvPolynomial τ R :=
  MvPolynomial.eval₂ MvPolynomial.C images p

theorem substitute_totalDegree {σ τ R : Type*} [Fintype σ] [CommSemiring R]
    (images : σ → MvPolynomial τ R) (p : MvPolynomial σ R)
    (n : ℕ) (himages : ∀ i, (images i).totalDegree ≤ n) :
    (substitute images p).totalDegree ≤ n * p.totalDegree := by
  classical
  rw [substitute, MvPolynomial.eval₂_eq']
  apply MvPolynomial.totalDegree_finsetSum_le
  intro m hm
  calc
    _ ≤ (MvPolynomial.C (p.coeff m) : MvPolynomial τ R).totalDegree +
        (∏ i, images i ^ m i).totalDegree := MvPolynomial.totalDegree_mul _ _
    _ = (∏ i, images i ^ m i).totalDegree := by simp
    _ ≤ ∑ i, (images i ^ m i).totalDegree :=
      MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ i, n * m i := by
      apply Finset.sum_le_sum
      intro i _
      refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      rw [mul_comm n (m i)]
      exact Nat.mul_le_mul_left _ (himages i)
    _ = n * m.sum (fun _ e => e) := by
      rw [Finsupp.sum_fintype m (fun (_ : σ) (e : ℕ) => e) (fun _ => rfl), Finset.mul_sum]
    _ ≤ n * p.totalDegree := Nat.mul_le_mul_left _ (MvPolynomial.le_totalDegree hm)

theorem eval_substitute {σ τ R : Type*} [CommSemiring R]
    (images : σ → MvPolynomial τ R) (p : MvPolynomial σ R) (x : τ → R) :
    MvPolynomial.eval x (substitute images p) =
      MvPolynomial.eval (fun i => MvPolynomial.eval x (images i)) p :=
  (MvPolynomial.eval_assoc images x p).symm

/-- A substitution with surjective evaluation over an extending infinite
field preserves nonvanishing over the coefficient field. -/
theorem substitute_ne_zero {σ τ R K : Type*} [Field R] [Field K] [Infinite K]
    (f : R →+* K) (images : σ → MvPolynomial τ R) (p : MvPolynomial σ R)
    (hp : p ≠ 0)
    (hsurj : Function.Surjective (fun x : τ → K =>
      fun i => MvPolynomial.eval x (MvPolynomial.map f (images i)))) :
    substitute images p ≠ 0 := by
  intro hz
  apply hp
  apply MvPolynomial.map_injective f f.injective
  rw [map_zero]
  apply MvPolynomial.funext
  intro y
  obtain ⟨x, rfl⟩ := hsurj y
  rw [map_zero]
  have hm := congrArg (MvPolynomial.map f) hz
  rw [map_zero] at hm
  rw [substitute, MvPolynomial.map_eval₂] at hm
  rw [← eval_substitute (fun i => MvPolynomial.map f (images i))]
  exact (congrArg (MvPolynomial.eval x) hm).trans (map_zero _)

abbrev PairCoordinates (r : ℕ) := Fin r × Fin 2

/-- Substitution of rowwise forms of degree `n` multiplies every component
of the degree profile by `n`. -/
theorem substitute_pairWeighted {r n : ℕ} {d : Fin r →₀ ℕ}
    (images : PairCoordinates r → MvPolynomial (PairCoordinates r) ℚ)
    (himages : ∀ i, (images i).IsWeightedHomogeneous pairWeight (n • pairWeight i))
    {p : MvPolynomial (PairCoordinates r) ℚ} (hp : p.IsWeightedHomogeneous pairWeight d) :
    (substitute images p).IsWeightedHomogeneous pairWeight (n • d) := by
  classical
  rw [substitute, MvPolynomial.eval₂_eq']
  apply MvPolynomial.IsWeightedHomogeneous.sum
  intro m hm
  have hweight : (∑ i, m i • (n • pairWeight i)) = n • d := by
    rw [← hp (MvPolynomial.mem_support_iff.mp hm), Finsupp.weight_eq_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm (m i) n (pairWeight i)
  rw [← hweight]
  exact (MvPolynomial.IsWeightedHomogeneous.prod _ _ _
    (fun i _ => (himages i).pow (m i))).C_mul _

private noncomputable def lineFactor {r : ℕ} (i : Fin r) (a c : ℤ) :
    MvPolynomial (PairCoordinates r) ℚ :=
  MvPolynomial.C (c : ℚ) * MvPolynomial.X (i, 0) -
    MvPolynomial.C (a : ℚ) * MvPolynomial.X (i, 1)

private theorem lineFactor_ne_zero {r : ℕ} (i : Fin r) {a c : ℤ}
    (hn : a ≠ 0 ∨ c ≠ 0) : lineFactor i a c ≠ 0 := by
  classical
  intro hz
  have h₂ := congrArg (MvPolynomial.eval (fun j => if j = (i, 1) then 1 else 0)) hz
  have h₁ := congrArg (MvPolynomial.eval (fun j => if j = (i, 0) then 1 else 0)) hz
  simp [lineFactor] at h₁ h₂
  exact hn.elim (fun h => h h₂) (fun h => h h₁)

private theorem lineFactor_degree {r : ℕ} (i : Fin r) (a c : ℤ) :
    (lineFactor i a c).totalDegree ≤ 1 := by
  unfold lineFactor
  rw [sub_eq_add_neg]
  apply MvPolynomial.totalDegree_add _ _ |>.trans
  apply max_le
  · exact (MvPolynomial.totalDegree_mul _ _).trans (by
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add])
  · rw [← neg_mul, ← map_neg]
    exact (MvPolynomial.totalDegree_mul _ _).trans (by
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X, zero_add])

private def primitiveBox (cap : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(cap : ℤ)) cap) ×ˢ (Finset.Icc (-(cap : ℤ)) cap)).erase (0, 0)

/-- A nonzero product of linear factors covering every nonzero integer pair
in the first-coordinate height box. Primitive points are included. -/
theorem projective_box_equation {r : ℕ} (i : Fin r) (cap : ℕ) :
    ∃ p : MvPolynomial (PairCoordinates r) ℚ, p ≠ 0 ∧
      (∃ d, p.IsWeightedHomogeneous pairWeight d) ∧
      p.totalDegree ≤ (2 * cap + 1) ^ 2 ∧
      ∀ x : PairCoordinates r → ℤ,
        (x (i, 0) ≠ 0 ∨ x (i, 1) ≠ 0) →
        (x (i, 0)).natAbs ≤ cap → (x (i, 1)).natAbs ≤ cap →
        MvPolynomial.eval (fun j => (x j : ℚ)) p = 0 := by
  classical
  let q := ∏ u ∈ primitiveBox cap, lineFactor i u.1 u.2
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · apply Finset.prod_ne_zero_iff.mpr
    intro u hu
    apply lineFactor_ne_zero
    have h := (Finset.mem_erase.mp hu).1
    by_contra! hz
    exact h (Prod.ext hz.1 hz.2)
  · refine ⟨∑ _u ∈ primitiveBox cap, pairWeight (i, 0),
      MvPolynomial.IsWeightedHomogeneous.prod _ _ _ (fun u _ => ?_)⟩
    have h := fun (j : Fin 2) => MvPolynomial.isWeightedHomogeneous_X (R := ℚ) pairWeight (i, j)
    exact ((h 0).C_mul (u.2 : ℚ)).sub ((h 1).C_mul (u.1 : ℚ))
  · apply (MvPolynomial.totalDegree_finsetProd _ _).trans
    calc
      _ ≤ ∑ _u ∈ primitiveBox cap, 1 :=
        Finset.sum_le_sum fun u _ => lineFactor_degree i u.1 u.2
      _ = (primitiveBox cap).card := by simp
      _ ≤ ((Finset.Icc (-(cap : ℤ)) cap) ×ˢ (Finset.Icc (-(cap : ℤ)) cap)).card :=
        Finset.card_erase_le
      _ = (2 * cap + 1) ^ 2 := by
        rw [Finset.card_product, pow_two, Int.card_Icc]
        congr 1 <;> omega
  · intro x hx ha hc
    unfold q
    rw [MvPolynomial.eval_prod]
    let u := (x (i, 0), x (i, 1))
    have hm : u ∈ primitiveBox cap := by
      apply Finset.mem_erase.mpr
      refine ⟨?_, Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_, Finset.mem_Icc.mpr ?_⟩⟩
      · intro hz
        exact hx.elim (fun ha => ha (congrArg Prod.fst hz)) (fun hc => hc (congrArg Prod.snd hz))
      · dsimp [u]
        omega
      · dsimp [u]
        omega
    apply Finset.prod_eq_zero hm
    simp [lineFactor, u, mul_comm]

/-- Pullback of the target equation with factors for preimages of the marks
and for small first coordinates. The geometric surjectivity and the
arithmetic cover are supplied separately. -/
theorem exceptionalEquation_pullback {r n extraDegree cap : ℕ} {K : Type*}
    [Field K] [Infinite K] (f : ℚ →+* K) (first : Fin r)
    (images : PairCoordinates r → MvPolynomial (PairCoordinates r) ℚ)
    (hdegree : ∀ i, (images i).totalDegree ≤ n)
    (himages : ∀ i, (images i).IsWeightedHomogeneous pairWeight (n • pairWeight i))
    (hsurj : Function.Surjective (fun x : PairCoordinates r → K =>
      fun i => MvPolynomial.eval x (MvPolynomial.map f (images i))))
    (target : MvPolynomial (PairCoordinates r) ℚ) (htarget : target ≠ 0)
    {targetDegrees : Fin r →₀ ℕ} (htargetD : target.IsWeightedHomogeneous pairWeight targetDegrees)
    (extra : Fin r → MvPolynomial (PairCoordinates r) ℚ)
    (hextra : ∀ i, extra i ≠ 0) (hed : ∀ i, (extra i).totalDegree ≤ extraDegree)
    (hextraD : ∀ i, (extra i).IsWeightedHomogeneous pairWeight (extraDegree • pairWeight (i, 0)))
    (fail : (PairCoordinates r → ℤ) → Prop)
    (hcover : ∀ x, fail x →
      (MvPolynomial.eval (fun i => MvPolynomial.eval (fun j => (x j : ℚ)) (images i)) target = 0) ∨
      (∃ i, MvPolynomial.eval (fun j => (x j : ℚ)) (extra i) = 0) ∨
      ((x (first, 0) ≠ 0 ∨ x (first, 1) ≠ 0) ∧
        (x (first, 0)).natAbs ≤ cap ∧ (x (first, 1)).natAbs ≤ cap)) :
    ∃ p : MvPolynomial (PairCoordinates r) ℚ, p ≠ 0 ∧
      (∃ d, IsSeparatelyHomogeneous p d) ∧
      p.totalDegree ≤ n * target.totalDegree + r * extraDegree + (2 * cap + 1) ^ 2 ∧
      ∀ x, fail x → MvPolynomial.eval (fun j => (x j : ℚ)) p = 0 := by
  classical
  obtain ⟨box, hbox, ⟨boxDegree, hboxD⟩, hboxdeg, hboxeval⟩ := projective_box_equation first cap
  let prodExtra := ∏ i, extra i
  have hne : prodExtra ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hextra i
  have hd : prodExtra.totalDegree ≤ r * extraDegree := by
    apply (MvPolynomial.totalDegree_finsetProd _ _).trans
    calc
      _ ≤ ∑ _i : Fin r, extraDegree := Finset.sum_le_sum fun i _ => hed i
      _ = r * extraDegree := by simp
  refine ⟨substitute images target * prodExtra * box,
    mul_ne_zero (mul_ne_zero (substitute_ne_zero f images target htarget hsurj) hne) hbox, ?_, ?_, ?_⟩
  · have hprod := MvPolynomial.IsWeightedHomogeneous.prod Finset.univ extra
      (fun i => extraDegree • pairWeight (i, 0)) (fun i _ => hextraD i)
    exact ⟨_, separatelyHomogeneous_iff_weighted.mpr
      (((substitute_pairWeighted images himages htargetD).mul hprod).mul hboxD)⟩
  · exact (MvPolynomial.totalDegree_mul _ _).trans <| Nat.add_le_add
      ((MvPolynomial.totalDegree_mul _ _).trans <|
        Nat.add_le_add (substitute_totalDegree images target n hdegree) hd) hboxdeg
  · intro x hx
    rw [map_mul, map_mul, eval_substitute]
    rcases hcover x hx with h | ⟨i, hi⟩ | ⟨h, h₁, h₂⟩
    · rw [h, zero_mul, zero_mul]
    · have hz : MvPolynomial.eval (fun j => (x j : ℚ)) prodExtra = 0 := by
        unfold prodExtra
        rw [MvPolynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i) hi
      rw [hz, mul_zero, zero_mul]
    · rw [hboxeval x h h₁ h₂, mul_zero]

end RadicalMultiplicity
