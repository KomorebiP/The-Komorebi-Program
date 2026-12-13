import FiniteAdditionSizing
import RadicalMultiplicity.SplitCharts

/-! Integer quotient and Bézout data at an actual split-marked target. -/

namespace RadicalMultiplicity

open scoped BigOperators Classical

set_option autoImplicit false

namespace SplitPoint

variable {r d M E : ℕ} {B : SplitMarking d M} [NeZero r] [NeZero d]

/-- The rounded contact divisors give the exact quotient identities in
every integral chart and at every positive scale. The Bézout vector
uses the same divisors and exponent orders. -/
theorem split_integer_target {A : ℕ} {ε : ℝ} (hE : 0 < E) (hM : 1 ≤ M)
    (x : Fin r → SplitPoint B) (chart : Fin r → Fin d) (q : Fin r → ℕ) :
    let g := contactDivisor hE x
    let b (j : SplitContactPattern r d E) := contactOrder A ε (∑ i, (j.val i).2.val)
    let W : ℤ := ∏ j, (g j:ℤ)^b j
    let X := scaledChart hM x chart q
    ∃ (y : SplitContactPattern r d E → Fin r → ℤ) (h : SplitContactPattern r d E → ℤ),
      (∀ j i, B.chartRows hM (chart i) (j.val i).1 false false*X (.inl i) +
        B.chartRows hM (chart i) (j.val i).1 false true*X (.inr i) =
          (g j:ℤ)^(j.val i).2.val*y j i) ∧
      (∀ j i, |y j i| ≤ |(q i:ℤ)*((x i).value (j.val i).1)|) ∧
      (∑ j, h j*∏ k ∈ Finset.univ.erase j, (g k:ℤ)^b k) = 1 ∧
      ∀ j, |h j| ≤ W+1+Fintype.card (SplitContactPattern r d E)*(W*W) := by
  intro g b W X
  have hg (j) : 0 < g j := contactDivisor_pos hE x j
  have hdiv (j : SplitContactPattern r d E) (i : Fin r) :
      ((g j:ℤ)^(j.val i).2.val) ∣ (q i:ℤ)*((x i).value (j.val i).1) :=
    dvd_mul_of_dvd_right (contactDivisor_dvd hE x j i) _
  choose y hy using hdiv
  have : Nonempty (SplitContactPattern r d E) := ⟨splitDefaultPattern hE⟩
  obtain ⟨h,hb,hh⟩ := finiteTarget_small_complement_bezout g b hg (contactDivisor_coprime hE x)
  refine ⟨y,h,?_,?_,hb,hh⟩
  · intro j i
    rw [← hy j i]
    change B.chartRows hM (chart i) (j.val i).1 false false*
        ((q i:ℤ)*((x i).chartValue hM (chart i) false)) +
      B.chartRows hM (chart i) (j.val i).1 false true*
        ((q i:ℤ)*((x i).chartValue hM (chart i) true)) =
        (q i:ℤ)*((x i).value (j.val i).1)
    rw [← chartRows_eval hM (x i) (chart i) (j.val i).1]
    ring
  · intro j i
    rw [hy j i,abs_mul]
    have hj : 1 ≤ (g j:ℤ) := by exact_mod_cast hg j
    rw [abs_of_nonneg (by positivity : 0 ≤ (g j:ℤ)^(j.val i).2.val)]
    exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hj)

#print axioms split_integer_target

end SplitPoint
end RadicalMultiplicity
