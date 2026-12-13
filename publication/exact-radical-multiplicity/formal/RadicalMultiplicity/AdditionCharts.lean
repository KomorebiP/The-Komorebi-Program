import RadicalMultiplicity.Completion
import Mathlib.Tactic

/-! Combine the rational exceptional equations from the normalized charts. -/

namespace RadicalMultiplicity

open scoped BigOperators
open MvPolynomial UniqueFactorizationMonoid

set_option autoImplicit false

theorem degree_aeval_linear {σ τ K : Type*} [Field K] (p : MvPolynomial σ K)
    (g : σ → MvPolynomial τ K) (hg : ∀ i, (g i).totalDegree ≤ 1) :
    (aeval g p).totalDegree ≤ p.totalDegree := by
  classical
  have hterm (m : σ →₀ ℕ) :
      (aeval g (monomial m (p.coeff m))).totalDegree ≤ m.sum (fun _ n => n) := by
    simp only [aeval_def, eval₂_monomial, algebraMap_eq, Finsupp.prod, Finsupp.sum]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans ?_
    exact Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans
      (by simpa only [mul_one] using Nat.mul_le_mul_left (m i) (hg i))
  have hsum : aeval g p = ∑ m ∈ p.support, aeval g (monomial m (p.coeff m)) := by
    rw [← map_sum, support_sum_monomial_coeff]
  rw [hsum]
  apply totalDegree_finsetSum_le
  exact fun m hm => (hterm m).trans (le_totalDegree hm)

private def chartShift (chart : Fin 4 → Bool) (i : Fin 4) : ℚ :=
  if chart i then 1 else 0

private noncomputable def chartPullback (chart : Fin 4 → Bool) :
    MvPolynomial (Fin 4) ℚ →ₐ[ℚ] MvPolynomial (Fin 4) ℚ :=
  aeval (fun i => X i - C (chartShift chart i))

private theorem chartPullback_injective (chart : Fin 4 → Bool) :
    Function.Injective (chartPullback chart) := by
  let inv : MvPolynomial (Fin 4) ℚ →ₐ[ℚ] MvPolynomial (Fin 4) ℚ :=
    aeval (fun i => X i + C (chartShift chart i))
  have he : inv.comp (chartPullback chart) = AlgHom.id ℚ _ := by
    ext i
    simp [chartPullback, inv]
  exact (show Function.LeftInverse inv (chartPullback chart) from fun p =>
    DFunLike.congr_fun he p).injective

private theorem chartPullback_eval (chart : Fin 4 → Bool) (x : Fin 4 → ℚ)
    (p : MvPolynomial (Fin 4) ℚ) :
    eval x (chartPullback chart p) = eval (fun i => x i - chartShift chart i) p := by
  change aeval x (aeval (fun i => X i - C (chartShift chart i)) p) = _
  rw [comp_aeval_apply]
  simp only [map_sub, aeval_X, aeval_C, Algebra.algebraMap_self_apply, aeval_eq_eval]

/-- One rational equation on each of the sixteen normalized charts
gives one rational high-cut equation on the original addition chart.
For the signed chart, the ratio is `-b/c = a/c - 1`. -/
theorem highCut_of_normalized_chart_equations {cap D : ℕ}
    (equation : ∀ chart : Fin 4 → Bool, ∃ p : MvPolynomial (Fin 4) ℚ,
      p ≠ 0 ∧ p.totalDegree ≤ D ∧
      ∀ t : Fin 4 → Addition, cap < (t 0).c →
        radical (∏ i, (t i).termsProduct) ^ 16 < (∏ i, (t i).c) ^ 15 →
        (∀ i, chart i = decide ((t i).b < (t i).a)) →
        eval (fun i => if chart i then (t i).ratio - 1 else (t i).ratio) p = 0) :
    HighFirstCoordinateCut cap (16*D) := by
  classical
  choose p hnonzero hdegree hvanish using equation
  let q (chart : Fin 4 → Bool) := chartPullback chart (p chart)
  refine ⟨∏ chart, q chart, ?_, ?_, ?_⟩
  · refine Finset.prod_ne_zero_iff.mpr fun chart _ hz => hnonzero chart ?_
    exact (chartPullback_injective chart) (by rwa [map_zero])
  · refine (totalDegree_finsetProd _ _).trans ?_
    calc
      _ ≤ ∑ _chart : Fin 4 → Bool, D := Finset.sum_le_sum fun chart _ =>
        (degree_aeval_linear (p chart) _ fun i =>
          (totalDegree_sub_C_le (X i : MvPolynomial (Fin 4) ℚ) (chartShift chart i)).trans
            (by simp)).trans (hdegree chart)
      _ = _ := by simp
  · intro t ht failure
    let chart (i : Fin 4) := decide ((t i).b < (t i).a)
    rw [map_prod]
    apply Finset.prod_eq_zero (i := chart) (Finset.mem_univ chart)
    rw [show q chart = chartPullback chart (p chart) from rfl, chartPullback_eval]
    have he (i : Fin 4) : (t i).ratio - chartShift chart i =
        if chart i then (t i).ratio - 1 else (t i).ratio := by
      cases h : chart i <;> simp [chartShift, h]
    simp only [he]
    exact hvanish chart t ht failure (fun _ => rfl)

private abbrev PairAxis := Fin 4 × Fin 2

/-- The determinant-one chart adjustment on the actual scaled pair. -/
def additionSignedChart {R : Type*} [Ring R] (chart : Fin 4 → Bool)
    (x : PairAxis → R) (i : PairAxis) : R :=
  if chart i.1 then (if i.2 = 0 then x (i.1,1) - x (i.1,0) else -x (i.1,1)) else x i

private def additionSignedChartInv {R : Type*} [Ring R] (chart : Fin 4 → Bool)
    (x : PairAxis → R) (i : PairAxis) : R :=
  if chart i.1 then (if i.2 = 0 then -x (i.1,0) - x (i.1,1) else -x (i.1,1)) else x i

private noncomputable def pairChartPullback {K : Type*} [Field K] (chart : Fin 4 → Bool) :
    MvPolynomial PairAxis K →ₐ[K] MvPolynomial PairAxis K :=
  aeval (additionSignedChart chart X)

private theorem pairChartPullback_injective {K : Type*} [Field K] (chart : Fin 4 → Bool) :
    Function.Injective (pairChartPullback (K := K) chart) := by
  let inv : MvPolynomial PairAxis K →ₐ[K] MvPolynomial PairAxis K :=
    aeval (additionSignedChartInv chart X)
  have he : inv.comp (pairChartPullback chart) = AlgHom.id K _ := by
    ext i
    obtain ⟨j,a⟩ := i
    cases hc : chart j <;> fin_cases a <;>
      simp [pairChartPullback, inv, additionSignedChart, additionSignedChartInv, hc]; ring
  exact (show Function.LeftInverse inv (pairChartPullback chart) from fun p =>
    DFunLike.congr_fun he p).injective

private theorem pairChartPullback_degree {K : Type*} [Field K] (chart : Fin 4 → Bool)
    (p : MvPolynomial PairAxis K) : (pairChartPullback chart p).totalDegree ≤ p.totalDegree := by
  apply degree_aeval_linear
  rintro ⟨i,j⟩
  cases hc : chart i <;> fin_cases j <;> simp [additionSignedChart, hc]
  exact (totalDegree_sub _ _).trans (by simp)

private theorem pairChartPullback_eval {K : Type*} [Field K] (chart : Fin 4 → Bool)
    (x : PairAxis → K) (p : MvPolynomial PairAxis K) :
    eval x (pairChartPullback chart p) = eval (additionSignedChart chart x) p := by
  change aeval x (aeval (additionSignedChart chart X) p) = _
  rw [comp_aeval_apply, ← aeval_eq_eval]
  apply congrArg (fun g : PairAxis → K => aeval g p)
  funext i
  by_cases h : chart i.1 = true <;> by_cases h0 : i.2 = 0 <;>
    simp [additionSignedChart, h, h0]

/-- Chart-specific eventual residue zeros suffice for the original
high-cut equation. All chart pullbacks preserve nonzeroness over each
residue field and keep their individual degree. -/
theorem highCut_of_normalized_residueEquations {cap D : ℕ} {κ : Type*}
    (index : κ → ℕ) (K : κ → Type*) [∀ k, Field (K k)] [∀ k, CharP (K k) (index k)]
    (unbounded : ∀ N, ∃ k, N ≤ index k)
    (equation : ∀ chart : Fin 4 → Bool,
      ∃ B : ∀ k, MvPolynomial PairAxis (K k), (∀ k, B k ≠ 0) ∧
        (∀ k, (B k).totalDegree ≤ D) ∧
        ∀ t : Fin 4 → Addition, cap < (t 0).c →
          radical (∏ i, (t i).termsProduct) ^ 16 < (∏ i, (t i).c) ^ 15 →
          (∀ i, chart i = decide ((t i).b < (t i).a)) →
          ∀ s : Fin 4 → Fin (16*D+1), ∃ N, ∀ k, N ≤ index k →
            eval (additionSignedChart chart (fun i => (scaledPair t s i : K k))) (B k) = 0) :
    HighFirstCoordinateCut cap (16*D) := by
  classical
  choose B hnonzero hdegree hvanish using equation
  let q (c : Fin 4 → Bool) (k : κ) := pairChartPullback c (B c k)
  apply highCut_of_eventualResidueEquations index K (fun k => ∏ c, q c k) unbounded
  · intro k
    refine Finset.prod_ne_zero_iff.mpr fun c _ hz => hnonzero c k ?_
    exact (pairChartPullback_injective c) (by rwa [map_zero])
  · intro k
    refine (totalDegree_finsetProd _ _).trans ?_
    calc
      _ ≤ ∑ _c : Fin 4 → Bool, D := Finset.sum_le_sum fun c _ =>
        (pairChartPullback_degree c (B c k)).trans (hdegree c k)
      _ = _ := by simp
  · intro t ht failure s
    let c (i : Fin 4) := decide ((t i).b < (t i).a)
    obtain ⟨N,hN⟩ := hvanish c t ht failure (fun _ => rfl) s
    refine ⟨N,fun k hk => ?_⟩
    rw [map_prod]
    apply Finset.prod_eq_zero (i := c) (Finset.mem_univ c)
    rw [show q c k = pairChartPullback c (B c k) from rfl, pairChartPullback_eval]
    exact hN k hk

end RadicalMultiplicity
