import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.GroupWithZero.Divisibility
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import OAI.NumberTheory.ABC.Witt.Defs

/-! The finite linear conditions and degree budgets for the auxiliary
polynomial. The positive-slot concentration estimate is a separate
input to the dimension comparison. -/

namespace RadicalMultiplicity

open MvPolynomial
open scoped BigOperators

noncomputable section

private def auxiliaryMonomials {σ K : Type} [Field K] (S : Finset (σ →₀ ℕ)) :
    (S → K) →ₗ[K] MvPolynomial σ K where
  toFun a := ∑ j : S, monomial j.val (a j)
  map_add' a b := by
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [RingHom.id_apply, Pi.smul_apply, smul_monomial, Finset.smul_sum]

private theorem auxiliaryMonomials_coeff {σ K : Type} [Field K] (S : Finset (σ →₀ ℕ))
    (x : S → K) (m : S) : (auxiliaryMonomials S x).coeff m.val = x m := by
  classical
  change (∑ j : S, monomial j.val (x j)).coeff m.val = x m
  rw [coeff_sum, Finset.sum_eq_single m]
  · simp
  · intro j _ h
    rw [coeff_monomial, ite_eq_right (fun eq => h (Subtype.ext eq))]
  · simp

/-- Impose the forbidden coefficient conditions for all expressions
at once. The strict dimension inequality yields a nonzero polynomial
on the specified source monomials. -/
theorem finiteAuxiliary_kernel {σ K ι : Type} [Field K] [Fintype ι]
    (allowed : Finset (σ →₀ ℕ)) (forbidden : ι → Finset (σ →₀ ℕ))
    (expression : ι → MvPolynomial σ K →ₗ[K] MvPolynomial σ K)
    (count : (∑ i, (forbidden i).card) < allowed.card) :
    ∃ f : MvPolynomial σ K, f ≠ 0 ∧ f.support ⊆ allowed ∧
      ∀ i m, m ∈ forbidden i → (expression i f).coeff m = 0 := by
  classical
  let Conditions := (i : ι) × (forbidden i : Type)
  let L : (allowed → K) →ₗ[K] (Conditions → K) :=
    LinearMap.pi (fun j => (lcoeff K j.2.val).comp ((expression j.1).comp (auxiliaryMonomials allowed)))
  have rank : ¬ Function.Injective L := by
    intro hinj
    have h := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_sigma] at h
    simp only [Fintype.card_coe] at h
    exact (not_le_of_gt count) h
  unfold Function.Injective at rank
  push Not at rank
  obtain ⟨a,b,eq,ne⟩ := rank
  let v := a-b
  have hz : L v = 0 := by simp only [v, map_sub, eq, sub_self]
  refine ⟨auxiliaryMonomials allowed v, ?_, ?_, ?_⟩
  · intro hz'
    apply ne
    funext i
    have hi := auxiliaryMonomials_coeff allowed v i
    rw [hz', AddMonoidAlgebra.coeff_zero] at hi
    exact sub_eq_zero.mp hi.symm
  · intro m hm
    by_contra hn
    apply (mem_support_iff.mp hm)
    change (∑ j : allowed, monomial j.val (v j)).coeff m = 0
    rw [coeff_sum]
    exact Finset.sum_eq_zero fun j _ => by
      have hne : j.val ≠ m := fun eq => hn (by rw [← eq]; exact j.property)
      rw [coeff_monomial, ite_eq_right hne]
  · intro i m hm
    exact congrFun hz ⟨i,⟨m,hm⟩⟩

/-- Remove the common positive-slot count and the common base-degree
factor from the strict comparison of the dimension and the equations. -/
theorem finiteAuxiliary_dimension_budget {m equations allowed : ℕ}
    {D τ γ C count expressions : ℝ}
    (hD : 1 ≤ D) (hcount : 0 < count)
    (hγ : 0 ≤ γ) (hC : 0 ≤ C) (hexpr : 0 ≤ expressions)
    (hdim : (1/2:ℝ)*(τ/(2*m))^m*D^m*count ≤ (allowed:ℝ))
    (heq : (equations:ℝ) ≤ expressions*γ*count*(C*D+1)^m)
    (margin : expressions*γ*(C+1)^m < (1/2:ℝ)*(τ/(2*m))^m) :
    equations < allowed := by
  have hmono : (C*D+1)^m ≤ ((C+1)*D)^m :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hD]) _
  have hprod := mul_le_mul_of_nonneg_left hmono (show 0 ≤ expressions*γ*count by positivity)
  rw [mul_pow] at hprod
  have hscaled := mul_lt_mul_of_pos_right margin (show 0 < D^m*count by positivity)
  exact_mod_cast (show (equations:ℝ) < allowed by
    linarith only [heq,hprod,hscaled,hdim])

set_option exponentiation.threshold 1000 in
/-- The strict dimension comparison for the four-pair instance with
eight Witt variables and `τ = 2⁻⁴⁰`. -/
theorem finiteAuxiliary_four_pair_margin :
    (2:ℝ)^54 * (1/(2:ℝ)^700) * ((2:ℝ)^15)^8 <
      (1/2:ℝ)*(((1/(2:ℝ)^40)/(2*8))^8) := by
  norm_num

/-- In every surviving monomial the total degree and the lower bounds
on all other Witt variables give the per-variable upper bound. -/
theorem finiteAuxiliary_variable_degree {I : Type} [Fintype I]
    (d : I → ℝ) {D τ ε : ℝ} (hD : 0 ≤ D) (i : I)
    (lower : ∀ j, (1-τ)*D ≤ d j)
    (total : (∑ j, d j) ≤ ((Fintype.card I:ℝ)+τ)*D)
    (margin : (Fintype.card I:ℝ)*τ ≤ ε) :
    d i ≤ (1+ε)*D := by
  classical
  have sum := Finset.sum_erase_add Finset.univ d (Finset.mem_univ i)
  have h := Finset.sum_le_sum (s := Finset.univ.erase i) fun j _ => lower j
  have card : (((Finset.univ.erase i).card : ℕ):ℝ)+1 = (Fintype.card I:ℝ) := by
    exact_mod_cast (Finset.card_erase_add_one (Finset.mem_univ i))
  rw [Finset.sum_const, nsmul_eq_mul] at h
  have hm := mul_le_mul_of_nonneg_right margin hD
  rw [show (Fintype.card I:ℝ) = ((Finset.univ.erase i).card:ℝ)+1 by exact card.symm] at hm total
  linarith only [sum,h,hm,total]

open OAI.NumberTheory.ABC.Witt (WP wt Deg energy)

/-- The degree contributed by the slots belonging to one Witt
variable. -/
def finiteAuxiliary_variable_weight {σ : Type} {s : ℕ}
    [DecidableEq σ] (p : ℕ) (i : σ) (j : σ×Fin s) : ℝ :=
  if j.1 = i then wt p j else 0

private theorem finiteAuxiliary_sum_weights {σ : Type} [Fintype σ] [DecidableEq σ]
    {s : ℕ} (p : ℕ) (a : σ×Fin s →₀ ℕ) :
    (∑ i, Finsupp.weight (finiteAuxiliary_variable_weight p i) a) = Finsupp.weight (wt p) a := by
  simp only [Finsupp.weight_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j.1]
  · simp [finiteAuxiliary_variable_weight]
  · intro i _ hi
    simp [finiteAuxiliary_variable_weight, hi.symm]
  · simp

/-- Construct the nonzero Witt polynomial after the finite monomial
count. The zero conditions for the identity expression give the
per-variable degree, while the source monomials give the total
degree and energy bounds. -/
theorem finiteAuxiliary_weighted_kernel {σ K ι : Type} [Field K] [Fintype σ] [DecidableEq σ]
    [Fintype ι] {p s : ℕ} (allowed : Finset (σ×Fin s →₀ ℕ))
    (forbidden : ι → Finset (σ×Fin s →₀ ℕ))
    (expression : ι → WP σ s K →ₗ[K] WP σ s K)
    (identity : ι) (identity_eq : expression identity = LinearMap.id)
    (count : (∑ i, (forbidden i).card) < allowed.card) {D τ ε L : ℝ}
    (hD : 0 ≤ D) (hτ : τ ≤ 1) (margin : (Fintype.card σ:ℝ)*τ ≤ ε)
    (initial : ∀ a ∈ allowed, Finsupp.weight (wt p) a ≤ ((Fintype.card σ:ℝ)+τ)*D ∧
      Finsupp.weight (energy p) a ≤ L)
    (typical : ∀ a ∈ allowed, a ∉ forbidden identity → ∀ i,
      (1-τ)*D ≤ Finsupp.weight (finiteAuxiliary_variable_weight p i) a) :
    ∃ f : WP σ s K, f ≠ 0 ∧ Deg (wt p) (((Fintype.card σ:ℝ)+1)*D) f ∧
      Deg (energy p) L f ∧ (∀ i, Deg (finiteAuxiliary_variable_weight p i) ((1+ε)*D) f) ∧
      ∀ i a, a ∈ forbidden i → (expression i f).coeff a = 0 := by
  obtain ⟨f,hf,supp,zero⟩ := finiteAuxiliary_kernel allowed forbidden expression count
  refine ⟨f,hf,?_,?_,?_,zero⟩
  · intro a ha
    exact ((initial a (supp ha)).1).trans
      (mul_le_mul_of_nonneg_right (add_le_add_right hτ _) hD)
  · exact fun a ha => (initial a (supp ha)).2
  · intro i a ha
    have hb : a ∉ forbidden identity := fun hbad => mem_support_iff.mp ha (by
      simpa only [identity_eq, LinearMap.id_apply] using zero identity a hbad)
    exact finiteAuxiliary_variable_degree _ hD i (typical a (supp ha) hb)
      ((finiteAuxiliary_sum_weights p a).trans_le (initial a (supp ha)).1) margin

/-- Cutting off both sets of increments consumes at most half of the
epsilon slack in the unperturbed common-divisor order. -/
theorem finiteAuxiliary_two_increment_budget {E s m A P d : ℕ} {ε : ℝ}
    (margin : ((2*E+s:ℕ):ℝ)*((2*m*s+1:ℕ):ℝ) ≤ ε*A/2)
    {α δ : ℕ} (hα : α ≤ 2*m*s*P) (hδ : δ ≤ P)
    (b : ℕ) (hb : (b:ℝ) ≤ ((d:ℝ)-1-ε)*A) :
    (b:ℝ)*P + ((2*E+s:ℕ):ℝ)*((α:ℝ)+δ) ≤ ((d:ℝ)-1-ε/2)*((A:ℝ)*P) := by
  have hweights : (α:ℝ)+δ ≤ ((2*m*s+1:ℕ):ℝ)*P := by
    exact_mod_cast (show α+δ ≤ (2*m*s+1)*P by
      rw [add_mul, one_mul]; exact Nat.add_le_add hα hδ)
  have h₁ := mul_le_mul_of_nonneg_left hweights (Nat.cast_nonneg (α := ℝ) (2*E+s))
  have h₂ := mul_le_mul_of_nonneg_right margin (Nat.cast_nonneg (α := ℝ) P)
  have h₃ := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) P)
  linarith only [h₁,h₂,h₃]

/-- After extracting one pair of coefficients, cancel the monomial
introduced by scaling the two increments. -/
theorem finiteAuxiliary_cancel_scale {σ K : Type} [Field K] (g : σ)
    (coefficient : MvPolynomial σ K) {b w gain : ℕ} (room : b+w ≤ gain)
    (div : (X g)^gain ∣ (X g)^w*coefficient) : (X g)^b ∣ coefficient := by
  have h := (pow_dvd_pow (X g : MvPolynomial σ K) room).trans div
  rw [add_comm, pow_add] at h
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ (X_ne_zero _))).mp h

/-- Divisibility by the common base variable can be checked after
evaluating all other coordinates, with the restored Witt variable's
base slot restricted to be nonzero. -/
theorem finiteAuxiliary_restore_density {σ K : Type} [Field K] [Infinite K]
    (i : σ) (f : Polynomial (MvPolynomial σ K)) (d : ℕ)
    (div : ∀ y : σ → K, y i ≠ 0 → Polynomial.X^d ∣ f.map (eval y)) :
    Polynomial.X^d ∣ f := by
  classical
  apply Polynomial.X_pow_dvd_iff.mpr
  intro j hj
  let box (k : σ) : Set K := if k = i then ({0}:Set K)ᶜ else Set.univ
  have hbox (k : σ) : (box k).Infinite := by
    by_cases hk : k = i
    · simpa only [box, ite_eq_left hk] using (Set.finite_singleton (0:K)).infinite_compl
    · simpa only [box, ite_eq_right hk] using (Set.infinite_univ : (Set.univ : Set K).Infinite)
  refine MvPolynomial.funext_set box hbox fun y hy => ?_
  have hne : y i ≠ 0 := by simpa [box] using hy i (Set.mem_univ i)
  have hz := Polynomial.X_pow_dvd_iff.mp (div y hne) j hj
  simpa only [Polynomial.coeff_map, map_zero] using hz

#print axioms finiteAuxiliary_kernel
#print axioms finiteAuxiliary_dimension_budget
#print axioms finiteAuxiliary_four_pair_margin
#print axioms finiteAuxiliary_variable_degree
#print axioms finiteAuxiliary_weighted_kernel
#print axioms finiteAuxiliary_two_increment_budget
#print axioms finiteAuxiliary_cancel_scale
#print axioms finiteAuxiliary_restore_density

end
end RadicalMultiplicity
