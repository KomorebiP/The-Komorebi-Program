import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Polynomial.FieldDivision

/-! Counting the distinct fibers of a polynomial above its critical values. -/

namespace RadicalMultiplicity

open Polynomial
open scoped BigOperators

set_option autoImplicit false

noncomputable def polynomialPreimage {K : Type*} [Field K] [DecidableEq K]
    (p : K[X]) (A : Finset K) : Finset K :=
  A.biUnion fun t => (p - C t).roots.toFinset

theorem mem_polynomialPreimage {K : Type*} [Field K] [DecidableEq K]
    {p : K[X]} (hp : 0 < p.natDegree) {A : Finset K} {x : K} :
    x ∈ polynomialPreimage p A ↔ p.eval x ∈ A := by
  have hne (t : K) : p - C t ≠ 0 := by
    intro ht
    have he := congrArg natDegree ht
    rw [natDegree_sub_C, natDegree_zero] at he
    exact hp.ne' he
  simp [polynomialPreimage, Multiset.mem_toFinset, hne, IsRoot, sub_eq_zero]

/-- If `A` contains the critical values of a positive-degree polynomial over
an algebraically closed field of characteristic zero, the finite preimage
has exactly `deg p * |A| - (deg p - 1)` distinct elements. -/
theorem card_polynomialPreimage {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [DecidableEq K] {p : K[X]} (hp : 0 < p.natDegree) (A : Finset K)
    (hcrit : ∀ x, IsRoot p.derivative x → p.eval x ∈ A) :
    (polynomialPreimage p A).card + (p.natDegree - 1) = p.natDegree * A.card := by
  let fiber (t : K) := (p - C t).roots.toFinset
  have hdegree (t : K) : (p - C t).natDegree = p.natDegree := natDegree_sub_C
  have hne (t : K) : p - C t ≠ 0 := by
    intro ht
    have he := hdegree t
    rw [ht, natDegree_zero] at he
    exact hp.ne' he.symm
  have hmem {x t : K} : x ∈ fiber t ↔ p.eval x = t := by
    rw [Multiset.mem_toFinset, mem_roots (hne _), IsRoot, eval_sub, eval_C, sub_eq_zero]
  have hdisjoint : (A : Set K).PairwiseDisjoint fiber := by
    intro a _ b _ hab
    exact Finset.disjoint_left.mpr fun x ha hb => hab ((hmem.mp ha).symm.trans (hmem.mp hb))
  have hsum : (∑ x ∈ polynomialPreimage p A, p.derivative.roots.count x) = p.natDegree - 1 := by
    rw [Multiset.sum_count_eq_card (fun x hx => (mem_polynomialPreimage hp).mpr
      (hcrit x (isRoot_of_mem_roots hx)))]
    rw [← (IsAlgClosed.splits p.derivative).natDegree_eq_card_roots, natDegree_derivative]
  have hone (t : K) : (fiber t).card + (∑ x ∈ fiber t, p.derivative.roots.count x) = p.natDegree := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    calc
      _ = ∑ x ∈ fiber t, (p - C t).roots.count x := by
        apply Finset.sum_congr rfl
        intro x hx
        have hroot : IsRoot (p - C t) x := (mem_roots (hne t)).1 (Multiset.mem_toFinset.1 hx)
        have hpos := (rootMultiplicity_pos (hne t)).2 hroot
        rw [count_roots, count_roots]
        have hder := derivative_rootMultiplicity_of_root_of_mem_nonZeroDivisors hroot
          (show (↑((p - C t).rootMultiplicity x) : K) ∈ nonZeroDivisors K from
            mem_nonZeroDivisors_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hpos.ne'))
        rw [derivative_sub, derivative_C, sub_zero] at hder
        omega
      _ = (p - C t).roots.card := Multiset.toFinset_sum_count_eq _
      _ = p.natDegree := ((IsAlgClosed.splits (p - C t)).natDegree_eq_card_roots).symm.trans (hdegree t)
  change (A.biUnion fiber).card + (p.natDegree - 1) = _
  rw [Finset.card_biUnion hdisjoint, ← hsum]
  change _ + (∑ x ∈ A.biUnion fiber, p.derivative.roots.count x) = _
  rw [Finset.sum_biUnion hdisjoint, ← Finset.sum_add_distrib]
  rw [show (∑ t ∈ A, ((fiber t).card + ∑ x ∈ fiber t, p.derivative.roots.count x)) =
      ∑ _t ∈ A, p.natDegree from Finset.sum_congr rfl fun t _ => hone t]
  rw [Finset.sum_const_nat (fun _ _ => rfl), Nat.mul_comm]

end RadicalMultiplicity
