import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Specialization of integral evaluation rows

The rank argument applies to arbitrary integral rows with finitely many
columns. The residue fields may vary with the certificate index.
-/

namespace RadicalMultiplicity

open scoped BigOperators

set_option autoImplicit false

/-- If every integral row eventually annihilates the nonzero residue
coefficient vector, one nonzero rational vector annihilates all the rows.
The largeness condition may depend on the row. -/
theorem rational_annihilator
    {ι τ κ : Type*} [Fintype ι]
    (row : τ → ι → ℤ) (size : κ → ℕ)
    (K : κ → Type*) [∀ k, Field (K k)] (coeff : ∀ k, ι → K k)
    (unbounded : ∀ N, ∃ k, N ≤ size k)
    (preserve : ∀ z : ℤ, z ≠ 0 → ∃ N, ∀ k, N ≤ size k → (z : K k) ≠ 0)
    (nonzero : ∀ k, coeff k ≠ 0)
    (vanish : ∀ a, ∃ N, ∀ k, N ≤ size k →
      ∑ j, (row a j : K k) * coeff k j = 0) :
    ∃ c : ι → ℚ, c ≠ 0 ∧ ∀ a, ∑ j, (row a j : ℚ) * c j = 0 := by
  classical
  let v : τ → ι → ℚ := fun a j => (row a j : ℚ)
  let W := Submodule.span ℚ (Set.range v)
  have hW : W ≠ ⊤ := by
    intro hw
    have hspan : ⊤ ≤ Submodule.span ℚ (Set.range v) := hw.ge
    let b := Module.Basis.ofSpan hspan
    let _ := FiniteDimensional.fintypeBasisIndex b
    let e := Fintype.equivOfCardEq
      ((Module.finrank_eq_card_basis (Pi.basisFun ℚ ι)).symm.trans
        (Module.finrank_eq_card_basis b))
    have hb : ∀ i, ∃ a, v a = b i := fun i =>
      Module.Basis.ofSpan_subset hspan ⟨i, rfl⟩
    choose selected hselected using hb
    let A : Matrix ι ι ℤ := fun i j => row (selected (e i)) j
    let Aq := (Int.castRingHom ℚ).mapMatrix A
    have hrows : Aq.row = b.reindex e.symm := by
      funext i j
      change (row (selected (e i)) j : ℚ) = (b.reindex e.symm) i j
      simpa using congrFun (hselected (e i)) j
    have hdetq : Aq.det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det Aq).mp
        (Matrix.linearIndependent_rows_iff_isUnit.mp
          (hrows.symm ▸ (b.reindex e.symm).linearIndependent))).ne_zero
    have hdet : A.det ≠ 0 := by
      intro hA
      apply hdetq
      change ((Int.castRingHom ℚ).mapMatrix A).det = 0
      rw [← (Int.castRingHom ℚ).map_det A, hA, map_zero]
    obtain ⟨D, hD⟩ := preserve A.det hdet
    choose N hN using vanish
    let L := Finset.univ.sup fun i : ι => N (selected (e i))
    obtain ⟨k, hk⟩ := unbounded (max D L)
    have hkD : D ≤ size k := (le_max_left D L).trans hk
    have hkL : L ≤ size k := (le_max_right D L).trans hk
    let Ak := (Int.castRingHom (K k)).mapMatrix A
    have hdetk : Ak.det ≠ 0 := by
      change ((Int.castRingHom (K k)).mapMatrix A).det ≠ 0
      rw [← (Int.castRingHom (K k)).map_det A]
      exact hD k hkD
    apply nonzero k
    apply Matrix.eq_zero_of_mulVec_eq_zero hdetk
    funext i
    change (∑ j, (row (selected (e i)) j : K k) * coeff k j) = 0
    have hi : N (selected (e i)) ≤ L :=
      Finset.le_sup (f := fun j : ι => N (selected (e j))) (Finset.mem_univ i)
    exact hN (selected (e i)) k (hi.trans hkL)
  have hann : W.dualAnnihilator ≠ ⊥ :=
    fun h => hW (Submodule.dualAnnihilator_eq_bot_iff.mp h)
  obtain ⟨φ, hφ, hφne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hann
  let c : ι → ℚ := fun j => φ (Pi.single j 1)
  have hrepr (x : ι → ℚ) : φ x = ∑ j, x j * c j := by
    have hs : (∑ j, x j • Pi.single j (1 : ℚ)) = x := by
      calc
        _ = ∑ j, Pi.single j (x j) := by
          apply Finset.sum_congr rfl
          intro j _
          ext i
          by_cases hij : i = j <;> simp [hij]
        _ = x := Finset.univ_sum_single _
    calc
      φ x = φ (∑ j, x j • Pi.single j 1) := congrArg φ hs.symm
      _ = ∑ j, x j * c j := by simp [c, map_sum]
  have hc : c ≠ 0 := by
    intro h
    apply hφne
    ext x
    simp [hrepr, h]
  refine ⟨c, hc, fun a => ?_⟩
  rw [← hrepr (v a)]
  exact ((Submodule.mem_dualAnnihilator φ).mp hφ) (v a)
    (Submodule.subset_span ⟨a, rfl⟩)

end RadicalMultiplicity
