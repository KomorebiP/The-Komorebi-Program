import RadicalMultiplicity.Completion
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.FieldTheory.AlgebraicClosure

/-! Turn nonvanishing certificates and finite certificate exclusion
into eventual residue equations and a rational equation on the scaled
four-addition chart. -/
namespace RadicalMultiplicity

open Filter MvPolynomial UniqueFactorizationMonoid
open scoped Nat

abbrev FiniteResiduePrime (D : ℕ) :=
  {p : ℕ // p.Prime ∧ max D 2000 < p ∧ p ≡ 1 [MOD 4]}

instance {D : ℕ} (p : FiniteResiduePrime D) : Fact (p.val.Prime) := ⟨p.property.1⟩

abbrev FiniteResidueField {D : ℕ} (p : FiniteResiduePrime D) :=
  AlgebraicClosure (ZMod p.val)

theorem finiteResidue_primes_unbounded (D n : ℕ) : ∃ p : FiniteResiduePrime D, n ≤ p.val := by
  obtain ⟨p, hp, hgt, hmod⟩ := Nat.exists_prime_gt_modEq_one (max n (max D 2000)) (k := 4) (by decide)
  exact ⟨⟨p,hp,(le_max_right ..).trans_lt hgt,hmod⟩,(le_max_left ..).trans hgt.le⟩

/-- A finite obstruction for certificates at unbounded primes gives
eventual vanishing of the elimination equation at the same integer
target. The bound on the exceptional primes may depend on that target. -/
theorem finiteResidue_eventual_equation {D : ℕ} {σ : Type} (x : σ → ℤ)
    (B : ∀ p : FiniteResiduePrime D, MvPolynomial σ (FiniteResidueField p))
    (cert : FiniteResiduePrime D → Prop)
    (produce : ∀ p, eval (fun j => (x j : FiniteResidueField p)) (B p) ≠ 0 → cert p)
    (exclude : ¬ ∃ᶠ q : ℕ in atTop, ∃ p : FiniteResiduePrime D, p.val = q ∧ cert p) :
    ∃ n, ∀ p : FiniteResiduePrime D, n ≤ p.val →
      eval (fun j => (x j : FiniteResidueField p)) (B p) = 0 := by
  obtain ⟨n, hn⟩ := eventually_atTop.mp (Filter.not_frequently.mp exclude)
  exact ⟨n,fun p hp => not_not.mp fun h => hn p.val hp ⟨p,rfl,produce p h⟩⟩

/-- The fixed elimination polynomials give the rational high-cut
equation after certifying nonvanishing at each scaled failing tuple
and excluding frequent certificates there. -/
theorem finiteResidue_highCut {cap D : ℕ}
    (B : ∀ p : FiniteResiduePrime D, MvPolynomial (Fin 4×Fin 2) (FiniteResidueField p))
    (hB : ∀ p, B p ≠ 0) (hdeg : ∀ p, (B p).totalDegree ≤ D)
    (cert : (Fin 4 → Addition) → (Fin 4 → Fin (D+1)) → FiniteResiduePrime D → Prop)
    (produce : ∀ t : Fin 4 → Addition, cap < (t 0).c →
      radical (∏ i, (t i).termsProduct)^16 < (∏ i, (t i).c)^15 →
      ∀ scale p, eval (fun j => (scaledPair t scale j : FiniteResidueField p)) (B p) ≠ 0 →
        cert t scale p)
    (exclude : ∀ t : Fin 4 → Addition, cap < (t 0).c →
      radical (∏ i, (t i).termsProduct)^16 < (∏ i, (t i).c)^15 →
      ∀ scale, ¬ ∃ᶠ q : ℕ in atTop, ∃ p : FiniteResiduePrime D, p.val = q ∧ cert t scale p) :
    HighFirstCoordinateCut cap D := by
  apply highCut_of_eventualResidueEquations Subtype.val FiniteResidueField B
    (finiteResidue_primes_unbounded D) hB hdeg
  intro t height failure scale
  exact finiteResidue_eventual_equation (scaledPair t scale) B (cert t scale)
    (produce t height failure scale) (exclude t height failure scale)

/-- Match the variables in the four pair charts with the two
coordinates of each scaled addition. -/
def finiteResiduePairAxes : (Fin 4⊕Fin 4) ≃ Fin 4×Fin 2 where
  toFun := Sum.elim (fun i => (i,0)) (fun i => (i,1))
  invFun := fun ij => if ij.2 = 0 then .inl ij.1 else .inr ij.1
  left_inv := by rintro (i | i) <;> simp
  right_inv := by rintro ⟨i,j⟩; fin_cases j <;> simp

theorem finiteResidue_highCut_from_pair_equations {cap D : ℕ}
    (B : ∀ p : FiniteResiduePrime D, MvPolynomial (Fin 4⊕Fin 4) (FiniteResidueField p))
    (hB : ∀ p, B p ≠ 0) (hdeg : ∀ p, (B p).totalDegree ≤ D)
    (vanishes : ∀ t : Fin 4 → Addition, cap < (t 0).c →
      radical (∏ i, (t i).termsProduct)^16 < (∏ i, (t i).c)^15 →
      ∀ scale : Fin 4 → Fin (D+1), ∃ n, ∀ p : FiniteResiduePrime D, n ≤ p.val →
        eval (fun j => (scaledPair t scale (finiteResiduePairAxes j) : FiniteResidueField p)) (B p) = 0) :
    HighFirstCoordinateCut cap D := by
  let C (p : FiniteResiduePrime D) := rename finiteResiduePairAxes (B p)
  refine highCut_of_eventualResidueEquations Subtype.val FiniteResidueField C
    (finiteResidue_primes_unbounded D) (fun p => ?_) (fun p => ?_) (fun t ht hf scale => ?_)
  · exact (rename_eq_zero_iff_of_injective (B p) finiteResiduePairAxes.injective).not.mpr (hB p)
  · exact (totalDegree_rename_le _ _).trans (hdeg p)
  · obtain ⟨n,hn⟩ := vanishes t ht hf scale
    refine ⟨n,fun p hp => ?_⟩
    change eval (fun ij => (scaledPair t scale ij : FiniteResidueField p))
      (rename finiteResiduePairAxes (B p)) = 0
    rw [eval_rename]
    exact hn p hp

#print axioms finiteResidue_primes_unbounded
#print axioms finiteResidue_eventual_equation
#print axioms finiteResidue_highCut
#print axioms finiteResidue_highCut_from_pair_equations

end RadicalMultiplicity
