import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.RingTheory.Adjoin.Polynomial.Basic

/-! The degree of the projection of a squarefree superelliptic curve. -/

namespace RadicalMultiplicity

open Polynomial

set_option autoImplicit false

noncomputable def powerCurveEquation {k : Type*} [Field k] (m : ℕ) (f : k[X]) : (RatFunc k)[X] :=
  X ^ m - C (algebraMap k[X] (RatFunc k) f)

/-- A simple factor of `f` is an Eisenstein prime for `Y^m - f(X)`.
Gauss's lemma gives irreducibility over the rational function field. -/
theorem powerCurveEquation_irreducible {k : Type*} [Field k]
    {m : ℕ} (hm : 0 < m) {f : k[X]} (hf : 0 < f.natDegree) (hsq : Squarefree f) :
    Irreducible (powerCurveEquation m f) := by
  have hnu : ¬ IsUnit f := by
    intro h
    exact hf.ne' (natDegree_eq_zero_of_isUnit h)
  obtain ⟨u, hu, huf⟩ := WfDvdMonoid.exists_irreducible_factor hnu hsq.ne_zero
  let P : Ideal k[X] := Ideal.span {u}
  have hP : P.IsPrime := (Ideal.span_singleton_prime hu.ne_zero).2 hu.prime
  let g : (k[X])[X] := X ^ m - C f
  have hg : g.Monic := monic_X_pow_sub_C _ hm.ne'
  have hd : g.degree = m := by rw [degree_eq_natDegree hg.ne_zero, natDegree_X_pow_sub_C]
  have hirr : Irreducible g := by
    apply irreducible_of_eisenstein_criterion hP _ _ _ _ hg.isPrimitive
    · rw [hg.leadingCoeff]
      exact fun h => hP.ne_top ((Ideal.eq_top_iff_one P).mpr h)
    · intro i hi
      rw [hd] at hi
      have hi' : i < m := WithBot.coe_lt_coe.mp hi
      change (X ^ m - C f : (k[X])[X]).coeff i ∈ P
      simp only [coeff_sub, coeff_X_pow, ite_eq_right (fun h => (ne_of_lt hi') h), zero_sub]
      by_cases h0 : i = 0
      · simp only [h0, coeff_C_zero, P, Ideal.mem_span_singleton, dvd_neg]
        exact huf
      · simp [coeff_C, h0]
    · rwa [hd, Nat.cast_pos]
    · change (X ^ m - C f : (k[X])[X]).coeff 0 ∉ P ^ 2
      change (X ^ m - C f : (k[X])[X]).coeff 0 ∉ (Ideal.span {u}) ^ 2
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, pow_two]
      simp only [coeff_sub, coeff_X_pow, ite_eq_right (Nat.ne_of_lt hm), coeff_C_zero, zero_sub, dvd_neg]
      exact fun h => hu.not_isUnit (hsq u h)
  have hmap := (hg.irreducible_iff_irreducible_map_fraction_map (K := RatFunc k)).mp hirr
  simpa [g, powerCurveEquation] using hmap

/-- The algebra obtained by adjoining the y-coordinate has degree `m`
over the x-line. For squarefree nonconstant `f` it is a field. -/
theorem powerCurveField_finrank {k : Type*} [Field k] {m : ℕ} (hm : 0 < m) (f : k[X]) :
    Module.finrank (RatFunc k) (AdjoinRoot (powerCurveEquation m f)) = m := by
  have hg : (powerCurveEquation m f).Monic := monic_X_pow_sub_C _ hm.ne'
  let pb := AdjoinRoot.powerBasis' hg
  exact pb.finrank.trans (show (powerCurveEquation m f).natDegree = m from natDegree_X_pow_sub_C)

theorem powerCurveField_root {k : Type*} [Field k] (m : ℕ) (f : k[X]) :
    (AdjoinRoot.root (powerCurveEquation m f)) ^ m =
      algebraMap (RatFunc k) (AdjoinRoot (powerCurveEquation m f))
        (algebraMap k[X] (RatFunc k) f) := by
  have h := AdjoinRoot.eval₂_root (powerCurveEquation m f)
  conv at h => lhs; arg 3; rw [powerCurveEquation]
  simpa only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero, AdjoinRoot.algebraMap_eq] using h

/-- The y-coordinate generates the quotient algebra over the x-line. -/
theorem powerCurveField_adjoin_root {k : Type*} [Field k] (m : ℕ) (f : k[X]) :
    Algebra.adjoin (RatFunc k) {AdjoinRoot.root (powerCurveEquation m f)} = ⊤ := by
  apply top_unique
  intro z _
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
  rw [← AdjoinRoot.aeval_eq]
  exact Polynomial.aeval_mem_adjoin_singleton _ _

end RadicalMultiplicity
