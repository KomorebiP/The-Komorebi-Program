import KummerFibers
import Belyi.CurveField.RiemannRochSpace
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free

/-! Genus and the canonical-divisor hypothesis for the normalized
power curve. Genus is measured over the full field of constants. -/

namespace RadicalMultiplicity

open Belyi.CurveField Polynomial Module

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [IsCurveField K]

/-- Coefficients of the regular differentials in the basis (dt).
Regularity at every place is the defining condition of (L(K_t)).
Scalars are taken in the full constant field of the function field. -/
def regularDifferentialCoefficients (t : K) :
    Submodule (algebraicClosure ℚ K) K where
  carrier := Divisor.L (Divisor.canonicalDiv t)
  zero_mem' := (Divisor.L _).zero_mem
  add_mem' := (Divisor.L _).add_mem
  smul_mem' c a ha := by
    change a ∈ Divisor.L (Divisor.canonicalDiv t) at ha
    change (c:K)*a ∈ Divisor.L _
    rw [Divisor.mem_L] at ha ⊢
    rcases ha with rfl | ha
    · exact Or.inl (mul_zero _)
    by_cases hc : (c:K) = 0
    · exact Or.inl (by rw [hc,zero_mul])
    by_cases hz : a = 0
    · exact Or.inl (by rw [hz,mul_zero])
    refine Or.inr fun P => ?_
    have hconst : IsAlgebraic ℚ (c:K) := mem_algebraicClosure_iff.mp c.property
    rw [P.ord_mul hc hz,P.ord_eq_zero_of_isAlgebraic hconst,zero_add]
    exact ha P

/-- The genus of the regular proper function-field model via
its space of regular differentials over the constant field. -/
def functionFieldGenus (t : K) : ℕ :=
  Module.finrank (algebraicClosure ℚ K) (regularDifferentialCoefficients t)

theorem ell_canonical_eq_const_mul_genus (t : K) :
    Divisor.ell (Divisor.canonicalDiv t) =
      Divisor.ell (0 : Divisor K) * functionFieldGenus t := by
  rw [Divisor.ell_zero,← algebraicClosure_toSubalgebra]
  change Module.finrank ℚ (regularDifferentialCoefficients t) =
    Module.finrank ℚ (algebraicClosure ℚ K) *
      Module.finrank (algebraicClosure ℚ K) (regularDifferentialCoefficients t)
  letI : Module.Free (algebraicClosure ℚ K) (regularDifferentialCoefficients t) :=
    Module.Free.of_divisionRing _ _
  exact (Module.finrank_mul_finrank ℚ (algebraicClosure ℚ K) _).symm

/-- The dimension of the space of regular differentials is
independent of the separating parameter used to represent it. -/
theorem functionFieldGenus_eq {t u : K} (ht : Transcendental ℚ t) (hu : Transcendental ℚ u) :
    functionFieldGenus t = functionFieldGenus u := by
  obtain ⟨g,hg,eq⟩ := Divisor.exists_canonicalDiv_eq_add_div ht hu
  have h := Divisor.ell_add_div (Divisor.canonicalDiv u) hg
  rw [← eq,ell_canonical_eq_const_mul_genus,ell_canonical_eq_const_mul_genus] at h
  exact Nat.eq_of_mul_eq_mul_left Divisor.ell_zero_pos h

/-- The degree condition in the count follows from genus at least
two once the canonical degree is even. The dimension bound here
is the divisor-space inequality over the full constant field. -/
theorem canonical_degree_ge_two_of_genus (t : K)
    (he : Even (Divisor.canonicalDiv t).deg) (hg : 2 ≤ functionFieldGenus t) :
    2 ≤ (Divisor.canonicalDiv t).deg := by
  have h := Divisor.ell_le_max (Divisor.canonicalDiv t)
  have h0 : 0 < Divisor.ell (0 : Divisor K) := Divisor.ell_zero_pos
  have h₂ := Nat.mul_le_mul_left (Divisor.ell (0 : Divisor K)) hg
  rw [ell_canonical_eq_const_mul_genus] at h
  have h₂' : ((Divisor.ell (0 : Divisor K):ℕ):ℤ)*2 ≤
      ((Divisor.ell (0 : Divisor K):ℕ):ℤ)*functionFieldGenus t := by exact_mod_cast h₂
  have h0' : (0:ℤ) < (Divisor.ell (0 : Divisor K):ℕ) := by exact_mod_cast h0
  rw [Nat.cast_mul] at h
  obtain ⟨k,hk⟩ := he
  rcases le_total (0:ℤ) ((Divisor.canonicalDiv t).deg+Divisor.ell (0 : Divisor K)) with hm | hm
  · rw [max_eq_right hm] at h
    omega
  · rw [max_eq_left hm] at h
    omega

private theorem even_powerCurveCanonical (m d : ℕ) :
    Even ((m:ℤ)*((d:ℤ)-1)-(d:ℤ)-(Nat.gcd m d:ℕ)) := by
  have hdvd : 2 ∣ Nat.gcd m d ↔ 2 ∣ m ∧ 2 ∣ d := Nat.dvd_gcd_iff
  rw [Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero] at hdvd
  rw [Int.even_iff]
  have hm : (m:ℤ) % 2 = ((m%2:ℕ):ℤ) := by omega
  have hd : (d:ℤ) % 2 = ((d%2:ℕ):ℤ) := by omega
  have hgd : ((Nat.gcd m d:ℕ):ℤ) % 2 = ((Nat.gcd m d%2:ℕ):ℤ) := by omega
  rw [Int.sub_emod, Int.sub_emod ((m:ℤ)*((d:ℤ)-1)),Int.mul_emod,
    Int.sub_emod (d:ℤ),hm,hd,hgd]
  have hₘ : m%2 = 0 ∨ m%2 = 1 := by omega
  have h_d : d%2 = 0 ∨ d%2 = 1 := by omega
  rcases hₘ with hₘ | hₘ <;> rcases h_d with h_d | h_d <;>
    have h_g : Nat.gcd m d%2 = if m%2=0 ∧ d%2=0 then 0 else 1 := by
      split <;> omega
  all_goals simp [hₘ,h_d,h_g]

abbrev GenusPowerField (m : ℕ) (f : ℚ[X]) := AdjoinRoot (powerCurveEquation m f)

variable {m : ℕ} {f : ℚ[X]} [Fact (Irreducible (powerCurveEquation m f))]

local instance : IsCurveField (RatFunc ℚ) := ratFunc_rationalGenerator.isCurveField

local instance : CharZero (GenusPowerField m f) :=
  charZero_of_injective_algebraMap (algebraMap (RatFunc ℚ) (GenusPowerField m f)).injective

local instance : FiniteDimensional (RatFunc ℚ) (GenusPowerField m f) :=
  (AdjoinRoot.powerBasis (Fact.out : Irreducible (powerCurveEquation m f)).ne_zero).finite

local instance : IsCurveField (GenusPowerField m f) :=
  isCurveField_of_finite (RatFunc ℚ) (GenusPowerField m f)

/-- The genus assumption of the superelliptic theorem supplies the
canonical-degree hypothesis of the verified normalized point count. -/
theorem powerCurve_canonical_degree_of_genus
    (hm : 0 < m) (hf : f.Monic) (hd : 0 < f.natDegree) (hsq : Squarefree f)
    (hg : 2 ≤ functionFieldGenus (algebraMap (RatFunc ℚ) (GenusPowerField m f) RatFunc.X)) :
    2 ≤ (Divisor.canonicalDiv (algebraMap (RatFunc ℚ) (GenusPowerField m f) RatFunc.X)).deg := by
  apply canonical_degree_ge_two_of_genus _ _ hg
  rw [powerCurve_canonical_degree hm hf hd hsq]
  exact even_powerCurveCanonical m f.natDegree

open UniqueFactorizationMonoid in
/-- The normalized point-count bound with the genus hypothesis of the
manuscript, expressed as a space of regular differentials. -/
theorem powerCurve_normalized_count_of_genus_cut {F : ℤ[X]} {m : ℕ}
    [Fact (Irreducible (powerCurveEquation m (F.map (Int.castRingHom ℚ))))]
    (hm : 0 < m) (hF : F.Monic) (hd : 0 < F.natDegree)
    (hsq : Squarefree (F.map (Int.castRingHom ℚ)))
    (hg : 2 ≤ functionFieldGenus (algebraMap (RatFunc ℚ)
      (GenusPowerField m (F.map (Int.castRingHom ℚ))) RatFunc.X))
    {p : MvPolynomial (Fin 1) ℚ} (hp : p ≠ 0)
    (hcut : ∀ x : ℚ, clearedValue F x ≠ 0 →
      Real.log ((radical (x.den * (clearedValue F x).natAbs) : ℕ) : ℝ) <
        ((F.natDegree : ℝ) - 1 - 1 / (16 * (m : ℝ))) * rationalHeight x →
      MvPolynomial.eval (fun _ => x) p = 0) :
    ENat.card {Q : QbarPoint (GenusPowerField m (F.map (Int.castRingHom ℚ))) // Q.deg = 1} ≤
      (m * (p.totalDegree + (2 * monicCoefficientSize F + 1) * monicCoefficientSize F) +
        Nat.gcd m F.natDegree : ℕ) := by
  have hd' : 0 < (F.map (Int.castRingHom ℚ)).natDegree := by
    rwa [Polynomial.natDegree_map_eq_of_injective Int.cast_injective]
  exact powerCurve_normalized_count_of_canonical_cut hm hF hd hsq
    (powerCurve_canonical_degree_of_genus hm (hF.map _) hd' hsq hg) hp hcut

#print axioms functionFieldGenus_eq
#print axioms powerCurve_canonical_degree_of_genus
#print axioms powerCurve_normalized_count_of_genus_cut

end
end RadicalMultiplicity
