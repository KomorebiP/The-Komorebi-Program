import RadicalMultiplicity.BelyiArithmetic
import RadicalMultiplicity.HomogeneousCover
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Divisibility and radical support of the reduced marked divisor. -/

namespace RadicalMultiplicity

open Polynomial
open UniqueFactorizationMonoid

set_option autoImplicit false

/-- Inclusion of root sets over an algebraic closure implies divisibility
by a bounded power, even when the first polynomial has multiple roots. -/
theorem dvd_pow_of_root_inclusion {K : Type*} [Field K] [IsAlgClosed K]
    {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0) {n : ℕ} (hn : p.natDegree ≤ n)
    (hroot : ∀ x : K, IsRoot p x → IsRoot q x) : p ∣ q ^ n := by
  classical
  apply ((IsAlgClosed.splits p).dvd_iff_roots_le_roots hp (pow_ne_zero _ hq)).mpr
  rw [roots_pow, Multiset.le_iff_count]
  intro x
  by_cases hx : x ∈ p.roots
  · have hqx : x ∈ q.roots := (mem_roots hq).mpr (hroot x ((mem_roots hp).mp hx))
    have hcount : 1 ≤ q.roots.count x := by
      exact Multiset.count_pos.mpr hqx
    rw [Multiset.count_nsmul]
    calc
      _ ≤ p.roots.card := Multiset.count_le_card _ _
      _ ≤ p.natDegree := card_roots' _
      _ ≤ n := hn
      _ ≤ _ := by simpa using Nat.mul_le_mul_left n hcount
  · simp [Multiset.count_eq_zero_of_notMem hx]

/-- A primitive integral form divides a power of a second form if every
geometric zero of the first is a zero of the second. The degree deficiencies
of the dehomogenizations track the factors at infinity. -/
theorem integral_homogenize_dvd_pow {p q : ℤ[X]} {N D : ℕ}
    (hp : p ≠ 0) (hq : q ≠ 0) (hpp : p.IsPrimitive)
    (hpN : p.natDegree ≤ N) (hqD : q.natDegree ≤ D) (hD : 0 < D)
    (hfinite : ∀ z : AlgebraicClosure ℚ,
      (p.map (Int.castRingHom (AlgebraicClosure ℚ))).IsRoot z →
      (q.map (Int.castRingHom (AlgebraicClosure ℚ))).IsRoot z)
    (hinfty : p.natDegree < N → q.natDegree < D) :
    p.homogenize N ∣ (q.homogenize D) ^ (N + 1) := by
  let k := N + 1
  let K := AlgebraicClosure ℚ
  let i : ℤ →+* ℚ := Int.castRingHom ℚ
  let j : ℚ →+* K := algebraMap ℚ K
  have hcomp : j.comp i = Int.castRingHom K := by ext x; simp [i, j]
  have hinj : Function.Injective (Int.castRingHom K) := Int.cast_injective
  have hpK : p.map (Int.castRingHom K) ≠ 0 := mt (Polynomial.map_eq_zero_iff hinj).mp hp
  have hqK : q.map (Int.castRingHom K) ≠ 0 := mt (Polynomial.map_eq_zero_iff hinj).mp hq
  have hnK : (p.map (Int.castRingHom K)).natDegree ≤ k := by
    rw [natDegree_map_eq_of_injective hinj]
    exact hpN.trans (Nat.le_succ _)
  have hdK := dvd_pow_of_root_inclusion hpK hqK hnK hfinite
  have hdQ : p.map i ∣ (q ^ k).map i := (map_dvd_map' j).mp (by
    rw [map_map, map_map, hcomp, Polynomial.map_pow]
    exact hdK)
  obtain ⟨u, hu⟩ := (hpp.dvd_iff_fraction_map_dvd_fraction_map ℚ).mpr hdQ
  have hu0 : u ≠ 0 := fun hz => (pow_ne_zero k hq) (by rw [hu, hz, mul_zero])
  have hN : N ≤ k * D := by
    have hz := Nat.mul_le_mul_left k (show 1 ≤ D from hD)
    rw [mul_one] at hz
    exact (Nat.le_succ N).trans hz
  have hgap : N - p.natDegree ≤ k * (D - q.natDegree) := by
    by_cases hp' : p.natDegree = N
    · simp [hp']
    · have hd : 1 ≤ D - q.natDegree := Nat.sub_pos_of_lt (hinfty (lt_of_le_of_ne hpN hp'))
      have hz := Nat.mul_le_mul_left k hd
      rw [mul_one] at hz
      exact ((Nat.sub_le _ _).trans (Nat.le_succ N)).trans hz
  have hude : u.natDegree ≤ k * D - N := by
    have hdeg := congrArg natDegree hu
    rw [natDegree_pow, natDegree_mul hp hu0] at hdeg
    rw [Nat.mul_sub_left_distrib] at hgap
    have hweighted := Nat.mul_le_mul_left k hqD
    omega
  have hhpow (a : ℕ) : (q ^ a).homogenize (a * D) = (q.homogenize D) ^ a := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [pow_succ, Nat.succ_mul, homogenize_mul _ _ (by
        rw [natDegree_pow]
        exact Nat.mul_le_mul_left _ hqD) hqD, ih, ← pow_succ]
  refine ⟨u.homogenize (k * D - N), ?_⟩
  calc
    _ = (q ^ k).homogenize (k * D) := (hhpow k).symm
    _ = (p * u).homogenize (N + (k * D - N)) := by rw [hu, Nat.add_sub_of_le hN]
    _ = _ := homogenize_mul _ _ hpN hude

/-- Apply integral divisibility to the primitive part. The only additional
primes of an evaluation come from the content of the original form. -/
theorem radical_of_homogeneous_content {p q : ℤ[X]} {N D k : ℕ} (hk : 0 < k)
    (hd : p.primPart.homogenize N ∣ (q.homogenize D) ^ k)
    (x : Fin 2 → ℤ) (hx : (q.homogenize D).eval x ≠ 0) :
    radical ((p.homogenize N).eval x).natAbs ∣
      p.content.natAbs * ((q.homogenize D).eval x).natAbs := by
  have he : (p.homogenize N).eval x = p.content * (p.primPart.homogenize N).eval x := by
    nth_rw 1 [p.eq_C_content_mul_primPart]
    rw [homogenize_C_mul, map_mul, MvPolynomial.eval_C]
  have hval := map_dvd (MvPolynomial.eval x) hd
  rw [map_pow] at hval
  have r := radical_dvd_radical (Int.natAbs_dvd_natAbs.mpr hval)
    (Int.natAbs_ne_zero.mpr (pow_ne_zero k hx))
  rw [Int.natAbs_pow, radical_pow _ hk.ne'] at r
  rw [he, Int.natAbs_mul]
  exact radical_mul_dvd.trans (Nat.mul_dvd_mul radical_dvd_self (r.trans radical_dvd_self))

/-- Geometric coverage by a reduced form controls the prime support of the
original integral evaluation. The coefficient factor is exactly the
content of the original form. -/
theorem radical_of_covered_homogeneous_zeros {p q : ℤ[X]} {N D : ℕ}
    (_hp : p ≠ 0) (hq : q ≠ 0) (hpN : p.natDegree ≤ N) (hqD : q.natDegree ≤ D) (hD : 0 < D)
    (hfinite : ∀ z : AlgebraicClosure ℚ,
      (p.map (Int.castRingHom (AlgebraicClosure ℚ))).IsRoot z →
      (q.map (Int.castRingHom (AlgebraicClosure ℚ))).IsRoot z)
    (hinfty : p.natDegree < N → q.natDegree < D)
    (x : Fin 2 → ℤ) (hx : (q.homogenize D).eval x ≠ 0) :
    radical ((p.homogenize N).eval x).natAbs ∣
      p.content.natAbs * ((q.homogenize D).eval x).natAbs := by
  refine radical_of_homogeneous_content (Nat.succ_pos N) ?_ x hx
  refine integral_homogenize_dvd_pow p.primPart_ne_zero hq p.isPrimitive_primPart
    (p.natDegree_primPart.symm ▸ hpN) hqD hD ?_ ?_
  · intro z hz
    apply hfinite
    change (p.map (Int.castRingHom (AlgebraicClosure ℚ))).eval z = 0
    change (p.primPart.map (Int.castRingHom (AlgebraicClosure ℚ))).eval z = 0 at hz
    nth_rw 1 [p.eq_C_content_mul_primPart]
    rw [Polynomial.map_mul, eval_mul, hz, mul_zero]
  · simpa only [p.natDegree_primPart] using hinfty

/-- Dehomogenize a binary form at its second coordinate. -/
noncomputable def dehomogenize {R : Type*} [CommSemiring R]
    (P : MvPolynomial (Fin 2) R) : R[X] := MvPolynomial.aeval ![X, 1] P

theorem dehomogenize_natDegree_le {R : Type*} [CommSemiring R]
    {P : MvPolynomial (Fin 2) R} {N : ℕ} (hP : P.IsHomogeneous N) :
    (dehomogenize P).natDegree ≤ N := by
  classical
  have hm (m : Fin 2 →₀ ℕ) (h : m ∈ P.support) : m 0 ≤ N := by
    have hh := hP.degree_eq_sum_deg_support h
    change N = m.sum (fun _ e => e) at hh
    rw [Finsupp.sum_fintype m (fun _ e => e) (fun _ => rfl), Fin.sum_univ_two] at hh
    omega
  unfold dehomogenize
  rw [P.as_sum]
  simp only [map_sum]
  apply natDegree_sum_le_of_forall_le
  intro m h
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [show (![X, 1] : Fin 2 → R[X]) 0 = X by rfl,
    show (![X, 1] : Fin 2 → R[X]) 1 = 1 by rfl, one_pow, mul_one,
    ← C_eq_algebraMap, C_mul_X_pow_eq_monomial]
  exact (natDegree_monomial_le _).trans (hm m h)

/-- The sum of the absolute values of the integral coefficients. -/
noncomputable def coefficientL1 {σ : Type*} (P : MvPolynomial σ ℤ) : ℕ :=
  ∑ m ∈ P.support, (P.coeff m).natAbs

/-- The coefficient-sum estimate for an evaluation of an integral binary form. -/
theorem binary_eval_natAbs_le {P : MvPolynomial (Fin 2) ℤ} {d : ℕ}
    (hP : P.IsHomogeneous d) (x : Fin 2 → ℤ) :
    (P.eval x).natAbs ≤ coefficientL1 P * (max (x 0).natAbs (x 1).natAbs) ^ d := by
  classical
  rw [coefficientL1, Finset.sum_mul]
  have he : P.eval x = ∑ m ∈ P.support, P.coeff m * (x 0 ^ m 0 * x 1 ^ m 1) := by
    rw [MvPolynomial.eval_eq']
    simp only [Fin.prod_univ_two]
  rw [he]
  apply (Int.natAbs_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro m hm
  have hd := hP.degree_eq_sum_deg_support hm
  change d = m.sum (fun _ e => e) at hd
  rw [Finsupp.sum_fintype m (fun _ e => e) (fun _ => rfl), Fin.sum_univ_two] at hd
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow, hd, pow_add]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.pow_le_pow_left (le_max_left (x 0).natAbs (x 1).natAbs) _)
    (Nat.pow_le_pow_left (le_max_right (x 0).natAbs (x 1).natAbs) _))

/-- The coefficient content of a homogeneous integral binary form, via the
polynomial with the same coefficients on the finite affine chart. -/
noncomputable def binaryContent (P : MvPolynomial (Fin 2) ℤ) : ℤ :=
  (dehomogenize P).content

theorem binaryContent_pos {P : MvPolynomial (Fin 2) ℤ} {N : ℕ}
    (hP : P.IsHomogeneous N) (hp : P ≠ 0) : 0 < (binaryContent P).natAbs := by
  apply Int.natAbs_pos.mpr
  intro h
  have hzero : dehomogenize P = 0 := Polynomial.content_eq_zero_iff.mp h
  exact hp (by rw [← homogenize_eq_of_isHomogeneous hP (rfl : dehomogenize P = _),
    hzero, homogenize_zero])

theorem coefficientL1_pos {σ : Type*} {P : MvPolynomial σ ℤ} (hP : P ≠ 0) :
    0 < coefficientL1 P := by
  classical
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hP
  exact (Int.natAbs_pos.mpr (MvPolynomial.mem_support_iff.mp hm)).trans_le
    (Finset.single_le_sum (f := fun m => (P.coeff m).natAbs) (fun _ _ => Nat.zero_le _) hm)

/-- Over the integers, geometric coverage of a homogeneous binary form
gives the prime-support statement needed in the Belyi radical transfer. -/
theorem radical_of_binary_zero_cover {P Q : MvPolynomial (Fin 2) ℤ} {N D : ℕ}
    (hP : P.IsHomogeneous N) (hQ : Q.IsHomogeneous D) (hp : P ≠ 0) (hq : Q ≠ 0) (hD : 0 < D)
    (hcover : ∀ v : Fin 2 → AlgebraicClosure ℚ, v ≠ 0 →
      P.eval₂ (Int.castRingHom (AlgebraicClosure ℚ)) v = 0 →
      Q.eval₂ (Int.castRingHom (AlgebraicClosure ℚ)) v = 0)
    (x : Fin 2 → ℤ) (hx : Q.eval x ≠ 0) :
    radical (P.eval x).natAbs ∣ (binaryContent P).natAbs * (Q.eval x).natAbs := by
  let p := dehomogenize P
  let q := dehomogenize Q
  let j := Int.castRingHom (AlgebraicClosure ℚ)
  have heP : p.homogenize N = P := homogenize_eq_of_isHomogeneous hP rfl
  have heQ : q.homogenize D = Q := homogenize_eq_of_isHomogeneous hQ rfl
  have hp0 : p ≠ 0 := fun h => hp (by rw [← heP, h, homogenize_zero])
  have hq0 : q ≠ 0 := fun h => hq (by rw [← heQ, h, homogenize_zero])
  have hpN := dehomogenize_natDegree_le hP
  have hqD := dehomogenize_natDegree_le hQ
  have hfinite (z : AlgebraicClosure ℚ) : (p.map j).IsRoot z → (q.map j).IsRoot z := by
    intro hz
    let v : Fin 2 → AlgebraicClosure ℚ := ![z, 1]
    have hv : v ≠ 0 := fun h => one_ne_zero (congrFun h 1)
    have h1 : v 1 = 1 := rfl
    have hb : P.eval₂ j v = 0 := by
      rw [← heP, eval₂_homogenize_of_eq_one hpN j v h1, ← eval_map]
      exact hz
    have hc := hcover v hv hb
    rw [← heQ, eval₂_homogenize_of_eq_one hqD j v h1, ← eval_map] at hc
    exact hc
  have hinf : p.natDegree < N → q.natDegree < D := by
    intro hp'
    let v : Fin 2 → AlgebraicClosure ℚ := ![1, 0]
    have hv : v ≠ 0 := fun h => one_ne_zero (congrFun h 0)
    have hcP : P.eval₂ j v = j (p.coeff N) := by
      rw [← heP, MvPolynomial.eval₂_eq_eval_map, ← homogenize_map, eval_homogenize_infinity, coeff_map]
    have hcQ : Q.eval₂ j v = j (q.coeff D) := by
      rw [← heQ, MvPolynomial.eval₂_eq_eval_map, ← homogenize_map, eval_homogenize_infinity, coeff_map]
    have hzero := hcover v hv (by rw [hcP, coeff_eq_zero_of_natDegree_lt hp', map_zero])
    rw [hcQ] at hzero
    refine lt_of_le_of_ne hqD fun he => ?_
    exact leadingCoeff_ne_zero.mpr hq0 (by rw [leadingCoeff, he]; exact (map_eq_zero_iff _ Int.cast_injective).mp hzero)
  have h := radical_of_covered_homogeneous_zeros hp0 hq0 hpN hqD hD hfinite hinf x
    (by simpa only [heQ] using hx)
  simpa only [heP, heQ, binaryContent, ← show p = dehomogenize P from rfl] using h

end RadicalMultiplicity
