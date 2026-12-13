import RadicalMultiplicity.BelyiFactors

/-! Integral bounded-degree identities for a pair with no common projective zero. -/

namespace RadicalMultiplicity

open Polynomial MvPolynomial

set_option autoImplicit false

private theorem coprime_of_no_common_root {K : Type*} [Field K] [IsAlgClosed K]
    {u v : K[X]} (hroot : ∀ z, u.eval z = 0 → v.eval z ≠ 0) : IsCoprime u v := by
  classical
  rw [← EuclideanDomain.gcd_isUnit_iff, Polynomial.isUnit_iff_degree_eq_zero]
  by_contra h
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ h
  obtain ⟨a, ha⟩ := EuclideanDomain.gcd_dvd_left u v
  obtain ⟨b, hb⟩ := EuclideanDomain.gcd_dvd_right u v
  change _ = 0 at hz
  exact hroot z (by rw [ha, Polynomial.eval_mul, hz, zero_mul])
    (by rw [hb, Polynomial.eval_mul, hz, zero_mul])

private theorem bounded_bezout {u v t : ℚ[X]} {n : ℕ} (hn : 0 < n)
    (hu : u.natDegree = n) (hv : v.natDegree ≤ n) (ht : t.natDegree ≤ n - 1 + n)
    (hcop : IsCoprime u v) :
    ∃ a b : ℚ[X], a.natDegree ≤ n - 1 ∧ b.natDegree ≤ n - 1 ∧ a * u + b * v = t := by
  obtain ⟨a₀, b₀, h₀⟩ := hcop
  let b := (b₀ * t) % u
  let a := a₀ * t + ((b₀ * t) / u) * v
  have hbd : b.natDegree ≤ n - 1 := by
    have h := Polynomial.natDegree_mod_lt (b₀ * t) (show u.natDegree ≠ 0 by rw [hu]; exact hn.ne')
    change b.natDegree < u.natDegree at h
    omega
  have he : a * u + b * v = t := by
    calc
      _ = (a₀ * u) * t + (b + (b₀ * t) / u * u) * v := by unfold a; ring
      _ = (a₀ * u + b₀ * v) * t := by rw [show b + (b₀ * t) / u * u = b₀ * t from EuclideanDomain.mod_add_div' ..]; ring
      _ = t := by rw [h₀, one_mul]
  have had : a.natDegree ≤ n - 1 := by
    by_cases ha : a = 0
    · simp [ha]
    have hu0 : u ≠ 0 := by rintro rfl; simp at hu; omega
    have hdu : (a * u).natDegree ≤ n - 1 + n := by
      rw [show a * u = t - b * v by rw [← he]; ring]
      exact (natDegree_sub_le _ _).trans (max_le ht
        ((natDegree_mul_le).trans (Nat.add_le_add hbd hv)))
    rw [natDegree_mul ha hu0, hu] at hdu
    omega
  exact ⟨a, b, had, hbd, he⟩

private theorem rational_binary_bezout {U V : MvPolynomial (Fin 2) ℚ} {n : ℕ}
    (hn : 0 < n) (hU : U.IsHomogeneous n) (hV : V.IsHomogeneous n)
    (hroot : ∀ x : Fin 2 → AlgebraicClosure ℚ, x ≠ 0 →
      U.eval₂ (algebraMap ℚ (AlgebraicClosure ℚ)) x = 0 →
      V.eval₂ (algebraMap ℚ (AlgebraicClosure ℚ)) x ≠ 0)
    (i : Fin 2) : ∃ A B : MvPolynomial (Fin 2) ℚ,
      A.IsHomogeneous (n - 1) ∧ B.IsHomogeneous (n - 1) ∧
      A * U + B * V = MvPolynomial.X i ^ (2 * n - 1) := by
  let u := dehomogenize U
  let v := dehomogenize V
  let j := algebraMap ℚ (AlgebraicClosure ℚ)
  have hu := dehomogenize_natDegree_le hU
  have hv := dehomogenize_natDegree_le hV
  have heU : u.homogenize n = U := homogenize_eq_of_isHomogeneous hU rfl
  have heV : v.homogenize n = V := homogenize_eq_of_isHomogeneous hV rfl
  have hfinite (z : AlgebraicClosure ℚ) : (u.map j).eval z = 0 → (v.map j).eval z ≠ 0 := by
    let x : Fin 2 → AlgebraicClosure ℚ := ![z, 1]
    have hx : x ≠ 0 := fun h => one_ne_zero (congrFun h 1)
    have h := hroot x hx
    rw [← heU, ← heV, eval₂_homogenize_of_eq_one hu j x (by rfl),
      eval₂_homogenize_of_eq_one hv j x (by rfl), ← Polynomial.eval_map, ← Polynomial.eval_map] at h
    exact h
  have htop : u.natDegree = n ∨ v.natDegree = n := by
    by_contra! hne
    let x : Fin 2 → AlgebraicClosure ℚ := ![1, 0]
    have hx : x ≠ 0 := fun h => one_ne_zero (congrFun h 0)
    have h := hroot x hx
    rw [← heU, ← heV, MvPolynomial.eval₂_eq_eval_map, MvPolynomial.eval₂_eq_eval_map,
      ← homogenize_map, ← homogenize_map,
      eval_homogenize_infinity, eval_homogenize_infinity, Polynomial.coeff_map, Polynomial.coeff_map,
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_ne hu hne.1),
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_ne hv hne.2), map_zero] at h
    exact (h rfl) rfl
  have hcop : IsCoprime u v := (isCoprime_map j).mp (coprime_of_no_common_root hfinite)
  let t : ℚ[X] := if i = 0 then Polynomial.X ^ (2 * n - 1) else 1
  have hj : n - 1 + n = 2 * n - 1 := by omega
  have ht : t.natDegree ≤ n - 1 + n := by dsimp [t]; split <;> simp [hj]
  obtain ⟨a, b, ha, hb, he⟩ : ∃ a b : ℚ[X], a.natDegree ≤ n - 1 ∧ b.natDegree ≤ n - 1 ∧
      a * u + b * v = t := by
    rcases htop with hd | hd
    · exact bounded_bezout hn hd hv ht hcop
    · obtain ⟨b, a, hb, ha, he⟩ := bounded_bezout hn hd hu ht hcop.symm
      exact ⟨a, b, ha, hb, (add_comm _ _).trans he⟩
  refine ⟨a.homogenize (n-1), b.homogenize (n-1), isHomogeneous_homogenize _,
    isHomogeneous_homogenize _, ?_⟩
  rw [← heU, ← heV, ← homogenize_mul _ _ ha hu, ← homogenize_mul _ _ hb hv,
    ← homogenize_add, he, hj]
  fin_cases i
  · simp [t, homogenize_X_pow]
  · simp [t]

set_option maxHeartbeats 500000 in
/-- Bounded-degree integral Bézout identities at the two coordinate powers.
The positive common multiplier can be used in the height comparison. -/
theorem binary_bezout {U V : MvPolynomial (Fin 2) ℤ} {n : ℕ}
    (hn : 0 < n) (hU : U.IsHomogeneous n) (hV : V.IsHomogeneous n)
    (hroot : ∀ x : Fin 2 → AlgebraicClosure ℚ, x ≠ 0 →
      U.eval₂ (Int.castRingHom (AlgebraicClosure ℚ)) x = 0 →
      V.eval₂ (Int.castRingHom (AlgebraicClosure ℚ)) x ≠ 0) :
    ∃ (Δ : ℕ) (A B : Fin 2 → MvPolynomial (Fin 2) ℤ), 0 < Δ ∧
      ∀ i, (A i).IsHomogeneous (n-1) ∧ (B i).IsHomogeneous (n-1) ∧
        A i * U + B i * V = MvPolynomial.C (Δ : ℤ) * MvPolynomial.X i ^ (2*n-1) := by
  classical
  let j := Int.castRingHom ℚ
  have hcomp : (algebraMap ℚ (AlgebraicClosure ℚ)).comp j = Int.castRingHom (AlgebraicClosure ℚ) := by
    ext z; simp [j]
  have hi (i : Fin 2) : ∃ (c : ℤ) (P Q : MvPolynomial (Fin 2) ℤ), c ≠ 0 ∧
      P.IsHomogeneous (n-1) ∧ Q.IsHomogeneous (n-1) ∧
      P * U + Q * V = MvPolynomial.C c * MvPolynomial.X i ^ (2*n-1) := by
    obtain ⟨a, b, ha, hb, h⟩ := rational_binary_bezout hn (hU.map j) (hV.map j) (by
      intro x hx
      simpa only [MvPolynomial.eval₂_map, hcomp] using hroot x hx) i
    let p : Fin 2 → MvPolynomial (Fin 2) ℚ := ![a, b]
    have hp (j : Fin 2) : (p j).IsHomogeneous (n-1) := by fin_cases j <;> assumption
    obtain ⟨c, q, hc, hq, eq⟩ := clearHomogeneousPair p hp
    refine ⟨c, q 0, q 1, hc, hq 0, hq 1, ?_⟩
    apply MvPolynomial.map_injective j Int.cast_injective
    simp only [map_add, map_mul, MvPolynomial.map_C, map_pow, MvPolynomial.map_X,
      show MvPolynomial.map j (q 0) = MvPolynomial.C (c : ℚ) * a from eq 0,
      show MvPolynomial.map j (q 1) = MvPolynomial.C (c : ℚ) * b from eq 1]
    rw [mul_assoc, mul_assoc, ← mul_add, h]
    rfl
  choose c P Q hc hP hQ he using hi
  let D := c 0 ^ 2 * c 1 ^ 2
  have hD : 0 < D := mul_pos (sq_pos_of_ne_zero (hc 0)) (sq_pos_of_ne_zero (hc 1))
  let w : Fin 2 → ℤ := ![c 0 * c 1 ^ 2, c 0 ^ 2 * c 1]
  refine ⟨D.natAbs, fun i => MvPolynomial.C (w i) * P i, fun i => MvPolynomial.C (w i) * Q i,
    Int.natAbs_pos.mpr hD.ne', fun i => ⟨(hP i).C_mul _, (hQ i).C_mul _, ?_⟩⟩
  have hw : w i * c i = D := by fin_cases i <;> dsimp [w, D] <;> ring
  rw [mul_assoc, mul_assoc, ← mul_add, he, ← mul_assoc, ← MvPolynomial.C_mul, hw, Int.natAbs_of_nonneg hD.le]

/-- The geometric condition on a binary pair gives the uniform lower height
comparison after cancellation of any common divisor of its coordinates. -/
theorem binary_heightSize_lower {U V : MvPolynomial (Fin 2) ℤ} {n : ℕ}
    (hn : 0 < n) (hU : U.IsHomogeneous n) (hV : V.IsHomogeneous n)
    (hroot : ∀ x : Fin 2 → AlgebraicClosure ℚ, x ≠ 0 →
      U.eval₂ (Int.castRingHom (AlgebraicClosure ℚ)) x = 0 →
      V.eval₂ (Int.castRingHom (AlgebraicClosure ℚ)) x ≠ 0) :
    ∃ K : ℕ, 0 < K ∧ ∀ (x : Fin 2 → ℤ) (u v : ℤ) (g : ℕ),
      IsCoprime (x 0) (x 1) → U.eval x = (g : ℤ) * u → V.eval x = (g : ℤ) * v →
      max (x 0).natAbs (x 1).natAbs ^ n ≤ K * max u.natAbs v.natAbs := by
  obtain ⟨Δ, A, B, hΔ, h⟩ := binary_bezout hn hU hV hroot
  let k (i : Fin 2) := coefficientL1 (A i) + coefficientL1 (B i)
  let K := max 1 (max (k 0) (k 1))
  refine ⟨K, Nat.zero_lt_one.trans_le (le_max_left ..), ?_⟩
  intro x u v g hp hu hv
  have he (i : Fin 2) : (Δ : ℤ) * (x i) ^ (2*n-1) =
      (A i).eval x * ((g : ℤ) * u) + (B i).eval x * ((g : ℤ) * v) := by
    have hx := congrArg (MvPolynomial.eval x) (h i).2.2
    simpa only [map_add, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X, hu, hv] using hx.symm
  have hb (i : Fin 2) : ((A i).eval x).natAbs + ((B i).eval x).natAbs ≤
      K * max (x 0).natAbs (x 1).natAbs ^ (n-1) := by
    have hk : k i ≤ K := by
      fin_cases i
      · exact (le_max_left ..).trans (le_max_right ..)
      · exact (le_max_right ..).trans (le_max_right ..)
    have hs := Nat.add_le_add (binary_eval_natAbs_le (h i).1 x) (binary_eval_natAbs_le (h i).2.1 x)
    rw [← Nat.add_mul] at hs
    exact hs.trans (Nat.mul_le_mul_right _ hk)
  exact (belyi_heightSize_of_resultant hn hΔ hp (he 0) (he 1) (hb 0) (hb 1)).2

end RadicalMultiplicity
