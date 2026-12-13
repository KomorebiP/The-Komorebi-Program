import RadicalMultiplicity.ContactRounding
import RadicalMultiplicity.HeightMargins
import RadicalMultiplicity.Counting

/-! The resultant identity and normalized height comparison on primitive pairs. -/

namespace RadicalMultiplicity

open scoped BigOperators
open UniqueFactorizationMonoid

set_option autoImplicit false

private theorem resultantDivides {a c u v α β γ θ : ℤ} {g Δ k : ℕ}
    (primitive : IsCoprime a c)
    (ha : (Δ : ℤ) * a ^ k = α * ((g : ℤ) * u) + β * ((g : ℤ) * v))
    (hc : (Δ : ℤ) * c ^ k = γ * ((g : ℤ) * u) + θ * ((g : ℤ) * v)) :
    g ∣ Δ := by
  have h₁ : (g : ℤ) ∣ (Δ : ℤ) * a ^ k := ⟨α*u + β*v, by rw [ha]; ring⟩
  have h₂ : (g : ℤ) ∣ (Δ : ℤ) * c ^ k := ⟨γ*u + θ*v, by rw [hc]; ring⟩
  obtain ⟨s, t, hst⟩ :=
    (primitive.pow_left.pow_right : IsCoprime (a ^ k) (c ^ k))
  have hd := dvd_add (dvd_mul_of_dvd_right h₁ s) (dvd_mul_of_dvd_right h₂ t)
  have hprod : s * ((Δ : ℤ) * a ^ k) + t * ((Δ : ℤ) * c ^ k) = Δ := by
    calc
      _ = (Δ : ℤ) * (s * a ^ k + t * c ^ k) := by ring
      _ = _ := by rw [hst, mul_one]
  rw [hprod] at hd
  exact_mod_cast hd

private theorem resultantNorm {z u v α β : ℤ} {g Δ k : ℕ}
    (hz : (Δ : ℤ) * z ^ k = α * ((g : ℤ) * u) + β * ((g : ℤ) * v)) :
    Δ * z.natAbs ^ k ≤ (α.natAbs + β.natAbs) * g * max u.natAbs v.natAbs := by
  have h := congrArg Int.natAbs hz
  rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow] at h
  rw [h]
  calc
    _ ≤ (α * ((g : ℤ) * u)).natAbs + (β * ((g : ℤ) * v)).natAbs :=
      Int.natAbs_add_le _ _
    _ = (α.natAbs * g) * u.natAbs + (β.natAbs * g) * v.natAbs := by
      simp only [Int.natAbs_mul, Int.natAbs_natCast, mul_assoc]
    _ ≤ (α.natAbs * g) * max u.natAbs v.natAbs +
          (β.natAbs * g) * max u.natAbs v.natAbs :=
      Nat.add_le_add (Nat.mul_le_mul_left _ (le_max_left ..))
        (Nat.mul_le_mul_left _ (le_max_right ..))
    _ = _ := by ring

/-- Applied to the two adjugate identities of the Sylvester matrix, this
gives both the gcd bound and the height comparison after primitive reduction. -/
theorem belyi_heightSize_of_resultant {a c u v α β γ θ : ℤ} {g Δ n K : ℕ}
    (hn : 0 < n) (hΔ : 0 < Δ) (primitive : IsCoprime a c)
    (ha : (Δ : ℤ) * a ^ (2*n-1) = α * ((g : ℤ) * u) + β * ((g : ℤ) * v))
    (hc : (Δ : ℤ) * c ^ (2*n-1) = γ * ((g : ℤ) * u) + θ * ((g : ℤ) * v))
    (h₁ : α.natAbs + β.natAbs ≤ K * max a.natAbs c.natAbs ^ (n-1))
    (h₂ : γ.natAbs + θ.natAbs ≤ K * max a.natAbs c.natAbs ^ (n-1)) :
    g ∣ Δ ∧ max a.natAbs c.natAbs ^ n ≤ K * max u.natAbs v.natAbs := by
  let H := max a.natAbs c.natAbs
  let T := max u.natAbs v.natAbs
  have hdvd := resultantDivides primitive ha hc
  refine ⟨hdvd, ?_⟩
  have hH : 0 < H := by
    rcases primitive.ne_zero_or_ne_zero with h | h
    · exact (Int.natAbs_pos.mpr h).trans_le (le_max_left ..)
    · exact (Int.natAbs_pos.mpr h).trans_le (le_max_right ..)
  have hbound : Δ * H ^ (2*n-1) ≤ (K * H ^ (n-1)) * g * T := by
    rcases le_total a.natAbs c.natAbs with h | h
    · rw [show H = c.natAbs from max_eq_right h]
      have hb := Nat.mul_le_mul_right T (Nat.mul_le_mul_right g h₂)
      exact (resultantNorm hc).trans (by simpa only [max_eq_right h] using hb)
    · rw [show H = a.natAbs from max_eq_left h]
      have hb := Nat.mul_le_mul_right T (Nat.mul_le_mul_right g h₁)
      exact (resultantNorm ha).trans (by simpa only [max_eq_left h] using hb)
  have hk : Δ * H ^ (n-1) * H ^ n ≤ (Δ * H ^ (n-1)) * (K * T) := by
    calc
      _ = Δ * H ^ (2*n-1) := by
        rw [mul_assoc, ← pow_add, show n - 1 + n = 2*n-1 by omega]
      _ ≤ (K * H ^ (n-1)) * g * T := hbound
      _ ≤ (K * H ^ (n-1)) * Δ * T :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_of_dvd hΔ hdvd))
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left hk (Nat.mul_pos hΔ (Nat.pow_pos hH))

/-- Given the factor support of each unnormalized value, the joint radical
of the primitive values divides the budget with the content taken once. -/
theorem belyi_joint_radical_dvd {ι : Type*} [Fintype ι]
    {q : ℕ} (hq : 0 < q) (marked extra unnormalized normalized : ι → ℕ)
    (hmarked : ∀ i, 0 < marked i) (hextra : ∀ i, 0 < extra i)
    (hvalue : ∀ i, normalized i ≠ 0 ∧ unnormalized i ≠ 0 ∧ normalized i ∣ unnormalized i)
    (hsupport : ∀ i, radical (unnormalized i) ∣ q * marked i * extra i) :
    radical (∏ i, normalized i) ∣ q * radical (∏ i, marked i) * ∏ i, extra i := by
  have hp : 0 < ∏ i, extra i := Finset.prod_pos fun i _ => hextra i
  apply joint_nat_rad_dvd (Nat.mul_pos (Nat.mul_pos hq (Nat.radical_pos _)) hp).ne' normalized
    (fun i => (hvalue i).1)
  intro i
  have hd := (radical_dvd_radical (hvalue i).2.2 (hvalue i).2.1).trans (hsupport i)
  have hmark : radical (marked i) ∣ radical (∏ j, marked j) :=
    radical_dvd_radical (Finset.dvd_prod_of_mem marked (Finset.mem_univ i))
      (Finset.prod_ne_zero_iff.mpr fun j _ => (hmarked j).ne')
  have hex := Finset.dvd_prod_of_mem extra (Finset.mem_univ i)
  have hreduce : radical (normalized i) ∣ radical (q * marked i * extra i) :=
    by simpa only [radical_radical] using
      radical_dvd_radical hd (Nat.mul_pos (Nat.mul_pos hq (hmarked i)) (hextra i)).ne'
  exact hreduce.trans <| radical_mul_dvd.trans <| Nat.mul_dvd_mul
    (radical_mul_dvd.trans <| Nat.mul_dvd_mul radical_dvd_self hmark)
    (radical_dvd_self.trans hex)

/-- The logarithmic radical estimate in the Belyi pullback. The inputs are
the factor support and the coefficient bound on the extra factor values. -/
theorem belyi_joint_radical_log {r q e A : ℕ} (hq : 0 < q)
    (marked extra unnormalized normalized size : Fin r → ℕ)
    (hmarked : ∀ i, 0 < marked i) (hextra : ∀ i, 0 < extra i) (hsize : ∀ i, 0 < size i)
    (hA : 0 < A) (hbound : ∀ i, extra i ≤ A * size i ^ e)
    (hvalue : ∀ i, normalized i ≠ 0 ∧ unnormalized i ≠ 0 ∧ normalized i ∣ unnormalized i)
    (hsupport : ∀ i, radical (unnormalized i) ∣ q * marked i * extra i) :
    Real.log ((radical (∏ i, normalized i) : ℕ) : ℝ) ≤
      Real.log ((radical (∏ i, marked i) : ℕ) : ℝ) +
        (e : ℝ) * (∑ i, Real.log (size i)) + (r : ℝ) * Real.log A + Real.log q := by
  let R : ℕ := radical (∏ i, marked i)
  have hR : 0 < R := Nat.radical_pos _
  have hp : 0 < ∏ i, extra i := Finset.prod_pos fun i _ => hextra i
  have hd := belyi_joint_radical_dvd hq marked extra unnormalized normalized hmarked hextra
    hvalue hsupport
  have hle := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hq hR) hp) hd
  have hlog := Real.log_le_log (Nat.cast_pos.mpr (Nat.radical_pos (∏ i, normalized i)))
    (show ((radical (∏ i, normalized i) : ℕ) : ℝ) ≤ ((q * R * ∏ i, extra i : ℕ) : ℝ) by
      exact_mod_cast hle)
  rw [Nat.cast_mul, Nat.cast_mul,
    Real.log_mul (mul_ne_zero (by exact_mod_cast hq.ne') (by exact_mod_cast hR.ne'))
      (by exact_mod_cast hp.ne'),
    Real.log_mul (by exact_mod_cast hq.ne') (by exact_mod_cast hR.ne'),
    Nat.cast_prod, Real.log_prod (fun i _ => by exact_mod_cast (hextra i).ne')] at hlog
  have hupper (i : Fin r) : Real.log (extra i) ≤ Real.log A + (e : ℝ) * Real.log (size i) := by
    have h := Real.log_le_log (Nat.cast_pos.mpr (hextra i))
      (show (extra i : ℝ) ≤ (A : ℝ) * (size i : ℝ) ^ e by exact_mod_cast hbound i)
    rwa [Real.log_mul (by exact_mod_cast hA.ne')
      (pow_ne_zero _ (by exact_mod_cast (hsize i).ne')), Real.log_pow] at h
  have hs := Finset.sum_le_sum (fun (i : Fin r) (_ : i ∈ Finset.univ) => hupper i)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum] at hs
  exact hlog.trans (by dsimp [R]; linarith)

end RadicalMultiplicity
