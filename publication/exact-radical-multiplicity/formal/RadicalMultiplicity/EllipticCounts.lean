import RadicalMultiplicity.CurveHeights
import RadicalMultiplicity.Counting

/-! The joint denominator-prime budget for the monic cubic bound. -/

namespace RadicalMultiplicity

open scoped BigOperators
open UniqueFactorizationMonoid

set_option autoImplicit false

private noncomputable def insidePart (S : ℕ) (x : ℚ) : ℕ := Nat.gcd S (radical x.den)

private noncomputable def outsidePart (S : ℕ) (x : ℚ) : ℕ := radical x.den / insidePart S x

/-- The two inequalities for the parts of the denominator radical inside
and outside the given squarefree budget. -/
def DenominatorBudget (S : ℕ) (δ η : ℝ) (x : ℚ) : Prop :=
  δ * Real.log S ≤ Real.log (insidePart S x) ∧
    Real.log (outsidePart S x) ≤ η * Real.log S

private theorem inside_mul_outside (S : ℕ) (x : ℚ) :
    insidePart S x * outsidePart S x = radical x.den := by
  rw [mul_comm]
  exact Nat.div_mul_cancel (Nat.gcd_dvd_right S (radical x.den))

private theorem outside_pos (S : ℕ) (x : ℚ) : 0 < outsidePart S x := by
  have h := Nat.radical_pos x.den
  rw [← inside_mul_outside S x] at h
  exact Nat.pos_of_ne_zero (fun e => by simp [e] at h)

private theorem budget_height {S : ℕ} (hS : 0 < S) {δ η : ℝ} {x : ℚ} {b : ℕ}
    (hb : 0 < b) (hden : x.den = b ^ 2) (h : DenominatorBudget S δ η x) :
    2 * (δ * Real.log S + Real.log (outsidePart S x)) ≤ rationalHeight x := by
  have hi : 0 < insidePart S x := Nat.gcd_pos_of_pos_left _ hS
  have hsplit : Real.log (insidePart S x) + Real.log (outsidePart S x) =
      Real.log ((radical x.den : ℕ) : ℝ) := by
    rw [← Real.log_mul (by exact_mod_cast hi.ne') (by exact_mod_cast (outside_pos S x).ne'),
      ← Nat.cast_mul, inside_mul_outside]
  have hrad : Real.log ((radical x.den : ℕ) : ℝ) ≤ Real.log b := by
    rw [hden, radical_pow _ (by decide : (2 : ℕ) ≠ 0)]
    exact Real.log_le_log (Nat.cast_pos.mpr (Nat.radical_pos b))
      (by exact_mod_cast (Nat.radical_le_self_iff.mpr hb.ne'))
  have hbLog : 2 * Real.log (b : ℝ) ≤ rationalHeight x := by
    have hh := Real.log_le_log (Nat.cast_pos.mpr x.den_pos)
      (show (x.den : ℝ) ≤ (rationalHeightSize x : ℝ) by exact_mod_cast le_max_right ..)
    rwa [hden, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at hh
  linarith [h.1]

private theorem joint_budget_log {f : Polynomial ℤ} (hf : f.Monic) {S r : ℕ} (hS : 0 < S)
    (t : Fin r → ℚ × ℚ) (hcurve : ∀ i, OnPowerCurve f 2 (t i))
    (hy : ∀ i, (t i).2 ≠ 0) :
    Real.log ((radical (∏ i, (t i).1.den * (clearedValue f (t i).1).natAbs) : ℕ) : ℝ) ≤
      Real.log S + (∑ i, Real.log (outsidePart S (t i).1)) +
        ∑ i, Real.log ((t i).2.num.natAbs : ℝ) := by
  let J (i : Fin r) := outsidePart S (t i).1
  let N (i : Fin r) := (t i).2.num.natAbs
  let a (i : Fin r) := (t i).1.den * (clearedValue f (t i).1).natAbs
  have hJ (i : Fin r) : 0 < J i := outside_pos S _
  have hN (i : Fin r) : 0 < N i :=
    Int.natAbs_pos.mpr (fun h => hy i (Rat.zero_of_num_zero h))
  have ha (i : Fin r) : 0 < a i := by
    dsimp [a]
    rw [clearedValue_eq_num_pow hf (hcurve i), Int.natAbs_pow]
    exact Nat.mul_pos (t i).1.den_pos (pow_pos (hN i) _)
  have hpJ : 0 < ∏ i, J i := Finset.prod_pos fun i _ => hJ i
  have hpN : 0 < ∏ i, N i := Finset.prod_pos fun i _ => hN i
  have hd : radical (∏ i, a i) ∣ S * (∏ i, J i) * (∏ i, N i) := by
    apply joint_nat_rad_dvd (Nat.mul_pos (Nat.mul_pos hS hpJ) hpN).ne' a
      (fun i => (ha i).ne')
    intro i
    calc
      radical (a i) ∣ radical (t i).1.den * N i := by
        dsimp [a, N]
        rw [clearedValue_eq_num_pow hf (hcurve i), Int.natAbs_pow]
        apply radical_mul_dvd.trans
        rw [radical_pow _ (by decide : (2 : ℕ) ≠ 0)]
        exact Nat.mul_dvd_mul_left _ radical_dvd_self
      _ = insidePart S (t i).1 * J i * N i := by rw [show radical (t i).1.den =
        insidePart S (t i).1 * J i from (inside_mul_outside S _).symm]
      _ ∣ S * (∏ j, J j) * (∏ j, N j) :=
        Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _)
          (Finset.dvd_prod_of_mem J (Finset.mem_univ i)))
          (Finset.dvd_prod_of_mem N (Finset.mem_univ i))
  have hle := Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hS hpJ) hpN) hd
  have hlog := Real.log_le_log (Nat.cast_pos.mpr (Nat.radical_pos (∏ i, a i)))
    (show ((radical (∏ i, a i) : ℕ) : ℝ) ≤ ((S * (∏ i, J i) * (∏ i, N i) : ℕ) : ℝ) by
      exact_mod_cast hle)
  rw [Nat.cast_mul, Nat.cast_mul,
    Real.log_mul (mul_ne_zero (by exact_mod_cast hS.ne') (by exact_mod_cast hpJ.ne'))
      (by exact_mod_cast hpN.ne'),
    Real.log_mul (by exact_mod_cast hS.ne') (by exact_mod_cast hpJ.ne'),
    Nat.cast_prod, Nat.cast_prod,
    Real.log_prod (fun i _ => by exact_mod_cast (hJ i).ne'),
    Real.log_prod (fun i _ => by exact_mod_cast (hN i).ne')] at hlog
  exact hlog

/-- The number of affine rational points on a monic integral cubic satisfying
the denominator budget, from the marked-radical exceptional equation. -/
theorem count_elliptic_from_radical_cut {f : Polynomial ℤ} (hf : f.Monic)
    (hd : f.natDegree = 3) {r s k S : ℕ} {δ η : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hS : 0 < S) (hδ : 0 < δ) (hη : 0 ≤ η)
    (hrδ : 2 ≤ (r : ℝ) * δ) (hsδ : δ + η ≤ 2 * (s : ℝ) * δ)
    (hkδ : 2 * (δ + η) ≤ (k : ℝ) * δ)
    {p : MvPolynomial (Fin r) ℚ} (hp : p ≠ 0)
    (hcut : ∀ xs : Fin r → ℚ, (∀ i, clearedValue f (xs i) ≠ 0) →
      Real.log ((radical (∏ i, (xs i).den * (clearedValue f (xs i)).natAbs) : ℕ) : ℝ) <
        (2 - 1 / (16 * (s : ℝ))) * (∑ i, rationalHeight (xs i)) →
      MvPolynomial.eval xs p = 0) :
    {P | OnPowerCurve f 2 P ∧ DenominatorBudget S δ η P.1}.encard ≤
      (2 * (p.totalDegree + (2 * monicCoefficientSize f ^ (2 * k) + 1) *
        monicCoefficientSize f ^ k) : ℕ) := by
  apply count_elliptic_from_cut hf hd (fun _ h => h.1) hp (coefficientSize_pos f) k
  intro t ht
  have hcurve (i : Fin r) : OnPowerCurve f 2 (t i) := (ht i).1.1
  have hbudget (i : Fin r) : DenominatorBudget S δ η (t i).1 := (ht i).1.2
  have hhigh (i : Fin r) : 2 * (k : ℝ) * Real.log (monicCoefficientSize f) <
      rationalHeight (t i).1 := by
    have h := (ht i).2
    rwa [Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at h
  have hk : 1 ≤ (k : ℝ) := by
    by_contra! h
    nlinarith [mul_lt_mul_of_pos_right h hδ]
  have hy (i : Fin r) : (t i).2 ≠ 0 := by
    intro hzero
    have hz := hcurve i
    change (t i).2 ^ 2 = f.eval₂ (Int.castRingHom ℚ) (t i).1 at hz
    have hroot : f.eval₂ (Int.castRingHom ℚ) (t i).1 = 0 := by simpa [hzero] using hz.symm
    have hb := root_height_le hf (by omega : 0 < f.natDegree) hroot
    have hscale := mul_le_mul_of_nonneg_right (show 1 ≤ 2 * (k : ℝ) by linarith)
      (Real.log_natCast_nonneg (monicCoefficientSize f))
    linarith [hhigh i]
  have hval (i : Fin r) : clearedValue f (t i).1 ≠ 0 := by
    rw [clearedValue_eq_num_pow hf (hcurve i)]
    exact pow_ne_zero _ (fun h => hy i (Rat.zero_of_num_zero h))
  let extra (i : Fin r) := Real.log (outsidePart S (t i).1)
  have hh (i : Fin r) : 2 * (δ * Real.log S + extra i) ≤ rationalHeight (t i).1 := by
    obtain ⟨b, hb, hden, _⟩ := superelliptic_denominators hf (by decide : 0 < 2) (hcurve i)
    rw [hd] at hden
    exact budget_height hS hb hden (hbudget i)
  have hsum : (∑ i, Real.log ((t i).2.num.natAbs : ℝ)) ≤
      (3 / 2 : ℝ) * (∑ i, rationalHeight (t i).1) + (r : ℝ) * Real.log (monicCoefficientSize f) / 2 := by
    have hnum (i : Fin r) := powerCurve_num_log_le hf (by decide : 0 < 2) (hy i) (hcurve i)
    simp only [hd, Nat.cast_ofNat] at hnum
    have h := Finset.sum_le_sum (fun (i : Fin r) (_ : i ∈ Finset.univ) => hnum i)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc] at h
    exact h
  have hlog := joint_budget_log hf hS t hcurve hy
  have hrad := hlog.trans (add_le_add_right hsum (Real.log S + ∑ i, extra i))
  apply hcut _ hval
  exact elliptic_tuple_failure hr hs hδ hη (Real.log_natCast_nonneg S)
    (Real.log_natCast_nonneg _) hrδ hsδ hkδ (fun i => rationalHeight (t i).1) extra
    (fun i => Real.log_natCast_nonneg _) (fun i => (hbudget i).2) hh hhigh (by linarith)

end RadicalMultiplicity
