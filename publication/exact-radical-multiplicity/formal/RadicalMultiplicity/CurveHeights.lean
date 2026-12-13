import RadicalMultiplicity.CurveCounts
import RadicalMultiplicity.HeightMargins

/-! Radical and height estimates for affine monic superelliptic curves. -/

namespace RadicalMultiplicity

open scoped BigOperators
open UniqueFactorizationMonoid

set_option autoImplicit false

/-- The coefficient norm of a monic integral polynomial. -/
def monicCoefficientSize (f : Polynomial ℤ) : ℕ :=
  1 + ∑ i ∈ Finset.range f.natDegree, (f.coeff i).natAbs

theorem coefficientSize_pos (f : Polynomial ℤ) : 0 < monicCoefficientSize f := by
  unfold monicCoefficientSize
  omega

private theorem clearedValue_sum {f : Polynomial ℤ} (hf : f.Monic) (x : ℚ) :
    clearedValue f x =
      ∑ i ∈ Finset.range (f.natDegree + 1),
        f.coeff i * x.num ^ i * (x.den : ℤ) ^ (f.natDegree - i) := by
  rw [Finset.sum_range_succ, hf.coeff_natDegree, one_mul, Nat.sub_self, pow_zero, mul_one]
  unfold clearedValue
  rw [add_comm (x.num ^ f.natDegree), Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hd := Finset.mem_range.mp hi
  rw [show f.natDegree - i = f.natDegree - (i + 1) + 1 by omega, pow_succ]
  ring

theorem clearedValue_abs_le {f : Polynomial ℤ} (hf : f.Monic) (x : ℚ) :
    (clearedValue f x).natAbs ≤
      monicCoefficientSize f * rationalHeightSize x ^ f.natDegree := by
  let d := f.natDegree
  let H := rationalHeightSize x
  rw [clearedValue_sum hf]
  calc
    _ ≤ ∑ i ∈ Finset.range d.succ,
        (f.coeff i * x.num ^ i * (x.den : ℤ) ^ (d-i)).natAbs := Int.natAbs_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range d.succ, (f.coeff i).natAbs * H ^ d := by
      apply Finset.sum_le_sum
      intro i hi
      have hid : i ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, mul_assoc]
      have hpow : H ^ i * H ^ (d-i) = H ^ d := by rw [← pow_add, Nat.add_sub_of_le hid]
      rw [← hpow]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul
        (Nat.pow_le_pow_left (le_max_left ..) _)
        (Nat.pow_le_pow_left (le_max_right ..) _))
    _ = monicCoefficientSize f * H ^ d := by
      rw [← Finset.sum_mul, Finset.sum_range_succ, show f.coeff d = 1 from hf.coeff_natDegree]
      simp [d, monicCoefficientSize, add_comm]

theorem root_height_le {f : Polynomial ℤ} (hf : f.Monic) (hdeg : 0 < f.natDegree)
    {x : ℚ} (hroot : f.eval₂ (Int.castRingHom ℚ) x = 0) :
    rationalHeight x ≤ Real.log (monicCoefficientSize f) := by
  let d := f.natDegree
  let a := x.num.natAbs
  have hd := den_eval_monic hf x
  rw [hroot, Rat.den_zero] at hd
  have hden : x.den = 1 := (Nat.pow_left_injective hdeg.ne') (hd.symm.trans (one_pow _).symm)
  have ha : a ≤ monicCoefficientSize f := by
    by_contra! h
    have ha1 : 1 ≤ a := Nat.succ_le_of_lt ((coefficientSize_pos f).trans h)
    have hval := (eval_mul_den_pow_eq_cleared hf x).symm
    rw [hroot, zero_mul] at hval
    have hz : clearedValue f x = 0 := by exact_mod_cast hval
    unfold clearedValue at hz
    simp only [hden, Nat.cast_one, one_pow, mul_one, one_mul] at hz
    have hn : x.num ^ d = -(∑ i ∈ Finset.range d, f.coeff i * x.num ^ i) := by
      exact eq_neg_of_add_eq_zero_left hz
    have hnorm := congrArg Int.natAbs hn
    rw [Int.natAbs_pow, Int.natAbs_neg] at hnorm
    have hlo : a ^ d ≤ (∑ i ∈ Finset.range d, (f.coeff i).natAbs) * a ^ (d-1) := by
      rw [hnorm, Finset.sum_mul]
      apply (Int.natAbs_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i hi
      simp only [Int.natAbs_mul, Int.natAbs_pow]
      exact Nat.mul_le_mul_left _ <| pow_le_pow_right' ha1
        (Nat.le_sub_one_of_lt (Finset.mem_range.mp hi))
    have hcancel : a ≤ ∑ i ∈ Finset.range d, (f.coeff i).natAbs := by
      have hmul : a * a ^ (d-1) ≤ (∑ i ∈ Finset.range d, (f.coeff i).natAbs) * a ^ (d-1) := by
        rw [mul_comm a, ← pow_succ, Nat.sub_add_cancel hdeg]
        exact hlo
      exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos ha1)
    exact h.not_ge (hcancel.trans (by simp [d, monicCoefficientSize]))
  apply Real.log_le_log
  · exact Nat.cast_pos.mpr (x.den_pos.trans_le (le_max_right ..))
  · have hb : x.den ≤ monicCoefficientSize f := by rw [hden]; exact coefficientSize_pos f
    exact_mod_cast (show rationalHeightSize x ≤ monicCoefficientSize f from max_le ha hb)

theorem powerCurve_num_log_le {f : Polynomial ℤ} (hf : f.Monic)
    {m : ℕ} (hm : 0 < m) {x y : ℚ} (hy0 : y ≠ 0)
    (hy : OnPowerCurve f m (x,y)) :
    Real.log (y.num.natAbs : ℝ) ≤ (f.natDegree : ℝ) / m * rationalHeight x +
      Real.log (monicCoefficientSize f : ℝ) / m := by
  have hnum : 0 < y.num.natAbs := Int.natAbs_pos.mpr
    (fun h => hy0 (Rat.zero_of_num_zero h))
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hH : 0 < rationalHeightSize x := x.den_pos.trans_le (le_max_right ..)
  have hbound := clearedValue_abs_le hf x
  rw [clearedValue_eq_num_pow hf hy, Int.natAbs_pow] at hbound
  have hlog := Real.log_le_log
    (show (0 : ℝ) < (y.num.natAbs : ℝ) ^ m by positivity)
    (show (y.num.natAbs : ℝ) ^ m ≤ (monicCoefficientSize f : ℝ) *
      (rationalHeightSize x : ℝ) ^ f.natDegree by exact_mod_cast hbound)
  rw [Real.log_pow, Real.log_mul (by exact_mod_cast (coefficientSize_pos f).ne')
    (pow_ne_zero _ (by exact_mod_cast hH.ne')), Real.log_pow] at hlog
  unfold rationalHeight
  rw [div_mul_eq_mul_div, ← add_div]
  apply (le_div_iff₀ hm').mpr
  linarith

/-- The marked prime weight in the superelliptic argument, for the actual
affine coordinates of a rational solution. -/
theorem powerCurve_marked_log_le {f : Polynomial ℤ} (hf : f.Monic)
    {m : ℕ} (hm : 0 < m) {x y : ℚ} (hy0 : y ≠ 0)
    (hy : OnPowerCurve f m (x,y)) :
    Real.log ((radical (x.den * (clearedValue f x).natAbs) : ℕ) : ℝ) ≤
      ((Nat.gcd m f.natDegree : ℝ) / m + (f.natDegree : ℝ) / m) * rationalHeight x +
      Real.log (monicCoefficientSize f : ℝ) / m := by
  obtain ⟨b, hb, hden, _, hrad⟩ := markedValue_radical_dvd hf hm hy
  have hnum : 0 < y.num.natAbs := Int.natAbs_pos.mpr
    (fun h => hy0 (Rat.zero_of_num_zero h))
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hv := powerCurve_num_log_le hf hm hy0 hy
  have hdenLog := Real.log_le_log (Nat.cast_pos.mpr x.den_pos)
    (show (x.den : ℝ) ≤ (rationalHeightSize x : ℝ) by exact_mod_cast le_max_right ..)
  rw [hden, Nat.cast_pow, Real.log_pow] at hdenLog
  have hbLog : Real.log (b : ℝ) ≤ (Nat.gcd m f.natDegree : ℝ) / m * rationalHeight x := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hm').mpr
    have hg := mul_le_mul_of_nonneg_left hdenLog
      (Nat.cast_nonneg (α := ℝ) (Nat.gcd m f.natDegree))
    rw [← mul_assoc, ← Nat.cast_mul, Nat.mul_comm (Nat.gcd m f.natDegree),
      Nat.div_mul_cancel (Nat.gcd_dvd_left m _)] at hg
    exact (mul_comm _ _).le.trans hg
  have hrad' : radical (x.den * (clearedValue f x).natAbs) ≤ b * y.num.natAbs :=
    (Nat.le_of_dvd (Nat.mul_pos (Nat.radical_pos _) hnum) hrad).trans
      (Nat.mul_le_mul_right _ ((Nat.radical_le_self_iff).2 hb.ne'))
  have hlog := Real.log_le_log
    (Nat.cast_pos.mpr (Nat.radical_pos (x.den * (clearedValue f x).natAbs)))
    (show ((radical (x.den * (clearedValue f x).natAbs) : ℕ) : ℝ) ≤ (b : ℝ) * y.num.natAbs by
      exact_mod_cast hrad')
  rw [Real.log_mul (by exact_mod_cast hb.ne') (by exact_mod_cast hnum.ne')] at hlog
  rw [add_mul]
  linarith

/-- The affine superelliptic bound from the exceptional equation when the
canonical degree expression is at least two. -/
theorem count_superelliptic_from_radical_cut_of_degree {f : Polynomial ℤ} (hf : f.Monic)
    (hd : 0 < f.natDegree) {m : ℕ} (hm : 0 < m)
    (hdegree : 2 ≤ (m : ℝ) * ((f.natDegree : ℝ) - 1) - f.natDegree - Nat.gcd m f.natDegree)
    {p : MvPolynomial (Fin 1) ℚ} (hp : p ≠ 0)
    (hcut : ∀ x : ℚ, clearedValue f x ≠ 0 →
      Real.log ((radical (x.den * (clearedValue f x).natAbs) : ℕ) : ℝ) <
        ((f.natDegree : ℝ) - 1 - 1 / (16 * (m : ℝ))) * rationalHeight x →
      MvPolynomial.eval (fun _ => x) p = 0) :
    {P | OnPowerCurve f m P}.encard ≤
      (m * (p.totalDegree + (2 * monicCoefficientSize f + 1) * monicCoefficientSize f) : ℕ) := by
  apply count_superelliptic_affine_from_cut hm (coefficientSize_pos f) hp
  intro t ht
  obtain ⟨hy, hheight⟩ := ht 0
  have hy0 : (t 0).2 ≠ 0 := by
    intro h
    have hr : f.eval₂ (Int.castRingHom ℚ) (t 0).1 = 0 := by
      change (t 0).2 ^ m = f.eval₂ (Int.castRingHom ℚ) (t 0).1 at hy
      simpa [h, zero_pow hm.ne'] using hy.symm
    exact hheight.not_ge (root_height_le hf hd hr)
  have hval : clearedValue f (t 0).1 ≠ 0 := by
    rw [clearedValue_eq_num_pow hf hy]
    exact pow_ne_zero _ (fun h => hy0 (Rat.zero_of_num_zero h))
  have hfail := superelliptic_height_failure_of_degree (Nat.cast_pos.mpr hm)
    hdegree (Real.log_natCast_nonneg _) hheight
    (powerCurve_marked_log_le hf hm hy0 hy)
  have heval : (fun i => (t i).1) = (fun _ => (t 0).1) := by
    funext i
    exact congrArg (fun j => (t j).1) (Subsingleton.elim i 0)
  rw [heval]
  exact hcut (t 0).1 hval hfail

/-- The affine superelliptic bound with the genus formula as its input. -/
theorem count_superelliptic_from_radical_cut {f : Polynomial ℤ} (hf : f.Monic)
    (hd : 0 < f.natDegree) {m genus : ℕ} (hm : 0 < m) (hg : 2 ≤ genus)
    (hgenus : 2 * (genus : ℝ) - 2 =
      (m : ℝ) * ((f.natDegree : ℝ) - 1) - f.natDegree - Nat.gcd m f.natDegree)
    {p : MvPolynomial (Fin 1) ℚ} (hp : p ≠ 0)
    (hcut : ∀ x : ℚ, clearedValue f x ≠ 0 →
      Real.log ((radical (x.den * (clearedValue f x).natAbs) : ℕ) : ℝ) <
        ((f.natDegree : ℝ) - 1 - 1 / (16 * (m : ℝ))) * rationalHeight x →
      MvPolynomial.eval (fun _ => x) p = 0) :
    {P | OnPowerCurve f m P}.encard ≤
      (m * (p.totalDegree + (2 * monicCoefficientSize f + 1) * monicCoefficientSize f) : ℕ) := by
  have hg' : (2 : ℝ) ≤ genus := by exact_mod_cast hg
  exact count_superelliptic_from_radical_cut_of_degree hf hd hm (by linarith) hp hcut

/-- Adjoining the points at infinity to the affine count. The injection on
the affine chart and the size of the infinity fiber are geometric inputs. -/
theorem count_completion_from_affine {α β : Type*} (infinity : Set α) (affine : Set β)
    (chart : ↥(infinityᶜ) → β) (hinj : Function.Injective chart)
    (himage : ∀ P, chart P ∈ affine) {A I : ℕ}
    (ha : affine.encard ≤ A) (hi : infinity.encard ≤ I) :
    (Set.univ : Set α).encard ≤ (A + I : ℕ) := by
  have hchart : (infinityᶜ).encard ≤ affine.encard := by
    rw [← ENat.card_coe_set_eq, ← hinj.encard_range]
    exact Set.encard_mono (Set.range_subset_iff.mpr himage)
  rw [← Set.compl_union_self infinity, Nat.cast_add]
  exact (Set.encard_union_le _ _).trans (add_le_add (hchart.trans ha) hi)

end RadicalMultiplicity
