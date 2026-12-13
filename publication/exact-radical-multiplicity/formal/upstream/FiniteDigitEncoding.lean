import FiniteDigitJets
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log

/-! Signed digit labels for arbitrary nonzero or zero integer entries. -/
namespace RadicalMultiplicity

open MvPolynomial
open scoped BigOperators

private theorem finiteDigit_unsigned_sum (base : ℕ) (hb : 0 < base)
    (n v : ℕ) (hv : v < base^n) :
    (∑ j : Fin n, (v/base^j.val % base)*base^j.val) = v := by
  induction n generalizing v with
  | zero => simp at hv ⊢; omega
  | succ n ih =>
    have h : v/base < base^n := (Nat.div_lt_iff_lt_mul hb).mpr (by simpa only [pow_succ] using hv)
    rw [Fin.sum_univ_succ]
    have eq (j : Fin n) : v/base^(j.val+1) = (v/base)/base^j.val := by
      rw [pow_succ' base, Nat.div_div_eq_div_mul]
    simp only [Fin.val_zero,pow_zero,Nat.div_one,mul_one,Fin.val_succ,eq]
    simp only [pow_succ,← mul_assoc,← Finset.sum_mul]
    rw [ih (v/base) h, mul_comm (v/base),Nat.mod_add_div]

private def finiteDigit_signed (base : ℕ) (v : ℤ) (j : ℕ) : ℤ :=
  v.sign*((v.natAbs/base^j % base : ℕ):ℤ)

private theorem finiteDigit_signed_abs {base : ℕ} (hb : 0 < base) (v : ℤ) (j : ℕ) :
    |finiteDigit_signed base v j| ≤ (base : ℤ) := by
  by_cases hv : v = 0
  · simp [hv, finiteDigit_signed]
  · rw [finiteDigit_signed, abs_mul, Int.abs_sign_of_ne_zero hv, one_mul, abs_of_nonneg (by positivity)]
    exact_mod_cast (Nat.mod_lt (v.natAbs/base^j) hb).le

private theorem finiteDigit_signed_sum (base : ℕ) (hb : 0 < base)
    (n : ℕ) (v : ℤ) (hv : v.natAbs < base^n) :
    (∑ j : Fin n, finiteDigit_signed base v j.val*(base:ℤ)^j.val) = v := by
  simp only [finiteDigit_signed,mul_assoc,← Finset.mul_sum]
  have h := finiteDigit_unsigned_sum base hb n v.natAbs hv
  have h' := congrArg (fun x : ℕ => (x:ℤ)) h
  simp only [Nat.cast_sum,Nat.cast_mul,Nat.cast_pow] at h'
  rw [h']
  cases v with
  | ofNat n => cases n <;> simp [Int.sign] <;> omega
  | negSucc n =>
    change (-1:ℤ)*((n:ℤ)+1) = Int.negSucc n
    rw [Int.negSucc_eq]
    ring

/-- The target decoder uses the same base and indexed units and higher
slots as the helper construction. The output bounds use the actual
prescribed length for each digit block. -/
theorem finiteDigit_encode_target_bounded {I : Type} (base : ℕ) (hb : 1 ≤ base)
    (len : I → ℕ) (v : I → ℤ) (hv : ∀ i, (v i).natAbs < base^(len i+1)) :
    let order (i : I) (j : Fin (len i)) := j.val+1
    ∃ z : FiniteDigitAxis (fun i => Fin (len i)) → ℤ,
      z none = (base:ℤ) ∧
      (∀ i, eval z (finiteDigitCode order i) = v i) ∧
      (∀ i, (finiteDigitCode order i).totalDegree ≤ len i+1) ∧
      (∀ j, |z j| ≤ (base:ℤ)) := by
  intro order
  let u (i : I) := finiteDigit_signed base (v i) 0
  let digits (i : I) (j : Fin (len i)) := finiteDigit_signed base (v i) (j.val+1)
  refine ⟨finiteHelperLabel (base:ℤ) u digits,rfl,?_,?_,?_⟩
  · intro i
    rw [finiteDigitCode_at_helper]
    have h := finiteDigit_signed_sum base (by omega) (len i+1) (v i) (hv i)
    rw [Fin.sum_univ_succ] at h
    simpa only [pow_zero,mul_one,Fin.val_zero,Fin.val_succ,order,u,digits] using h
  · intro i
    exact finiteDigitCode_degree order i (by omega) fun j => by dsimp [order]; omega
  · have hpos : 0 < base := by omega
    rintro (_ | ⟨i,_ | j⟩)
    · simp [finiteHelperLabel]
    · exact finiteDigit_signed_abs hpos _ _
    · exact finiteDigit_signed_abs hpos _ _

theorem finiteDigit_encode_target {I : Type} (base : ℕ) (hb : 1 ≤ base)
    (len : I → ℕ) (v : I → ℤ) (hv : ∀ i, (v i).natAbs < base^(len i+1)) :
    let order (i : I) (j : Fin (len i)) := j.val+1
    ∃ z : FiniteDigitAxis (fun i => Fin (len i)) → ℤ,
      z none = (base:ℤ) ∧
      (∀ i, eval z (finiteDigitCode order i) = v i) ∧
      (∀ i, (finiteDigitCode order i).totalDegree ≤ len i+1) := by
  obtain ⟨z,hz,hev,hd,_⟩ := finiteDigit_encode_target_bounded base hb len v hv
  exact ⟨z,hz,hev,hd⟩

/-- The actual number of higher digits is bounded by the logarithmic
size of the encoded integer, including zero. -/
theorem finiteDigit_log_length (base : ℕ) (hb : 1 < base) (v : ℤ) :
    (Nat.log base v.natAbs : ℝ) ≤
      Real.log (max 1 v.natAbs : ℕ) / Real.log (base : ℝ) := by
  have hp : (0:ℝ) < Real.log (base : ℝ) := Real.log_pos (by exact_mod_cast hb)
  have hpow : base^(Nat.log base v.natAbs) ≤ max 1 v.natAbs := by
    by_cases hv : v.natAbs = 0
    · simp [hv]
    · exact (Nat.pow_log_le_self base hv).trans (le_max_right ..)
  have hlog := Real.log_le_log
    (show (0:ℝ) < ((base^(Nat.log base v.natAbs) : ℕ) : ℝ) by positivity)
    (show ((base^(Nat.log base v.natAbs) : ℕ) : ℝ) ≤ (max 1 v.natAbs : ℕ) by exact_mod_cast hpow)
  rw [Nat.cast_pow, Real.log_pow] at hlog
  exact (le_div_iff₀ hp).mpr hlog

/-- Choose each digit length from the corresponding integer. The
effective degree is its logarithmic size divided by the log of the
common base, with one extra degree for the digit variable. -/
theorem finiteDigit_encode_logarithmic {I : Type} (base : ℕ) (hb : 1 < base) (v : I → ℤ) :
    let len (i : I) := Nat.log base (v i).natAbs
    let order (i : I) (j : Fin (len i)) := j.val+1
    ∃ z : FiniteDigitAxis (fun i => Fin (len i)) → ℤ,
      z none = (base:ℤ) ∧
      (∀ i, eval z (finiteDigitCode order i) = v i) ∧
      (∀ i, (finiteDigitCode order i).totalDegree ≤ len i+1) ∧
      (∀ i, ((finiteDigitCode order i).totalDegree : ℝ) ≤
        Real.log (max 1 (v i).natAbs : ℕ) / Real.log (base : ℝ) + 1) ∧
      (∀ j, |z j| ≤ (base:ℤ)) := by
  intro len order
  obtain ⟨z, hz, hev, hd, hsize⟩ := finiteDigit_encode_target_bounded base hb.le len v
    (fun i => Nat.lt_pow_succ_log_self hb _)
  refine ⟨z,hz,hev,hd,fun i => ?_,hsize⟩
  have hlength : (len i : ℝ) ≤ _ := finiteDigit_log_length base hb (v i)
  have hdeg : ((finiteDigitCode order i).totalDegree : ℝ) ≤ (len i : ℝ) + 1 := by
    exact_mod_cast hd i
  linarith only [hlength, hdeg]

/-- Convert the digit count using the base `ceil(exp(H/k))`. -/
theorem finiteDigit_log_length_at_height {H k : ℝ} (hH : 0 < H) (hk : 0 < k) (v : ℤ) :
    let base := ⌈Real.exp (H/k)⌉₊
    (Nat.log base v.natAbs : ℝ) ≤ k / H * Real.log (max 1 v.natAbs : ℕ) := by
  intro base
  have he : Real.exp (H/k) ≤ (base : ℝ) := Nat.le_ceil _
  have hb : 1 < base := by
    exact_mod_cast ((Real.one_lt_exp_iff.mpr (div_pos hH hk)).trans_le he)
  have hlog := Real.log_le_log (Real.exp_pos (H/k)) he
  rw [Real.log_exp] at hlog
  apply (finiteDigit_log_length base hb v).trans
  have hnonneg : 0 ≤ Real.log (max 1 v.natAbs : ℕ) :=
    Real.log_nonneg (by exact_mod_cast (le_max_left 1 v.natAbs))
  have hdiv := div_le_div_of_nonneg_left hnonneg (div_pos hH hk) hlog
  convert hdiv using 1
  field_simp

/-- Use the manuscript's common base and bound each digit degree in
terms of the unamplified target height. -/
theorem finiteDigit_encode_at_height {I : Type} {H k : ℝ}
    (hH : 0 < H) (hk : 0 < k) (v : I → ℤ) :
    let base := ⌈Real.exp (H/k)⌉₊
    let len (i : I) := Nat.log base (v i).natAbs
    let order (i : I) (j : Fin (len i)) := j.val+1
    ∃ z : FiniteDigitAxis (fun i => Fin (len i)) → ℤ,
      z none = (base:ℤ) ∧
      (∀ i, eval z (finiteDigitCode order i) = v i) ∧
      (∀ i, (finiteDigitCode order i).totalDegree ≤ len i+1) ∧
      (∀ i, ((finiteDigitCode order i).totalDegree : ℝ) ≤ k / H *
        Real.log (max 1 (v i).natAbs : ℕ) + 1) ∧
      (∀ j, |(z j:ℝ)| + 1 ≤ 3 * Real.exp (H/k)) := by
  intro base len order
  have he : Real.exp (H/k) ≤ (base : ℝ) := Nat.le_ceil _
  have hb : 1 < base := by
    exact_mod_cast ((Real.one_lt_exp_iff.mpr (div_pos hH hk)).trans_le he)
  have hlog := Real.log_le_log (Real.exp_pos (H/k)) he
  rw [Real.log_exp] at hlog
  obtain ⟨z,hz,hev,hd,hdegree,hsize⟩ := finiteDigit_encode_logarithmic base hb v
  refine ⟨z,hz,hev,hd,fun i => (hdegree i).trans (add_le_add ?_ le_rfl),?_⟩
  · have hnonneg : 0 ≤ Real.log (max 1 (v i).natAbs : ℕ) :=
      Real.log_nonneg (by exact_mod_cast (le_max_left 1 (v i).natAbs))
    have hdiv := div_le_div_of_nonneg_left hnonneg (div_pos hH hk) hlog
    convert hdiv using 1
    field_simp
  · intro j
    have h : |(z j : ℝ)| ≤ (base : ℝ) := by exact_mod_cast hsize j
    have hc : (base : ℝ) < Real.exp (H/k) + 1 := Nat.ceil_lt_add_one (Real.exp_nonneg _)
    linarith only [h,hc,Real.one_le_exp (div_nonneg hH.le hk.le)]

#print axioms finiteDigit_encode_target
#print axioms finiteDigit_encode_logarithmic
#print axioms finiteDigit_encode_at_height

end RadicalMultiplicity
