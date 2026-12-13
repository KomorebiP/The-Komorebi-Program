import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Reduced denominators of rational solutions of monic superelliptic equations. -/

namespace RadicalMultiplicity

open scoped BigOperators
open UniqueFactorizationMonoid

set_option autoImplicit false

/-- Evaluation of the degree homogenization of a monic integral polynomial
on the primitive numerator and denominator of a rational number. -/
def clearedValue (f : Polynomial ℤ) (x : ℚ) : ℤ :=
  x.num ^ f.natDegree +
    (x.den : ℤ) * ∑ i ∈ Finset.range f.natDegree,
      f.coeff i * x.num ^ i * (x.den : ℤ) ^ (f.natDegree - (i + 1))

theorem clearedValue_isCoprime (f : Polynomial ℤ) (x : ℚ) :
    IsCoprime (clearedValue f x) ((x.den : ℤ) ^ f.natDegree) := by
  unfold clearedValue
  exact ((x.isCoprime_num_den.pow_left).add_mul_left_left _).pow_right

theorem eval_mul_den_pow_eq_cleared {f : Polynomial ℤ} (hf : f.Monic) (x : ℚ) :
    f.eval₂ (Int.castRingHom ℚ) x * (x.den : ℚ) ^ f.natDegree =
      (clearedValue f x : ℚ) := by
  let d := f.natDegree
  let a : ℚ := x.num
  let c : ℚ := x.den
  have hc : c ≠ 0 := by
    change (x.den : ℚ) ≠ 0
    exact_mod_cast x.den_nz
  have hx : x = a / c := by
    simpa [a, c, Rat.divInt_eq_div] using (Rat.num_divInt_den x).symm
  have hpow (i : ℕ) (hi : i ≤ d) : x ^ i * c ^ d = a ^ i * c ^ (d - i) := by
    calc
      _ = (a / c) ^ i * c ^ d := congrArg (fun t : ℚ => t ^ i * c ^ d) hx
      _ = a ^ i * c ^ (d - i) := by
        rw [div_pow, show c ^ d = c ^ i * c ^ (d - i) by rw [← pow_add, Nat.add_sub_of_le hi]]
        field_simp
  change f.eval₂ (Int.castRingHom ℚ) x * c ^ d = _
  calc
    _ = (∑ i ∈ Finset.range d, (f.coeff i : ℚ) * x ^ i * c ^ d) +
        (f.coeff d : ℚ) * x ^ d * c ^ d := by
      rw [Polynomial.eval₂_eq_sum_range, Finset.sum_mul, Finset.sum_range_succ]
      rfl
    _ = (clearedValue f x : ℚ) := by
      rw [show f.coeff d = 1 from hf.coeff_natDegree, Int.cast_one, one_mul, hpow d le_rfl,
        Nat.sub_self, pow_zero, mul_one]
      unfold clearedValue
      push_cast
      change _ = a ^ d + c * ∑ i ∈ Finset.range d, (f.coeff i : ℚ) * a ^ i * c ^ (d - (i + 1))
      rw [add_comm (a ^ d), Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [mul_assoc, hpow i hi'.le, show d - i = d - (i + 1) + 1 by omega, pow_succ]
      ring

/-- A monic integral polynomial has no cancellation against the denominator
of its value at a reduced rational. -/
theorem den_eval_monic {f : Polynomial ℤ} (hf : f.Monic) (x : ℚ) :
    (f.eval₂ (Int.castRingHom ℚ) x).den = x.den ^ f.natDegree := by
  have hc : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  have he := (eq_div_iff (pow_ne_zero _ hc)).2 (eval_mul_den_pow_eq_cleared hf x)
  rw [he, ← Nat.cast_pow, ← Int.cast_natCast, ← Rat.divInt_eq_div, Rat.den_divInt]
  have hz : ((x.den ^ f.natDegree : ℕ) : ℤ) ≠ 0 := by
    exact_mod_cast (pow_ne_zero f.natDegree x.den_nz)
  have hg : Int.gcd ((x.den ^ f.natDegree : ℕ) : ℤ) (clearedValue f x) = 1 := by
    push_cast
    exact Int.isCoprime_iff_gcd_eq_one.mp (clearedValue_isCoprime f x).symm
  change (if ((x.den ^ f.natDegree : ℕ) : ℤ) = 0 then 1
    else (((x.den ^ f.natDegree : ℕ) : ℤ)).natAbs /
      Int.gcd ((x.den ^ f.natDegree : ℕ) : ℤ) (clearedValue f x)) = _
  rw [ite_eq_right hz, Int.natAbs_natCast, hg, Nat.div_one]

/-- The denominator powers in the superelliptic proof, with no hypothesis
about valuations or cancellation. -/
theorem superelliptic_denominators {f : Polynomial ℤ} (hf : f.Monic)
    {m : ℕ} (hm : 0 < m) {x y : ℚ}
    (hy : y ^ m = f.eval₂ (Int.castRingHom ℚ) x) :
    ∃ b : ℕ, 0 < b ∧ x.den = b ^ (m / Nat.gcd m f.natDegree) ∧
      y.den = b ^ (f.natDegree / Nat.gcd m f.natDegree) := by
  have hd := congrArg Rat.den hy
  rw [Rat.den_pow, den_eval_monic hf] at hd
  obtain ⟨b, hy', hx'⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl hm.ne') hd
  have hb : 0 < b := by
    by_contra! h
    have hb0 : b = 0 := Nat.eq_zero_of_le_zero h
    have he : 0 < m / Nat.gcd m f.natDegree := Nat.div_pos (Nat.gcd_le_left _ hm) (by positivity)
    simp [hb0, zero_pow he.ne'] at hx'
  exact ⟨b, hb, hx', hy'⟩

/-- The numerator after clearing the denominator is an exact \(m\)th power. -/
theorem clearedValue_eq_num_pow {f : Polynomial ℤ} (hf : f.Monic)
    {m : ℕ} {x y : ℚ}
    (hy : y ^ m = f.eval₂ (Int.castRingHom ℚ) x) :
    clearedValue f x = y.num ^ m := by
  have hd : ((y ^ m).den : ℚ) ≠ 0 := by exact_mod_cast (y ^ m).den_nz
  have hre := (eq_div_iff hd).mp (y ^ m).num_div_den.symm
  rw [Rat.num_pow, hy, den_eval_monic hf, Nat.cast_pow, eval_mul_den_pow_eq_cleared hf] at hre
  exact_mod_cast hre

/-- The radical of the value of the binary form with infinity marked divides
the radical of the denominator root times the absolute numerator of \(y\). -/
theorem markedValue_radical_dvd {f : Polynomial ℤ} (hf : f.Monic)
    {m : ℕ} (hm : 0 < m) {x y : ℚ}
    (hy : y ^ m = f.eval₂ (Int.castRingHom ℚ) x) :
    ∃ b : ℕ, 0 < b ∧ x.den = b ^ (m / Nat.gcd m f.natDegree) ∧
      y.den = b ^ (f.natDegree / Nat.gcd m f.natDegree) ∧
      radical (x.den * (clearedValue f x).natAbs) ∣ radical b * y.num.natAbs := by
  obtain ⟨b, hb, hx, hyden⟩ := superelliptic_denominators hf hm hy
  refine ⟨b, hb, hx, hyden, ?_⟩
  have he : 0 < m / Nat.gcd m f.natDegree := Nat.div_pos (Nat.gcd_le_left _ hm) (by positivity)
  rw [hx, clearedValue_eq_num_pow hf hy, Int.natAbs_pow]
  apply radical_mul_dvd.trans
  rw [radical_pow _ he.ne', radical_pow _ hm.ne']
  exact Nat.mul_dvd_mul_left _ radical_dvd_self

end RadicalMultiplicity
