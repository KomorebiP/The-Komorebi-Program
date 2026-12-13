import Mathlib.Data.Nat.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring

/-! The numerical bound on the recurrence in the Witt elimination step. -/

namespace RadicalMultiplicity

set_option autoImplicit false

def eliminationStep (a : ℕ) : ℕ := a * (1 + a)

private theorem eliminationStep_pos {a : ℕ} (ha : 0 < a) : 0 < eliminationStep a := by
  exact Nat.mul_pos ha (by omega)

/-- After `k` eliminations, twice the resulting degree is bounded by
repeated squaring of twice the initial degree. -/
theorem elimination_degree_le {a : ℕ} (ha : 0 < a) (k : ℕ) :
    2 * (eliminationStep^[k] a) ≤ (2 * a) ^ (2 ^ k) := by
  have hpos : ∀ j : ℕ, 0 < eliminationStep^[j] a := by
    intro j
    induction j with
    | zero => exact ha
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact eliminationStep_pos ih
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ (2 : ℕ), pow_mul]
    let b := eliminationStep^[k] a
    calc
      2 * eliminationStep b = (2 * b) * (1 + b) := by unfold eliminationStep; ring
      _ ≤ (2 * b) * (2 * b) := Nat.mul_le_mul_left _ (by have := hpos k; change 0 < b at this; omega)
      _ = (2 * b) ^ 2 := by rw [pow_two]
      _ ≤ _ := Nat.pow_le_pow_left ih _

/-- A double-exponential majorant in a common bound for the number of
steps and the logarithm of the initial degree. -/
theorem elimination_degree_double_exp {a steps z : ℕ} (ha : 0 < a)
    (hinitial : 2 * a ≤ 2 ^ z) (hsteps : steps ≤ z) :
    eliminationStep^[steps] a ≤ 2 ^ (2 ^ (2 * z)) := by
  calc
    eliminationStep^[steps] a ≤ 2 * (eliminationStep^[steps] a) := by omega
    _ ≤ (2 * a) ^ (2 ^ steps) := elimination_degree_le ha steps
    _ ≤ (2 ^ z) ^ (2 ^ steps) := Nat.pow_le_pow_left hinitial _
    _ = 2 ^ (z * 2 ^ steps) := by rw [pow_mul]
    _ ≤ 2 ^ (2 ^ (2 * z)) := by
      apply Nat.pow_le_pow_right (by decide)
      rw [two_mul, pow_add]
      exact Nat.mul_le_mul (Nat.lt_two_pow_self.le) (Nat.pow_le_pow_right (by decide) hsteps)

end RadicalMultiplicity
