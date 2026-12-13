import RadicalMultiplicity.Counting
import Mathlib.Tactic.NormNum

/-! The numerical comparison is symbolic in the large obstruction parameters. -/

namespace RadicalMultiplicity

set_option autoImplicit false

/-- The six-level comparison in terms of the binary exponent of the
parameter cap. -/
theorem finite_threshold_below_tower_of_exponent (Z b u : ℕ)
    (hu : 0 < u) (hZ : Z ≤ 2 ^ u) (hexp : 3 + u * 6 < 2 ^ b) :
    let B : ℕ := 2 ^ (Z ^ 6)
    let K : ℕ := 2 ^ (2 * B ^ 4)
    let X := K ^ 6 * B
    let H : ℕ := 2 ^ (2 * X ^ 2)
    2 ^ (8 * H) < tower 6 b := by
  dsimp only
  let B : ℕ := 2 ^ (Z ^ 6)
  let K : ℕ := 2 ^ (2 * B ^ 4)
  let X := K ^ 6 * B
  let H : ℕ := 2 ^ (2 * X ^ 2)
  change 2 ^ (8 * H) < tower 6 b
  have hf : 5 + 4 * Z ^ 6 < tower 2 b := by
    have hpow : Z ^ 6 ≤ 2 ^ (u * 6) := by
      rw [pow_mul]
      exact pow_le_pow_left' hZ 6
    have hpos : 2 ≤ (2 : ℕ) ^ (u * 6) := by
      change (2 : ℕ) ^ 1 ≤ 2 ^ (u * 6)
      exact Nat.pow_le_pow_right (by decide) (by omega)
    calc
      5 + 4 * Z ^ 6 ≤ 8 * 2 ^ (u * 6) := by omega
      _ = 2 ^ (3 + u * 6) := by rw [pow_add]; rfl
      _ < tower 2 b := pow_lt_tower_succ (by simpa only [tower_one] using hexp)
  have hK : K ^ 16 < tower 4 b := by
    have he : 2 * B ^ 4 * 16 = 2 ^ (5 + 4 * Z ^ 6) := by
      calc
        _ = 32 * (2 ^ (Z ^ 6)) ^ 4 := by dsimp [B]; ring
        _ = 2 ^ (5 + 4 * Z ^ 6) := by
          rw [pow_add, mul_comm 4 (Z ^ 6), pow_mul]
          rfl
    calc
      K ^ 16 = 2 ^ (2 ^ (5 + 4 * Z ^ 6)) := by dsimp [K]; rw [← pow_mul, he]
      _ < tower 4 b :=
        pow_lt_tower_succ (pow_lt_tower_succ hf)
  have hBpos : 0 < B := Nat.pow_pos (by decide)
  have hBK : B ≤ K := by
    have hz : Z ^ 6 < B := Nat.lt_two_pow_self
    rw [show B = 2 ^ (Z ^ 6) by rfl, show K = 2 ^ (2 * B ^ 4) by rfl]
    have h : B ≤ B ^ 4 := Nat.le_pow (by decide)
    exact Nat.pow_le_pow_right (by decide)
      (hz.le.trans (h.trans (by omega)))
  have hK2 : 2 ≤ K := by
    change (2 : ℕ) ^ 1 ≤ 2 ^ (2 * B ^ 4)
    have hBp : 0 < B ^ 4 := Nat.pow_pos hBpos
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hX : X ≤ K ^ 7 := by
    rw [show X = K ^ 6 * B by rfl, pow_succ K 6]
    exact Nat.mul_le_mul_left _ hBK
  have hx2 : X ^ 2 ≤ K ^ 14 := by
    rw [show 14 = 7 * 2 by decide, pow_mul]
    exact pow_le_pow_left' hX 2
  have hK14 : 2 ≤ K ^ 14 :=
    hK2.trans (Nat.le_pow (by decide : 0 < 14))
  have hH : 3 + 2 * X ^ 2 < tower 4 b := by
    calc
      3 + 2 * X ^ 2 < 4 * K ^ 14 := by omega
      _ ≤ K ^ 2 * K ^ 14 :=
        Nat.mul_le_mul_right _ (pow_le_pow_left' hK2 2)
      _ = K ^ 16 := by rw [← pow_add]
      _ < tower 4 b := hK
  have h8 : 8 * H < tower 5 b := by
    change 8 * 2 ^ (2 * X ^ 2) < tower 5 b
    rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add]
    exact pow_lt_tower_succ hH
  exact pow_lt_tower_succ h8

/-- The six-level bound for the special four-factor parameters. -/
theorem finite_threshold_below_tower (Z q : ℕ) (hq : 13 ≤ q)
    (hZ : Z ≤ 2 ^ (1001 + 2 ^ q)) :
    let B : ℕ := 2 ^ (Z ^ 6)
    let K : ℕ := 2 ^ (2 * B ^ 4)
    let X := K ^ 6 * B
    let H : ℕ := 2 ^ (2 * X ^ 2)
    2 ^ (8 * H) < tower 6 (q + 3) := by
  apply finite_threshold_below_tower_of_exponent _ _ _ (by positivity) hZ
  have hbig : 2 ^ 13 ≤ (2 : ℕ) ^ q := Nat.pow_le_pow_right (by decide) hq
  rw [pow_add]
  omega

private theorem tower_base_le (k b : ℕ) : b ≤ tower k b := by
  induction k with
  | zero => rw [tower_zero]
  | succ k ih =>
    rw [tower_succ]
    exact ih.trans Nat.lt_two_pow_self.le

private theorem tower_strictMono (k : ℕ) : StrictMono (tower k) := by
  induction k with
  | zero => intro a b h; simpa only [tower_zero] using h
  | succ k ih => intro a b h; rw [tower_succ, tower_succ]; exact Nat.pow_lt_pow_right (by decide) (ih h)

/-- Numerical absorption of the small-height box in the worked example
`y² = x³ − 2`, given the paper's high-height count. -/
theorem elliptic_example_tower :
    2 * tower 6 (10 ^ 12 * 55 ^ 8 + 5) + 2 * (2 * 24 ^ 8 + 1) * 24 ^ 4 <
      tower 6 (10 ^ 12 * 55 ^ 8 + 6) := by
  let t : ℕ := 10 ^ 12 * 55 ^ 8 + 5
  change 2 * tower 6 t + 2 * (2 * 24 ^ 8 + 1) * 24 ^ 4 < tower 6 (t + 1)
  have ht : 62 ≤ t := by norm_num [t]
  have hsmall : 2 * (2 * 24 ^ 8 + 1) * 24 ^ 4 < (2 : ℕ) ^ 62 := by norm_num
  have hlow : (2 : ℕ) ^ 62 ≤ tower 6 t := by
    rw [tower_succ]
    exact Nat.pow_le_pow_right (by decide) (ht.trans (tower_base_le 5 t))
  have h4 : 4 * tower 6 t ≤ tower 6 (t + 1) := by
    have h := tower_strictMono 4 (Nat.lt_succ_self t)
    have h5 : tower 5 t + 2 ≤ tower 5 (t + 1) := by
      have htwo : 2 ≤ (2 : ℕ) ^ tower 4 t :=
        Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
          ((show 1 ≤ t from (by decide : 1 ≤ 62).trans ht).trans (tower_base_le 4 t))
      calc
        _ = 2 ^ tower 4 t + 2 := congrArg (· + 2) (tower_succ 4 t)
        _ ≤ 2 ^ tower 4 t + 2 ^ tower 4 t := Nat.add_le_add_left htwo _
        _ = 2 ^ tower 4 t * 2 := (Nat.mul_two _).symm
        _ = 2 ^ (tower 4 t + 1) := (pow_succ (2 : ℕ) (tower 4 t)).symm
        _ ≤ 2 ^ tower 4 (t + 1) :=
          Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.succ_le_of_lt h)
        _ = _ := (tower_succ 4 (t + 1)).symm
    calc
      _ = (2 : ℕ) ^ 2 * 2 ^ tower 5 t := congrArg (4 * ·) (tower_succ 5 t)
      _ = 2 ^ (tower 5 t + 2) := by rw [← pow_add, add_comm 2]
      _ ≤ 2 ^ tower 5 (t + 1) := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h5
      _ = _ := (tower_succ 5 (t + 1)).symm
  have hmiddle : 2 * tower 6 t + tower 6 t ≤ 4 * tower 6 t := by
    calc
      _ = 3 * tower 6 t := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by decide)
  exact (Nat.add_lt_add_left (hsmall.trans_le hlow) _).trans_le (hmiddle.trans h4)

end RadicalMultiplicity
