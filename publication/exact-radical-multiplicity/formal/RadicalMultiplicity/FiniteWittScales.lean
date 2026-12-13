module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Fixed-scale estimates for the simulation moduli in the Witt obstruction. -/

public section

namespace RadicalMultiplicity

open scoped BigOperators

set_option autoImplicit false

/-- The upstream packet-scale premise is incompatible with the fixed-target
window once the packet multiplier `gamma * n` is at least one. -/
theorem finiteWitt_upstream_packet_incompatible {H a q T : ℝ}
    (hH : 2 ≤ H) (ha : 1 ≤ a) (hq : Real.exp (H ^ 2) ≤ q)
    (hT : a * q ≤ T) (hcap : T ≤ 2 * H) : False := by
  have he : 2 * H < Real.exp (H ^ 2) := by
    have h := Real.add_one_le_exp (H ^ 2)
    nlinarith [mul_nonneg (sub_nonneg.mpr hH) (show 0 ≤ H by linarith)]
  have hq0 : 0 ≤ q := (Real.exp_nonneg _).trans hq
  have ha' : q ≤ a * q := by simpa using mul_le_mul_of_nonneg_right ha hq0
  exact (he.trans_le (hq.trans (ha'.trans (hT.trans hcap)))).false

/-- The floor defining the fixed-target packet degree gives the range needed
for interpolation when `T` belongs to the finite height window. -/
theorem finiteWitt_packet_window {H a T : ℝ} (ha : 0 < a)
    (hroom : 2 * a ≤ H) (hT : H ≤ T) (hcap : T ≤ 2 * H) :
    let q := ⌊T / a⌋₊
    H / (2 * a) ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2 * H / a ∧
      a * q ≤ T ∧ T ≤ 2 * a * q := by
  dsimp
  let q := ⌊T / a⌋₊
  have hT0 : 0 ≤ T := by linarith
  have hl : (q : ℝ) ≤ T / a := Nat.floor_le (div_nonneg hT0 ha.le)
  have hu : T / a < (q : ℝ) + 1 := Nat.lt_floor_add_one _
  have htwo : 2 ≤ T / a := (le_div_iff₀ ha).mpr (hroom.trans hT)
  have hq : T / a ≤ 2 * (q : ℝ) := by linarith
  have hq' := (div_le_iff₀ ha).mp hq
  exact ⟨(div_le_iff₀ (by positivity)).mpr (by linarith),
    hl.trans (div_le_div_of_nonneg_right hcap ha.le),
    by simpa only [mul_comm a] using (le_div_iff₀ ha).mp hl,
    by linarith only [hq']⟩

/-- The finite packet choice satisfies both interpolation lower bounds
when the smallest aperture is at least the inverse square of a cube root
of the height. Here `R` is the majorant for `gamma⁻¹` in the thresholds. -/
theorem finiteWitt_packet_interpolation {H T γ n R u σ W : ℝ}
    (hn : 1 ≤ n) (hR : 0 < R) (hγlo : 1 / R ≤ γ) (hγhi : γ ≤ 1)
    (hroom : 2 * n ≤ H) (hT : H ≤ T) (hcap : T ≤ 2 * H)
    (hu : 0 < u) (hH : u ^ 3 = H) (hσ : 1 / u ^ 2 ≤ σ)
    (hW : 2 ≤ W) (hWu : 2 * n * W ≤ u) :
    let q := ⌊T / (γ * n)⌋₊
    H / (2 * n) ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2 * R * H ∧
      γ * n * q ≤ T ∧ T ≤ 2 * (γ * n) * q ∧ W ≤ (q : ℝ) * σ ∧
      2 / σ ≤ (q : ℝ) := by
  dsimp
  let q := ⌊T / (γ * n)⌋₊
  have hn₀ : 0 < n := zero_lt_one.trans_le hn
  have hγ : 0 < γ := (by positivity : 0 < 1 / R).trans_le hγlo
  have ha : 0 < γ * n := mul_pos hγ hn₀
  have hγn : γ * n ≤ n := mul_le_of_le_one_left hn₀.le hγhi
  have haH : 2 * (γ * n) ≤ H := (mul_le_mul_of_nonneg_left hγn (by norm_num)).trans hroom
  obtain ⟨hlo, hhi, htlo, hthi⟩ := finiteWitt_packet_window ha haH hT hcap
  have hpos : 0 < H := by linarith
  have hlo' : H / (2 * n) ≤ (q : ℝ) :=
    (div_le_div_of_nonneg_left hpos.le (by positivity)
      (mul_le_mul_of_nonneg_left hγn (by norm_num))).trans hlo
  have hσ' : 0 < σ := (by positivity : 0 < 1 / u ^ 2).trans_le hσ
  have hW' : W ≤ (q : ℝ) * σ := by
    calc
      W ≤ u / (2 * n) := (le_div_iff₀ (by positivity)).mpr (by simpa [mul_comm] using hWu)
      _ = (H / (2 * n)) * (1 / u ^ 2) := by rw [← hH]; field_simp
      _ ≤ (q : ℝ) * σ := mul_le_mul hlo' hσ (by positivity) (Nat.cast_nonneg _)
  refine ⟨hlo', hhi.trans ?_, htlo, hthi, hW', (div_le_iff₀ hσ').mpr (hW.trans hW')⟩
  have hdenom : 1 / R ≤ γ * n := hγlo.trans (le_mul_of_one_le_right hγ.le hn)
  calc
    2 * H / (γ * n) ≤ 2 * H / (1 / R) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hdenom
    _ = 2 * R * H := by field_simp

/-- The power inequalities in the paper's finite parameter choice. These
use the dimension bound only through the chosen majorant `M`. -/
theorem finiteWitt_threshold_powers {Z : ℕ} (hZ : 1000 < Z) :
    let M : ℕ := 2 ^ (Z ^ 5)
    let B : ℕ := 2 ^ (Z ^ 6)
    let K : ℕ := 2 ^ (2 * B ^ 4)
    let Q := K ^ 2
    let n := K ^ 6
    let X := n * B
    let H := 2 ^ (2 * X ^ 2)
    M ^ 1000 < B ∧ 2 ^ (B ^ 4) < K ∧ Q ^ 2 ∣ n ∧ K < n ∧ 2 ^ (X ^ 2) < H := by
  dsimp only
  let B : ℕ := 2 ^ (Z ^ 6)
  let K : ℕ := 2 ^ (2 * B ^ 4)
  let X := K ^ 6 * B
  change ((2 : ℕ) ^ (Z ^ 5)) ^ 1000 < B ∧ 2 ^ (B ^ 4) < K ∧
    (K ^ 2) ^ 2 ∣ K ^ 6 ∧ K < K ^ 6 ∧ 2 ^ (X ^ 2) < 2 ^ (2 * X ^ 2)
  have hZpos : 0 < Z := (by decide : 0 < 1000).trans hZ
  have hB : 0 < B := pow_pos (by decide) _
  have hK : 1 < K := Nat.one_lt_pow (Nat.mul_pos (by decide) (Nat.pow_pos hB)).ne' (by decide)
  have hX : 0 < X := Nat.mul_pos (pow_pos (lt_trans Nat.zero_lt_one hK) _) hB
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← pow_mul, show B = 2 ^ (Z ^ 6) by rfl, pow_succ Z 5]
    exact Nat.pow_lt_pow_right (by decide) (Nat.mul_lt_mul_of_pos_left hZ (Nat.pow_pos hZpos))
  · exact Nat.pow_lt_pow_right (by decide) (by have h := Nat.pow_pos hB (n := 4); omega)
  · rw [← pow_mul]
    exact pow_dvd_pow _ (by decide)
  · simpa only [pow_one] using Nat.pow_lt_pow_right hK (show 1 < (6 : ℕ) by decide)
  · exact Nat.pow_lt_pow_right (by decide) (by have h := Nat.pow_pos hX (n := 2); omega)

/-- The paper's choice `n = K^6` fails the upstream Lean requirement
`exp K ≤ n` for every digit parameter `K > 7!`. -/
theorem finiteWitt_channels_lt_exp {K : ℝ} (hK : 5040 < K) : K ^ 6 < Real.exp K := by
  have hk : 0 < K := (by norm_num : (0 : ℝ) < 5040).trans hK
  have hfac : (Nat.factorial 7 : ℝ) = 5040 := by norm_num [Nat.factorial]
  have hexp := Real.pow_div_factorial_le_exp K hk.le 7
  rw [hfac] at hexp
  apply lt_of_lt_of_le _ hexp
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 5040), pow_succ K 6, mul_comm (K ^ 6) 5040,
    mul_comm (K ^ 6) K]
  exact mul_lt_mul_of_pos_right hK (pow_pos hk _)

/-- The height room at the paper's finite exponential cutoff, with the
exponent taken over the integers. -/
theorem finiteWitt_height_room {X : ℕ} (hX : 20000 ≤ X) {H : ℝ}
    (hH : (2 : ℝ) ^ (X ^ 2) < H) : Real.exp (10000 * (X : ℝ)) < H := by
  have hX' : (20000 : ℝ) ≤ X := by exact_mod_cast hX
  have hlog : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hbound : 10000 * (X : ℝ) ≤ ((X : ℝ) ^ 2) * Real.log 2 := by
    calc
      _ ≤ ((X : ℝ) ^ 2) * (1 / 2 : ℝ) := by nlinarith [mul_nonneg (sub_nonneg.mpr hX') (Nat.cast_nonneg (α := ℝ) X)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog (sq_nonneg _)
  have hh := Real.exp_le_exp.mpr hbound
  rw [← Nat.cast_pow, ← Real.log_pow, Real.exp_log (by positivity)] at hh
  exact hh.trans_lt hH

/-- At a fixed allowed `T`, the product of the simulation moduli has log
size at least `5 T H`. The count and lower sizes are those of the finite
obstruction, with a prime per group. -/
theorem finiteWitt_simulation_supply {X T : ℕ} (hX : 20000 ≤ X) {H : ℝ}
    (hH : (2 : ℝ) ^ (X ^ 2) < H) (hT : H ≤ T)
    {ι : Type*} [Fintype ι] (primes : ι → ℕ)
    (hcount : Real.exp (900 * (X : ℝ)) ≤ Fintype.card ι)
    (hprime : ∀ i, (primes i).Prime)
    (hlo : ∀ i, Real.exp (-400 * (X : ℝ)) * H ≤ Real.log (primes i)) :
    let prec := ⌊Real.exp (-10 * (X : ℝ)) * T⌋₊
    5 * ((T : ℝ) * H) ≤ Real.log ((∏ i, primes i ^ prec : ℕ) : ℝ) := by
  classical
  let x : ℝ := X
  let a := Real.exp (-10 * x) * T
  let prec := ⌊a⌋₊
  change 5 * ((T : ℝ) * H) ≤ Real.log ((∏ i, primes i ^ prec : ℕ) : ℝ)
  have hx : 20000 ≤ x := by
    change (20000 : ℝ) ≤ (X : ℝ)
    exact_mod_cast hX
  have hroom := finiteWitt_height_room hX hH
  have hposH : 0 < H := (Real.exp_pos _).trans hroom
  have hTa : (2 : ℝ) ≤ a := by
    calc
      _ ≤ 9990 * x + 1 := by linarith
      _ ≤ Real.exp (9990 * x) := Real.add_one_le_exp _
      _ = Real.exp (-10 * x) * Real.exp (10000 * x) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hroom.le.trans hT) (Real.exp_nonneg _)
  have hprec : a / 2 ≤ (prec : ℝ) := by
    have hh := Nat.lt_floor_add_one a
    linarith
  have hfactor : (5 : ℝ) ≤ Real.exp (490 * x) / 2 := by
    have he := Real.add_one_le_exp (490 * x)
    linarith
  have hprod : Real.log ((∏ i, primes i ^ prec : ℕ) : ℝ) =
      ∑ i, (prec : ℝ) * Real.log (primes i) := by
    push_cast
    rw [Real.log_prod (fun i _ => pow_ne_zero _ (by exact_mod_cast (hprime i).ne_zero))]
    simp only [Real.log_pow]
  have hsum : (Fintype.card ι : ℝ) * ((prec : ℝ) * (Real.exp (-400 * x) * H)) ≤
      ∑ i, (prec : ℝ) * Real.log (primes i) := by
    have h := Finset.sum_le_sum fun (i : ι) (_ : i ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hlo i) (Nat.cast_nonneg (α := ℝ) prec)
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h
  calc
    _ ≤ Real.exp (490 * x) / 2 * ((T : ℝ) * H) :=
      mul_le_mul_of_nonneg_right hfactor (by positivity)
    _ = Real.exp (900 * x) * (a / 2 * (Real.exp (-400 * x) * H)) := by
      have he : Real.exp (900 * x) * Real.exp (-10 * x) * Real.exp (-400 * x) =
          Real.exp (490 * x) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [← he]
      dsimp [a]
      ring
    _ ≤ (Fintype.card ι : ℝ) * ((prec : ℝ) * (Real.exp (-400 * x) * H)) := by
      gcongr
    _ ≤ _ := hprod ▸ hsum

end RadicalMultiplicity
