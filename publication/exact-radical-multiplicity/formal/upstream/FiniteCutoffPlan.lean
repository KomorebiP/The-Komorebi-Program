import OAI.NumberTheory.ABC.Transport.ExpansionSchedule
import OAI.NumberTheory.ABC.Transport.BoxSpec
import RadicalMultiplicity.FiniteWittScales
import Mathlib.Algebra.Order.Archimedean.Basic

/-! Realize the grid and packet scales used by the finite network. -/

namespace RadicalMultiplicity

open OAI.NumberTheory.ABC.Transport.Expansion

/-- Round up to within one geometric grid step. -/
theorem finiteGrid_cross {s L c : ℝ} (hs : 1 ≤ s) (hL : 0 < L) (hc : L ≤ c) :
    ∃ j : ℕ, c ≤ level s L j ∧ level s L j ≤ (1 + 1/(8*s))*c := by
  let r := 1 + 1 / (8 * s)
  have hs₀ := zero_lt_one.trans_le hs
  have hr : 1 < r := by dsimp [r]; linarith only [show 0 < 1/(8*s) by positivity]
  obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near ((one_le_div hL).mpr hc) hr
  refine ⟨j+1, ((div_lt_iff₀ hL).mp hj').le, ?_⟩
  change r ^ (j+1) * L ≤ r*c
  rw [pow_succ', mul_assoc]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hL).mp hj) (zero_le_one.trans hr.le)

/-- The geometric endpoints and the size and leakage facts passed to the
finite common-list network. -/
structure FiniteCutoffGrid (s X B H k W κ R : ℝ) where
  jHub : ℕ
  jBuffer : ℕ
  jSkeleton : ℕ
  jTop : ℕ
  start_large : R^8 ≤ B/(2*W)
  hub_upper : level s (B/(2*W)) jHub ≤ R*B
  hub_leak : (κ+1)*B ≤ level s (B/(2*W)) jHub / (64*s)
  hub_small : level s (B/(2*W)) jHub ≤ Real.exp (-388*X)*H
  buffer_lower : Real.exp (-300*X)*H ≤ level s (level s (B/(2*W)) jHub) jBuffer
  buffer_upper : level s (level s (B/(2*W)) jHub) jBuffer ≤ 2*Real.exp (-300*X)*H
  buffer_leak : X ≤ level s (level s (B/(2*W)) jHub) jBuffer / (16*s)
  skeleton_upper : level s (level s (B/(2*W)) jHub) jSkeleton ≤ 2*Real.exp (-388*X)*H
  skeleton_lower : Real.exp (-388*X)*H ≤ level s (level s (B/(2*W)) jHub) jSkeleton
  hub_to_skeleton : level s (B/(2*W)) jHub ≤ level s (level s (B/(2*W)) jHub) jSkeleton
  top_lower : 10*(H/k) ≤ level s (level s (level s (B/(2*W)) jHub) jSkeleton) jTop
  top_upper : level s (level s (level s (B/(2*W)) jHub) jSkeleton) jTop ≤ 10*(1+1/(8*s))*(H/k)
  top_height : level s (level s (level s (B/(2*W)) jHub) jSkeleton) jTop ≤ H
  top_ratio : level s (level s (level s (B/(2*W)) jHub) jSkeleton) jTop ≤
    Real.exp (500*X)*level s (level s (B/(2*W)) jHub) jSkeleton
  top_leak : (κ+1)*B ≤ level s (level s (level s (B/(2*W)) jHub) jSkeleton) jTop / (16*s)

/-- Construct the scales at the fixed cutoff, from the macro bounds on
the parameters. -/
theorem finiteWitt_grid_scales {X : ℕ} {s B H k W κ R : ℝ}
    (hX : 20000 ≤ X) (hH : (2:ℝ)^(X^2) < H)
    (hs : 1 ≤ s) (hsX : s ≤ X) (hR : 1000 ≤ R) (hB : R^1000 < B)
    (hW : 1 ≤ W) (hWR : W ≤ R) (hκ : 0 ≤ κ) (hdom : 128*s*(κ+1) ≤ R)
    (hRB : R*B ≤ X) (hk : 20 ≤ k) (hkX : k ≤ X) :
    Nonempty (FiniteCutoffGrid s X B H k W κ R) := by
  let x : ℝ := X
  have hx : 20000 ≤ x := by dsimp [x]; exact_mod_cast hX
  have hx₀ : 0 ≤ x := by linarith
  have hH' := finiteWitt_height_room hX hH
  have hH₀ := (Real.exp_pos _).trans hH'
  have hR₁ : 1 ≤ R := by linarith
  have hR₀ := zero_le_one.trans hR₁
  have hB₀ : 0 < B := (pow_pos (zero_lt_one.trans_le hR₁) _).trans hB
  have hs₀ := zero_lt_one.trans_le hs
  have hk₀ : 0 < k := by linarith
  let L := B/(2*W)
  let r := 1+1/(8*s)
  have hL : 0 < L := by dsimp [L]; positivity
  have hr : r ≤ 2 := by
    have h : 1/(8*s) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    dsimp [r]; linarith only [h]
  have hr₀ : 0 ≤ r := by dsimp [r]; positivity
  have hL' : R^8 ≤ L := (le_div_iff₀ (by positivity)).mpr (by
    have h₁ := mul_le_mul_of_nonneg_left hWR (pow_nonneg hR₀ 8)
    have h₂ := mul_le_mul_of_nonneg_right (show 2 ≤ R by linarith) (pow_nonneg hR₀ 9)
    have h₃ := (pow_le_pow_right₀ hR₁ (show 10 ≤ 1000 by decide)).trans hB.le
    nlinarith only [h₁, h₂, h₃])
  have hStart : L ≤ 64*s*(κ+1)*B := by
    have hhalf : L ≤ B := (div_le_iff₀ (by positivity)).mpr
      (by nlinarith only [mul_le_mul_of_nonneg_right hW hB₀.le,hB₀.le])
    have hLead : 1 ≤ 64*s*(κ+1) := by
      nlinarith only [hs,hκ,mul_nonneg (show 0 ≤ s-1 by linarith) hκ]
    exact hhalf.trans (le_mul_of_one_le_left hB₀.le hLead)
  obtain ⟨j, hj, hj'⟩ := finiteGrid_cross hs hL hStart
  let U := level s L j
  have hU : U ≤ R*B := calc
    _ ≤ r*(64*s*(κ+1)*B) := hj'
    _ ≤ 2*(64*s*(κ+1)*B) := mul_le_mul_of_nonneg_right hr (by positivity)
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hdom hB₀.le]
  have hU₀ : 0 < U := hL.trans_le (hStart.trans hj)
  have hULeak : (κ+1)*B ≤ U/(64*s) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [hj]
  have grow (c : ℝ) : Real.exp ((10000-c)*x) ≤ Real.exp (-c*x)*H := by
    calc
      _ = Real.exp (-c*x)*Real.exp (10000*x) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hH'.le (Real.exp_nonneg _)
  have hskX : x ≤ Real.exp (-388*x)*H := calc
    _ ≤ Real.exp (9612*x) := by linarith only [hx, Real.add_one_le_exp (9612*x)]
    _ ≤ _ := by simpa only [show (10000-388:ℝ) = 9612 by norm_num] using grow 388
  have hUsmall := (hU.trans hRB).trans hskX
  obtain ⟨v, hv, hv'⟩ := finiteGrid_cross hs hU₀ hUsmall
  obtain ⟨b, hb, hb'⟩ := finiteGrid_cross hs hU₀
    (hUsmall.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hx])) hH₀.le) :
      U ≤ Real.exp (-300*x)*H)
  let Sk := level s U v
  let Lb := level s U b
  have hSk : Sk ≤ 2*Real.exp (-388*x)*H := by
    exact hv'.trans (by
      have h := mul_le_mul_of_nonneg_right hr (show 0 ≤ Real.exp (-388*x)*H by positivity)
      linarith only [h])
  have hLb : Lb ≤ 2*Real.exp (-300*x)*H := by
    refine hb'.trans ?_
    have h := mul_le_mul_of_nonneg_right hr (show 0 ≤ Real.exp (-300*x)*H by positivity)
    linarith only [h]
  have hLbLeak : x ≤ Lb/(16*s) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have he := Real.pow_div_factorial_le_exp (9700*x) (by positivity) 2
    norm_num [Nat.factorial] at he
    have hUg : Real.exp (9700*x) ≤ Lb :=
      (show Real.exp (9700*x) ≤ Real.exp (-300*x)*H by
        simpa only [show (10000-300:ℝ) = 9700 by norm_num] using grow 300).trans hb
    nlinarith only [he, hUg, mul_le_mul_of_nonneg_right hsX hx₀, sq_nonneg x]
  have hmeet : Sk ≤ 10*(H/k) := by
    refine hSk.trans ?_
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hk₀).mpr
    have he : k ≤ Real.exp (388*x) := hkX.trans (by linarith only [hx, Real.add_one_le_exp (388*x)])
    have hh := mul_le_mul_of_nonneg_left he (show 0 ≤ Real.exp (-388*x) by positivity)
    rw [← Real.exp_add, show -388*x + 388*x = 0 by ring, Real.exp_zero] at hh
    nlinarith only [mul_le_mul_of_nonneg_right hh hH₀.le, hH₀.le]
  have hSk₀ : 0 < Sk := hU₀.trans_le (hUsmall.trans hv)
  obtain ⟨t, ht, ht'⟩ := finiteGrid_cross hs hSk₀ hmeet
  let Y := level s Sk t
  have hYH : Y ≤ H := by
    refine ht'.trans ?_
    have hh : r*10 ≤ k := by linarith only [hr,hk]
    have hp := mul_le_mul_of_nonneg_right hh (div_nonneg hH₀.le hk₀.le)
    rw [mul_div_cancel₀ _ hk₀.ne'] at hp
    linarith only [hp]
  have hratio : Y ≤ Real.exp (500*x)*Sk := by
    have he := mul_le_mul_of_nonneg_left hv (Real.exp_nonneg (388*x))
    rw [← mul_assoc, ← Real.exp_add, show 388*x + -388*x = 0 by ring, Real.exp_zero, one_mul] at he
    exact hYH.trans (he.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by linarith only [hx])) hSk₀.le))
  have hYLeak : (κ+1)*B ≤ Y/(16*s) := by
    refine hULeak.trans ?_
    have hUY := (hUsmall.trans hv).trans (hmeet.trans ht)
    calc
      _ ≤ Y/(64*s) := div_le_div_of_nonneg_right hUY (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (hU₀.le.trans hUY) (by positivity) (by linarith)
  exact ⟨⟨j, b, v, t, hL', hU, hULeak, hUsmall, hb, hLb, hLbLeak,
    hSk, hv, hUsmall.trans hv, ht, by linarith only [ht'], hYH, hratio, hYLeak⟩⟩

#print axioms finiteGrid_cross
#print axioms finiteWitt_grid_scales

/-- Realize the fixed probe degree, finite packet degree, and positive
simulation precision at the height cutoff. -/
theorem finiteWitt_ceiling_packet {X n : ℕ} (hX : 20000 ≤ X) (hn : 0 < n) (hnX : n ≤ X)
    {H γ R : ℝ} (hH : (2:ℝ)^(X^2) < H)
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hγR : 1/γ ≤ R) :
    let T := ⌈H⌉₊
    let q := ⌊(T : ℝ)/(γ*n)⌋₊
    let b := ⌊Real.exp (-10*(X:ℝ))*T⌋₊
    H ≤ (T : ℝ) ∧ (T : ℝ) ≤ 2*H ∧
    H / (2*(n:ℝ)) ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2*R*H ∧
    (n:ℝ)*q ≤ T/γ ∧ (T : ℝ) ≤ 2*(n:ℝ)*q ∧
    0 < b ∧ (b : ℝ) ≤ Real.exp (-10*(X:ℝ))*T := by
  intro T q b
  have Hroom := finiteWitt_height_room hX hH
  have hH₀ := (Real.exp_pos _).trans Hroom
  have hX₁ : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hH₁ : 1 ≤ H := (Real.one_le_exp (by positivity)).trans Hroom.le
  have hT : H ≤ (T : ℝ) := Nat.le_ceil _
  have hTc : (T : ℝ) ≤ 2*H :=
    (Nat.ceil_lt_add_one hH₀.le).le.trans (by linarith only [hH₁])
  have hn₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hnX' : (n:ℝ) ≤ X := by exact_mod_cast hnX
  have h2n : 2*(n:ℝ) ≤ H := by
    linarith only [hnX', hX₁, Hroom, Real.add_one_le_exp (10000*(X:ℝ))]
  have hγn : γ*(n:ℝ) ≤ n := mul_le_of_le_one_left hn₀.le hγ₁
  obtain ⟨low, high, lo, hi⟩ := finiteWitt_packet_window (mul_pos hγ hn₀)
    ((mul_le_mul_of_nonneg_left hγn (by norm_num)).trans h2n) hT hTc
  have hγq : (n:ℝ)*q ≤ T/γ := (le_div_iff₀ hγ).mpr (by linarith only [lo])
  have hTq : (T : ℝ) ≤ 2*(n:ℝ)*q :=
    hi.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hγn (by norm_num)) (Nat.cast_nonneg _))
  have hqH : (q : ℝ) ≤ 2*R*H := by
    refine high.trans ?_
    have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hde : γ ≤ γ*(n:ℝ) := le_mul_of_one_le_right hγ.le hn₁
    calc
      _ ≤ 2*H/γ := div_le_div_of_nonneg_left (by positivity) hγ hde
      _ = (1/γ)*(2*H) := by ring
      _ ≤ R*(2*H) := mul_le_mul_of_nonneg_right hγR (by positivity)
      _ = _ := by ring
  have hprec : 2 ≤ Real.exp (-10*(X:ℝ))*T := calc
    _ ≤ Real.exp (9990*(X:ℝ)) := by linarith only [hX₁, Real.add_one_le_exp (9990*(X:ℝ))]
    _ = Real.exp (-10*(X:ℝ))*Real.exp (10000*(X:ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Hroom.le.trans hT) (Real.exp_nonneg _)
  refine ⟨hT, hTc, (div_le_div_of_nonneg_left hH₀.le (by positivity)
    (mul_le_mul_of_nonneg_left hγn (by norm_num))).trans low, hqH, hγq, hTq, ?_, Nat.floor_le (by positivity)⟩
  exact Nat.floor_pos.mpr (one_le_two.trans hprec)

/-- Bound the actual Lean word length by the paper's integer majorant
and verify the exponential factor used in the cutoff schedule. -/
theorem finiteWitt_word_majorant {Z s : ℕ} (hZ : 1000 < Z) (hsZ : s ≤ Z) :
    let R : ℕ := 2^(Z^5)
    OAI.NumberTheory.ABC.Transport.wordLength s ≤ R ∧ Real.exp ((s:ℝ)^2) ≤ (R:ℝ) := by
  intro R
  have hz : (1000:ℝ) ≤ Z := by exact_mod_cast hZ.le
  have hsz : (s:ℝ) ≤ Z := by exact_mod_cast hsZ
  have hzs : 5 * Z ≤ Z^5 := by
    have hh : 5 ≤ Z^4 := (by decide : 5 ≤ 1000^4).trans (Nat.pow_le_pow_left hZ.le _)
    have hp := Nat.mul_le_mul_left Z hh
    simpa only [mul_comm, ← pow_succ'] using hp
  constructor
  · unfold OAI.NumberTheory.ABC.Transport.wordLength
    change (s+1)^2 * 8^s ≤ (2:ℕ)^(Z^5)
    have hu : s+1 ≤ 2^s := Nat.succ_le_of_lt s.lt_two_pow_self
    calc
      _ ≤ ((2:ℕ)^s)^2 * ((2:ℕ)^3)^s := Nat.mul_le_mul (Nat.pow_le_pow_left hu _) (by rfl)
      _ = 2^(5*s) := by rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
      _ ≤ _ := Nat.pow_le_pow_right (by decide) ((Nat.mul_le_mul_left _ hsZ).trans hzs)
  · have hlog : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hpow : (2:ℝ)*(Z:ℝ)^2 ≤ (Z:ℝ)^5 := by
      have hh : (2:ℝ) ≤ (Z:ℝ)^3 := (by norm_num : (2:ℝ) ≤ 1000^3).trans
        (pow_le_pow_left₀ (by norm_num) hz 3)
      nlinarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (Z:ℝ))]
    have hh : (s:ℝ)^2 ≤ ((Z:ℝ)^5) * Real.log 2 := by
      have hle := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) s) hsz 2
      nlinarith only [hle, hpow, mul_le_mul_of_nonneg_left hlog (pow_nonneg (Nat.cast_nonneg (α := ℝ) Z) 5)]
    calc
      _ ≤ Real.exp ((Z:ℝ)^5 * Real.log 2) := Real.exp_le_exp.mpr hh
      _ = (R:ℝ) := by
        rw [show (Z:ℝ)^5 = ((Z^5:ℕ):ℝ) by push_cast; rfl, Real.exp_nat_mul,
          Real.exp_log (by norm_num : (0:ℝ) < 2)]
        norm_cast

#print axioms finiteWitt_ceiling_packet
#print axioms finiteWitt_word_majorant

/-- The numerical majorant and the root of the digit scale for the
paper's choices (R=2^{Z^5}), (B=2^{Z^6}), (k=2^{2B^4}).
All comparisons are symbolic. -/
theorem finiteWitt_exact_threshold_margins {Z : ℕ} (hZ : 1000 < Z) :
    let R : ℕ := 2^(Z^5)
    let B : ℕ := 2^(Z^6)
    let rootK : ℕ := 2^(B^4)
    let k : ℕ := 2^(2*B^4)
    let n := k^6
    let X := n*B
    1000 ≤ R ∧ Z^64 ≤ R ∧ R^1000 < B ∧ 2*R ≤ B ∧ 2*R ≤ n ∧
    n ≤ X ∧ k ≤ X ∧ 20000 ≤ X ∧
    rootK^2 = k ∧ Real.exp ((B:ℝ)^2) ≤ (rootK:ℝ) ∧
    (320:ℝ)*R ≤ (rootK:ℝ) ∧ 4*(R:ℝ)^10 ≤ (k:ℝ) := by
  intro R B rootK k n X
  have hZ₁ : 1 ≤ Z := by omega
  have hR : 1000 ≤ R := hZ.le.trans
    (Z.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (le_self_pow₀ hZ₁ (by decide))))
  have hR₁ : 1 ≤ R := by omega
  have hpow : Z^64 ≤ R := calc
    _ ≤ (2^Z:ℕ)^64 := Nat.pow_le_pow_left Z.lt_two_pow_self.le _
    _ = 2^(Z*64) := by rw [← pow_mul]
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      have hh : (64:ℕ) ≤ Z^4 := (by decide : 64 ≤ 1000^4).trans (Nat.pow_le_pow_left hZ.le _)
      exact (Nat.mul_le_mul_left Z hh).trans_eq (by ring)
  have hRB : R^1000 < B := (finiteWitt_threshold_powers hZ).1
  have h2RB : 2*R ≤ B := calc
    _ ≤ R^2 := by
      have hr : 2 ≤ R := by omega
      simpa only [pow_two] using Nat.mul_le_mul_right R hr
    _ ≤ R^1000 := pow_le_pow_right₀ hR₁ (by decide)
    _ ≤ _ := hRB.le
  have hB : 2000 ≤ B := by omega
  have hB₁ : 1 ≤ B := by omega
  have hBk : B ≤ k := B.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide)
    ((le_self_pow₀ hB₁ (by decide : 4 ≠ 0)).trans (by omega)))
  have hk : k ≤ n := le_self_pow₀ (hB₁.trans hBk) (by decide)
  have hnB : B ≤ n := hBk.trans hk
  have hnX : n ≤ X := by dsimp [X]; simpa using Nat.mul_le_mul_left n hB₁
  have hX : 20000 ≤ X := (by decide : 20000 ≤ 2000*2000).trans
    (Nat.mul_le_mul (hB.trans hnB) hB)
  have hsquare : rootK^2 = k := by dsimp [rootK,k]; rw [← pow_mul, mul_comm]
  have hBr : (2000:ℝ) ≤ B := by exact_mod_cast hB
  have hBR : (R:ℝ) ≤ B := by exact_mod_cast (show R ≤ B by omega)
  have hRoom : Real.exp ((B:ℝ)^2) ≤ (rootK:ℝ) := calc
    _ ≤ Real.exp (((B^4:ℕ):ℝ)*Real.log 2) := Real.exp_le_exp.mpr (by
      push_cast
      have hsq : (2:ℝ) ≤ (B:ℝ)^2 := by nlinarith only [hBr, sq_nonneg ((B:ℝ)-2000)]
      have hlog : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith only [mul_le_mul_of_nonneg_right hsq (sq_nonneg (B:ℝ)),
        mul_le_mul_of_nonneg_left hlog (pow_nonneg (Nat.cast_nonneg (α := ℝ) B) 4)])
    _ = _ := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ)<2)]; exact_mod_cast rfl
  have hroot : 320*(R:ℝ) ≤ (rootK:ℝ) := (show 320*(R:ℝ) ≤ Real.exp ((B:ℝ)^2) by
    nlinarith only [hBR, Real.add_one_le_exp ((B:ℝ)^2),
      mul_le_mul_of_nonneg_right hBr (Nat.cast_nonneg (α := ℝ) B)]).trans hRoom
  have hpow' : 2*(R:ℝ)^5 ≤ (rootK:ℝ) := by
    have hh := Real.pow_div_factorial_le_exp ((B:ℝ)^2) (by positivity) 3
    norm_num [Nat.factorial] at hh
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) R) hBR 5
    exact (show 2*(R:ℝ)^5 ≤ Real.exp ((B:ℝ)^2) by
      nlinarith only [hh,hp,mul_le_mul_of_nonneg_right
        (show (12:ℝ) ≤ B by linarith) (pow_nonneg (Nat.cast_nonneg (α := ℝ) B) 5)]).trans hRoom
  have hk' : 4*(R:ℝ)^10 ≤ (k:ℝ) := calc
    _ = (2*(R:ℝ)^5)^2 := by ring
    _ ≤ (rootK:ℝ)^2 := pow_le_pow_left₀ (by positivity) hpow' _
    _ = _ := by exact_mod_cast hsquare
  exact ⟨hR,hpow,hRB,h2RB,h2RB.trans hnB,hnX,hk.trans hnX,hX,hsquare,hRoom,hroot,hk'⟩

/-- The archimedean expansion factor at the hub is within the two
price allowances at the cutoff. -/
theorem finiteWitt_hub_height {U B X R γ rootK : ℝ}
    (hR : 1 ≤ R) (hB : 2 ≤ B) (hRB : R ≤ B) (hU : U ≤ R*B)
    (hX : 2*R*B ≤ X) (hγ : 1/γ ≤ R)
    (hroot : Real.exp (B^2) ≤ rootK) :
    Real.exp (U/32)/γ ≤ Real.exp X ∧ Real.exp (U/32)/γ ≤ rootK := by
  have hr := (Real.add_one_le_exp R)
  have hupper : Real.exp (U/32)/γ ≤ Real.exp (U/32+R) := by
    rw [div_eq_mul_one_div,Real.exp_add]
    exact mul_le_mul_of_nonneg_left (hγ.trans (by linarith only [hr])) (Real.exp_nonneg _)
  have hrB := mul_le_mul_of_nonneg_left hB (zero_le_one.trans hR)
  have hpos : 0 ≤ R*B := by linarith only [hrB,hR]
  refine ⟨hupper.trans (Real.exp_le_exp.mpr (by linarith only [hU,hX,hrB,hpos])),
    hupper.trans ((Real.exp_le_exp.mpr ?_).trans hroot)⟩
  nlinarith only [hU,hrB,hpos,mul_le_mul_of_nonneg_right hRB (show 0 ≤ B by linarith)]

#print axioms finiteWitt_exact_threshold_margins
#print axioms finiteWitt_hub_height

/-- The polynomial bound for the leakage parameter pays for the hub
crossing at the exact cutoff. -/
theorem finiteWitt_hub_leakage_room {Z s : ℕ} (hZ : 1000 < Z) (hs : s ≤ Z)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκZ : κ ≤ (Z:ℝ)^50) :
    128*(s:ℝ)*(κ+1) ≤ ((2^(Z^5):ℕ):ℝ) := by
  have hZr : (1000:ℝ) ≤ Z := by exact_mod_cast hZ.le
  have hs' : (s:ℝ) ≤ Z := by exact_mod_cast hs
  have hz : (1:ℝ) ≤ Z := by linarith
  have hpow : (1:ℝ) ≤ (Z:ℝ)^50 := one_le_pow₀ hz
  have hsize : Z^64 ≤ 2^(Z^5) := (finiteWitt_exact_threshold_margins hZ).2.1
  calc
    _ ≤ (128*(Z:ℝ))*(2*(Z:ℝ)^50) := mul_le_mul (by linarith only [hs'])
      (by linarith only [hκZ,hpow]) (by linarith only [hκ]) (by positivity)
    _ = 256*(Z:ℝ)^51 := by ring
    _ ≤ (Z:ℝ)^13*(Z:ℝ)^51 := mul_le_mul_of_nonneg_right
      ((show (256:ℝ) ≤ Z by linarith only [hZr]).trans (le_self_pow₀ hz (by decide))) (by positivity)
    _ = (Z:ℝ)^64 := by rw [← pow_add]
    _ ≤ _ := by exact_mod_cast hsize

#print axioms finiteWitt_hub_leakage_room

end RadicalMultiplicity
