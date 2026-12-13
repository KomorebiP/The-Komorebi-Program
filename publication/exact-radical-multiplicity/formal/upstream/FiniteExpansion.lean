import OAI.NumberTheory.ABC.Transport.ExpansionMain
import OAI.NumberTheory.ABC.Transport.ExpansionScheduleProof
import OAI.NumberTheory.ABC.Transport.HermiteMain
import OAI.NumberTheory.ABC.Transport.BoxMain
import RadicalMultiplicity.FiniteWittBounds
import FiniteShiftedSchedule

/-! Ordinary box expansions at the fixed packet degree of the manuscript. -/

namespace RadicalMultiplicity

open OAI.NumberTheory.ABC.Decoder
open OAI.NumberTheory.ABC.Transport OAI.NumberTheory.ABC.Transport.Expansion
open OAI.NumberTheory.ABC.Transport.Hermite
open Real (exp log sqrt)
open scoped BigOperators

private theorem boxLog_le {s : ℕ} (hs : 1000 ≤ s) {u : ℝ} (hu : (s : ℝ)^4 ≤ u) :
    log (Fintype.card (Box s u)) ≤ 4 * (s : ℝ)^3 * u :=
  boxTheorems.log_card hs hu

/-- A single expansion through the word of elementary moves. Keep the
actual size of the box-product list and use the finite aperture condition. -/
theorem finiteExpansion_step {s q : ℕ} (hs : 1000 ≤ s) {a X Y σ h leak : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1 / 4)
    (hY : Y = (1 + 1 / (8 * (s : ℝ))) * X)
    (budget : Funded s a X σ h leak) (hroom : (s : ℝ)^3 ≤ σ * q)
    (P : PacketSys (G s ℤ)) (hP : P.Strong a q) :
    ∃ D : ℕ, Shuttle P (fun u : Box s X => u.val) (fun u : Box s Y => u.val) (q * h) leak D ∧
      log D ≤ 4 * (s : ℝ)^3 * (X + Y) + X / 4 + log q := by
  have hs₂ : 2 ≤ s := (by decide : 2 ≤ 1000).trans hs
  have hs₀ : 0 < (s : ℝ) := by exact_mod_cast zero_lt_two.trans_le hs₂
  have hX : 0 ≤ X := (pow_nonneg hs₀.le 4).trans budget.scale
  have hXY : X ≤ Y := by
    rw [hY]
    exact le_mul_of_one_le_left hX (le_add_of_nonneg_right (by positivity))
  obtain ⟨m, ν, hm, hν, hnodes, fit⟩ := choose_parameters hs₂ ha ha' budget.pos budget.small hroom
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let _ : Nonempty (Fin ν) := ⟨⟨0, hν⟩⟩
  have hνq : (ν : ℝ) ≤ q := fit.many.trans (mul_le_of_le_one_left (by positivity) budget.tiny)
  have hlines : Lines (Routing.plain P) (fun j : Fin m × Fin ν => (j.1.val : ℤ))
      X (charge X m ν) (10 * (s : ℝ)^3 * σ / a) := by
    constructor
    · intro j
      push_cast
      rw [abs_of_nonneg (by positivity)]
      exact (Nat.cast_le.mpr j.1.isLt.le).trans (hnodes.trans budget.offsets)
    · intro i g t ht
      have r : Ride P (fun j : Fin m × Fin ν => g * simple i (j.1.val : ℤ))
          (fun j => g * simple i (t + j.1.val))
          (10 * m * ν * log (2 + m + |(t : ℝ)|)) (10 * (s : ℝ)^3 * σ / a) := by
        refine ⟨⟨_, fit.good P hP i g t⟩, ⟨matrix (-t), ?_⟩⟩
        simpa only [mul_assoc, ← simple_add, add_neg_cancel_left, Int.cast_neg, abs_neg] using
          fit.good P hP i (g * simple i t) (-t)
      simp only [simple_add, ← mul_assoc] at r
      refine r.mono ?_ le_rfl
      unfold charge
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith only [ht])) (by positivity)
  have hh := word_shuttle boxTheorems hs budget.scale hY hlines
  refine ⟨_, hh.toShuttle.mono ?_ ?_, ?_⟩
  · rw [nsmul_eq_mul]
    exact budget.height (by positivity) (boxTheorems.wordLength_le hs)
      (by positivity) (by positivity) (by positivity) hnodes fit.many
  · exact budget.leakage (by positivity) (boxTheorems.wordLength_le hs)
  · simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    have hq₀ : 0 < (q : ℝ) := (Nat.cast_pos.mpr hν).trans_le hνq
    have hm' := Real.log_le_log (Nat.cast_pos.mpr hm) (hnodes.trans budget.offsets)
    rw [Real.log_exp] at hm'
    have hν' := Real.log_le_log (Nat.cast_pos.mpr hν) hνq
    have hbx := boxLog_le hs budget.scale
    have hby := boxLog_le hs (budget.scale.trans hXY)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    linarith only [hm', hν', hbx, hby]

/-- Summing the logarithms of the actual lengths under shuttle
composition preserves the full row-height and leakage budgets. -/
theorem finiteExpansion_path {s q : ℕ} (hs : 1000 ≤ s) {a L : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1 / 4) (hL : (s : ℝ)^4 ≤ L)
    (j : ℕ) (σ h leak : ℕ → ℝ)
    (budgets : ∀ i < j, Funded s a (level s L i) (σ i) (h i) (leak i))
    (room : ∀ i < j, (s : ℝ)^3 ≤ σ i * q)
    (P : PacketSys (G s ℤ)) (hP : P.Strong a q) :
    ∃ D : ℕ, Shuttle P (fun u : Box s L => u.val) (fun u : Box s (level s L j) => u.val)
      (q * ∑ i ∈ Finset.range j, h i) (∑ i ∈ Finset.range j, leak i) D ∧
      log D ≤ 4 * (s : ℝ)^3 * L + ∑ i ∈ Finset.range j,
        (4 * (s : ℝ)^3 * (level s L i + level s L (i+1)) + level s L i / 4 + log q) := by
  induction j with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
    let Statement (v : ℝ) := ∃ D : ℕ,
      Shuttle P (fun u : Box s L => u.val) (fun u : Box s v => u.val) 0 0 D ∧
        log D ≤ 4 * (s : ℝ)^3 * L
    have h : Statement L := ⟨_, Shuttle.refl P (fun u : Box s L => u.val), boxLog_le hs hL⟩
    have he : L = level (s : ℝ) L 0 := by simp [level]
    exact Eq.mp (congrArg Statement he) h
  | succ j ih =>
    obtain ⟨m, hm, hb⟩ := ih
      (fun i hi => budgets i (Nat.lt_succ_of_lt hi)) (fun i hi => room i (Nat.lt_succ_of_lt hi))
    obtain ⟨k, hk, hb'⟩ := finiteExpansion_step hs ha ha' (level_succ (s : ℝ) L j)
      (budgets j (Nat.lt_succ_self j)) (room j (Nat.lt_succ_self j)) P hP
    refine ⟨m * k, ?_, ?_⟩
    · rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add (q : ℝ)]
      exact hm.trans hk
    · rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr hm.pos.ne') (Nat.cast_ne_zero.mpr hk.pos.ne'),
        Finset.sum_range_succ]
      linarith only [hb, hb']

private theorem expansion_level_ge {s L : ℝ} (hs : 0 < s) (hL : 0 ≤ L) (j : ℕ) :
    L ≤ level s L j := by
  unfold level
  exact le_mul_of_one_le_left hL (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))

private theorem expansion_level_sum {s L : ℝ} (hs : 0 < s) (j : ℕ) :
    (∑ i ∈ Finset.range j, level s L i) = 8 * s * (level s L j - L) := by
  induction j with
  | zero => simp [level]
  | succ j ih =>
    have he : 8 * s * (level s L (j+1) - level s L j) = level s L j := by
      rw [level_succ]
      field_simp
      ring
    rw [Finset.sum_range_succ, ih]
    linarith only [he]

/-- The geometric grid reaches any endpoint at most `H` in at most
`9s log H` steps when the starting scale is at least one. -/
theorem finiteExpansion_step_count {s L H : ℝ} (hs : 1 ≤ s) (hL : 1 ≤ L)
    (j : ℕ) (hY : level s L j ≤ H) : (j : ℝ) ≤ 9 * s * log H := by
  have hs₀ := zero_lt_one.trans_le hs
  have hL₀ := zero_lt_one.trans_le hL
  let r := 1 + 1 / (8 * s)
  have hr₀ : 0 < r := by dsimp [r]; positivity
  have hlog : 1 / (9 * s) ≤ log r := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hr₀)
    rw [Real.log_inv] at h
    have he : 1 - r⁻¹ = 1 / (8*s + 1) := by dsimp [r]; field_simp; ring
    calc
      _ ≤ 1 / (8*s + 1) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
      _ = 1 - r⁻¹ := he.symm
      _ ≤ log r := by linarith only [h]
  have hlogY : log (level s L j) = j * log r + log L := by
    change log (r^j * L) = _
    rw [Real.log_mul (pow_ne_zero _ hr₀.ne') hL₀.ne', Real.log_pow]
  have hlogUpper := Real.log_le_log (show 0 < level s L j from mul_pos (pow_pos hr₀ _) hL₀) hY
  rw [hlogY] at hlogUpper
  have hj : (j : ℝ) / (9 * s) ≤ log H := by
    have hh := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) j)
    rw [mul_one_div] at hh
    linarith only [hlogUpper, hh, Real.log_nonneg hL]
  simpa only [mul_comm (log H)] using (div_le_iff₀ (by positivity : 0 < 9 * s)).mp hj

private theorem expansion_log_bound {s L : ℝ} (hs : 1 ≤ s) (hL : 0 ≤ L) (j : ℕ) (q : ℕ) :
    4 * s^3 * L + (∑ i ∈ Finset.range j,
      (4 * s^3 * (level s L i + level s L (i+1)) + level s L i / 4 + log q)) ≤
      100 * s^4 * level s L j + j * log q := by
  have hs₀ := zero_lt_one.trans_le hs
  have hr : 1 + 1 / (8*s) ≤ 9 / 8 := by
    have hh : 1 / (8*s) ≤ 1 / 8 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    linarith only [hh]
  have h₃ : 1 ≤ s^3 := one_le_pow₀ hs
  have hterm (i : ℕ) :
      4 * s^3 * (level s L i + level s L (i+1)) + level s L i / 4 + log q ≤
      9 * s^3 * level s L i + log q := by
    have hpos := hL.trans (expansion_level_ge hs₀ hL i)
    have hh : level s L (i+1) ≤ (9/8 : ℝ) * level s L i := by
      rw [level_succ]; exact mul_le_mul_of_nonneg_right hr hpos
    have h₁ := mul_le_mul_of_nonneg_left (add_le_add_left hh (level s L i))
      (show 0 ≤ 4*s^3 by positivity)
    have h₂ := mul_le_mul_of_nonneg_right h₃ hpos
    have hnon : 0 ≤ s^3 * level s L i := by positivity
    nlinarith only [h₁, h₂, hnon]
  have hb : (∑ i ∈ Finset.range j,
      (4 * s^3 * (level s L i + level s L (i+1)) + level s L i / 4 + log q)) ≤
      9 * s^3 * (8 * s * (level s L j - L)) + j * log q := calc
    _ ≤ ∑ i ∈ Finset.range j, (9 * s^3 * level s L i + log q) :=
      Finset.sum_le_sum fun i _ => hterm i
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, expansion_level_sum hs₀]
  have hY := hL.trans (expansion_level_ge hs₀ hL j)
  have hbase := mul_le_mul_of_nonneg_left (expansion_level_ge hs₀ hL j) (show 0 ≤ 4*s^3 by positivity)
  have ht := mul_le_mul_of_nonneg_right hs (show 0 ≤ s^3 * level s L j by positivity)
  have hgt : 0 ≤ s^4 * level s L j := by positivity
  have hloss : 0 ≤ s^4 * L := by positivity
  nlinarith only [hb, hbase, ht, hgt, hloss]

private theorem expansion_cutoff_room {X n s q : ℕ} (hX : 20000 ≤ X) (hn : 0 < n) (hs : 0 < s)
    (hnX : n ≤ X) (hsX : s ≤ X) {H L v Y : ℝ} (hH : (2 : ℝ) ^ (X^2) < H)
    (hL : 1 ≤ L) (hLX : L ≤ X) (hv : L ≤ v) (hY : 0 < Y) (hYH : Y ≤ H)
    (hq : H / (2 * (n : ℝ)) ≤ q) :
    (s : ℝ)^3 ≤ (strip (s : ℝ) L * sqrt (v / Y)) * q := by
  have hheight := finiteWitt_height_room hX hH
  have hH₀ : 0 < H := (Real.exp_pos _).trans hheight
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hs₀ := zero_lt_one.trans_le hsR
  have hn₀ : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnR : (n : ℝ) ≤ X := by exact_mod_cast hnX
  have hxR : (s : ℝ) ≤ X := by exact_mod_cast hsX
  have hlog : 10000 * (X : ℝ) ≤ log H := by
    rw [← Real.log_exp (10000 * (X : ℝ))]
    exact Real.log_le_log (Real.exp_pos _) hheight.le
  have hlog₀ : 0 ≤ log H := (by positivity : 0 ≤ 10000 * (X : ℝ)).trans hlog
  have hstrip : exp (-log H / 6) ≤ strip (s : ℝ) L := by
    unfold strip
    apply Real.exp_le_exp.mpr
    rw [le_div_iff₀ (by positivity : 0 < 16 * (s : ℝ))]
    nlinarith only [hLX, hlog, mul_le_mul_of_nonneg_left hsR hlog₀, Nat.cast_nonneg (α := ℝ) X]
  have hv₀ : 0 ≤ v := by linarith only [hL, hv]
  have hsqrt : exp (-log H / 2) ≤ sqrt (v/Y) := by
    apply (Real.le_sqrt (Real.exp_nonneg _) (div_nonneg hv₀ hY.le)).mpr
    rw [pow_two, ← Real.exp_add, show -log H / 2 + -log H / 2 = -log H by ring,
      Real.exp_neg, Real.exp_log hH₀, ← one_div, div_le_div_iff₀ hH₀ hY]
    exact (one_mul Y ▸ hYH).trans (le_mul_of_one_le_left hH₀.le (hL.trans hv))
  have hlarge : 2 * (n : ℝ) * (s : ℝ)^3 ≤ exp (log H / 3) := by
    have hpoly := Real.pow_div_factorial_le_exp (3000 * (X : ℝ)) (by positivity) 4
    norm_num [Nat.factorial] at hpoly
    calc
      _ ≤ 2 * (X : ℝ) * (X : ℝ)^3 := by gcongr
      _ ≤ (3000 * (X : ℝ))^4 / 24 := by
        rw [mul_pow]; nlinarith only [pow_nonneg (Nat.cast_nonneg (α := ℝ) X) 4]
      _ ≤ _ := hpoly
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hlog, Nat.cast_nonneg (α := ℝ) X])
  calc
    _ ≤ exp (log H / 3) / (2 * (n : ℝ)) := by
      apply (le_div_iff₀ (by positivity)).mpr
      linarith only [hlarge]
    _ = (exp (-log H / 6) * exp (-log H / 2)) * (H / (2 * (n : ℝ))) := by
      symm
      calc
        _ = (exp (-log H / 6) * exp (-log H / 2)) * exp (log H) / (2 * (n : ℝ)) := by
          rw [Real.exp_log hH₀, mul_div_assoc]
        _ = _ := by rw [← Real.exp_add, ← Real.exp_add,
          show -log H / 6 + -log H / 2 + log H = log H / 3 by ring]
    _ ≤ _ := mul_le_mul (mul_le_mul hstrip hsqrt (Real.exp_nonneg _)
      ((Real.exp_nonneg _).trans hstrip)) hq (by positivity)
      (mul_nonneg ((Real.exp_nonneg _).trans hstrip) (Real.sqrt_nonneg _))

/-- At the finite cutoff, the ordinary geometric-grid expansion exists
with even fibers and logarithmic size control. Its endpoint can be as
large as the target height while its initial scale stays within `X`. -/
theorem finiteExpansion_at_cutoff {X n s q : ℕ} (hX : 20000 ≤ X) (hn : 0 < n)
    (hs : 10^6 ≤ s) (hnX : n ≤ X) (hsX : s ≤ X) {H L R a : ℝ}
    (hH : (2 : ℝ) ^ (X^2) < H) (hq : H / (2 * (n : ℝ)) ≤ q)
    (ha : 0 < a) (ha' : a ≤ 1/4) (hsR : (s : ℝ) ≤ R) (haR : 1/a ≤ R)
    (hL : R^8 ≤ L) (hLX : L ≤ X) (j : ℕ) (hY : level s L j ≤ H)
    (P : PacketSys (G s ℤ)) (hP : P.Strong a q) :
    ∃ D : ℕ, Shuttle P (fun u : Box s L => u.val) (fun u : Box s (level s L j) => u.val)
      ((q : ℝ) * level s L j * exp L) (exp (-L / (64 * (s : ℝ)))) D ∧
      log D ≤ 100 * (s : ℝ)^4 * level s L j + j * log q := by
  have hs₁ : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have hs₀ := zero_lt_one.trans_le hs₁
  have hR := hs₁.trans hsR
  have hL₁ : 1 ≤ L := (one_le_pow₀ hR).trans hL
  have hL₀ := zero_le_one.trans hL₁
  have hLs : (s : ℝ)^4 ≤ L :=
    ((pow_le_pow_left₀ hs₀.le hsR _).trans (pow_le_pow_right₀ hR (by decide : 4 ≤ 8))).trans hL
  obtain ⟨σ, h, leak, lo, step, hb, hleak⟩ :=
    scheduled_with_lower_bound (by exact_mod_cast hs) ha hsR haR hL j
  have hroom (i : ℕ) (hi : i < j) : (s : ℝ)^3 ≤ σ i * q :=
    (expansion_cutoff_room hX hn (by omega : 0 < s) hnX hsX hH hL₁ hLX
      (expansion_level_ge hs₀ hL₀ i) (zero_lt_one.trans_le (hL₁.trans (expansion_level_ge hs₀ hL₀ j)))
      hY hq).trans (mul_le_mul_of_nonneg_right (lo i hi) (by positivity))
  obtain ⟨D, hD, hlog⟩ := finiteExpansion_path (by omega : 1000 ≤ s) ha ha' hLs j σ h leak step hroom P hP
  refine ⟨D, hD.mono ?_ hleak, hlog.trans (expansion_log_bound hs₁ hL₀ j q)⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

/-- The outer ordinary paths use the base-scale height charge from the
shifted schedule, with the same finite aperture proof and list length. -/
theorem finiteExpansion_shifted_at_cutoff {X n s q : ℕ} (hX : 20000 ≤ X) (hn : 0 < n)
    (hs : 10^6 ≤ s) (hnX : n ≤ X) (hsX : s ≤ X) {H A L R a : ℝ}
    (hH : (2 : ℝ) ^ (X^2) < H) (hq : H / (2 * (n : ℝ)) ≤ q)
    (ha : 0 < a) (ha' : a ≤ 1/4) (hsR : (s : ℝ) ≤ R) (haR : 1/a ≤ R)
    (hA : R^8 ≤ A) (hAL : A ≤ L) (hAX : A ≤ X) (j : ℕ) (hY : level s L j ≤ H)
    (P : PacketSys (G s ℤ)) (hP : P.Strong a q) :
    ∃ D : ℕ, Shuttle P (fun u : Box s L => u.val) (fun u : Box s (level s L j) => u.val)
      ((q : ℝ) * level s L j * exp (A / 32)) (exp (-A / (64 * (s : ℝ)))) D ∧
      log D ≤ 100 * (s : ℝ)^4 * level s L j + (j : ℝ) * log q := by
  have hs₁ : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have hs₀ := zero_lt_one.trans_le hs₁
  have hR := hs₁.trans hsR
  have hA₁ : 1 ≤ A := (one_le_pow₀ hR).trans hA
  have hL₀ := zero_le_one.trans (hA₁.trans hAL)
  have hLs : (s : ℝ)^4 ≤ L :=
    ((pow_le_pow_left₀ hs₀.le hsR _).trans (pow_le_pow_right₀ hR (by decide : 4 ≤ 8))).trans (hA.trans hAL)
  obtain ⟨σ, h, leak, step, lo, hb, hleak⟩ :=
    finiteTransport_shifted_schedule (by exact_mod_cast hs) ha hsR haR hA hAL j
  have hroom (i : ℕ) (hi : i < j) : (s : ℝ)^3 ≤ σ i * q :=
    (expansion_cutoff_room hX hn (by omega : 0 < s) hnX hsX hH hA₁ hAX
      (hAL.trans (expansion_level_ge hs₀ hL₀ i))
      (zero_lt_one.trans_le ((hA₁.trans hAL).trans (expansion_level_ge hs₀ hL₀ j)))
      hY hq).trans (mul_le_mul_of_nonneg_right (lo i hi).1 (by positivity))
  obtain ⟨D, hD, hdlog⟩ := finiteExpansion_path (by omega : 1000 ≤ s) ha ha' hLs j σ h leak step hroom P hP
  refine ⟨D, hD.mono ?_ hleak, hdlog.trans (expansion_log_bound hs₁ hL₀ j q)⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

/-- At the cutoff the logarithm of the packet degree is at most twice that
of the height. This eliminates the grid step count from the list budget. -/
theorem finiteExpansion_list_bound {X : ℕ} (hX : 20000 ≤ X)
    {s L H R : ℝ} (hH : (2 : ℝ)^(X^2) < H) (hR : R ≤ X)
    (hs : 1 ≤ s) (hL : 1 ≤ L) {j q D : ℕ}
    (hY : level s L j ≤ H) (hq : (q : ℝ) ≤ 2 * R * H) (hq₀ : 0 < q)
    (hD : log D ≤ 100 * s^4 * level s L j + j * log q) :
    log D ≤ 100 * s^4 * level s L j + 18 * s * (log H)^2 := by
  have hh := finiteWitt_height_room hX hH
  have hH₀ := (Real.exp_pos _).trans hh
  have hbig : 2 * (X : ℝ) ≤ H := by
    have ht := Real.add_one_le_exp (10000 * (X : ℝ))
    linarith only [ht, hh, Nat.cast_nonneg (α := ℝ) X]
  have hqH : (q : ℝ) ≤ H^2 :=
    hq.trans (by rw [pow_two]; gcongr; linarith only [hR, hbig])
  have hlogq := Real.log_le_log (Nat.cast_pos.mpr hq₀) hqH
  rw [Real.log_pow, Nat.cast_ofNat] at hlogq
  have hlogH := Real.log_nonneg ((hL.trans (expansion_level_ge (zero_lt_one.trans_le hs)
    (zero_le_one.trans hL) j)).trans hY)
  have hsteps := finiteExpansion_step_count hs hL j hY
  calc
    _ ≤ _ := hD
    _ ≤ 100 * s^4 * level s L j + (9 * s * log H) * (2 * log H) := by
      exact add_le_add_right (mul_le_mul hsteps hlogq (Real.log_nonneg (by exact_mod_cast hq₀))
        (by positivity)) _
    _ = _ := by ring

/-- A box path using any nonempty node blocks with the given logarithmic
sizes has the same total list bound as the ordinary Hermite path. -/
theorem finiteExpansion_product_bound {s q : ℕ} (hs : 1000 ≤ s) {L : ℝ}
    (hL : (s : ℝ)^4 ≤ L) (j : ℕ) {J : ℕ → Type} [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)]
    (slots : ∀ i < j, log (Fintype.card (J i)) ≤ level (s : ℝ) L i / 4 + log q) :
    let u := level (s : ℝ) L
    log ((Fintype.card (Box s L) * ∏ i ∈ Finset.range j,
      Fintype.card (Box s (u (i+1)) × Box s (u i) × J i) : ℕ) : ℝ) ≤
      100 * (s : ℝ)^4 * u j + (j : ℝ) * log q := by
  intro u
  have hs₁ : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have hs₀ := zero_lt_one.trans_le hs₁
  have hL₀ := (pow_nonneg hs₀.le 4).trans hL
  have hstep (i : ℕ) (hi : i ∈ Finset.range j) :
      log (Fintype.card (Box s (u (i+1)) × Box s (u i) × J i)) ≤
        4 * (s : ℝ)^3 * (u i + u (i+1)) + u i / 4 + log q := by
    have bi := boxLog_le hs (hL.trans (expansion_level_ge hs₀ hL₀ i))
    have bj := boxLog_le hs (hL.trans (expansion_level_ge hs₀ hL₀ (i+1)))
    simp only [Fintype.card_prod, Nat.cast_mul]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    linarith only [bi, bj, slots i (Finset.mem_range.mp hi)]
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_prod (fun i _ => by positivity)]
  calc
    _ ≤ 4 * (s : ℝ)^3 * L + ∑ i ∈ Finset.range j,
        (4 * (s : ℝ)^3 * (u i + u (i+1)) + u i / 4 + log q) :=
      add_le_add (boxLog_le hs hL) (Finset.sum_le_sum hstep)
    _ ≤ _ := expansion_log_bound hs₁ hL₀ j q

#print axioms finiteExpansion_step
#print axioms finiteExpansion_path
#print axioms finiteExpansion_step_count
#print axioms finiteExpansion_at_cutoff
#print axioms finiteExpansion_shifted_at_cutoff
#print axioms finiteExpansion_list_bound
#print axioms finiteExpansion_product_bound

end RadicalMultiplicity
