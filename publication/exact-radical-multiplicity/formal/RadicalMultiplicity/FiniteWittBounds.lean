module

public import RadicalMultiplicity.FiniteWittScales
public import Mathlib.Tactic.Positivity

/-! Transport size and the decoder's rank losses at finite height. -/

public section

namespace RadicalMultiplicity

set_option autoImplicit false

private theorem power_mul_le_exp {X R a : ℝ} (hR : 0 ≤ R) (hRX : R ≤ X)
    (ha : 100 ≤ a) : 32 * R ^ 10 ≤ Real.exp (a * X) := by
  have hX : 0 ≤ X := hR.trans hRX
  have ha' : 0 ≤ a := by linarith
  have hseries := Real.pow_div_factorial_le_exp (a * X) (mul_nonneg ha' hX) 10
  have hfac : (Nat.factorial 10 : ℝ) = 3628800 := by norm_num [Nat.factorial]
  have ha10 : (32 : ℝ) * 3628800 ≤ a ^ 10 :=
    (by norm_num : (32 : ℝ) * 3628800 ≤ (100 : ℝ) ^ 10).trans
      (pow_le_pow_left₀ (by norm_num) ha _)
  rw [hfac] at hseries
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR hRX _) (by norm_num)) ?_
  refine le_trans ((le_div_iff₀ (by norm_num)).mpr ?_) hseries
  rw [mul_pow]
  calc
    32 * X ^ 10 * 3628800 = (32 * 3628800) * X ^ 10 := by ring
    _ ≤ a ^ 10 * X ^ 10 := mul_le_mul_of_nonneg_right ha10 (pow_nonneg hX _)

/-- At the manuscript's cutoff the finite packet degree satisfies the
decoder's cubic lower bound and both sides of the transport window. -/
theorem finiteWitt_packet_degree_at_cutoff {X s n T : ℕ} (hX : 20000 ≤ X)
    (hs : 0 < s) (hn : 0 < n) (hsX : s ≤ X) (hnX : n ≤ X)
    {H γ : ℝ} (hH : (2 : ℝ) ^ (X^2) < H) (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (hT : H ≤ T) (hT' : (T : ℝ) ≤ 2 * H) :
    let q := ⌊(T : ℝ) / (γ * n)⌋₊
    s ^ 3 ≤ q ∧ γ * n * q ≤ T ∧ (T : ℝ) ≤ 2 * (γ * n) * q := by
  have hheight := finiteWitt_height_room hX hH
  have hnR : (n : ℝ) ≤ X := by exact_mod_cast hnX
  have hsR : (s : ℝ) ≤ X := by exact_mod_cast hsX
  have hsn : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hX₀ : 0 ≤ (X : ℝ) := Nat.cast_nonneg _
  have ha : 0 < γ * (n : ℝ) := mul_pos hγ (Nat.cast_pos.mpr hn)
  have hroom : 2 * (γ * (n : ℝ)) * (s : ℝ)^3 ≤ H := by
    have hp := Real.pow_div_factorial_le_exp (10000 * (X : ℝ)) (by positivity) 4
    norm_num [Nat.factorial] at hp
    calc
      _ ≤ 2 * (X : ℝ) * (X : ℝ)^3 := mul_le_mul
        (mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (Nat.cast_nonneg _) hγ').trans hnR) (by norm_num))
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hsR _) (by positivity) (by positivity)
      _ ≤ _ := (show 2 * (X : ℝ) * (X : ℝ)^3 ≤ (10000 * (X : ℝ))^4 / 24 by
        rw [mul_pow]; nlinarith only [pow_nonneg hX₀ 4]).trans (hp.trans hheight.le)
  have hsge : (1 : ℝ) ≤ (s : ℝ)^3 := one_le_pow₀ hsn
  have haH : 2 * (γ * (n : ℝ)) ≤ H :=
    (le_mul_of_one_le_right (by positivity) hsge).trans hroom
  obtain ⟨-, -, hqT, hTq⟩ := finiteWitt_packet_window ha haH hT hT'
  refine ⟨Nat.le_floor ?_, hqT, hTq⟩
  rw [Nat.cast_pow, le_div_iff₀ ha]
  have h₀ := mul_nonneg ha.le (pow_nonneg (Nat.cast_nonneg (α := ℝ) s) 3)
  linarith only [hroom.trans hT, h₀]

/-- The list length used in the finite transport proof fits the logarithmic
budget at the cutoff, including the square of the logarithm of the height. -/
theorem finiteWitt_transport_list_budget {X : ℕ} (hX : 20000 ≤ X) {H R k Lb Lp : ℝ}
    (hH : (2 : ℝ) ^ (X ^ 2) < H) (hR : 1 ≤ R) (hRX : R ≤ X)
    (hk : 4 * R ^ 10 ≤ k)
    (hb : Lb ≤ 2 * Real.exp (-300 * (X : ℝ)) * H)
    (hp : Lp ≤ Real.exp (-388 * (X : ℝ)) * H) :
    R ^ 10 * (H / k + Lb + Lp + (Real.log H) ^ 2) ≤ H := by
  have hheight := finiteWitt_height_room hX hH
  have hpos : 0 < H := (Real.exp_pos _).trans hheight
  have hR₀ : 0 ≤ R := by linarith
  have hRpow : 0 ≤ R ^ 10 := pow_nonneg hR₀ _
  have hk₀ : 0 < k := (by positivity : 0 < 4 * R ^ 10).trans_le hk
  have hbase : R ^ 10 * (H / k) ≤ H / 4 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hk₀).mpr
    nlinarith [mul_le_mul_of_nonneg_right hk hpos.le]
  have hsmall (a : ℝ) (ha : 100 ≤ a) : R ^ 10 * Real.exp (-a * (X : ℝ)) ≤ 1 / 32 := by
    have h := power_mul_le_exp hR₀ hRX ha
    have hm := mul_le_mul_of_nonneg_right h (Real.exp_nonneg (-a * (X : ℝ)))
    rw [← Real.exp_add, show a * (X : ℝ) + -a * (X : ℝ) = 0 by ring, Real.exp_zero] at hm
    linarith
  have hbuffer : R ^ 10 * Lb ≤ H / 16 := by
    have h := mul_le_mul_of_nonneg_left hb hRpow
    nlinarith only [h, mul_le_mul_of_nonneg_right (hsmall 300 (by norm_num)) hpos.le]
  have hpad : R ^ 10 * Lp ≤ H / 32 := by
    have h := mul_le_mul_of_nonneg_left hp hRpow
    nlinarith only [h, mul_le_mul_of_nonneg_right (hsmall 388 (by norm_num)) hpos.le]
  have hlog : 10000 * (X : ℝ) ≤ Real.log H := by
    rw [← Real.log_exp (10000 * (X : ℝ))]
    exact Real.log_le_log (Real.exp_pos _) hheight.le
  have hlog₀ : 0 ≤ Real.log H := (by positivity : 0 ≤ 10000 * (X : ℝ)).trans hlog
  have hs := Real.pow_div_factorial_le_exp (Real.log H / 2) (div_nonneg hlog₀ (by norm_num)) 2
  norm_num [Nat.factorial] at hs
  let E := Real.exp (Real.log H / 2)
  have hE : 0 ≤ E := Real.exp_nonneg _
  have hEE : E * E = H := by
    dsimp [E]
    rw [← Real.exp_add, show Real.log H / 2 + Real.log H / 2 = Real.log H by ring, Real.exp_log hpos]
  have hlog₂ : (Real.log H) ^ 2 ≤ 8 * E := by dsimp [E]; nlinarith only [hs]
  have hElo : 32 * R ^ 10 ≤ E := (power_mul_le_exp hR₀ hRX (a := 5000) (by norm_num)).trans
    (Real.exp_le_exp.mpr (by linarith only [hlog]))
  have hgrowth : R ^ 10 * (Real.log H) ^ 2 ≤ H / 4 := by
    have h₁ := mul_le_mul_of_nonneg_left hlog₂ hRpow
    have h₂ := mul_le_mul_of_nonneg_right hElo hE
    nlinarith only [h₁, h₂, hEE]
  simp only [mul_add]
  linarith

/-- All helper labels can be charged to the label-dependent loss in the
decoder, using the manuscript's number of labels and `κ = 10000 / β`. -/
theorem finiteWitt_decoder_label_budget {n : ℕ} {B β lam N : ℝ}
    (hB : 0 ≤ B) (hβ : 0 < β) (hbetaLam : β * lam ≤ 1)
    (hN : N ≤ Real.exp (999 * ((n : ℝ) * B))) :
    N * Real.exp ((β * n / 2) * (-(10000 / β) * B)) ≤
      Real.exp ((β * n / 2) * (-lam * B)) := by
  have hX : 0 ≤ (n : ℝ) * B := mul_nonneg (Nat.cast_nonneg _) hB
  refine (mul_le_mul_of_nonneg_right hN (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hcancel : β * (10000 / β) = 10000 := by field_simp
  have hterm : β * (n : ℝ) / 2 * (-(10000 / β) * B) = -5000 * ((n : ℝ) * B) := by
    calc
      _ = -(β * (10000 / β)) * ((n : ℝ) * B) / 2 := by ring
      _ = _ := by rw [hcancel]; ring
  rw [hterm]
  have hl := mul_le_mul_of_nonneg_right hbetaLam hX
  nlinarith only [hl, hX]

/-- The factor used to sum the high-discrepancy patterns is absorbed in one
quarter of the horizontal exponential saving. -/
theorem finiteWitt_decoder_pattern_budget {n : ℕ} {B β lam : ℝ}
    (hgap : 8 ≤ β * lam * B) :
    2 * (n : ℝ) + (β * n / 2) * (-lam * B) ≤ -(β * lam * ((n : ℝ) * B) / 4) := by
  nlinarith only [mul_le_mul_of_nonneg_right hgap (Nat.cast_nonneg (α := ℝ) n)]

/-- The finite packet window supplies the degree and jet radius for the
fixed-size decoder. `P` is the Witt weight of the last slot. -/
theorem finiteWitt_decoder_certificate_budget {s n q T : ℕ} {P C γ ρ : ℝ}
    (hs : 0 < s) (hP : 0 ≤ P) (hC : 0 ≤ C) (hγ : 0 < γ) (hρ : 0 < ρ)
    (hCγ : 40000 * C * γ ≤ 1)
    (hlo : γ * n * q ≤ T) (hhi : (T : ℝ) ≤ 2 * γ * n * q) :
    let a := min 1 (ρ * γ) / 4
    let β := a / (4 * (s : ℝ)^2)
    0 < a ∧ a ≤ 1 / 4 ∧ 0 ≤ β ∧
      C * T * P ≤ (n : ℝ) * q * P / 10000 ∧
      (a + β * (4 * (s : ℝ)^2)) * n * q * P ≤ ρ * T * P := by
  let a : ℝ := min 1 (ρ * γ) / 4
  let β : ℝ := a / (4 * (s : ℝ)^2)
  have ha : 0 < a := div_pos (lt_min zero_lt_one (mul_pos hρ hγ)) (by norm_num)
  have ha' : a ≤ 1 / 4 := div_le_div_of_nonneg_right (min_le_left ..) (by norm_num)
  have hβ : 0 ≤ β := div_nonneg ha.le (by positivity)
  refine ⟨ha, ha', hβ, ?_, ?_⟩
  · have hsmall : C * (2 * γ) ≤ 1 / 10000 := by nlinarith only [hCγ]
    calc
      _ ≤ C * (2 * γ * n * q) * P :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhi hC) hP
      _ = C * (2 * γ) * ((n : ℝ) * q * P) := by ring
      _ ≤ (1 / 10000) * ((n : ℝ) * q * P) := mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ = _ := by ring
  · have hb : a + β * (4 * (s : ℝ)^2) = 2 * a := by
      have hs₀ : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
      dsimp [β]
      field_simp
      ring
    have ha2 : 2 * a ≤ ρ * γ := by
      have h := min_le_right (1 : ℝ) (ρ * γ)
      dsimp [a]
      linarith [mul_pos hρ hγ]
    rw [hb]
    have h₁ := mul_le_mul_of_nonneg_right ha2 (show 0 ≤ (n : ℝ) * q * P by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hlo (show 0 ≤ ρ * P by positivity)
    nlinarith only [h₁, h₂]

/-- The final target and joint helper row-height sums, in units of `T H`.
The bounds on `A` are the two estimates for the expansion coefficient. -/
theorem finiteWitt_transport_height_budget {X H R k rootK zeta r₀ Lb Lp A : ℝ}
    (hX : 1 ≤ X) (hH : 0 < H) (hR : 1 ≤ R) (hRX : R ≤ X)
    (hroot : 320 * R ≤ rootK) (hk : rootK ^ 2 = k) (hr₀ : r₀ ≤ 2)
    (hzeta : 1 / R ≤ zeta) (hA : 0 ≤ A)
    (hAk : A ≤ rootK) (hAX : A ≤ Real.exp X)
    (hb : Lb ≤ 2 * Real.exp (-300 * X) * H)
    (hp : Lp ≤ Real.exp (-388 * X) * H) :
    A * (20 * r₀ / k + (Lp + 2 * Lb) / H) ≤ zeta / 4 ∧
    A * ((Lp + 2 * Lb) / H) + R ^ 20 * X * Real.exp (-369 * X) ≤ Real.exp (-200 * X) := by
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hX₀ : 0 ≤ X := by linarith
  have hrk : 0 < rootK := (by positivity : 0 < 320 * R).trans_le hroot
  have hk₀ : 0 < k := hk ▸ sq_pos_of_pos hrk
  have htail : A * ((Lp + 2 * Lb) / H) ≤ 5 * Real.exp (-299 * X) := by
    have hdec : Real.exp (-388 * X) ≤ Real.exp (-300 * X) := Real.exp_le_exp.mpr (by linarith)
    have hsum : Lp + 2 * Lb ≤ 5 * Real.exp (-300 * X) * H := by
      linarith [mul_le_mul_of_nonneg_right hdec hH.le]
    calc
      _ ≤ A * (5 * Real.exp (-300 * X)) :=
        mul_le_mul_of_nonneg_left ((div_le_iff₀ hH).mpr hsum) hA
      _ ≤ Real.exp X * (5 * Real.exp (-300 * X)) :=
        mul_le_mul_of_nonneg_right hAX (by positivity)
      _ = _ := by
        rw [mul_left_comm, ← Real.exp_add, show X + -300 * X = -299 * X by ring]
  have htail₁ : 5 * Real.exp (-299 * X) ≤ 1 / (8 * R) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have hlin : 40 * R ≤ Real.exp (299 * X) := by
      linarith [Real.add_one_le_exp (299 * X)]
    have hb := mul_le_mul_of_nonneg_right hlin (Real.exp_nonneg (-299 * X))
    rw [← Real.exp_add, show 299 * X + -299 * X = 0 by ring, Real.exp_zero] at hb
    nlinarith only [hb]
  have htail₂ : 5 * Real.exp (-299 * X) ≤ Real.exp (-200 * X) / 2 := by
    have hlin : 10 ≤ Real.exp (99 * X) := by linarith [Real.add_one_le_exp (99 * X)]
    have hb := mul_le_mul_of_nonneg_right hlin (Real.exp_nonneg (-299 * X))
    rw [← Real.exp_add, show 99 * X + -299 * X = -200 * X by ring] at hb
    linarith only [hb]
  have hlead : A * (20 * r₀ / k) ≤ 1 / (8 * R) := by
    have hbound : 20 * r₀ / k ≤ 40 / k := div_le_div_of_nonneg_right (by linarith) hk₀.le
    calc
      _ ≤ A * (40 / k) := mul_le_mul_of_nonneg_left hbound hA
      _ ≤ rootK * (40 / k) := mul_le_mul_of_nonneg_right hAk (by positivity)
      _ = 40 / rootK := by rw [← hk]; field_simp
      _ ≤ _ := by
        rw [div_le_div_iff₀ hrk (by positivity : 0 < 8 * R)]
        linarith only [hroot]
  have hrepair : R ^ 20 * X * Real.exp (-369 * X) ≤ Real.exp (-200 * X) / 2 := by
    have hfac : (Nat.factorial 21 : ℝ) = 51090942171709440000 := by norm_num [Nat.factorial]
    have hs := Real.pow_div_factorial_le_exp (169 * X) (by positivity) 21
    rw [hfac] at hs
    have hpoly : 2 * R ^ 20 * X ≤ Real.exp (169 * X) := by
      refine le_trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR₀.le hRX _) (by norm_num)) hX₀) ?_
      refine le_trans ((le_div_iff₀ (by norm_num)).mpr ?_) hs
      rw [mul_pow]
      calc
        _ = (2 * 51090942171709440000) * X ^ 21 := by ring
        _ ≤ (169 : ℝ) ^ 21 * X ^ 21 := mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hX₀ _)
    have hm := mul_le_mul_of_nonneg_right hpoly (Real.exp_nonneg (-369 * X))
    rw [← Real.exp_add, show 169 * X + -369 * X = -200 * X by ring] at hm
    linarith only [hm]
  constructor
  · rw [mul_add]
    linarith [htail.trans htail₁, show 2 * (1 / (8 * R)) = (1 / R) / 4 by ring]
  · linarith [htail.trans htail₂]

/-- Taylor correction consumes at most `exp (-8X)` of the aperture when
the precision and corrected layer width are chosen at the finite degree. -/
theorem finiteWitt_repair_precision_bound {X R n T q nu prec dim : ℝ}
    (hX : 20000 ≤ X) (hR : 0 ≤ R) (hRX : R ≤ X) (hn : 0 ≤ n) (hnX : n ≤ X)
    (hq : 0 < q) (hT : T ≤ 2 * n * q) (hprec : 0 ≤ prec)
    (hprecT : prec ≤ Real.exp (-10 * X) * T) (hdim : dim ≤ R)
    (hnu : q * Real.exp (-X) / 2 ≤ nu) : dim * prec / nu ≤ Real.exp (-8 * X) := by
  have hnu₀ : 0 < nu := (by positivity : 0 < q * Real.exp (-X) / 2).trans_le hnu
  apply (div_le_iff₀ hnu₀).mpr
  have hsize : 4 * R * n ≤ Real.exp X := by
    have hX₀ : 0 ≤ X := by linarith
    have hp := Real.pow_div_factorial_le_exp X hX₀ 3
    norm_num [Nat.factorial] at hp
    have hX2 := mul_le_mul_of_nonneg_right (show 24 ≤ X by linarith) (sq_nonneg X)
    calc
      _ ≤ 4 * X * X := mul_le_mul (mul_le_mul_of_nonneg_left hRX (by norm_num)) hnX hn (by positivity)
      _ ≤ X^3 / 6 := by nlinarith only [hX2]
      _ ≤ _ := hp
  calc
    _ ≤ R * prec := mul_le_mul_of_nonneg_right hdim hprec
    _ ≤ R * (Real.exp (-10 * X) * (2 * n * q)) :=
      mul_le_mul_of_nonneg_left (hprecT.trans (mul_le_mul_of_nonneg_left hT (Real.exp_nonneg _))) hR
    _ = (4 * R * n) * (q / 2) * Real.exp (-10 * X) := by ring
    _ ≤ Real.exp X * (q / 2) * Real.exp (-10 * X) := by gcongr
    _ = Real.exp (-8 * X) * (q * Real.exp (-X) / 2) := by
      calc
        _ = q / 2 * (Real.exp X * Real.exp (-10 * X)) := by ring
        _ = q / 2 * (Real.exp (-8 * X) * Real.exp (-X)) := by
          rw [← Real.exp_add, ← Real.exp_add, show X + -10 * X = -8 * X + -X by ring]
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hnu (Real.exp_nonneg _)

end RadicalMultiplicity
