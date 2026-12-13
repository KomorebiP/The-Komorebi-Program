import RadicalMultiplicity.ContactFactors
import RadicalMultiplicity.Completion
import RadicalMultiplicity.EliminationBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! The logarithmic saving at a scaled four-pair failure. -/

namespace RadicalMultiplicity

open scoped BigOperators
open UniqueFactorizationMonoid

set_option autoImplicit false

/-- Height of the product of the four denominators. -/
noncomputable def additionHeight (t : Fin 4 → Addition) : ℝ :=
  ∑ i, Real.log ((t i).c : ℝ)

/-- The coordinate height in the chart with first coordinate
`q * min(a,b)` and second coordinate of absolute value `q * c`. -/
noncomputable def scaledAdditionHeight (t : Fin 4 → Addition)
    (q : Fin 4 → ℕ) : ℝ :=
  additionHeight t + (∑ i, Real.log (min (t i).a (t i).b : ℕ)) +
    2 * ∑ i, Real.log (q i)

theorem addition_log_radical_lt {t : Fin 4 → Addition}
    (failure : radical (∏ i, (t i).termsProduct) ^ 16 < (∏ i, (t i).c) ^ 15) :
    Real.log (radical (∏ i, (t i).termsProduct) : ℕ) < (15 / 16 : ℝ) * additionHeight t := by
  have hp : 0 < (∏ i, (t i).c : ℕ) := Finset.prod_pos fun i _ => (t i).c_pos
  have hr : 0 < radical (∏ i, (t i).termsProduct) := Nat.radical_pos _
  have h : Real.log (((radical (∏ i, (t i).termsProduct) : ℕ) : ℝ)^16) <
      Real.log (((∏ i, (t i).c : ℕ) : ℝ)^15) := by
    apply Real.log_lt_log (pow_pos (Nat.cast_pos.mpr hr) _)
    exact_mod_cast failure
  rw [Real.log_pow, Real.log_pow, log_nat_product _ _ (fun i _ => (t i).c_pos)] at h
  unfold additionHeight
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h]

theorem scaledAddition_height_budget (t : Fin 4 → Addition) (q : Fin 4 → ℕ)
    (hq : ∀ i, 0 < q i)
    (hscale : 4 * Real.log 2 + 2 * ∑ i, Real.log (q i) ≤ additionHeight t / 1000) :
    let H := additionHeight t
    let Wx := scaledAdditionHeight t q
    let mass := Real.log ((∏ i, (t i).termsProduct : ℕ) : ℝ)
    H ≤ Wx ∧ Wx ≤ 3 * H ∧ mass ≤ 3 * H ∧ (1 - 1/1000) * H ≤ mass - Wx := by
  intro H Wx mass
  have hlog {n : ℕ} (hn : 0 < n) : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.succ_le_iff.mpr hn)
  let lo (i : Fin 4) := min (t i).a (t i).b
  let hi (i : Fin 4) := max (t i).a (t i).b
  have hlo (i : Fin 4) : 0 < lo i := lt_min (t i).a_pos (t i).b_pos
  have hhi (i : Fin 4) : 0 < hi i := (t i).a_pos.trans_le (le_max_left ..)
  have hub (i : Fin 4) : hi i ≤ (t i).c := by
    have h := (t i).sum_ab
    exact max_le (by omega) (by omega)
  have hlog_le {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
      Real.log (m : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr hm) (Nat.cast_le.mpr hmn)
  have htop (i : Fin 4) : Real.log ((t i).c : ℝ) ≤ Real.log (hi i : ℝ) + Real.log 2 := by
    have hc : (t i).c ≤ hi i * 2 := by
      have h := (t i).sum_ab
      have ha : (t i).a ≤ hi i := le_max_left ..
      have hb : (t i).b ≤ hi i := le_max_right ..
      omega
    have hl := hlog_le (t i).c_pos hc
    rw [Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr (hhi i).ne') (by norm_num)] at hl
    exact hl
  have hw : Wx = H + (∑ i, Real.log (lo i : ℝ)) + 2 * ∑ i, Real.log (q i) := rfl
  have hsum : mass = (∑ i, Real.log (lo i : ℝ)) + (∑ i, Real.log (hi i : ℝ)) + H := by
    change Real.log ((∏ i, (t i).termsProduct : ℕ) : ℝ) = _
    rw [log_nat_product _ _ (fun i _ => (t i).termsProduct_pos)]
    have heq (i : Fin 4) : (t i).termsProduct = lo i * hi i * (t i).c := by
      unfold Addition.termsProduct lo hi
      rcases le_total (t i).a (t i).b with h | h
      · rw [min_eq_left h, max_eq_right h]
      · rw [min_eq_right h, max_eq_left h, mul_comm (t i).a]
    simp only [heq, Nat.cast_mul, Real.log_mul
      (mul_ne_zero (Nat.cast_ne_zero.mpr (hlo _).ne') (Nat.cast_ne_zero.mpr (hhi _).ne'))
      (Nat.cast_ne_zero.mpr (t _).c_pos.ne'), Real.log_mul
      (Nat.cast_ne_zero.mpr (hlo _).ne') (Nat.cast_ne_zero.mpr (hhi _).ne'),
      Finset.sum_add_distrib, H, additionHeight]
  have hL : 0 ≤ ∑ i, Real.log (lo i : ℝ) := Finset.sum_nonneg fun i _ => hlog (hlo i)
  have hq₁ : 0 ≤ ∑ i, Real.log (q i) := Finset.sum_nonneg fun i _ => hlog (hq i)
  have hH : 0 ≤ H := Finset.sum_nonneg fun i _ => hlog (t i).c_pos
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hL' : (∑ i, Real.log (lo i : ℝ)) ≤ H := by
    exact Finset.sum_le_sum fun i _ => hlog_le (hlo i) ((min_le_max ..).trans (hub i))
  have hU : (∑ i, Real.log (hi i : ℝ)) ≤ H :=
    Finset.sum_le_sum fun i _ => hlog_le (hhi i) (hub i)
  have hU' := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4))) fun i _ => htop i
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat] at hU'
  change H ≤ _ at hU'
  exact ⟨by linarith only [hw, hL, hq₁], by linarith only [hw, hL', hscale, hH, h2],
    by linarith only [hsum, hL', hU], by linarith only [hw, hsum, hU', hscale]⟩

/-- Combine the contact and coefficient losses with the original radical
failure. This supplies the full logarithmic saving required by the first
jet representative once the exact contact mass is identified. -/
theorem four_contact_saving {A H Wx mass R L : ℝ} (hA : 1000 ≤ A) (hH : 0 < H)
    (hWx : H ≤ Wx) (hWx' : Wx ≤ 3 * H) (hmass : mass ≤ 3 * H)
    (hmargin : (1 - 1/1000) * H ≤ mass - Wx) (hR : R < (15 / 16) * H)
    (hlower : mass - R - (5 / 1000) * mass - (1/1000 + 1/A) * mass ≤ L/A)
    (hupper : L ≤ A * mass) :
    A ≤ L/H ∧ L/H ≤ 4*A ∧ (1+1/1000)*A*(Wx/H) + A/32 ≤ L/H := by
  have ha : 0 < A := by linarith
  have hmass₀ : 0 ≤ mass := by linarith only [hH, hWx, hmargin]
  have hc : 1 / A ≤ 1 / 1000 := by
    apply (div_le_div_iff₀ ha (by norm_num : (0 : ℝ) < 1000)).mpr
    linarith only [hA]
  have hcost := mul_le_mul_of_nonneg_right (add_le_add_left hc (1/1000)) hmass₀
  have hsaving : (1 + 1/1000) * Wx + H/32 ≤ L/A := by
    linarith only [hmargin, hR, hlower, hcost, hWx', hmass, hH]
  have hs := (le_div_iff₀ ha).mp hsaving
  refine ⟨(le_div_iff₀ hH).mpr ?_, (div_le_iff₀ hH).mpr ?_, (le_div_iff₀ hH).mpr ?_⟩
  · have h := mul_le_mul_of_nonneg_right (show H ≤ (1 + 1/1000) * Wx + H/32 by
      linarith only [hH, hWx]) ha.le
    linarith only [h, hs]
  · have h := mul_le_mul_of_nonneg_left (show mass ≤ 4 * H by linarith only [hmass, hH]) ha.le
    linarith only [h, hupper]
  · have he : ((1 + 1/1000) * A * (Wx / H) + A / 32) * H =
        ((1 + 1/1000) * Wx + H / 32) * A := by field_simp
    rw [he]
    exact hs

/-- The elimination recurrence, including the sixteen charts, lies
below the digit scale at the actual four-pair parameters. The estimate
uses the cutoff majorant for both `A` and `s`. -/
theorem four_elimination_lt_digit_scale {A s Z : ℕ} (hZ : 1000 ≤ Z)
    (hA : 0 < A) (hAZ : A ≤ Z) (hsZ : s ≤ Z) :
    16 * eliminationStep^[8*(s-1)] (9*A) < 2^(2*(2^(Z^6) : ℕ)^4) := by
  have hz : 18 ≤ Z := by omega
  have hhd : 2*(9*A) ≤ 2^(Z^2) := calc
    _ ≤ Z^2 := by
      rw [pow_two]
      have h := Nat.mul_le_mul hz hAZ
      omega
    _ ≤ _ := Nat.lt_two_pow_self.le
  have hsteps : 8*(s-1) ≤ Z^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) ((Nat.sub_le ..).trans hsZ)
  have hd := elimination_degree_double_exp (Nat.mul_pos (by decide) hA) hhd hsteps
  have hZ6 : 2*Z^2 ≤ Z^6 := by
    rw [show (6:ℕ) = 4 + 2 from rfl, pow_add]
    exact Nat.mul_le_mul_right _ ((show 2 ≤ Z by omega).trans
      (by simpa using Nat.pow_le_pow_right (show 0 < Z by omega) (show 1 ≤ 4 by decide)))
  let B : ℕ := 2^(Z^6)
  have hB : 0 < B := by positivity
  have hB4 : B ≤ B^4 := by
    simpa using Nat.pow_le_pow_right hB (show 1 ≤ 4 by decide)
  have hb : 2^(2*(Z^2)) ≤ B := Nat.pow_le_pow_right (by decide) hZ6
  have hB' : 5 ≤ B := by
    have hZ6 : 3 ≤ Z^6 := (show 3 ≤ 2*Z^2 by
      have h := Nat.pow_le_pow_left (show 2 ≤ Z by omega) 2
      omega).trans hZ6
    exact (show 5 ≤ 2^3 by decide).trans (Nat.pow_le_pow_right (by decide) hZ6)
  calc
    _ ≤ 16*2^B := Nat.mul_le_mul_left _ (hd.trans (Nat.pow_le_pow_right (by decide) hb))
    _ = 2^(B+4) := by rw [pow_add, mul_comm]; rfl
    _ < _ := Nat.pow_lt_pow_right (by decide) (show B+4 < 2*B^4 by omega)

/-- A first denominator above the integer cutoff gives the real
height cutoff of the four-pair argument. -/
theorem addition_height_of_first_cut {cap : ℕ} (t : Fin 4 → Addition)
    (ht : 2^(2*cap) < (t 0).c) : (cap : ℝ) ≤ additionHeight t := by
  have h₀ : Real.log ((t 0).c : ℝ) ≤ additionHeight t := by
    unfold additionHeight
    apply Finset.single_le_sum (f := fun i : Fin 4 => Real.log ((t i).c : ℝ))
      _ (Finset.mem_univ (0 : Fin 4))
    intro i _
    exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ (t i).c from (t i).c_pos))
  have h₁ := Real.log_le_log (show 0 < ((2^(2*cap) : ℕ) : ℝ) by positivity)
    (show ((2^(2*cap) : ℕ) : ℝ) ≤ (t 0).c by exact_mod_cast ht.le)
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at h₁
  have h₂ : (1/2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith only [h₀, h₁, mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 2*(cap:ℝ))]

/-- The first-denominator cutoff absorbs all four independent scales. -/
theorem scaledAddition_error_at_high_cut {k cap D : ℕ} (hk : 20000 ≤ k)
    (hcap : k^2 ≤ cap) (hD : D ≤ k) (t : Fin 4 → Addition)
    (ht : 2^(2*cap) < (t 0).c) (q : Fin 4 → ℕ) (hq : ∀ i, 0 < q i ∧ q i ≤ D+1) :
    0 < additionHeight t ∧
    4 * Real.log 2 + 2 * ∑ i, Real.log (q i) ≤ additionHeight t / 1000 := by
  have h₃ := addition_height_of_first_cut t ht
  have hk' : (20000 : ℝ) ≤ k := by exact_mod_cast hk
  have hkcap : (k : ℝ)^2 ≤ cap := by exact_mod_cast hcap
  have hq₁ (i : Fin 4) : Real.log (q i : ℝ) ≤ k := by
    have h := Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr (hq i).1 : 0 < (q i : ℝ))
    have hq' : (q i : ℝ) ≤ (k : ℝ) + 1 := by
      exact_mod_cast ((hq i).2.trans (Nat.succ_le_succ hD))
    linarith only [h, hq']
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4))) fun i _ => hq₁ i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at hsum
  have ht₂ := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hquad := mul_nonneg (sub_nonneg.mpr hk') (show 0 ≤ (k : ℝ) by positivity)
  refine ⟨by nlinarith only [h₃, hkcap, hk', hquad], ?_⟩
  nlinarith only [hsum, h₃, hkcap, hk', ht₂, hquad]

theorem four_cutoff_scale_budget {A s Z : ℕ} (hZ : 1000 ≤ Z)
    (hA : 0 < A) (hAZ : A ≤ Z) (hsZ : s ≤ Z) (t : Fin 4 → Addition) :
    let B : ℕ := 2^(Z^6)
    let k : ℕ := 2^(2*B^4)
    let H : ℕ := 2^(2*(k^6*B)^2)
    let D := 16 * eliminationStep^[8*(s-1)] (9*A)
    2^(2*H) < (t 0).c →
      ∀ q : Fin 4 → Fin (D+1), 0 < additionHeight t ∧
        4 * Real.log 2 + 2 * ∑ i, Real.log ((q i).val + 1 : ℕ) ≤ additionHeight t / 1000 := by
  intro B k H D ht q
  have hB : 20000 ≤ B := by
    have hZ6 : Z ≤ Z^6 := by
      simpa using Nat.pow_le_pow_right (show 0 < Z by omega) (show 1 ≤ 6 by decide)
    exact (show 20000 ≤ (2:ℕ)^15 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hk : B ≤ k := by
    have hB4 : B ≤ B^4 := by
      simpa using Nat.pow_le_pow_right (show 0 < B by omega) (show 1 ≤ 4 by decide)
    change B ≤ 2^(2*B^4)
    exact (show B ≤ 2*B^4 by omega).trans Nat.lt_two_pow_self.le
  have hH : k^2 ≤ H := by
    have hk₆ : k ≤ k^6 := by
      simpa using Nat.pow_le_pow_right (show 0 < k by omega) (show 1 ≤ 6 by decide)
    have hx : k ≤ k^6*B := hk₆.trans (Nat.le_mul_of_pos_right _ (by omega))
    change k^2 ≤ 2^(2*(k^6*B)^2)
    exact (Nat.pow_le_pow_left hx 2).trans (le_trans (by omega) Nat.lt_two_pow_self.le)
  have hd : D ≤ k := (four_elimination_lt_digit_scale hZ hA hAZ hsZ).le
  exact scaledAddition_error_at_high_cut (hB.trans hk) hH hd t ht (fun i => (q i).val+1)
    (fun i => ⟨by omega, (q i).isLt⟩)

/-- The elimination recurrence, including the product of all sixteen
normalized chart equations, supplies the degree premise of
`counts_of_highCut` at the same height cutoff. -/
theorem four_elimination_degree_fits_height {A s Z : ℕ} (hZ : 1000 ≤ Z) (hA : 0 < A)
    (hAZ : A ≤ Z) (hsZ : s ≤ Z) :
    let B : ℕ := 2^(Z^6)
    let k : ℕ := 2^(2*B^4)
    let X := k^6*B
    let H : ℕ := 2^(2*X^2)
    16 * eliminationStep^[8*(s-1)] (9*A) ≤ 2^(4*H+2) := by
  intro B k X H
  have hk : 0 < k := by positivity
  have hkx : k ≤ X :=
    (show k ≤ k^6 by simpa using Nat.pow_le_pow_right hk (show 1 ≤ 6 by decide)).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  have hh : X ≤ H := by
    have hx : 0 < X := hk.trans_le hkx
    have h := (show X ≤ X^2 by simpa using Nat.pow_le_pow_right hx (show 1 ≤ 2 by decide))
    exact h.trans ((show X^2 ≤ 2*X^2 by omega).trans Nat.lt_two_pow_self.le)
  have hH : 0 < H := hk.trans_le (hkx.trans hh)
  calc
    _ ≤ H := (four_elimination_lt_digit_scale hZ hA hAZ hsZ).le.trans (hkx.trans hh)
    _ ≤ 2^H := Nat.lt_two_pow_self.le
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

end RadicalMultiplicity
