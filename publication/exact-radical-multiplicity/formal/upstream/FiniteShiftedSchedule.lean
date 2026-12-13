module

public import OAI.NumberTheory.ABC.Transport.ExpansionSchedule
import all OAI.NumberTheory.ABC.Transport.ExpansionScheduleProof

/-! A box expansion may start above the base scale controlling its
charged height. This is the situation on the skeleton and on the
expansion from the hub to the buffer. -/

namespace RadicalMultiplicity

open OAI.NumberTheory.ABC.Transport.Expansion
open scoped BigOperators

set_option maxHeartbeats 400000 in
/-- Fund a path starting at `L ≥ A`, while charging `exp (A/32)` in
its height and `exp (-A/(64s))` in its leakage. -/
public theorem finiteTransport_shifted_schedule {s a R A L : ℝ}
    (hs : 10^6 ≤ s) (ha : 0 < a) (hsR : s ≤ R) (haR : 1 / a ≤ R)
    (hA : R^8 ≤ A) (hL : A ≤ L) (j : ℕ) :
    let Y := level s L j
    ∃ σ h e : ℕ → ℝ,
      (∀ i < j, Funded s a (level s L i) (σ i) (h i) (e i)) ∧
      (∀ i < j, strip s A * Real.sqrt (level s L i / Y) ≤ σ i ∧ σ i ≤ 2 * strip s A) ∧
      (∑ i ∈ Finset.range j, h i) ≤ Y * Real.exp (A / 32) ∧
      (∑ i ∈ Finset.range j, e i) ≤ Real.exp (-A / (64 * s)) := by
  intro Y
  have base : Large s R A := ⟨hs, hsR, hA⟩
  have start : Large s R L := ⟨hs, hsR, hA.trans hL⟩
  let w (i : ℕ) := Real.sqrt (level s L i / Y)
  let σ (i : ℕ) := strip s (level s L i) + strip s A * w i
  have hY : 0 < Y := start.L_pos.trans_le (start.le_level j)
  have hstrip : 0 < strip s A := Real.exp_pos _
  have hstrip' (i : ℕ) : strip s (level s L i) ≤ strip s A := by
    unfold strip
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (neg_le_neg (hL.trans (start.le_level i))) (by have := base.s_pos; positivity)
  have hsumS : (∑ i ∈ Finset.range j, strip s (level s L i)) ≤ 2 * strip s A :=
    (start.sum_strip j).trans (by
      have hh := hstrip' 0
      rw [show level s L 0 = L by simp [level]] at hh
      exact mul_le_mul_of_nonneg_left hh (by norm_num))
  have hsumW : (∑ i ∈ Finset.range j, w i) + 2 ≤ overhead s A := by
    refine le_trans ?_ (base.overhead_bound (show 1 ≤ 4 by decide))
    rw [pow_one]
    have h := start.sum_sqrt j
    change (∑ i ∈ Finset.range j, w i) ≤ 32*s at h
    linarith [base.s_one]
  refine ⟨σ, fun i => overhead s A ^ 2 * (Y / strip s A) * w i,
    fun i => overhead s A ^ 2 * σ i, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact base.funded ha haR (hL.trans (start.le_level i)) (start.level_mono hi.le) rfl
  · intro i hi
    refine ⟨le_add_of_nonneg_left (Real.exp_nonneg _), ?_⟩
    have hw : w i ≤ 1 := Real.sqrt_le_one.mpr ((div_le_one hY).mpr (start.level_mono hi.le))
    rw [two_mul]
    exact add_le_add (hstrip' i) (mul_le_of_le_one_right hstrip.le hw)
  · rw [← Finset.mul_sum]
    calc
      _ ≤ overhead s A ^ 2 * (Y / strip s A) * overhead s A := by
        have hnon : 0 ≤ overhead s A ^ 2 * (Y / strip s A) := by positivity
        exact mul_le_mul_of_nonneg_left (by linarith only [hsumW]) hnon
      _ = Y * (overhead s A ^ 3 / strip s A) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hY.le
        have hs₀ := base.s_pos
        have hA₀ := base.L_pos.le
        rw [overhead, strip, ← Real.exp_nat_mul, ← Real.exp_sub]
        apply Real.exp_le_exp.mpr
        norm_num only [Nat.cast_ofNat]
        rw [show 3 * (A / (128 * s)) - -A / (16 * s) = (11 * A) / (128 * s) by ring,
          div_le_div_iff₀ (by positivity : 0 < 128 * s) (by norm_num : (0 : ℝ) < 32)]
        have hs₃ : (3 : ℝ) ≤ s := (by norm_num : (3 : ℝ) ≤ 10^6).trans hs
        nlinarith only [hA₀, mul_le_mul_of_nonneg_left hs₃ hA₀]
  · rw [← Finset.mul_sum]
    have hσ : (∑ i ∈ Finset.range j, σ i) ≤ overhead s A * strip s A := by
      unfold σ
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      calc
        _ ≤ 2 * strip s A + strip s A * ∑ i ∈ Finset.range j, w i := by gcongr
        _ = ((∑ i ∈ Finset.range j, w i) + 2) * strip s A := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hsumW hstrip.le
    refine le_trans ?_ base.leak_budget
    rw [pow_succ _ 2, mul_assoc]
    exact mul_le_mul_of_nonneg_left hσ (sq_nonneg _)

#print axioms finiteTransport_shifted_schedule

private theorem funded_raise {s a U σ τ h e η : ℝ}
    (hs : 0 < s) (ha : 0 < a) (f : Funded s a U σ h e)
    (hστ : σ ≤ τ) (hτ : τ ≤ a / (2 * s^3)) (hτ₁ : τ ≤ 1)
    (hgap : τ - σ ≤ η) :
    Funded s a U τ h (e + Real.exp (s^2) * (10 * s^3 / a) * η) := by
  have hσ := f.pos
  have hpos := hσ.trans_le hστ
  have hnodes : 12 * s^2 / τ^2 ≤ 12 * s^2 / σ^2 :=
    div_le_div_of_nonneg_left (by positivity) (pow_pos f.pos _) (pow_le_pow_left₀ f.pos.le hστ _)
  refine ⟨f.scale, hpos, hτ, hτ₁, hnodes.trans f.offsets, ?_, ?_⟩
  · intro N q m ν hN hcap hq hm hν hm' hν'
    let M := m * (τ / σ)
    let V := ν * (σ / τ)
    have hM : m ≤ M :=
      le_mul_of_one_le_right hm ((one_le_div f.pos).mpr hστ)
    have hM' : M ≤ 12 * s^2 / σ^2 := calc
      _ ≤ (12 * s^2 / τ^2) * (τ / σ) := mul_le_mul_of_nonneg_right hm' (by positivity)
      _ = 12 * s^2 / (τ * σ) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (pow_pos hσ _)
        (by simpa only [pow_two] using mul_le_mul_of_nonneg_right hστ hσ.le)
    have hV' : V ≤ σ * q := calc
      _ ≤ (τ * q) * (σ / τ) := mul_le_mul_of_nonneg_right hν' (by positivity)
      _ = _ := by field_simp
    have hprod : 10 * m * ν = 10 * M * V := by dsimp [M, V]; field_simp [hσ.ne', hpos.ne']
    have hlog := Real.log_le_log (show 0 < 2 + m + Real.exp (2*U) by positivity)
      (add_le_add_left (add_le_add_right hM 2) (Real.exp (2*U)))
    have hcharge : charge U m ν ≤ charge U M V := by
      unfold charge
      rw [← hprod]
      exact mul_le_mul_of_nonneg_left hlog (by positivity)
    exact (mul_le_mul_of_nonneg_left hcharge hN).trans
      (f.height hN hcap hq (hm.trans hM) (by dsimp [V]; positivity) hM' hV')
  · intro N hN hcap
    have hf := f.leakage hN hcap
    have hX : 0 ≤ 10 * s^3 / a := by positivity
    have heq : fee s a U τ = fee s a U σ + (10 * s^3 / a) * (τ - σ) := by unfold fee; ring
    rw [heq, mul_add, add_right_comm]
    refine add_le_add hf ?_
    rw [mul_assoc]
    exact mul_le_mul hcap (mul_le_mul_of_nonneg_left hgap hX) (mul_nonneg hX (sub_nonneg.mpr hστ)) (Real.exp_nonneg _)

/-- Raising each aperture to the finite correction floor preserves the
height budget. The leakage allowance increases by an explicit per-step
charge. -/
public theorem finiteTransport_shifted_schedule_with_floor {s a R A L η : ℝ}
    (hs : 10^6 ≤ s) (ha : 0 < a) (hsR : s ≤ R) (haR : 1 / a ≤ R)
    (hA : R^8 ≤ A) (hL : A ≤ L) (j : ℕ)
    (hη : 0 ≤ η) (hη₁ : η ≤ 1) (hη₂ : η ≤ a / (2 * s^3)) :
    let Y := level s L j
    ∃ σ h e : ℕ → ℝ,
      (∀ i < j, Funded s a (level s L i) (σ i) (h i) (e i)) ∧
      (∀ i < j, η ≤ σ i ∧ strip s A * Real.sqrt (level s L i / Y) ≤ σ i) ∧
      (∑ i ∈ Finset.range j, h i) ≤ Y * Real.exp (A / 32) ∧
      (∑ i ∈ Finset.range j, e i) ≤ Real.exp (-A / (64 * s)) +
        (j : ℝ) * (Real.exp (s^2) * (10 * s^3 / a) * η) := by
  intro Y
  obtain ⟨σ, h, e, step, lo, totalH, totalE⟩ := finiteTransport_shifted_schedule hs ha hsR haR hA hL j
  let τ (i : ℕ) := max (σ i) η
  let Δ := Real.exp (s^2) * (10 * s^3 / a) * η
  have hs₀ : 0 < s := by linarith
  refine ⟨τ, h, fun i => e i + Δ, ?_, ?_, totalH, ?_⟩
  · intro i hi
    have f := step i hi
    refine funded_raise hs₀ ha f (le_max_left _ _) (max_le f.small hη₂) (max_le f.tiny hη₁)
      (sub_le_iff_le_add.mpr (max_le (le_add_of_nonneg_left hη) (le_add_of_nonneg_right f.pos.le)))
  · intro i hi
    exact ⟨le_max_right _ _, (lo i hi).1.trans (le_max_left _ _)⟩
  · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact add_le_add_left totalE _

#print axioms finiteTransport_shifted_schedule_with_floor

end RadicalMultiplicity
