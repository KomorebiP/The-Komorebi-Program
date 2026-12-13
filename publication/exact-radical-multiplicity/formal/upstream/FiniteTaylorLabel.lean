import FiniteTaylorParameters
import OAI.NumberTheory.ABC.Polar.Signs

/-! The sign matrix and channel bounds for the fixed target labels. -/

namespace RadicalMultiplicity

open scoped BigOperators
open OAI.NumberTheory.ABC

set_option autoImplicit false

private theorem signed_channel_le {σ : Type} [Fintype σ] (a z : σ → ℤ) {U : ℝ}
    (ha : ∀ i, |a i| = 1) (hz : ∀ i, |(z i : ℝ)| ≤ U) :
    |((∑ i, a i*z i : ℤ) : ℝ)| ≤ Fintype.card σ * U := by
  rw [Int.cast_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _i : σ, U := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hsign : |(a i : ℝ)| = 1 := by exact_mod_cast ha i
      rw [Int.cast_mul, abs_mul, hsign, one_mul]
      exact hz i
    _ = _ := by simp

/-- A sign matrix at the actual channel count, with the required
target and helper bounds on its integral linear combinations. -/
theorem finiteTaylor_channels {σ I : Type} [Fintype σ] (Z : ℕ) (hZ : 1000 < Z)
    (H Hₒ : ℝ) (z : Option I → σ → ℤ) :
    let B : ℕ := 2^(Z^6)
    let k : ℕ := 2^(2*B^4)
    let n := k^6
    let X := n*B
    Fintype.card σ ≤ k^2 → 3*(k:ℝ)^3 ≤ H → H ≤ Hₒ →
    (2:ℝ)^(X^2) < Hₒ →
    (∀ j, |(z none j:ℝ)| ≤ 3*Real.exp (H/k)) →
    (∀ i j, |(z (some i) j:ℝ)| ≤ Real.exp (Real.exp (-390*(X:ℝ))*Hₒ)) →
    ∃ A : Fin n → σ → ℤ, Polar.Moments A ∧
      (∀ j, |((∑ t, A j t*z none t : ℤ):ℝ)| ≤ Real.exp (2*Hₒ/k)) ∧
      ∀ i j, |((∑ t, A j t*z (some i) t : ℤ):ℝ)| ≤ Real.exp (Real.exp (-389*(X:ℝ))*Hₒ) := by
  intro B k n X hσ hH hHH hHₒ ht hh
  have hB : 0 < B := by positivity
  have hk : 4 ≤ k := by
    change (2:ℕ)^2 ≤ 2^(2*B^4)
    apply Nat.pow_le_pow_right (by decide)
    have h : 0 < B^4 := by positivity
    omega
  have hk₀ : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hkQ : 2 ≤ k^2 := (show 2 ≤ (4:ℕ)^2 by decide).trans (Nat.pow_le_pow_left hk _)
  have hQ : ∃ b : ℕ, k^2 = 2^b := by
    refine ⟨(2*B^4)*2,?_⟩
    change ((2:ℕ)^(2*B^4))^2 = _
    rw [← pow_mul]
  have hdvd : (k^2)^2 ∣ n := by rw [← pow_mul]; exact pow_dvd_pow _ (by decide)
  obtain ⟨A,hA,mom⟩ := Polar.signs (k^2) hkQ hQ σ n hσ hdvd
  refine ⟨A,mom,?_,?_⟩
  · intro j
    refine (signed_channel_le (A j) (z none) (hA j) ht).trans ?_
    have hc : (Fintype.card σ:ℝ) ≤ (k:ℝ)^2 := by exact_mod_cast hσ
    have hExp : 3*(Fintype.card σ:ℝ) ≤ Real.exp (H/k) := by
      have h := (le_div_iff₀ hk₀).mpr (show 3*(k:ℝ)^2*k ≤ H by
        convert hH using 1
        ring)
      linarith only [h,mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 3),
        Real.add_one_le_exp (H/k)]
    calc
      _ = 3*(Fintype.card σ:ℝ)*Real.exp (H/k) := by ring
      _ ≤ Real.exp (H/k)*Real.exp (H/k) :=
        mul_le_mul_of_nonneg_right hExp (Real.exp_nonneg _)
      _ ≤ _ := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        rw [two_mul Hₒ, add_div]
        exact add_le_add (div_le_div_of_nonneg_right hHH hk₀.le)
          (div_le_div_of_nonneg_right hHH hk₀.le)
  · intro i j
    refine (signed_channel_le (A j) (z (some i)) (hA j) (hh i)).trans ?_
    have hX : 20000 ≤ X := (finiteWitt_exact_threshold_margins hZ).2.2.2.2.2.2.2.1
    have hX' : (20000:ℝ) ≤ X := by exact_mod_cast hX
    have hγ : Real.exp (10000*(X:ℝ)) < Hₒ := finiteWitt_height_room hX hHₒ
    let u := Real.exp (-390*(X:ℝ))*Hₒ
    have hu : Real.exp (9610*(X:ℝ)) ≤ u := calc
      _ = Real.exp (-390*(X:ℝ))*Real.exp (10000*(X:ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hγ.le (Real.exp_nonneg _)
    have hcardX : Fintype.card σ ≤ X := hσ.trans
      ((pow_le_pow_right₀ (by omega : 1 ≤ k) (by decide : 2 ≤ 6)).trans
        (Nat.le_mul_of_pos_right _ hB))
    have hc : (Fintype.card σ:ℝ) ≤ Real.exp u := by
      have hs : (Fintype.card σ:ℝ) ≤ X := by exact_mod_cast hcardX
      linarith only [hs,hu,hX',Real.add_one_le_exp (9610*(X:ℝ)),Real.add_one_le_exp u]
    have hu₀ : 0 ≤ u := (Real.exp_nonneg _).trans hu
    have htwo : 2 ≤ Real.exp (X:ℝ) := by linarith only [hX',Real.add_one_le_exp (X:ℝ)]
    calc
      _ ≤ Real.exp u * Real.exp u := mul_le_mul_of_nonneg_right hc (Real.exp_nonneg _)
      _ = Real.exp (2*u) := by rw [← Real.exp_add, two_mul]
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        refine (mul_le_mul_of_nonneg_right htwo hu₀).trans_eq ?_
        dsimp [u]
        rw [← mul_assoc, ← Real.exp_add]
        congr 2
        ring

#print axioms finiteTaylor_channels

end RadicalMultiplicity
