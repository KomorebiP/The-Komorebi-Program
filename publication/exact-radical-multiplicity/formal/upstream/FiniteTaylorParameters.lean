import FiniteTaylorObstruction
import Mathlib.Tactic.Abel

/-! Numerical witnesses for the fixed Taylor obstruction. -/

namespace RadicalMultiplicity

open scoped BigOperators

set_option autoImplicit false

/-- Exhibit the transport constants at the six-level cutoff, including
the enlarged working width used by the finite mask estimate. -/
theorem finiteTaylor_parameter_choices {Z s : ℕ} (hZ : 10^6 ≤ Z)
    (hs : 10^6 ≤ s) (hsZ : s ≤ Z) :
    let R : ℕ := 2^(Z^5)
    let B : ℕ := 2^(Z^6)
    let k : ℕ := 2^(2*B^4)
    let X := k^6*B
    let z : ℝ := Z
    let C := z^20
    let ρ : ℝ := (10000*C)⁻¹
    let γ := (z^22)⁻¹
    let W₀ := 2*(s:ℝ)^3
    let R₀ := 2*z^3*(R:ℝ)
    let a := min 1 (ρ*γ)/4
    let β := a/(4*(s:ℝ)^2)
    let lam : ℝ := 1/(128*(s:ℝ)*W₀)
    let mask : ℝ := 4*(s:ℝ)^3*R
    0 < γ ∧ γ ≤ 1 ∧ 1 ≤ W₀ ∧ 4*(s:ℝ)^3 ≤ 2*W₀ ∧
    40000*(C+4)*γ ≤ 1 ∧ W₀ ≤ R ∧ 10000/β ≤ z^50 ∧
    1/γ ≤ R ∧ 1/R ≤ ρ ∧ 1/a ≤ R ∧ 1/a ≤ z^100 ∧
    (R:ℝ) ≤ R₀ ∧ R₀^1000 < B ∧ R₀ ≤ X ∧ mask ≤ 2*R₀ ∧
    β*lam ≤ 1 ∧ 8 ≤ β*lam*B ∧ 1/R₀^3 ≤ (1/100)*β*lam/100 := by
  intro R B k X z C ρ γ W₀ R₀ a β lam mask
  have hZ' : (10:ℝ)^6 ≤ z := by
    change (10:ℝ)^6 ≤ (Z:ℝ)
    exact_mod_cast hZ
  have hs' : (10:ℝ)^6 ≤ s := by exact_mod_cast hs
  have hz₁ : 1 ≤ z := by linarith only [hZ']
  have hz₀ : 0 < z := by linarith
  have hsz : (s:ℝ) ≤ z := by change (s:ℝ) ≤ (Z:ℝ); exact_mod_cast hsZ
  have hs₁ : (1:ℝ) ≤ s := by linarith only [hs']
  have hs₀ : (0:ℝ) < s := by linarith
  have hp {i j : ℕ} (hij : i ≤ j) : z^i ≤ z^j := pow_le_pow_right₀ hz₁ hij
  have hC₁ : 1 ≤ C := one_le_pow₀ hz₁
  have hC₀ : 0 < C := by linarith
  have hR : z^64 ≤ (R:ℝ) := by
    change (Z:ℝ)^64 ≤ (R:ℝ)
    exact_mod_cast (finiteWitt_exact_threshold_margins (show 1000 < Z by omega)).2.1
  have hR₁ : (1:ℝ) ≤ R := (one_le_pow₀ hz₁).trans hR
  have hRpos : (0:ℝ) < R := by linarith
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hγ₁ : γ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hz₁)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρ₁ : ρ ≤ 1 := by
    apply inv_le_one_of_one_le₀
    linarith only [hC₁]
  have ha : a = (40000*z^42)⁻¹ := by
    have h := mul_le_mul hρ₁ hγ₁ hγ.le (by norm_num)
    change min 1 (ρ*γ)/4 = _
    rw [min_eq_right (h.trans_eq (one_mul _))]
    dsimp [ρ,γ,C]
    rw [show (42:ℕ)=20+22 from rfl, pow_add]
    field_simp <;> norm_num
  have hβ : β = (160000*z^42*(s:ℝ)^2)⁻¹ := by
    change a/(4*(s:ℝ)^2) = _
    rw [ha]
    field_simp <;> norm_num
  have hlam : lam = (256*(s:ℝ)^4)⁻¹ := by
    dsimp [lam,W₀]
    field_simp
    ring
  have hCγ : 40000*(C+4)*γ ≤ 1 := by
    change _ * (z^22)⁻¹ ≤ _
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity)).mpr
    rw [show (22:ℕ)=2+20 from rfl, pow_add]
    rw [one_mul]
    change 40000*(C+4) ≤ z^2*C
    have hh : 200000 ≤ z^2 := (by norm_num : (200000:ℝ) ≤ (10^6)^2).trans
      (pow_le_pow_left₀ (by norm_num) hZ' _)
    nlinarith only [hC₁,mul_le_mul_of_nonneg_right hh hC₀.le]
  have hW₁ : 1 ≤ W₀ :=
    (one_le_pow₀ hs₁).trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hW₀ : 4*(s:ℝ)^3 ≤ 2*W₀ := by dsimp [W₀]; ring_nf; exact le_rfl
  have hfour : 4*z^3 ≤ z^4 := by
    rw [pow_succ' z 3]
    exact mul_le_mul_of_nonneg_right (by linarith only [hZ']) (by positivity)
  have hW : W₀ ≤ R := calc
    _ ≤ 4*z^3 := by
      change 2*(s:ℝ)^3 ≤ _
      have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs₀.le hsz 3) (by norm_num : (0:ℝ) ≤ 2)
      linarith only [h, pow_nonneg hz₀.le 3]
    _ ≤ _ := hfour.trans ((hp (by decide : 4 ≤ 64)).trans hR)
  have hβ₀ : 0 < β := by rw [hβ]; positivity
  have hlam₀ : 0 < lam := by rw [hlam]; positivity
  have hk : 10000/β ≤ z^50 := by
    rw [hβ, div_inv_eq_mul]
    have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs₀.le hsz 2)
      (show 0 ≤ 10000*(160000*z^42) by positivity)
    calc
      _ ≤ 10000*(160000*z^42)*z^2 := by simpa only [mul_assoc] using hm
      _ = 1600000000*z^44 := by ring
      _ ≤ z^50 := by
        rw [show (50:ℕ)=6+44 from rfl, pow_add]
        exact mul_le_mul_of_nonneg_right ((by norm_num : (1600000000:ℝ) ≤ (10^6)^6).trans
          (pow_le_pow_left₀ (by norm_num) hZ' _)) (by positivity)
  have hγR : 1/γ ≤ R := by
    dsimp [γ]
    rw [div_inv_eq_mul, one_mul]
    exact (hp (by decide : 22 ≤ 64)).trans hR
  have hρR : 1/(R:ℝ) ≤ ρ := by
    change 1/(R:ℝ) ≤ (10000*C)⁻¹
    rw [← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    calc
      _ ≤ z^21 := by rw [pow_succ' z 20]; exact mul_le_mul_of_nonneg_right (by linarith only [hZ']) hC₀.le
      _ ≤ _ := (hp (by decide : 21 ≤ 64)).trans hR
  have ha₄₃ : 1/a ≤ z^43 := by
    rw [ha, div_inv_eq_mul, one_mul, pow_succ' z 42]
    exact mul_le_mul_of_nonneg_right (by linarith only [hZ']) (by positivity)
  have hR₀ : (R:ℝ) ≤ R₀ := by
    change _ ≤ 2*z^3*R
    exact le_mul_of_one_le_left hRpos.le
      (by linarith only [one_le_pow₀ hz₁ (n := 3)])
  have hR₀₂ : R₀ ≤ (R:ℝ)^2 := by
    change 2*z^3*R ≤ _
    rw [pow_two]
    refine mul_le_mul_of_nonneg_right ?_ hRpos.le
    exact (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 4) (show 0 ≤ z^3 by positivity)).trans
      (hfour.trans ((hp (by decide : 4 ≤ 64)).trans hR))
  have hRB : (R:ℝ)^2000 < (B:ℝ) := by
    have hnat : R^2000 < B := by
      change (2^(Z^5) : ℕ)^2000 < 2^(Z^6)
      rw [← pow_mul, pow_succ' Z 5]
      apply Nat.pow_lt_pow_right (by decide)
      rw [mul_comm Z]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    exact_mod_cast hnat
  have hR₀B : R₀^1000 < (B:ℝ) := by
    have he : (((R:ℝ)^2)^1000) = (R:ℝ)^2000 := by rw [← pow_mul]
    exact (pow_le_pow_left₀ (hRpos.le.trans hR₀) hR₀₂ _).trans_lt (he.trans_lt hRB)
  have hR₀₁ : 1 ≤ R₀ := hR₁.trans hR₀
  have hBX : (B:ℝ) ≤ X := by
    exact_mod_cast (show B ≤ X from Nat.le_mul_of_pos_left _ (by positivity))
  have hmask : mask ≤ 2*R₀ := by
    have hscube := pow_le_pow_left₀ hs₀.le hsz 3
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscube (by norm_num : (0:ℝ) ≤ 4))
      hRpos.le).trans_eq (by dsimp [R₀]; ring)
  have hβ₁ : β ≤ 1 := by
    rw [hβ]
    apply inv_le_one_of_one_le₀
    have hz := one_le_pow₀ hz₁ (n := 42)
    exact one_le_mul_of_one_le_of_one_le (by linarith only [hz]) (one_le_pow₀ hs₁)
  have hlam₁ : lam ≤ 1 := by
    rw [hlam]
    exact inv_le_one_of_one_le₀ (by linarith only [one_le_pow₀ hs₁ (n := 4)])
  have hbl : 1/(β*lam) ≤ z^50 := by
    rw [hβ,hlam, ← mul_inv, div_inv_eq_mul, one_mul]
    have he : 160000*z^42*(s:ℝ)^2*(256*(s:ℝ)^4) = 40960000*z^42*(s:ℝ)^6 := by ring
    rw [he]
    calc
      _ ≤ 40960000*z^42*z^6 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs₀.le hsz _) (by positivity)
      _ = 40960000*z^48 := by ring
      _ ≤ z^50 := by
        rw [show (50:ℕ)=2+48 from rfl, pow_add]
        exact mul_le_mul_of_nonneg_right ((by norm_num : (40960000:ℝ) ≤ (10^6)^2).trans
          (pow_le_pow_left₀ (by norm_num) hZ' _)) (by positivity)
  have hc : 10000*(1/(β*lam)) ≤ (R:ℝ) := calc
    _ ≤ 10000*z^50 := mul_le_mul_of_nonneg_left hbl (by norm_num)
    _ ≤ z^51 := by rw [pow_succ' z 50]; exact mul_le_mul_of_nonneg_right (by linarith only [hZ']) (by positivity)
    _ ≤ _ := (hp (by decide : 51 ≤ 64)).trans hR
  have hprod : 0 < β*lam := mul_pos hβ₀ hlam₀
  have hc' : 10000 ≤ (β*lam)*R := by
    have hh := (div_le_iff₀ hprod).mp (show 10000/(β*lam) ≤ R by simpa [div_eq_mul_inv] using hc)
    simpa only [mul_comm (R:ℝ)] using hh
  have hRB' : (R:ℝ) ≤ B := (le_self_pow₀ hR₁ (by decide : 2000 ≠ 0)).trans hRB.le
  have hRpow : (R:ℝ) ≤ R₀^3 := hR₀.trans (le_self_pow₀ hR₀₁ (by decide))
  refine ⟨hγ,hγ₁,hW₁,hW₀,hCγ,hW,hk,hγR,hρR,ha₄₃.trans ((hp (by decide : 43 ≤ 64)).trans hR),
    ha₄₃.trans (hp (by decide)),hR₀,hR₀B,?_,hmask,?_,?_,?_⟩
  · exact ((le_self_pow₀ hR₀₁ (by decide : 1000 ≠ 0)).trans hR₀B.le).trans hBX
  · exact (mul_le_mul_of_nonneg_right hβ₁ hlam₀.le).trans (by simpa only [one_mul] using hlam₁)
  · exact (by norm_num : (8:ℝ) ≤ 10000).trans
      (hc'.trans (mul_le_mul_of_nonneg_left hRB' hprod.le))
  · have hh := hc'.trans (mul_le_mul_of_nonneg_left hRpow hprod.le)
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hh]

#print axioms finiteTaylor_parameter_choices

end RadicalMultiplicity
