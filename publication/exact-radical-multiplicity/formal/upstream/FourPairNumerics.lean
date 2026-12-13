import RadicalMultiplicity.AdditionContact

/-! Symbolic calibration of the published four-pair parameters. -/

namespace RadicalMultiplicity

set_option autoImplicit false

def fourPairWittLength (v : ℕ) : ℕ := 2^(2^v)

def fourPairAuxiliaryDegree (v : ℕ) : ℕ := 2^1000*(fourPairWittLength v)^4

def fourPairParameterCap (v : ℕ) : ℕ :=
  10^6+fourPairWittLength v+fourPairAuxiliaryDegree v+(3*2001)^4+9

/-- The parameter bounds at a symbolic tower height. Specialize to
`v = 402` for the four-pair theorem. -/
theorem fourPair_calibration {v : ℕ} (hv : 401 ≤ v) :
    let s := fourPairWittLength v
    let A := fourPairAuxiliaryDegree v
    let Z := fourPairParameterCap v
    10^6 ≤ s ∧ (2:ℝ)^400 ≤ Real.log (s:ℝ) ∧ 1000 ≤ A ∧
    10^6 ≤ Z ∧ s ≤ Z ∧ A ≤ Z ∧ Fintype.card AdditionContactPattern ≤ Z ∧
    Z ≤ 2^(1001+2^(v+2)) := by
  intro s A Z
  have hExp : (2:ℕ)^401 ≤ (2:ℕ)^v := Nat.pow_le_pow_right (by decide) hv
  have hs : (2:ℕ)^54 ≤ s := by
    change 2^54 ≤ (2:ℕ)^(2^v)
    have h₁ : 54 ≤ (2:ℕ)^401 :=
      (show 54 ≤ (2:ℕ)^6 by decide).trans (Nat.pow_le_pow_right (by decide) (by decide))
    exact Nat.pow_le_pow_right (by decide) (h₁.trans hExp)
  have hs₂ : 2 ≤ s := (show 2 ≤ 2^54 by decide).trans hs
  have hlog : (2:ℝ)^400 ≤ Real.log (s:ℝ) := by
    have hExp' : (2:ℝ)^401 ≤ (2:ℝ)^v := by exact_mod_cast hExp
    have h₂ : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    change (2:ℝ)^400 ≤ Real.log (((2:ℕ)^(2^v) : ℕ):ℝ)
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_pow, Nat.cast_ofNat]
    calc
      _ = (2:ℝ)^401*(1/2) := by rw [show (401:ℕ)=400+1 from rfl, pow_add, pow_one]; ring
      _ ≤ _ := mul_le_mul hExp' h₂ (by norm_num) (by positivity)
  have hA : 1000 ≤ A := by
    change 1000 ≤ 2^1000*s^4
    have h0 : 1000 ≤ (2:ℕ)^1000 :=
      (show 1000 ≤ (2:ℕ)^10 by decide).trans (Nat.pow_le_pow_right (by decide) (by decide))
    exact h0.trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _))
  have hsA : 2*s ≤ A := by
    change 2*s ≤ 2^1000*s^4
    have hs₄ : s^2 ≤ s^4 := Nat.pow_le_pow_right (by omega) (by decide)
    have hs₂' : 2*s ≤ s^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hs₂
    exact (hs₂'.trans hs₄).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hsmall : 10^6+(3*2001)^4+9 ≤ s :=
    (show 10^6+(3*2001)^4+9 ≤ 2^54 by decide).trans hs
  have hZ : Z ≤ 2*A := by change 10^6+s+A+(3*2001)^4+9 ≤ 2*A; omega
  have hAe : 2*A = 2^(1001+2^(v+2)) := by
    change 2*(2^1000*((2:ℕ)^(2^v))^4) = _
    rw [← pow_mul, ← pow_add, ← pow_succ']
    congr 1
    have hh : (2:ℕ)^(v+2) = (2:ℕ)^v*4 := by rw [pow_add]; rfl
    omega
  have hN : Fintype.card AdditionContactPattern ≤ (3*2001)^4 :=
    addition_contact_pattern_card.trans (Nat.pow_le_pow_left (by decide) _)
  refine ⟨(show 10^6 ≤ 2^54 by decide).trans hs,hlog,hA,?_,?_,?_,?_,hZ.trans_eq hAe⟩
  all_goals
    change _ ≤ 10^6+s+A+(3*2001)^4+9
    omega

#print axioms fourPair_calibration

end RadicalMultiplicity
