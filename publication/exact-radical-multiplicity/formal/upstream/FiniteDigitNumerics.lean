import FiniteDigitJets

/-! Numerical margins for the two digit representatives at the cutoff. -/
namespace RadicalMultiplicity

open MvPolynomial
open scoped BigOperators

theorem finiteDigit_base_product_degree {ι σ : Type} [Fintype ι]
    (g : ι → MvPolynomial σ ℤ) (b : ι → ℕ) {L : ℕ}
    (hg : ∀ i, (g i).totalDegree ≤ L) :
    (∏ i, (g i)^b i).totalDegree ≤ L*(∑ i, b i) := by
  apply (totalDegree_finsetProd ..).trans
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_comm L (b i)]
  exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hg i))

/-- The split-marking representative fits the fixed degree and energy budgets
whenever the number of variables and contact-order cap fit the parameter cap. -/
theorem finiteDigit_second_budget {Z A s k L M m E : ℝ}
    (hZ : 10^6 ≤ Z) (hA : 0 ≤ A) (hAZ : A ≤ Z) (hs : 1 ≤ s) (hsZ : s ≤ Z)
    (hm : 0 ≤ m) (hmZ : m ≤ Z) (hE : 0 ≤ E) (hEZ : E ≤ Z)
    (hk : 0 ≤ k) (hL : 0 ≤ L) (hLZ : L ≤ k*Z^5) (hM : M ≤ L*Z^3) :
    ((m*A*E+1)*L+M ≤ k*Z^20/2) ∧ ((s-1)*(m*A) ≤ Z^20) := by
  have hz : 1 ≤ Z := by linarith only [hZ]
  have hcoeff : m*A*E+1 ≤ 2*Z^3 := by
    have h : m*A*E ≤ Z^3 := by rw [show Z^3=Z*Z*Z by ring]; gcongr
    have h' : 1 ≤ Z^3 := one_le_pow₀ hz
    linarith only [h,h']
  constructor
  · calc
      _ ≤ (2*Z^3)*L + L*Z^3 := add_le_add (mul_le_mul_of_nonneg_right hcoeff hL) hM
      _ = 3*L*Z^3 := by ring
      _ ≤ 3*(k*Z^5)*Z^3 := by gcongr
      _ = 3*(k*Z^8) := by ring
      _ ≤ k*Z^20/2 := by
        have h : (6:ℝ) ≤ Z^12 := (show 6 ≤ Z by linarith only [hZ]).trans
          (by simpa only [pow_one] using pow_le_pow_right₀ hz (show 1 ≤ 12 by decide))
        rw [show (20:ℕ)=12+8 by decide,pow_add]
        nlinarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ k*Z^8 by positivity)]
  · calc
      _ ≤ Z*(Z*Z) := by gcongr <;> linarith only [hsZ,hs]
      _ = Z^3 := by ring
      _ ≤ _ := pow_le_pow_right₀ hz (by decide)

/-- The numerical budget for the four-pair representative. -/
theorem finiteDigit_cutoff_second_budget {Z A s k L M : ℝ}
    (hZ : 10^6 ≤ Z) (hA : 0 ≤ A) (hAZ : A ≤ Z) (hs : 1 ≤ s) (hsZ : s ≤ Z)
    (hk : 0 ≤ k) (hL : 0 ≤ L) (hLZ : L ≤ k*Z^5) (hM : M ≤ L*Z^3) :
    ((9*A*2001+1)*L+M ≤ k*Z^20/2) ∧ ((s-1)*(9*A) ≤ Z^20) :=
  finiteDigit_second_budget hZ hA hAZ hs hsZ (by norm_num) (by linarith only [hZ])
    (by norm_num) (by linarith only [hZ]) hk hL hLZ hM

/-- The saving in the scaled target coordinates pays for the first
representative and the available row degree after amplification. -/
theorem finiteDigit_first_budget {A k D₀ W m ω ε : ℝ}
    (hA : 0 ≤ A) (hk : 0 ≤ k) (hε : 0 ≤ ε)
    (hsize : (1+ε)*m ≤ k/(4*ω)) (hωA : 1 ≤ A/(4*ω))
    (hsaving : (1+ε)*A*W + A/(2*ω) ≤ D₀)
    {L : ℝ} (hL : L ≤ k*W+m) :
    (1+ε)*A*L ≤ k*(D₀-1) := by
  have hroom : (1+ε)*A*m ≤ k*(A/(4*ω)) := by
    have h := mul_le_mul_of_nonneg_right hsize hA
    calc
      _ = ((1+ε)*m)*A := by ring
      _ ≤ (k/(4*ω))*A := h
      _ = _ := by ring
  have h1 := mul_le_mul_of_nonneg_left hωA hk
  have h2 := mul_le_mul_of_nonneg_left hsaving hk
  have hf : A/(2*ω) = 2*(A/(4*ω)) := by ring
  calc
    (1+ε)*A*L ≤ (1+ε)*A*(k*W+m) := by gcongr
    _ ≤ k*(D₀-1) := by rw [hf] at h2; nlinarith only [hroom,h1,h2]

theorem finiteDigit_cutoff_first_budget {A k D₀ W m ω : ℝ}
    (hA : 0 ≤ A) (hk : 0 ≤ k)
    (hsize : (1+1/1000)*m ≤ k/(4*ω)) (hωA : 1 ≤ A/(4*ω))
    (hsaving : (1+1/1000)*A*W + A/(2*ω) ≤ D₀)
    {L : ℝ} (hL : L ≤ k*W+m) :
    (1+1/1000)*A*L ≤ k*(D₀-1) :=
  finiteDigit_first_budget hA hk (by norm_num) hsize hωA hsaving hL

#print axioms finiteDigit_second_budget
#print axioms finiteDigit_first_budget
#print axioms finiteDigit_base_product_degree
#print axioms finiteDigit_cutoff_second_budget
#print axioms finiteDigit_cutoff_first_budget

end RadicalMultiplicity
