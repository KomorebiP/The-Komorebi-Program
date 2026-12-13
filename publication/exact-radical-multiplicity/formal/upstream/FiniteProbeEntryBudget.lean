import FiniteHelpers

/-! Numerical entry budget for the fixed Taylor translation on the
integer helper labels. -/

namespace RadicalMultiplicity

open Real

/-- The count of Taylor columns, coefficient norm, helper label
height, and least-residue translation together fit the claimed
helper probe bound. -/
theorem finiteProbe_helper_entry_budget {K T f ub F C J b : ℕ} {logPrime : ℝ}
    (hK : 4 ≤ K) (hT : 1 ≤ T) (hf : f ≤ K^2) (hub : ub ≤ K)
    (hF : F ≤ K^2) (hC : C ≤ K) (hJ : log ((f:ℝ)+J) ≤ 2*T)
    (hb : b ≤ T) (hprime : 1 ≤ logPrime) :
    log 2 + f*log ((f:ℝ)+J) + (T:ℝ)*ub*log F +
      (T:ℝ)*(K*C+1)*(K^4+1)*logPrime + b*logPrime ≤
      (T:ℝ)*K^8*logPrime := by
  have k₄ : (4:ℝ) ≤ K := by exact_mod_cast hK
  have k₁ : (1:ℝ) ≤ K := by linarith only [k₄]
  have t₁ : (1:ℝ) ≤ T := by exact_mod_cast hT
  have f₂ : (f:ℝ) ≤ (K:ℝ)^2 := by exact_mod_cast hf
  have u₁ : (ub:ℝ) ≤ K := by exact_mod_cast hub
  have c₁ : (C:ℝ) ≤ K := by exact_mod_cast hC
  have b₁ : (b:ℝ) ≤ T := by exact_mod_cast hb
  have hlog : log (F:ℝ) ≤ 2*(K:ℝ) := by
    by_cases h : F = 0
    · simp [h]
    · have hF' : (F:ℝ) ≤ (K:ℝ)^2 := by exact_mod_cast hF
      have hF₀ : (0:ℝ) < F := by exact_mod_cast Nat.pos_of_ne_zero h
      refine (log_le_log hF₀ hF').trans ?_
      rw [log_pow,Nat.cast_ofNat]
      linarith only [log_le_sub_one_of_pos (show (0:ℝ) < K by linarith only [k₁])]
  have count : (f:ℝ)*log ((f:ℝ)+J) ≤ (K:ℝ)^2*(2*T) :=
    (mul_le_mul_of_nonneg_left hJ (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right f₂ (by positivity))
  have core : (T:ℝ)*ub*log F ≤ (T:ℝ)*K*(2*K) :=
    (mul_le_mul_of_nonneg_left hlog (by positivity)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left u₁ (by positivity)) (by positivity))
  have square : (1:ℝ) ≤ (K:ℝ)^2 := one_le_pow₀ k₁
  have fourth : (1:ℝ) ≤ (K:ℝ)^4 := one_le_pow₀ k₁
  have row : (K:ℝ)*C+1 ≤ 2*(K:ℝ)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left c₁ (Nat.cast_nonneg (α := ℝ) K),square]
  have height : (K:ℝ)^4+1 ≤ 2*(K:ℝ)^4 := by linarith only [fourth]
  have large : (T:ℝ)*(K*C+1)*(K^4+1)*logPrime ≤
      (T:ℝ)*(4*(K:ℝ)^6)*logPrime := by
    rw [mul_assoc (T:ℝ) (K*C+1) (K^4+1),show 4*(K:ℝ)^6 = (2*(K:ℝ)^2)*(2*(K:ℝ)^4) by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul row height (by positivity) (by positivity)) (by positivity)) (by linarith only [hprime])
  have common : (T:ℝ) ≤ (T:ℝ)*logPrime :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) hprime
  have small : log 2+(f:ℝ)*log ((f:ℝ)+J)+(T:ℝ)*ub*log F+(b:ℝ)*logPrime ≤
      (T:ℝ)*(4*(K:ℝ)^2+2)*logPrime := by
    have hb' := mul_le_mul_of_nonneg_right b₁ (show 0 ≤ logPrime by linarith only [hprime])
    have hlog₂ := log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))
    have hc := mul_le_mul_of_nonneg_left common (show 0 ≤ 4*(K:ℝ)^2 by positivity)
    linarith only [count,core,hb',hlog₂,t₁,common,hc]
  have budget : 4*(K:ℝ)^6+4*(K:ℝ)^2+2 ≤ (K:ℝ)^8 := by
    have hm : (K:ℝ)^2 ≤ (K:ℝ)^6 := pow_le_pow_right₀ k₁ (by decide)
    have hs : (1:ℝ) ≤ (K:ℝ)^6 := one_le_pow₀ k₁
    have h₁ : (10:ℝ) ≤ (K:ℝ)^2 :=
      (show (10:ℝ) ≤ (4:ℝ)^2 by norm_num).trans (pow_le_pow_left₀ (by norm_num) k₄ 2)
    have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (K:ℝ)^6 by positivity)
    nlinarith only [hm,hs,h₂]
  have final := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left budget
    (Nat.cast_nonneg (α := ℝ) T)) (show 0 ≤ logPrime by linarith only [hprime])
  linarith only [small,large,final]

/-- The helper probe entry budget fits the leakage-scale allowance
at the simulation primes used in the construction. -/
theorem finiteProbe_helper_entry_at_cutoff {K X T f ub F C J b ℓ : ℕ} {H : ℝ}
    (hK : 4 ≤ K) (hT : 1 ≤ T) (hf : f ≤ K^2) (hub : ub ≤ K)
    (hF : F ≤ K^2) (hC : C ≤ K) (hJ : log ((f:ℝ)+J) ≤ 2*T)
    (hb : b ≤ T) (hprime : 1 ≤ log (ℓ:ℝ)) (hX : K ≤ X) (hℓ : 0 < ℓ)
    (hH : 0 ≤ H) (upper : log (ℓ:ℝ) ≤ exp (-399*(X:ℝ))*H) :
    log 2 + f*log ((f:ℝ)+J) + (T:ℝ)*ub*log F +
      (T:ℝ)*(K*C+1)*(K^4+1)*log (ℓ:ℝ) + b*log (ℓ:ℝ) ≤
      exp (-150*(X:ℝ))*((T:ℝ)*H) :=
  (finiteProbe_helper_entry_budget hK hT hf hub hF hC hJ hb hprime).trans
    (finiteHelper_height_room hX hℓ hH (Nat.cast_nonneg T) upper).2

#print axioms finiteProbe_helper_entry_budget
#print axioms finiteProbe_helper_entry_at_cutoff

end RadicalMultiplicity
