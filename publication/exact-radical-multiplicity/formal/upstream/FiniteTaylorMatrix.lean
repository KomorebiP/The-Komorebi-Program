import FiniteStackNumerics
import FiniteProbeEntryBudget

/-! Dimension and entry estimates for the actual Taylor blocks. -/

namespace RadicalMultiplicity

open MvPolynomial Real
open OAI.NumberTheory.Transcendence.PolyAction (Mon)
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

set_option autoImplicit false

/-- The second multiplier fits the floor and ceiling used for the
Taylor rows. Each row cutoff has the required bounded aspect. -/
theorem finiteTaylor_row_bounds {σ : Type} (m₀ : MvPolynomial σ ℤ)
    {K T C : ℕ} (hK : 4 ≤ K) (hT : 2 ≤ T) (hC : 1 ≤ C)
    {D₀ : ℝ} (hD : 1 ≤ D₀) (hDC : D₀ ≤ C)
    (hCK : 40000*C^2 ≤ K^2) (hm : m₀.totalDegree ≤ K*C) :
    let ρ : ℝ := (10000*(C:ℝ))⁻¹
    let J := ⌊ρ*(T:ℝ)⌋₊
    let rate (a : Bool) := if a then (K:ℝ)*C else (K:ℝ)*(D₀-1/2)
    let L := finiteProbeDegree m₀ T J rate
    J+1 ≤ T ∧
    (∀ a, J ≤ L a ∧
      ((finiteProbeMultiplier m₀ T J a).totalDegree + L a : ℕ) ≤ T*(K*C+1)) ∧
    (∀ a, L a+1 ≤ K^3*(J/2+1)) := by
  intro ρ J rate L
  have hc : (1:ℝ) ≤ C := by exact_mod_cast hC
  have hk : (4:ℝ) ≤ K := by exact_mod_cast hK
  have ht : (2:ℝ) ≤ T := by exact_mod_cast hT
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρ₂ : ρ ≤ 1/2 := by
    change (10000*(C:ℝ))⁻¹ ≤ _
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hJ : (J:ℝ) ≤ ρ*T := Nat.floor_le (by positivity)
  have hJT : J+1 ≤ T := by
    apply (Nat.cast_le (α := ℝ)).mp
    push_cast
    linarith only [ht,hJ,mul_le_mul_of_nonneg_right hρ₂ (Nat.cast_nonneg (α := ℝ) T)]
  have hmul (a : Bool) : ((finiteProbeMultiplier m₀ T J a).totalDegree : ℝ) ≤ rate a*T := by
    cases a
    · change (totalDegree (1 : MvPolynomial σ ℤ) : ℝ) ≤ (K:ℝ)*(D₀-1/2)*T
      rw [totalDegree_one, Nat.cast_zero]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (Nat.cast_nonneg _)
    · change ((m₀^(T-2*J)).totalDegree : ℝ) ≤ (K:ℝ)*C*T
      have h : (m₀^(T-2*J)).totalDegree ≤ K*C*T :=
        (totalDegree_pow ..).trans ((Nat.mul_le_mul (Nat.sub_le ..) hm).trans_eq (mul_comm ..))
      exact_mod_cast h
  have hrate (a : Bool) : 0 ≤ rate a ∧ rate a ≤ (K:ℝ)*C := by
    cases a
    · change 0 ≤ (K:ℝ)*(D₀-1/2) ∧ (K:ℝ)*(D₀-1/2) ≤ (K:ℝ)*C
      exact ⟨mul_nonneg (Nat.cast_nonneg _) (by linarith),
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)⟩
    · exact ⟨by change 0 ≤ (K:ℝ)*C; positivity, le_rfl⟩
  have hrow (a : Bool) := finiteProbe_row_degrees m₀ hJT rate a (hrate a).1 (hmul a)
  have hcap (a : Bool) : (finiteProbeMultiplier m₀ T J a).totalDegree + L a ≤ T*(K*C+1) := by
    have h := (hrow a).2.trans (mul_le_mul_of_nonneg_left (add_le_add_left (hrate a).2 1)
      (Nat.cast_nonneg T))
    exact_mod_cast h
  refine ⟨hJT,fun a => ⟨(hrow a).1,hcap a⟩,fun a => ?_⟩
  have hJ' : ρ*T ≤ (J:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have hJ₂ : J+1 ≤ 2*(J/2+1) := by omega
  have hJ₂' : (J:ℝ)+1 ≤ 2*((J/2:ℕ):ℝ)+2 := by exact_mod_cast hJ₂
  have he : (T:ℝ) ≤ 20000*(C:ℝ)*(((J/2:ℕ):ℝ)+1) := by
    change (10000*(C:ℝ))⁻¹*T ≤ _ at hJ'
    rw [inv_mul_eq_div] at hJ'
    have hh := (div_le_iff₀ (show 0 < 10000*(C:ℝ) by positivity)).mp (hJ'.trans hJ₂')
    linarith only [hh]
  have he' : (K:ℝ)*C+2 ≤ 2*(K:ℝ)*C := by
    have hb : (4:ℝ) ≤ (K:ℝ)*C := hk.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hc)
    linarith only [hb]
  have hL (a : Bool) : (L a:ℝ)+1 ≤ (T:ℝ)*(2*(K:ℝ)*C) := by
    have hh : (L a:ℝ) ≤ (T:ℝ)*((K:ℝ)*C+1) := by
      exact_mod_cast ((Nat.le_add_left _ _).trans (hcap a))
    have h := mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg (α := ℝ) T)
    linarith only [hh,h,ht,show (T:ℝ)*((K:ℝ)*C+2) = (T:ℝ)*((K:ℝ)*C+1)+(T:ℝ) by ring]
  have hCK' : (40000:ℝ)*(C:ℝ)^2 ≤ (K:ℝ)^2 := by exact_mod_cast hCK
  have ht' : 0 ≤ 2*(K:ℝ)*C := by positivity
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  calc
    _ ≤ T*(2*(K:ℝ)*C) := hL a
    _ ≤ (20000*(C:ℝ)*(((J/2:ℕ):ℝ)+1))*(2*(K:ℝ)*C) := mul_le_mul_of_nonneg_right he ht'
    _ = (K:ℝ)*(40000*(C:ℝ)^2)*(((J/2:ℕ):ℝ)+1) := by ring
    _ ≤ (K:ℝ)*(K:ℝ)^2*(((J/2:ℕ):ℝ)+1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCK' (Nat.cast_nonneg _)) (by positivity)
    _ = _ := by ring

/-- Individual column bounds and the aspect inequality control the
logarithms of both matrix dimensions. -/
theorem finiteTaylor_dimension_logs {σ : Type} [Fintype σ] {K X T r : ℕ} {H : ℝ}
    (hK : 4 ≤ K) (hX : 20000 ≤ X) (hKX : K^6 ≤ X) (hH : (2:ℝ)^(X^2) < H)
    (hT : (T:ℝ) ≤ 2*H) (hσ : Fintype.card σ ≤ K^2) (hr : r ≤ T)
    (L : Bool → ℕ) (hL : ∀ a, L a+1 ≤ K^3*(r+1)) :
    log (Nat.card (FiniteProbeRow σ L)) ≤ H ∧
      log (Nat.card (Mon σ r)) ≤ H ∧
      log (Nat.card (FiniteProbeRow σ L))-log (Nat.card (Mon σ r)) ≤ (K:ℝ)^6 := by
  let _ : Nonempty (Mon σ r) := ⟨⟨0,by simp⟩⟩
  have hroom := finiteWitt_height_room hX hH
  have hK' : (4:ℝ) ≤ K := by exact_mod_cast hK
  have hx : (K:ℝ)^6 ≤ X := by exact_mod_cast hKX
  have hlarge : 64*(K:ℝ)^6 ≤ H := by
    have hx' := mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 64)
    linarith only [hroom, hx', Real.add_one_le_exp (10000*(X:ℝ)), Nat.cast_nonneg (α := ℝ) X]
  have hH₁ : 1 ≤ H := by
    have h := one_le_pow₀ (show 1 ≤ (K:ℝ) by linarith) (n := 6)
    linarith only [hlarge,h]
  have hc := Mon.card_le σ r
  have hc' : (Fintype.card (Mon σ r):ℝ) ≤ ((r:ℝ)+1)^Fintype.card σ := by exact_mod_cast hc
  have hp : 0 < (Fintype.card (Mon σ r):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcol := log_le_log hp hc'
  rw [log_pow] at hcol
  have hT₃ : (r:ℝ)+1 ≤ 3*H := by
    have hr' : (r:ℝ) ≤ T := by exact_mod_cast hr
    linarith only [hr',hH₁,hT]
  let f : ℝ := Fintype.card σ
  have hf : f ≤ (K:ℝ)^2 := by
    change (Fintype.card σ : ℝ) ≤ (K:ℝ)^2
    exact_mod_cast hσ
  have hf₀ : 0 ≤ f := by positivity
  have hlg : log ((r:ℝ)+1) ≤ log (3*H) := log_le_log (by positivity) hT₃
  have hsmall : (K:ℝ)^2*log (3*H) ≤ H/2 := by
    let U : ℝ := 8*(K:ℝ)^2
    have hU : 0 < U := by dsimp [U]; positivity
    have hlg₁ := log_le_self (div_nonneg (show 0 ≤ 3*H by linarith) hU.le)
    rw [log_div (by linarith) hU.ne'] at hlg₁
    have hlg₂ := log_le_self hU.le
    have hbound : log (3*H) ≤ 3*H/U + U := by linarith only [hlg₁,hlg₂]
    have hh := mul_le_mul_of_nonneg_left hbound (sq_nonneg (K:ℝ))
    have he : (K:ℝ)^2*(3*H/U+U) = 3*H/8 + 8*(K:ℝ)^4 := by
      dsimp [U]
      field_simp
    rw [he] at hh
    have hp : (K:ℝ)^4 ≤ (K:ℝ)^6 := pow_le_pow_right₀ (by linarith) (by decide)
    linarith only [hh,hp,hlarge]
  have hcol' : log (Nat.card (Mon σ r)) ≤ H/2 := by
    rw [Nat.card_eq_fintype_card]
    exact hcol.trans ((mul_le_mul_of_nonneg_left hlg hf₀).trans
      ((mul_le_mul_of_nonneg_right hf (log_nonneg (by linarith))).trans hsmall))
  have hrow := finiteStack_probe_row_log (K := K) hK hσ hL
  exact ⟨by linarith only [hcol',hrow,hlarge,hH₁], by linarith only [hcol',hH₁], hrow⟩

private theorem finiteTaylor_log_norm_bound {σ : Type} (m₀ : MvPolynomial σ ℤ)
    {F U : ℕ} (hF : 1 ≤ F) (hNorm : ‖m₀‖ ≤ (F:ℝ)^U) :
    0 ≤ (U:ℝ)*log (F:ℝ) ∧ ‖m₀‖ ≤ exp ((U:ℝ)*log (F:ℝ)) := by
  have hF' : (1:ℝ) ≤ F := by exact_mod_cast hF
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (log_nonneg hF'),?_⟩
  rw [Real.exp_nat_mul, Real.exp_log (zero_lt_one.trans_le hF')]
  exact hNorm

/-- Both shallow blocks obey the absolute entry budget at the target. -/
theorem finiteTaylor_target_entries {σ : Type} [Finite σ] {K C T J F U : ℕ}
    (hK : 4 ≤ K) (hC : C ≤ K) (hF : 1 ≤ F) (hFK : F ≤ K^2) (hU : U ≤ K)
    {H : ℝ} (hH : 8*(K:ℝ)^3 ≤ H) (z : σ → ℤ)
    (hz : ∀ j, |(z j:ℝ)|+1 ≤ 3*exp (H/K)) (m₀ : MvPolynomial σ ℤ)
    (hNorm : ‖m₀‖ ≤ (F:ℝ)^U) (L : Bool → ℕ)
    (hrow : ∀ a, (finiteProbeMultiplier m₀ T J a).totalDegree + L a ≤ T*(K*C+1)) :
    ∀ a i j, |(finiteProbeBlock L (finiteProbeMultiplier m₀ T J) z a (J/2) i j:ℝ)| ≤
      exp ((T:ℝ)*((C:ℝ)+1)*H) := by
  have hk : (4:ℝ) ≤ K := by exact_mod_cast hK
  have hk₀ : 0 < (K:ℝ) := by linarith
  have hH₀ : 0 ≤ H := (by positivity : 0 ≤ 8*(K:ℝ)^3).trans hH
  let V := H/(K:ℝ)+log 3
  have hv : 0 ≤ V := add_nonneg (div_nonneg hH₀ hk₀.le) (log_nonneg (by norm_num))
  have hze (j : σ) : |(z j:ℝ)|+1 ≤ exp V := by
    dsimp [V]
    rw [exp_add, exp_log (by norm_num : (0:ℝ)<3), mul_comm]
    exact hz j
  obtain ⟨hc,hc'⟩ := finiteTaylor_log_norm_bound m₀ hF hNorm
  have hF' : (F:ℝ) ≤ (K:ℝ)^2 := by exact_mod_cast hFK
  have hF₀ : 0 < (F:ℝ) := by exact_mod_cast (show 0 < F by omega)
  have hf : log (F:ℝ) ≤ 2*(K:ℝ) := by
    have h := log_le_log hF₀ hF'
    rw [log_pow,Nat.cast_ofNat] at h
    linarith only [h,log_le_self hk₀.le]
  have hU' : (U:ℝ) ≤ K := by exact_mod_cast hU
  have hcoef : (U:ℝ)*log (F:ℝ) ≤ 2*(K:ℝ)^2 := by
    have h := mul_le_mul hU' hf (log_nonneg (by exact_mod_cast hF)) hk₀.le
    nlinarith only [h]
  have hl : log 3 ≤ 2 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have hcoef' : ((K:ℝ)*C+1)*log 3 ≤ 2*((K:ℝ)^2+1) := by
    have hc' : (C:ℝ) ≤ K := by exact_mod_cast hC
    have h := mul_le_mul (show (K:ℝ)*C+1 ≤ (K:ℝ)^2+1 by
      nlinarith only [mul_le_mul_of_nonneg_left hc' hk₀.le]) hl
      (log_nonneg (by norm_num)) (by positivity)
    linarith only [h]
  have hmargin : 4*(K:ℝ)^2+2 ≤ H/2 := by
    have h := mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ K by linarith) (sq_nonneg (K:ℝ))
    nlinarith only [hH,h,hk,sq_nonneg ((K:ℝ)-4)]
  have hdiv : H/(K:ℝ) ≤ H/2 := div_le_div_of_nonneg_left hH₀ (by norm_num) (by linarith)
  have hbudget : (U:ℝ)*log (F:ℝ) + ((K:ℝ)*C+1)*V ≤ ((C:ℝ)+1)*H := by
    have he : ((K:ℝ)*C+1)*V = (C:ℝ)*H+H/K+((K:ℝ)*C+1)*log 3 := by
      dsimp [V]
      field_simp
    rw [he]
    nlinarith only [hcoef,hcoef',hmargin,hdiv]
  intro a i j
  have h := finiteProbe_entry_bound hv hze (finiteProbe_multiplier_height m₀ (T := T) (J := J) hc hc' a) i j
  apply h.trans (exp_le_exp.mpr ?_)
  have hrow' : (((finiteProbeMultiplier m₀ T J a).totalDegree + L a : ℕ):ℝ) ≤
      (T:ℝ)*((K:ℝ)*C+1) := by exact_mod_cast hrow a
  have hr := mul_le_mul_of_nonneg_right hrow' hv
  nlinarith only [hr, mul_le_mul_of_nonneg_left hbudget (Nat.cast_nonneg (α := ℝ) T)]

/-- The deep entries and the translated helper difference satisfy the
same budget used in the finite obstruction. -/
theorem finiteTaylor_helper_entries {σ : Type} [Fintype σ] [Nonempty σ]
    {K C T J b F U X ℓ : ℕ} {H : ℝ} (hK : 4 ≤ K) (hT : 1 ≤ T)
    (hF : 1 ≤ F) (hFK : F ≤ K^2) (hUK : U ≤ K) (hCK : C ≤ K)
    (hσ : Fintype.card σ ≤ K^2) (hσT : Fintype.card σ ≤ T) (hJT : J ≤ T) (hb : b ≤ T)
    (hKX : K ≤ X) (hℓ : 2 ≤ ℓ) (hH : 0 ≤ H)
    (hprime : 1 ≤ log (ℓ:ℝ)) (upper : log (ℓ:ℝ) ≤ exp (-399*(X:ℝ))*H)
    (z : σ → ℤ) (hz : ∀ j, |z j| ≤ (ℓ:ℤ)^(K^4))
    (m₀ : MvPolynomial σ ℤ) (hNorm : ‖m₀‖ ≤ (F:ℝ)^U) (L : Bool → ℕ)
    (hrow : ∀ a, (finiteProbeMultiplier m₀ T J a).totalDegree + L a ≤ T*(K*C+1)) :
    let c := (T:ℝ)*U*log (F:ℝ) + (T:ℝ)*(K*C+1)*(K^4+1)*log (ℓ:ℝ)
    (∀ a i j, |(finiteProbeBlock L (finiteProbeMultiplier m₀ T J) z a J i j:ℝ)| ≤ exp c) ∧
      log 2+log (Fintype.card (Mon σ J))+c+b*log (ℓ:ℝ) ≤ exp (-150*(X:ℝ))*((T:ℝ)*H) := by
  intro c
  obtain ⟨hcoef,hcoef'⟩ := finiteTaylor_log_norm_bound m₀ hF hNorm
  let V := ((K:ℝ)^4+1)*log (ℓ:ℝ)
  have hv : 0 ≤ V := mul_nonneg (by positivity) (by linarith)
  have hℓ' : (2:ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hp : 1 ≤ (ℓ:ℝ)^(K^4) := one_le_pow₀ (by linarith)
  have hze (j : σ) : |(z j:ℝ)|+1 ≤ exp V := by
    have h : |(z j:ℝ)| ≤ (ℓ:ℝ)^(K^4) := by exact_mod_cast hz j
    have hh := mul_le_mul_of_nonneg_right hℓ' (show 0 ≤ (ℓ:ℝ)^(K^4) by positivity)
    have he : exp V = (ℓ:ℝ)^(K^4)*(ℓ:ℝ) := by
      dsimp [V]
      rw [add_mul, exp_add, one_mul, exp_log (by linarith)]
      rw [← Nat.cast_pow, exp_nat_mul, exp_log (by linarith)]
    rw [he,mul_comm]
    linarith only [h,hh,hp]
  refine ⟨fun a i j => ?_,?_⟩
  · apply (finiteProbe_entry_bound hv hze (finiteProbe_multiplier_height m₀ hcoef hcoef' a) i j).trans
    apply exp_le_exp.mpr
    have hrow' : (((finiteProbeMultiplier m₀ T J a).totalDegree + L a : ℕ):ℝ) ≤
        (T:ℝ)*((K:ℝ)*C+1) := by exact_mod_cast hrow a
    have hr := mul_le_mul_of_nonneg_right hrow' hv
    dsimp [c,V] at *
    linarith only [hr]
  · let f := Fintype.card σ
    have hft : (f:ℝ) ≤ T := by change (Fintype.card σ:ℝ) ≤ T; exact_mod_cast hσT
    have hjt : (J:ℝ) ≤ T := by exact_mod_cast hJT
    have hf₁ : 1 ≤ f := Fintype.card_pos
    have hJlog : log ((f:ℝ)+J) ≤ 2*T := (log_le_self (by positivity)).trans (by linarith only [hft,hjt])
    have hcol : log (Fintype.card (Mon σ J)) ≤ (f:ℝ)*log ((f:ℝ)+J) := by
      have hc := (Mon.card_le σ J).trans (Nat.pow_le_pow_left (show J+1 ≤ f+J by omega) _)
      have hp' : 0 < (Fintype.card (Mon σ J):ℝ) :=
        Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨0,by simp⟩⟩)
      have hc' : (Fintype.card (Mon σ J):ℝ) ≤ ((f:ℝ)+J)^f := by exact_mod_cast hc
      simpa only [log_pow] using log_le_log hp' hc'
    have he := finiteProbe_helper_entry_at_cutoff hK hT hσ hUK hFK hCK hJlog hb hprime
      hKX (show 0 < ℓ by omega) hH upper
    dsimp [c] at *
    linarith only [hcol,he]

#print axioms finiteTaylor_row_bounds
#print axioms finiteTaylor_dimension_logs
#print axioms finiteTaylor_target_entries
#print axioms finiteTaylor_helper_entries

end RadicalMultiplicity
