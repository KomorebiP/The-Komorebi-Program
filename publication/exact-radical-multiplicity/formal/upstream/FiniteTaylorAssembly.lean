import FiniteTaylorLabel
import FiniteTaylorMatrix
import FiniteAdditionProbe

/-! Apply the finite obstruction to bounded labels and the auxiliary product. -/

namespace RadicalMultiplicity

open MvPolynomial Filter
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.ABC.Split (P)
open OAI.NumberTheory.Transcendence.PolyAction (Mon)
open scoped BigOperators OAI.NumberTheory.Transcendence.MvPolynomialNorm

set_option autoImplicit false

theorem finiteTaylor_cutoff_comparisons {Z : ℕ} (hZ : 10^6 ≤ Z) :
    let B : ℕ := 2^(Z^6)
    let K : ℕ := 2^(2*B^4)
    let C : ℕ := Z^20
    1000 ≤ K ∧ C ≤ K ∧ 40000*C^2 ≤ K^2 := by
  intro B K C
  let R : ℕ := 2^(Z^5)
  obtain ⟨hr,hrZ,_,_,_,_,_,_,_,_,_,hRK⟩ := finiteWitt_exact_threshold_margins (show 1000 < Z by omega)
  have hr' : 1000 ≤ R := hr
  have hrK : R ≤ K := by
    have hrk : (R:ℝ) ≤ K := by
      have h := le_self_pow₀ (n := 10) (show (1:ℝ) ≤ R by exact_mod_cast (show 1 ≤ R by omega)) (by decide)
      have h₀ : 0 ≤ (R:ℝ)^10 := by positivity
      change 4*(R:ℝ)^10 ≤ (K:ℝ) at hRK
      linarith only [h,h₀,hRK]
    exact_mod_cast hrk
  have hzpow {i j : ℕ} (h : i ≤ j) : Z^i ≤ Z^j :=
    Nat.pow_le_pow_right (show 0 < Z by omega) h
  refine ⟨hr'.trans hrK, (hzpow (by decide : 20 ≤ 64)).trans (hrZ.trans hrK), ?_⟩
  calc
    _ ≤ Z^41 := by
      change 40000*(Z^20)^2 ≤ _
      rw [← pow_mul, show (20:ℕ)*2 = 40 from rfl, pow_succ' Z 40]
      exact Nat.mul_le_mul_right _ (by omega)
    _ ≤ K := (hzpow (by decide : 41 ≤ 64)).trans (hrZ.trans hrK)
    _ ≤ K^2 := le_self_pow₀ (by omega) (by decide)

set_option maxHeartbeats 3600000 in
/-- The bounded target and helper labels, together with the degree,
norm, and target value of the auxiliary product, supply the
concrete Taylor inputs at the finite cutoff. -/
theorem finiteTaylor_exclude_of_label_bounds {σ I : Type}
    [Fintype σ] [Nonempty σ] [DecidableEq σ] [Fintype I] [Nonempty I]
    {Z s : ℕ} [NeZero s] (hZ : 10^6 ≤ Z) (hs : 10^6 ≤ s) (hsZ : s ≤ Z)
    {H D₀ : ℝ} (hD : 1 ≤ D₀)
    (z : Option I → σ → ℤ) (m₀ : MvPolynomial σ ℤ) (ℓ : I → ℕ)
    {F U : ℕ} (hF : 1 ≤ F) :
    let R : ℕ := 2^(Z^5)
    let B : ℕ := 2^(Z^6)
    let k : ℕ := 2^(2*B^4)
    let X := k^6*B
    let C : ℕ := Z^20
    let Hₒ := ((C:ℝ)+1)*H
    let T := ⌈Hₒ⌉₊
    let ρ : ℝ := (10000*(C:ℝ))⁻¹
    let J := ⌊ρ*(T:ℝ)⌋₊
    let rate (u : Bool) := if u then (k:ℝ)*C else (k:ℝ)*(D₀-1/2)
    let L := finiteProbeDegree m₀ T J rate
    let h := finiteProbeMultiplier m₀ T J
    (2:ℝ)^(X^2) < Hₒ → 8*(k:ℝ)^3 ≤ H → 2000*((k:ℝ)*C+1) ≤ H → D₀ ≤ C →
    Fintype.card σ ≤ k^2 → F ≤ k^2 → U ≤ k →
    m₀.totalDegree ≤ k*C → ‖m₀‖ ≤ (F:ℝ)^U → D₀*H ≤ Real.log |(eval (z none) m₀:ℝ)| →
    (∀ j, |(z none j:ℝ)|+1 ≤ 3*Real.exp (H/k)) →
    Function.Injective ℓ → Real.exp (900*(X:ℝ)) ≤ Fintype.card I →
    (Fintype.card (Option I):ℝ) ≤ Real.exp (999*(X:ℝ)) →
    (∀ i, (ℓ i).Prime ∧ Real.exp (-400*(X:ℝ))*Hₒ ≤ Real.log (ℓ i) ∧
      Real.log (ℓ i) ≤ Real.exp (-399*(X:ℝ))*Hₒ) →
    (∀ i j, |z (some i) j| ≤ ((ℓ i):ℤ)^(k^4)) →
    (∀ i j, (ℓ i:ℤ)^s ∣ z none j-z (some i) j) →
    ∃ M : I → Matrix (Mon σ J) (Mon σ (J/2)) ℤ,
      ¬ ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime),
        HasCert (fun i j => (z i j : W p s (ZMod p)))
          (fun i a => (finiteProbeShallowMatrix z L h M i a).map Int.cast)
          false none ((((C:ℝ)+4)*T)*P p s) (ρ*T*P p s) := by
  intro R B k X C Hₒ T ρ J rate L h hHeight hH₁ hH₂ hDC hσ hFK hUK hm hnorm hW htarget
    hinj hcount hcount' hprime hslot hcong
  have hZ₀ : 1000 < Z := by omega
  obtain ⟨hk₁,hCK,hCK'⟩ := finiteTaylor_cutoff_comparisons hZ
  change 1000 ≤ k at hk₁
  change C ≤ k at hCK
  change 40000*C^2 ≤ k^2 at hCK'
  obtain ⟨_,_,_,_,_,hnX,hkX,hX,_,_,_,_⟩ := finiteWitt_exact_threshold_margins hZ₀
  change k^6 ≤ X at hnX
  change k ≤ X at hkX
  change 20000 ≤ X at hX
  have hc : 1 ≤ C := by
    change 1 ≤ Z^20
    exact Nat.pow_pos (by omega)
  have hc' : (1:ℝ) ≤ C := by exact_mod_cast hc
  have hH₀ : 0 ≤ H := (by positivity : 0 ≤ 8*(k:ℝ)^3).trans hH₁
  have hHH : H ≤ Hₒ := le_mul_of_one_le_left hH₀ (by linarith only [hc'])
  have hFloor := finiteWitt_height_room hX hHeight
  have hx : (20000:ℝ) ≤ X := by exact_mod_cast hX
  have hHeight' : 2*(X:ℝ) ≤ Hₒ := by
    have hx₀ : 0 ≤ (X:ℝ) := by positivity
    linarith only [hFloor,Real.add_one_le_exp (10000*(X:ℝ)),hx₀]
  have hHo₁ : 1 ≤ Hₒ := (by linarith only [hx] : 1 ≤ 2*(X:ℝ)).trans hHeight'
  have hHT : Hₒ ≤ (T:ℝ) := Nat.le_ceil _
  have hT : 2 ≤ T := by
    have h : (2:ℝ) ≤ T := by linarith only [hx,hHeight',hHT]
    exact_mod_cast h
  have hHo₀ : 0 ≤ Hₒ := zero_le_one.trans hHo₁
  have hT' : (T:ℝ) ≤ 2*Hₒ := (Nat.ceil_lt_add_one hHo₀).le.trans (by linarith only [hHo₁])
  have hσT : Fintype.card σ ≤ T := by
    have hσX := hσ.trans ((pow_le_pow_right₀ (by omega : 1 ≤ k) (by decide : 2 ≤ 6)).trans hnX)
    have hb : (X:ℝ) ≤ T := by linarith only [hHeight',hHT,Nat.cast_nonneg (α := ℝ) X]
    exact hσX.trans (by exact_mod_cast hb)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  obtain ⟨hJT,hrow,hAspect⟩ := finiteTaylor_row_bounds m₀ (show 4 ≤ k by omega) hT hc hD hDC hCK' hm
  change J+1 ≤ T at hJT
  change ∀ a, J ≤ L a ∧ (h a).totalDegree + L a ≤ T*(k*C+1) at hrow
  change ∀ a, L a+1 ≤ k^3*(J/2+1) at hAspect
  obtain ⟨hRows,hCols,hAsp⟩ := finiteTaylor_dimension_logs (show 4 ≤ k by omega) hX hnX hHeight
    hT' hσ (show J/2 ≤ T by omega) L hAspect
  obtain ⟨A,hmom,htA,hhA⟩ := finiteTaylor_channels Z hZ₀ H Hₒ z hσ
    ((mul_le_mul_of_nonneg_right (by norm_num : (3:ℝ) ≤ 8) (by positivity)).trans hH₁)
    hHH hHeight (fun j => by linarith only [htarget j]) (fun i j =>
      finiteHelper_label_height (hprime i).1.two_le hkX hHo₀ (hprime i).2.2 (z (some i)) (hslot i) j)
  have hRad := finiteProbe_cutoff_radius (show 20 ≤ k by omega) hnX
    (show 0 < (C:ℝ) by positivity) (Nat.cast_le.mpr hCK)
  rw [show (10:ℝ)^4 = 10000 by norm_num] at hRad
  have hρX : 1/(X:ℝ) ≤ ρ := by simpa only [one_div] using hRad
  have hDepth := finiteProbe_depth_at_cutoff (ρ := ρ) hX hHeight hHT hρX
  let b := ⌊Real.exp (-10*(X:ℝ))*T⌋₊
  change J/2+b ≤ J at hDepth
  have hbT : b ≤ T := by omega
  have hprime₁ (i : I) : 1 ≤ Real.log (ℓ i : ℝ) := by
    have he : Real.exp (-400*(X:ℝ))*Real.exp (10000*(X:ℝ)) ≤ Real.log (ℓ i : ℝ) :=
      (mul_le_mul_of_nonneg_left hFloor.le (Real.exp_nonneg _)).trans (hprime i).2.1
    rw [← Real.exp_add, show -400*(X:ℝ)+10000*(X:ℝ)=9600*(X:ℝ) by ring] at he
    exact (Real.one_le_exp (by positivity)).trans he
  let entry (i : I) := (T:ℝ)*U*Real.log (F:ℝ) +
    (T:ℝ)*(k*C+1)*(k^4+1)*Real.log (ℓ i:ℝ)
  have hhelp (i : I) := finiteTaylor_helper_entries (show 4 ≤ k by omega) (show 1 ≤ T by omega)
    hF hFK hUK hCK hσ hσT (show J ≤ T by omega) hbT hkX (hprime i).1.two_le
    hHo₀ (hprime₁ i) (hprime i).2.2 (z (some i)) (hslot i) m₀ hnorm L (fun a => (hrow a).2)
  have htarget' := finiteTaylor_target_entries (show 4 ≤ k by omega) hCK hF hFK hUK hH₁
    (z none) htarget m₀ hnorm L (fun a => (hrow a).2)
  have hgain := finiteAddition_shallow_target_gain hc' (by exact_mod_cast hk₁) hD hDC hH₂
    (z none) m₀ htarget hW
  obtain ⟨hγ,hγ₁,hW₁,hW₀,hCγ,hWR,hκ,hγR,hρR,haR,haZ,hRR,hBR,hRX,hmR,hProd,hGap,hCut⟩ :=
    finiteTaylor_parameter_choices hZ hs hsZ
  have hmask : 4*(s:ℝ)^3*R ≤ Hₒ := hmR.trans
    ((mul_le_mul_of_nonneg_left hRX (by norm_num : (0:ℝ) ≤ 2)).trans hHeight')
  have hAsp' : Real.log (Nat.card (FiniteProbeRow σ L))-Real.log (Nat.card (Mon σ (J/2))) ≤
      ((k^6:ℕ):ℝ) * (2*(Z:ℝ)^3*(R:ℝ))^4 := by
    rw [Nat.cast_pow]
    change (R:ℝ) ≤ 2*(Z:ℝ)^3*(R:ℝ) at hRR
    have hR₁ : (1:ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R from Nat.pow_pos (by decide))
    exact hAsp.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (hR₁.trans hRR)))
  have hcEq : (C:ℝ) = (Z:ℝ)^20 := by exact_mod_cast (rfl : C = Z^20)
  have res := finiteTaylor_exclude_cutoff (Z := Z) (s := s) (H := Hₒ) (D₀ := D₀)
    hZ₀ hs hsZ hcEq hγ hγ₁ hW₁ hW₀ z m₀ ℓ hHeight
    (by simpa only [hcEq] using hCγ) hWR (by simpa only [hcEq] using hκ) hγR
    (by simpa only [hcEq] using hρR)
    (by simpa only [hcEq] using haR) (by simpa only [hcEq] using haZ)
    hRR hBR hRX hmR hmask (by simpa only [hcEq] using hProd)
    (by simpa only [hcEq] using hGap) (by simpa only [hcEq] using hCut)
    hcount' hRows hCols hAsp'
    A hmom entry hinj hcount hprime htA hhA hcong hDepth
    (fun i => (hhelp i).1) (fun i => (hhelp i).2)
    (by simpa only [mul_assoc] using htarget') hgain
  exact res

#print axioms finiteTaylor_exclude_of_label_bounds

end RadicalMultiplicity
