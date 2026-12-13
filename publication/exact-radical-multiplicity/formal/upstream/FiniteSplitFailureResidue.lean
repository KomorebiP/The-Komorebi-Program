import FiniteSplitDigitEncoding
import FiniteSplitIntegerTarget
import FiniteSplitSaving

/-! Eventual residue equations on the actual scaled high failures. -/

namespace RadicalMultiplicity

open MvPolynomial SplitPoint
open OAI.NumberTheory.ABC.Zero (jump)
open scoped BigOperators Classical

set_option autoImplicit false

set_option maxHeartbeats 3500000 in
/-- One fixed family of residue polynomials serves all sufficiently high
failures in a chosen chart and all integer pair scales within the digit scale. -/
theorem finiteSplit_residues_of_high_failures {r d w M N s : ℕ}
    [NeZero r] [NeZero d] [NeZero N] [NeZero s]
    (hd : 3 ≤ d) (hw : 16 ≤ w) (hM : 1 ≤ M)
    (hs : s = splitWittLength (splitMarkingScale r d w M))
    (B : SplitMarking d M) (chart : Fin r → Fin d)
    (pattern : Fin N ≃ SplitContactPattern r d (splitContactBudget r d w)) :
    let v := splitMarkingScale r d w M
    let A := splitAuxiliaryDegree v s
    let Z := splitParameterCap r d M s A (splitPatternBudget r d w)
    let B₀ : ℕ := 2^(Z^6)
    let K : ℕ := 2^(2*B₀^4)
    let X := K^6*B₀
    let D := jump^[(2*r)*(s-1)] ((2*r+1)*A)
    ∃ f : ∀ p : FiniteResiduePrime D, MvPolynomial (Fin r⊕Fin r) (FiniteResidueField p),
      (∀ p, f p ≠ 0) ∧ (∀ p, (f p).totalDegree ≤ D) ∧
      ∀ (t : Fin r → SplitPoint B) (q : Fin r → ℕ),
        (2:ℝ)^(X^2) < jointHeight t →
        logRadical t < ((d:ℝ)-2-1/(w:ℝ))*jointHeight t →
        (∀ i, chart i = (t i).minimal) → (∀ i, 0 < q i) → (∀ i, q i ≤ K) →
        ∃ n, ∀ p : FiniteResiduePrime D, n ≤ p.val →
          eval (fun i => (scaledChart hM t chart q i : FiniteResidueField p)) (f p) = 0 := by
  intro v A Z B₀ K X D
  have hr : 1 ≤ r := Nat.pos_of_ne_zero (NeZero.ne r)
  let E := splitContactBudget r d w
  let ε : ℝ := 1/splitMarginDenominator d w
  let C : ℕ := Z^20
  let F := K*Z^8
  have hE : 0 < E := split_contactBudget_pos (by omega : 1 ≤ w)
  let e (i : Fin N) (j : Fin r) := ((pattern i).val j).2.val
  let i₀ (i : Fin N) := (pattern i).property.choose
  let matrix (i : Fin N) (j : Fin r) := B.chartRows hM (chart j) ((pattern i).val j).1
  have he (i j) : e i j ≤ 2*E := ((pattern i).val j).2.isLt.le
  have he₀ (i) : 0 < e i (i₀ i) := (pattern i).property.choose_spec
  have hdet (i j) : matrix i j false false*matrix i j true true-
      matrix i j false true*matrix i j true false = 1 := B.chartRows_det hM _ _
  have hcoeff (i j) : |matrix i j false false|+|matrix i j false true| ≤ 4*(M:ℤ)^2 := by
    linarith only [B.chartRows_bound hM (chart j) ((pattern i).val j).1 false false,
      B.chartRows_bound hM (chart j) ((pattern i).val j).1 false true]
  have hnEq : N = Fintype.card (SplitContactPattern r d E) := by
    simpa only [Fintype.card_fin] using Fintype.card_congr pattern
  have hN : N ≤ splitPatternBudget r d w := hnEq.trans_le (splitContactPattern_card r d E)
  obtain ⟨f,hf,hdeg,step⟩ := finiteSplit_residue_of_sized_target hd hw hs hN i₀ e he he₀ matrix hdet hcoeff
  refine ⟨f,hf,hdeg,?_⟩
  intro t q hHhigh hfail hchart hq hqK
  have calib := splitCutoff_calibration (M := M) hr hd hw
  have Hcal : 10^6 ≤ s ∧ 10^6 ≤ Z ∧ s ≤ Z ∧ A ≤ Z ∧ splitPatternBudget r d w ≤ Z ∧
      r ≤ Z ∧ d ≤ Z ∧ M ≤ Z ∧ w ≤ Z ∧ 2*r+1 ≤ Z ∧ 2*E+1 ≤ Z ∧
      splitMarginDenominator d w ≤ A := by
    rw [show Z = splitParameterCap r d M s A (splitPatternBudget r d w) from rfl,
      show A = splitAuxiliaryDegree v s from rfl,hs]
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂,_,_,_⟩ := calib
    exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁,h₁₂⟩
  obtain ⟨hs₆,hZ,hsZ,hAZ,hNZ,hrZ,hdZ,hMZ,hwZ,hmZ,hEZ,hA⟩ := Hcal
  have hN' : N ≤ Z := hN.trans hNZ
  obtain ⟨hK,hCK,_⟩ := finiteTaylor_cutoff_comparisons hZ
  change 1000 ≤ K at hK
  change C ≤ K at hCK
  have hZK : Z ≤ K := (Nat.le_pow (by decide : 0 < 20)).trans hCK
  have hkX : K^6 ≤ X := (finiteWitt_exact_threshold_margins (show 1000 < Z by omega)).2.2.2.2.2.1
  have hx : 20000 ≤ X := (finiteWitt_exact_threshold_margins (show 1000 < Z by omega)).2.2.2.2.2.2.2.1
  let H := jointHeight t
  have hH : 0 < H := (by positivity : (0:ℝ) < 2^(X^2)).trans hHhigh
  have hH₁ : 10000*(X:ℝ) ≤ H := by
    have hl := finiteWitt_height_room hx hHhigh
    linarith only [hl,Real.add_one_le_exp (10000*(X:ℝ))]
  have hKX (j : ℕ) (hj : j ≤ 6) : (K:ℝ)^j ≤ X := by
    exact_mod_cast ((Nat.pow_le_pow_right (by omega : 0 < K) hj).trans hkX)
  have hHₒ : H ≤ ((C:ℝ)+1)*H := le_mul_of_one_le_left hH.le
    (by linarith only [Nat.cast_nonneg (α := ℝ) C])
  have hlarge₁ : 8*(K:ℝ)^3 ≤ H := by
    linarith only [hH₁,hKX 3 (by decide),Nat.cast_nonneg (α := ℝ) X]
  have hlarge₂ : 2000*((K:ℝ)*C+1) ≤ H := by
    have hC' : (C:ℝ) ≤ K := by exact_mod_cast hCK
    have hx' : (20000:ℝ) ≤ X := by exact_mod_cast hx
    nlinarith only [hH₁,hKX 2 (by decide),hx',
      mul_le_mul_of_nonneg_left hC' (Nat.cast_nonneg (α := ℝ) K)]
  have herr := split_scaleError_at_cutoff hrZ hdZ hMZ hM hwZ (by omega) hZK
    (by omega) hkX t q hq hqK hH₁
  let g₀ := contactDivisor hE t
  let b₀ (j : SplitContactPattern r d E) := contactOrder A ε (∑ i, (j.val i).2.val)
  let g (i : Fin N) := g₀ (pattern i)
  let b (i : Fin N) := b₀ (pattern i)
  let W := ∏ i, g i^b i
  let W₀ := ∏ j, g₀ j^b₀ j
  let D₀ := Real.log (W:ℝ)/H
  let Wx := scaledHeight hM t chart q
  have hW₀ : W = W₀ := Fintype.prod_equiv pattern _ _ (fun _ => rfl)
  have hsum : (∑ i, b i) = ∑ j, b₀ j := Fintype.sum_equiv pattern _ _ (fun _ => rfl)
  have hchartEq : chart = fun i => (t i).minimal := funext hchart
  have hsaving : Wx ≤ 3*H ∧ contactMass t ≤ (d+1:ℝ)*H ∧ A ≤ D₀ ∧
      D₀ ≤ (d+1:ℝ)*A ∧ (1+ε)*A*(Wx/H)+A/(2*(w:ℝ)) ≤ D₀ := by
    rw [show Wx = scaledHeight hM t (fun i => (t i).minimal) q from congrArg
      (fun c => scaledHeight hM t c q) hchartEq, show D₀ = Real.log (W₀:ℝ)/H by rw [← hW₀]]
    exact split_scaled_saving hd hw hM hA t q hq hH herr hfail
  obtain ⟨hWx,hmass,hD₁,hD₂,hsave⟩ := hsaving
  have hW : Real.log (W:ℝ) = D₀*H := (div_mul_cancel₀ _ hH.ne').symm
  have hW' : Real.log (W₀:ℝ) ≤ ((d:ℝ)+1)*A*H := by
    rw [← hW₀,hW]
    exact mul_le_mul_of_nonneg_right hD₂ hH.le
  have hε : 0 ≤ ε := by dsimp only [ε]; positivity
  have hA₀ : 1 ≤ A := (show 0 < splitMarginDenominator d w by unfold splitMarginDenominator; positivity).trans_le hA
  have hD : (1:ℝ) ≤ D₀ := (Nat.one_le_cast.mpr hA₀).trans hD₁
  have hDC : D₀+1 ≤ (C:ℝ) := by
    have hz : (2:ℝ) ≤ Z := by exact_mod_cast (show 2 ≤ Z by omega)
    have hAz : (A:ℝ) ≤ Z := by exact_mod_cast hAZ
    have hdz : (d:ℝ) ≤ Z := by exact_mod_cast hdZ
    have ht : ((d:ℝ)+1)*A ≤ ((Z:ℝ)+1)*Z := by gcongr
    have hC' : (Z:ℝ)^3 ≤ C := by
      exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < Z) (by decide : 3 ≤ 20)
    nlinarith only [ht,hD₂,hC',mul_nonneg (sub_nonneg.mpr hz) (sq_nonneg (Z:ℝ)),hz,
      mul_nonneg (sub_nonneg.mpr hz) (show 0 ≤ (Z:ℝ)+1 by positivity)]
  have hsmall : r*(2*E) ≤ Z := by
    obtain ⟨hv,hm,_,_,hEv,_⟩ := splitScale_input_bounds (l := Nat.clog 2 (2*M)) hr hd hw
    change 32 ≤ v at hv
    change 10*(2*r) ≤ v at hm
    change 2*E+1 ≤ v at hEv
    have hvs : (2:ℕ)^v ≤ s := by
      rw [hs,splitMarkingScale,splitWittLength]
      exact Nat.pow_le_pow_right (by decide)
        ((Nat.le_pow (by decide : 0 < 2)).trans Nat.lt_two_pow_self.le)
    calc
      _ ≤ v^2 := by rw [pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
      _ ≤ v^4 := Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ _ := ((split_pow_four_le hv).trans hvs).trans hsZ
  have hbs : (∑ i, b i) ≤ Z^3 :=
    hsum.trans_le (split_order_budget hε hAZ (hnEq ▸ hN') hsmall)
  have hUK : (∑ i, b i) ≤ K := hbs.trans
    ((Nat.pow_le_pow_right (by omega) (by decide : 3 ≤ 20)).trans hCK)
  have hg (i) : 0 < g i := contactDivisor_pos hE t (pattern i)
  have hlogG : Real.log ((∏ i, g i : ℕ):ℝ) ≤ contactMass t := by
    rw [Fintype.prod_equiv pattern g g₀ (fun _ => rfl)]
    exact split_log_divisors hE t
  have hGₒ : Real.log ((∏ i, g i : ℕ):ℝ) ≤ 4*((C:ℝ)+1)*H := by
    have hdz : (d:ℝ)+1 ≤ (C:ℝ)+1 := by
      exact_mod_cast Nat.add_le_add_right (hdZ.trans (Nat.le_pow (by decide : 0 < 20))) 1
    calc
      _ ≤ ((d:ℝ)+1)*H := hlogG.trans hmass
      _ ≤ ((C:ℝ)+1)*H := mul_le_mul_of_nonneg_right hdz hH.le
      _ ≤ _ := by nlinarith only [hHₒ,hH.le]
  let x := scaledChart hM t chart q
  obtain ⟨y₀,h₀,hq₀,hy₀,hb₀,hh₀⟩ := split_integer_target (A := A) (ε := ε) hE hM t chart q
  let y (ij : Fin N × Fin r) := y₀ (pattern ij.1) ij.2
  let h (i : Fin N) := h₀ (pattern i)
  have hquot (i j) : finitePairValue (matrix i) x (.inl j) = (g i:ℤ)^e i j*y (i,j) := hq₀ (pattern i) j
  have hbez : ∑ i, h i*∏ j ∈ Finset.univ.erase i, (g j:ℤ)^b j = 1 := by
    refine (Fintype.sum_equiv pattern _ _ fun i => ?_).trans hb₀
    change h₀ (pattern i)*_ = h₀ (pattern i)*_
    apply congrArg (h₀ (pattern i) * ·)
    exact Finset.prod_equiv pattern (fun j => by simp [pattern.injective.eq_iff]) (fun _ _ => rfl)
  have hparts : Fintype.card (FiniteHelperPart (Fin N × Fin r) (Fin r ⊕ Fin r) N) ≤ Z^2 := by
    simp only [FiniteHelperPart,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    have h₁ := Nat.mul_le_mul hN' (show r+2 ≤ Z-1 by omega)
    have h₂ : 2*r ≤ Z := by omega
    have h₃ := Nat.le_mul_of_pos_right Z (show 0 < Z by omega)
    rw [Nat.mul_sub, Nat.mul_one] at h₁
    rw [pow_two]
    have eq : N + (N*r+N) = N*(r+2) := by ring
    rw [eq]
    omega
  have hZr : (1000:ℝ) ≤ Z := by exact_mod_cast (show 1000 ≤ Z by omega)
  have hHr : (1:ℝ) ≤ H := by
    have hx' : (20000:ℝ) ≤ X := by exact_mod_cast hx
    linarith only [hH₁,hx']
  have hHcoord (i : Fin r) : (t i).height ≤ H :=
    Finset.single_le_sum (f := fun j => (t j).height)
      (fun j _ => Real.log_nonneg (Nat.one_le_cast.mpr (t j).heightMax_pos)) (Finset.mem_univ i)
  have hpoly : (6:ℝ)*(Z:ℝ)^2 ≤ (Z:ℝ)^4 := by
    have hZ2 : (6:ℝ) ≤ (Z:ℝ)^2 := (by norm_num : (6:ℝ) ≤ 1000^2).trans
      (pow_le_pow_left₀ (by norm_num) hZr 2)
    calc
      _ ≤ (Z:ℝ)^2*(Z:ℝ)^2 := mul_le_mul_of_nonneg_right hZ2 (by positivity)
      _ = _ := by ring
  have hsize : ∀ i, digitLogSize (finiteHelperValues g x y h i) ≤ (Z:ℝ)^4*H := by
    intro i
    have hh : (0:ℝ) ≤ H := hH.le
    have hsmall : 3*H ≤ (Z:ℝ)^4*H := mul_le_mul_of_nonneg_right
      (by nlinarith only [hpoly,one_le_pow₀ (show (1:ℝ) ≤ Z by linarith only [hZr]) (n := 2)]) hh
    rcases i with j | (i | (⟨i,j⟩ | i))
    · exact (Finset.single_le_sum (f := fun k => digitLogSize (x k))
        (fun k _ => digitLogSize_nonneg _) (Finset.mem_univ j)).trans (hWx.trans hsmall)
    · change digitLogSize (g i:ℤ) ≤ _
      rw [digitLogSize_of_positive_nat (hg i)]
      have hl := hlogG
      rw [log_nat_product _ _ (fun k _ => hg k)] at hl
      calc
        _ ≤ ∑ k, Real.log (g k) := Finset.single_le_sum
          (fun k _ => Real.log_nonneg (Nat.one_le_cast.mpr (hg k))) (Finset.mem_univ i)
        _ ≤ _ := hl
        _ ≤ ((d:ℝ)+1)*H := hmass
        _ ≤ _ := by
          have hdz : (d:ℝ) ≤ Z := by exact_mod_cast hdZ
          apply mul_le_mul_of_nonneg_right _ hh
          nlinarith only [hpoly,hdz,hZr,mul_nonneg (show 0 ≤ (Z:ℝ)-1 by linarith only [hZr])
            (Nat.cast_nonneg (α := ℝ) Z)]
    · let k := ((pattern i).val j).1
      let n := q j*(2*M*(t j).heightMax)
      have hj₀ : 0 < q j := hq j
      have hh₀' : 0 < (t j).heightMax := (t j).heightMax_pos
      have hn : 0 < n := by dsimp only [n]; positivity
      have hyb : |(y (i,j):ℝ)| ≤ (n:ℝ) := by
        have hi : |(q j:ℤ)*((t j).value k)| ≤ (n:ℤ) := by
          rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (q j:ℤ))]
          push_cast [n]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have h : ((t j).value k).natAbs ≤ 2*M*(t j).heightMax := chartValue_bound hM (t j) k false
          simpa only [← Int.abs_eq_natAbs,Nat.cast_mul,Nat.cast_ofNat] using Int.ofNat_le.mpr h
        exact_mod_cast (hy₀ (pattern i) j).trans hi
      apply (digitLogSize_le_of_abs_le (Nat.one_le_cast.mpr hn) hyb).trans
      have hql := Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr (hq j) : (0:ℝ) < q j)
      have hM' : (0:ℝ) < M := by exact_mod_cast hM
      have hh₀'' : (0:ℝ) < (t j).heightMax := Nat.cast_pos.mpr hh₀'
      have hMZ' : (M:ℝ) ≤ K := by exact_mod_cast hMZ.trans hZK
      have hqk : (q j:ℝ) ≤ K := by exact_mod_cast hqK j
      have hLogM := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2*M by positivity)
      have hkR : (K:ℝ) ≤ X := by simpa using hKX 1 (by decide)
      have hn' : Real.log (n:ℝ) ≤ 3*H := by
        dsimp only [n]
        push_cast
        rw [Real.log_mul (Nat.cast_ne_zero.mpr (hq j).ne') (by positivity),
          Real.log_mul (by positivity : 2*(M:ℝ) ≠ 0)
            (Nat.cast_ne_zero.mpr (t j).heightMax_pos.ne')]
        change _ + (_ + (t j).height) ≤ _
        linarith only [hql,hLogM,hMZ',hqk,hHcoord j,hH₁,hkR,
          Nat.cast_nonneg (α := ℝ) X]
      exact hn'.trans hsmall
    · change digitLogSize (h i) ≤ _
      have hWpos : 0 < W₀ := Finset.prod_pos fun j _ => pow_pos (contactDivisor_pos hE t j) _
      have hWone : (1:ℝ) ≤ W₀ := Nat.one_le_cast.mpr hWpos
      have hWW : (W₀:ℝ) ≤ (W₀:ℝ)^2 := le_self_pow₀ hWone (by decide)
      have hWW₁ : (1:ℝ) ≤ (W₀:ℝ)^2 := hWone.trans hWW
      have hN'' : (N:ℝ) ≤ Z := by exact_mod_cast hN'
      have hh' : |(h i:ℝ)| ≤ W₀+1+(N:ℝ)*((W₀:ℝ)*(W₀:ℝ)) := by
        have hv : |h i| ≤ (W₀:ℤ)+1+(N:ℤ)*((W₀:ℤ)*(W₀:ℤ)) := by
          simpa only [W₀,h,g₀,b₀,← hnEq,Nat.cast_prod,Nat.cast_pow] using hh₀ (pattern i)
        exact_mod_cast hv
      have hbound : |(h i:ℝ)| ≤ ((Z:ℝ)+2)*(W₀:ℝ)^2 := by
        nlinarith only [hh',hWW,hWW₁,mul_le_mul_of_nonneg_right hN'' (sq_nonneg (W₀:ℝ))]
      apply (digitLogSize_le_of_abs_le (one_le_mul_of_one_le_of_one_le (by linarith only [hZr]) hWW₁)
        hbound).trans
      rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Nat.cast_ofNat]
      have hAr : (A:ℝ) ≤ Z := by exact_mod_cast hAZ
      have hdr : (d:ℝ) ≤ Z := by exact_mod_cast hdZ
      have hDZ : ((d:ℝ)+1)*A ≤ 2*(Z:ℝ)^2 := calc
        _ ≤ (2*(Z:ℝ))*Z := mul_le_mul (by linarith only [hdr,hZr]) hAr
          (Nat.cast_nonneg _) (by positivity)
        _ = _ := by ring
      have hWL := mul_le_mul_of_nonneg_right hDZ hH.le
      have hZplus := Real.log_le_sub_one_of_pos (show 0 < (Z:ℝ)+2 by positivity)
      have hZplus' : (Z:ℝ)+1 ≤ 2*(Z:ℝ)^2*H := by
        have ha : (Z:ℝ) ≤ (Z:ℝ)^2 := le_self_pow₀ (by linarith only [hZr]) (by decide)
        nlinarith only [hZr,ha,mul_le_mul_of_nonneg_left hHr (show 0 ≤ 2*(Z:ℝ)^2 by positivity)]
      linarith only [hW',hWL,hZplus,hZplus',mul_le_mul_of_nonneg_right hpoly hH.le]
  have hround : (1+ε)*(2*(r:ℝ)) ≤ (K:ℝ)/(4*(w:ℝ)) := by
    have hε₁ : ε ≤ 1 := by
      dsimp only [ε,splitMarginDenominator]
      have hp : 0 < 1000*w*(d+1) := by positivity
      rw [div_le_iff₀ (Nat.cast_pos.mpr hp),one_mul]
      exact Nat.one_le_cast.mpr hp
    have hr' : (r:ℝ) ≤ Z := by exact_mod_cast hrZ
    have hw' : (w:ℝ) ≤ Z := by exact_mod_cast hwZ
    have hC' : (C:ℝ) ≤ K := by exact_mod_cast hCK
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ ≤ (2*(2*(Z:ℝ)))*(4*Z) := by gcongr <;> linarith only [hε₁]
      _ = 16*(Z:ℝ)^2 := by ring
      _ ≤ (Z:ℝ)^3 := by
        rw [pow_succ]
        nlinarith only [mul_nonneg (show 0 ≤ (Z:ℝ)-16 by linarith only [hZr]) (sq_nonneg (Z:ℝ))]
      _ ≤ C := by exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < Z) (by decide : 3 ≤ 20)
      _ ≤ _ := hC'
  have ha : 1 ≤ (A:ℝ)/(4*(w:ℝ)) := by
    have hAr : 1000*(w:ℝ)*((d:ℝ)+1) ≤ A := by exact_mod_cast hA
    apply (le_div_iff₀ (by positivity)).mpr
    have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
    nlinarith only [hAr,mul_nonneg (show (0:ℝ) ≤ w by positivity) (sub_nonneg.mpr hd')]
  obtain ⟨len,z,hF,hcard,hcode,hxEval,hgEval,hz,hmdeg,hmnorm,hmLog,hSave,hq',hb'⟩ :=
    finiteSplit_encode_target (by omega) (by omega) hH hparts hε hround ha x g y h e b matrix hg hUK hsize hW
      (by simpa only [Wx,scaledHeight,digitLogSize,x] using hsave) hquot hbez
  have hmore : D₀ ≤ (C:ℝ) := by linarith only [hDC]
  let order (i : FiniteHelperPart (Fin N × Fin r) (Fin r ⊕ Fin r) N) (j : Fin (len i)) := j.val+1
  have hmdeg' : (∏ i, (finiteDigitCode order (.inr (.inl i)))^b i).totalDegree ≤ K*C := by
    exact_mod_cast hmdeg.trans (mul_le_mul_of_nonneg_left hDC (Nat.cast_nonneg K))
  obtain ⟨n,hn⟩ := step (Digit := fun i => Fin (len i)) order z H D₀ g
    (hHhigh.trans_le hHₒ) hlarge₁ hlarge₂ hD hmore (fun i => ⟨hg i,hgEval i⟩)
    (by simpa only [mul_assoc] using hGₒ)
    (fun i => by simpa only [Fintype.card_fin] using (Nat.le_succ (len i)).trans (hF i))
    (fun i j => j.isLt.trans_le ((Nat.le_succ _).trans (hF i))) hcard hcode hbs hmdeg' hmnorm hmLog
    hz hSave hq' hb'
  refine ⟨n,fun p hp => ?_⟩
  have hx' : (fun j => (eval z (finiteDigitCode order (.inl j)) : FiniteResidueField p)) =
      fun j => (scaledChart hM t chart q j : FiniteResidueField p) :=
    funext (fun j => congrArg (fun a : ℤ => (a : FiniteResidueField p)) (hxEval j))
  rw [← hx']
  exact hn p hp

#print axioms finiteSplit_residues_of_high_failures

end RadicalMultiplicity
