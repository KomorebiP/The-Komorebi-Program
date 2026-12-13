import FiniteAdditionTarget
import FiniteProbes

/-! Uniform digit and base-product sizes at a four-addition target. -/

namespace RadicalMultiplicity

open MvPolynomial
open scoped BigOperators OAI.NumberTheory.Transcendence.MvPolynomialNorm

set_option autoImplicit false

/-- Logarithmic size of an integer digit value. -/
noncomputable def digitLogSize (v : ℤ) : ℝ :=
  Real.log (max 1 v.natAbs : ℕ)

theorem digitLogSize_nonneg (v : ℤ) : 0 ≤ digitLogSize v :=
  Real.log_nonneg (by exact_mod_cast (le_max_left 1 v.natAbs))

theorem digitLogSize_le_of_abs_le {v : ℤ} {r : ℝ}
    (hr : 1 ≤ r) (hv : |(v : ℝ)| ≤ r) : digitLogSize v ≤ Real.log r := by
  unfold digitLogSize
  apply Real.log_le_log (by positivity)
  rw [Nat.cast_max, Nat.cast_one]
  exact max_le hr (by simpa only [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] using hv)

theorem digitLogSize_of_positive_nat {n : ℕ} (hn : 0 < n) :
    digitLogSize (n : ℤ) = Real.log (n : ℝ) := by
  have hn' : 1 ≤ n := hn
  simp only [digitLogSize, Int.natAbs_natCast, max_eq_right hn']

/-- On a positive divisor family the log of the auxiliary product
is exactly the exponent-weighted sum of the divisor logs. -/
theorem finiteTarget_log_product {I : Type*} [Fintype I] (g b : I → ℕ)
    (hg : ∀ i, 0 < g i) :
    Real.log ((∏ i, g i^b i : ℕ) : ℝ) = ∑ i, (b i : ℝ)*Real.log (g i : ℝ) := by
  rw [log_nat_product _ _ (fun i _ => pow_pos (hg i) _)]
  simp only [Nat.cast_pow, Real.log_pow]

theorem additionHeight_one_le (t : Fin 4 → Addition) : 1 ≤ additionHeight t := by
  have hc (i : Fin 4) : 2 ≤ (t i).c := by
    have ha := (t i).a_pos
    have hlt := (t i).a_lt_c
    omega
  have hl (i : Fin 4) : (1/2 : ℝ) ≤ Real.log ((t i).c : ℝ) := by
    have h := Real.log_le_log (by norm_num : 0 < (2:ℝ)) (show (2:ℝ) ≤ (t i).c by exact_mod_cast hc i)
    linarith only [h,Real.log_two_gt_d9]
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4))) fun i _ => hl i
  norm_num [Finset.sum_const] at hs
  exact (by norm_num : (1:ℝ) ≤ 2).trans hs

theorem finiteAddition_coordinate_log_budget (t : Fin 4 → Addition) (q : Fin 4 → ℕ)
    (hq : ∀ i, 0 < q i) (hWx : scaledAdditionHeight t q ≤ 3*additionHeight t) :
    ∀ i a, digitLogSize (additionTargetCoordinate (t i) (q i) a) ≤ 3*additionHeight t := by
  intro i a
  have hs : (∑ j, (digitLogSize (additionTargetCoordinate (t j) (q j) false) +
      digitLogSize (additionTargetCoordinate (t j) (q j) true))) ≤ 3*additionHeight t :=
    (addition_target_coordinate_logs t q hq).trans_le hWx
  have hi := Finset.single_le_sum (f := fun j => digitLogSize (additionTargetCoordinate (t j) (q j) false) +
    digitLogSize (additionTargetCoordinate (t j) (q j) true))
    (fun j _ => add_nonneg (digitLogSize_nonneg _) (digitLogSize_nonneg _))
    (Finset.mem_univ i)
  cases a
  · linarith only [hi,hs,digitLogSize_nonneg (additionTargetCoordinate (t i) (q i) true)]
  · linarith only [hi,hs,digitLogSize_nonneg (additionTargetCoordinate (t i) (q i) false)]

theorem finiteAddition_quotient_log_budget (t : Fin 4 → Addition) (q : Fin 4 → ℕ)
    (hq : ∀ i, 0 < q i) (hWx : scaledAdditionHeight t q ≤ 3*additionHeight t)
    {i : Fin 4} {y : ℤ} (hy : |y| ≤ (q i : ℤ)*(t i).c) :
    digitLogSize y ≤ 3*additionHeight t := by
  let n := q i*(t i).c
  have hn : 0 < n := Nat.mul_pos (hq i) (t i).c_pos
  have hy' : |(y : ℝ)| ≤ (n : ℝ) := by
    rw [← Int.cast_abs]
    change ((|y| : ℤ) : ℝ) ≤ ((q i*(t i).c : ℕ) : ℝ)
    rw [Nat.cast_mul]
    exact_mod_cast hy
  have hx : (additionTargetCoordinate (t i) (q i) true).natAbs = n := by
    by_cases h : (t i).a ≤ (t i).b <;> simp [additionTargetCoordinate, Int.natAbs_mul, h, n]
  apply (digitLogSize_le_of_abs_le (by exact_mod_cast hn) hy').trans
  have h := finiteAddition_coordinate_log_budget t q hq hWx i true
  have hn' : 1 ≤ n := hn
  simpa only [digitLogSize, hx, max_eq_right hn'] using h

theorem finiteAddition_divisor_log_budget (t : Fin 4 → Addition)
    (hmass : Real.log ((∏ i, (t i).termsProduct : ℕ) : ℝ) ≤ 3*additionHeight t)
    (j : AdditionContactPattern) :
    digitLogSize (additionContactDivisor t j : ℤ) ≤ 3*additionHeight t := by
  rw [digitLogSize_of_positive_nat (addition_contact_divisor_pos t j)]
  have hlog := (addition_contact_product_log t).trans hmass
  rw [log_nat_product _ _ (fun i _ => addition_contact_divisor_pos t i)] at hlog
  exact (Finset.single_le_sum (f := fun i => Real.log (additionContactDivisor t i : ℝ))
    (fun i _ => Real.log_nonneg (by exact_mod_cast addition_contact_divisor_pos t i))
    (Finset.mem_univ j)).trans hlog

/-- The chosen Bézout vector has log-size at most the uniform height
allowance. This estimate permits zero coefficients. -/
theorem finiteAddition_bezout_log_budget {Z A N W : ℕ} {H : ℝ} {h : ℤ}
    (hZ : 1000 ≤ Z) (hA : A ≤ Z) (hN : N ≤ Z) (hH : 1 ≤ H) (hW : 0 < W)
    (hlogW : Real.log (W : ℝ) ≤ 4*(A:ℝ)*H)
    (hh : |h| ≤ (W:ℤ)+1+(N:ℤ)*((W:ℤ)*(W:ℤ))) :
    digitLogSize h ≤ (Z:ℝ)^4*H := by
  have hZ' : (1000:ℝ) ≤ Z := by exact_mod_cast hZ
  have hA' : (A:ℝ) ≤ Z := by exact_mod_cast hA
  have hN' : (N:ℝ) ≤ Z := by exact_mod_cast hN
  have hw : (1:ℝ) ≤ W := by exact_mod_cast hW
  have hw₂ : (W:ℝ) ≤ (W:ℝ)^2 := le_self_pow₀ hw (by decide)
  have hw₁ : (1:ℝ) ≤ (W:ℝ)^2 := hw.trans hw₂
  have hbound : |(h:ℝ)| ≤ ((Z:ℝ)+2)*(W:ℝ)^2 := by
    have hreal : |(h:ℝ)| ≤ (W:ℝ)+1+(N:ℝ)*((W:ℝ)*(W:ℝ)) := by exact_mod_cast hh
    nlinarith only [hreal,hw₁,hw₂,mul_le_mul_of_nonneg_right hN' (sq_nonneg (W:ℝ))]
  have hone : (1:ℝ) ≤ ((Z:ℝ)+2)*(W:ℝ)^2 :=
    one_le_mul_of_one_le_of_one_le (by linarith) hw₁
  apply (digitLogSize_le_of_abs_le hone hbound).trans
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat]
  have hZlog := Real.log_le_sub_one_of_pos (show 0 < (Z:ℝ)+2 by positivity)
  have hAZ := mul_le_mul_of_nonneg_right hA' (show 0 ≤ H by linarith)
  have hZ₄ : 10*(Z:ℝ) ≤ (Z:ℝ)^4 := by
    rw [show (4:ℕ)=3+1 from rfl, pow_add, pow_one]
    exact mul_le_mul_of_nonneg_right
      (show (10:ℝ) ≤ (Z:ℝ)^3 from (by norm_num : (10:ℝ) ≤ 1000^3).trans
        (pow_le_pow_left₀ (by norm_num) hZ' _)) (by positivity)
  have hh₁ : (Z:ℝ)+1 ≤ 2*(Z:ℝ)*H := by
    have hm := mul_le_mul_of_nonneg_left hH (show 0 ≤ 2*(Z:ℝ) by positivity)
    linarith only [hm,hZ']
  nlinarith only [hh₁,hZlog,hlogW,hAZ,mul_le_mul_of_nonneg_right hZ₄ (show 0 ≤ H by linarith)]

theorem finiteDigit_axis_card_le {I : Type} [Fintype I] (len : I → ℕ) {F : ℕ}
    (h : ∀ i, len i+1 ≤ F) :
    Fintype.card (FiniteDigitAxis (fun i => Fin (len i))) ≤ 1 + Fintype.card I*F := by
  rw [Fintype.card_option, Fintype.card_sigma]
  simp only [Fintype.card_option, Fintype.card_fin]
  have hs := Finset.sum_le_sum (s := (Finset.univ : Finset I)) fun i _ => h i
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  rw [add_comm 1 (Fintype.card I*F)]
  exact Nat.succ_le_succ hs

private theorem addition_part_card_generic (J : Type) [Fintype J] :
    Fintype.card ((Fin 4 × Bool) ⊕ (J ⊕ ((J × Fin 4) ⊕ J))) = 8+6*Fintype.card J := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  omega

theorem finiteAddition_part_card :
    Fintype.card FiniteAdditionPart = 8+6*Fintype.card AdditionContactPattern :=
  addition_part_card_generic AdditionContactPattern

theorem finiteTarget_digit_dimensions {I : Type} [Fintype I] {Z k : ℕ}
    (hZ : 1000 ≤ Z) (hk : 0 < k) (hcard : Fintype.card I ≤ Z^2)
    (len : I → ℕ) (h : ∀ i, len i ≤ k*Z^4) :
    (∀ i, len i+1 ≤ k*Z^5) ∧
      Fintype.card (FiniteDigitAxis (fun i => Fin (len i))) ≤ k*Z^8 := by
  have h₁ : 1 ≤ k*Z^4 := Nat.mul_pos hk (by positivity)
  have h₂ : 2*(k*Z^4) ≤ k*Z^5 := by
    rw [pow_succ' Z 4]
    calc
      _ = k*(2*Z^4) := by ring
      _ ≤ k*(Z*Z^4) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
  have h₃ (i : I) : len i+1 ≤ k*Z^5 := by
    have hi := h i
    omega
  refine ⟨h₃,(finiteDigit_axis_card_le len h₃).trans ?_⟩
  have hprod := Nat.mul_le_mul_right (k*Z^5) hcard
  have he : Z^2*(k*Z^5) = k*Z^7 := by ring
  have he' : Z*(k*Z^7) = k*Z^8 := by ring
  have hk₇ : 1 ≤ k*Z^7 := Nat.mul_pos hk (by positivity)
  have hf := Nat.mul_le_mul_right (k*Z^7) (show 2 ≤ Z by omega)
  rw [he'] at hf
  rw [he] at hprod
  omega

theorem finiteAddition_digit_dimensions {Z k : ℕ} (hZ : 1000 ≤ Z) (hk : 0 < k)
    (hN : Fintype.card AdditionContactPattern ≤ Z)
    (len : FiniteAdditionPart → ℕ) (h : ∀ i, len i ≤ k*Z^4) :
    (∀ i, len i+1 ≤ k*Z^5) ∧
      Fintype.card (FiniteDigitAxis (fun i => Fin (len i))) ≤ k*Z^8 := by
  apply finiteTarget_digit_dimensions hZ hk _ len h
  rw [finiteAddition_part_card, pow_two]
  have hz₈ := Nat.mul_le_mul_right Z (show 8 ≤ Z by omega)
  have hn₆ := Nat.mul_le_mul_left 6 hN
  omega

set_option maxRecDepth 5000 in
/-- Uniform sizes for the exact target slots used in the quotient and
Bézout identities. -/
theorem finiteAddition_target_slot_lengths {Z A k : ℕ} (hZ : 1000 ≤ Z) (hA : A ≤ Z)
    (hN : Fintype.card AdditionContactPattern ≤ Z) (t : Fin 4 → Addition) (q : Fin 4 → ℕ)
    (hq : ∀ i, 0 < q i)
    (hscale : 4 * Real.log 2 + 2 * ∑ i, Real.log (q i) ≤ additionHeight t / 1000)
    (len : FiniteAdditionPart → ℕ) (v : FiniteAdditionPart → ℤ) :
    let g := additionContactDivisor t
    let b (j : AdditionContactPattern) := contactOrder A (1/1000) (∑ i, (j.val i).2.val)
    let W : ℕ := ∏ j, g j^b j
    Real.log (W : ℝ) ≤ 4*(A:ℝ)*additionHeight t →
    (∀ i a, v (.inl (i,a)) = additionTargetCoordinate (t i) (q i) a) →
    (∀ j, v (.inr (.inl j)) = (g j : ℤ)) →
    (∀ j i, |v (.inr (.inr (.inl (j,i))))| ≤ (q i : ℤ)*(t i).c) →
    (∀ j, |v (.inr (.inr (.inr j)))| ≤
      (W:ℤ)+1+Fintype.card AdditionContactPattern*((W:ℤ)*(W:ℤ))) →
    (∀ i, (len i : ℝ) ≤ (k:ℝ) / additionHeight t * digitLogSize (v i)) →
    ∀ i, len i ≤ k*Z^4 := by
  intro g b W hlogW hx hg hy hh hlen
  have hH := additionHeight_one_le t
  have hH₀ : 0 < additionHeight t := zero_lt_one.trans_le hH
  obtain ⟨_,hWx,hmass,_⟩ := scaledAddition_height_budget t q hq hscale
  have hpow : (3:ℝ) ≤ (Z:ℝ)^4 := (by norm_num : (3:ℝ) ≤ 1000^4).trans
    (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hZ) _)
  have h3H := mul_le_mul_of_nonneg_right hpow hH₀.le
  have hW : 0 < W := Finset.prod_pos fun j _ => pow_pos (addition_contact_divisor_pos t j) _
  have hval (i : FiniteAdditionPart) : digitLogSize (v i) ≤ (Z:ℝ)^4*additionHeight t := by
    rcases i with ⟨i,a⟩ | (j | (⟨j,i⟩ | j))
    · rw [hx]
      exact (finiteAddition_coordinate_log_budget t q hq hWx i a).trans h3H
    · rw [hg]
      exact (finiteAddition_divisor_log_budget t hmass j).trans h3H
    · exact (finiteAddition_quotient_log_budget t q hq hWx (hy j i)).trans h3H
    · exact finiteAddition_bezout_log_budget hZ hA hN hH hW hlogW (hh j)
  intro i
  have h := (hlen i).trans (mul_le_mul_of_nonneg_left (hval i)
    (div_nonneg (Nat.cast_nonneg k) hH₀.le))
  have he : (k:ℝ)/additionHeight t*((Z:ℝ)^4*additionHeight t) = (k:ℝ)*(Z:ℝ)^4 := by
    field_simp
  rw [he] at h
  exact_mod_cast h

theorem finiteDigitCode_norm_le {I : Type} {Digit : I → Type} [∀ i, Fintype (Digit i)]
    (order : ∀ i, Digit i → ℕ) (i : I) :
    ‖finiteDigitCode order i‖ ≤ (Fintype.card (Digit i):ℝ)+1 := by
  rw [finiteDigitCode]
  refine (norm_add_le ..).trans ?_
  rw [norm_X, add_comm (1:ℝ)]
  apply add_le_add_left
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j : Digit i, (1:ℝ) := by
      refine Finset.sum_le_sum fun j _ => (norm_mul_le ..).trans ?_
      rw [norm_X, one_mul]
      exact (norm_pow_le ..).trans (by simp)
    _ = _ := by simp

theorem finiteDigitCode_finNorm {I : Type} (len : I → ℕ) (i : I) :
    ‖finiteDigitCode (Digit := fun i => Fin (len i)) (fun _ j => j.val+1) i‖ ≤
      ((len i+1 : ℕ):ℝ) := by
  simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using
    finiteDigitCode_norm_le (Digit := fun i => Fin (len i)) (fun _ j => j.val+1) i

theorem finiteTarget_base_product_norm {I σ : Type} [Fintype I]
    (g : I → MvPolynomial σ ℤ) (b : I → ℕ) {F : ℕ}
    (hg : ∀ i, ‖g i‖ ≤ F) :
    ‖∏ i, (g i)^b i‖ ≤ (F:ℝ)^(∑ i, b i) := by
  classical
  rw [← Finset.prod_pow_eq_pow_sum]
  refine (Finset.norm_prod_le _ _).trans ?_
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ =>
    (norm_pow_le ..).trans (pow_le_pow_left₀ (norm_nonneg _) (hg i) _)

/-- Weighted factor degrees retain the saving in the value of the
product. This sharper bound is used to admit the full Taylor order
in the second row block. -/
theorem finiteTarget_base_product_degree {I σ : Type} [Fintype I]
    (g : I → MvPolynomial σ ℤ) (w b : I → ℕ) {H k D₀ : ℝ}
    (hH : 0 < H) (hw : ∀ i, 0 < w i)
    (hdeg : ∀ i, ((g i).totalDegree : ℝ) ≤ k/H * Real.log (w i : ℝ)+1)
    (hW : Real.log ((∏ i, w i^b i : ℕ) : ℝ) = D₀*H)
    (hb : (∑ i, (b i : ℝ)) ≤ k) :
    ((∏ i, (g i)^b i).totalDegree : ℝ) ≤ k*(D₀+1) := by
  have h₀ : (∏ i, (g i)^b i).totalDegree ≤ ∑ i, b i*(g i).totalDegree :=
    (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => totalDegree_pow ..)
  have h₁ : ((∏ i, (g i)^b i).totalDegree : ℝ) ≤ ∑ i, (b i : ℝ)*(g i).totalDegree := by
    exact_mod_cast h₀
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset I)) fun i _ =>
    mul_le_mul_of_nonneg_left (hdeg i) (Nat.cast_nonneg (α := ℝ) (b i))
  have he : (∑ i, (b i : ℝ)*(k/H * Real.log (w i : ℝ)+1)) =
      k/H*(∑ i, (b i : ℝ)*Real.log (w i : ℝ)) + ∑ i, (b i : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he, ← finiteTarget_log_product w b hw, hW] at hsum
  have hmul : k/H*(D₀*H) = k*D₀ := by field_simp
  rw [hmul] at hsum
  linarith only [h₁,hsum,hb]

#print axioms finiteAddition_target_slot_lengths
#print axioms finiteAddition_digit_dimensions
#print axioms finiteTarget_base_product_degree
#print axioms finiteTarget_base_product_norm

end RadicalMultiplicity
