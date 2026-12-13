import FiniteAdditionSizing
import FiniteDigitTargetResidue

/-! The sized digit target on the fixed list of four-pair patterns. -/

namespace RadicalMultiplicity

open scoped BigOperators OAI.NumberTheory.Transcendence.MvPolynomialNorm
open MvPolynomial UniqueFactorizationMonoid

set_option autoImplicit false

private theorem eliminationStep_eq_jump : eliminationStep = OAI.NumberTheory.ABC.Zero.jump := by
  funext a
  unfold eliminationStep OAI.NumberTheory.ABC.Zero.jump
  ac_rfl

private theorem addition_helpers_part_card {N : ℕ} :
    Fintype.card (FiniteHelperPart (Fin N × Fin 4) (Fin 4 ⊕ Fin 4) N) = 8+6*N := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

private def addition_axis (q : Fin 4 ⊕ Fin 4) : Fin 4 × Bool :=
  q.elim (fun i => (i,false)) (fun i => (i,true))

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 5000 in
/-- At a fixed chart, construct the sized target from any scaled high
failure and apply the resultant residue equation. -/
private theorem finiteAddition_chart_residues_indexed {A s Z N : ℕ} [NeZero s] [NeZero N]
    (hs : 10^6 ≤ s) (hlog : (2:ℝ)^400 ≤ Real.log s) (hA : 2^1000*s^4 ≤ A)
    (hA₁ : 1000 ≤ A) (hZ : 10^6 ≤ Z) (hsZ : s ≤ Z) (hAZ : A ≤ Z)
    (hNZ : N ≤ Z) (pattern : Fin N ≃ AdditionContactPattern)
    (hNdef : Fintype.card AdditionContactPattern = N)
    (chart : Fin 4 → Bool) :
    let B₀ : ℕ := 2^(Z^6)
    let K : ℕ := 2^(2*B₀^4)
    let X := K^6*B₀
    let cap : ℕ := 2^(2*2^(2*X^2))
    let D := OAI.NumberTheory.ABC.Zero.jump^[8*(s-1)] (9*A)
    ∃ B : ∀ p : FiniteResiduePrime D, MvPolynomial (Fin 4⊕Fin 4) (FiniteResidueField p),
      (∀ p, B p ≠ 0) ∧ (∀ p, (B p).totalDegree ≤ D) ∧
      ∀ t : Fin 4 → Addition, cap < (t 0).c →
        radical (∏ i, (t i).termsProduct)^16 < (∏ i, (t i).c)^15 →
        (∀ i, chart i = decide ((t i).b < (t i).a)) →
        ∀ q : Fin 4 → Fin (16*D+1), ∃ n, ∀ p : FiniteResiduePrime D, n ≤ p.val →
          eval (fun l => (additionTargetCoordinate (t (addition_axis l).1)
            ((q (addition_axis l).1).val+1) (addition_axis l).2 : FiniteResidueField p)) (B p) = 0 := by
  intro B₀ K X cap D
  classical
  have hNZ' : Fintype.card AdditionContactPattern ≤ Z := hNdef.symm ▸ hNZ
  let e (i : Fin N) (j : Fin 4) := ((pattern i).val j).2.val
  let i₀ (i : Fin N) : Fin 4 := (pattern i).property.choose
  let d (i : Fin N) (j : Fin 4) := additionMarkMatrix (chart j) ((pattern i).val j).1
  have hN₀ : 1+2*N ≤ 2^54 := by
    have h := addition_contact_pattern_card
    rw [hNdef] at h
    omega
  have hdet (i : Fin N) (j : Fin 4) :
      d i j false false*d i j true true-d i j false true*d i j true false = 1 :=
    addition_mark_matrix_det _ _
  have hd (i : Fin N) (j : Fin 4) : |d i j false false|+|d i j false true| ≤ 2 := by
    change |additionMarkMatrix (chart j) ((pattern i).val j).1 false false| +
      |additionMarkMatrix (chart j) ((pattern i).val j).1 false true| ≤ 2
    generalize (chart j) = flip
    generalize ((pattern i).val j).1 = l
    cases flip <;> fin_cases l <;> decide
  obtain ⟨B,hB,hBdeg,step⟩ := finiteDigit_eventual_residue_of_sized_target hs hlog hA hN₀ hNZ hZ hAZ hsZ
    i₀ e (fun i j => ((pattern i).val j).2.isLt.le) (fun i => (pattern i).property.choose_spec) d hdet hd
  have hD : eliminationStep^[8*(s-1)] (9*A) = D := by rw [eliminationStep_eq_jump]
  refine ⟨B,hB,hBdeg,?_⟩
  intro t ht failure hchart q
  · let q' (i : Fin 4) : Fin (16*eliminationStep^[8*(s-1)] (9*A)+1) :=
      ⟨(q i).val, by rw [hD]; exact (q i).isLt⟩
    let Q (i : Fin 4) := (q i).val+1
    let H := additionHeight t
    let C : ℕ := Z^20
    let Hₒ : ℝ := ((C:ℝ)+1)*H
    let F := K*Z^8
    let g (i : Fin N) := additionContactDivisor t (pattern i)
    let b (i : Fin N) := auxiliaryPatternOrder A (∑ j, e i j)
    let b₀ (i : AdditionContactPattern) := contactOrder A (1/1000) (∑ j, (i.val j).2.val)
    let W₀ : ℕ := ∏ i, additionContactDivisor t i ^ b₀ i
    let W : ℕ := ∏ i, g i ^ b i
    let D₀ := Real.log (W : ℝ) / H
    have hW₀ : W = W₀ := Fintype.prod_equiv pattern _ _ (fun _ => rfl)
    have hb₀ : (∑ i, b i) = ∑ i, b₀ i := Fintype.sum_equiv pattern _ _ (fun _ => rfl)
    have hQ (i : Fin 4) : 0 < Q i := by dsimp [Q]; omega
    obtain ⟨hH₀,hscale⟩ := four_cutoff_scale_budget (show 1000 ≤ Z by omega) (by omega : 0 < A)
      hAZ hsZ t ht q'
    obtain ⟨hD₁,hD₂,hSaving⟩ := addition_contact_saving_at_cutoff (show 1000 ≤ Z by omega) hA₁ hAZ hsZ
      t ht failure q'
    change (A:ℝ) ≤ Real.log (W₀:ℝ)/H at hD₁
    change Real.log (W₀:ℝ)/H ≤ 4*(A:ℝ) at hD₂
    change (1+1/1000)*(A:ℝ)*(scaledAdditionHeight t Q / H) + (A:ℝ)/32 ≤
      Real.log (W₀:ℝ)/H at hSaving
    rw [← hW₀] at hD₁ hD₂ hSaving
    change (A:ℝ) ≤ D₀ at hD₁
    change D₀ ≤ 4*(A:ℝ) at hD₂
    have hD₀ : (1:ℝ) ≤ D₀ := (show (1:ℝ) ≤ A by exact_mod_cast (show 1 ≤ A by omega)).trans hD₁
    have hlogW : Real.log (W:ℝ) = D₀*H := by
      change _ = Real.log (W:ℝ) / H * H
      rw [div_mul_cancel₀ _ hH₀.ne']
    have hlogW' : Real.log (W:ℝ) ≤ 4*(A:ℝ)*H := by
      rw [hlogW]
      exact mul_le_mul_of_nonneg_right hD₂ hH₀.le
    have hC : 4*A+1 ≤ C := by
      have hA' : 4*A+1 ≤ Z^2 := by
        rw [pow_two]
        have h := Nat.mul_le_mul_right Z (show 5 ≤ Z by omega)
        omega
      exact hA'.trans (pow_le_pow_right₀ (by omega) (by decide : 2 ≤ 20))
    have hC' : 4*(A:ℝ)+1 ≤ (C:ℝ) := by exact_mod_cast hC
    have hD_C : D₀+1 ≤ (C:ℝ) := by linarith only [hC',hD₂]
    obtain ⟨hK,hCK,_⟩ := finiteTaylor_cutoff_comparisons hZ
    change 1000 ≤ K at hK
    change C ≤ K at hCK
    have hK₀ : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
    have hHhigh : (2:ℝ)^(X^2) < H := by
      have hl := addition_height_of_first_cut t ht
      change ((2^(2*X^2) : ℕ):ℝ) ≤ H at hl
      have hp : 0 < X^2 := by positivity
      have h : (2:ℕ)^(X^2) < 2^(2*X^2) := Nat.pow_lt_pow_right (by decide) (by omega)
      exact (by exact_mod_cast h : (2:ℝ)^(X^2) < ((2^(2*X^2) : ℕ):ℝ)).trans_le hl
    have hx : 20000 ≤ X := (finiteWitt_exact_threshold_margins (show 1000 < Z by omega)).2.2.2.2.2.2.2.1
    have hkX : K^6 ≤ X := (finiteWitt_exact_threshold_margins (show 1000 < Z by omega)).2.2.2.2.2.1
    have hHo : H ≤ Hₒ :=
      le_mul_of_one_le_left hH₀.le (by linarith only [Nat.cast_nonneg (α := ℝ) C])
    have hlarge : 10000*(X:ℝ) ≤ H := by
      have hl := finiteWitt_height_room hx hHhigh
      linarith only [hl,Real.add_one_le_exp (10000*(X:ℝ))]
    have hk₃ : (K:ℝ)^3 ≤ X := by exact_mod_cast
      ((pow_le_pow_right₀ (by omega : 1 ≤ K) (by decide : 3 ≤ 6)).trans hkX)
    have hk₂ : (K:ℝ)^2 ≤ X := by exact_mod_cast
      ((pow_le_pow_right₀ (by omega : 1 ≤ K) (by decide : 2 ≤ 6)).trans hkX)
    have hlarge₁ : 8*(K:ℝ)^3 ≤ H := by
      linarith only [hk₃,hlarge,Nat.cast_nonneg (α := ℝ) X]
    have hlarge₂ : 2000*((K:ℝ)*C+1) ≤ H := by
      have hCK' : (C:ℝ) ≤ K := by exact_mod_cast hCK
      have hx' : (20000:ℝ) ≤ X := by exact_mod_cast hx
      nlinarith only [hlarge,hk₂,hx',mul_le_mul_of_nonneg_left hCK' hK₀.le]
    have hbs : (∑ i, b i) ≤ Z^3 := hb₀.trans_le (addition_contact_orders_budget hAZ hNZ' (by omega))
    obtain ⟨_,hWx,hmass,_⟩ := scaledAddition_height_budget t Q hQ hscale
    have hg₀ (i : Fin N) : 0 < g i := addition_contact_divisor_pos t (pattern i)
    have hlogG : Real.log ((∏ i, g i : ℕ) : ℝ) ≤ 4*Hₒ := by
      rw [Fintype.prod_equiv pattern g (additionContactDivisor t) (fun _ => rfl)]
      linarith only [(addition_contact_product_log t).trans hmass,hHo,hH₀]
    let x₀ (l : Fin 4 ⊕ Fin 4) := additionTargetCoordinate (t (addition_axis l).1)
      (Q (addition_axis l).1) (addition_axis l).2
    obtain ⟨y,h,hy,hyb,hbez,hbound⟩ := finiteAddition_integer_target A t Q
    let y₀ (ij : Fin N × Fin 4) := y (pattern ij.1) ij.2
    let h₀ (i : Fin N) := h (pattern i)
    let v := finiteHelperValues g x₀ y₀ h₀
    let P := FiniteHelperPart (Fin N × Fin 4) (Fin 4 ⊕ Fin 4) N
    let base := ⌈Real.exp (H/K)⌉₊
    let len (i : P) := Nat.log base (v i).natAbs
    let order (i : P) (j : Fin (len i)) := j.val+1
    obtain ⟨z,_,hev,hdeg,hdegLog,hz⟩ := finiteDigit_encode_at_height hH₀ hK₀ v
    change ∀ i, eval z (finiteDigitCode order i) = v i at hev
    change ∀ i, ((finiteDigitCode order i).totalDegree : ℝ) ≤ (K:ℝ)/H *
      digitLogSize (v i) + 1 at hdegLog
    have hpart : Fintype.card P ≤ Z^2 := by
      change Fintype.card (FiniteHelperPart (Fin N × Fin 4) (Fin 4 ⊕ Fin 4) N) ≤ Z^2
      rw [addition_helpers_part_card, pow_two]
      have h := Nat.mul_le_mul_right Z (show 8 ≤ Z by omega)
      have hh : N ≤ Z := hNZ
      omega
    have hv (i : P) : digitLogSize (v i) ≤ (Z:ℝ)^4*H := by
      have hThree : 3*H ≤ (Z:ℝ)^4*H :=
        mul_le_mul_of_nonneg_right ((by norm_num : (3:ℝ) ≤ 1000^4).trans
          (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast (show 1000 ≤ Z by omega)) _)) hH₀.le
      rcases i with l | (i | (⟨i,j⟩ | i))
      · exact (finiteAddition_coordinate_log_budget t Q hQ hWx (addition_axis l).1 (addition_axis l).2).trans hThree
      · exact (finiteAddition_divisor_log_budget t hmass (pattern i)).trans hThree
      · exact (finiteAddition_quotient_log_budget t Q hQ hWx (hyb (pattern i) j)).trans hThree
      · have hh := hbound (pattern i)
        have hWpos : 0 < W₀ := Finset.prod_pos fun j _ => pow_pos (addition_contact_divisor_pos t j) _
        have hh' : |h₀ i| ≤ (W₀:ℤ)+1+(N:ℤ)*((W₀:ℤ)*(W₀:ℤ)) := by
          simpa only [W₀, Nat.cast_prod, Nat.cast_pow, hNdef] using hh
        exact finiteAddition_bezout_log_budget (by omega) hAZ hNZ (additionHeight_one_le t)
          hWpos (hW₀ ▸ hlogW') hh'
    have hlen (i : P) : len i ≤ K*Z^4 := by
      have h := (finiteDigit_log_length_at_height hH₀ hK₀ (v i)).trans
        (mul_le_mul_of_nonneg_left (hv i) (div_nonneg (Nat.cast_nonneg K) hH₀.le))
      change (len i:ℝ) ≤ (K:ℝ)/H*((Z:ℝ)^4*H) at h
      have heq : (K:ℝ)/H*((Z:ℝ)^4*H) = (K:ℝ)*(Z:ℝ)^4 := by
        have hh : H ≠ 0 := hH₀.ne'
        field_simp
      rw [heq] at h
      exact_mod_cast h
    obtain ⟨hlen',hCard⟩ := finiteTarget_digit_dimensions (show 1000 ≤ Z by omega)
      (show 0 < K by omega) hpart len hlen
    let G (i : Fin N) := finiteDigitCode order (.inr (.inl i))
    let m₀ := ∏ i, (G i)^b i
    have hg (i : Fin N) : eval z (G i) = (g i : ℤ) := hev (.inr (.inl i))
    have hmLog : D₀*H ≤ Real.log |(eval z m₀:ℝ)| := by
      have hw : eval z m₀ = (W:ℤ) := by simp only [m₀, map_prod, map_pow, hg, W, Nat.cast_prod, Nat.cast_pow]
      rw [hw, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), hlogW]
    have hmDeg : m₀.totalDegree ≤ K*C := by
      have hub : (∑ i, (b i : ℝ)) ≤ K := by
        have hh : Z^3 ≤ K := by
          have h := finiteHelper_cutoff_numbers (show 1000 < Z by omega) hNZ hsZ
          have hu := h.2.2.2.2.1
          have hp : 0 < s*2^N := Nat.mul_pos (by omega) (by positivity)
          exact (Nat.le_mul_of_pos_left _ hp).trans hu
        exact_mod_cast hbs.trans hh
      have hdeg' (i : Fin N) : ((G i).totalDegree:ℝ) ≤ (K:ℝ)/H*Real.log (g i : ℝ)+1 := by
        have hi := hdegLog (.inr (.inl i))
        change ((G i).totalDegree:ℝ) ≤ (K:ℝ)/H*digitLogSize (g i : ℤ)+1 at hi
        rwa [digitLogSize_of_positive_nat (hg₀ i)] at hi
      have h := finiteTarget_base_product_degree G g b hH₀ hg₀ hdeg' hlogW hub
      exact_mod_cast h.trans (mul_le_mul_of_nonneg_left hD_C (Nat.cast_nonneg K))
    have hF (i : P) : len i+1 ≤ F :=
      (hlen' i).trans (Nat.mul_le_mul_left _ (pow_le_pow_right₀ (by omega) (by decide : 5 ≤ 8)))
    have hNormFactors (i : Fin N) : ‖G i‖ ≤ (F:ℝ) := by
      exact (finiteDigitCode_finNorm len (.inr (.inl i))).trans
        (Nat.cast_le.mpr (hF (.inr (.inl i))))
    have hmNorm : ‖m₀‖ ≤ (F:ℝ)^(∑ i,b i) :=
      finiteTarget_base_product_norm (I := Fin N) G b hNormFactors
    have hsaving : (1+1/1000)*(A:ℝ)*
        ∑ l : Fin 4 ⊕ Fin 4, ((finiteDigitCode order (.inl l)).totalDegree:ℝ) ≤ K*(D₀-1) := by
      let degree (i : Fin 4) (a : Bool) := (finiteDigitCode order (.inl (if a then .inr i else .inl i))).totalDegree
      have hd' (i : Fin 4) (a : Bool) : (degree i a : ℝ) ≤ (K:ℝ)/H*
          digitLogSize (additionTargetCoordinate (t i) (Q i) a)+1 := by
        cases a
        · exact hdegLog (.inl (.inl i))
        · exact hdegLog (.inl (.inr i))
      have h := finiteAddition_coordinate_saving t Q hQ degree (by exact_mod_cast (show 64 ≤ A by omega))
        (by exact_mod_cast hK) hd' hSaving
      simpa only [Fintype.sum_sum_type, degree, Bool.false_eq_true, ite_false, ite_true,
        Finset.sum_add_distrib] using h
    have hq' (i : Fin N) (j : Fin 4) :
        eval z (finiteDigit_pairCode (d i) (fun l => finiteDigitCode order (.inl l)) (.inl j)) =
          eval z (G i)^e i j * eval z (finiteDigitCode order (.inr (.inr (.inl (i,j))))) := by
      rw [finiteDigit_pair_eval_as_row]
      simp only [hev, hg, finiteHelperLinear, finiteDigit_markCoefficients,
        Fintype.sum_sum_type, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      change d i j false false * additionTargetCoordinate (t j) (Q j) false +
        d i j false true * additionTargetCoordinate (t j) (Q j) true =
        (g i:ℤ)^e i j*y (pattern i) j
      simp only [d,hchart]
      exact hy (pattern i) j
    have hBez : (∑ i : Fin N, eval z (finiteDigitCode order (.inr (.inr (.inr i)))) *
        ∏ j ∈ Finset.univ.erase i, eval z (G j)^b j) = 1 := by
      calc
        _ = ∑ i, h₀ i * ∏ j ∈ Finset.univ.erase i, (g j : ℤ)^b j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hev (.inr (.inr (.inr i)))]
          change h₀ i * _ = _
          apply congrArg (h₀ i * ·)
          exact Finset.prod_congr rfl fun j _ => congrArg (fun x : ℤ => x^b j) (hg j)
        _ = _ := (Fintype.sum_equiv pattern _ _ fun i => by
          change h (pattern i) * _ = h (pattern i) * _
          apply congrArg (h (pattern i) * ·)
          exact Finset.prod_equiv pattern (fun j => by simp [pattern.injective.eq_iff]) (fun _ _ => rfl)).trans hbez
    have hD_C' : D₀ ≤ (C:ℝ) := by linarith only [hD_C]
    have hDigit (i : P) : Fintype.card (Fin (len i)) ≤ F :=
      (Fintype.card_fin _).le.trans ((Nat.le_succ _).trans (hF i))
    have hOrder (i : P) (j : Fin (len i)) : order i j ≤ F :=
      (Nat.succ_le_of_lt j.isLt).trans ((Nat.le_succ _).trans (hF i))
    have hCode (i : P) : (finiteDigitCode order i).totalDegree ≤ K*Z^5 :=
      (hdeg i).trans (hlen' i)
    have hChart := step (Digit := fun i : P => Fin (len i)) order z H D₀ g
      (hHhigh.trans_le hHo) hlarge₁ hlarge₂ hD₀ hD_C'
      (fun i => ⟨hg₀ i,hg i⟩) hlogG hDigit hOrder hCard hCode hbs hmDeg hmNorm hmLog hz hsaving hq' hBez
    obtain ⟨n,hn⟩ := hChart
    refine ⟨n,fun p hp => ?_⟩
    have hxEval (l : Fin 4 ⊕ Fin 4) : eval z (finiteDigitCode order (.inl l)) = x₀ l :=
      hev (.inl l)
    simpa only [hxEval,x₀,Q] using hn p hp

theorem finiteAddition_chart_residues {A s Z : ℕ} [NeZero s]
    (hs : 10^6 ≤ s) (hlog : (2:ℝ)^400 ≤ Real.log s) (hA : 2^1000*s^4 ≤ A)
    (hA₁ : 1000 ≤ A) (hZ : 10^6 ≤ Z) (hsZ : s ≤ Z) (hAZ : A ≤ Z)
    (hNZ : Fintype.card AdditionContactPattern ≤ Z)
    (chart : Fin 4 → Bool) :
    let B₀ : ℕ := 2^(Z^6)
    let K : ℕ := 2^(2*B₀^4)
    let X := K^6*B₀
    let cap : ℕ := 2^(2*2^(2*X^2))
    let D := OAI.NumberTheory.ABC.Zero.jump^[8*(s-1)] (9*A)
    ∃ B : ∀ p : FiniteResiduePrime D, MvPolynomial (Fin 4⊕Fin 4) (FiniteResidueField p),
      (∀ p, B p ≠ 0) ∧ (∀ p, (B p).totalDegree ≤ D) ∧
      ∀ t : Fin 4 → Addition, cap < (t 0).c →
        radical (∏ i, (t i).termsProduct)^16 < (∏ i, (t i).c)^15 →
        (∀ i, chart i = decide ((t i).b < (t i).a)) →
        ∀ q : Fin 4 → Fin (16*D+1), ∃ n, ∀ p : FiniteResiduePrime D, n ≤ p.val →
          eval (fun l => (additionTargetCoordinate (t (addition_axis l).1)
            ((q (addition_axis l).1).val+1) (addition_axis l).2 : FiniteResidueField p)) (B p) = 0 := by
  let _ : NeZero (Fintype.card AdditionContactPattern) := ⟨Fintype.card_pos.ne'⟩
  exact finiteAddition_chart_residues_indexed hs hlog hA hA₁ hZ hsZ hAZ hNZ
    (Fintype.equivFin AdditionContactPattern).symm rfl chart

/-- Specialize the chart-wise equations and take their product on the
original ratio chart. -/
theorem finiteAddition_high_cut {A s Z : ℕ} [NeZero s]
    (hs : 10^6 ≤ s) (hlog : (2:ℝ)^400 ≤ Real.log s) (hA : 2^1000*s^4 ≤ A)
    (hA₁ : 1000 ≤ A) (hZ : 10^6 ≤ Z) (hsZ : s ≤ Z) (hAZ : A ≤ Z)
    (hNZ : Fintype.card AdditionContactPattern ≤ Z) :
    let B₀ : ℕ := 2^(Z^6)
    let K : ℕ := 2^(2*B₀^4)
    let X := K^6*B₀
    let cap : ℕ := 2^(2*2^(2*X^2))
    let D := OAI.NumberTheory.ABC.Zero.jump^[8*(s-1)] (9*A)
    HighFirstCoordinateCut cap (16*D) := by
  intro B₀ K X cap D
  apply highCut_of_normalized_residueEquations
    (index := fun p : FiniteResiduePrime D => p.val) (K := FiniteResidueField)
    (finiteResidue_primes_unbounded D)
  intro chart
  obtain ⟨B,hB,hdeg,hzero⟩ := finiteAddition_chart_residues hs hlog hA hA₁ hZ hsZ hAZ hNZ chart
  refine ⟨fun p => rename finiteResiduePairAxes (B p),?_,?_,?_⟩
  · exact fun p => (rename_eq_zero_iff_of_injective (B p) finiteResiduePairAxes.injective).not.mpr (hB p)
  · exact fun p => (totalDegree_rename_le _ _).trans (hdeg p)
  · intro t ht failure hchart q
    obtain ⟨n,hn⟩ := hzero t ht failure hchart q
    refine ⟨n,fun p hp => ?_⟩
    rw [eval_rename]
    have he (l : Fin 4 ⊕ Fin 4) :
        additionSignedChart chart (fun j => (scaledPair t q j : FiniteResidueField p))
            (finiteResiduePairAxes l) =
          (additionTargetCoordinate (t (addition_axis l).1) ((q (addition_axis l).1).val+1)
            (addition_axis l).2 : FiniteResidueField p) := by
      have hc (j : Fin 4 × Fin 2) : additionSignedChart chart
            (fun j => (scaledPair t q j : FiniteResidueField p)) j =
          ((additionSignedChart (R := ℤ) chart (scaledPair t q) j : ℤ) : FiniteResidueField p) := by
        simp only [additionSignedChart, Int.cast_ite, Int.cast_sub, Int.cast_neg]
      rw [hc]
      have hc' : chart = fun i => decide ((t i).b < (t i).a) := funext hchart
      rw [hc']
      rcases l with i | i
      · simpa [finiteResiduePairAxes, addition_axis] using
          congrArg (fun x : ℤ => (x:FiniteResidueField p)) (addition_target_is_scaled_chart t q i 0)
      · simpa [finiteResiduePairAxes, addition_axis] using
          congrArg (fun x : ℤ => (x:FiniteResidueField p)) (addition_target_is_scaled_chart t q i 1)
    simpa only [Function.comp_def,he] using hn p hp

theorem finiteAddition_T6_407 {A s Z : ℕ} [NeZero s]
    (hs : 10^6 ≤ s) (hlog : (2:ℝ)^400 ≤ Real.log s) (hA : 2^1000*s^4 ≤ A)
    (hA₁ : 1000 ≤ A) (hZ : 10^6 ≤ Z) (hsZ : s ≤ Z) (hAZ : A ≤ Z)
    (hNZ : Fintype.card AdditionContactPattern ≤ Z) (hZbound : Z ≤ 2^(1001+2^404)) :
    (∀ R : ℕ, {t : Addition | t.rad = R}.encard < tower 6 407) ∧
      (∀ budget : ℕ, 0 < budget → {t : Addition | Covers budget 4 5 t}.encard < tower 6 407) := by
  have hcut := finiteAddition_high_cut hs hlog hA hA₁ hZ hsZ hAZ hNZ
  have hZ₁ : 1000 ≤ Z := (by decide : 1000 ≤ (10:ℕ)^6).trans hZ
  have hA₀ : 0 < A := (by decide : 0 < (1000:ℕ)).trans_le hA₁
  have hdegree := four_elimination_degree_fits_height hZ₁ hA₀ hAZ hsZ
  rw [eliminationStep_eq_jump] at hdegree
  exact counts_of_highCut Z hZbound _ hcut hdegree

#print axioms finiteAddition_chart_residues
#print axioms finiteAddition_high_cut
#print axioms finiteAddition_T6_407

end RadicalMultiplicity
