import RadicalMultiplicity.AdditionContact
import RadicalMultiplicity.AdditionCharts
import FiniteHelpers
import FiniteDigitEncoding
import FiniteDigitNumerics

/-! Integer target values of the four-pair construction. -/

namespace RadicalMultiplicity

open scoped BigOperators

set_option autoImplicit false

/-- In the second chart the coordinates are `(q*b,-q*c)`. This chart
and the original chart both have determinant one. -/
def additionTargetCoordinate (t : Addition) (q : ℕ) (j : Bool) : ℤ :=
  if j then (q : ℤ) * (if t.a ≤ t.b then (t.c : ℤ) else -(t.c : ℤ))
  else (q : ℤ) * (min t.a t.b : ℕ)

theorem addition_target_is_scaled_chart {D : ℕ} (t : Fin 4 → Addition)
    (s : Fin 4 → Fin (D+1)) (i : Fin 4) (j : Fin 2) :
    additionSignedChart (fun i => decide ((t i).b < (t i).a)) (scaledPair t s) (i,j) =
      additionTargetCoordinate (t i) ((s i).val+1) (decide (j = 1)) := by
  have hs : ((t i).a : ℤ) + (t i).b = (t i).c := by exact_mod_cast (t i).sum_ab
  by_cases h : (t i).a ≤ (t i).b
  · have h' : ¬(t i).b < (t i).a := by omega
    fin_cases j <;> simp [additionSignedChart, additionTargetCoordinate,
      h, h']
  · have h' : (t i).b < (t i).a := by omega
    have h'' : (t i).b ≤ (t i).a := h'.le
    fin_cases j <;> simp [additionSignedChart, additionTargetCoordinate,
      h, h', min_eq_right h'']; nlinarith only [congrArg (((s i).val+1 : ℤ) * ·) hs]

/-- The first row of the chart for a marked form, in the normalized
target coordinates. -/
def additionMarkRow (flip : Bool) (j : Fin 3) : ℤ × ℤ :=
  if j = 0 then (if flip then (-1, -1) else (1, 0))
  else if j = 1 then (if flip then (1, 0) else (-1, 1))
  else (if flip then (0, -1) else (0, 1))

/-- Complete the row of the selected mark to a unimodular matrix. -/
def additionMarkMatrix (flip : Bool) (j : Fin 3) (r c : Bool) : ℤ :=
  let (u, v) := additionMarkRow flip j
  if r then
    if u = 0 then (if c then 0 else -v) else (if c then u else 0)
  else if c then v else u

theorem addition_mark_matrix_det (flip : Bool) (j : Fin 3) :
    additionMarkMatrix flip j false false * additionMarkMatrix flip j true true -
      additionMarkMatrix flip j false true * additionMarkMatrix flip j true false = 1 := by
  cases flip <;> fin_cases j <;> decide

theorem addition_mark_matrix_apply (t : Addition) (q : ℕ) (j : Fin 3) :
    let flip := decide (t.b < t.a)
    let x := additionTargetCoordinate t q
    additionMarkMatrix flip j false false * x false +
      additionMarkMatrix flip j false true * x true = (q : ℤ) * additionMark t j := by
  intro flip x
  have hsum : (t.a : ℤ) + t.b = t.c := by exact_mod_cast t.sum_ab
  by_cases h : t.a ≤ t.b
  · have h' : ¬ t.b < t.a := by omega
    fin_cases j <;>
      simp [flip, x, additionTargetCoordinate, additionMarkMatrix, additionMarkRow,
        additionMark, h, h']; nlinarith only [congrArg ((q : ℤ) * ·) hsum]
  · have h' : t.b < t.a := by omega
    have h'' : t.b ≤ t.a := h'.le
    fin_cases j <;>
      simp [flip, x, additionTargetCoordinate, additionMarkMatrix, additionMarkRow,
        additionMark, h, h', min_eq_right h'']; nlinarith only [congrArg ((q : ℤ) * ·) hsum]

theorem addition_target_coordinate_logs (t : Fin 4 → Addition) (q : Fin 4 → ℕ)
    (hq : ∀ i, 0 < q i) :
    (∑ i, (Real.log (max 1 (additionTargetCoordinate (t i) (q i) false).natAbs : ℕ) +
      Real.log (max 1 (additionTargetCoordinate (t i) (q i) true).natAbs : ℕ))) =
      scaledAdditionHeight t q := by
  have h (i : Fin 4) :
      (additionTargetCoordinate (t i) (q i) false).natAbs = q i * min (t i).a (t i).b ∧
      (additionTargetCoordinate (t i) (q i) true).natAbs = q i * (t i).c := by
    by_cases hl : (t i).a ≤ (t i).b
    · simp [additionTargetCoordinate, Int.natAbs_mul, hl]
    · have hl' : (t i).b ≤ (t i).a := by omega
      simp [additionTargetCoordinate, Int.natAbs_mul, hl, min_eq_right hl']
  have hmin (i : Fin 4) : 0 < min (t i).a (t i).b := lt_min (t i).a_pos (t i).b_pos
  have hx (i : Fin 4) :
      Real.log (max 1 (additionTargetCoordinate (t i) (q i) false).natAbs : ℕ) =
        Real.log (q i : ℝ) + Real.log (min (t i).a (t i).b : ℕ) := by
    rw [(h i).1, max_eq_right (Nat.mul_pos (hq i) (hmin i)), Nat.cast_mul, Real.log_mul
      (Nat.cast_ne_zero.mpr (hq i).ne') (Nat.cast_ne_zero.mpr (hmin i).ne')]
  have hy (i : Fin 4) :
      Real.log (max 1 (additionTargetCoordinate (t i) (q i) true).natAbs : ℕ) =
        Real.log (q i : ℝ) + Real.log ((t i).c : ℝ) := by
    rw [(h i).2, max_eq_right (Nat.mul_pos (hq i) (t i).c_pos), Nat.cast_mul, Real.log_mul
      (Nat.cast_ne_zero.mpr (hq i).ne') (Nat.cast_ne_zero.mpr (t i).c_pos.ne')]
  simp only [hx, hy, Finset.sum_add_distrib, scaledAdditionHeight, additionHeight]
  ring

/-- The logarithmic saving for a scaled failure transfers to the sum
of ordinary degrees of its eight coordinate digit polynomials. -/
theorem finiteAddition_coordinate_saving (t : Fin 4 → Addition) (q : Fin 4 → ℕ)
    (hq : ∀ i, 0 < q i) (degree : Fin 4 → Bool → ℕ)
    {A k D₀ : ℝ} (hA : 64 ≤ A) (hk : 1000 ≤ k)
    (hdeg : ∀ i j, (degree i j : ℝ) ≤ k / additionHeight t *
      Real.log (max 1 (additionTargetCoordinate (t i) (q i) j).natAbs : ℕ) + 1)
    (hsaving : (1+1/1000)*A*(scaledAdditionHeight t q / additionHeight t) + A/32 ≤ D₀) :
    (1+1/1000)*A*(∑ i, ((degree i false : ℝ) + degree i true)) ≤ k*(D₀-1) := by
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4))) fun i _ =>
    add_le_add (hdeg i false) (hdeg i true)
  have he : (∑ i, (k / additionHeight t *
      Real.log (max 1 (additionTargetCoordinate (t i) (q i) false).natAbs : ℕ) + 1 +
      (k / additionHeight t *
      Real.log (max 1 (additionTargetCoordinate (t i) (q i) true).natAbs : ℕ) + 1))) =
      k * (scaledAdditionHeight t q / additionHeight t) + 8 := by
    calc
      _ = ∑ i, (k / additionHeight t *
          (Real.log (max 1 (additionTargetCoordinate (t i) (q i) false).natAbs : ℕ) +
           Real.log (max 1 (additionTargetCoordinate (t i) (q i) true).natAbs : ℕ)) + 2) :=
        Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, addition_target_coordinate_logs t q hq]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
        ring
  rw [he] at hsum
  exact finiteDigit_cutoff_first_budget (by linarith) (by linarith)
    (show (1+1/1000)*(8:ℝ) ≤ k/(4*16) by linarith)
    (show 1 ≤ A/(4*16) by linarith)
    (by rw [show (2:ℝ)*16 = 32 by norm_num]; exact hsaving) hsum

theorem addition_contact_divisor_pos (t : Fin 4 → Addition) (j : AdditionContactPattern) :
    0 < additionContactDivisor t j :=
  contactGroup_pos (fun _ hp => addition_contact_prime hp) _ _ j

theorem addition_contact_divisor_pairwise (t : Fin 4 → Addition) :
    Pairwise fun j k => (additionContactDivisor t j).Coprime (additionContactDivisor t k) :=
  contactGroup_coprime (fun _ hp => addition_contact_prime hp) _ _

theorem finiteTarget_small_complement_bezout {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    (g : J → ℕ) (b : J → ℕ) (hg : ∀ j, 0 < g j)
    (hcop : Pairwise fun j k => (g j).Coprime (g k)) :
    let W : ℤ := ∏ j, (g j : ℤ)^b j
    ∃ h : J → ℤ, (∑ j, h j * ∏ k ∈ Finset.univ.erase j, (g k : ℤ)^b k) = 1 ∧
      ∀ j, |h j| ≤ W + 1 + Fintype.card J * (W*W) := by
  intro W
  let c (j : J) := ∏ k ∈ Finset.univ.erase j, (g k : ℤ)^b k
  have hp (j : J) : 0 < (g j : ℤ)^b j := pow_pos (Nat.cast_pos.mpr (hg j)) _
  have hc (j : J) : 0 < c j ∧ c j ≤ W := by
    refine ⟨Finset.prod_pos fun k _ => hp k, ?_⟩
    have hprod : (g j : ℤ)^b j * c j = W :=
      Finset.mul_prod_erase Finset.univ (fun k => (g k : ℤ)^b k) (Finset.mem_univ j)
    rw [← hprod]
    exact le_mul_of_one_le_left (Finset.prod_nonneg fun k _ => (hp k).le)
      (by have h := hp j; omega)
  obtain ⟨u, hu⟩ := finiteHelper_complement_bezout (fun j => (g j)^b j)
    (fun _ _ h => ((hcop h).pow_left _).pow_right _)
  exact finiteHelper_small_bezout c u hc (by simpa only [c, Nat.cast_pow] using hu)

set_option maxRecDepth 3000 in
/-- Construct actual integer quotient and bounded Bézout values for all
four pairs simultaneously, at any bounded or unbounded scales. -/
theorem finiteAddition_integer_target (A : ℕ) (t : Fin 4 → Addition) (q : Fin 4 → ℕ) :
    let g := additionContactDivisor t
    let e (j : AdditionContactPattern) (i : Fin 4) := (j.val i).2.val
    let b (j : AdditionContactPattern) := contactOrder A (1/1000) (∑ i, e j i)
    let W : ℤ := ∏ j, (g j : ℤ)^b j
    let d (j : AdditionContactPattern) (i : Fin 4) := additionMarkMatrix (decide ((t i).b < (t i).a))
      (j.val i).1
    let x (i : Fin 4) := additionTargetCoordinate (t i) (q i)
    ∃ y : AdditionContactPattern → Fin 4 → ℤ, ∃ h : AdditionContactPattern → ℤ,
      (∀ j i, d j i false false * x i false + d j i false true * x i true =
        (g j : ℤ)^e j i * y j i) ∧
      (∀ j i, |y j i| ≤ (q i : ℤ) * (t i).c) ∧
      (∑ j, h j * ∏ k ∈ Finset.univ.erase j, (g k : ℤ)^b k) = 1 ∧
      (∀ j, |h j| ≤ W + 1 + Fintype.card AdditionContactPattern * (W*W)) := by
  intro g e b W d x
  classical
  have hquot (j : AdditionContactPattern) (i : Fin 4) :
      (g j : ℤ)^e j i ∣ d j i false false * x i false + d j i false true * x i true := by
    rw [addition_mark_matrix_apply (t i) (q i) (j.val i).1]
    exact addition_contact_dvd t q j i
  choose y hy using hquot
  obtain ⟨h, hbez, hbound⟩ := finiteTarget_small_complement_bezout g b
    (addition_contact_divisor_pos t) (addition_contact_divisor_pairwise t)
  refine ⟨y, h, hy, ?_, hbez, hbound⟩
  intro j i
  have h := hy j i
  rw [addition_mark_matrix_apply (t i) (q i) (j.val i).1] at h
  have hp : 0 < (g j : ℤ)^e j i :=
    pow_pos (Nat.cast_pos.mpr (addition_contact_divisor_pos t j)) _
  have hmark : additionMark (t i) (j.val i).1 ≤ (t i).c := by
    have hs := (t i).sum_ab
    have ha := (t i).a_lt_c
    generalize (j.val i).1 = l
    fin_cases l <;> simp [additionMark] <;> omega
  calc
    |y j i| ≤ (g j : ℤ)^e j i * |y j i| :=
      le_mul_of_one_le_left (abs_nonneg _) (by omega)
    _ = |(q i : ℤ) * additionMark (t i) (j.val i).1| := by
      rw [h, abs_mul, abs_of_pos hp]
    _ ≤ (q i : ℤ) * (t i).c := by
      rw [abs_of_nonneg (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _))]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hmark) (Nat.cast_nonneg _)

#print axioms finiteAddition_integer_target
#print axioms finiteAddition_coordinate_saving

abbrev FiniteAdditionPart :=
  (Fin 4 × Bool) ⊕ (AdditionContactPattern ⊕ ((AdditionContactPattern × Fin 4) ⊕ AdditionContactPattern))

private def addition_label_values (t : Fin 4 → Addition) (q : Fin 4 → ℕ)
    (y : AdditionContactPattern → Fin 4 → ℤ) (h : AdditionContactPattern → ℤ) :
    FiniteAdditionPart → ℤ
  | .inl (i,j) => additionTargetCoordinate (t i) (q i) j
  | .inr (.inl j) => additionContactDivisor t j
  | .inr (.inr (.inl (j,i))) => y j i
  | .inr (.inr (.inr j)) => h j

open MvPolynomial

/-- The actual integer target, encoded in one common digit label. -/
def FiniteAdditionPreparedLabel (A : ℕ) (t : Fin 4 → Addition) (q : Fin 4 → ℕ)
    (k D₀ : ℝ) : Prop :=
    let e (j : AdditionContactPattern) (i : Fin 4) := (j.val i).2.val
    let b (j : AdditionContactPattern) := contactOrder A (1/1000) (∑ i, e j i)
    let d (j : AdditionContactPattern) (i : Fin 4) := additionMarkMatrix
      (decide ((t i).b < (t i).a)) (j.val i).1
    ∃ (len : FiniteAdditionPart → ℕ) (z : FiniteDigitAxis (fun i => Fin (len i)) → ℤ),
      let code := finiteDigitCode (fun (i : FiniteAdditionPart) (j : Fin (len i)) => j.val+1)
      let x (i : Fin 4) (a : Bool) := code (.inl (i,a))
      let g (j : AdditionContactPattern) := code (.inr (.inl j))
      let y (j : AdditionContactPattern) (i : Fin 4) := code (.inr (.inr (.inl (j,i))))
      let h (j : AdditionContactPattern) := code (.inr (.inr (.inr j)))
      (z none = (⌈Real.exp (additionHeight t/k)⌉₊ : ℕ)) ∧
      (∀ j, |(z j:ℝ)|+1 ≤ 3*Real.exp (additionHeight t/k)) ∧
      (∀ i a, eval z (x i a) = additionTargetCoordinate (t i) (q i) a) ∧
      (∀ j, eval z (g j) = (additionContactDivisor t j : ℤ)) ∧
      (∀ j i, d j i false false * eval z (x i false) + d j i false true * eval z (x i true) =
        eval z (g j)^e j i * eval z (y j i)) ∧
      (∑ j, eval z (h j) * ∏ l ∈ Finset.univ.erase j, eval z (g l)^b l) = 1 ∧
      ((1+1/1000)*(A:ℝ)*(∑ i, (((x i false).totalDegree : ℝ) + (x i true).totalDegree)) ≤
        k*(D₀-1)) ∧
      (∀ i, (len i : ℝ) ≤ k / additionHeight t *
        Real.log (max 1 (eval z (code i)).natAbs : ℕ)) ∧
      (∀ j i, |eval z (y j i)| ≤ (q i : ℤ) * (t i).c) ∧
      (∀ j, let W : ℤ := ∏ l, (additionContactDivisor t l : ℤ)^b l
        |eval z (h j)| ≤ W + 1 + Fintype.card AdditionContactPattern * (W*W))

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1400000 in
/-- Assemble the actual integer coordinates, divisors, quotients and
Bézout vector into one digit label at the target. The target degree
budget is the input used for the first representative. -/
theorem finiteAddition_prepared_label (A : ℕ) (t : Fin 4 → Addition) (q : Fin 4 → ℕ)
    (hq : ∀ i, 0 < q i) (hA : 64 ≤ A) {k D₀ : ℝ} (hk : 1000 ≤ k)
    (hH : 0 < additionHeight t)
    (hsaving : (1+1/1000)*(A:ℝ)*(scaledAdditionHeight t q / additionHeight t) +
      (A:ℝ)/32 ≤ D₀) : FiniteAdditionPreparedLabel A t q k D₀ := by
  unfold FiniteAdditionPreparedLabel
  intro e b d
  obtain ⟨y,h,hq',hy,hbez,hh⟩ := finiteAddition_integer_target A t q
  let v := addition_label_values t q y h
  let base := ⌈Real.exp (additionHeight t/k)⌉₊
  let len (i : FiniteAdditionPart) := Nat.log base (v i).natAbs
  let order (i : FiniteAdditionPart) (j : Fin (len i)) := j.val+1
  obtain ⟨z,hz,hev,_,hdeg,hsize⟩ := finiteDigit_encode_at_height hH (by linarith : 0 < k) v
  change ∀ i, eval z (finiteDigitCode order i) = v i at hev
  refine ⟨len,z,hz,hsize,fun i j => hev (.inl (i,j)),fun j => hev (.inr (.inl j)),?_,?_,?_,?_,?_,?_⟩
  · intro j i
    change d j i false false * eval z (finiteDigitCode order (.inl (i,false))) +
      d j i false true * eval z (finiteDigitCode order (.inl (i,true))) =
        eval z (finiteDigitCode order (.inr (.inl j)))^e j i *
          eval z (finiteDigitCode order (.inr (.inr (.inl (j,i)))))
    rw [hev, hev, hev, hev]
    exact hq' j i
  · change (∑ j, eval z (finiteDigitCode order (.inr (.inr (.inr j)))) *
      ∏ l ∈ Finset.univ.erase j, eval z (finiteDigitCode order (.inr (.inl l)))^b l) = _
    calc
      _ = ∑ j, h j * ∏ l ∈ Finset.univ.erase j, (additionContactDivisor t l : ℤ)^b l := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hev]
        change h j * _ = _
        apply congrArg (h j * ·)
        refine Finset.prod_congr rfl fun l _ => ?_
        rw [hev]
        rfl
      _ = _ := hbez
  · let degree (i : Fin 4) (j : Bool) :=
      (finiteDigitCode order (.inl (i,j))).totalDegree
    change (1+1/1000)*(A:ℝ)*(∑ i, ((degree i false : ℝ) + degree i true)) ≤ k*(D₀-1)
    have hd (i : Fin 4) (j : Bool) : (degree i j : ℝ) ≤ k / additionHeight t *
        Real.log (max 1 (additionTargetCoordinate (t i) (q i) j).natAbs : ℕ) + 1 :=
      hdeg (.inl (i,j))
    exact finiteAddition_coordinate_saving t q hq degree (by exact_mod_cast hA) hk hd hsaving
  · intro i
    change (len i : ℝ) ≤ k / additionHeight t *
      Real.log (max 1 (eval z (finiteDigitCode order i)).natAbs : ℕ)
    rw [hev]
    exact finiteDigit_log_length_at_height hH (by linarith : 0 < k) (v i)
  · intro j i
    change |eval z (finiteDigitCode order (.inr (.inr (.inl (j,i)))))| ≤ _
    rw [hev]
    exact hy j i
  · intro j
    change |eval z (finiteDigitCode order (.inr (.inr (.inr j))))| ≤ _
    rw [hev]
    exact hh j

open UniqueFactorizationMonoid

/-- Every scaled four-pair failure above the six-level height cutoff
has the prepared digit label and its degree saving. -/
theorem finiteAddition_prepared_label_at_cutoff {A s Z : ℕ}
    (hZ : 1000 ≤ Z) (hA : 1000 ≤ A) (hAZ : A ≤ Z) (hsZ : s ≤ Z) (t : Fin 4 → Addition) :
    let B : ℕ := 2^(Z^6)
    let k : ℕ := 2^(2*B^4)
    let H : ℕ := 2^(2*(k^6*B)^2)
    let D := 16 * eliminationStep^[8*(s-1)] (9*A)
    2^(2*H) < (t 0).c →
    radical (∏ i, (t i).termsProduct) ^ 16 < (∏ i, (t i).c) ^ 15 →
    ∀ q : Fin 4 → Fin (D+1),
      let W := ∏ j, (additionContactDivisor t j) ^ contactOrder A (1/1000) (∑ i, (j.val i).2.val)
      let D₀ := Real.log (W : ℝ) / additionHeight t
      A ≤ D₀ ∧ D₀ ≤ 4*(A:ℝ) ∧
        FiniteAdditionPreparedLabel A t (fun i => (q i).val+1) k D₀ := by
  intro B k H D ht failure q W D₀
  have hz : Z ≤ Z^6 := by
    simpa using Nat.pow_le_pow_right (show 0 < Z by omega) (show 1 ≤ 6 by decide)
  have hB : 1000 ≤ B := (show 1000 ≤ 2^10 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hB₄ : B ≤ B^4 := by
    simpa using Nat.pow_le_pow_right (show 0 < B by omega) (show 1 ≤ 4 by decide)
  have hK : 1000 ≤ k := hB.trans ((show B ≤ 2*B^4 by omega).trans Nat.lt_two_pow_self.le)
  obtain ⟨hH, _⟩ := four_cutoff_scale_budget hZ (by omega : 0 < A) hAZ hsZ t ht q
  obtain ⟨hd₁,hd₂,hsaving⟩ := addition_contact_saving_at_cutoff hZ hA hAZ hsZ t ht failure q
  exact ⟨hd₁,hd₂,finiteAddition_prepared_label A t (fun i => (q i).val+1)
    (fun _ => by omega) (by omega) (by exact_mod_cast hK) hH hsaving⟩

#print axioms finiteAddition_prepared_label_at_cutoff

end RadicalMultiplicity
