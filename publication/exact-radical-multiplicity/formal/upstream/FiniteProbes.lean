import OAI.NumberTheory.Vojta.Geometry.Jacobian.IntegerProbes
import OAI.NumberTheory.EffectiveVojta.Obstruction.TaylorTranslation
import OAI.NumberTheory.ABC.Residual.HassePower
import OAI.NumberTheory.ABC.Rational.ProbesDimensions
import RadicalMultiplicity.FiniteWittScales

/-! The two integer Taylor probe blocks at one fixed degree, and their
simulations at congruent helper labels. -/

namespace RadicalMultiplicity

open MvPolynomial
open OAI.NumberTheory.Transcendence.PolyAction
open OAI.NumberTheory.Vojta.Geometry.Jacobian.JetObstruction (norm_translate_le)
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm BigOperators

noncomputable section

variable {σ : Type} [Finite σ]

/-- The paper uses one multiplier per row block. -/
def finiteProbeMultiplier (m₀ : MvPolynomial σ ℤ) (T J : ℕ) : Bool → MvPolynomial σ ℤ
  | false => 1
  | true => m₀ ^ (T - 2 * J)

/-- The degree cutoff on the monomials multiplying the chosen block. -/
def finiteProbeDegree (m₀ : MvPolynomial σ ℤ) (T J : ℕ) (rate : Bool → ℝ) (a : Bool) : ℕ :=
  ⌈rate a * T⌉₊ + J - (finiteProbeMultiplier m₀ T J a).totalDegree

abbrev FiniteProbeRow (σ : Type) (L : Bool → ℕ) :=
  (a : Bool) × Mon σ (L a)

/-- Taylor coefficients through order `r` in the actual supported row
block. One row type is used at the target and at every helper. -/
def finiteProbeBlock (L : Bool → ℕ) (p : Bool → MvPolynomial σ ℤ)
    (z : σ → ℤ) (a : Bool) (r : ℕ) : Matrix (FiniteProbeRow σ L) (Mon σ r) ℤ :=
  Matrix.of fun i j => if i.1 = a then
    coeff j.val (translate z (p a * monomial i.2.val 1))
  else 0

omit [Finite σ] in
/-- Absolute entry bound from the coefficient norm and degree of the row
polynomial. The order of the Taylor columns does not enter this bound. -/
theorem finiteProbe_entry_bound {L : Bool → ℕ} {p : Bool → MvPolynomial σ ℤ}
    {z : σ → ℤ} {r : ℕ} {v c : ℝ} {a : Bool}
    (hv : 0 ≤ v) (hz : ∀ i, |(z i : ℝ)| + 1 ≤ Real.exp v)
    (hp : ‖p a‖ ≤ Real.exp c) (i : FiniteProbeRow σ L) (j : Mon σ r) :
    |(finiteProbeBlock L p z a r i j : ℝ)| ≤
      Real.exp (c + ((p a).totalDegree + L a : ℕ) * v) := by
  rcases i with ⟨b, i⟩
  rw [finiteProbeBlock, Matrix.of_apply]
  by_cases h : b = a
  · subst b
    rw [ite_eq_left rfl, ← Int.norm_eq_abs]
    have deg : (p a * monomial i.val 1).totalDegree ≤ (p a).totalDegree + L a :=
      (totalDegree_mul ..).trans (Nat.add_le_add_left ((totalDegree_monomial_le ..).trans i.le) _)
    have normRow : ‖p a * monomial i.val 1‖ ≤ Real.exp c := by
      exact (norm_mul_le ..).trans (by rw [norm_monomial, norm_one, mul_one]; exact hp)
    calc
      _ ≤ ‖translate z (p a * monomial i.val 1)‖ := norm_coeff_le ..
      _ ≤ _ := norm_translate_le hv hz _
      _ ≤ Real.exp c * Real.exp (((p a).totalDegree + L a : ℕ) * v) := by
        exact mul_le_mul normRow (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr deg) hv)) (Real.exp_nonneg _) (Real.exp_nonneg _)
      _ = _ := by rw [Real.exp_add]
  · rw [ite_eq_right h, Int.cast_zero, abs_zero]
    exact Real.exp_nonneg _

omit [Finite σ] in
/-- The second block is divisible by the same target power in every row
and every shallow column. -/
theorem finiteProbe_target_divisibility {m₀ : MvPolynomial σ ℤ} {T J r : ℕ} (hr : r ≤ J)
    (L : Bool → ℕ) (z : σ → ℤ) (i : FiniteProbeRow σ L) (j : Mon σ r) :
    eval z m₀ ^ (T - 3 * J) ∣ finiteProbeBlock L (finiteProbeMultiplier m₀ T J) z true r i j := by
  rw [finiteProbeBlock, Matrix.of_apply]
  split
  · rw [finiteProbeMultiplier, map_mul, map_pow]
    apply dvd_trans (pow_dvd_pow _ (show T - 3 * J ≤ T - 2 * J - r by omega))
    simpa only [Finset.prod_singleton, constantCoeff_translate] using
      OAI.NumberTheory.ABC.Residual.dvd_coeff_prod_pow_mul ({()} : Finset Unit)
        (fun _ => translate z m₀) (fun _ => T - 2 * J) (translate z (monomial i.2.val 1)) j.val j.le
  · exact dvd_zero _

/-- A single bounded integer matrix converts both deep helper blocks to
the shallow target blocks modulo the specified simulation modulus. -/
theorem finiteProbe_helper {L : Bool → ℕ} (p : Bool → MvPolynomial σ ℤ)
    {J r b : ℕ} (depth : r + b ≤ J) {ℓ : ℤ} (hℓ : 0 < ℓ)
    {target helper : σ → ℤ} (same : ∀ i, ℓ ∣ target i - helper i) :
    ∃ M : Matrix (Mon σ J) (Mon σ r) ℤ, (∀ j k, |M j k| ≤ ℓ^b) ∧
      ∀ a i j, (finiteProbeBlock L p helper a J * M) i j ≡
        finiteProbeBlock L p target a r i j [ZMOD ℓ^b] := by
  obtain ⟨M, hM, h⟩ := OAI.NumberTheory.EffectiveVojta.Obstruction.Probe.shift_matrix depth hℓ same
  refine ⟨M, hM, ?_⟩
  intro a i j
  by_cases hcol : i.1 = a
  · simp only [finiteProbeBlock, Matrix.mul_apply, Matrix.of_apply, ite_eq_left hcol]
    refine (h _ _).trans ?_
    rw [translate_translate, show (fun i => target i - helper i) + helper = target from
      funext fun i => sub_add_cancel (target i) (helper i)]
  · simp only [finiteProbeBlock, Matrix.mul_apply, Matrix.of_apply, ite_eq_right hcol,
      zero_mul, Finset.sum_const_zero]
    rfl

/-- The matrix applied at a helper simulates the difference used in the
adelic argument, with the same modulus at both blocks. -/
theorem finiteProbe_helper_difference {L : Bool → ℕ} (p : Bool → MvPolynomial σ ℤ)
    {J r b : ℕ} (depth : r + b ≤ J) {ℓ : ℤ} (hℓ : 0 < ℓ)
    {target helper : σ → ℤ} (same : ∀ i, ℓ ∣ target i - helper i) :
    ∃ M : Matrix (Mon σ J) (Mon σ r) ℤ, (∀ j k, |M j k| ≤ ℓ^b) ∧
      ∀ i j, ((finiteProbeBlock L p helper false J - finiteProbeBlock L p helper true J) * M) i j ≡
        (finiteProbeBlock L p target false r - finiteProbeBlock L p target true r) i j [ZMOD ℓ^b] := by
  obtain ⟨M, hM, h⟩ := finiteProbe_helper (L := L) p depth hℓ same
  refine ⟨M, hM, fun i j => ?_⟩
  rw [Matrix.sub_mul, Matrix.sub_apply, Matrix.sub_apply]
  exact (h false i j).sub (h true i j)

/-- The manuscript's finite Taylor orders leave enough room for the
simulation modulus, already using divisibility by one power of the
simulation prime per missing Taylor order. -/
theorem finiteProbe_depth_window {ρ X : ℝ} {T : ℕ}
    (hT : 4 ≤ ρ * T) (hX : Real.exp (-10 * X) ≤ ρ / 4) :
    let J := ⌊ρ * T⌋₊
    J / 2 + ⌊Real.exp (-10 * X) * T⌋₊ ≤ J := by
  intro J
  have hb : (⌊Real.exp (-10 * X) * T⌋₊ : ℝ) ≤ ρ * T / 4 := by
    refine (Nat.floor_le (by positivity)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hX (Nat.cast_nonneg (α := ℝ) T)]
  have hj : ρ * T < (J : ℝ) + 1 := Nat.lt_floor_add_one _
  have h : (⌊Real.exp (-10 * X) * T⌋₊ : ℕ) * 2 ≤ J := by
    apply (Nat.cast_le (α := ℝ)).mp
    push_cast
    linarith only [hb, hj, hT]
  omega

omit [Finite σ] in
/-- The fixed row cutoff includes all monomials through the deep order
and fits the manuscript's real degree allowance. -/
theorem finiteProbe_row_degrees (m₀ : MvPolynomial σ ℤ) {T J : ℕ} (hT : J+1 ≤ T)
    (rate : Bool → ℝ) (a : Bool) (ha : 0 ≤ rate a)
    (hdeg : ((finiteProbeMultiplier m₀ T J a).totalDegree : ℝ) ≤ rate a * T) :
    J ≤ finiteProbeDegree m₀ T J rate a ∧
      (((finiteProbeMultiplier m₀ T J a).totalDegree + finiteProbeDegree m₀ T J rate a : ℕ) : ℝ)
        ≤ T * (rate a + 1) := by
  let k := ⌈rate a * T⌉₊
  let p := (finiteProbeMultiplier m₀ T J a).totalDegree
  have hpk : p ≤ k := Nat.cast_le.mp (hdeg.trans (Nat.le_ceil _))
  change J ≤ k+J-p ∧ ((p+(k+J-p):ℕ):ℝ) ≤ T*(rate a+1)
  refine ⟨by omega, ?_⟩
  rw [show p+(k+J-p) = k+J by omega, Nat.cast_add]
  have hk : (k:ℝ) < rate a*T+1 := Nat.ceil_lt_add_one (by positivity)
  have hJT : (J:ℝ)+1 ≤ T := by exact_mod_cast hT
  linarith only [hk,hJT]

omit [Finite σ] in
/-- The coefficient norm of the chosen block multiplier is bounded
without enlarging the fixed Taylor degree. -/
theorem finiteProbe_multiplier_height (m₀ : MvPolynomial σ ℤ) {T J : ℕ} {c : ℝ}
    (hc : 0 ≤ c) (hm : ‖m₀‖ ≤ Real.exp c) (a : Bool) :
    ‖finiteProbeMultiplier m₀ T J a‖ ≤ Real.exp (T*c) := by
  cases a
  · rw [finiteProbeMultiplier, norm_one]
    exact Real.one_le_exp (by positivity)
  · rw [finiteProbeMultiplier]
    calc
      _ ≤ ‖m₀‖^(T-2*J) := norm_pow_le ..
      _ ≤ (Real.exp c)^(T-2*J) := pow_le_pow_left₀ (norm_nonneg _) hm _
      _ = Real.exp ((↑(T-2*J):ℝ)*c) := (Real.exp_nat_mul ..).symm
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le ..)) hc)

/-- Compare the dimensions of the two supported blocks to the common
shallow columns at the same fixed degree. -/
theorem finiteProbe_row_aspect [Fintype σ] {L : Bool → ℕ} {r k : ℕ} (hk : 0 < k)
    (hL : ∀ a, L a + 1 ≤ k * (r+1)) :
    Fintype.card (FiniteProbeRow σ L) ≤ 2 * k^Fintype.card σ * Fintype.card (Mon σ r) := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _a : Bool, k^Fintype.card σ * Fintype.card (Mon σ r) :=
      Finset.sum_le_sum fun a _ => OAI.NumberTheory.ABC.Rational.Probes.compare_card σ hk (hL a)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_bool, mul_assoc]
      norm_num

/-- A helper difference is represented by a single small integer matrix
with the target congruence and an explicit entry estimate. -/
theorem finiteProbe_helper_translation_with_height {L : Bool → ℕ} (p : Bool → MvPolynomial σ ℤ)
    {J r b : ℕ} (depth : r+b ≤ J) {ℓ : ℤ} (hℓ : 0 < ℓ)
    {target helper : σ → ℤ} (same : ∀ i, ℓ ∣ target i - helper i) {c : ℝ}
    (hc : ∀ a i j, |(finiteProbeBlock L p helper a J i j : ℝ)| ≤ Real.exp c) :
    ∃ M : Matrix (Mon σ J) (Mon σ r) ℤ,
      let D := (finiteProbeBlock L p helper false J-finiteProbeBlock L p helper true J)*M
      (∀ i j, |(D i j : ℝ)| ≤
        Real.exp (Real.log 2 + Real.log (Fintype.card (Mon σ J)) + c + b * Real.log (ℓ : ℝ))) ∧
      ∀ i j, D i j ≡ (finiteProbeBlock L p target false r - finiteProbeBlock L p target true r) i j
        [ZMOD ℓ^b] := by
  obtain ⟨M, hM, hcM⟩ := finiteProbe_helper_difference (L := L) p depth hℓ same
  refine ⟨_, ?_, hcM⟩
  intro i j
  have hp : 0 < (ℓ:ℝ) := Int.cast_pos.mpr hℓ
  have hm (k : Mon σ J) : |(M k j : ℝ)| ≤ Real.exp (b * Real.log (ℓ:ℝ)) := by
    rw [Real.exp_nat_mul, Real.exp_log hp]
    exact_mod_cast hM k j
  rw [Matrix.mul_apply, Int.cast_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _k : Mon σ J, (2 * Real.exp c) * Real.exp (b * Real.log (ℓ:ℝ)) := by
      apply Finset.sum_le_sum
      intro k _
      rw [Int.cast_mul, abs_mul, Matrix.sub_apply, Int.cast_sub]
      have hh := (abs_sub _ _).trans (add_le_add (hc false i k) (hc true i k))
      refine mul_le_mul ?_ (hm k) (abs_nonneg _) (by positivity)
      simpa only [two_mul] using hh
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Real.exp_add, Real.exp_add, Real.exp_add,
        Real.exp_log (by norm_num), Real.exp_log (by positivity)]
      ring

/-- The translated difference with its entry and congruence bounds. -/
theorem finiteProbe_helper_with_height {L : Bool → ℕ} (p : Bool → MvPolynomial σ ℤ)
    {J r b : ℕ} (depth : r+b ≤ J) {ℓ : ℤ} (hℓ : 0 < ℓ)
    {target helper : σ → ℤ} (same : ∀ i, ℓ ∣ target i - helper i) {c : ℝ}
    (hc : ∀ a i j, |(finiteProbeBlock L p helper a J i j : ℝ)| ≤ Real.exp c) :
    ∃ D : Matrix (FiniteProbeRow σ L) (Mon σ r) ℤ,
      (∀ i j, |(D i j : ℝ)| ≤
        Real.exp (Real.log 2 + Real.log (Fintype.card (Mon σ J)) + c + b * Real.log (ℓ : ℝ))) ∧
      ∀ i j, D i j ≡ (finiteProbeBlock L p target false r - finiteProbeBlock L p target true r) i j
        [ZMOD ℓ^b] := by
  obtain ⟨M,hM,hcong⟩ := finiteProbe_helper_translation_with_height p depth hℓ (target := target) same hc
  exact ⟨_,hM,hcong⟩

/-- At the exact height cutoff the fixed Taylor truncation admits the
full simulation exponent whenever the reciprocal Taylor radius fits
inside the cutoff parameter. -/
theorem finiteProbe_depth_at_cutoff {X T : ℕ} (hX : 20000 ≤ X) {H ρ : ℝ}
    (hH : (2:ℝ)^(X^2) < H) (hT : H ≤ (T:ℝ)) (hρ : 1/(X:ℝ) ≤ ρ) :
    let J := ⌊ρ * T⌋₊
    J/2 + ⌊Real.exp (-10*(X:ℝ))*T⌋₊ ≤ J := by
  have hXr : (20000:ℝ) ≤ X := by exact_mod_cast hX
  have hX₀ : (0:ℝ) < X := by linarith only [hXr]
  have hHeight := finiteWitt_height_room hX hH
  have h4 : 4*(X:ℝ) ≤ T := by
    linarith only [hXr, hHeight, hT, Real.add_one_le_exp (10000*(X:ℝ))]
  have hgain : 1 ≤ ρ*(X:ℝ) := (div_le_iff₀ hX₀).mp hρ
  have hρ₀ : 0 ≤ ρ := (by positivity : 0 ≤ 1/(X:ℝ)).trans hρ
  apply finiteProbe_depth_window
  · linarith only [hgain, mul_le_mul_of_nonneg_left h4 hρ₀]
  · have h : 4*(X:ℝ) ≤ Real.exp (10*(X:ℝ)) := by
      linarith only [hXr, Real.add_one_le_exp (10*(X:ℝ))]
    have h' := mul_le_mul_of_nonneg_right h (Real.exp_nonneg (-10*(X:ℝ)))
    rw [← Real.exp_add, show 10*(X:ℝ) + -10*(X:ℝ) = 0 by ring, Real.exp_zero] at h'
    have hs : 4*Real.exp (-10*(X:ℝ)) ≤ 1/(X:ℝ) :=
      (le_div_iff₀ hX₀).mpr (by linarith only [h'])
    exact (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr (by linarith only [hs.trans hρ])

/-- The manuscript's Taylor radius satisfies the cutoff lower bound
because the channel count is the sixth power of the degree scale. -/
theorem finiteProbe_cutoff_radius {K X : ℕ} (hK : 20 ≤ K) (hX : K^6 ≤ X)
    {C : ℝ} (hC : 0 < C) (hCK : C ≤ K) :
    1/(X:ℝ) ≤ 1/(10^4*C) := by
  have hnum : (10000:ℕ) ≤ K^5 := (by decide : 10000 ≤ 20^5).trans (Nat.pow_le_pow_left hK _)
  have hbig : 10000*K ≤ X := ((Nat.mul_le_mul_right K hnum).trans_eq (pow_succ K 5).symm).trans hX
  have hbig' : (10000:ℝ)*(K:ℝ) ≤ (X:ℝ) := by exact_mod_cast hbig
  have h := mul_le_mul_of_nonneg_left hCK (by norm_num : (0:ℝ) ≤ 10000)
  rw [show (10:ℝ)^4 = 10000 by norm_num]
  exact one_div_le_one_div_of_le (by positivity) (h.trans hbig')

omit [Finite σ] in
/-- At the target, the second block supplies the modulus for the
transfer from the difference. The Taylor order consumes at most
`3*ρ` of its logarithmic gain. -/
theorem finiteProbe_target_gain {m₀ : MvPolynomial σ ℤ} {T : ℕ}
    {ρ H H₀ D₀ d ζ : ℝ} (hρ : 0 ≤ ρ) (hD : 0 ≤ D₀*H)
    (L : Bool → ℕ) (z : σ → ℤ)
    (hW : D₀*H ≤ Real.log |(eval z m₀:ℝ)|)
    (saving : ζ*H₀ ≤ ((1-3*ρ)*D₀-d)*H)
    (first : ∀ i j, |(finiteProbeBlock L (finiteProbeMultiplier m₀ T ⌊ρ*T⌋₊) z false
      (⌊ρ*T⌋₊/2) i j:ℝ)| ≤ Real.exp ((T:ℝ)*H*d)) :
    let J := ⌊ρ*T⌋₊
    let g := eval z m₀ ^ (T-3*J)
    (∀ i j, g ∣ finiteProbeBlock L (finiteProbeMultiplier m₀ T J) z true (J/2) i j) ∧
    ∀ i j, |(finiteProbeBlock L (finiteProbeMultiplier m₀ T J) z false (J/2) i j:ℝ)| ≤
      Real.exp (Real.log |(g:ℝ)|-ζ*((T:ℝ)*H₀)) := by
  intro J g
  refine ⟨finiteProbe_target_divisibility (Nat.div_le_self ..) L z, fun i j => ?_⟩
  have hJ : (J:ℝ) ≤ ρ*T := Nat.floor_le (by positivity)
  have hTJ : (1-3*ρ)*(T:ℝ) ≤ (T-3*J:ℕ) := by
    by_cases h : 3*J ≤ T
    · rw [Nat.cast_sub h, Nat.cast_mul, Nat.cast_ofNat]
      linarith only [hJ]
    · have h' : (T:ℝ) ≤ 3*(J:ℝ) := by exact_mod_cast (show T ≤ 3*J by omega)
      rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero]
      linarith only [h',hJ]
  have hg : ((1-3*ρ)*(T:ℝ))*(D₀*H) ≤ Real.log |(g:ℝ)| := by
    dsimp only [g]
    rw [Int.cast_pow, abs_pow, Real.log_pow]
    exact (mul_le_mul_of_nonneg_right hTJ hD).trans
      (mul_le_mul_of_nonneg_left hW (Nat.cast_nonneg _))
  exact (first i j).trans (Real.exp_le_exp.mpr (by
    linarith only [hg, mul_le_mul_of_nonneg_right saving (Nat.cast_nonneg (α := ℝ) T)]))

#print axioms finiteProbe_entry_bound
#print axioms finiteProbe_target_divisibility
#print axioms finiteProbe_helper_difference
#print axioms finiteProbe_depth_window
#print axioms finiteProbe_row_degrees
#print axioms finiteProbe_multiplier_height
#print axioms finiteProbe_row_aspect
#print axioms finiteProbe_helper_with_height
#print axioms finiteProbe_helper_translation_with_height
#print axioms finiteProbe_depth_at_cutoff
#print axioms finiteProbe_cutoff_radius
#print axioms finiteProbe_target_gain

end
end RadicalMultiplicity
