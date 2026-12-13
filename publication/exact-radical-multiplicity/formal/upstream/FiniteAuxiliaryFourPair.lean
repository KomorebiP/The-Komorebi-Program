import FiniteAuxiliaryGridBudget
import FiniteAuxiliaryCount
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The exact numerical margins for the eight-variable auxiliary
polynomial, at symbolic tower height. -/

namespace RadicalMultiplicity

open scoped Classical
open OAI.NumberTheory.ABC.Witt (WP Deg wt energy)

private theorem real_two_pow_div (a b : ℕ) :
    (2:ℝ)^(a+b)/(2:ℝ)^b = (2:ℝ)^a := by
  rw [pow_add,mul_div_cancel_right₀ _ (by positivity)]

/-- The tower length supplies the harmonic input without evaluating
the tower as a natural number. -/
theorem finiteAuxiliary_log_tower {q s : ℕ} (hs : s = 2^(2^(q+2))) :
    (2:ℝ)^q ≤ Real.log s := by
  have logS : Real.log (s:ℝ) = (2:ℝ)^(q+2)*Real.log 2 := by
    rw [hs,Nat.cast_pow,Real.log_pow,Nat.cast_pow,Nat.cast_ofNat]
  rw [logS,pow_add,mul_assoc]
  have hl : (1/2:ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have h₂ : 1 ≤ (2:ℝ)^2*Real.log 2 := by norm_num; linarith only [hl]
  exact le_mul_of_one_le_right (by positivity) h₂

private theorem four_pair_weight_ratio (x : ℝ) :
    (1/(2:ℝ)^40)*x/(8*8) = x/2^46 := by
  have h : (8:ℝ)*8 = (2:ℝ)^6 := by norm_num
  rw [h]
  calc
    _ = (x/(2:ℝ)^40)/(2:ℝ)^6 := by ring
    _ = _ := by rw [div_div,← pow_add]

private theorem four_pair_spread :
    (48:ℝ) < (1/(2:ℝ)^700)*((2:ℝ)^400/2^46)^2 := by
  rw [show (400:ℕ) = 354+46 from rfl, real_two_pow_div, ← pow_mul]
  calc
    _ < (2:ℝ)^8 := by norm_num
    _ = _ := by
      rw [show (354:ℕ)*2=8+700 from rfl, one_div, ← div_eq_inv_mul, real_two_pow_div]

/-- The eight-variable grid has bad fraction below `2⁻⁷⁰⁰`.
For the manuscript take the tower exponent from
`finiteAuxiliary_log_tower` with `q=400` and `A=2^1000*s^4`. -/
theorem finiteAuxiliary_four_pair_grid {σ : Type} [Fintype σ] [Nonempty σ]
    (hσ : Fintype.card σ = 8) {p cap s A : ℕ} (hp : 0 < p) (hs : 2 ≤ s)
    (hlog : (2:ℝ)^400 ≤ Real.log s) (hA : 2^46*s ≤ A) :
    let D : ℕ := A*p^(s-1)
    D ≤ cap →
    ∃ L : ℝ, let S := auxiliaryGrid p σ s cap L
      0 < S.card ∧
      ((S.filter fun x => ¬ auxiliaryTypical (finiteAuxiliary_variable_weight p) (D:ℝ)
        ((1/(2:ℝ)^40)*D/(8*8)) x).card:ℝ) < (1/(2:ℝ)^700)*S.card := by
  intro D hcap
  have hA₀ : 0 < A := (Nat.mul_pos (by positivity) (by omega : 0 < s)).trans_le hA
  have hD : 0 < D := by dsimp only [D]; positivity
  have hsmall := hlog.trans (finiteAuxiliary_log_le_harmonic hs)
  have hbias : (s:ℝ)*(p:ℝ)^(s-1) ≤ (1/(2:ℝ)^40)*(D:ℝ)/(8*Fintype.card σ) := by
    have hm : (2:ℝ)^46*(s:ℝ)*(p:ℝ)^(s-1) ≤ D := by
      dsimp only [D]
      exact_mod_cast (Nat.mul_le_mul_right (p^(s-1)) hA)
    simp only [hσ,Nat.cast_ofNat,four_pair_weight_ratio]
    apply (le_div_iff₀ (by positivity : 0 < (2:ℝ)^46)).mpr
    convert hm using 1 <;> ring
  have hspread : 6*(Fintype.card σ:ℝ) <
      (1/(2:ℝ)^700)*((1/(2:ℝ)^40)*auxiliaryHarmonic s/(8*Fintype.card σ))^2 := by
    simp only [hσ,Nat.cast_ofNat,four_pair_weight_ratio]
    rw [show (6:ℝ)*8 = 48 by norm_num]
    refine four_pair_spread.trans_le (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hsmall (by positivity)) 2
  simpa only [hσ,Nat.cast_ofNat] using
    (finiteAuxiliary_witt_grid (σ := σ) hp hs hD hcap
      (τ := 1/(2:ℝ)^40) (γ := 1/(2:ℝ)^700) (by positivity) hbias hspread)

/-- The four-pair finite kernel, with the positive-slot count
supplied and the degree scales unchanged. The expression inputs
describe the chart changes and the normalized substitutions. -/
theorem finiteAuxiliary_four_pair_kernel {K ι σ : Type}
    [Field K] [Fintype ι] [Fintype σ] [Nonempty σ] [DecidableEq σ] (hσ : Fintype.card σ = 8)
    {p s A C : ℕ} [NeZero s] (hp : 0 < p) (hs : 2 ≤ s)
    (hC : C+1 ≤ 2^15) (hι : Fintype.card ι ≤ 2^54)
    (hlog : (2:ℝ)^400 ≤ Real.log s) (hA : 2^46*s ≤ A)
    (expr : ι → WP σ s K →ₗ[K] WP σ s K) :
    let D := A*p^(s-1)
    (∀ i f, Deg (wt p) (9*(D:ℝ)) f → Deg (wt p) ((C:ℝ)*D) (expr i f)) →
    (∀ L i f, Deg (energy p) L f → Deg (energy p) L (expr i f)) →
    ∃ L f, f ≠ 0 ∧ Deg (wt p) (9*(D:ℝ)) f ∧ Deg (energy p) L f ∧
      (∀ i, Deg (finiteAuxiliary_variable_weight p i) ((1+(1:ℝ)/1000)*D) f) ∧
      ∀ i a, a ∈ (expr i f).support →
        auxiliaryTypical (finiteAuxiliary_variable_weight p) (D:ℝ)
          ((1/(2:ℝ)^40)*D/(8*8)) (auxiliaryTail a) := by
  intro D exprDegree exprEnergy
  have hA₀ : 0 < A := (Nat.mul_pos (by positivity) (by omega : 0 < s)).trans_le hA
  have hD : 0 < D := by dsimp only [D]; positivity
  have hcap : D ≤ (C+1)*D := le_mul_of_one_le_left (Nat.zero_le D) (by omega)
  obtain ⟨L,hne,count⟩ := finiteAuxiliary_four_pair_grid hσ (cap := (C+1)*D) hp hs hlog hA hcap
  let τ : ℝ := 1/(2:ℝ)^40
  let γ : ℝ := 1/(2:ℝ)^700
  have hγ : 0 ≤ γ := by dsimp [γ]; positivity
  have margin : (Fintype.card ι:ℝ)*γ*((C:ℝ)+1)^Fintype.card σ <
      (1/2:ℝ)*(τ/(2*Fintype.card σ))^Fintype.card σ := by
    have hι' : (Fintype.card ι:ℝ) ≤ (2:ℝ)^54 := by exact_mod_cast hι
    have hC' : (C:ℝ)+1 ≤ (2:ℝ)^15 := by exact_mod_cast hC
    rw [hσ,Nat.cast_ofNat]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hι' hγ)
      (pow_le_pow_left₀ (by positivity) hC' 8) (by positivity) (by positivity)).trans_lt
      finiteAuxiliary_four_pair_margin
  have hγ' : γ ≤ 1/2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    simpa only [pow_one] using
      (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show (1:ℕ) ≤ 700 by decide))
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτ' : τ ≤ 1 := by dsimp [τ]; norm_num
  have hε : (Fintype.card σ:ℝ)*τ ≤ 1/1000 := by simp [τ,hσ]; norm_num
  have hweights : @finiteAuxiliary_variable_weight σ s inferInstance p =
      @finiteAuxiliary_variable_weight σ s (fun a b => Classical.propDecidable (a = b)) p :=
    congrArg (fun dec => @finiteAuxiliary_variable_weight σ s dec p) (Subsingleton.elim _ _)
  obtain ⟨f,hf,hd,hen,hfvar,ht⟩ := finiteAuxiliary_from_grid hp hD hτ hτ' hγ hγ'
    (cap := (C+1)*D) (Nat.mul_le_mul_right D (Nat.le_succ C)) hε expr
    (by simpa only [hσ,Nat.cast_ofNat,show (8:ℝ)+1=9 by norm_num] using exprDegree)
    (exprEnergy L) margin hne (by simpa only [hσ,Nat.cast_ofNat,hweights] using count)
  exact ⟨L,f,hf,by simpa only [hσ,Nat.cast_ofNat,show (8:ℝ)+1=9 by norm_num] using hd,
    hen,hfvar,by simpa only [hσ,Nat.cast_ofNat] using ht⟩

#print axioms finiteAuxiliary_log_tower
#print axioms finiteAuxiliary_four_pair_grid
#print axioms finiteAuxiliary_four_pair_kernel

end RadicalMultiplicity
