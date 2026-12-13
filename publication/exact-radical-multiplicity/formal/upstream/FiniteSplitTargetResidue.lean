import FiniteDigitTargetResidue
import FiniteSplitAuxiliary
import FiniteSplitCutoffNumerics

/-! The eventual residue equation for a sized split-marking target at
the manuscript's general cutoff. -/

namespace RadicalMultiplicity

open MvPolynomial OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.ABC.Zero (jump)
open scoped BigOperators Classical
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

set_option autoImplicit false

set_option maxHeartbeats 2300000 in
/-- With fixed marking charts and pattern orders, one elimination
polynomial per prime serves all split-marked digit targets that satisfy
the size and saving inequalities. The helper labels and their
certificates are constructed in the proof. -/
theorem finiteSplit_residue_of_sized_target {r d w M N s : ℕ}
    [NeZero r] [NeZero N] [NeZero s]
    (hd : 3 ≤ d) (hw : 16 ≤ w)
    (hs : s = splitWittLength (splitMarkingScale r d w M))
    (hN : N ≤ splitPatternBudget r d w)
    (i₀ : Fin N → Fin r) (e : Fin N → Fin r → ℕ)
    (he : ∀ i j, e i j ≤ 2*splitContactBudget r d w)
    (he₀ : ∀ i, 0 < e i (i₀ i))
    (matrix : Fin N → Fin r → Bool → Bool → ℤ)
    (det : ∀ i j, matrix i j false false*matrix i j true true-
      matrix i j false true*matrix i j true false = 1)
    (hcoeff : ∀ i j, |matrix i j false false|+|matrix i j false true| ≤ 4*(M:ℤ)^2) :
    let v := splitMarkingScale r d w M
    let A := splitAuxiliaryDegree v s
    let Z := splitParameterCap r d M s A (splitPatternBudget r d w)
    let ε : ℝ := 1/splitMarginDenominator d w
    let b (i : Fin N) := contactOrder A ε (∑ j, e i j)
    let D := jump^[(2*r)*(s-1)] ((2*r+1)*A)
    let B₀ : ℕ := 2^(Z^6)
    let K : ℕ := 2^(2*B₀^4)
    let X := K^6*B₀
    let C : ℕ := Z^20
    let F := K*Z^8
    ∃ B : ∀ p : FiniteResiduePrime D, MvPolynomial (Fin r⊕Fin r) (FiniteResidueField p),
      (∀ p, B p ≠ 0) ∧ (∀ p, (B p).totalDegree ≤ D) ∧
      ∀ {Digit : FiniteHelperPart (Fin N×Fin r) (Fin r⊕Fin r) N → Type}
        [∀ i, Fintype (Digit i)] [Fintype (FiniteDigitAxis Digit)] [DecidableEq (FiniteDigitAxis Digit)]
        (order : ∀ i, Digit i → ℕ) (z : FiniteDigitAxis Digit → ℤ) (H D₀ : ℝ) (g : Fin N → ℕ),
        let Hₒ := ((C:ℝ)+1)*H
        let code := finiteDigitCode order
        let x (j : Fin r⊕Fin r) := code (.inl j)
        let G (i : Fin N) := code (.inr (.inl i))
        let y (i : Fin N) (j : Fin r) := code (.inr (.inr (.inl (i,j))))
        let h (i : Fin N) := code (.inr (.inr (.inr i)))
        let m₀ := ∏ i, (G i)^b i
        (2:ℝ)^(X^2) < Hₒ → 8*(K:ℝ)^3 ≤ H → 2000*((K:ℝ)*C+1) ≤ H → 1 ≤ D₀ → D₀ ≤ C →
        (∀ i, 0 < g i ∧ eval z (G i) = (g i : ℤ)) →
        Real.log ((∏ i, g i : ℕ) : ℝ) ≤ 4*Hₒ →
        (∀ i, Fintype.card (Digit i) ≤ F) → (∀ i j, order i j ≤ F) →
        Fintype.card (FiniteDigitAxis Digit) ≤ F → (∀ i, (code i).totalDegree ≤ K*Z^5) →
        (∑ i, b i) ≤ Z^3 → m₀.totalDegree ≤ K*C → ‖m₀‖ ≤ (F:ℝ)^(∑ i, b i) →
        D₀*H ≤ Real.log |(eval z m₀:ℝ)| →
        (∀ j, |(z j:ℝ)|+1 ≤ 3*Real.exp (H/K)) →
        (1+ε)*(A:ℝ)*∑ j, ((x j).totalDegree:ℝ) ≤ K*(D₀-1) →
        (∀ i j, eval z (finiteDigit_pairCode (matrix i) x (.inl j)) =
          (eval z (G i))^e i j * eval z (y i j)) →
        (∑ i, eval z (h i) * ∏ j ∈ Finset.univ.erase i, (eval z (G j))^b j) = 1 →
        ∃ n, ∀ p : FiniteResiduePrime D, n ≤ p.val →
          eval (fun j => (eval z (x j) : FiniteResidueField p)) (B p) = 0 := by
  subst s
  intro v A Z ε b D B₀ K X C F
  have hr : 1 ≤ r := Nat.pos_of_ne_zero (NeZero.ne r)
  have calib := splitCutoff_calibration (M := M) hr hd hw
  obtain ⟨hs₆,hZ,hsZ,hAZ,hNZ,_,_,hMZ,_,hrZ,hEZ,_,hEA,_,_⟩ := calib
  have hN' : N ≤ Z := hN.trans hNZ
  have hcoeff' (i j) : |matrix i j false false| + |matrix i j false true| ≤ 4*(Z:ℤ)^2 := by
    have hMZ' : (M:ℤ) ≤ Z := Int.ofNat_le.mpr hMZ
    exact (hcoeff i j).trans (by gcongr)
  let E := 2*splitContactBudget r d w
  have hAux (p : FiniteResiduePrime D) :
      FiniteDigitAuxiliary (p := p.val) (s := splitWittLength v) (K := FiniteResidueField p) A ε e b matrix := by
    have hD : E < D := by
      have eq : jump = eliminationStep := by funext a; unfold jump eliminationStep; ring
      dsimp only [D]
      rw [eq]
      change E < eliminationStep^[(2*r)*(splitWittLength v-1)] ((2*r+1)*A)
      refine lt_of_lt_of_le ?_ (elimination_degree_ge _ _)
      have h₁ : E < A := hEA
      exact h₁.trans_le (Nat.le_mul_of_pos_left _ (by positivity))
    have hp : E < p.val := hD.trans ((le_max_left ..).trans_lt p.property.2.1)
    unfold FiniteDigitAuxiliary
    apply finiteAuxiliary_split_polynomial (K := FiniteResidueField p) (l := Nat.clog 2 (2*M))
      hr hd hw rfl hp (by simpa only [Fintype.card_fin] using hN) i₀ e he he₀
  exact finiteDigit_residue_of_sized_auxiliary hs₆ hN' hZ hAZ hsZ hrZ hEZ e he b matrix det hcoeff' hAux

#print axioms finiteSplit_residue_of_sized_target

end RadicalMultiplicity
