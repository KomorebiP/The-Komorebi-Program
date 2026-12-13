import FiniteSplitNumerics
import RadicalMultiplicity.Bounds
import RadicalMultiplicity.EliminationBound
import Mathlib.Data.Nat.Log

/-! The six-level tower comparison for general split markings. -/

namespace RadicalMultiplicity

set_option autoImplicit false

def splitMarkingScale (r d w M : ℕ) : ℕ := splitScale r d w (Nat.clog 2 (2*M))

def splitParameterCap (r d M s A N : ℕ) : ℕ := 10^6+s+A+N+r+d+M

theorem elimination_degree_ge (a k : ℕ) : a ≤ eliminationStep^[k] a := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (Nat.le_mul_of_pos_right _ (by unfold eliminationStep; omega))

/-- Symbolic bounds for the contact parameters, the initial degree and
the logarithm of the cap, at the general split-marking cutoff. -/
theorem splitCutoff_calibration {r d w M : ℕ}
    (hr : 1 ≤ r) (hd : 3 ≤ d) (hw : 16 ≤ w) :
    let l := Nat.clog 2 (2*M)
    let v := splitMarkingScale r d w M
    let s := splitWittLength v
    let A := splitAuxiliaryDegree v s
    let N := splitPatternBudget r d w
    let Z := splitParameterCap r d M s A N
    10^6 ≤ s ∧ 10^6 ≤ Z ∧ s ≤ Z ∧ A ≤ Z ∧ N ≤ Z ∧ r ≤ Z ∧ d ≤ Z ∧ M ≤ Z ∧
    w ≤ Z ∧ 2*r+1 ≤ Z ∧ 2*splitContactBudget r d w+1 ≤ Z ∧
    splitMarginDenominator d w ≤ A ∧ 2*splitContactBudget r d w < A ∧
    Z ≤ 2^(1+2*v+2^(v^2+2)) ∧
    3+(1+2*v+2^(v^2+2))*6 < 2^(v^2+5) := by
  intro l v s A N Z
  obtain ⟨hv,hm,ht,htv,hE,hN⟩ := splitScale_input_bounds (l := l) hr hd hw
  change 32 ≤ v at hv
  change 10*(2*r) ≤ v at hm
  change splitMarginDenominator d w ≤ v at htv
  change 2*splitContactBudget r d w+1 ≤ v at hE
  change 1+2*N ≤ 2^v at hN
  let a := r+d+w+l
  have hva : v = 10^6*a^4 := rfl
  have ha : a ≤ v := by
    rw [hva]
    exact (Nat.le_pow (by decide : 0 < 4)).trans (Nat.le_mul_of_pos_left _ (by decide))
  have hvsq : 32*v ≤ v^2 := by rw [pow_two]; exact Nat.mul_le_mul_right v hv
  have hvs : (2:ℕ)^v ≤ s := by
    change 2^v ≤ 2^(2^(v^2))
    exact Nat.pow_le_pow_right (by decide) ((show v ≤ v^2 by omega).trans Nat.lt_two_pow_self.le)
  have hvs' : v ≤ s := Nat.lt_two_pow_self.le.trans hvs
  have hsM : M ≤ s := by
    have hl : l ≤ v := by dsimp only [a] at ha; omega
    exact (show M ≤ 2*M by omega).trans
      ((Nat.le_pow_clog (by decide) _).trans ((Nat.pow_le_pow_right (by decide) hl).trans hvs))
  have hs₆ : 10^6 ≤ s :=
    (show 10^6 ≤ (2:ℕ)^32 by decide).trans ((Nat.pow_le_pow_right (by decide) hv).trans hvs)
  have hN' : N ≤ s := by omega
  have hV : r+d+w ≤ v := by dsimp only [a] at ha; omega
  have hsA : 6*s ≤ A := by
    change 6*s ≤ 2^(2*v)*s^4
    exact Nat.mul_le_mul ((show 6 ≤ (2:ℕ)^3 by decide).trans
      (Nat.pow_le_pow_right (by decide) (by omega))) (Nat.le_pow (by decide))
  have hZeq : Z = 10^6+s+A+N+r+d+M := rfl
  have hZcap : Z ≤ 2*A := by omega
  have hAeq : 2*A = 2^(1+2*v+2^(v^2+2)) := by
    change 2*(2^(2*v)*((2:ℕ)^(2^(v^2)))^4) = _
    rw [show (2:ℕ)^(v^2+2) = (2:ℕ)^(v^2)*4 by rw [pow_add]; rfl,
      ← pow_mul,← pow_add,← pow_succ']
    congr 1
    omega
  have hmargin : 3+(1+2*v+2^(v^2+2))*6 < 2^(v^2+5) := by
    rw [pow_add,pow_add]
    have h : 2*v+2 ≤ (2:ℕ)^(v^2) := (show 2*v+2 ≤ v^2 by omega).trans Nat.lt_two_pow_self.le
    omega
  exact ⟨hs₆,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
    by omega,by omega,by omega,by omega,by omega,hZcap.trans_eq hAeq,hmargin⟩

/-- The eliminated polynomial degree, with any permitted chart multiplier,
lies below the target digit scale. -/
theorem elimination_degree_below_scale {a k Z L : ℕ}
    (hZ : 10^6 ≤ Z) (ha : 0 < a) (haZ : a ≤ Z^2) (hkZ : k ≤ Z^2) (hL : L ≤ Z) :
    L*eliminationStep^[k] a < 2^(2*(2^(Z^6) : ℕ)^4) := by
  let B : ℕ := 2^(Z^6)
  change _ < 2^(2*B^4)
  have hinitial : 2*a ≤ 2^(2*Z^2) :=
    (Nat.mul_le_mul_left _ haZ).trans Nat.lt_two_pow_self.le
  have hdeg := elimination_degree_double_exp ha hinitial (show k ≤ 2*Z^2 by omega)
  have h₄ : 4*Z^2 ≤ Z^6 := by
    rw [show (6:ℕ)=4+2 by decide,pow_add]
    exact Nat.mul_le_mul_right _ ((show 4 ≤ Z by omega).trans (Nat.le_pow (by decide)))
  have hb : (2:ℕ)^(2*(2*Z^2)) ≤ B := Nat.pow_le_pow_right (by decide) (by omega)
  have hL' : L ≤ 2^B := by
    have hZB : Z ≤ B := (Nat.le_pow (by decide : 0 < 6)).trans Nat.lt_two_pow_self.le
    exact hL.trans (hZB.trans Nat.lt_two_pow_self.le)
  have hB₀ : 2 ≤ B := by
    change (2:ℕ)^1 ≤ 2^(Z^6)
    have : 0 < Z^6 := by positivity
    exact Nat.pow_le_pow_right (by decide) this
  have hB₄ : B^2 ≤ B^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hB' : B < B^2 := by rw [pow_two]; nlinarith only [hB₀]
  calc
    _ ≤ 2^B*2^B := Nat.mul_le_mul hL' (hdeg.trans (Nat.pow_le_pow_right (by decide) hb))
    _ = 2^(2*B) := by rw [two_mul,pow_add]
    _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)

#print axioms splitCutoff_calibration
#print axioms elimination_degree_below_scale

end RadicalMultiplicity
