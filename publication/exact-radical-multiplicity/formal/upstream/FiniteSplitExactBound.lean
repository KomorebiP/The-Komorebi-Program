import FiniteSplitFailureResidue
import FiniteSplitCompletion

/-! The exceptional degree for arbitrary primitive split markings. -/

namespace RadicalMultiplicity

open MvPolynomial SplitPoint
open OAI.NumberTheory.ABC.Zero (jump)
open scoped BigOperators Classical

set_option autoImplicit false

set_option maxHeartbeats 2500000 in
private theorem split_exceptionalEquation_of_patterns {r d w M N : ℕ} [NeZero r] [NeZero d] [NeZero N]
    (hd : 3 ≤ d) (hw : 16 ≤ w) (hM : 2 ≤ M) (marking : SplitMarking d M)
    (pattern : Fin N ≃ SplitContactPattern r d (splitContactBudget r d w)) :
    ∃ q : MvPolynomial (Fin r × Fin 2) ℚ, q ≠ 0 ∧
      q.totalDegree < tower 6 ((splitMarkingScale r d w M)^2+5) ∧
      (∃ degree, IsSeparatelyHomogeneous q degree) ∧
      ∀ t : Fin r → SplitPoint marking,
        logRadical t < ((d:ℝ)-2-1/(w:ℝ))*jointHeight t →
        eval (fun ij => (splitPairCoordinates t ij : ℚ)) q = 0 := by
  let v := splitMarkingScale r d w M
  let s := splitWittLength v
  let A := splitAuxiliaryDegree v s
  let Z := splitParameterCap r d M s A (splitPatternBudget r d w)
  let B : ℕ := 2^(Z^6)
  let K : ℕ := 2^(2*B^4)
  let X := K^6*B
  let H : ℕ := 2^(2*X^2)
  let cap : ℕ := 2^(2*H)
  let D := jump^[(2*r)*(s-1)] ((2*r+1)*A)
  let L := d^r*D
  let bad (t : Fin r → SplitPoint marking) := logRadical t < ((d:ℝ)-2-1/(w:ℝ))*jointHeight t
  let i₀ : Fin r := ⟨0,Nat.pos_of_ne_zero (NeZero.ne r)⟩
  have hc := splitCutoff_calibration (M := M) (Nat.pos_of_ne_zero (NeZero.ne r)) hd hw
  obtain ⟨hs,hZ,hsZ,hAZ,hNZ,hrZ,hdZ,hMZ,hwZ,hmZ,hEZ,hA,hEA,hZpow,hZexp⟩ := hc
  have hL : L < K := by
    have hjump : jump = eliminationStep := by funext a; unfold jump eliminationStep; ring
    change d^r*jump^[(2*r)*(s-1)] ((2*r+1)*A) < K
    rw [hjump]
    apply elimination_degree_below_scale hZ
    · have : 0 < A := (Nat.zero_le _).trans_lt hEA
      positivity
    · rw [pow_two]
      exact Nat.mul_le_mul hmZ hAZ
    · rw [pow_two]
      exact Nat.mul_le_mul (by omega) ((Nat.sub_le ..).trans hsZ)
    · refine le_trans ?_ hNZ
      unfold splitPatternBudget
      exact Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (by positivity)) _
  have hMH : 1 ≤ M := by omega
  have hH₀ : 0 < H := by dsimp only [H]; positivity
  have hX₀ : 0 < X := by dsimp only [X,K,B]; positivity
  have hhigh (t : Fin r → SplitPoint marking) (ht : cap < (t i₀).heightMax) :
      (2:ℝ)^(X^2) < jointHeight t := by
    have hlog := Real.log_lt_log (by dsimp only [cap]; positivity)
      (by exact_mod_cast ht : (cap:ℝ) < (t i₀).heightMax)
    have hhalf : (1/2:ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
    have hheight : (H:ℝ) ≤ Real.log (cap:ℝ) := by
      have hlogCap : Real.log (cap:ℝ) = ((2*H:ℕ):ℝ)*Real.log 2 := by
        change Real.log (((2:ℕ)^(2*H):ℕ):ℝ) = _
        rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
      rw [hlogCap,Nat.cast_mul,Nat.cast_ofNat]
      nlinarith only [mul_le_mul_of_nonneg_right hhalf (Nat.cast_nonneg (α := ℝ) H)]
    have hstep : (2:ℝ)^(X^2) < (H:ℝ) := by
      have hp : 0 < X^2 := by positivity
      exact_mod_cast (Nat.pow_lt_pow_right (by decide : 1 < 2) (show X^2 < 2*X^2 by omega))
    exact (hstep.trans_le hheight).trans (hlog.trans_le
      (Finset.single_le_sum (f := fun j => (t j).height)
        (fun j _ => Real.log_nonneg (Nat.one_le_cast.mpr (t j).heightMax_pos))
        (Finset.mem_univ i₀)))
  have hh := split_high_of_chart_residues (D := D) marking hMH
    (fun t => bad t ∧ cap < (t i₀).heightMax) Subtype.val (fun p : FiniteResiduePrime D => FiniteResidueField p)
    (finiteResidue_primes_unbounded D) (by
      intro c
      obtain ⟨f,hf,hd',hv⟩ := finiteSplit_residues_of_high_failures hd hw hMH (rfl : s = _) marking c pattern
      refine ⟨f,hf,hd',?_⟩
      intro t ht hchart q
      exact hv t (fun i => (q i).val+1) (hhigh t ht.2) ht.1 hchart
        (fun _ => Nat.succ_pos _) (fun i => (Nat.succ_le_of_lt (q i).isLt).trans hL))
  obtain ⟨q,hq,hqd,hqh,hqv⟩ := hh
  obtain ⟨P,hP,hPd,hPh,hPv⟩ := split_complete_of_high (cap := cap) bad
    ⟨q,hq,hqd,hqh,fun t hf hl => hqv t ⟨hf,hl⟩⟩
  have hKX : K ≤ X := by
    dsimp only [X]
    exact (Nat.le_pow (by decide : 0 < 6)).trans (Nat.le_mul_of_pos_right _ (by dsimp [B]; positivity))
  have hXH : X ≤ H := by
    dsimp only [H]
    exact (show X ≤ 2*X^2 from (Nat.le_pow (by decide : 0 < 2)).trans (by omega)).trans
      Nat.lt_two_pow_self.le
  have hb : (2*cap+1)^2 ≤ (2:ℕ)^(4*H+4) := calc
    _ ≤ (4*cap)^2 := Nat.pow_le_pow_left (by
      have : 0 < cap := by dsimp only [cap]; positivity
      omega) _
    _ = _ := by dsimp only [cap]; rw [show (4:ℕ)=2^2 by decide,← pow_add,← pow_mul]; congr 1; omega
  have hd₀ : L+(2*cap+1)^2 < (2:ℕ)^(8*H) := by
    calc
      _ ≤ 2*2^(4*H+4) := by
        have hH' : H ≤ (2:ℕ)^(4*H+4) := (show H ≤ 4*H+4 by omega).trans Nat.lt_two_pow_self.le
        have h := hL.le.trans (hKX.trans (hXH.trans hH'))
        omega
      _ = 2^(4*H+5) := (pow_succ' (2:ℕ) (4*H+4)).symm
      _ < _ := by
        have hH₂ : 2 ≤ H := by
          change (2:ℕ)^1 ≤ 2^(2*X^2)
          exact Nat.pow_le_pow_right (by decide) (by positivity : 0 < 2*X^2)
        exact Nat.pow_lt_pow_right (by decide) (by omega)
  have htower : (2:ℕ)^(8*H) < tower 6 (v^2+5) :=
    finite_threshold_below_tower_of_exponent Z (v^2+5) (1+2*v+2^(v^2+2)) (by positivity) hZpow hZexp
  exact ⟨P,hP,(hPd.trans_lt hd₀).trans htower,hPh,hPv⟩

/-- The general six-level exceptional degree for split markings. -/
theorem split_exceptionalEquation {r d w M : ℕ} (hr : 1 ≤ r) (hd : 3 ≤ d)
    (hw : 16 ≤ w) (hM : 2 ≤ M) (marking : SplitMarking d M) :
    ∃ q : MvPolynomial (Fin r × Fin 2) ℚ, q ≠ 0 ∧
      q.totalDegree < tower 6 ((splitMarkingScale r d w M)^2+5) ∧
      (∃ degree, IsSeparatelyHomogeneous q degree) ∧
      ∀ t : Fin r → SplitPoint marking,
        logRadical t < ((d:ℝ)-2-1/(w:ℝ))*jointHeight t →
        eval (fun ij => (splitPairCoordinates t ij : ℚ)) q = 0 := by
  letI : NeZero r := ⟨by omega⟩
  letI : NeZero d := ⟨by omega⟩
  let Pattern := SplitContactPattern r d (splitContactBudget r d w)
  have : Nonempty Pattern := ⟨splitDefaultPattern (split_contactBudget_pos (by omega : 1 ≤ w))⟩
  let n := Fintype.card Pattern
  letI : NeZero n := ⟨Fintype.card_pos.ne'⟩
  exact split_exceptionalEquation_of_patterns hd hw hM marking (Fintype.equivFin Pattern).symm

#print axioms split_exceptionalEquation

end RadicalMultiplicity
