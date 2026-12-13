import FiniteAuxiliaryPatterns
import FiniteAuxiliaryDivisibility

/-! The four-pair auxiliary polynomial at the manuscript's scale.
The output jets are expressed in each pattern's pair coordinates. -/

namespace RadicalMultiplicity

open OAI.NumberTheory.ABC.Witt MvPolynomial
open scoped Classical BigOperators

noncomputable section

variable {K ν : Type} [Field K] [IsAlgClosed K] [Fintype ν] {p s : ℕ}
variable [Fact p.Prime] [NeZero s] [CharP K p]

def auxiliaryPatternOrder (A d : ℕ) : ℕ := ⌊((d:ℝ)-1-1/1000)*A⌋₊

set_option maxHeartbeats 1000000 in
/-- One polynomial serves the fixed pattern family with total degree
(9AP), individual degree at most (1.001AP), and the prescribed
divisor order on the two tuples of increments. -/
theorem finiteAuxiliary_four_pair_polynomial {A : ℕ} (hs : 2 ≤ s)
    (hlog : (2:ℝ)^400 ≤ Real.log s) (hA : 2^1000*s^4 ≤ A)
    (hp : 2000 < p) (hν : 1+2*Fintype.card ν ≤ 2^54)
    (i₀ : ν → Fin 4) (e : ν → Fin 4 → ℕ) (he : ∀ n i, e n i ≤ 2000)
    (he₀ : ∀ n, 0 < e n (i₀ n))
    (c : ν → Fin 4 → Bool → Bool → W p s K) :
    let P := p^(s-1)
    let D := A*P
    ∃ f : WP (Fin 4⊕Fin 4) s K, f ≠ 0 ∧ Deg (wt p) (9*(D:ℝ)) f ∧
      (∀ i, Deg (finiteAuxiliary_variable_weight p i) ((1+(1:ℝ)/1000)*D) f) ∧
      ∀ (n : ν) (R : Type) [CommRing R] [IsDomain R] [CharP R p] [Algebra K R]
        (G : W p s R) (_ : W.base G ≠ 0) (Y V : Fin 4 → W p s R)
        (a : AuxiliaryIncrement (Fin 4)×Fin s →₀ ℕ),
        a.sum (fun j k => p^j.2.val*k) ≤ (16*s+1)*P →
        (W.base G)^(auxiliaryPatternOrder A (∑ i, e n i)*P) ∣
          (auxiliaryJetExpression (e n) G Y V
            (map (algebraMap K R) (auxiliaryPairChart (c n) f))).coeff a := by
  intro P D
  have hs₁ : 1 ≤ s := by omega
  have hsmall : 2^46*s ≤ A := by
    refine (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by decide : 46 ≤ 1000)) ?_).trans hA
    simpa only [pow_one] using (Nat.pow_le_pow_right hs₁ (by decide : 1 ≤ 4))
  obtain ⟨L,f,hf,hd,hL,hvar,ht,htn⟩ :=
    finiteAuxiliary_four_pair_patterns (A := A) hs hlog hsmall hν i₀ e he c
  refine ⟨f,hf,hd,hvar,?_⟩
  intro n R instR instD instP instA G hg Y V a ha
  let d := ∑ i, e n i
  let b := auxiliaryPatternOrder A d
  by_cases hb : b = 0
  · simp [← show b = auxiliaryPatternOrder A (∑ i, e n i) from rfl,hb]
  have hd₀ : d ≤ 8000 := by
    calc
      _ ≤ ∑ _i : Fin 4, 2000 := Finset.sum_le_sum fun i _ => he n i
      _ = _ := by simp
  have hb₁ : (b:ℝ) ≤ ((d:ℝ)-1-1/1000)*A := by
    apply Nat.floor_le
    exact zero_le_one.trans (Nat.floor_pos.mp (Nat.pos_of_ne_zero hb))
  have hb₂ : ((b*P:ℕ):ℝ) ≤ ((d:ℝ)-1-1/1000)*A*P := by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hb₁ (Nat.cast_nonneg _)
  apply finiteAuxiliary_pattern_jet (i₀ n) (e n) (he n) (he₀ n) ((he _ _).trans_lt hp)
    G hg Y V _ a (ht n) (htn n)
  have hsum : a.sum (fun j k => ((2000+s)*p^j.2.val)*k) =
      (2000+s)*a.sum (fun j k => p^j.2.val*k) := by
    simp only [Finsupp.sum, Finset.mul_sum, mul_assoc]
  rw [hsum,← Nat.cast_sum]
  simpa only [Nat.cast_mul] using finiteAuxiliary_four_pair_jet_room hs₁ hA hd₀ ha hb₂

#print axioms finiteAuxiliary_four_pair_polynomial

end
end RadicalMultiplicity
