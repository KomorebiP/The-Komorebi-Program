import FiniteSplitNumerics
import FiniteAuxiliaryDivisibility
import FiniteAuxiliaryPatterns

/-! The simultaneous auxiliary polynomial for general split markings. -/

namespace RadicalMultiplicity

open OAI.NumberTheory.ABC.Witt MvPolynomial
open scoped BigOperators Classical

noncomputable section

variable {K ν : Type} [Field K] [IsAlgClosed K] [Fintype ν] {p : ℕ}
  [Fact p.Prime] [CharP K p]

set_option maxHeartbeats 1800000 in
/-- A nonzero polynomial satisfies the degree bounds and every two-increment
divisibility at the published split-marking scales. -/
theorem finiteAuxiliary_split_polynomial {r d w l s : ℕ} [NeZero s]
    (hr : 1 ≤ r) (hd : 3 ≤ d) (hw : 16 ≤ w)
    (hs : s = splitWittLength (splitScale r d w l))
    (hp : 2*splitContactBudget r d w < p)
    (hν : Fintype.card ν ≤ splitPatternBudget r d w)
    (i₀ : ν → Fin r) (e : ν → Fin r → ℕ)
    (he : ∀ n i, e n i ≤ 2*splitContactBudget r d w) (he₀ : ∀ n, 0 < e n (i₀ n))
    (c : ν → Fin r → Bool → Bool → W p s K) :
    let A := splitAuxiliaryDegree (splitScale r d w l) s
    let ε : ℝ := 1/splitMarginDenominator d w
    let P := p^(s-1)
    let D := A*P
    ∃ f : WP (Fin r⊕Fin r) s K, f ≠ 0 ∧ Deg (wt p) (((2*(r:ℝ))+1)*(D:ℝ)) f ∧
      (∀ i, Deg (finiteAuxiliary_variable_weight p i) ((1+ε)*D) f) ∧
      ∀ (n : ν) (R : Type) [CommRing R] [IsDomain R] [CharP R p] [Algebra K R]
        (G : W p s R) (_ : W.base G ≠ 0) (Y V : Fin r → W p s R)
        (a : AuxiliaryIncrement (Fin r)×Fin s →₀ ℕ),
        a.sum (fun j k => p^j.2.val*k) ≤ (2*(2*r)*s+1)*P →
        (W.base G)^(contactOrder A ε (∑ i, e n i)*P) ∣
          (auxiliaryJetExpression (e n) G Y V
            (map (algebraMap K R) (auxiliaryPairChart (c n) f))).coeff a := by
  intro A ε P D
  let v := splitScale r d w l
  let E := 2*splitContactBudget r d w
  let τ : ℝ := 1/2^v
  let γ : ℝ := 1/2^(v^2)
  let m := 2*r
  let C := (E+1)*(m+1)
  let δ := τ*(D:ℝ)/(8*m)
  have : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  have hm : 0 < m := by dsimp only [m]; omega
  have hm' : Fintype.card (Fin r⊕Fin r) = m := by simp [m,two_mul]
  have hmr : (m:ℝ) = 2*(r:ℝ) := by dsimp only [m]; push_cast; rfl
  have hA : A = splitAuxiliaryDegree v s := rfl
  have hnumeric := splitScale_auxiliary_margins (l := l) hr hd hw
  change _ = splitWittLength v at hs
  have bounds :
      2 ≤ s ∧ 0 < A ∧ 0 < τ ∧ τ ≤ 1 ∧ 0 ≤ γ ∧ γ ≤ 1/2 ∧
      (m:ℝ)*τ ≤ ε ∧ (s:ℝ) ≤ τ*A/(8*m) ∧
      6*(m:ℝ) < γ*(τ*auxiliaryHarmonic s/(8*m))^2 ∧
      (1+2*(splitPatternBudget r d w:ℝ))*γ*((C:ℝ)+1)^m < (1/2:ℝ)*(τ/(2*m))^m ∧
      ((E:ℝ)+s)*(2*m*s+1) ≤ ε*A/2 ∧
      2*(τ/(8*m))*((m:ℝ)*E+1) ≤ ε/2 := by rw [hA,hs]; exact hnumeric
  obtain ⟨hs₂,hA₀,hτ,hτ₁,hγ,hγ₁,hε,hround,hspread,hbudget,hinc,hdev⟩ := bounds
  have hbudget' : (1+2*(Fintype.card ν:ℝ))*γ*((C:ℝ)+1)^m < (1/2:ℝ)*(τ/(2*m))^m := by
    apply lt_of_le_of_lt _ hbudget
    have hν' : (Fintype.card ν:ℝ) ≤ splitPatternBudget r d w := by exact_mod_cast hν
    gcongr
  obtain ⟨L,f,hf,hdeg,hL,hvar,ht,htn⟩ :=
    finiteAuxiliary_patterns_of_margin (A := A) (E := E) hs₂ hA₀ hτ hτ₁ hγ hγ₁ i₀ e he c
      (by simpa only [hm'] using hε) (by simpa only [hm'] using hround)
      (by simpa only [hm'] using hspread) (by simpa only [hm',C] using hbudget')
  refine ⟨f,hf,by simpa only [hm',hmr] using hdeg,hvar,?_⟩
  intro n R instR instD instP instA G hg Y V a ha
  let k := ∑ i, e n i
  let b := contactOrder A ε k
  change (W.base G)^(b*P) ∣ _
  by_cases hb : b = 0
  · simp [hb]
  have hk : k ≤ m*E := by
    calc
      k ≤ ∑ _i : Fin r, E := Finset.sum_le_sum (fun i _ => he n i)
      _ = r*E := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (by dsimp only [m]; omega)
  have hb₁ : (b:ℝ) ≤ ((k:ℝ)-1-ε)*A := by
    apply Nat.floor_le
    exact zero_le_one.trans (Nat.floor_pos.mp (Nat.pos_of_ne_zero hb))
  have hb₂ : ((b*P:ℕ):ℝ) ≤ ((k:ℝ)-1-ε)*D := by
    rw [Nat.cast_mul]
    simpa only [D,Nat.cast_mul,mul_assoc] using
      mul_le_mul_of_nonneg_right hb₁ (Nat.cast_nonneg (α := ℝ) P)
  let j := a.sum (fun u k => p^u.2.val*k)
  have hsum : a.sum (fun u k => ((E+s)*p^u.2.val)*k) = (E+s)*j := by
    simp only [j,Finsupp.sum,Finset.mul_sum,mul_assoc]
  have hj : (j:ℝ) ≤ (2*(m:ℝ)*s+1)*P := by exact_mod_cast ha
  have hcost : ((E:ℝ)+s)*j ≤ ε*(D:ℝ)/2 := calc
    _ ≤ (((E:ℝ)+s)*(2*m*s+1))*P := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hj (by positivity)
    _ ≤ (ε*(A:ℝ)/2)*P := mul_le_mul_of_nonneg_right hinc (Nat.cast_nonneg _)
    _ = _ := by simp only [D,Nat.cast_mul]; ring
  have hdev' : 2*δ*((k:ℝ)+1) ≤ ε*(D:ℝ)/2 := by
    have hk' : (k:ℝ) ≤ (m:ℝ)*E := by exact_mod_cast hk
    have hδ : 0 ≤ δ := by dsimp only [δ]; positivity
    calc
      _ ≤ 2*δ*((m:ℝ)*E+1) :=
        mul_le_mul_of_nonneg_left (add_le_add_left hk' 1) (by positivity)
      _ = (2*(τ/(8*m))*((m:ℝ)*E+1))*(D:ℝ) := by dsimp only [δ]; ring
      _ ≤ (ε/2)*(D:ℝ) := mul_le_mul_of_nonneg_right hdev (Nat.cast_nonneg _)
      _ = _ := by ring
  apply finiteAuxiliary_pattern_jet (i₀ n) (e n) (he n) (he₀ n) ((he _ _).trans_lt hp)
    G hg Y V _ a (D := (D:ℝ)) (δ := δ)
    (by simpa only [hm'] using ht n) (by simpa only [hm'] using htn n)
  rw [hsum,← Nat.cast_sum]
  change ((b*P+(E+s)*j:ℕ):ℝ)+(D:ℝ)+2*δ ≤ ((D:ℝ)-2*δ)*k
  push_cast at *
  linarith only [hb₂,hcost,hdev']

#print axioms finiteAuxiliary_split_polynomial

end
end RadicalMultiplicity
