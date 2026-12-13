import FiniteDigitTarget

/-! Lift a target to a helper on exactly the same digit slots. -/

namespace RadicalMultiplicity

open MvPolynomial
open scoped BigOperators

set_option autoImplicit false

/-- The sparse coefficient row for the marked form in one pair. -/
def finiteDigit_markCoefficients {N r : ℕ}
    (d : Fin N → Fin r → Bool → Bool → ℤ) (ij : Fin N × Fin r) :
    Fin r ⊕ Fin r → ℤ
  | .inl j => if j = ij.2 then d ij.1 ij.2 false false else 0
  | .inr j => if j = ij.2 then d ij.1 ij.2 false true else 0

theorem finiteDigit_markCoefficients_sum {N r : ℕ} (d : Fin N → Fin r → Bool → Bool → ℤ)
    (i : Fin N) (j : Fin r) :
    (∑ l, |finiteDigit_markCoefficients d (i,j) l|) =
      |d i j false false| + |d i j false true| := by
  simp [Fintype.sum_sum_type, finiteDigit_markCoefficients, apply_ite abs]

theorem finiteDigit_pair_eval_as_row {N r : ℕ} {σ : Type}
    (d : Fin N → Fin r → Bool → Bool → ℤ)
    (x : Fin r ⊕ Fin r → MvPolynomial σ ℤ) (z : σ → ℤ) (i : Fin N) (j : Fin r) :
    eval z (finiteDigit_pairCode (d i) x (.inl j)) =
      finiteHelperLinear (finiteDigit_markCoefficients d (i,j)) (fun l => eval z (x l)) := by
  simp [finiteDigit_pairCode, finitePairValue, finiteHelperLinear, Fintype.sum_sum_type,
    finiteDigit_markCoefficients, ite_mul]

set_option maxHeartbeats 800000 in
/-- Construct a helper with the same polynomial decoding as the
target. The quotient and Bézout identities hold for the decoded helper
integers, and the labels are congruent modulo `ℓ^s`. -/
theorem finiteDigit_assemble_helper {N r s K ℓ E U F : ℕ} [NeZero N]
    {Digit : FiniteHelperPart (Fin N × Fin r) (Fin r ⊕ Fin r) N → Type}
    [∀ i, Fintype (Digit i)]
    (hℓ : 2 ≤ ℓ) (hs₀ : 0 < s) (hK : 20 ≤ K) (hs : s ≤ K) (hN : N ≤ K)
    (hU : s*2^N*U ≤ K) (hU₁ : 1 ≤ U) (hE : E ≤ U) (hF : F ≤ K^2)
    (g : Fin N → ℕ) (hcop : ∀ i, (g i).Coprime ℓ)
    (e : Fin N → Fin r → ℕ) (b : Fin N → ℕ)
    (he : ∀ i j, e i j ≤ E) (hb : ∀ i, b i ≤ U)
    (d : Fin N → Fin r → Bool → Bool → ℤ)
    (hd : ∀ i j, |d i j false false| + |d i j false true| ≤ (K:ℤ))
    (order : ∀ i, Digit i → ℕ) (count : ∀ i, Fintype.card (Digit i) ≤ F)
    (ord : ∀ i j, order i j ≤ F) (z : FiniteDigitAxis Digit → ℤ) :
    let code := finiteDigitCode order
    let x (j : Fin r ⊕ Fin r) := code (.inl j)
    let G (i : Fin N) := code (.inr (.inl i))
    let y (i : Fin N) (j : Fin r) := code (.inr (.inr (.inl (i,j))))
    let h (i : Fin N) := code (.inr (.inr (.inr i)))
    (∀ i, eval z (G i) = (g i : ℤ)) →
    (∀ i j, eval z (finiteDigit_pairCode (d i) x (.inl j)) = eval z (G i)^e i j * eval z (y i j)) →
    (∑ i, eval z (h i) * ∏ j ∈ Finset.univ.erase i, eval z (G j)^b j) = 1 →
    ∃ z' : FiniteDigitAxis Digit → ℤ,
      (∀ i, 0 < eval z' (G i)) ∧
      (∀ i j, eval z' (finiteDigit_pairCode (d i) x (.inl j)) =
        eval z' (G i)^e i j * eval z' (y i j)) ∧
      (∑ i, eval z' (h i) * ∏ j ∈ Finset.univ.erase i, eval z' (G j)^b j) = 1 ∧
      (∀ j, (ℓ:ℤ)^s ∣ z j - z' j) ∧
      (∀ j, |z' j| ≤ (ℓ:ℤ)^(K^4)) := by
  intro code x G y h hg hq hbez
  let a := (Prod.fst : Fin N × Fin r → Fin N)
  let c := finiteDigit_markCoefficients d
  let X (j : Fin r ⊕ Fin r) := eval z (x j)
  let Y (j : Fin N × Fin r) := eval z (y j.1 j.2)
  let H (i : Fin N) := eval z (h i)
  let unit (i : FiniteHelperPart (Fin N × Fin r) (Fin r ⊕ Fin r) N) := z (.some ⟨i,none⟩)
  let digit (i : FiniteHelperPart (Fin N × Fin r) (Fin r ⊕ Fin r) N) (j : Digit i) := z (.some ⟨i,some j⟩)
  have hlin (i : Fin N × Fin r) : (g (a i):ℤ)^e i.1 i.2*Y i = finiteHelperLinear (c i) X := by
    obtain ⟨i,j⟩ := i
    rw [← finiteDigit_pair_eval_as_row d x z i j, hq, hg]
  have hbe : (∑ i, H i*∏ j ∈ Finset.univ.erase i, (g j:ℤ)^b j) = 1 := by
    simpa only [hg,H] using hbez
  have hdecode (i : FiniteHelperPart (Fin N × Fin r) (Fin r ⊕ Fin r) N) :
      finiteHelperValues g X Y H i = unit i + ∑ j, digit i j*(z none)^order i j := by
    rw [← finiteDigitCode_eval]
    rcases i with i | (i | (i | i))
    · rfl
    · exact (hg i).symm
    · rfl
    · rfl
  obtain ⟨v,X',Y',H',base',unit',digit',hv,_,hq',hb',hev,hcong,hsize⟩ :=
    finiteHelper_label_at_cutoff hℓ hs₀ hK hs hN hU hU₁ hE hF g hcop a
      (fun ij => e ij.1 ij.2) b (fun ij => he ij.1 ij.2) hb X Y c H
      (fun ij => (finiteDigit_markCoefficients_sum d ij.1 ij.2).trans_le (hd ij.1 ij.2))
      hlin hbe (z none) unit digit order count ord hdecode
  let z' := finiteHelperLabel base' unit' digit'
  have he' (i) : eval z' (code i) = finiteHelperValues v X' Y' H' i := by
    exact (finiteDigitCode_at_helper order base' unit' digit' i).trans (hev i).symm
  have hx' (j) : eval z' (x j) = X' j := he' (.inl j)
  have hg' (i) : eval z' (G i) = (v i : ℤ) := he' (.inr (.inl i))
  have hy' (i) (j) : eval z' (y i j) = Y' (i,j) := he' (.inr (.inr (.inl (i,j))))
  have hh' (i) : eval z' (h i) = H' i := he' (.inr (.inr (.inr i)))
  refine ⟨z',fun i => (hg' i).symm ▸ Nat.cast_pos.mpr (hv i).1,?_,?_,?_,hsize⟩
  · intro i j
    rw [finiteDigit_pair_eval_as_row,hg',hy']
    rw [show (fun j => eval z' (x j)) = X' from funext hx']
    exact (hq' (i,j)).symm
  · simpa only [hg',hh'] using hb'
  · intro j
    have h := hcong j
    have heq : finiteHelperLabel (z none) unit digit j = z j := by
      rcases j with _ | ⟨i,_ | l⟩ <;> rfl
    rw [heq] at h
    simpa only [neg_sub] using (dvd_neg.mpr h)

#print axioms finiteDigit_assemble_helper

end RadicalMultiplicity
