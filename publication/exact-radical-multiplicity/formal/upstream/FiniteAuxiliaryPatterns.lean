import FiniteAuxiliaryFourPair
import FiniteAuxiliarySubstitution

/-! The simultaneous coefficient conditions for the original
coordinates, the pair charts, and their normalized substitutions. -/

namespace RadicalMultiplicity

open OAI.NumberTheory.ABC.Witt MvPolynomial
open Finsupp (weight)
open scoped Classical BigOperators

noncomputable section

variable {I K : Type} {p s : ℕ} [Field K] [Fact p.Prime]

private def normalizedEquiv (i₀ : I) : AuxiliaryNormalizedVariables i₀ ≃ I⊕I where
  toFun := fun
    | none => .inl i₀
    | some (.inl i) => .inl i.val
    | some (.inr i) => .inr i
  invFun := Sum.elim (fun i => if h : i = i₀ then none else some (.inl ⟨i,h⟩))
    (fun i => some (.inr i))
  left_inv := by
    rintro (_ | (i | i))
    · simp
    · simp [i.property]
    · rfl
  right_inv := by
    rintro (i | i)
    · by_cases h : i = i₀
      · subst i; simp
      · simp [h]
    · rfl

/-- A pair change uses the two rows of its inverse matrix on each
pair. The matrix entries act as constant Witt vectors. -/
def auxiliaryPairChart (c : I → Bool → Bool → W p s K) :
    WP (I⊕I) s K →ₐ[K] WP (I⊕I) s K :=
  let row (i : I) (r : Bool) :=
    W.map C (c i r false)*wx (.inl i) + W.map C (c i r true)*wx (.inr i)
  waeval (Sum.elim (fun i => row i false) (fun i => row i true))

theorem auxiliaryPairChart_degree (c : I → Bool → Bool → W p s K)
    {d : ℝ} {f : WP (I⊕I) s K} (hd : Deg (wt p) d f) :
    Deg (wt p) d (auxiliaryPairChart c f) := by
  apply hd.waeval_wt
  have row (i : I) (r : Bool) :
      WDeg (wt p) 1
        (W.map C (c i r false)*wx (.inl i) + W.map C (c i r true)*wx (.inr i) :
          W p s (WP (I⊕I) s K)) := by
    apply WDeg.add <;> simpa only [zero_add] using WDeg.map_C.mul WDeg.wx
  rintro (i | i)
  · exact row i false
  · exact row i true

theorem auxiliaryPairChart_energy [CharP K p] (c : I → Bool → Bool → W p s K)
    {L : ℝ} {f : WP (I⊕I) s K} (hen : Deg (energy p) L f) :
    Deg (energy p) L (auxiliaryPairChart c f) := by
  apply hen.waeval_energy
  have row (i : I) (r : Bool) :
      WEnergy (energy p)
        (W.map C (c i r false)*wx (.inl i) + W.map C (c i r true)*wx (.inr i) :
          W p s (WP (I⊕I) s K)) :=
    (WEnergy.map_C.mul WEnergy.wx).add (WEnergy.map_C.mul WEnergy.wx)
  rintro (i | i)
  · exact row i false
  · exact row i true

private theorem auxiliaryTypical_rename {σ τ : Type} [Fintype σ] [Fintype τ]
    [DecidableEq σ] [DecidableEq τ] [NeZero s]
    (r : σ ≃ τ) {D δ : ℝ} {f : WP σ s K}
    (typical : ∀ x ∈ (rename (r.prodCongr (Equiv.refl (Fin s))) f).support,
      auxiliaryTypical (finiteAuxiliary_variable_weight p) D δ (auxiliaryTail x)) :
    ∀ x ∈ f.support, auxiliaryTypical (finiteAuxiliary_variable_weight p) D δ (auxiliaryTail x) := by
  let r' := r.prodCongr (Equiv.refl (Fin s))
  intro x hx i
  have hz : x.mapDomain r' ∈ (rename r' f).support := by
    rw [support_rename_of_injective r'.injective]
    exact Finset.mem_image_of_mem _ hx
  have h := typical _ hz (r i)
  have eq : weight (finiteAuxiliary_variable_weight p (r i)) (auxiliaryTail (x.mapDomain r')) =
      weight (finiteAuxiliary_variable_weight p i) (auxiliaryTail x) := by
    symm
    simp only [Finsupp.weight_eq_sum]
    apply Fintype.sum_equiv r'
    intro j
    by_cases hj : j.2 = 0
    · simp [auxiliaryTail,r',hj]
    · have hs : (r' j).2 ≠ 0 := hj
      rw [auxiliaryTail,auxiliaryTail,Finsupp.filter_apply,Finsupp.filter_apply,
        ite_eq_left hj,ite_eq_left hs,Finsupp.mapDomain_apply_of_injective r'.injective]
      simp [finiteAuxiliary_variable_weight,wt,r',r.injective.eq_iff]
  simpa only [eq] using h

set_option maxHeartbeats 1000000 in
/-- A single nonzero polynomial satisfies all three collections of
support conditions, at the four-pair numerical scales. -/
theorem finiteAuxiliary_four_pair_patterns {ν : Type} [Fintype ν] [CharP K p] [NeZero s]
    {A : ℕ} (hs : 2 ≤ s) (hlog : (2:ℝ)^400 ≤ Real.log s) (hA : 2^46*s ≤ A)
    (hν : 1+2*Fintype.card ν ≤ 2^54)
    (i₀ : ν → Fin 4) (e : ν → Fin 4 → ℕ) (he : ∀ n i, e n i ≤ 2000)
    (c : ν → Fin 4 → Bool → Bool → W p s K) :
    let D := A*p^(s-1)
    let δ := (1/(2:ℝ)^40)*(D:ℝ)/(8*8)
    ∃ (L : ℝ) (f : WP (Fin 4⊕Fin 4) s K), f ≠ 0 ∧ Deg (wt p) (9*(D:ℝ)) f ∧
      Deg (energy p) L f ∧
      (∀ i, Deg (finiteAuxiliary_variable_weight p i) ((1+(1:ℝ)/1000)*D) f) ∧
      (∀ n x, x ∈ (auxiliaryPairChart (c n) f).support →
        auxiliaryTypical (finiteAuxiliary_variable_weight p) D δ (auxiliaryTail x)) ∧
      (∀ n x, x ∈ (auxiliaryNormalized (p := p) (i₀ n) (e n) (auxiliaryPairChart (c n) f)).support →
        auxiliaryTypical (finiteAuxiliary_variable_weight p) D δ (auxiliaryTail x)) := by
  intro D δ
  let chart := fun n => auxiliaryPairChart (c n)
  let r n := (normalizedEquiv (i₀ n)).prodCongr (Equiv.refl (Fin s))
  let expr : Option (ν⊕ν) → WP (Fin 4⊕Fin 4) s K →ₗ[K] WP (Fin 4⊕Fin 4) s K :=
    fun j => j.elim LinearMap.id (Sum.elim (fun n => (chart n).toLinearMap)
      (fun n => (rename (r n)).toLinearMap.comp
        ((auxiliaryNormalized (p := p) (i₀ n) (e n)).toLinearMap.comp (chart n).toLinearMap)))
  have hc : Fintype.card (Fin 4⊕Fin 4) = 8 := by simp
  have hn : Fintype.card (Option (ν⊕ν)) ≤ 2^54 := by
    simpa only [Fintype.card_option,Fintype.card_sum,two_mul,add_comm 1] using hν
  have hbound {f : WP (Fin 4⊕Fin 4) s K} (hd : Deg (wt p) (9*(D:ℝ)) f) :
      Deg (wt p) ((18009:ℝ)*D) f :=
    hd.mono (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg D))
  obtain ⟨L,f,hf,hd,hL,hvar,ht⟩ :=
    finiteAuxiliary_four_pair_kernel hc (Fact.out : p.Prime).pos hs (C := 18009)
      (by decide) hn hlog hA expr
      (by
        intro j f hd
        rcases j with _ | (n | n)
        · exact hbound hd
        · exact auxiliaryPairChart_degree _ (hbound hd)
        · have h := finiteAuxiliary_normalized_degree (i₀ n) (e n) (he n)
            (chart n f) (auxiliaryPairChart_degree _ hd)
          have target := h.rename (j := r n) (v := wt p) (fun _ => le_rfl)
          rw [← mul_assoc,show ((2000:ℕ):ℝ)+1 = 2001 by norm_num,
            show (2001:ℝ)*9 = (18009:ℕ) by norm_num] at target
          exact target)
      (by
        intro L j f hL
        rcases j with _ | (n | n)
        · exact hL
        · exact auxiliaryPairChart_energy _ hL
        · have h := finiteAuxiliary_normalized_energy (i₀ n) (e n)
            (chart n f) (auxiliaryPairChart_energy _ hL)
          exact h.rename (fun _ => le_rfl))
  refine ⟨L,f,hf,hd,hL,hvar,fun n => ht (some (.inl n)),fun n => ?_⟩
  exact auxiliaryTypical_rename (normalizedEquiv (i₀ n)) (ht (some (.inr n)))

#print axioms finiteAuxiliary_four_pair_patterns

set_option maxHeartbeats 1000000 in
/-- Simultaneous chart and normalized support conditions for an arbitrary
number of pairs, with the dimension and concentration budgets explicit. -/
theorem finiteAuxiliary_patterns_of_margin {ν : Type} [Fintype ν] [Fintype I] [DecidableEq I] [Nonempty I]
    [CharP K p] [NeZero s] {A E : ℕ} {τ ε γ : ℝ}
    (hs : 2 ≤ s) (hA : 0 < A) (hτ : 0 < τ) (hτ' : τ ≤ 1)
    (hγ : 0 ≤ γ) (hγ' : γ ≤ 1/2)
    (i₀ : ν → I) (e : ν → I → ℕ) (he : ∀ n i, e n i ≤ E)
    (c : ν → I → Bool → Bool → W p s K) :
    let m := Fintype.card (I⊕I)
    let C := (E+1)*(m+1)
    let D := A*p^(s-1)
    let δ := τ*(D:ℝ)/(8*m)
    (m:ℝ)*τ ≤ ε →
    (s:ℝ) ≤ τ*A/(8*m) →
    6*(m:ℝ) < γ*(τ*auxiliaryHarmonic s/(8*m))^2 →
    (1+2*(Fintype.card ν:ℝ))*γ*((C:ℝ)+1)^m < (1/2:ℝ)*(τ/(2*m))^m →
    ∃ (L : ℝ) (f : WP (I⊕I) s K), f ≠ 0 ∧ Deg (wt p) (((m:ℝ)+1)*D) f ∧
      Deg (energy p) L f ∧
      (∀ i, Deg (finiteAuxiliary_variable_weight p i) ((1+ε)*D) f) ∧
      (∀ n x, x ∈ (auxiliaryPairChart (c n) f).support →
        auxiliaryTypical (finiteAuxiliary_variable_weight p) D δ (auxiliaryTail x)) ∧
      (∀ n x, x ∈ (auxiliaryNormalized (p := p) (i₀ n) (e n) (auxiliaryPairChart (c n) f)).support →
        auxiliaryTypical (finiteAuxiliary_variable_weight p) D δ (auxiliaryTail x)) := by
  intro m C D δ hε hround hspread hmargin
  let chart := fun n => auxiliaryPairChart (c n)
  let r n := (normalizedEquiv (i₀ n)).prodCongr (Equiv.refl (Fin s))
  let expr : Option (ν⊕ν) → WP (I⊕I) s K →ₗ[K] WP (I⊕I) s K :=
    fun j => j.elim LinearMap.id (Sum.elim (fun n => (chart n).toLinearMap)
      (fun n => (rename (r n)).toLinearMap.comp
        ((auxiliaryNormalized (p := p) (i₀ n) (e n)).toLinearMap.comp (chart n).toLinearMap)))
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hD : 0 < D := by dsimp only [D]; positivity
  have hC : 1 ≤ C := show 0 < (E+1)*(m+1) by positivity
  have hcap : D ≤ C*D := le_mul_of_one_le_left (Nat.zero_le D) hC
  have hbias : (s:ℝ)*(p:ℝ)^(s-1) ≤ δ := by
    dsimp only [δ,D]
    push_cast
    convert mul_le_mul_of_nonneg_right hround (show (0:ℝ) ≤ (p:ℝ)^(s-1) by positivity) using 1
    ring
  obtain ⟨L,hne,hcount⟩ := finiteAuxiliary_witt_grid (σ := I⊕I) hp hs hD hcap hτ hbias hspread
  have hbound {f : WP (I⊕I) s K} (hd : Deg (wt p) (((m:ℝ)+1)*D) f) :
      Deg (wt p) ((C:ℝ)*D) f := by
    apply hd.mono
    dsimp only [C]
    push_cast
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (by positivity) (by linarith only [Nat.cast_nonneg (α := ℝ) E]))
      (by positivity)
  have hcard : (Fintype.card (Option (ν⊕ν)):ℝ) = 1+2*(Fintype.card ν:ℝ) := by
    simp only [Fintype.card_option,Fintype.card_sum,Nat.cast_succ,Nat.cast_add]
    ring
  obtain ⟨f,hf,hd,hL,hvar,ht⟩ :=
    finiteAuxiliary_from_grid (s := s) hp hD hτ hτ' hγ hγ' (le_refl (C*D)) hε expr
      (by
        intro j f hd
        rcases j with _ | (n | n)
        · exact hbound hd
        · exact auxiliaryPairChart_degree _ (hbound hd)
        · have h := finiteAuxiliary_normalized_degree (i₀ n) (e n) (he n)
            (chart n f) (auxiliaryPairChart_degree _ hd)
          have target := h.rename (j := r n) (v := wt p) (fun _ => le_rfl)
          rw [← mul_assoc] at target
          push_cast [C]
          exact target)
      (by
        intro j f hL
        rcases j with _ | (n | n)
        · exact hL
        · exact auxiliaryPairChart_energy _ hL
        · have h := finiteAuxiliary_normalized_energy (i₀ n) (e n)
            (chart n f) (auxiliaryPairChart_energy _ hL)
          exact h.rename (fun _ => le_rfl))
      (by rw [hcard]; exact hmargin)
      hne hcount
  exact ⟨L,f,hf,hd,hL,hvar,fun n => ht (some (.inl n)),
    fun n => auxiliaryTypical_rename (normalizedEquiv (i₀ n)) (ht (some (.inr n)))⟩

#print axioms finiteAuxiliary_patterns_of_margin

end
end RadicalMultiplicity
