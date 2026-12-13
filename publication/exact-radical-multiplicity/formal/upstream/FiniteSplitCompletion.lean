import FiniteDigitChart
import RadicalMultiplicity.SplitCharts
import RadicalMultiplicity.AdditionCharts

/-! Descend the chart residue equations and attach the finite height box. -/

namespace RadicalMultiplicity

open MvPolynomial SplitPoint
open scoped BigOperators Classical

noncomputable section

set_option autoImplicit false

private def pairAxis (r : ℕ) : Fin r⊕Fin r ≃ Fin r × Fin 2 where
  toFun := Sum.elim (fun i => (i,0)) (fun i => (i,1))
  invFun a := if a.2 = 0 then .inl a.1 else .inr a.1
  left_inv := by rintro (i | i) <;> simp
  right_inv := by rintro ⟨i,j⟩; fin_cases j <;> simp

def splitPairCoordinates {r d M : ℕ} {B : SplitMarking d M}
    (t : Fin r → SplitPoint B) (j : Fin r × Fin 2) : ℤ :=
  if j.2 = 0 then (t j.1).a else (t j.1).c

private def pullback {r : ℕ} {K : Type} [Field K] (T : Fin r → Bool → Bool → ℤ) :
    MvPolynomial (Fin r⊕Fin r) K →ₐ[K] MvPolynomial (Fin r⊕Fin r) K :=
  aeval (finitePairValue (fun i a b => C (T i a b : K)) X)

private theorem pullback_injective {r : ℕ} {K : Type} [Field K]
    (T : Fin r → Bool → Bool → ℤ)
    (hT : ∀ i, T i false false*T i true true-T i false true*T i true false = 1) :
    Function.Injective (pullback (K := K) T) := by
  let S := finitePairAdjugate T
  have hS (i) : S i false false*S i true true-S i false true*S i true false = 1 := by
    simp only [S,finitePairAdjugate]
    linear_combination hT i
  have he (i a b) : finitePairAdjugate S i a b = T i a b := by
    cases a <;> cases b <;> simp [S,finitePairAdjugate]
  let R := MvPolynomial (Fin r⊕Fin r) K
  let φ : ℤ →+* R := (C : K →+* R).comp (Int.castRingHom K)
  have hleft : (pullback (K := K) S).comp (pullback T) = AlgHom.id K _ := by
    apply algHom_ext
    intro j
    have eq := congrFun (finitePairAdjugate_inverse φ S hS (X : Fin r⊕Fin r → R)) j
    have heq : (fun i a b => φ (finitePairAdjugate S i a b)) = fun i a b => C (T i a b : K) := by
      funext i a b
      rw [he]
      rfl
    rw [heq] at eq
    cases j <;> simpa only [pullback,AlgHom.comp_apply,aeval_X,aeval_C,aeval_def,
      finitePairValue,Sum.elim_inl,Sum.elim_inr,map_add,map_mul,AlgHom.id_apply,φ,
      RingHom.comp_apply,Int.coe_castRingHom,algebraMap_eq, eval₂_X, eval₂_C] using eq
  exact (show Function.LeftInverse (pullback (K := K) S) (pullback T) from
    fun p => DFunLike.congr_fun hleft p).injective

private theorem pullback_degree {r : ℕ} {K : Type} [Field K]
    (T : Fin r → Bool → Bool → ℤ) (p : MvPolynomial (Fin r⊕Fin r) K) :
    (pullback T p).totalDegree ≤ p.totalDegree := by
  unfold pullback
  apply degree_aeval_linear
  have h (j : Fin r) (b : Bool) :
      (C (T j b false : K)*X (.inl j)+C (T j b true : K)*X (.inr j) :
        MvPolynomial (Fin r⊕Fin r) K).totalDegree ≤ 1 := by
    apply totalDegree_add .. |>.trans
    apply max_le
    · exact (totalDegree_mul ..).trans (by simp only [totalDegree_C,totalDegree_X,zero_add,le_refl])
    · exact (totalDegree_mul ..).trans (by simp only [totalDegree_C,totalDegree_X,zero_add,le_refl])
  rintro (j | j)
  · exact h j false
  · exact h j true

private theorem pullback_eval {r : ℕ} {K : Type} [Field K]
    (T : Fin r → Bool → Bool → ℤ) (x : Fin r⊕Fin r → K)
    (p : MvPolynomial (Fin r⊕Fin r) K) :
    eval x (pullback T p) = eval (finitePairValue (fun i a b => (T i a b:K)) x) p := by
  change aeval x (aeval (finitePairValue (fun i a b => C (T i a b : K)) X) p) = _
  rw [comp_aeval_apply,← aeval_eq_eval]
  apply congrArg (fun z : Fin r⊕Fin r → K => aeval z p)
  funext j
  cases j <;> simp [finitePairValue]

set_option maxHeartbeats 2000000 in
/-- Assemble one separately homogeneous rational equation from the
residue families on all charts, without excluding zero denominators. -/
theorem split_high_of_chart_residues {r d M D : ℕ} {κ : Type*} [NeZero d]
    (B : SplitMarking d M) (hM : 1 ≤ M) (high : (Fin r → SplitPoint B) → Prop)
    (index : κ → ℕ) (K : κ → Type) [∀ p, Field (K p)] [∀ p, CharP (K p) (index p)]
    (unbounded : ∀ n, ∃ p, n ≤ index p)
    (chart_residues : ∀ c : Fin r → Fin d,
      ∃ f : ∀ p, MvPolynomial (Fin r⊕Fin r) (K p), (∀ p, f p ≠ 0) ∧
        (∀ p, (f p).totalDegree ≤ D) ∧
        ∀ t, high t → (∀ i, c i = (t i).minimal) →
          ∀ s : Fin r → Fin (d^r*D+1), ∃ n, ∀ p, n ≤ index p →
            eval (fun j => (scaledChart hM t c (fun i => (s i).val+1) j : K p)) (f p) = 0) :
    ∃ q : MvPolynomial (Fin r × Fin 2) ℚ, q ≠ 0 ∧ q.totalDegree ≤ d^r*D ∧
      (∃ w, IsSeparatelyHomogeneous q w) ∧
      ∀ t, high t → eval (fun j => (splitPairCoordinates t j : ℚ)) q = 0 := by
  choose f hf hd hv using chart_residues
  let T (c : Fin r → Fin d) (i : Fin r) := B.chart hM (c i)
  let F (p : κ) := ∏ c, pullback (T c) (f c p)
  let x (t : {t : Fin r → SplitPoint B // high t}) := splitPairCoordinates t.val
  have hn (p) : F p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun c _ hc => hf c p
    (pullback_injective (T c) (fun i => B.chart_det hM (c i)) (by simpa only [map_zero] using hc))
  have hdeg (p) : (F p).totalDegree ≤ d^r*D := by
    refine (totalDegree_finsetProd ..).trans ?_
    calc
      _ ≤ ∑ _c : Fin r → Fin d, D :=
        Finset.sum_le_sum fun c _ => (pullback_degree (T c) (f c p)).trans (hd c p)
      _ = _ := by simp
  let G (p : κ) := rename (pairAxis r) (F p)
  obtain ⟨Q,hQ,hQd,hQh,hQv⟩ := homogeneous_of_eventual_scaled_residues x index K G unbounded
    (fun p he => hn p ((rename_injective _ (pairAxis r).injective) (by simpa only [map_zero] using he)))
    (fun p => (totalDegree_rename_le _ _).trans (hdeg p)) (by
      intro t s
      let c i := (t.val i).minimal
      obtain ⟨n,hn⟩ := hv c t.val t.property (fun _ => rfl) s
      refine ⟨n,fun p hp => ?_⟩
      dsimp only [G]
      rw [eval_rename,show F p = ∏ c, pullback (T c) (f c p) from rfl,map_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ c)
      rw [pullback_eval]
      have eq :
          finitePairValue (fun i a b => (T c i a b : K p))
            ((fun ij => ((s ij.1).val+1 : K p)*(x t ij : K p)) ∘ (pairAxis r)) =
          fun j => (scaledChart hM t.val c (fun i => (s i).val+1) j : K p) := by
        funext j
        rcases j with j | j
        · change _ = (((((s j).val+1 : ℤ))*((t.val j).chartValue hM (c j) false) : ℤ) : K p)
          simp [finitePairValue,x,T,chartValue,splitPairCoordinates,pairAxis,Function.comp_def]
          ring
        · change _ = (((((s j).val+1 : ℤ))*((t.val j).chartValue hM (c j) true) : ℤ) : K p)
          simp [finitePairValue,x,T,chartValue,splitPairCoordinates,pairAxis,Function.comp_def]
          ring
      rw [eq]
      exact hn p hp)
  exact ⟨Q,hQ,hQd,hQh,fun t ht => hQv ⟨t,ht⟩⟩

#print axioms split_high_of_chart_residues

private abbrev HeightBox (cap : ℕ) :=
  {ab : Fin (2*cap+1) × Fin (2*cap+1) //
    (ab.1.val:ℤ) ≠ (cap:ℤ) ∨ (ab.2.val:ℤ) ≠ (cap:ℤ)}

private def boxLinear {r cap : ℕ} (i : Fin r) (ab : HeightBox cap) :
    MvPolynomial (Fin r × Fin 2) ℚ :=
  C ((ab.val.2.val:ℚ)-cap)*X (i,0) - C ((ab.val.1.val:ℚ)-cap)*X (i,1)

private def splitLowFactor {r : ℕ} (i : Fin r) (cap : ℕ) : MvPolynomial (Fin r × Fin 2) ℚ :=
  ∏ ab : HeightBox cap, boxLinear i ab

private theorem boxLinear_ne_zero {r cap : ℕ} (i : Fin r) (ab : HeightBox cap) :
    boxLinear i ab ≠ 0 := by
  intro hz
  let f (j : Fin 2) (k : Fin r × Fin 2) : ℚ := if k.2 = j then 1 else 0
  have a := congrArg (eval (f 1)) hz
  have b := congrArg (eval (f 0)) hz
  simp [boxLinear, f, show (0:Fin 2) ≠ 1 by decide, show (1:Fin 2) ≠ 0 by decide] at a b
  exact ab.property.elim (fun ha => ha (by exact_mod_cast (sub_eq_zero.mp a).symm))
    (fun hb => hb (by exact_mod_cast sub_eq_zero.mp b))

private theorem boxLinear_homogeneous {r cap : ℕ} (i : Fin r) (ab : HeightBox cap) :
    (boxLinear i ab).IsWeightedHomogeneous pairWeight (Finsupp.single i 1) := by
  have hx (j : Fin 2) : (X (R := ℚ) (i,j)).IsWeightedHomogeneous pairWeight
      (Finsupp.single i 1) := by simpa only [pairWeight] using
        (isWeightedHomogeneous_X (R := ℚ) pairWeight (i,j))
  exact ((hx 0).C_mul _).sub ((hx 1).C_mul _)

private theorem splitLowFactor_degree {r : ℕ} (i : Fin r) (cap : ℕ) :
    (splitLowFactor i cap).totalDegree ≤ (2*cap+1)^2 := by
  unfold splitLowFactor
  refine (totalDegree_finsetProd ..).trans ?_
  calc
    _ ≤ ∑ _ab : HeightBox cap, 1 := by
      apply Finset.sum_le_sum
      intro ab _
      unfold boxLinear
      refine (totalDegree_sub ..).trans (max_le ?_ ?_)
      · exact (totalDegree_mul ..).trans (by simp only [totalDegree_C,totalDegree_X,zero_add,le_refl])
      · exact (totalDegree_mul ..).trans (by simp only [totalDegree_C,totalDegree_X,zero_add,le_refl])
    _ = Fintype.card (HeightBox cap) := by simp
    _ ≤ _ := by
      simpa only [Fintype.card_prod,Fintype.card_fin,pow_two] using
        (Fintype.card_le_of_injective Subtype.val (Subtype.val_injective (p := fun
          (ab : Fin (2*cap+1) × Fin (2*cap+1)) =>
            (ab.1.val:ℤ) ≠ (cap:ℤ) ∨ (ab.2.val:ℤ) ≠ (cap:ℤ))))

private theorem splitLowFactor_vanishes {r d M cap : ℕ} {B : SplitMarking d M}
    (i : Fin r) (t : Fin r → SplitPoint B) (ht : (t i).heightMax ≤ cap) :
    eval (fun j => (splitPairCoordinates t j : ℚ)) (splitLowFactor i cap) = 0 := by
  have ha : -(cap:ℤ) ≤ (t i).a ∧ (t i).a ≤ cap :=
    abs_le.mp (by simpa only [← Int.abs_eq_natAbs] using
      (Int.ofNat_le.mpr ((le_max_left ..).trans ht)))
  have hc : -(cap:ℤ) ≤ (t i).c ∧ (t i).c ≤ cap :=
    abs_le.mp (by simpa only [← Int.abs_eq_natAbs] using
      (Int.ofNat_le.mpr ((le_max_right ..).trans ht)))
  let a : Fin (2*cap+1) := ⟨((t i).a+cap).toNat,by omega⟩
  let b : Fin (2*cap+1) := ⟨((t i).c+cap).toNat,by omega⟩
  have ha' : (a.val:ℤ)-(cap:ℤ) = (t i).a := by dsimp only [a]; omega
  have hb' : (b.val:ℤ)-(cap:ℤ) = (t i).c := by dsimp only [b]; omega
  have hn : (a.val:ℤ) ≠ cap ∨ (b.val:ℤ) ≠ cap := by
    by_contra! h
    have he := (t i).heightMax_pos
    have hza : (t i).a = 0 := by omega
    have hzc : (t i).c = 0 := by omega
    simp [SplitPoint.heightMax,hza,hzc] at he
  let ab : HeightBox cap := ⟨(a,b),hn⟩
  have ha'' : (a.val:ℚ)-(cap:ℚ) = ((t i).a:ℚ) := by exact_mod_cast ha'
  have hb'' : (b.val:ℚ)-(cap:ℚ) = ((t i).c:ℚ) := by exact_mod_cast hb'
  rw [splitLowFactor,map_prod]
  apply Finset.prod_eq_zero (i := ab) (Finset.mem_univ _)
  simp [boxLinear,ab,splitPairCoordinates,ha'',hb'',show (1:Fin 2) ≠ 0 by decide,mul_comm]

/-- Complete a high-cut equation by multiplying by the homogeneous
linear forms representing the finite box on the first pair. -/
theorem split_complete_of_high {r d M cap D : ℕ} {B : SplitMarking d M} [NeZero r]
    (bad : (Fin r → SplitPoint B) → Prop)
    (high : ∃ q : MvPolynomial (Fin r × Fin 2) ℚ, q ≠ 0 ∧ q.totalDegree ≤ D ∧
      (∃ w, IsSeparatelyHomogeneous q w) ∧
      ∀ t, bad t → cap < (t ⟨0,Nat.pos_of_ne_zero (NeZero.ne r)⟩).heightMax →
        eval (fun j => (splitPairCoordinates t j : ℚ)) q = 0) :
    ∃ q : MvPolynomial (Fin r × Fin 2) ℚ, q ≠ 0 ∧ q.totalDegree ≤ D+(2*cap+1)^2 ∧
      (∃ w, IsSeparatelyHomogeneous q w) ∧
      ∀ t, bad t → eval (fun j => (splitPairCoordinates t j : ℚ)) q = 0 := by
  obtain ⟨q,hq,hd,⟨w,hw⟩,hv⟩ := high
  let i : Fin r := ⟨0,Nat.pos_of_ne_zero (NeZero.ne r)⟩
  have hlow : splitLowFactor i cap ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun ab _ => boxLinear_ne_zero i ab
  have hom : ∃ u, IsSeparatelyHomogeneous (q*splitLowFactor i cap) u := by
    refine ⟨w+∑ _ : HeightBox cap, Finsupp.single i 1, separatelyHomogeneous_iff_weighted.mpr ?_⟩
    exact (separatelyHomogeneous_iff_weighted.mp hw).mul
      (IsWeightedHomogeneous.prod _ _ _ (fun ab _ => boxLinear_homogeneous i ab))
  refine ⟨q*splitLowFactor i cap,mul_ne_zero hq hlow,
    (totalDegree_mul ..).trans (Nat.add_le_add hd (splitLowFactor_degree i cap)),hom,?_⟩
  intro t ht
  rw [map_mul]
  rcases le_or_gt (t i).heightMax cap with h | h
  · rw [splitLowFactor_vanishes i t h,mul_zero]
  · rw [hv t ht h,zero_mul]

#print axioms split_complete_of_high

end
end RadicalMultiplicity
