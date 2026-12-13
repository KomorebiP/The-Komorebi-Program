import FiniteDigitWeights
import FiniteAuxiliaryJet
import OAI.NumberTheory.ABC.Witt.TranslateBounds

/-! Extract an invariant derivative, substitute the marked
differences of the digit polynomials, and glue its quotients. -/

namespace RadicalMultiplicity

open OAI.NumberTheory.ABC.Witt MvPolynomial
open Finsupp (weight)
open scoped Classical BigOperators

noncomputable section

private def splitAuxiliarySlots (J : Type) (s : ℕ) :
    AuxiliaryIncrement J×Fin s ≃ ((J⊕J)×Fin s) ⊕ (J×Fin s) :=
  (Equiv.sumProdDistrib J (J⊕J) (Fin s)).trans (Equiv.sumComm _ _)

private theorem auxiliary_weight_rename {J : Type} [Fintype J] {s : ℕ} (w : Fin s → ℝ)
    (m : AuxiliaryIncrement J×Fin s →₀ ℕ) :
    weight (Sum.elim (w ∘ Prod.snd) (w ∘ Prod.snd))
      (m.mapDomain (splitAuxiliarySlots J s)) = weight (w ∘ Prod.snd) m := by
  let e := splitAuxiliarySlots J s
  simp only [Finsupp.weight_eq_sum]
  symm
  apply Fintype.sum_equiv e
  intro j
  rw [Finsupp.mapDomain_apply_of_injective e.injective]
  rcases j with ⟨i,j⟩
  cases i <;> rfl

variable {J σ K : Type} [Field K] [Fintype J] {p s : ℕ} [Fact p.Prime] [NeZero s]

def finiteDigit_derivativeIncrement (T : WP (AuxiliaryIncrement J) s (WP σ s K))
    (α : (J⊕J)×Fin s →₀ ℕ) : WP J s (WP σ s K) :=
  coeffL α (rename (splitAuxiliarySlots J s) T)

theorem finiteDigit_derivativeIncrement_coeff
    (T : WP (AuxiliaryIncrement J) s (WP σ s K)) (α : (J⊕J)×Fin s →₀ ℕ)
    (m : J×Fin s →₀ ℕ) (w : Fin s → ℝ) :
    ∃ n, (finiteDigit_derivativeIncrement T α).coeff m = T.coeff n ∧
      weight (w ∘ Prod.snd) n = weight (w ∘ Prod.snd) α + weight (w ∘ Prod.snd) m := by
  let e := splitAuxiliarySlots J s
  let n := (α.sumElim m).mapDomain e.symm
  have eq : n.mapDomain e = α.sumElim m := by
    dsimp only [n]
    rw [← Finsupp.mapDomain_comp,show (e ∘ e.symm) = id from e.self_comp_symm,Finsupp.mapDomain_id]
  refine ⟨n, ?_, ?_⟩
  · exact (coeff_coeffL α m (rename e T)).trans
      (eq ▸ coeff_rename_mapDomain e e.injective T n)
  · rw [← auxiliary_weight_rename w n,eq,weight_sumElim]

/-- The joint increment bound gives the coefficient divisibility
for the marked differences after extracting the invariant derivative. -/
theorem finiteDigit_derivativeIncrement_dvd
    (T : WP (AuxiliaryIncrement J) s (WP σ s K)) (a : WP σ s K)
    {q r : ℝ} (α : (J⊕J)×Fin s →₀ ℕ) (hα : weight (wt p) α ≤ q)
    (bound : ∀ m, weight (wt p) m ≤ q+r → a ∣ T.coeff m) :
    ∀ m, weight (wt p) m ≤ r → a ∣ (finiteDigit_derivativeIncrement T α).coeff m := by
  intro m hm
  obtain ⟨n,hn,hw⟩ := finiteDigit_derivativeIncrement_coeff T α m (fun j => (p:ℝ)^j.val)
  rw [hn]
  apply bound
  change weight (wt p) n = weight (wt p) α + weight (wt p) m at hw
  rw [hw]
  exact add_le_add hα hm

def finiteDigitSpecialization (D : J → MvPolynomial σ (W p s K)) :
    WP (AuxiliaryIncrement J) s (WP σ s K) →ₐ[WP σ s K] WP (J⊕J) s (WP σ s K) :=
  (aeval (Sum.elim X (fun j : J×Fin s => C ((expandW (D j.1)).slot j.2)))).comp
    (rename (splitAuxiliarySlots J s))

@[simp] theorem finiteDigitSpecialization_mark (D : J → MvPolynomial σ (W p s K))
    (i : J) (j : Fin s) :
    finiteDigitSpecialization D (X (Sum.inl i,j)) = C ((expandW (D i)).slot j) := by
  rw [finiteDigitSpecialization,AlgHom.comp_apply,rename_X]
  exact aeval_X ..

@[simp] theorem finiteDigitSpecialization_increment (D : J → MvPolynomial σ (W p s K))
    (i : J⊕J) (j : Fin s) :
    finiteDigitSpecialization D (X (Sum.inr i,j)) = X (i,j) := by
  rw [finiteDigitSpecialization,AlgHom.comp_apply,rename_X]
  exact aeval_X ..

theorem finiteDigit_eval_coeff (D : J → MvPolynomial σ (W p s K)) (α : (J⊕J)×Fin s →₀ ℕ)
    (T : WP (AuxiliaryIncrement J) s (WP σ s K)) :
    finiteDigitEval D (finiteDigit_derivativeIncrement T α) = (finiteDigitSpecialization D T).coeff α := by
  let R := WP σ s K
  let Ξ := (J⊕J)×Fin s
  let Δ := J×Fin s
  let w (j : Δ) : R := (expandW (D j.1)).slot j.2
  let ψ : MvPolynomial (Ξ⊕Δ) R →ₐ[R] MvPolynomial Ξ R :=
    aeval (Sum.elim X (C ∘ w))
  change finiteDigitEval D (coeffL α (rename (splitAuxiliarySlots J s) T)) =
    (ψ (rename (splitAuxiliarySlots J s) T)).coeff α
  apply hom_coeffL_coeff (ψ := ψ)
  · intro a
    rw [aeval_C,finiteDigitEval,eval₂Hom_C]
    rfl
  · intro i
    exact aeval_X ..
  · intro i
    rw [aeval_X,finiteDigitEval,eval₂Hom_X']
    rfl

theorem finiteDigit_specialize_pair (D : J → MvPolynomial σ (W p s K)) (e : J → ℕ)
    (G : W p s (WP σ s K)) (Y V : J → W p s (WP σ s K))
    (f : WP (J⊕J) s (WP σ s K)) :
    finiteDigitSpecialization D (auxiliaryJetExpression e G Y V f) =
      shift (Sum.elim (fun i => G^e i*Y i+expandW (D i)) V) f := by
  let R := WP σ s K
  let g := finiteDigitSpecialization D
  have first (i : J) :
      W.map g (wx (p := p) (Sum.inl i)) = W.map C (expandW (D i)) := by
    apply W.ext
    intro j
    exact finiteDigitSpecialization_mark D i j
  have second (i : J⊕J) :
      W.map g (wx (p := p) (Sum.inr i)) = wx i := by
    apply W.ext
    intro j
    exact finiteDigitSpecialization_increment D i j
  have fixed (a : W p s R) : W.map g (W.map C a) = W.map C a :=
    W.algHom_map_C g a
  change g _ = _
  rw [auxiliaryJetExpression,algHom_waeval,shift]
  apply waeval_congr
  rintro (i | i)
  · simp only [Sum.elim_inl,map_add,map_mul,map_pow,fixed,first,second]
    rw [← add_assoc]
  · simp only [Sum.elim_inr,map_add,fixed,second]

/-- Evaluating the marked differences and extracting the invariant
derivative gives the derivative evaluated at the perturbed pair. -/
theorem finiteDigit_pair_eval (D : J → MvPolynomial σ (W p s K)) (e : J → ℕ)
    (G : W p s (WP σ s K)) (Y V : J → W p s (WP σ s K))
    (f : WP (J⊕J) s (WP σ s K)) (α : (J⊕J)×Fin s →₀ ℕ) :
    finiteDigitEval D (finiteDigit_derivativeIncrement (auxiliaryJetExpression e G Y V f) α) =
      waeval (Sum.elim (fun i => G^e i*Y i+expandW (D i)) V) (invDeriv p α f) := by
  rw [finiteDigit_eval_coeff,finiteDigit_specialize_pair,waeval_invDeriv_self]

/-- The base polynomial of an integer digit decoder. -/
def finiteDigit_base (f : MvPolynomial σ ℤ) : WP σ s K :=
  aeval (fun i => X (i,0)) f

theorem finiteDigit_base_eval (f : MvPolynomial σ ℤ) (z : σ → ℤ) :
    waeval (fun i => (z i : W p s K)) (finiteDigit_base (s := s) (K := K) f) = (eval z f : K) := by
  have eq : (waeval (R := K) (fun i => (z i : W p s K))).toRingHom.comp
      (aeval (R := ℤ) (fun i : σ => (X (i,0) : WP σ s K))).toRingHom =
      (Int.castRingHom K).comp (eval z) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change waeval (fun j => (z j : W p s K)) (aeval (fun j : σ => X (j,0)) (C a)) =
        (Int.castRingHom K) (eval z (C a))
      rw [aeval_C,eval_C]
      exact map_intCast (waeval (fun j => (z j : W p s K))) a
    · intro i
      change waeval (fun j => (z j : W p s K)) (aeval (fun j : σ => X (j,0)) (X i)) =
        (Int.castRingHom K) (eval z (X i))
      rw [aeval_X,waeval_X,eval_X]
      exact map_intCast (W.base (p := p) (s := s) (R := K)) (z i)
  exact DFunLike.congr_fun eq f

theorem finiteDigit_base_expand (f : MvPolynomial σ ℤ) :
    W.base (expandW (map (Int.castRingHom (W p s K)) f)) =
      finiteDigit_base (s := s) f := by
  rw [base_expandW,MvPolynomial.map_map,rename_eq_aeval]
  rw [Subsingleton.elim ((W.base (p := p) (s := s)).comp (Int.castRingHom (W p s K)))
    (algebraMap ℤ K),aeval_map_algebraMap]
  rfl

section LabelAssembly

variable {ν Λ : Type} [Fintype ν] [DecidableEq ν] [CharP K p]

set_option maxHeartbeats 1000000 in
private theorem finiteDigit_label_glue
    (labels : Λ → σ → ℤ) (g h : ν → MvPolynomial σ ℤ) (b : ν → ℕ)
    (F : WP σ s K) (Q : ν → WP σ s K)
    (bez : ∀ z, ∑ i, eval (labels z) (h i) *
      ∏ j ∈ Finset.univ.erase i, (eval (labels z) (g j))^b j = 1)
    (hq : ∀ i z, Jet (fun j => (labels z j : W p s K)) (((p^(s-1):ℕ):ℝ)/2) F
      ((finiteDigit_base (g i))^(b i*p^(s-1))*Q i)) :
    let m₀ := ∏ i, (g i)^b i
    ∀ z, Jet (fun j => (labels z j : W p s K)) (((p^(s-1):ℕ):ℝ)/2) F
      ((finiteDigit_base m₀)^(p^(s-1))*(∑ i, (finiteDigit_base (h i))^p^(s-1)*Q i)) := by
  intro m₀ z
  let r : ℝ := ((p^(s-1):ℕ):ℝ)/2
  let G (i : ν) : WP σ s K := finiteDigit_base (g i)
  let H (i : ν) : WP σ s K := finiteDigit_base (h i)
  have hr : r < ((p^(s-1):ℕ):ℝ) := by
    apply half_lt_self
    have : 0 < p := (Fact.out : p.Prime).pos
    positivity
  have hbez := finiteProbe_integer_bezout hr G H b (fun i => eval (labels z) (g i))
    (fun i => eval (labels z) (h i))
    (fun i => finiteDigit_base_eval (g i) (labels z)) (fun i => finiteDigit_base_eval (h i) (labels z)) (bez z)
  have hfac (i : ν) : Jet (fun j => (labels z j : W p s K)) r F
      (((G i)^p^(s-1))^b i*Q i) := by
    rw [← pow_mul, mul_comm (p^(s-1)) (b i)]
    exact hq i z
  have glue := finiteProbe_glue_factors (fun i => ((G i)^p^(s-1))^b i)
    (fun i => (H i)^p^(s-1)) Q hfac hbez
  have eq : (∏ i, ((G i)^p^(s-1))^b i) = (finiteDigit_base (K := K) (s := s) m₀)^p^(s-1) := by
    calc
      _ = ∏ i, ((G i)^b i)^p^(s-1) := Finset.prod_congr rfl fun i _ => pow_right_comm (G i) _ _
      _ = _ := by simp only [m₀,G,finiteDigit_base,map_prod,map_pow,Finset.prod_pow]
  rwa [eq] at glue

/-- Given the increment expansions of the same derivative in the
pair charts, the actual integer Bézout equations on the fixed digit
codes give one second representative on every label. -/
theorem finiteDigit_label_representatives
    (labels : Λ → σ → ℤ) (g h : ν → MvPolynomial σ ℤ) (b : ν → ℕ)
    (D : ν → J → MvPolynomial σ (W p s K)) (F : WP σ s K)
    (T : ν → WP (AuxiliaryIncrement J) s (WP σ s K))
    (α : (J⊕J)×Fin s →₀ ℕ) {q : ℝ}
    (hα : weight (wt p) α ≤ q)
    (expansion : ∀ i, finiteDigitEval (D i) (finiteDigit_derivativeIncrement (T i) α) = F)
    (vanishes : ∀ z i j, eval (fun k => (labels z k : W p s K)) (D i j) = 0)
    (bez : ∀ z, ∑ i, eval (labels z) (h i) *
      ∏ j ∈ Finset.univ.erase i, (eval (labels z) (g j))^b j = 1)
    (divides : ∀ i m, weight (wt p) m ≤ q+((p^(s-1):ℕ):ℝ)/2 →
      (finiteDigit_base (K := K) (s := s) (g i))^(b i*p^(s-1)) ∣ (T i).coeff m) :
    let m₀ := ∏ i, (g i)^b i
    ∃ U : WP σ s K, ∀ z,
      Jet (fun j => (labels z j : W p s K)) (((p^(s-1):ℕ):ℝ)/2) F
        ((finiteDigit_base m₀)^(p^(s-1))*U) := by
  intro m₀
  let r : ℝ := ((p^(s-1):ℕ):ℝ)/2
  let G (i : ν) : WP σ s K := finiteDigit_base (g i)
  have existQ (i : ν) := finiteDigit_quotient (D i) r (finiteDigit_derivativeIncrement (T i) α)
    ((G i)^(b i*p^(s-1))) (finiteDigit_derivativeIncrement_dvd (T i) _ α hα (divides i))
  choose Q hQ using existQ
  refine ⟨_,finiteDigit_label_glue labels g h b F Q bez fun i z => ?_⟩
  simpa only [expansion] using hQ i (fun j => (labels z j : W p s K)) (vanishes z i)

/-- Use one set of quotients for all the labels and all the weights. -/
theorem finiteDigit_label_bounded_representatives {L : Type}
    (labels : Λ → σ → ℤ) (g h : ν → MvPolynomial σ ℤ) (b : ν → ℕ)
    (D : ν → J → MvPolynomial σ (W p s K)) (F : WP σ s K)
    (T : ν → WP (AuxiliaryIncrement J) s (WP σ s K))
    (α : (J⊕J)×Fin s →₀ ℕ) {q : ℝ} (hα : weight (wt p) α ≤ q)
    (expansion : ∀ i, finiteDigitEval (D i) (finiteDigit_derivativeIncrement (T i) α) = F)
    (vanishes : ∀ z i j, eval (fun k => (labels z k : W p s K)) (D i j) = 0)
    (bez : ∀ z, ∑ i, eval (labels z) (h i) *
      ∏ j ∈ Finset.univ.erase i, (eval (labels z) (g j))^b j = 1)
    (hg : ∀ i, finiteDigit_base (K := K) (s := s) (g i) ≠ 0)
    (divides : ∀ i m, weight (wt p) m ≤ q+((p^(s-1):ℕ):ℝ)/2 →
      (finiteDigit_base (K := K) (s := s) (g i))^(b i*p^(s-1)) ∣ (T i).coeff m)
    (v : L → σ×Fin s → ℝ) (w : L → J×Fin s → ℝ) (budget liftBudget : L → ℝ)
    (hv : ∀ l j, 0 ≤ v l j)
    (hc : ∀ i l m, weight (wt p) m ≤ ((p^(s-1):ℕ):ℝ)/2 →
      Deg (v l) (budget l-weight (w l) m) ((finiteDigit_derivativeIncrement (T i) α).coeff m))
    (hD : ∀ i l j, Deg (v l) (w l j) ((expandW (D i j.1)).slot j.2))
    (hH : ∀ i l, Deg (v l) (liftBudget l)
      ((finiteDigit_base (K := K) (s := s) (h i))^p^(s-1))) :
    let m₀ := ∏ i, (g i)^b i
    ∃ U : WP σ s K, (∀ l, Deg (v l) (budget l+liftBudget l) U) ∧
      ∀ z, Jet (fun j => (labels z j : W p s K)) (((p^(s-1):ℕ):ℝ)/2) F
        ((finiteDigit_base m₀)^(p^(s-1))*U) := by
  intro m₀
  let r : ℝ := ((p^(s-1):ℕ):ℝ)/2
  let G (i : ν) : WP σ s K := finiteDigit_base (g i)
  have existQ (i : ν) := finiteDigit_bounded_quotient (D i) r (finiteDigit_derivativeIncrement (T i) α)
    ((G i)^(b i*p^(s-1))) (pow_ne_zero _ (hg i))
    (finiteDigit_derivativeIncrement_dvd (T i) _ α hα (divides i)) v w budget hv (hc i) (hD i)
  choose Q hdegree hQ using existQ
  refine ⟨_,?_,finiteDigit_label_glue labels g h b F Q bez fun i z => ?_⟩
  · intro l
    apply Deg.sum
    intro i _
    exact ((hH i l).mul (hdegree i l)).mono (by rw [add_comm])
  · simpa only [expansion] using hQ i (fun j => (labels z j : W p s K)) (vanishes z i)

end LabelAssembly

#print axioms finiteDigit_derivativeIncrement_dvd
#print axioms finiteDigit_label_representatives
#print axioms finiteDigit_label_bounded_representatives

end
end RadicalMultiplicity
