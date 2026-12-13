import FiniteAuxiliaryWitt
import FiniteAuxiliary
import OAI.NumberTheory.ABC.Witt.Bounds

/-! Normalize one quotient variable and transfer divisibility of the
normalized polynomial to the full substitution. -/

namespace RadicalMultiplicity

open OAI.NumberTheory.ABC.Witt MvPolynomial
open scoped Classical

noncomputable section

variable {I K : Type} {p s : ℕ} [Field K] [Fact p.Prime]

abbrev AuxiliaryNormalizedVariables (i₀ : I) := Option ({i : I // i ≠ i₀} ⊕ I)

/-- The common divisor is at `none`. The quotient at the chosen
index is set to one, with all complementary variables retained. -/
def auxiliaryNormalized (i₀ : I) (e : I → ℕ) :
    WP (I⊕I) s K →ₐ[K] WP (AuxiliaryNormalizedVariables i₀) s K :=
  waeval (p := p) (Sum.elim
    (fun i => (wx (none : Option ({i : I // i ≠ i₀} ⊕ I)))^e i *
      if h : i = i₀ then 1 else wx (some (.inl ⟨i,h⟩)))
    (fun i => wx (some (.inr i))))

/-- Normalization increases the total degree by at most the largest
substitution degree. -/
theorem finiteAuxiliary_normalized_degree [CharP K p] (i₀ : I) (e : I → ℕ) {E : ℕ}
    (he : ∀ i, e i ≤ E) {a : ℝ} (f : WP (I⊕I) s K) (hd : Deg (wt p) a f) :
    Deg (wt p) ((E+1)*a) (auxiliaryNormalized (p := p) i₀ e f) := by
  apply (hd.scaled (show 0 ≤ (E:ℝ)+1 by positivity)).waeval
  · intro i j
    have one : WDeg (wt p) 1 (1 : W p s (WP (AuxiliaryNormalizedVariables i₀) s K)) :=
      WDeg.one.mono zero_le_one
    have bound (i : I) : WDeg (wt p) (E+1)
        ((wx (p := p) (s := s) (R := K) (none : AuxiliaryNormalizedVariables i₀))^e i *
          if h : i = i₀ then 1 else wx (some (.inl ⟨i,h⟩) : AuxiliaryNormalizedVariables i₀)) := by
      have input : WDeg (wt p) 1
          (if h : i = i₀ then (1 : W p s (WP (AuxiliaryNormalizedVariables i₀) s K))
            else wx (some (.inl ⟨i,h⟩))) := by
        split
        · exact one
        · exact WDeg.wx
      have x := WDeg.wx (p := p) (s := s) (R := K) (i := (none : AuxiliaryNormalizedVariables i₀))
      exact ((x.pow (e i)).mul input).mono (by
        have h : (e i:ℝ) ≤ E := Nat.cast_le.mpr (he i)
        linarith only [h])
    cases i with
    | inl i => simpa only [Pi.smul_apply,smul_eq_mul,Sum.elim_inl,wt] using bound i j
    | inr i =>
      have t := (WDeg.wx (p := p) (s := s) (R := K) (i := (some (.inr i) : AuxiliaryNormalizedVariables i₀))).mono
        (show (1:ℝ) ≤ (E:ℝ)+1 by exact le_add_of_nonneg_left (Nat.cast_nonneg E))
      simpa only [Pi.smul_apply,smul_eq_mul,Sum.elim_inr,wt] using t j
theorem finiteAuxiliary_normalized_energy [CharP K p] (i₀ : I) (e : I → ℕ)
    {L : ℝ} (f : WP (I⊕I) s K) (hen : Deg (energy p) L f) :
    Deg (energy p) L (auxiliaryNormalized (p := p) i₀ e f) := by
  apply hen.waeval_energy
  · intro i
    cases i with
    | inl i =>
      have input : WEnergy (energy p)
          (if h : i = i₀ then (1 : W p s (WP (AuxiliaryNormalizedVariables i₀) s K))
            else wx (some (.inl ⟨i,h⟩))) := by
        split
        · exact WEnergy.one
        · exact WEnergy.wx
      exact ((WEnergy.wx (p := p) (s := s) (R := K) (i := (none : AuxiliaryNormalizedVariables i₀))).pow _).mul input
    | inr i => exact WEnergy.wx

/-- In the normalized expression, all the degree from a marked
variable is multiplied by its exponent and charged to the common
divisor variable. -/
theorem finiteAuxiliary_normalized_low (i₀ : I) (e : I → ℕ) {a : ℝ}
    (f : WP (I⊕I) s K)
    (low : Low (scaledWt p (Sum.elim (fun i => (e i:ℝ)) (fun _ => 0))) a f) :
    Low (finiteAuxiliary_variable_weight p (none : AuxiliaryNormalizedVariables i₀)) a
      (auxiliaryNormalized (p := p) i₀ e f) := by
  let v : AuxiliaryNormalizedVariables i₀ → ℝ := fun j => if j = none then 1 else 0
  have eq : finiteAuxiliary_variable_weight (s := s) p (none : AuxiliaryNormalizedVariables i₀) =
      scaledWt p v := by
    funext j
    by_cases h : j.1 = none <;> simp [v,scaledWt,finiteAuxiliary_variable_weight,h]
  rw [eq]
  apply low.waeval_scaled
  intro i
  cases i with
  | inl i =>
    have src : WLow (scaledWt p v) 1 (wx (p := p) (s := s) (R := K) (none : AuxiliaryNormalizedVariables i₀)) := by
      simpa [v] using (WLow.wx_scaled (p := p) (s := s) (R := K) (v := v) (i := (none : AuxiliaryNormalizedVariables i₀)))
    have rt : WLow (scaledWt p v) 0
        (if h : i = i₀ then (1 : W p s (WP (AuxiliaryNormalizedVariables i₀) s K))
          else wx (some (.inl ⟨i,h⟩))) :=
      WLow.any (scaledWt_nonneg p (fun i => by dsimp [v]; split <;> positivity))
    simpa only [Sum.elim_inl,mul_one,add_zero] using (src.pow (e i)).mul rt
  | inr i => exact WLow.any (scaledWt_nonneg p (fun i => by dsimp [v]; split <;> positivity))

/-- Evaluate the normalized polynomial at a prescribed common Witt
variable. The omitted quotient evaluates to one by the hypothesis. -/
theorem finiteAuxiliary_eval_normalized {R : Type} [CommRing R] [Algebra K R]
    (i₀ : I) (e : I → ℕ) (H : W p s R) (Y : I → W p s R) (V : I → W p s R)
    (hy : Y i₀ = 1) (f : WP (I⊕I) s K) :
    let assign : AuxiliaryNormalizedVariables i₀ → W p s R :=
      fun j => j.elim H (Sum.elim (fun i => Y i.val) V)
    waeval assign (auxiliaryNormalized (p := p) i₀ e f) =
      waeval (Sum.elim (fun i => H^e i*Y i) V) f := by
  intro assign
  rw [auxiliaryNormalized,algHom_waeval]
  apply waeval_congr
  intro i
  cases i with
  | inl i =>
    simp only [Sum.elim_inl,map_mul,map_pow,map_waeval_wx]
    split
    · rename_i h
      subst i
      simp [assign,hy]
    · simp [assign]
  | inr i => simp [assign]

/-- Divisibility of the normalized polynomial gives divisibility
after arbitrary quotient specializations in which the restored
base is nonzero. -/
theorem finiteAuxiliary_restore_normalized [NeZero s] [CharP K p] [IsAlgClosed K]
    {R : Type} [CommRing R] [Algebra K R] (i₀ : I) (e : I → ℕ)
    (he : 0 < e i₀) (hep : e i₀ < p) (f : WP (I⊕I) s K)
    (k : ℕ) (H : W p s R) (Y V : I → W p s K) (hy : W.base (Y i₀) ≠ 0)
    (div : (X (none,0))^k ∣ auxiliaryNormalized (p := p) i₀ e f) :
    (W.base H)^k ∣ waeval (Sum.elim
      (fun i => H^e i*W.map (algebraMap K R) (Y i))
      (fun i => W.map (algebraMap K R) (V i))) f := by
  refine finiteAuxiliary_restore_witt i₀ e he hep f k Y V H hy fun G U hU => ?_
  let U' i := W.map (algebraMap K R) (U i)
  let V' i := W.map (algebraMap K R) (V i)
  let assign : AuxiliaryNormalizedVariables i₀ → W p s R :=
    fun j => j.elim G (Sum.elim (fun i => U' i.val) V')
  have hd := map_dvd (waeval assign) div
  rw [map_pow,waeval_X, finiteAuxiliary_eval_normalized i₀ e G U' V' (by simp [U',hU])] at hd
  exact hd

/-- Lift divisibility from the unit locus in the coefficient
variables while keeping all the divisor's slots indeterminate. -/
theorem finiteAuxiliary_restore_multivariate_density {σ τ : Type} [Infinite K]
    (x : σ) (j₀ : τ) (f : MvPolynomial σ (MvPolynomial τ K)) (k : ℕ)
    (onUnits : ∀ y : τ → K, y j₀ ≠ 0 → (X x)^k ∣ (MvPolynomial.map (eval y)) f) :
    (X x)^k ∣ f := by
  classical
  refine finiteAuxiliary_base_term_divides x f k fun a ha => ?_
  by_contra hn
  apply (mem_support_iff.mp ha)
  let box (i : τ) : Set K := if i = j₀ then ({0}:Set K)ᶜ else Set.univ
  have hbox (i : τ) : (box i).Infinite := by
    by_cases hi : i = j₀
    · simpa only [box,ite_eq_left hi] using (Set.finite_singleton (0:K)).infinite_compl
    · simpa only [box,ite_eq_right hi] using (Set.infinite_univ : (Set.univ:Set K).Infinite)
  refine MvPolynomial.funext_set box hbox fun y hy => ?_
  have hy₀ : y j₀ ≠ 0 := by simpa [box] using hy j₀ (Set.mem_univ j₀)
  obtain ⟨q,hq⟩ := onUnits y hy₀
  have he := congrArg (fun z : MvPolynomial σ K => z.coeff a) hq
  rw [coeff_map, X_pow_eq_monomial, coeff_monomial_mul',
    ite_eq_right (fun hd : Finsupp.single x k ≤ a => hn (Finsupp.single_le_iff.mp hd))] at he
  simpa only [map_zero] using he

/-- Divisibility after normalization holds for arbitrary Witt
quotients and arbitrary coefficient algebras. All slots of the
common divisor and the two tuples are independent in the proof. -/
theorem finiteAuxiliary_restore_universal [NeZero s] [CharP K p] [IsAlgClosed K]
    {R : Type} [CommRing R] [Algebra K R] (i₀ : I) (e : I → ℕ)
    (he : 0 < e i₀) (hep : e i₀ < p) (f : WP (I⊕I) s K)
    (k : ℕ) (H : W p s R) (Y V : I → W p s R)
    (div : (X (none,0))^k ∣ auxiliaryNormalized (p := p) i₀ e f) :
    (W.base H)^k ∣ waeval (Sum.elim (fun i => H^e i*Y i) V) f := by
  let B := WP (I⊕I) s K
  let P := MvPolynomial (Fin s) B
  let gen : W p s P := ⟨X⟩
  let coef (i : I⊕I) : W p s P := W.map C (wx i)
  let assign : I⊕I → W p s P :=
    Sum.elim (fun i => gen^e i*coef (.inl i)) (fun i => coef (.inr i))
  have generic : (X (0:Fin s))^k ∣ (waeval assign f : P) := by
    apply finiteAuxiliary_restore_multivariate_density 0 (Sum.inl i₀,0)
    intro y hy
    let ev : P →ₐ[K] MvPolynomial (Fin s) K :=
      MvPolynomial.mapAlgHom (aeval y : B →ₐ[K] K)
    let vals (i : I⊕I) : W p s K := ⟨fun j => y (i,j)⟩
    let g : W p s (MvPolynomial (Fin s) K) := ⟨X⟩
    have eg : W.map ev gen = g := by
      apply W.ext
      intro j
      change MvPolynomial.map (eval y) (X j) = X j
      exact map_X _ _
    have ec (i : I⊕I) : W.map ev (coef i) = W.map C (vals i) := by
      apply W.ext
      intro j
      change (MvPolynomial.map (eval y)) (C (X (i,j))) = C (y (i,j))
      rw [map_C,eval_X]
    change (X (0:Fin s))^k ∣ ev (waeval assign f)
    rw [algHom_waeval]
    have eq : (fun i => W.map ev (assign i)) =
        Sum.elim (fun i => g^e i*W.map C (vals (.inl i))) (fun i => W.map C (vals (.inr i))) := by
      funext i
      cases i <;> simp only [assign,Sum.elim_inl,Sum.elim_inr,map_mul,map_pow,eg,ec]
    rw [eq]
    exact finiteAuxiliary_restore_normalized i₀ e he hep f k g
      (fun i => vals (.inl i)) (fun i => vals (.inr i)) hy div
  let evalCoef : B →ₐ[K] R := waeval (Sum.elim Y V)
  let ev : P →ₐ[K] R :=
    { eval₂Hom evalCoef.toRingHom H.slot with
      commutes' := fun z => by
        change eval₂Hom evalCoef.toRingHom H.slot (C (C z)) = algebraMap K R z
        rw [eval₂Hom_C]
        exact evalCoef.commutes z }
  have eg : W.map ev gen = H := by
    apply W.ext
    intro j
    change eval₂Hom evalCoef.toRingHom H.slot (X j) = H.slot j
    rw [eval₂Hom_X']
  have ec (i : I⊕I) : W.map ev (coef i) = Sum.elim Y V i := by
    apply W.ext
    intro j
    change eval₂Hom evalCoef.toRingHom H.slot (C (X (i,j))) = _
    rw [eval₂Hom_C]
    exact waeval_X _ _
  have eq : (fun i => W.map ev (assign i)) = Sum.elim (fun i => H^e i*Y i) V := by
    funext i
    cases i <;> simp only [assign,Sum.elim_inl,Sum.elim_inr,map_mul,map_pow,eg,ec]
  have mapped := map_dvd ev generic
  rw [map_pow,algHom_waeval,eq] at mapped
  rw [show ev (X (0:Fin s)) = W.base H from congrArg W.base eg] at mapped
  exact mapped

#print axioms finiteAuxiliary_normalized_degree
#print axioms finiteAuxiliary_normalized_energy
#print axioms finiteAuxiliary_normalized_low
#print axioms finiteAuxiliary_restore_normalized
#print axioms finiteAuxiliary_restore_multivariate_density
#print axioms finiteAuxiliary_restore_universal

end
end RadicalMultiplicity
