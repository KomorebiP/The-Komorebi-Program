import FiniteDigitChart

/-! Bound each retained coefficient in the actual chart expansion,
accounting for the variables in the label and in the increment separately. -/
namespace RadicalMultiplicity

open OAI.NumberTheory.ABC.Witt MvPolynomial
open Finsupp (weight)
open scoped Classical

noncomputable section

variable {J σ τ K : Type} [Field K] {p s : ℕ} [Fact p.Prime] [NeZero s]

abbrev digitFlatten :
    MvPolynomial τ (WP σ s K) ≃ₐ[K] MvPolynomial (τ ⊕ (σ×Fin s)) K :=
  (sumAlgEquiv K τ (σ×Fin s)).symm

private theorem digitFlatten_C (v : WP σ s K) :
    digitFlatten (σ := σ) (τ := τ) (C v) = rename Sum.inr v := by
  apply (sumAlgEquiv K τ (σ×Fin s)).injective
  rw [digitFlatten,AlgEquiv.apply_symm_apply,sumAlgEquiv_rename_inr]

private theorem digitFlatten_waeval {I : Type}
    (x : I → W p s (MvPolynomial τ (WP σ s K))) (f : WP I s K) :
    digitFlatten (waeval x (map (C (σ := σ×Fin s)) f)) =
      waeval (fun i => W.map digitFlatten (x i)) f := by
  have eq : waeval x (map (C (σ := σ×Fin s)) f) = waeval (R := K) x f :=
    aeval_map_algebraMap ..
  rw [eq]
  exact algHom_waeval digitFlatten.toAlgHom x f

private theorem digitFlatten_wx {I : Type} (i : I) :
    W.map digitFlatten (wx (p := p) (s := s) (R := WP σ s K) i) =
      W.map (rename Sum.inl) (wx (R := K) i) := by
  apply W.ext
  intro j
  rw [W.slot_map,W.slot_map,slot_wx,slot_wx,rename_X]
  exact sumAlgEquiv_symm_X K (I×Fin s) (σ×Fin s) (i,j)

private theorem digitFlatten_mapC (x : W p s (WP σ s K)) :
    W.map digitFlatten (W.map (C (σ := τ)) x) = W.map (rename Sum.inr) x := by
  apply W.ext
  intro j
  simp only [W.slot_map,digitFlatten_C]

theorem finiteDigit_coefficient_budget [Fintype J]
    (T : WP (AuxiliaryIncrement J) s (WP σ s K)) (α : (J⊕J)×Fin s →₀ ℕ)
    (v : σ×Fin s → ℝ) (w : Fin s → ℝ) (hw : ∀ j, 0 ≤ w j) {b : ℝ}
    (h : Deg (Sum.elim (w ∘ Prod.snd) v) b (digitFlatten T))
    (m : J×Fin s →₀ ℕ) :
    Deg v (b-weight (w ∘ Prod.snd) m) ((finiteDigit_derivativeIncrement T α).coeff m) := by
  obtain ⟨n,hn,hs⟩ := finiteDigit_derivativeIncrement_coeff T α m w
  rw [hn]
  have coef := h.coeffL n
  rw [coeffL_apply,digitFlatten,AlgEquiv.apply_symm_apply,hs] at coef
  have hα : 0 ≤ weight (w ∘ Prod.snd) α := weight_nonneg (w := w ∘ Prod.snd) (fun j => hw j.2) α
  exact coef.mono (by linarith only [hα])

local notation "Δ" => AuxiliaryIncrement J×Fin s
local notation "Σ₀" => σ×Fin s
local notation "Increments" => MvPolynomial Δ (WP σ s K)
local notation "FlatPoly" => MvPolynomial (Δ⊕Σ₀) K

private def liftLabel : WP σ s K →ₐ[K] FlatPoly := rename Sum.inr

private def liftIncrement (i : AuxiliaryIncrement J) : W p s FlatPoly :=
  W.map (rename Sum.inl) (wx i)

private def flatPairIncrement (d : J → Bool → Bool → W p s K)
    (i : J⊕J) : W p s FlatPoly :=
  finitePairValue (fun j r a => W.map C (d j r a)) (fun j => liftIncrement (Sum.inr j)) i

private def flatChartInput (d : J → Bool → Bool → W p s K) (e : J → ℕ)
    (G : W p s (WP σ s K)) (Y V : J → W p s (WP σ s K)) :
    J⊕J → W p s FlatPoly :=
  Sum.elim
    (fun j => (W.map liftLabel G)^e j * W.map liftLabel (Y j) +
      (liftIncrement (Sum.inl j)+flatPairIncrement d (Sum.inl j)))
    (fun j => W.map liftLabel (V j)+flatPairIncrement d (Sum.inr j))

private theorem digitFlatten_chart_jet
    (d : J → Bool → Bool → W p s K) (e : J → ℕ)
    (G : W p s (WP σ s K)) (Y V : J → W p s (WP σ s K)) (f : WP (J⊕J) s K) :
    digitFlatten (chartIncrements (fun j r a => W.map C (d j r a))
      (auxiliaryJetExpression e G Y V (map C f))) =
      waeval (flatChartInput d e G Y V) f := by
  let φ : Increments →ₐ[WP σ s K] Increments :=
    chartIncrements (p := p) (fun j r a => W.map C (d j r a))
  have fixed (x : W p s (WP σ s K)) :
      W.map φ (W.map (C (σ := Δ)) x) = W.map (C (σ := Δ)) x := W.algHom_map_C φ x
  have fixMark (j : J) : W.map φ (wx (p := p) (Sum.inl j)) = wx (Sum.inl j) := by
    exact map_waeval_wx ..
  have changeInc (j : J⊕J) :
      W.map φ (wx (p := p) (Sum.inr j)) =
        finitePairValue (fun k r a => W.map C (W.map C (d k r a)))
          (fun k => wx (Sum.inr k)) j := map_waeval_wx ..
  have const (x : W p s K) :
      W.map digitFlatten (W.map (C (σ := Δ)) (W.map (C (σ := Σ₀)) x))
        = (W.map C x : W p s FlatPoly) := by
    apply W.ext
    intro j
    simp only [W.slot_map,digitFlatten_C,rename_C]
  change digitFlatten (φ _) = _
  rw [auxiliaryJetExpression,algHom_waeval,digitFlatten_waeval]
  have heq : (W.map (p := p) digitFlatten ∘ fun k : J⊕J => wx (Sum.inr k)) =
      (fun k => liftIncrement (Sum.inr k) : (J⊕J) → W p s FlatPoly) :=
    funext fun k => digitFlatten_wx (Sum.inr k)
  apply waeval_congr
  rintro (j | j)
  · simp only [Sum.elim_inl,map_add,map_mul,map_pow,fixed,fixMark,changeInc,
      digitFlatten_mapC,digitFlatten_wx,finitePairValue_map,const,heq]
    rfl
  · simp only [Sum.elim_inr,map_add,fixed,changeInc,digitFlatten_mapC,
      finitePairValue_map,const,heq]
    rfl

private theorem flatLabel_deg {v : Σ₀ → ℝ} {w : Δ → ℝ} {a : ℝ}
    {x : W p s (WP σ s K)} (h : WDeg v a x) :
    WDeg (Sum.elim w v) a (W.map liftLabel x : W p s FlatPoly) := by
  intro j
  rw [W.slot_map]
  exact (h j).rename (fun _ => le_rfl)

private theorem flatLabel_energy {v : Σ₀ → ℝ} {w : Δ → ℝ}
    {x : W p s (WP σ s K)} (h : WEnergy v x) :
    WEnergy (Sum.elim w v) (W.map liftLabel x : W p s FlatPoly) := by
  intro j
  rw [W.slot_map]
  exact (h j).rename (fun _ => le_rfl)

private theorem flatIncrement_deg {a : ℝ} {v : Σ₀ → ℝ} (i : AuxiliaryIncrement J) :
    WDeg (Sum.elim (fun j : Δ => a*(p:ℝ)^j.2.val) v) a
      (liftIncrement i : W p s FlatPoly) := by
  intro j
  rw [liftIncrement,W.slot_map,slot_wx,rename_X]
  exact Deg.X le_rfl

private theorem flatIncrement_energy {v : Σ₀ → ℝ} (i : AuxiliaryIncrement J) :
    WEnergy (Sum.elim (energy p : Δ → ℝ) v) (liftIncrement i : W p s FlatPoly) := by
  intro j
  rw [liftIncrement,W.slot_map,slot_wx,rename_X]
  exact Deg.X le_rfl

/-- A chart shift and its quotient retain the joint weighted degree
budget, including the monomial in the marked difference. -/
theorem finiteDigit_chart_degree
    (d c : J → Bool → Bool → W p s K) (e : J → ℕ)
    (G : W p s (WP σ s K)) (Y V : J → W p s (WP σ s K))
    {f : WP (J⊕J) s K} {total a g y : ℝ} (ha : 0 ≤ a)
    (hG : WDeg (wt p) g G) (hY : ∀ j, WDeg (wt p) y (Y j))
    (hV : ∀ j, WDeg (wt p) a (V j)) (hprod : ∀ j, (e j:ℝ)*g+y ≤ a)
    (hf : Deg (wt p) total f) :
    Deg (Sum.elim (fun j : Δ => a*(p:ℝ)^j.2.val) (wt p : Σ₀ → ℝ)) (total*a)
      (digitFlatten (chartIncrements (fun j r a => W.map C (d j r a))
        (auxiliaryJetExpression e G Y V (map C (auxiliaryPairChart c f))))) := by
  rw [digitFlatten_chart_jet]
  let w := Sum.elim (fun j : Δ => a*(p:ℝ)^j.2.val) (wt p : Σ₀ → ℝ)
  have hd := (auxiliaryPairChart_degree c hf).scaled ha
  have hd' : Deg (scaledWt p (fun _ : J⊕J => a)) (total*a) (auxiliaryPairChart c f) := by
    rw [mul_comm total a]
    exact hd
  apply hd'.waeval_scaled
  have row (j : J) (r : Bool) : WDeg w a
      (W.map C (d j r false)*liftIncrement (Sum.inr (Sum.inl j)) +
        W.map C (d j r true)*liftIncrement (Sum.inr (Sum.inr j)) : W p s FlatPoly) := by
    apply WDeg.add <;> simpa only [zero_add] using WDeg.map_C.mul (flatIncrement_deg _)
  rintro (j | j)
  · exact (((flatLabel_deg hG).pow (e j)).mul (flatLabel_deg (hY j))).mono (hprod j) |>.add
      ((flatIncrement_deg _).add (row j false))
  · exact (flatLabel_deg (hV j)).add (row j true)

/-- The same expansion preserves the input energy, independent of the
ordinary degrees of the digit polynomials. -/
theorem finiteDigit_chart_energy [CharP K p]
    (d c : J → Bool → Bool → W p s K) (e : J → ℕ)
    (G : W p s (WP σ s K)) (Y V : J → W p s (WP σ s K))
    {f : WP (J⊕J) s K} {E : ℝ}
    (hG : WEnergy (energy p) G) (hY : ∀ j, WEnergy (energy p) (Y j))
    (hV : ∀ j, WEnergy (energy p) (V j)) (hf : Deg (energy p) E f) :
    Deg (Sum.elim (energy p : Δ → ℝ) (energy p : Σ₀ → ℝ)) E
      (digitFlatten (chartIncrements (fun j r a => W.map C (d j r a))
        (auxiliaryJetExpression e G Y V (map C (auxiliaryPairChart c f))))) := by
  rw [digitFlatten_chart_jet]
  apply (auxiliaryPairChart_energy c hf).waeval_energy
  let w := Sum.elim (energy p : Δ → ℝ) (energy p : Σ₀ → ℝ)
  have row (j : J) (r : Bool) : WEnergy w
      (W.map C (d j r false)*liftIncrement (Sum.inr (Sum.inl j)) +
        W.map C (d j r true)*liftIncrement (Sum.inr (Sum.inr j)) : W p s FlatPoly) :=
    (WEnergy.map_C.mul (flatIncrement_energy _)).add (WEnergy.map_C.mul (flatIncrement_energy _))
  rintro (j | j)
  · exact (((flatLabel_energy hG).pow (e j)).mul (flatLabel_energy (hY j))).add
      ((flatIncrement_energy _).add (row j false))
  · exact (flatLabel_energy (hV j)).add (row j true)

#print axioms finiteDigit_coefficient_budget
#print axioms finiteDigit_chart_degree
#print axioms finiteDigit_chart_energy

end
end RadicalMultiplicity
