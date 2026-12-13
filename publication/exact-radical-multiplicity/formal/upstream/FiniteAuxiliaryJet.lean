import FiniteAuxiliaryWitt

/-! Two independent Witt increments, first scaled together and then
unscaled coefficient by coefficient. -/

namespace RadicalMultiplicity

open OAI.NumberTheory.ABC.Witt MvPolynomial

noncomputable section

abbrev AuxiliaryIncrement (I : Type) := I ⊕ (I ⊕ I)

/-- The increments in the marked equations and the invariant
translation use independent slots. -/
def auxiliaryJetExpression {I R : Type} [CommRing R] {p s : ℕ} [Fact p.Prime]
    (e : I → ℕ) (G : W p s R) (Y V : I → W p s R) (f : WP (I⊕I) s R) :
    WP (AuxiliaryIncrement I) s R :=
  let up : W p s R →+* W p s (WP (AuxiliaryIncrement I) s R) := W.map C
  waeval (Sum.elim
    (fun i => (up G)^e i*up (Y i)+(wx (Sum.inl i)+wx (Sum.inr (Sum.inl i))))
    (fun i => up (V i)+wx (Sum.inr (Sum.inr i)))) f

/-- An order for the unperturbed common-divisor substitution survives
the two independent increments after paying their exact slot cost. -/
theorem finiteAuxiliary_jet_divisibility {I R : Type} [CommRing R] [IsDomain R] {p s : ℕ}
    [Fact p.Prime] [NeZero s] [CharP R p] {E : ℕ} (G : W p s R) (hg : W.base G ≠ 0)
    (e : I → ℕ) (he : ∀ i, e i ≤ E) (Y V : I → W p s R) (f : WP (I⊕I) s R)
    (a : AuxiliaryIncrement I×Fin s →₀ ℕ) {b gain : ℕ}
    (room : b + a.sum (fun j d => ((E+s)*p^j.2.val)*d) ≤ gain)
    (unperturbed :
      let M := WP (AuxiliaryIncrement I) s R
      let up := W.map (C (σ := AuxiliaryIncrement I×Fin s) (R := R))
      ∀ U V' : I → W p s M, (C (W.base G))^gain ∣
        waeval (Sum.elim (fun i => (up G)^e i*U i) V') f) :
    (W.base G)^b ∣ (auxiliaryJetExpression e G Y V f).coeff a := by
  classical
  let M := WP (AuxiliaryIncrement I) s R
  let up : W p s R →+* W p s M := W.map C
  let g := W.base G
  let w (j : AuxiliaryIncrement I×Fin s) := (E+s)*p^j.2.val
  let c : W p s M := (W.teich (C g))^(E+s)
  let scale : M →ₐ[R] M := aeval (fun j => C (g^w j)*X j)
  have fixed (z : W p s R) :
      W.map scale (W.map (C (σ := AuxiliaryIncrement I×Fin s)) z) = up z :=
    W.algHom_map_C scale z
  have scaledVar (i : AuxiliaryIncrement I) :
      W.map scale (wx (p := p) (s := s) i) = c*wx i := by
    apply W.ext
    intro j
    rw [W.slot_map,slot_wx]
    change scale (X (i,j)) = _
    dsimp only [scale]
    rw [aeval_X]
    dsimp only [c,w]
    rw [finiteAuxiliary_teich_slot,slot_wx,map_pow]
  have expr :
      scale (auxiliaryJetExpression e G Y V f) =
        waeval (Sum.elim
          (fun i => (up G)^e i*up (Y i)+c*(wx (Sum.inl i)+wx (Sum.inr (Sum.inl i))))
          (fun i => up (V i)+c*wx (Sum.inr (Sum.inr i)))) f := by
    rw [auxiliaryJetExpression,algHom_waeval]
    apply waeval_congr
    intro i
    cases i with
    | inl i =>
      simp only [Sum.elim_inl,map_add,map_mul,map_pow,fixed,scaledVar,mul_add]
    | inr i =>
      simp only [Sum.elim_inr,map_add,fixed,scaledVar]
  have scaled : (C g)^gain ∣ scale (auxiliaryJetExpression e G Y V f) := by
    rw [expr]
    have h := finiteAuxiliary_absorb_increments (up G) e he (fun i => up (Y i))
      (fun i => wx (Sum.inl i)) (fun i => wx (Sum.inr (Sum.inl i)))
      (fun i => up (V i)+c*wx (Sum.inr (Sum.inr i))) f gain
      (by intro U; simpa only [up,W.base_map] using unperturbed U _)
    simpa only [up,W.base_map,c,g] using h
  exact finiteAuxiliary_jet_order g hg w _ a room scaled

#print axioms finiteAuxiliary_jet_divisibility

end
end RadicalMultiplicity
