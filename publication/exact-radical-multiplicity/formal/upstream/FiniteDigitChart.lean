import FiniteDigitRepresentatives
import FiniteAuxiliaryPatterns

/-! Transform the invariant increment through the pair chart before
extracting the derivative in the original coordinates. -/

namespace RadicalMultiplicity

open OAI.NumberTheory.ABC.Witt MvPolynomial
open scoped Classical

noncomputable section

variable {J σ R : Type} [CommRing R] {p s : ℕ} [Fact p.Prime]

def finitePairValue (c : J → Bool → Bool → R) (x : J⊕J → R) : J⊕J → R :=
  let row i r := c i r false*x (.inl i)+c i r true*x (.inr i)
  Sum.elim (fun i => row i false) (fun i => row i true)

theorem finitePairValue_map {S : Type} [CommRing S] (g : R →+* S)
    (c : J → Bool → Bool → R) (x : J⊕J → R) (i : J⊕J) :
    g (finitePairValue c x i) =
      finitePairValue (fun j b a => g (c j b a)) (g ∘ x) i := by
  cases i <;> simp [finitePairValue]

theorem finitePairValue_add (c : J → Bool → Bool → R) (x y : J⊕J → R) :
    finitePairValue c (x+y) = finitePairValue c x+finitePairValue c y := by
  funext i
  cases i <;> simp [finitePairValue,Pi.add_apply] <;> ring

/-- Inverse rows of an integral determinant-one pair transformation. -/
def finitePairAdjugate (d : J → Bool → Bool → ℤ) (i : J) : Bool → Bool → ℤ
  | false, false => d i true true
  | false, true => -d i false true
  | true, false => -d i true false
  | true, true => d i false false

/-- The inverse equations hold after any change of coefficient ring,
including the integer map to the truncated Witt polynomial ring. -/
theorem finitePairAdjugate_inverse (φ : ℤ →+* R) (d : J → Bool → Bool → ℤ)
    (hd : ∀ i, d i false false*d i true true-d i false true*d i true false = 1)
    (z : J⊕J → R) :
    finitePairValue (fun i b a => φ (finitePairAdjugate d i b a))
      (finitePairValue (fun i b a => φ (d i b a)) z) = z := by
  have hk (i : J) : φ (d i false false)*φ (d i true true) -
      φ (d i false true)*φ (d i true false) = 1 := by
    rw [← map_mul,← map_mul,← map_sub,hd,map_one]
  funext j
  rcases j with i | i
  · simp only [finitePairValue,Sum.elim_inl,Sum.elim_inr,finitePairAdjugate,map_neg]
    calc
      _ = (φ (d i false false)*φ (d i true true) -
            φ (d i false true)*φ (d i true false))*z (.inl i) := by ring
      _ = _ := by rw [hk,one_mul]
  · simp only [finitePairValue,Sum.elim_inl,Sum.elim_inr,finitePairAdjugate,map_neg]
    calc
      _ = (φ (d i false false)*φ (d i true true) -
            φ (d i false true)*φ (d i true false))*z (.inr i) := by ring
      _ = _ := by rw [hk,one_mul]

def chartIncrements (d : J → Bool → Bool → W p s R) :
    WP (AuxiliaryIncrement J) s R →ₐ[R] WP (AuxiliaryIncrement J) s R :=
  waeval (Sum.elim (fun i => wx (Sum.inl i))
    (finitePairValue (fun i b a => W.map C (d i b a)) (fun i => wx (Sum.inr i))))

/-- A linear chart substitution preserves the lower weights of the
increment slots, so it preserves all the required coefficient divisibilities. -/
theorem finiteDigit_chartIncrements_dvd (d : J → Bool → Bool → W p s R)
    {r : ℝ} (a : R) (F : WP (AuxiliaryIncrement J) s R)
    (h : ∀ m, Finsupp.weight (wt p) m ≤ r → a ∣ F.coeff m) :
    ∀ m, Finsupp.weight (wt p) m ≤ r → a ∣ (chartIncrements d F).coeff m := by
  apply finiteDigit_substitute_coefficients (w := wt p) (v := wt p) (r := r)
  · have lo (i : J) (b : Bool) :
        WLow (wt p) 1
          (W.map C (d i b false)*wx (Sum.inr (Sum.inl i)) +
            W.map C (d i b true)*wx (Sum.inr (Sum.inr i)) : W p s (WP (AuxiliaryIncrement J) s R)) := by
      simpa only [zero_add] using
        ((WLow.map_C.mul WLow.wx).add (WLow.map_C.mul WLow.wx))
    rintro ⟨(i | (i | i)),j⟩
    · simpa only [one_mul,wt,Sum.elim_inl] using (WLow.wx (p := p) (s := s) (R := R) (i := Sum.inl i)) j
    · simpa only [one_mul,wt,Sum.elim_inl,Sum.elim_inr,finitePairValue] using lo i false j
    · simpa only [one_mul,wt,Sum.elim_inl,Sum.elim_inr,finitePairValue] using lo i true j
  · exact h

variable {K : Type} [Field K] [NeZero s]

/-- The chart increment map leaves the marked differences alone
and acts on the invariant increments by the forward pair change. -/
theorem finiteDigit_specialize_chartIncrements [Fintype J] (D : J → MvPolynomial σ (W p s K))
    (d : J → Bool → Bool → W p s (WP σ s K))
    (T : WP (AuxiliaryIncrement J) s (WP σ s K)) :
    finiteDigitSpecialization D (chartIncrements d T) =
      (waeval (p := p) (finitePairValue (fun i b a => W.map C (d i b a)) wx))
        (finiteDigitSpecialization D T) := by
  let R := WP σ s K
  let S := WP (J⊕J) s R
  let g := finiteDigitSpecialization D
  let φ : S →ₐ[R] S := waeval (finitePairValue (fun i b a => W.map C (d i b a)) wx)
  have hw (i : J⊕J) : W.map g (wx (p := p) (Sum.inr i)) = wx i := by
    apply W.ext
    intro j
    exact finiteDigitSpecialization_increment D i j
  have fixed (x : W p s R) : W.map g (W.map C x) = W.map C x :=
    W.algHom_map_C g x
  have eq : g.comp (chartIncrements d) = φ.comp g := by
    apply MvPolynomial.algHom_ext
    rintro ⟨(i | i),j⟩
    · change g (chartIncrements d (X (Sum.inl i,j))) = φ (g (X (Sum.inl i,j)))
      rw [chartIncrements,waeval_X,Sum.elim_inl,slot_wx,
        show g (X (Sum.inl i,j)) = C ((expandW (D i)).slot j) from finiteDigitSpecialization_mark ..]
      exact (φ.commutes _).symm
    · change g (chartIncrements d (X (Sum.inr i,j))) = φ (g (X (Sum.inr i,j)))
      rw [show g (X (Sum.inr i,j)) = X (i,j) from finiteDigitSpecialization_increment ..]
      dsimp only [chartIncrements,φ]
      rw [waeval_X,waeval_X,Sum.elim_inr]
      change (W.map g (finitePairValue (fun k b a => W.map C (d k b a))
        (fun k => wx (Sum.inr k)) i)).slot j = _
      rw [finitePairValue_map]
      simp only [fixed,show (W.map g ∘ fun k => wx (p := p) (Sum.inr k)) = wx from funext hw]
  exact DFunLike.congr_fun eq T

/-- Extend a pair chart to a coefficient algebra slot by slot. -/
theorem finiteDigit_map_pairChart {S : Type} [CommRing S] (g : K →+* S)
    (c : J → Bool → Bool → W p s K) (f : WP (J⊕J) s K) :
    map g (auxiliaryPairChart c f) =
      waeval (finitePairValue (fun i b a => W.map C (W.map g (c i b a))) wx) (map g f) := by
  rw [auxiliaryPairChart,map_waeval]
  apply waeval_congr
  rintro (i | i) <;> simp [finitePairValue]

private theorem finitePair_waeval_comp {S U : Type} [CommRing S] [CommRing U]
    [Algebra R S] [Algebra R U] (g : S →ₐ[R] U) (c : J → Bool → Bool → W p s S)
    (x : J⊕J → W p s S) (f : WP (J⊕J) s R) :
    g (waeval (finitePairValue c x) f) =
      waeval (finitePairValue (fun i b a => W.map g (c i b a)) (W.map g ∘ x)) f := by
  rw [algHom_waeval]
  apply waeval_congr
  exact finitePairValue_map (W.map g) c x

local notation "DPoly" => WP σ s K
local notation "IPoly" => WP (J⊕J) s (WP σ s K)
local notation "up" => (C : DPoly →+* IPoly)

/-- On the actual pair charts the invariant increment transforms
through the forward chart, and the inverse chart sends the perturbed
pair back to the original coordinates. -/
theorem finiteDigit_chart_derivative [Fintype J] (D : J → MvPolynomial σ (W p s K)) (e : J → ℕ)
    (G : W p s DPoly) (Y V : J → W p s DPoly)
    (c d : J → Bool → Bool → W p s DPoly) (x : J⊕J → W p s DPoly)
    (f : IPoly) (α : (J⊕J)×Fin s →₀ ℕ)
    (pair : Sum.elim (fun i => G^e i*Y i+expandW (D i)) V =
      finitePairValue d x)
    (inverse : ∀ z : J⊕J → W p s IPoly,
      finitePairValue (fun i b a => W.map up (c i b a))
        (finitePairValue (fun i b a => W.map up (d i b a)) z) = z) :
    finiteDigitEval D (finiteDigit_derivativeIncrement
      (chartIncrements d
        (auxiliaryJetExpression e G Y V
          (waeval (finitePairValue (fun i b a => W.map up (c i b a)) wx) f))) α) =
      waeval x (invDeriv p α f) := by
  rw [finiteDigit_eval_coeff,finiteDigit_specialize_chartIncrements,
    finiteDigit_specialize_pair,waeval_invDeriv_self]
  all_goals try infer_instance
  congr 1
  rw [pair]
  let φ : IPoly →ₐ[DPoly] IPoly :=
    waeval (finitePairValue (fun i b a => W.map up (d i b a)) wx)
  let ψ : IPoly →ₐ[DPoly] IPoly := shift (finitePairValue d x)
  let c' (i : J) (b a : Bool) := W.map up (c i b a)
  let d' (i : J) (b a : Bool) := W.map up (d i b a)
  change φ (ψ (waeval (finitePairValue c' wx) f)) = shift x f
  have fixed (g : IPoly →ₐ[DPoly] IPoly) (w : W p s DPoly) :
      W.map g (W.map up w) = W.map up w := W.algHom_map_C g w
  have hφψ : (W.map φ ∘ W.map ψ ∘ wx) = finitePairValue d' ((W.map up ∘ x)+wx) := by
    rw [finitePairValue_add]
    funext j
    change W.map φ (W.map ψ (wx j)) = _
    dsimp only [ψ,φ]
    rw [map_shift_wx,map_add,fixed,map_waeval_wx,Pi.add_apply]
    rw [finitePairValue_map (W.map up) d x j]
  rw [finitePair_waeval_comp,finitePair_waeval_comp]
  simp only [c',fixed,Function.comp_assoc]
  rw [hφψ,inverse]
  rfl

#print axioms finiteDigit_chartIncrements_dvd
#print axioms finiteDigit_chart_derivative
#print axioms finitePairAdjugate_inverse

end
end RadicalMultiplicity
