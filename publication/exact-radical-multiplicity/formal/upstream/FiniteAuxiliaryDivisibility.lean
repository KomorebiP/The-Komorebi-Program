import FiniteAuxiliaryCount
import FiniteAuxiliarySubstitution
import FiniteAuxiliaryJet

/-! From typical monomials in the two expressions of a pattern to
divisibility of their Witt jets. -/

namespace RadicalMultiplicity

open OAI.NumberTheory.ABC.Witt MvPolynomial
open Finsupp (weight)
open scoped Classical BigOperators

noncomputable section

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] {p s : ℕ} [Fact p.Prime] [NeZero s]

private theorem auxiliaryContactWeight (e : I → ℕ) (a : (I⊕I)×Fin s →₀ ℕ) :
    weight (scaledWt p (Sum.elim (fun i => (e i:ℝ)) (fun _ => 0))) a =
      ∑ i, (e i:ℝ)*weight (finiteAuxiliary_variable_weight p (.inl i)) a := by
  simp only [Finsupp.weight_eq_sum,nsmul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases j with ⟨i,j⟩
  cases i with
  | inl i =>
    rw [Finset.sum_eq_single i]
    · simp [finiteAuxiliary_variable_weight,scaledWt,wt]
      ring
    · intro k _ hk
      have h : Sum.inl i ≠ (Sum.inl k : I⊕I) := fun h => hk ((Sum.inl.inj h).symm)
      simp [finiteAuxiliary_variable_weight,h]
    · simp
  | inr i => simp [finiteAuxiliary_variable_weight,scaledWt,wt]

/-- Each marked variable contributes its weighted lower degree to the
common divisor. The typical bound on the normalized positive slots
is charged once, independently of the number of marked forms. -/
theorem finiteAuxiliary_pattern_order (i₀ : I) (e : I → ℕ) (f : WP (I⊕I) s K)
    {D δ : ℝ} {k : ℕ}
    (typical : ∀ a ∈ f.support,
      auxiliaryTypical (finiteAuxiliary_variable_weight p) D δ (auxiliaryTail a))
    (normalizedTypical : ∀ a ∈ (auxiliaryNormalized (p := p) i₀ e f).support,
      auxiliaryTypical (finiteAuxiliary_variable_weight p) D δ (auxiliaryTail a))
    (room : (k:ℝ)+D+2*δ ≤ (D-2*δ)*(∑ i, (e i:ℝ))) :
    (X (none,0))^k ∣ auxiliaryNormalized (p := p) i₀ e f := by
  apply finiteAuxiliary_normalized_gain p none _ _ normalizedTypical room
  apply finiteAuxiliary_normalized_low
  intro a ha
  change _ ≤ weight (scaledWt p (Sum.elim (fun i => (e i:ℝ)) (fun _ => 0))) a
  rw [auxiliaryContactWeight,mul_comm (D-2*δ),Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [auxiliaryDegree_split]
  have ht := (abs_le.mp (typical a ha (.inl i))).1
  linarith only [ht, Nat.cast_nonneg (α := ℝ) (a (.inl i,0))]

/-- Simultaneous increment divisibility in a pattern whose two
polynomial expressions have the required positive-slot support. -/
theorem finiteAuxiliary_pattern_jet [CharP K p] [IsAlgClosed K]
    {R : Type} [CommRing R] [IsDomain R] [CharP R p] [Algebra K R]
    (i₀ : I) (e : I → ℕ) {E : ℕ} (he : ∀ i, e i ≤ E)
    (he₀ : 0 < e i₀) (heₚ : e i₀ < p)
    (G : W p s R) (hg : W.base G ≠ 0) (Y V : I → W p s R)
    (f : WP (I⊕I) s K) (a : AuxiliaryIncrement I×Fin s →₀ ℕ) {D δ : ℝ} {b : ℕ}
    (typical : ∀ x ∈ f.support,
      auxiliaryTypical (finiteAuxiliary_variable_weight p) D δ (auxiliaryTail x))
    (normalizedTypical : ∀ x ∈ (auxiliaryNormalized (p := p) i₀ e f).support,
      auxiliaryTypical (finiteAuxiliary_variable_weight p) D δ (auxiliaryTail x))
    (room : ((b + a.sum (fun j d => ((E+s)*p^j.2.val)*d) : ℕ):ℝ)+D+2*δ ≤
      (D-2*δ)*(∑ i, (e i:ℝ))) :
    (W.base G)^b ∣ (auxiliaryJetExpression e G Y V (MvPolynomial.map (algebraMap K R) f)).coeff a := by
  apply finiteAuxiliary_jet_divisibility G hg e he Y V _ a (gain := _) le_rfl
  intro M up U V'
  have h := finiteAuxiliary_restore_universal i₀ e he₀ heₚ f _ (up G) U V'
    (finiteAuxiliary_pattern_order i₀ e f typical normalizedTypical room)
  rw [show W.base (up G) = C (W.base G) from rfl] at h
  let y := Sum.elim (fun i => (up G)^e i*U i) V'
  have eq : waeval y f = waeval y (MvPolynomial.map (algebraMap K R) f) := by
    have c := ringHom_waeval (RingHom.id M) (algebraMap K R)
      (fun z => by exact (IsScalarTower.algebraMap_apply K R M z).symm) y f
    simpa only [RingHom.id_apply,W.map_id] using c
  exact eq ▸ h

/-- The special auxiliary scale pays for both increment orders and
for the typical-slot deviation in the pattern. -/
theorem finiteAuxiliary_four_pair_jet_room {A P b d j : ℕ}
    (hs : 1 ≤ s) (hA : 2^1000*s^4 ≤ A) (hd : d ≤ 8000)
    (hj : j ≤ (16*s+1)*P)
    (hb : (b:ℝ) ≤ ((d:ℝ)-1-1/1000)*A*P) :
    let D : ℝ := (A:ℝ)*P
    let δ := (1/(2:ℝ)^40)*D/(8*8)
    ((b+(2000+s)*j:ℕ):ℝ)+D+2*δ ≤ (D-2*δ)*d := by
  intro D δ
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hs₀ : (0:ℝ) ≤ s := Nat.cast_nonneg s
  have hA' : (2:ℝ)^1000*(s:ℝ)^4 ≤ A := by exact_mod_cast hA
  have hj' : (j:ℝ) ≤ (16*(s:ℝ)+1)*P := by exact_mod_cast hj
  have hP : (0:ℝ) ≤ P := Nat.cast_nonneg P
  have hsmall : (2000+(s:ℝ))*(16*(s:ℝ)+1) ≤ (A:ℝ)/2000 := by
    calc
      _ ≤ (2001*(s:ℝ))*(17*(s:ℝ)) := by
        exact mul_le_mul (by linarith only [hs']) (by linarith only [hs'])
          (by positivity) (by positivity)
      _ = 34017*(s:ℝ)^2 := by ring
      _ ≤ ((2:ℝ)^1000/2000)*(s:ℝ)^4 := by
        have hpow : (2:ℝ)^27 ≤ (2:ℝ)^1000 := pow_le_pow_right₀ (by norm_num) (by decide)
        have hcoef : (34017:ℝ) ≤ (2:ℝ)^27/2000 := by norm_num
        apply mul_le_mul (hcoef.trans (div_le_div_of_nonneg_right hpow (by positivity)))
          (pow_le_pow_right₀ hs' (by decide))
          (by positivity) (by positivity)
      _ ≤ _ := by linarith only [hA']
  have hcost : (2000+(s:ℝ))*j ≤ D/2000 := calc
    _ ≤ (2000+(s:ℝ))*((16*(s:ℝ)+1)*P) :=
      mul_le_mul_of_nonneg_left hj' (by positivity)
    _ = ((2000+(s:ℝ))*(16*(s:ℝ)+1))*P := by ring
    _ ≤ ((A:ℝ)/2000)*P := mul_le_mul_of_nonneg_right hsmall hP
    _ = D/2000 := by dsimp only [D]; ring
  have hdeviation : 2*δ*((d:ℝ)+1) ≤ D/2000 := by
    have hd' : (d:ℝ) ≤ 8000 := by exact_mod_cast hd
    calc
      _ ≤ 2*δ*8001 := mul_le_mul_of_nonneg_left (by linarith only [hd'])
        (by dsimp only [δ,D]; positivity)
      _ = (2*(1/(2:ℝ)^40)/(8*8)*8001)*D := by dsimp only [δ]; ring
      _ ≤ _ := by
        rw [div_eq_mul_inv D,mul_comm D]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by dsimp only [D]; positivity)
  push_cast
  have hb' : (b:ℝ) ≤ ((d:ℝ)-1-1/1000)*D := by
    simpa only [D,mul_assoc] using hb
  linarith only [hb',hcost,hdeviation]

#print axioms finiteAuxiliary_pattern_order
#print axioms finiteAuxiliary_pattern_jet
#print axioms finiteAuxiliary_four_pair_jet_room

end
end RadicalMultiplicity
