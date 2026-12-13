import FiniteDigitCoefficientBounds
import FiniteAuxiliaryPolynomial
import FiniteDerivativeIdentity

/-! The two representatives on the assembled target and helper
labels. The separating derivative is chosen once at the target. -/

namespace RadicalMultiplicity

open OAI.NumberTheory.ABC.Witt MvPolynomial
open Finsupp (weight)
open scoped Classical BigOperators

noncomputable section

variable {J σ ν Λ K : Type} [Fintype J] [Fintype ν] [DecidableEq ν] [Field K]
variable {p s : ℕ} [Fact p.Prime] [NeZero s] [CharP K p]

private def liftDigit (f : MvPolynomial σ ℤ) : MvPolynomial σ (W p s K) :=
  map (Int.castRingHom (W p s K)) f

def digitCoordinate (f : MvPolynomial σ ℤ) : W p s (WP σ s K) :=
  expandW (liftDigit f)

/-- The ordinary digit polynomial for each of the two linear forms
in a pair. -/
def finiteDigit_pairCode (d : J → Bool → Bool → ℤ)
    (x : J⊕J → MvPolynomial σ ℤ) : J⊕J → MvPolynomial σ ℤ :=
  finitePairValue (fun i b a => C (d i b a)) x

private theorem finiteDigit_pairCode_eval (d : J → Bool → Bool → ℤ)
    (x : J⊕J → MvPolynomial σ ℤ) (i : J⊕J) :
    digitCoordinate (p := p) (s := s) (K := K) (finiteDigit_pairCode d x i) =
      finitePairValue (fun i b a => W.map C (d i b a : W p s K))
        (fun i => digitCoordinate (p := p) (s := s) (K := K) (x i)) i := by
  rcases i with i | i <;>
    simp [finiteDigit_pairCode,finitePairValue,digitCoordinate,liftDigit]

private theorem finiteDigit_pairCode_degree (d : J → Bool → Bool → ℤ)
    (x : J⊕J → MvPolynomial σ ℤ) {L : ℕ} (h : ∀ j, (x j).totalDegree ≤ L) (j : J⊕J) :
    (finiteDigit_pairCode d x j).totalDegree ≤ L := by
  have row (i : J) (r : Bool) :
      (C (d i r false)*x (.inl i)+C (d i r true)*x (.inr i)).totalDegree ≤ L := by
    apply (totalDegree_add ..).trans
    apply max_le
    · simpa only [totalDegree_C,zero_add] using ((totalDegree_mul ..).trans
        (Nat.add_le_add_left (h (.inl i)) ((C (d i r false) : MvPolynomial σ ℤ).totalDegree)))
    · simpa only [totalDegree_C,zero_add] using ((totalDegree_mul ..).trans
        (Nat.add_le_add_left (h (.inr i)) ((C (d i r true) : MvPolynomial σ ℤ).totalDegree)))
  cases j with
  | inl i => exact row i false
  | inr i => exact row i true

private theorem digitCoordinate_degree (f : MvPolynomial σ ℤ) {L : ℕ} (h : f.totalDegree ≤ L) :
    WDeg (wt p) (L:ℝ) (digitCoordinate (p := p) (s := s) (K := K) f) :=
  (((Deg.total f).mono (by exact_mod_cast h)).map _).expandW

theorem finiteDigit_base_degree (f : MvPolynomial σ ℤ) :
    Deg (wt p) (f.totalDegree:ℝ) (finiteDigit_base (s := s) (K := K) f) := by
  apply (Deg.total f).aeval
  intro j
  exact Deg.X (by simp [wt])

theorem finiteDigit_base_energy (f : MvPolynomial σ ℤ) :
    Deg (energy p) 0 (finiteDigit_base (s := s) (K := K) f) := by
  have h : Deg (fun _ : σ => (0:ℝ)) 0 f := by
    intro m _
    rw [Finsupp.weight_apply]
    simp [Finsupp.sum]
  apply h.aeval
  intro j
  exact Deg.X (by simp [energy])

private theorem finiteDigit_weight_nat (m : AuxiliaryIncrement J×Fin s →₀ ℕ) :
    weight (wt p) m = ↑(m.sum fun j k => p^j.2.val*k) := by
  rw [Finsupp.weight_apply]
  simp only [Finsupp.sum,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,nsmul_eq_mul,wt,mul_comm]

/-- Specialize the auxiliary polynomial to the original digit
coordinates. The marked equations and Bézout identities need only
hold at the actual integer labels. -/
theorem finiteDigit_representatives_of_patterns
    (labels : Λ → σ → ℤ) (x : J⊕J → MvPolynomial σ ℤ)
    (g h : ν → MvPolynomial σ ℤ) (y : ν → J → MvPolynomial σ ℤ)
    (d : ν → J → Bool → Bool → ℤ) (c : ν → J → Bool → Bool → W p s K)
    (b : ν → ℕ) (e : ν → J → ℕ)
    (inverse : ∀ i (z : J⊕J → W p s (WP (J⊕J) s (WP σ s K))),
      finitePairValue (fun j r a => W.map C (W.map C (c i j r a)))
        (finitePairValue (fun j r a => W.map C (W.map C (d i j r a : W p s K))) z) = z)
    (quot : ∀ z i j, eval (labels z) (finiteDigit_pairCode (d i) x (.inl j)) =
      (eval (labels z) (g i))^e i j * eval (labels z) (y i j))
    (bez : ∀ z, ∑ i, eval (labels z) (h i) *
      ∏ j ∈ Finset.univ.erase i, (eval (labels z) (g j))^b j = 1)
    (hg : ∀ i, finiteDigit_base (s := s) (K := K) (g i) ≠ 0)
    {E L : ℕ} (he : ∀ i j, e i j ≤ E)
    (hx : ∀ j, (x j).totalDegree ≤ L) (hdg : ∀ i, (g i).totalDegree ≤ L)
    (hdy : ∀ i j, (y i j).totalDegree ≤ L) (hdh : ∀ i, (h i).totalDegree ≤ L)
    (f : WP (J⊕J) s K) {total : ℝ} (hTotal : Deg (wt p) total f)
    (α : (J⊕J)×Fin s →₀ ℕ) {q : ℝ}
    (hα : weight (wt p) α ≤ q)
    (divides : ∀ i m, weight (wt p) m ≤ q+((p^(s-1):ℕ):ℝ)/2 →
      (W.base (digitCoordinate (p := p) (s := s) (K := K) (g i)))^(b i*p^(s-1)) ∣
        (auxiliaryJetExpression (e i) (digitCoordinate (p := p) (s := s) (K := K) (g i))
          (fun j => digitCoordinate (p := p) (s := s) (K := K) (y i j))
          (fun j => digitCoordinate (p := p) (s := s) (K := K) (finiteDigit_pairCode (d i) x (.inr j)))
          (map C (auxiliaryPairChart (c i) f))).coeff m) :
    let F := waeval (fun i => digitCoordinate (p := p) (s := s) (K := K) (x i)) (invDeriv p α f)
    let m₀ := ∏ i, (g i)^b i
    ∃ U : WP σ s K,
      Deg (wt p) (total*((E:ℝ)+1)*L+((p^(s-1):ℕ):ℝ)*L) U ∧
      Deg (energy p) (((s:ℝ)-1)*total) U ∧
      ∀ z, Jet (fun j => (labels z j : W p s K)) (((p^(s-1):ℕ):ℝ)/2) F
        ((finiteDigit_base m₀)^(p^(s-1))*U) := by
  intro F m₀
  let G (i : ν) : W p s (WP σ s K) := digitCoordinate (p := p) (s := s) (K := K) (g i)
  let Y (i : ν) (j : J) : W p s (WP σ s K) := digitCoordinate (p := p) (s := s) (K := K) (y i j)
  let V (i : ν) (j : J) : W p s (WP σ s K) :=
    digitCoordinate (p := p) (s := s) (K := K) (finiteDigit_pairCode (d i) x (.inr j))
  let D (i : ν) (j : J) := liftDigit (p := p) (s := s) (K := K) (finiteDigit_pairCode (d i) x (.inl j)) -
    liftDigit (p := p) (s := s) (K := K) (g i)^e i j * liftDigit (p := p) (s := s) (K := K) (y i j)
  let T (i : ν) := chartIncrements (fun j r a => W.map C (d i j r a : W p s K))
    (auxiliaryJetExpression (e i) (G i) (Y i) (V i) (map C (auxiliaryPairChart (c i) f)))
  let a : ℝ := ((E:ℝ)+1)*L
  let v (k : Bool) : σ×Fin s → ℝ := if k then energy p else wt p
  let w (k : Bool) (j : J×Fin s) : ℝ := if k then energy p j else a*(p:ℝ)^j.2.val
  let budget (k : Bool) : ℝ := if k then ((s:ℝ)-1)*total else total*a
  let liftBudget (k : Bool) : ℝ := if k then 0 else ((p^(s-1):ℕ):ℝ)*L
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hLa : (L:ℝ) ≤ a := by
    dsimp [a]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (by linarith only [Nat.cast_nonneg (α := ℝ) E] : (1:ℝ) ≤ E+1)
      (Nat.cast_nonneg L)
  have he' (i : ν) (j : J) : (e i j:ℝ)*L+L ≤ a := by
    have h : (e i j:ℝ) ≤ E := by exact_mod_cast he i j
    dsimp [a]
    rw [add_mul,one_mul]
    gcongr
  have expansion (i : ν) : finiteDigitEval (D i) (finiteDigit_derivativeIncrement (T i) α) = F := by
    have pair :
        Sum.elim (fun j => (G i)^e i j*(Y i j)+expandW (D i j)) (V i) =
          finitePairValue (fun j r a => W.map C (d i j r a : W p s K))
            (fun j => digitCoordinate (p := p) (s := s) (K := K) (x j)) := by
      funext j
      cases j with
      | inl j =>
        rw [← finiteDigit_pairCode_eval]
        simp only [Sum.elim_inl,D,map_sub,map_mul,map_pow,G,Y,digitCoordinate]
        ring
      | inr j => exact finiteDigit_pairCode_eval (p := p) (s := s) (K := K) (d i) x (.inr j)
    dsimp only [T]
    rw [finiteDigit_map_pairChart]
    have eq := finiteDigit_chart_derivative (D i) (e i) (G i) (Y i) (V i)
      (fun j r a => W.map C (c i j r a))
      (fun j r a => W.map C (d i j r a : W p s K))
      (fun j => digitCoordinate (p := p) (s := s) (K := K) (x j)) (map C f) α pair (inverse i)
    rw [eq,← map_invDeriv,waeval]
    change (aeval _) (map (algebraMap K (WP σ s K)) (invDeriv p α f)) = F
    exact aeval_map_algebraMap ..
  have vanishes (z : Λ) (i : ν) (j : J) : eval (fun k => (labels z k : W p s K)) (D i j) = 0 := by
    simp only [D,map_sub,map_mul,map_pow,liftDigit,finiteDigit_witt_eval]
    rw [quot z i j,Int.cast_mul,Int.cast_pow,sub_self]
  have divT (i : ν) (m : AuxiliaryIncrement J×Fin s →₀ ℕ)
      (hm : weight (wt p) m ≤ q+((p^(s-1):ℕ):ℝ)/2) :
      (finiteDigit_base (K := K) (s := s) (g i))^(b i*p^(s-1)) ∣ (T i).coeff m := by
    have div := finiteDigit_chartIncrements_dvd (fun j r a => W.map C (d i j r a : W p s K))
      _ _ (divides i)
    simpa only [T,G,Y,V,digitCoordinate,liftDigit,finiteDigit_base_expand] using div m hm
  have hcoeff (i : ν) (k : Bool) (m : J×Fin s →₀ ℕ) :
      Deg (v k) (budget k-weight (w k) m) ((finiteDigit_derivativeIncrement (T i) α).coeff m) := by
    cases k
    · apply finiteDigit_coefficient_budget (w := fun j => a*(p:ℝ)^j.val) (hw := fun _ => by positivity)
      exact finiteDigit_chart_degree (fun j r a => (d i j r a : W p s K)) (c i) (e i)
        (G i) (Y i) (V i) ha (digitCoordinate_degree _ (hdg i))
        (fun j => digitCoordinate_degree _ (hdy i j))
        (fun j => (digitCoordinate_degree _ (finiteDigit_pairCode_degree (d i) x hx (.inr j))).mono hLa)
        (he' i) hTotal
    · apply finiteDigit_coefficient_budget (w := fun j => (j.val:ℝ)*(p:ℝ)^j.val)
        (hw := fun _ => by positivity)
      exact finiteDigit_chart_energy (fun j r a => (d i j r a : W p s K)) (c i) (e i)
        (G i) (Y i) (V i) (WEnergy.expandW _) (fun _ => WEnergy.expandW _) (fun _ => WEnergy.expandW _)
        hTotal.to_energy
  have hdifference (i : ν) (k : Bool) (j : J×Fin s) :
      Deg (v k) (w k j) ((expandW (D i j.1)).slot j.2) := by
    cases k
    · have hl : Deg 1 (L:ℝ) (liftDigit (p := p) (s := s) (K := K)
          (finiteDigit_pairCode (d i) x (.inl j.1))) :=
        ((Deg.total _).mono (by exact_mod_cast finiteDigit_pairCode_degree (d i) x hx (.inl j.1))).map _
      have hg' : Deg 1 (L:ℝ) (liftDigit (p := p) (s := s) (K := K) (g i)) :=
        ((Deg.total _).mono (by exact_mod_cast hdg i)).map _
      have hy' : Deg 1 (L:ℝ) (liftDigit (p := p) (s := s) (K := K) (y i j.1)) :=
        ((Deg.total _).mono (by exact_mod_cast hdy i j.1)).map _
      exact ((hl.mono hLa).sub (((hg'.pow _).mul hy').mono (he' i j.1))).expandW j.2
    · exact WEnergy.expandW _ j.2
  have hbezDegree (i : ν) (k : Bool) :
      Deg (v k) (liftBudget k) ((finiteDigit_base (K := K) (s := s) (h i))^p^(s-1)) := by
    cases k
    · exact (((finiteDigit_base_degree _).mono (by exact_mod_cast hdh i)).pow _)
    · simpa only [v,liftBudget,if_true,mul_zero] using (finiteDigit_base_energy (p := p) (h i)).pow (p^(s-1))
  obtain ⟨U,hU,hjet⟩ := finiteDigit_label_bounded_representatives labels g h b D F T α hα
    expansion vanishes bez hg divT v w budget liftBudget
    (by intro k j; cases k; exact wt_nonneg _ _; exact energy_nonneg _ _)
    (fun i k m _ => hcoeff i k m) hdifference hbezDegree
  exact ⟨U,(hU false).mono (by dsimp [budget,liftBudget,a]; rw [mul_assoc]),
    by simpa [v,budget,liftBudget] using hU true,hjet⟩

/-- An elimination polynomial nonzero at a target selects a
nonzero invariant derivative of the required weight there. -/
theorem finiteDigit_find_derivative (x : J⊕J → MvPolynomial σ ℤ)
    (z : σ → ℤ) (f : WP (J⊕J) s K) (g : MvPolynomial (J⊕J) K)
    (I : Finset ((J⊕J)×Fin s →₀ ℕ)) (R : ((J⊕J)×Fin s →₀ ℕ) → WP (J⊕J) s K)
    (eq : aeval (fun i => X (i,0)^p^(s-1)) g = ∑ i ∈ I, R i*invDeriv p i f)
    (hne : eval (fun i => (eval z (x i) : K)) g ≠ 0) :
    ∃ α ∈ I, waeval (fun j => (z j : W p s K))
      (waeval (fun i => digitCoordinate (p := p) (s := s) (K := K) (x i)) (invDeriv p α f)) ≠ 0 := by
  let X' (i : J⊕J) : W p s K := (eval z (x i) : ℤ)
  have hfrob (w : ℤ) : (w : K)^(p^(s-1)) = w := by rw [← iterateFrobenius_def,map_intCast]
  have eq' := congrArg (waeval X') eq
  have lhs : waeval X' (aeval (fun i : J⊕J => (X (i,0) : WP (J⊕J) s K)^p^(s-1)) g) =
      eval (fun i => (eval z (x i) : K)) g := by
    have e : (waeval X').comp (aeval (fun i : J⊕J => (X (i,0) : WP (J⊕J) s K)^p^(s-1))) =
        aeval (fun i => (eval z (x i) : K)) := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply,aeval_X,aeval_X,map_pow,waeval_X,← W.base_apply]
      simpa only [X',map_intCast] using hfrob (eval z (x i))
    exact DFunLike.congr_fun e g
  rw [lhs,map_sum] at eq'
  by_contra! hn
  apply hne
  rw [eq']
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [map_mul]
  have h := hn i hi
  rw [algHom_waeval] at h
  have hz : (fun j => W.map (waeval (fun j => (z j : W p s K))) (digitCoordinate (p := p) (s := s) (K := K) (x j))) = X' := by
    funext j
    rw [digitCoordinate,map_waeval_expandW_self,liftDigit,finiteDigit_witt_eval]
  rw [hz] at h
  rw [h,mul_zero]

private theorem finiteDigit_scaled_degree {Θ : Type} [Fintype Θ] [DecidableEq Θ]
    (f : WP Θ s K) {D : ℝ} (v : Θ → ℝ) (hv : ∀ i, 0 ≤ v i)
    (h : ∀ i, Deg (finiteAuxiliary_variable_weight p i) D f) :
    Deg (scaledWt p v) (D*∑ i, v i) f := by
  intro m hm
  have eq : weight (scaledWt p v) m =
      ∑ i, v i * weight (finiteAuxiliary_variable_weight p i) m := by
    symm
    simp only [Finsupp.weight_eq_sum,nsmul_eq_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j.1]
    · simp only [finiteAuxiliary_variable_weight,ite_true,scaledWt]
      ring
    · intro i _ hi
      simp [finiteAuxiliary_variable_weight,hi.symm]
    · simp
  rw [eq,mul_comm D,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i m hm) (hv i)

/-- The first representative pays the actual sum of digit degrees
and preserves the energy bound from the auxiliary polynomial. -/
theorem finiteDigit_first_bounds {Θ : Type} [Fintype Θ] [DecidableEq Θ]
    (x : Θ → MvPolynomial σ ℤ) (f : WP Θ s K) (α : Θ×Fin s →₀ ℕ) {D total : ℝ}
    (hvar : ∀ i, Deg (finiteAuxiliary_variable_weight p i) D f)
    (hTotal : Deg (wt p) total f) :
    let F : WP σ s K := waeval (fun i => digitCoordinate (p := p) (s := s) (K := K) (x i)) (invDeriv p α f)
    Deg (wt p) (D*∑ i, ((x i).totalDegree:ℝ)) F ∧
      Deg (energy p) (((s:ℝ)-1)*total) F := by
  intro F
  let v (i : Θ) : ℝ := (x i).totalDegree
  have hv (i : Θ) : 0 ≤ v i := Nat.cast_nonneg _
  have ha := ((finiteDigit_scaled_degree f v hv hvar).invDeriv_scaled α).mono
    (sub_le_self _ (weight_nonneg (scaledWt_nonneg p hv) α))
  have hEnergy := ((hTotal.invDeriv α).mono
    (sub_le_self _ (weight_nonneg (wt_nonneg p) α))).to_energy
  refine ⟨ha.waeval_scaled (fun i => ?_),hEnergy.waeval_energy (fun i => WEnergy.expandW _)⟩
  exact ((Deg.total (x i)).map _).expandW

/-- The auxiliary polynomial and two-increment conditions used to build the
digit representatives. The degree scales and pattern orders are shared by
the elimination and the Taylor certificate. -/
def FiniteDigitAuxiliary (A : ℕ) (ε : ℝ) {N r : ℕ} (e : Fin N → Fin r → ℕ)
    (b : Fin N → ℕ) (d : Fin N → Fin r → Bool → Bool → ℤ) : Prop :=
  let P := p^(s-1)
  ∃ f : WP (Fin r⊕Fin r) s K, f ≠ 0 ∧
    Deg (wt p) (((2*(r:ℝ))+1)*((A*P:ℕ):ℝ)) f ∧
    (∀ j, Deg (finiteAuxiliary_variable_weight p j) ((1+ε)*(A*P:ℕ)) f) ∧
    ∀ (i : Fin N) (R : Type) [CommRing R] [IsDomain R] [CharP R p] [Algebra K R]
      (G : W p s R) (_ : W.base G ≠ 0) (Y V : Fin r → W p s R)
      (a : AuxiliaryIncrement (Fin r)×Fin s →₀ ℕ),
      a.sum (fun j k => p^j.2.val*k) ≤ (2*(2*r)*s+1)*P →
      (W.base G)^(b i*P) ∣
        (auxiliaryJetExpression (e i) G Y V
          (map (algebraMap K R) (auxiliaryPairChart
            (fun j a b => (finitePairAdjugate (d i) j a b : W p s K)) f))).coeff a

open OAI.NumberTheory.ABC.Zero (jump) in
set_option maxHeartbeats 1800000 in
/-- Fix the auxiliary and elimination polynomials before choosing
a target. The target and all of its helpers then use the same two
jet representatives on the original digit slots. -/
theorem finiteDigit_representatives_of_auxiliary [PerfectRing K p] {A E N r : ℕ} [NeZero r] {ε : ℝ}
    (hs : 2 ≤ s) (hpElim : jump^[(2*r)*(s-1)] ((2*r+1)*A) < p)
    (e : Fin N → Fin r → ℕ) (he : ∀ i j, e i j ≤ E) (b : Fin N → ℕ)
    (d : Fin N → Fin r → Bool → Bool → ℤ)
    (det : ∀ i j, d i j false false*d i j true true-d i j false true*d i j true false = 1)
    (auxiliary : FiniteDigitAuxiliary (p := p) (s := s) (K := K) A ε e b d) :
    let P := p^(s-1)
    ∃ (f : WP (Fin r⊕Fin r) s K) (B : MvPolynomial (Fin r⊕Fin r) K),
      f ≠ 0 ∧ B ≠ 0 ∧ B.totalDegree ≤ jump^[(2*r)*(s-1)] ((2*r+1)*A) ∧
      (∀ j, Deg (finiteAuxiliary_variable_weight p j) ((1+ε)*(A*P:ℕ)) f) ∧
      ∀ {Λ : Type}
        {Digit : FiniteHelperPart (Fin N×Fin r) (Fin r⊕Fin r) N → Type} [∀ i, Fintype (Digit i)]
        (order : ∀ i, Digit i → ℕ) (labels : Λ → FiniteDigitAxis Digit → ℤ) (target : Λ) (L : ℕ),
        let code := finiteDigitCode order
        let x : Fin r⊕Fin r → MvPolynomial (FiniteDigitAxis Digit) ℤ := fun j => code (.inl j)
        let g (i : Fin N) := code (.inr (.inl i))
        let y (i : Fin N) (j : Fin r) := code (.inr (.inr (.inl (i,j))))
        let h (i : Fin N) := code (.inr (.inr (.inr i)))
        let m₀ := ∏ i, (g i)^b i
        (∀ i, (code i).totalDegree ≤ L) →
        (∀ z i j, eval (labels z) (finiteDigit_pairCode (d i) x (.inl j)) =
          (eval (labels z) (g i))^e i j * eval (labels z) (y i j)) →
        (∀ z, ∑ i, eval (labels z) (h i) *
          ∏ j ∈ Finset.univ.erase i, (eval (labels z) (g j))^b j = 1) →
        (∀ i, (eval (labels target) (g i) : K) ≠ 0) →
        eval (fun j => (eval (labels target) (x j) : K)) B ≠ 0 →
        ∃ (α : (Fin r⊕Fin r)×Fin s →₀ ℕ) (U : WP (FiniteDigitAxis Digit) s K),
          weight (wt p) α ≤ (2*(2*(r:ℝ)))*s*(P:ℝ) ∧
          let F := waeval (fun i => digitCoordinate (p := p) (s := s) (K := K) (x i)) (invDeriv p α f)
          Deg (wt p) (((1+ε)*(A*P:ℕ))*∑ j, ((x j).totalDegree:ℝ)) F ∧
          Deg (energy p) (((s:ℝ)-1)*((2*(r:ℝ)+1)*((A*P:ℕ):ℝ))) F ∧
          Deg (wt p) ((((2*(r:ℝ)+1)*((A*P:ℕ):ℝ)*((E:ℝ)+1)+(P:ℝ))*L)) U ∧
          Deg (wt p) ((((2*(r:ℝ)+1)*((A*P:ℕ):ℝ)*((E:ℝ)+1)+(P:ℝ))*L)+(P:ℝ)*m₀.totalDegree)
            ((finiteDigit_base m₀)^P*U) ∧
          Deg (energy p) (((s:ℝ)-1)*((2*(r:ℝ)+1)*((A*P:ℕ):ℝ))) U ∧
          Deg (energy p) (((s:ℝ)-1)*((2*(r:ℝ)+1)*((A*P:ℕ):ℝ))) ((finiteDigit_base m₀)^P*U) ∧
          waeval (fun j => (labels target j : W p s K)) F ≠ 0 ∧
          waeval (fun j => (labels target j : W p s K)) ((finiteDigit_base m₀)^P*U) ≠ 0 ∧
          ∀ z, Jet (fun j => (labels z j : W p s K)) ((P:ℝ)/2) F
            ((finiteDigit_base m₀)^P*U) := by
  intro P
  have : Nonempty (Fin r) := ⟨⟨0,Nat.pos_of_ne_zero (NeZero.ne r)⟩⟩
  let c (i : Fin N) (j : Fin r) (a b : Bool) : W p s K := finitePairAdjugate (d i) j a b
  obtain ⟨f,hf,hdeg,hvar,aux⟩ := auxiliary
  have eqDeg : Deg (wt p) ((((2*r+1)*A:ℕ):ℝ)*(p:ℝ)^(s-1)) f := by
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,mul_assoc] using hdeg
  have hcard : Fintype.card (Fin r⊕Fin r) = 2*r := by simp [two_mul]
  have hpElim' : jump^[Fintype.card (Fin r⊕Fin r)*(s-1)] ((2*r+1)*A) < p := by
    simpa only [hcard] using hpElim
  obtain ⟨B,hB,hBdeg,I,R,hI,eq⟩ :=
    FiniteElimination.identity_at_recurrence (show 1 < s by omega) hpElim' hf eqDeg
  refine ⟨f,B,hf,hB,by simpa only [hcard] using hBdeg,hvar,?_⟩
  intro Λ Digit inst order labels target L code x g y h m₀ hL quot bez hdiv hnonzero
  obtain ⟨α,hαI,hnz⟩ := finiteDigit_find_derivative x (labels target) f B I R eq hnonzero
  have hα : weight (wt p) α ≤ (2*(2*(r:ℝ)))*s*(P:ℝ) := by
    simpa only [P,Nat.cast_pow,hcard,Nat.cast_mul,Nat.cast_ofNat] using (hI α hαI).1
  have hinv (i : Fin N) (z : Fin r⊕Fin r → W p s (WP (Fin r⊕Fin r) s (WP (FiniteDigitAxis Digit) s K))) :
      finitePairValue (fun j r a => W.map C (W.map C (c i j r a)))
        (finitePairValue (fun j r a => W.map C (W.map C (d i j r a : W p s K))) z) = z := by
    simpa only [c,map_intCast,Int.coe_castRingHom] using
      finitePairAdjugate_inverse (Int.castRingHom _) (d i) (det i) z
  have hg (i : Fin N) : finiteDigit_base (s := s) (K := K) (g i) ≠ 0 := by
    intro hh
    apply hdiv i
    have hh' := congrArg (waeval (R := K) (fun j => (labels target j : W p s K))) hh
    rwa [finiteDigit_base_eval,map_zero] at hh'
  obtain ⟨U,hUd,hUe,hU⟩ := finiteDigit_representatives_of_patterns labels x g h y d c b e hinv quot bez hg
    he (fun j => hL (.inl j)) (fun i => hL (.inr (.inl i)))
    (fun i j => hL (.inr (.inr (.inl (i,j))))) (fun i => hL (.inr (.inr (.inr i))))
    f hdeg α hα
    (by
      intro i m hm
      have hbase : W.base (digitCoordinate (p := p) (s := s) (K := K) (g i)) ≠ 0 := by
        simpa only [digitCoordinate,liftDigit,finiteDigit_base_expand] using hg i
      have hm' : m.sum (fun j k => p^j.2.val*k) ≤ (2*(2*r)*s+1)*P := by
        rw [finiteDigit_weight_nat] at hm
        change ((m.sum fun j k => p^j.2.val*k : ℕ):ℝ) ≤ (2*(2*(r:ℝ)))*s*(P:ℝ)+(P:ℝ)/2 at hm
        exact_mod_cast (show ((m.sum fun j k => p^j.2.val*k : ℕ):ℝ) ≤ (((2*(2*r)*s+1)*P:ℕ):ℝ) by
          simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
          linarith only [hm, Nat.cast_nonneg (α := ℝ) P])
      exact aux i _ (digitCoordinate (p := p) (s := s) (K := K) (g i)) hbase (fun j => digitCoordinate (p := p) (s := s) (K := K) (y i j))
        (fun j => digitCoordinate (p := p) (s := s) (K := K) (finiteDigit_pairCode (d i) x (.inr j))) m hm')
  obtain ⟨degree,energy⟩ := finiteDigit_first_bounds x f α hvar hdeg
  have hnz' : waeval (fun j => (labels target j : W p s K)) ((finiteDigit_base m₀)^P*U) ≠ 0 := by
    rw [← (hU target).waeval (by positivity)]
    exact hnz
  have hUd' : Deg (wt p) ((((2*(r:ℝ)+1)*((A*P:ℕ):ℝ)*((E:ℝ)+1)+(P:ℝ))*L)) U :=
    hUd.mono (by dsimp only [P]; push_cast; ring_nf; rfl)
  have hVd := ((finiteDigit_base_degree (p := p) (s := s) (K := K) m₀).pow P).mul hUd'
  have hVe := ((finiteDigit_base_energy (p := p) (s := s) (K := K) m₀).pow P).mul hUe
  exact ⟨α,U,hα,degree,energy,hUd',hVd.mono (by rw [add_comm]),hUe,
    by simpa only [mul_zero,zero_add] using hVe,hnz,hnz',hU⟩

open OAI.NumberTheory.ABC.Zero (jump) in
set_option maxHeartbeats 1800000 in
/-- Fix the auxiliary and elimination polynomials before choosing
a target. The target and all of its helpers then use the same two
jet representatives on the original digit slots. -/
theorem finiteDigit_four_pair_representatives [IsAlgClosed K] {A N : ℕ}
    (hs : 2 ≤ s) (hlog : (2:ℝ)^400 ≤ Real.log s) (hA : 2^1000*s^4 ≤ A)
    (hp : 2000 < p) (hpElim : jump^[8*(s-1)] (9*A) < p) (hN : 1+2*N ≤ 2^54)
    (i₀ : Fin N → Fin 4) (e : Fin N → Fin 4 → ℕ)
    (he : ∀ i j, e i j ≤ 2000) (he₀ : ∀ i, 0 < e i (i₀ i))
    (d : Fin N → Fin 4 → Bool → Bool → ℤ)
    (det : ∀ i j, d i j false false*d i j true true-d i j false true*d i j true false = 1) :
    let P := p^(s-1)
    ∃ (f : WP (Fin 4⊕Fin 4) s K) (B : MvPolynomial (Fin 4⊕Fin 4) K),
      f ≠ 0 ∧ B ≠ 0 ∧ B.totalDegree ≤ jump^[8*(s-1)] (9*A) ∧
      (∀ j, Deg (finiteAuxiliary_variable_weight p j) ((1+(1:ℝ)/1000)*(A*P:ℕ)) f) ∧
      ∀ {Λ : Type}
        {Digit : FiniteHelperPart (Fin N×Fin 4) (Fin 4⊕Fin 4) N → Type} [∀ i, Fintype (Digit i)]
        (order : ∀ i, Digit i → ℕ) (labels : Λ → FiniteDigitAxis Digit → ℤ) (target : Λ) (L : ℕ),
        let code := finiteDigitCode order
        let x : Fin 4⊕Fin 4 → MvPolynomial (FiniteDigitAxis Digit) ℤ := fun j => code (.inl j)
        let g (i : Fin N) := code (.inr (.inl i))
        let y (i : Fin N) (j : Fin 4) := code (.inr (.inr (.inl (i,j))))
        let h (i : Fin N) := code (.inr (.inr (.inr i)))
        let b (i : Fin N) := auxiliaryPatternOrder A (∑ j, e i j)
        let m₀ := ∏ i, (g i)^b i
        (∀ i, (code i).totalDegree ≤ L) →
        (∀ z i j, eval (labels z) (finiteDigit_pairCode (d i) x (.inl j)) =
          (eval (labels z) (g i))^e i j * eval (labels z) (y i j)) →
        (∀ z, ∑ i, eval (labels z) (h i) *
          ∏ j ∈ Finset.univ.erase i, (eval (labels z) (g j))^b j = 1) →
        (∀ i, (eval (labels target) (g i) : K) ≠ 0) →
        eval (fun j => (eval (labels target) (x j) : K)) B ≠ 0 →
        ∃ (α : (Fin 4⊕Fin 4)×Fin s →₀ ℕ) (U : WP (FiniteDigitAxis Digit) s K),
          weight (wt p) α ≤ 16*s*(P:ℝ) ∧
          let F := waeval (fun i => digitCoordinate (p := p) (s := s) (K := K) (x i)) (invDeriv p α f)
          Deg (wt p) (((1+(1:ℝ)/1000)*(A*P:ℕ))*∑ j, ((x j).totalDegree:ℝ)) F ∧
          Deg (energy p) (((s:ℝ)-1)*(9*((A*P:ℕ):ℝ))) F ∧
          Deg (wt p) (((9*((A*P:ℕ):ℝ)*2001+(P:ℝ))*L)) U ∧
          Deg (wt p) (((9*((A*P:ℕ):ℝ)*2001+(P:ℝ))*L)+(P:ℝ)*m₀.totalDegree)
            ((finiteDigit_base m₀)^P*U) ∧
          Deg (energy p) (((s:ℝ)-1)*(9*((A*P:ℕ):ℝ))) U ∧
          Deg (energy p) (((s:ℝ)-1)*(9*((A*P:ℕ):ℝ))) ((finiteDigit_base m₀)^P*U) ∧
          waeval (fun j => (labels target j : W p s K)) F ≠ 0 ∧
          waeval (fun j => (labels target j : W p s K)) ((finiteDigit_base m₀)^P*U) ≠ 0 ∧
          ∀ z, Jet (fun j => (labels z j : W p s K)) ((P:ℝ)/2) F
            ((finiteDigit_base m₀)^P*U) := by
  have hN' : 1+2*Fintype.card (Fin N) ≤ 2^54 := by simpa only [Fintype.card_fin] using hN
  let c (i : Fin N) (j : Fin 4) (a b : Bool) : W p s K := finitePairAdjugate (d i) j a b
  simpa only [Nat.cast_ofNat,show 2*4 = (8:ℕ) by decide, show 2*4+1 = (9:ℕ) by decide,
      show 2*(4:ℝ)+1 = 9 by norm_num, show 2*(2*(4:ℝ)) = 16 by norm_num,
      show (2000:ℝ)+1 = 2001 by norm_num] using
    (finiteDigit_representatives_of_auxiliary (K := K) (A := A) (E := 2000) (ε := (1:ℝ)/1000)
      hs hpElim e he (fun i => auxiliaryPatternOrder A (∑ j, e i j)) d det
      (by
        unfold FiniteDigitAuxiliary
        simpa only [Nat.cast_ofNat,show 2*(4:ℝ)+1 = 9 by norm_num, show 2*(2*4) = (16:ℕ) by decide] using
          finiteAuxiliary_four_pair_polynomial hs hlog hA hp hN' i₀ e he he₀ c))

#print axioms finiteDigit_representatives_of_auxiliary

#print axioms finiteDigit_representatives_of_patterns
#print axioms finiteDigit_find_derivative
#print axioms finiteDigit_first_bounds
#print axioms finiteDigit_four_pair_representatives

end
end RadicalMultiplicity
