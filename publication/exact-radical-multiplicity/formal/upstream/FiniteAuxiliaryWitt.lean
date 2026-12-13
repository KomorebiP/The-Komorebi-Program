import OAI.NumberTheory.ABC.Witt.Basic
import OAI.NumberTheory.ABC.Witt.Eval
import Mathlib.Algebra.Ring.Divisibility.Lemmas
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.LinearCombination

/-! The common-divisor scaling and the unit-root step of normalization
in the truncated Witt ring. -/

namespace RadicalMultiplicity

open OAI.NumberTheory.ABC.Witt
open scoped Classical

noncomputable section

/-- The scaling vector in the two-increment argument is an exact
multiple of every required power of the common divisor. -/
theorem finiteAuxiliary_teich_factor {p s : ℕ} [Fact p.Prime] [NeZero s]
    {R : Type} [CommRing R] [CharP R p] (G : W p s R) {e E : ℕ} (he : e ≤ E) :
    G^e ∣ (W.teich (W.base G))^(E+s) := by
  apply Commute.pow_dvd_pow_of_sub_pow_eq_zero (n := s) (by omega) (Commute.all ..)
  exact W.pow_s_eq_zero (by simp)

/-- The common scaling acts in each slot by the corresponding
power of the base coordinate. -/
theorem finiteAuxiliary_teich_slot {p s : ℕ} [Fact p.Prime]
    {R : Type} [CommRing R] [CharP R p] (g : R) (x : W p s R) (k : ℕ) (j : Fin s) :
    ((W.teich g)^k * x).slot j = g^(k*p^j.val) * x.slot j := by
  rw [← map_pow, W.slot_teich_mul, ← pow_mul]

private theorem add_pow_squareZero {R : Type} [CommRing R] (x y : R) (hy : y^2 = 0)
    (n : ℕ) : (x+y)^(n+1) = x^(n+1)+((n+1:ℕ):R)*x^n*y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (x+y) (n+1), ih]
    simp only [Nat.cast_add, Nat.cast_one, pow_succ]
    linear_combination ((n:R)+1) * x^n * hy

private theorem finiteAuxiliary_lift_root_step {p s n : ℕ} [Fact p.Prime] [NeZero s]
    {K : Type} [Field K] [CharP K p] {y x : W p s K}
    (e : ℕ) (hb : W.base x ≠ 0) (he : ((e+1:ℕ):K) ≠ 0)
    (hn : 1 ≤ n) (herr : W.Starts n (x^(e+1)-y)) :
    ∃ x' : W p s K, W.base x' = W.base x ∧ W.Starts (n+1) (x'^(e+1)-y) := by
  let u : W p s K := ((e+1:ℕ):W p s K)*x^e
  have hunit : IsUnit u := (W.isUnit_iff _).mpr (by
    simp only [u,map_mul,map_pow,map_natCast]
    exact (isUnit_iff_ne_zero.mpr he).mul ((isUnit_iff_ne_zero.mpr hb).pow e))
  obtain ⟨v,hv⟩ := hunit.exists_right_inv
  let d : W p s K := -(x^(e+1)-y)*v
  have hd : W.Starts n d := herr.neg.mul_right _
  have hd₀ : W.base d = 0 := W.starts_one_iff.mp (hd.mono hn)
  have hd₂ : W.Starts (n+1) (d^2) := by
    rw [pow_two]
    exact (hd.mul hd).mono (by omega)
  let J := W.ideal (p := p) (s := s) (R := K) (n+1)
  let red := Ideal.Quotient.mk J
  have hq₂ : (red d)^2 = 0 := by
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (W.mem_ideal.mpr hd₂)
  have cancel : u*d = y-x^(e+1) := by
    dsimp only [d]
    rw [show u*(-(x^(e+1)-y)*v) = -(x^(e+1)-y)*(u*v) by ring, hv, mul_one, neg_sub]
  have cq := congrArg red cancel
  simp only [u,map_mul,map_pow,map_natCast,map_sub] at cq
  refine ⟨x+d, by rw [map_add,hd₀,add_zero], W.mem_ideal.mp ?_⟩
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change red ((x+d)^(e+1)-y) = 0
  rw [map_sub,map_pow,map_add,add_pow_squareZero _ _ hq₂,cq]
  ring

/-- Every truncated Witt vector with nonzero base has an `e`-th
root when `0 < e < p` and the residue field is algebraically closed.
At each step we correct one more slot through its square-zero layer. -/
theorem finiteAuxiliary_unit_root {p s : ℕ} [Fact p.Prime] [NeZero s]
    {K : Type} [Field K] [CharP K p] [IsAlgClosed K]
    (y : W p s K) (hy : W.base y ≠ 0) {e : ℕ} (he : 0 < e) (hep : e < p) :
    ∃ x : (W p s K)ˣ, (x:W p s K)^e = y := by
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (W.base y) he
  have hc₀ : c ≠ 0 := by
    intro hz
    rw [hz, zero_pow he.ne'] at hc
    exact hy hc.symm
  have he₀ : (e:K) ≠ 0 := by
    intro h
    have hdiv := (CharP.cast_eq_zero_iff K p e).mp h
    exact (not_le_of_gt hep) (Nat.le_of_dvd he hdiv)
  have lift (k : ℕ) : ∃ z : W p s K, W.base z = c ∧ W.Starts (k+1) (z^e-y) := by
    induction k with
    | zero =>
      refine ⟨W.teich c, W.base_teich c, W.starts_one_iff.mpr ?_⟩
      simpa only [map_sub,map_pow,W.base_teich,sub_eq_zero] using hc
    | succ k ih =>
      obtain ⟨z,hz,hz'⟩ := ih
      have he' : e-1+1 = e := by omega
      have hz₀ : W.base z ≠ 0 := hz ▸ hc₀
      obtain ⟨z',hz₁,hz₂⟩ := finiteAuxiliary_lift_root_step (n := k+1) (y := y) (e-1) hz₀
        (by rw [he']; exact he₀) (by omega) (by rwa [he'])
      exact ⟨z',hz₁.trans hz,by simpa only [he',Nat.succ_eq_add_one] using hz₂⟩
  obtain ⟨z,hz,hz'⟩ := lift s
  have hzunit : IsUnit z := (W.isUnit_iff _).mpr (by rw [hz]; exact isUnit_iff_ne_zero.mpr hc₀)
  obtain ⟨u,hu⟩ := hzunit
  refine ⟨u,?_⟩
  rw [hu,← sub_eq_zero]
  exact hz'.eq_zero (by omega)

/-- Undo the normalization of one quotient variable on the locus
where its base is nonzero. The common divisor is rescaled by a unit,
and all the remaining quotient variables are rescaled by inverse
powers of the same unit. -/
theorem finiteAuxiliary_restore_witt {p s : ℕ} [Fact p.Prime] [NeZero s]
    {I K R : Type} [Field K] [CharP K p] [IsAlgClosed K] [CommRing R] [Algebra K R]
    (i₀ : I) (e : I → ℕ) (he : 0 < e i₀) (hep : e i₀ < p)
    (f : WP (I ⊕ I) s K) (k : ℕ) (Y V : I → W p s K) (G : W p s R)
    (hy : W.base (Y i₀) ≠ 0)
    (normalized : ∀ (H : W p s R) (U : I → W p s K), U i₀ = 1 →
      (W.base H)^k ∣ waeval (Sum.elim
        (fun i => H^e i * W.map (algebraMap K R) (U i))
        (fun i => W.map (algebraMap K R) (V i))) f) :
    (W.base G)^k ∣ waeval (Sum.elim
      (fun i => G^e i * W.map (algebraMap K R) (Y i))
      (fun i => W.map (algebraMap K R) (V i))) f := by
  obtain ⟨v,hv⟩ := finiteAuxiliary_unit_root (Y i₀) hy he hep
  let H := G * W.map (algebraMap K R) (v:W p s K)
  let U (i : I) := (↑(v⁻¹) : W p s K)^e i * Y i
  have cancel : (v:W p s K)*↑(v⁻¹) = 1 := Units.mul_inv v
  have hu : U i₀ = 1 := by
    dsimp only [U]
    rw [← hv,← mul_pow,mul_comm _ (v:W p s K),cancel,one_pow]
  have eq (i : I) : H^e i*W.map (algebraMap K R) (U i) =
      G^e i*W.map (algebraMap K R) (Y i) := calc
    _ = G^e i *
        (W.map (algebraMap K R) (v:W p s K) * W.map (algebraMap K R) (↑(v⁻¹) : W p s K))^e i *
        W.map (algebraMap K R) (Y i) := by
      simp only [H,U,mul_pow,map_mul,map_pow]
      ring
    _ = _ := by rw [← map_mul,cancel,map_one,one_pow,mul_one]
  have hh := normalized H U hu
  have hbase : (W.base H)^k =
      (W.base G)^k * (W.base (W.map (algebraMap K R) (v:W p s K)))^k := by
    dsimp only [H]
    rw [map_mul,mul_pow]
  rw [hbase] at hh
  have args :
      (Sum.elim (fun i => H^e i*W.map (algebraMap K R) (U i))
        (fun i => W.map (algebraMap K R) (V i)) : I⊕I → W p s R) =
      Sum.elim (fun i => G^e i*W.map (algebraMap K R) (Y i))
        (fun i => W.map (algebraMap K R) (V i)) := by
    funext j
    cases j with
    | inl i => exact eq i
    | inr i => rfl
  rw [← args]
  exact (dvd_mul_right _ _).trans hh

/-- In the Witt ring the scaled perturbation is absorbed into each
quotient variable before any slot coefficient is extracted. -/
theorem finiteAuxiliary_absorb_increments {p s : ℕ} [Fact p.Prime] [NeZero s]
    {I K R : Type} [CommRing K] [CommRing R] [CharP R p] [Algebra K R]
    (G : W p s R) (e : I → ℕ) {E : ℕ} (he : ∀ i, e i ≤ E)
    (Y Δ Ξ V : I → W p s R) (f : WP (I ⊕ I) s K) (k : ℕ)
    (unperturbed : ∀ U : I → W p s R, (W.base G)^k ∣
      waeval (Sum.elim (fun i => G^e i*U i) V) f) :
    (W.base G)^k ∣ waeval (Sum.elim
      (fun i => G^e i*Y i+(W.teich (W.base G))^(E+s)*(Δ i+Ξ i)) V) f := by
  choose Q hQ using fun i => finiteAuxiliary_teich_factor G (he i)
  have eq (i : I) : G^e i*Y i+(W.teich (W.base G))^(E+s)*(Δ i+Ξ i) =
      G^e i*(Y i+Q i*(Δ i+Ξ i)) := by rw [hQ i]; ring
  simpa only [eq] using (unperturbed fun i => Y i+Q i*(Δ i+Ξ i))

/-- Convert a lower bound for each supported base exponent into a
divisibility statement in the polynomial ring. -/
theorem finiteAuxiliary_base_term_divides {σ K : Type} [CommRing K] (x : σ)
    (f : MvPolynomial σ K) (d : ℕ) (order : ∀ j ∈ f.support, d ≤ j x) :
    (MvPolynomial.X x)^d ∣ f := by
  classical
  rw [f.as_sum]
  refine Finset.dvd_sum fun j hj => ?_
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_dvd_monomial]
  exact ⟨Or.inr (Finsupp.single_le_iff.mpr (order j hj)), one_dvd _⟩

open MvPolynomial in
private theorem scaled_monomial {σ R : Type} [CommRing R] (g : R)
    (w : σ → ℕ) (a : σ →₀ ℕ) (c : R) :
    aeval (fun j => C (g^w j)*X j) (monomial a c) =
      monomial a (g^(a.sum fun j n => w j*n)*c) := by
  classical
  rw [aeval_monomial]
  simp only [algebraMap_eq, Finsupp.prod, Finsupp.sum, mul_pow, ← map_pow, ← pow_mul]
  rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum, ← mul_assoc, ← map_mul,
    monomial_eq, Finsupp.prod, mul_comm c]

open MvPolynomial in
/-- A simultaneous scaling of all increment slots multiplies a
coefficient by exactly the monomial weight in the scaling exponents. -/
theorem finiteAuxiliary_scaled_coeff {σ R : Type} [CommRing R] (g : R)
    (w : σ → ℕ) (f : MvPolynomial σ R) (a : σ →₀ ℕ) :
    (aeval (fun j => C (g^w j)*X j) f).coeff a =
      g^(a.sum fun j n => w j*n)*f.coeff a := by
  classical
  conv_lhs => rw [f.as_sum]
  simp only [map_sum,scaled_monomial,coeff_sum,coeff_monomial]
  by_cases ha : a ∈ f.support
  · rw [Finset.sum_eq_single_of_mem a ha]
    · simp
    · intro b _ hba
      exact ite_eq_right hba
  · have hz := notMem_support_iff.mp ha
    rw [hz,mul_zero]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hne : b ≠ a := fun h => ha (by rw [← h]; exact hb)
    exact ite_eq_right hne

open MvPolynomial in
/-- Extract a coefficient after the common-divisor scaling and
subtract exactly the weight charged by the two increment tuples. -/
theorem finiteAuxiliary_jet_order {σ R : Type} [CommRing R] [IsDomain R]
    (g : R) (hg : g ≠ 0) (w : σ → ℕ) (f : MvPolynomial σ R) (a : σ →₀ ℕ)
    {b gain : ℕ} (room : b + a.sum (fun j n => w j*n) ≤ gain)
    (scaled : (C g)^gain ∣ aeval (fun j => C (g^w j)*X j) f) :
    g^b ∣ f.coeff a := by
  obtain ⟨q,hq⟩ := scaled
  have coeff_eq := congrArg (fun z : MvPolynomial σ R => z.coeff a) hq
  rw [finiteAuxiliary_scaled_coeff, ← map_pow, coeff_C_mul] at coeff_eq
  have dv : g^gain ∣ g^(a.sum fun j n => w j*n)*f.coeff a := ⟨q.coeff a,coeff_eq⟩
  have h := (pow_dvd_pow g room).trans dv
  rw [add_comm,pow_add] at h
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ hg)).mp h

#print axioms finiteAuxiliary_teich_factor
#print axioms finiteAuxiliary_teich_slot
#print axioms finiteAuxiliary_unit_root
#print axioms finiteAuxiliary_restore_witt
#print axioms finiteAuxiliary_absorb_increments
#print axioms finiteAuxiliary_base_term_divides
#print axioms finiteAuxiliary_scaled_coeff
#print axioms finiteAuxiliary_jet_order

end
end RadicalMultiplicity
