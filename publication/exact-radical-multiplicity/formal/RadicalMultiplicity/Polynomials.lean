import RadicalMultiplicity.Specialization
import RadicalMultiplicity.Counting
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Fin.Tuple.Finset
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

/-! The specialization theorem applied to bounded-degree monomial evaluations. -/

namespace RadicalMultiplicity

open scoped BigOperators

set_option autoImplicit false

private theorem castMonomial {σ K : Type*} [CommRing K] (m : σ →₀ ℕ) (x : σ → ℤ) :
    (↑(m.prod fun i e => x i ^ e) : K) = m.prod fun i e => (x i : K) ^ e := by
  change Int.castRingHom K (m.prod fun i e => x i ^ e) = _
  simp only [map_finsuppProd, map_pow]
  rfl

/-- A finite list of distinct monomials of bounded total degree specializes
from a family of nonzero residue equations to a common rational equation. -/
theorem rational_equation
    {σ ι τ κ : Type*} [Fintype ι] (exponent : ι → σ →₀ ℕ)
    (hexponent : Function.Injective exponent) (D : ℕ)
    (hdegree : ∀ j, (exponent j).sum (fun _ e => e) ≤ D)
    (point : τ → σ → ℤ) (size : κ → ℕ)
    (K : κ → Type*) [∀ k, Field (K k)] (coeff : ∀ k, ι → K k)
    (unbounded : ∀ N, ∃ k, N ≤ size k)
    (preserve : ∀ z : ℤ, z ≠ 0 → ∃ N, ∀ k, N ≤ size k → (z : K k) ≠ 0)
    (nonzero : ∀ k, coeff k ≠ 0)
    (vanish : ∀ a, ∃ N, ∀ k, N ≤ size k →
      ∑ j, ((exponent j).prod fun i e => (point a i : K k) ^ e) * coeff k j = 0) :
    ∃ p : MvPolynomial σ ℚ, p ≠ 0 ∧ p.totalDegree ≤ D ∧
      ∀ a, MvPolynomial.eval (fun i => (point a i : ℚ)) p = 0 := by
  classical
  obtain ⟨c, hc, hcv⟩ := rational_annihilator
    (fun a j => (exponent j).prod fun i e => point a i ^ e)
    size K coeff unbounded preserve nonzero (by simpa only [castMonomial] using vanish)
  let p : MvPolynomial σ ℚ := ∑ j, MvPolynomial.monomial (exponent j) (c j)
  have hcoeff (j : ι) : p.coeff (exponent j) = c j := by
    simp [p, MvPolynomial.coeff_monomial, hexponent.eq_iff]
  have hp : p ≠ 0 := by
    intro hz
    apply hc
    funext j
    rw [← hcoeff j, hz]
    simp
  refine ⟨p, hp, ?_, fun a => ?_⟩
  · apply MvPolynomial.totalDegree_finsetSum_le
    intro j _
    exact (MvPolynomial.totalDegree_monomial_le _ _).trans (hdegree j)
  · simpa only [p, map_sum, MvPolynomial.eval_monomial, castMonomial, mul_comm] using hcv a

private noncomputable def monomials (σ : Type*) [Fintype σ] (D : ℕ) :
    Finset (σ →₀ ℕ) := by
  classical
  exact ((Fintype.piFinset (fun _ : σ => Finset.range (D + 1))).image
    Finsupp.equivFunOnFinite.symm).filter (fun m => m.sum (fun _ e => e) ≤ D)

private theorem mem_monomials {σ : Type*} [Fintype σ] {D : ℕ} (m : σ →₀ ℕ) :
    m ∈ monomials σ D ↔ m.sum (fun _ e => e) ≤ D := by
  classical
  change m ∈ (_ : Finset (σ →₀ ℕ)).filter _ ↔ _
  rw [Finset.mem_filter]
  refine ⟨And.right, fun hm => ⟨?_, hm⟩⟩
  apply Finset.mem_image.mpr
  refine ⟨Finsupp.equivFunOnFinite m, ?_, Finsupp.equivFunOnFinite.symm_apply_apply m⟩
  apply Fintype.mem_piFinset.mpr
  intro i
  apply Finset.mem_range.mpr
  have hi : m i ≤ ∑ j : σ, m j :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (m j)) (Finset.mem_univ i)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hm
  exact Nat.lt_succ_of_le (hi.trans hm)

private theorem expandedPolynomial {σ R : Type*} [Fintype σ] [CommSemiring R]
    (p : MvPolynomial σ R) {D : ℕ} (hp : p.totalDegree ≤ D) :
    (∑ j : monomials σ D, MvPolynomial.monomial j.val (p.coeff j.val)) = p := by
  classical
  have hsub : p.support ⊆ monomials σ D :=
    fun j hj => (mem_monomials j).2 ((MvPolynomial.le_totalDegree hj).trans hp)
  calc
    _ = ∑ j ∈ monomials σ D, MvPolynomial.monomial j (p.coeff j) :=
      Finset.sum_coe_sort (monomials σ D) (fun j => MvPolynomial.monomial j (p.coeff j))
    _ = ∑ j ∈ p.support, MvPolynomial.monomial j (p.coeff j) := by
      symm
      apply Finset.sum_subset hsub
      intro j _ hj
      have hz : p.coeff j = 0 := by simpa [MvPolynomial.mem_support_iff] using hj
      simp [hz]
    _ = p := MvPolynomial.support_sum_monomial_coeff p

/-- Specialization of a family of actual residue polynomials of bounded
degree. Every integral target need only be a zero at sufficiently large
indices depending on that target. -/
theorem specialize_polynomials
    {σ τ κ : Type*} [Fintype σ]
    (D : ℕ) (point : τ → σ → ℤ) (size : κ → ℕ)
    (K : κ → Type*) [∀ k, Field (K k)] (equation : ∀ k, MvPolynomial σ (K k))
    (unbounded : ∀ N, ∃ k, N ≤ size k)
    (preserve : ∀ z : ℤ, z ≠ 0 → ∃ N, ∀ k, N ≤ size k → (z : K k) ≠ 0)
    (nonzero : ∀ k, equation k ≠ 0)
    (degrees : ∀ k, (equation k).totalDegree ≤ D)
    (vanish : ∀ a, ∃ N, ∀ k, N ≤ size k →
      MvPolynomial.eval (fun i => (point a i : K k)) (equation k) = 0) :
    ∃ p : MvPolynomial σ ℚ, p ≠ 0 ∧ p.totalDegree ≤ D ∧
      ∀ a, MvPolynomial.eval (fun i => (point a i : ℚ)) p = 0 := by
  classical
  refine rational_equation (Subtype.val : monomials σ D → _) Subtype.val_injective D
    (fun j => (mem_monomials j.val).1 j.property)
    point size K (fun k j => (equation k).coeff j.val) unbounded preserve ?_ ?_
  · intro k hc
    apply nonzero k
    rw [← expandedPolynomial (equation k) (degrees k)]
    have hzero (j : monomials σ D) : (equation k).coeff j.val = 0 := congrFun hc j
    simp [hzero]
  · intro a
    obtain ⟨N, hN⟩ := vanish a
    refine ⟨N, fun k hk => ?_⟩
    have he := hN k hk
    rw [← expandedPolynomial (equation k) (degrees k), MvPolynomial.eval_sum] at he
    simpa only [MvPolynomial.eval_monomial, mul_comm] using he

/-- The specialization applies over any extension of the prime field. -/
theorem specialize_in_unbounded_characteristic
    {σ τ κ : Type*} [Fintype σ]
    (D : ℕ) (point : τ → σ → ℤ) (p : κ → ℕ)
    (K : κ → Type*) [∀ k, Field (K k)] [∀ k, CharP (K k) (p k)]
    (equation : ∀ k, MvPolynomial σ (K k))
    (unbounded : ∀ N, ∃ k, N ≤ p k)
    (nonzero : ∀ k, equation k ≠ 0)
    (degrees : ∀ k, (equation k).totalDegree ≤ D)
    (vanish : ∀ a, ∃ N, ∀ k, N ≤ p k →
      MvPolynomial.eval (fun i => (point a i : K k)) (equation k) = 0) :
    ∃ q : MvPolynomial σ ℚ, q ≠ 0 ∧ q.totalDegree ≤ D ∧
      ∀ a, MvPolynomial.eval (fun i => (point a i : ℚ)) q = 0 := by
  refine specialize_polynomials D point p K equation unbounded ?_ nonzero degrees vanish
  intro z hz
  refine ⟨z.natAbs + 1, fun k hk hzero => ?_⟩
  have hd := (CharP.intCast_eq_zero_iff (K k) (p k) z).mp hzero
  have hm : p k ∣ z.natAbs := by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd
  exact (Nat.not_lt_of_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hz) hm)) hk

/-- Interpolate in the scale variables and isolate a fixed degree profile.
The coefficients may already include the monomial values at a chosen point. -/
theorem scale_component_vanishes
    {r D : ℕ} {ι : Type*} [Fintype ι]
    (weight : ι → Fin r →₀ ℕ) (values : ι → ℚ) (grid : Finset ℚ)
    (hweight : ∀ j, (weight j).sum (fun _ e => e) ≤ D)
    (hgrid : D < grid.card)
    (hzero : ∀ x : Fin r → ℚ, (∀ i, x i ∈ grid) →
      ∑ j, values j * (weight j).prod (fun i e => x i ^ e) = 0) :
    ∀ w : Fin r →₀ ℕ, ∑ j with weight j = w, values j = 0 := by
  classical
  let q : MvPolynomial (Fin r) ℚ := ∑ j, MvPolynomial.monomial (weight j) (values j)
  have hdeg : q.totalDegree ≤ D := by
    apply MvPolynomial.totalDegree_finsetSum_le
    intro j _
    exact (MvPolynomial.totalDegree_monomial_le _ _).trans (hweight j)
  have hq : q = 0 := by
    by_contra hn
    apply (hgrid.trans_le (grid_card_le_totalDegree hn grid ?_)).not_ge hdeg
    intro x hx
    simpa only [q, map_sum, MvPolynomial.eval_monomial] using hzero x hx
  intro w
  have hw := congrArg (fun p : MvPolynomial (Fin r) ℚ => p.coeff w) hq
  simpa [q, MvPolynomial.coeff_monomial, Finset.sum_filter] using hw

private abbrev PairVars (r : ℕ) := Fin r × Fin 2

private noncomputable def profile {r : ℕ} (m : PairVars r →₀ ℕ) : Fin r →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => m (i, 0) + m (i, 1))

private noncomputable def affineExponent {r : ℕ} (m : PairVars r →₀ ℕ) : Fin r →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => m (i, 0))

private theorem profile_degree {r : ℕ} (m : PairVars r →₀ ℕ) :
    (profile m).sum (fun _ e => e) = m.sum (fun _ e => e) := by
  classical
  simp [Finsupp.sum_fintype, profile, Fintype.sum_prod_type, Fin.sum_univ_two]

private theorem affine_degree {r : ℕ} (m : PairVars r →₀ ℕ) :
    (affineExponent m).sum (fun _ e => e) ≤ m.sum (fun _ e => e) := by
  rw [← profile_degree m]
  simpa [Finsupp.sum_fintype, affineExponent, profile] using
    (Finset.sum_le_sum fun (i : Fin r) (_ : i ∈ Finset.univ) =>
      Nat.le_add_right (m (i, 0)) (m (i, 1)))

private theorem scale_monomial {r : ℕ} (m : PairVars r →₀ ℕ)
    (s : Fin r → ℚ) (x : PairVars r → ℚ) :
    m.prod (fun ij e => (s ij.1 * x ij) ^ e) =
      ((profile m).prod fun i e => s i ^ e) * (m.prod fun ij e => x ij ^ e) := by
  classical
  rw [Finsupp.prod_fintype m (fun ij e => (s ij.1 * x ij) ^ e) (fun _ => pow_zero _)]
  simp only [Finsupp.prod_fintype, pow_zero, implies_true, Fintype.prod_prod_type,
    Fin.prod_univ_two, profile, Finsupp.coe_equivFunOnFinite_symm, pow_add, mul_pow]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  ring

/-- A polynomial is separately homogeneous when every monomial has the
same degree in each pair. -/
def IsSeparatelyHomogeneous {r : ℕ} (p : MvPolynomial (Fin r × Fin 2) ℚ)
    (d : Fin r →₀ ℕ) : Prop := ∀ m ∈ p.support, profile m = d

/-- Each variable has weight one in its own pair and zero elsewhere. -/
noncomputable def pairWeight {r : ℕ} (ij : Fin r × Fin 2) : Fin r →₀ ℕ :=
  Finsupp.single ij.1 1

theorem separatelyHomogeneous_iff_weighted {r : ℕ}
    {p : MvPolynomial (Fin r × Fin 2) ℚ} {d : Fin r →₀ ℕ} :
    IsSeparatelyHomogeneous p d ↔ p.IsWeightedHomogeneous pairWeight d := by
  classical
  have he (m : (Fin r × Fin 2) →₀ ℕ) : Finsupp.weight pairWeight m = profile m := by
    ext i
    rw [Finsupp.weight_eq_sum, Finsupp.finsetSum_apply, Fintype.sum_prod_type]
    simp [pairWeight, profile, Fin.sum_univ_two, Finsupp.single_apply]
  simp only [IsSeparatelyHomogeneous, MvPolynomial.IsWeightedHomogeneous, he,
    MvPolynomial.mem_support_iff]

theorem eval_separatelyHomogeneous_scale {r : ℕ}
    {p : MvPolynomial (Fin r × Fin 2) ℚ} {d : Fin r →₀ ℕ}
    (hp : IsSeparatelyHomogeneous p d) (s : Fin r → ℚ) (x : Fin r × Fin 2 → ℚ) :
    MvPolynomial.eval (fun ij => s ij.1 * x ij) p =
      (d.prod fun i e => s i ^ e) * MvPolynomial.eval x p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  change p.coeff m * (m.prod fun ij e => (s ij.1 * x ij) ^ e) =
    (d.prod fun i e => s i ^ e) * (p.coeff m * (m.prod fun ij e => x ij ^ e))
  rw [scale_monomial, hp m hm]
  ring

/-- Primitive image coordinates and the original integral image give the
same zero condition for a separately homogeneous target equation. -/
theorem eval_separatelyHomogeneous_scale_eq_zero_iff {r : ℕ}
    {p : MvPolynomial (Fin r × Fin 2) ℚ} {d : Fin r →₀ ℕ}
    (hp : IsSeparatelyHomogeneous p d) (s : Fin r → ℚ) (hs : ∀ i, s i ≠ 0)
    (x : Fin r × Fin 2 → ℚ) :
    MvPolynomial.eval (fun ij => s ij.1 * x ij) p = 0 ↔ MvPolynomial.eval x p = 0 := by
  classical
  have hprod : (d.prod fun i e => s i ^ e) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero (d i) (hs i)
  rw [eval_separatelyHomogeneous_scale hp, mul_eq_zero, or_iff_right hprod]

/-- Vanishing on the scale grid gives a separately homogeneous equation
of the same degree, including for pairs with a zero coordinate. -/
theorem descend_scaled_homogeneous_equation {r D : ℕ} {τ : Type*}
    (x : τ → Fin r × Fin 2 → ℚ) (grid : Finset ℚ) (hgrid : D < grid.card)
    (p : MvPolynomial (Fin r × Fin 2) ℚ) (hp : p ≠ 0) (hd : p.totalDegree ≤ D)
    (vanish : ∀ (a : τ) (s : Fin r → ℚ), (∀ i, s i ∈ grid) →
      MvPolynomial.eval (fun ij => s ij.1 * x a ij) p = 0) :
    ∃ q : MvPolynomial (Fin r × Fin 2) ℚ, q ≠ 0 ∧ q.totalDegree ≤ D ∧
      (∃ w, IsSeparatelyHomogeneous q w) ∧ ∀ a, MvPolynomial.eval (x a) q = 0 := by
  classical
  obtain ⟨m,hm⟩ := MvPolynomial.support_nonempty.mpr hp
  let w := profile m
  let q := ∑ j ∈ p.support.filter (fun j => profile j = w), MvPolynomial.monomial j (p.coeff j)
  have hcoeff (j : (Fin r × Fin 2) →₀ ℕ) :
      q.coeff j = if profile j = w then p.coeff j else 0 := by
    by_cases hj : j ∈ p.support
    · simp [q,MvPolynomial.coeff_monomial,hj]
    · have hz : p.coeff j = 0 := by simpa only [MvPolynomial.mem_support_iff,not_ne_iff] using hj
      simp [q,MvPolynomial.coeff_monomial,hj,hz]
  have hne : q ≠ 0 := by
    intro h
    exact (MvPolynomial.mem_support_iff.mp hm) (by simpa [w,h] using (hcoeff m).symm)
  have hsupport : q.support ⊆ p.support := by
    intro j hj
    rw [MvPolynomial.mem_support_iff,hcoeff] at hj
    split at hj
    · exact MvPolynomial.mem_support_iff.mpr hj
    · exact (hj rfl).elim
  have hhom : IsSeparatelyHomogeneous q w := by
    intro j hj
    by_contra h
    exact (MvPolynomial.mem_support_iff.mp hj) (by simp [hcoeff,h])
  refine ⟨q,hne,?_,⟨w,hhom⟩,?_⟩
  · exact (MvPolynomial.totalDegree_le_of_support_subset hsupport).trans hd
  intro a
  let mon := ↥p.support
  have hscale := scale_component_vanishes
    (ι := mon) (fun j => profile j.val)
    (fun j => p.coeff j.val * j.val.prod (fun ij e => x a ij ^ e))
    grid (fun j => (profile_degree j.val).trans_le ((MvPolynomial.le_totalDegree j.property).trans hd))
    hgrid (fun s hs => by
      have hv := vanish a s hs
      rw [MvPolynomial.eval_eq, ← Finset.sum_coe_sort] at hv
      apply Eq.trans _ hv
      refine Finset.sum_congr rfl fun j _ => ?_
      change _ = p.coeff j.val*j.val.prod (fun ij e => (s ij.1*x a ij)^e)
      rw [scale_monomial]
      ring) w
  have eq : q.support = p.support.filter (fun j => profile j = w) := by
    ext j
    by_cases h : profile j = w <;> simp [MvPolynomial.mem_support_iff,hcoeff,h]
  rw [MvPolynomial.eval_eq,eq]
  simp only [Finset.sum_filter]
  rw [← Finset.sum_coe_sort]
  simp only [Finset.sum_filter] at hscale
  convert hscale using 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : profile j.val = w <;> simp [h,hcoeff,Finsupp.prod]

/-- Eventual modular vanishing on the scale grid descends to one rational,
separately homogeneous equation on all integer targets. -/
theorem homogeneous_of_eventual_scaled_residues {r D : ℕ} {τ κ : Type*}
    (x : τ → Fin r × Fin 2 → ℤ)
    (index : κ → ℕ) (K : κ → Type*) [∀ k, Field (K k)] [∀ k, CharP (K k) (index k)]
    (B : ∀ k, MvPolynomial (Fin r × Fin 2) (K k))
    (unbounded : ∀ n, ∃ k, n ≤ index k)
    (hnz : ∀ k, B k ≠ 0) (hdeg : ∀ k, (B k).totalDegree ≤ D)
    (vanish : ∀ a (s : Fin r → Fin (D+1)), ∃ n, ∀ k, n ≤ index k →
      MvPolynomial.eval (fun ij => ((s ij.1).val+1 : K k)*(x a ij : K k)) (B k) = 0) :
    ∃ q : MvPolynomial (Fin r × Fin 2) ℚ, q ≠ 0 ∧ q.totalDegree ≤ D ∧
      (∃ w, IsSeparatelyHomogeneous q w) ∧
      ∀ a, MvPolynomial.eval (fun j => (x a j : ℚ)) q = 0 := by
  classical
  let point (u : τ × (Fin r → Fin (D+1))) (j : Fin r × Fin 2) : ℤ :=
    ((u.2 j.1).val+1 : ℤ)*x u.1 j
  obtain ⟨p,hp,hd,hv⟩ := specialize_in_unbounded_characteristic
    D point index K B unbounded hnz hdeg (fun ⟨a,s⟩ => by
      simpa only [point,Int.cast_mul,Int.cast_add,Int.cast_natCast,Int.cast_one] using vanish a s)
  let embed : Fin (D+1) ↪ ℚ :=
    ⟨fun j => (j.val:ℚ)+1,fun _ _ h => Fin.ext (by exact_mod_cast add_right_cancel h)⟩
  let grid := Finset.univ.map embed
  refine descend_scaled_homogeneous_equation (fun a j => (x a j : ℚ)) grid (by simp [grid])
    p hp hd fun a s hs => ?_
  choose j hj he using fun i => Finset.mem_map.mp (hs i)
  have eq : (fun z : Fin r × Fin 2 => s z.1 * (x a z : ℚ)) = fun z => (point (a,j) z : ℚ) := by
    funext z
    rw [← he z.1]
    simp only [point, Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_one]
    rfl
  rw [eq]
  exact hv (a,j)

private theorem affine_monomial {r : ℕ} (m : PairVars r →₀ ℕ) (u : Fin r → ℚ) :
    m.prod (fun ij e => (if ij.2 = 0 then u ij.1 else 1) ^ e) =
      (affineExponent m).prod (fun i e => u i ^ e) := by
  classical
  simp [Finsupp.prod_fintype, Fintype.prod_prod_type, affineExponent]

/-- In the chart with nonzero denominators, descent along all pairwise
rescalings gives a nonzero affine equation of the same degree bound. -/
theorem descend_scaled_equation {r D : ℕ} {τ : Type*}
    (x : τ → PairVars r → ℚ) (grid : Finset ℚ) (hgrid : D < grid.card)
    (denom : ∀ a i, x a (i, 1) ≠ 0)
    (p : MvPolynomial (PairVars r) ℚ) (hp : p ≠ 0) (hd : p.totalDegree ≤ D)
    (vanish : ∀ (a : τ) (s : Fin r → ℚ), (∀ i, s i ∈ grid) →
      MvPolynomial.eval (fun ij => s ij.1 * x a ij) p = 0) :
    ∃ q : MvPolynomial (Fin r) ℚ, q ≠ 0 ∧ q.totalDegree ≤ D ∧
      ∀ a, MvPolynomial.eval (fun i => x a (i, 0) / x a (i, 1)) q = 0 := by
  classical
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hp
  let j₀ : monomials (PairVars r) D :=
    ⟨m, (mem_monomials m).2 ((MvPolynomial.le_totalDegree hm).trans hd)⟩
  let w := profile j₀.val
  let group := Finset.univ.filter (fun j : monomials (PairVars r) D => profile j.val = w)
  let q : MvPolynomial (Fin r) ℚ :=
    ∑ j ∈ group, MvPolynomial.monomial (affineExponent j.val) (p.coeff j.val)
  have huniq (j : monomials (PairVars r) D) (hj : j ∈ group)
      (he : affineExponent j.val = affineExponent j₀.val) : j = j₀ := by
    have hv : profile j.val = profile j₀.val := (Finset.mem_filter.mp hj).2
    apply Subtype.ext
    ext ⟨i, k⟩
    have h₀ := congrArg (fun e : Fin r →₀ ℕ => e i) he
    have hw := congrArg (fun e : Fin r →₀ ℕ => e i) hv
    simp [affineExponent] at h₀
    simp [profile] at hw
    fin_cases k
    · exact h₀
    · rw [h₀] at hw
      exact Nat.add_left_cancel hw
  have hmem : j₀ ∈ group := by simp [group, w]
  have hc : q.coeff (affineExponent j₀.val) = p.coeff j₀.val := by
    simp only [q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single_of_mem j₀ hmem]
    · simp
    · intro j hj hne
      exact ite_eq_right (fun e => hne (huniq j hj e))
  refine ⟨q, fun hz => (MvPolynomial.mem_support_iff.mp hm) (by simpa [hz] using hc.symm), ?_, ?_⟩
  · apply MvPolynomial.totalDegree_finsetSum_le
    intro j _
    exact ((MvPolynomial.totalDegree_monomial_le _ _).trans (affine_degree j.val)).trans
      ((mem_monomials j.val).mp j.property)
  · intro a
    let v (i : Fin r) := x a (i, 1)
    let u (i : Fin r) := x a (i, 0) / v i
    have hx (ij : PairVars r) : x a ij = v ij.1 * (if ij.2 = 0 then u ij.1 else 1) := by
      obtain ⟨i, k⟩ := ij
      fin_cases k
      · simp [u, v, mul_div_cancel₀, denom]
      · simp [v]
    have hscale := scale_component_vanishes
      (fun j : monomials (PairVars r) D => profile j.val)
      (fun j : monomials (PairVars r) D => p.coeff j.val * j.val.prod (fun ij e => x a ij ^ e))
      grid (fun j => (profile_degree j.val).trans_le ((mem_monomials j.val).mp j.property)) hgrid
      (fun s hs => by
        have he := vanish a s hs
        rw [← expandedPolynomial p hd, MvPolynomial.eval_sum] at he
        simp only [MvPolynomial.eval_monomial, scale_monomial] at he
        simpa only [mul_assoc, mul_left_comm, mul_comm] using he) w
    have hfactor : ∀ j ∈ group, p.coeff j.val * j.val.prod (fun ij e => x a ij ^ e) =
        (w.prod fun i e => v i ^ e) * (p.coeff j.val * (affineExponent j.val).prod fun i e => u i ^ e) := by
      intro j hj
      have hv : profile j.val = w := (Finset.mem_filter.mp hj).2
      simp only [hx, scale_monomial, affine_monomial, hv]
      ring
    have hmul : (w.prod fun i e => v i ^ e) * MvPolynomial.eval u q = 0 := by
      simp only [q, map_sum, MvPolynomial.eval_monomial, Finset.mul_sum]
      exact (Finset.sum_congr rfl hfactor).symm.trans hscale
    have hv : (w.prod fun i e => v i ^ e) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (denom a i))
    exact (mul_eq_zero.mp hmul).resolve_left hv

end RadicalMultiplicity
