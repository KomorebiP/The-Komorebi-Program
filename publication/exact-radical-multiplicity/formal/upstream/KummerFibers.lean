import Belyi.CurveField.Fundamental
import Belyi.CurveField.Hurwitz
import Belyi.CurveField.Rational
import Belyi.CurveField.KummerStep
import RadicalMultiplicity.RamificationCounts
import RadicalMultiplicity.PowerCurveField
import RadicalMultiplicity.CurveHeights
import RadicalMultiplicity.EllipticCounts
import Mathlib.Algebra.Polynomial.EraseLead
import Mathlib.FieldTheory.RatFunc.IntermediateField

/-! Ramification and the number of places above a zero or pole of a Kummer equation. -/

namespace RadicalMultiplicity

open Belyi.CurveField Module
open Polynomial
open scoped BigOperators IntermediateField

variable {K L : Type*} [Field K] [CharZero K] [IsCurveField K]
  [Field L] [CharZero L] [IsCurveField L] [Algebra K L] [FiniteDimensional K L]

theorem kummer_order_dvd {m : ℕ} {a : K} {y : L}
    (heq : y ^ m = algebraMap K L a) (Q : Place L) :
    m ∣ Q.ramificationIdx K * ((Q.restrict K).ord a).natAbs := by
  have horder : (m : ℤ) * Q.ord y = Q.ramificationIdx K * (Q.restrict K).ord a := by
    rw [← Q.ord_pow, heq, Q.ord_algebraMap_eq_mul]
  have h := congrArg Int.natAbs horder
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at h
  exact ⟨(Q.ord y).natAbs, h.symm⟩

/-- The number of places over `P` for a cover of degree `m` is bounded by
`gcd m |ord_P a|`. This includes the fiber over a pole of `a`. -/
theorem kummer_fiber_card_le {m : ℕ} (hm : 0 < m) {a : K} {y : L}
    (heq : y ^ m = algebraMap K L a) (hdegree : finrank K L = m) (P : Place K) :
    (Place.finite_setOf_restrict_eq (L := L) K P).toFinset.card ≤ Nat.gcd m (P.ord a).natAbs := by
  classical
  apply card_powerCover_fiber _ hm (fun Q : Place L => Q.ramificationIdx K) (fun Q => Q.inertiaDeg K)
  · exact fun Q _ => Q.ramificationIdx_pos
  · exact fun Q _ => Q.inertiaDeg_pos
  · intro Q hQ
    have hP : Q.restrict K = P := by
      simpa only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hQ
    simpa only [hP] using kummer_order_dvd heq Q
  · rw [Place.sum_ramificationIdx_mul_inertiaDeg, hdegree]

/-- At a simple zero or simple pole there is one place over `P`. It has
full ramification and trivial residue extension. -/
theorem kummer_simple_fiber {m : ℕ} (hm : 0 < m) {a : K} {y : L}
    (heq : y ^ m = algebraMap K L a) (hdegree : finrank K L = m) (P : Place K)
    (horder : (P.ord a).natAbs = 1) :
    ∃ Q : Place L, (∀ R : Place L, R.restrict K = P ↔ R = Q) ∧
      Q.ramificationIdx K = m ∧ Q.inertiaDeg K = 1 := by
  classical
  let F := (Place.finite_setOf_restrict_eq (L := L) K P).toFinset
  have hlocal (Q : Place L) (hQ : Q ∈ F) : m ∣ Q.ramificationIdx K := by
    have hP : Q.restrict K = P := by
      simpa only [F, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hQ
    simpa only [hP, horder, mul_one] using kummer_order_dvd heq Q
  obtain ⟨Q, hQ, he, hf⟩ := simple_powerCover_fiber F hm (fun R => R.ramificationIdx K)
    (fun R => R.inertiaDeg K) (fun R _ => R.ramificationIdx_pos) (fun R _ => R.inertiaDeg_pos)
    hlocal ((Place.sum_ramificationIdx_mul_inertiaDeg P).trans hdegree)
  refine ⟨Q, fun R => ?_, he, hf⟩
  simp only [← Finset.mem_singleton, ← hQ, F, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

/-- A point away from the zeros and poles is unramified in a simple Kummer
extension. -/
theorem kummer_unramified_of_order_zero {m : ℕ} (hm : 0 < m) {a : K} {y : L}
    (heq : y ^ m = algebraMap K L a) (hgen : K⟮y⟯ = ⊤) (Q : Place L)
    (h : (Q.restrict K).ord a = 0) : Q.ramificationIdx K = 1 :=
  Place.ramificationIdx_eq_one_of_pow_eq hm heq hgen Q h

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 400000 in
omit [IsCurveField L] in
/-- In a normalized affine chart, a generator with unit derivative
separates two geometric points above the same geometric base point. -/
theorem point_eq_of_chart_generator {t : K} [Fact (Transcendental ℚ t)]
    (w : Place.chartRingExt K L t)
    (hgen : Algebra.adjoin K {algebraMap (Place.chartRingExt K L t) L w} = ⊤)
    (x y : QbarPoint L) (hxy : x.restrict K = y.restrict K)
    (hx : t ∈ (x.restrict K).P.1) (hy : t ∈ (y.restrict K).P.1)
    (hunit : algebraMap (Place.chartRingExt K L t) L
      (aeval w (derivative (minpoly (chartRing t) w))) ∉ x.P.1.nonunits)
    (hw : x.eval (algebraMap (Place.chartRingExt K L t) L w)
      (Place.algebraMap_chartRingExt_mem t x.P hx w) =
      y.eval (algebraMap (Place.chartRingExt K L t) L w)
        (Place.algebraMap_chartRingExt_mem t y.P hy w)) : x = y := by
  let S := Place.chartRingExt K L t
  let j := algebraMap S L
  have hX := Place.algebraMap_chartRingExt_mem t x.P hx
  have hY := Place.algebraMap_chartRingExt_mem t y.P hy
  let ex : S →+* AlgebraicClosure ℚ := x.σ.comp (x.P.residue.comp (j.codRestrict x.P.1 hX))
  let ey : S →+* AlgebraicClosure ℚ := y.σ.comp (y.P.residue.comp (j.codRestrict y.P.1 hY))
  have hbase (b : chartRing t) : ex (algebraMap (chartRing t) S b) = ey (algebraMap (chartRing t) S b) := by
    let v := algebraMap (chartRing t) K b
    have hbX : v ∈ (x.restrict K).P.1 := (x.restrict K).P.algebraMap_chartRing_mem t hx b
    have hbY : v ∈ (y.restrict K).P.1 := (y.restrict K).P.algebraMap_chartRing_mem t hy b
    change x.eval (algebraMap K L v) hbX = y.eval (algebraMap K L v) hbY
    rw [← x.eval_restrict v hbX, ← y.eval_restrict v hbY]
    congr 1
  have hsmall (r : S) (hr : r ∈ Algebra.adjoin (chartRing t) {w}) : ex r = ey r := by
    induction hr using Algebra.adjoin_induction with
    | mem r hr => simpa only [Set.mem_singleton_iff.mp hr] using (show ex w = ey w from hw)
    | algebraMap r => exact hbase r
    | add r s _ _ hr hs => rw [map_add, map_add, hr, hs]
    | mul r s _ _ hr hs => rw [map_mul, map_mul, hr, hs]
  obtain ⟨c, hc, hcx⟩ := Place.exists_mem_conductor_notMem t w hgen x.P hx hunit
  have hz (z : S) : ex z = 0 ↔ j z ∈ x.P.1.nonunits := by
    change x.eval (j z) (hX z) = 0 ↔ _
    rw [x.eval_eq_zero_iff_mem_maximalIdeal (hX z)]
    exact ValuationSubring.coe_mem_nonunits_iff.symm
  have hz' (z : S) : ey z = 0 ↔ j z ∈ y.P.1.nonunits := by
    change y.eval (j z) (hY z) = 0 ↔ _
    rw [y.eval_eq_zero_iff_mem_maximalIdeal (hY z)]
    exact ValuationSubring.coe_mem_nonunits_iff.symm
  have hcn : ex c ≠ 0 := fun h => hcx ((hz c).mp h)
  have hec : ex c = ey c := hsmall _ (by simpa using (mem_conductor_iff.mp hc) 1)
  have he (z : S) : ex z = ey z := by
    have hm := hsmall _ ((mem_conductor_iff.mp hc) z)
    rw [map_mul, map_mul, ← hec] at hm
    exact mul_left_cancel₀ hcn hm
  have hi : heightOneBelow (R := S) x.P.1 x.P.ne_top hX = heightOneBelow (R := S) y.P.1 y.P.ne_top hY := by
    apply IsDedekindDomain.HeightOneSpectrum.ext_iff.mpr
    ext z
    rw [mem_heightOneBelow, mem_heightOneBelow, ← hz, ← hz', he]
  have hP : x.P = y.P := calc
    _ = Place.ofHeightOne L (heightOneBelow (R := S) x.P.1 x.P.ne_top hX) :=
      (Place.ofHeightOne_heightOneBelow x.P hX).symm
    _ = _ := congrArg (Place.ofHeightOne L) hi
    _ = _ := Place.ofHeightOne_heightOneBelow y.P hY
  obtain ⟨P, σ⟩ := x
  obtain ⟨Q, τ⟩ := y
  change P = Q at hP
  subst Q
  congr 1
  ext a
  obtain ⟨z, rfl⟩ := Belyi.CurveField.residue_comp_surjective (R := S) P.1 P.ne_top hX a
  exact he z

/-- Away from the divisor of the Kummer right-hand side, the base point and
the value of the root determine a unique point of the normalized cover. -/
theorem kummer_point_eq_of_value {m : ℕ} (hm : 0 < m) {a : K} {w : L}
    (heq : w ^ m = algebraMap K L a) (hgen : K⟮w⟯ = ⊤)
    (x y : QbarPoint L) (hxy : x.restrict K = y.restrict K)
    (ha : (x.P.restrict K).ord a = 0) (hx : w ∈ x.P.1) (hy : w ∈ y.P.1)
    (hw : x.eval w hx = y.eval w hy) : x = y := by
  obtain ⟨t, _, ht, w', hw', hunit⟩ := Place.exists_chart_aeval_derivative hm heq x.P ha
  have ht' : t ∈ (y.restrict K).P.1 := hxy ▸ ht
  refine point_eq_of_chart_generator w' ?_ x y hxy ht ht' hunit ?_
  · rw [hw']
    exact Place.algebra_adjoin_eq_top_of_adjoin_eq_top hgen
  · exact (x.eval_congr hw' (Place.algebraMap_chartRingExt_mem t x.P ht w')).trans
      (hw.trans (y.eval_congr hw' (Place.algebraMap_chartRingExt_mem t y.P ht' w')).symm)

private theorem ramificationIdx_le_finrank (Q : Place L) :
    Q.ramificationIdx K ≤ finrank K L := by
  classical
  let P := Q.restrict K
  let F := (Place.finite_setOf_restrict_eq (L := L) K P).toFinset
  have hQ : Q ∈ F := by simp [F, P]
  have hle : Q.ramificationIdx K * Q.inertiaDeg K ≤
      ∑ R ∈ F, R.ramificationIdx K * R.inertiaDeg K :=
    Finset.single_le_sum (f := fun R : Place L => R.ramificationIdx K * R.inertiaDeg K)
      (fun _ _ => Nat.zero_le _) hQ
  have h₁ : 1 ≤ Q.inertiaDeg K := Q.inertiaDeg_pos
  have he : Q.ramificationIdx K ≤ Q.ramificationIdx K * Q.inertiaDeg K :=
    by simpa using Nat.mul_le_mul_left (Q.ramificationIdx K) h₁
  exact he.trans
    (hle.trans_eq (Place.sum_ramificationIdx_mul_inertiaDeg P))

/-- In a simple Kummer extension in characteristic zero the ramification
index is exactly the exponent divided by its gcd with the order on the
base. The unit Kummer extension is split off before bounding the degree. -/
theorem kummer_ramificationIdx {m : ℕ} (hm : 0 < m) {a : K} (ha : a ≠ 0) {y : L}
    (heq : y ^ m = algebraMap K L a) (hgen : K⟮y⟯ = ⊤) (Q : Place L) :
    Q.ramificationIdx K = m / Nat.gcd m ((Q.restrict K).ord a).natAbs := by
  let P := Q.restrict K
  let g := Nat.gcd m (P.ord a).natAbs
  let l := m / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hm
  have hl : 0 < l := Nat.div_pos (Nat.gcd_le_left _ hm) hg
  have hlm : l * g = m := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  obtain ⟨j, hj⟩ := Int.natCast_dvd.mpr (Nat.gcd_dvd_right m (P.ord a).natAbs)
  let u : K := P.uniformizer ^ j
  have hu : u ≠ 0 := zpow_ne_zero _ P.uniformizer_ne_zero
  let c : K := a / u ^ g
  have hcOrd : P.ord c = 0 := by
    change P.ord (a / u ^ g) = 0
    rw [P.ord_div ha (pow_ne_zero _ hu), P.ord_pow]
    change P.ord a - (g : ℤ) * P.ord (P.uniformizer ^ j) = 0
    rw [P.ord_zpow, P.ord_uniformizer, mul_one, hj, sub_self]
  let b := y ^ l / algebraMap K L u
  have hbPow : b ^ g = algebraMap K L c := by
    change (y ^ l / algebraMap K L u) ^ g = algebraMap K L (a / u ^ g)
    rw [div_pow, ← pow_mul, hlm, heq, map_div₀, map_pow]
  let M := K⟮b⟯
  let bM : M := IntermediateField.AdjoinSimple.gen K b
  let : CharZero M := charZero_of_injective_algebraMap (algebraMap K M).injective
  let : FiniteDimensional K M := FiniteDimensional.left K M L
  let : FiniteDimensional M L := FiniteDimensional.right K M L
  let : IsCurveField M := isCurveField_of_finite K M
  have hbM : algebraMap M L bM = b := IntermediateField.AdjoinSimple.algebraMap_gen K b
  have hbPow' : bM ^ g = algebraMap K M c := (algebraMap M L).injective (by
    rw [map_pow, hbM, hbPow, ← IsScalarTower.algebraMap_apply])
  have hbGen : K⟮bM⟯ = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top]
    rfl
  let R := Q.restrict M
  have hRU : R.ramificationIdx K = 1 := by
    apply kummer_unramified_of_order_zero hg hbPow' hbGen R
    simpa [R, P, Place.restrict_restrict] using hcOrd
  have hqTower : Q.ramificationIdx K = Q.ramificationIdx M := by
    rw [Place.ramificationIdx_tower (M := M), ← show R = Q.restrict M from rfl, hRU, mul_one]
  let w : M := bM * algebraMap K M u
  have hyPow : y ^ l = algebraMap M L w := by
    rw [show w = bM * algebraMap K M u from rfl, map_mul, hbM, ← IsScalarTower.algebraMap_apply]
    exact (div_mul_cancel₀ _ (_root_.map_ne_zero (algebraMap K L) |>.mpr hu)).symm
  have hyM : M⟮y⟯ = ⊤ := IntermediateField.adjoin_eq_top_of_adjoin_eq_top (E := M) K hgen
  have hdeg : finrank M L ≤ l := by
    have hi : IsIntegral M y := Algebra.IsIntegral.isIntegral y
    rw [← IntermediateField.finrank_top', ← hyM, IntermediateField.adjoin.finrank hi]
    have hd : minpoly M y ∣ X ^ l - C w := minpoly.dvd M y (by
      simp only [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero, hyPow])
    exact (natDegree_le_of_dvd hd (X_pow_sub_C_ne_zero hl _)).trans_eq natDegree_X_pow_sub_C
  have hlow : l ≤ Q.ramificationIdx K :=
    Nat.le_of_dvd Q.ramificationIdx_pos (powerCover_ramification_dvd hm (kummer_order_dvd heq Q))
  exact Nat.le_antisymm (hqTower ▸ (ramificationIdx_le_finrank (K := M) Q).trans hdeg) hlow

/-- Above a place of the base, the sum of residue extension degrees is the
gcd in the tame Kummer formula. -/
theorem kummer_sum_inertiaDeg {m : ℕ} (hm : 0 < m) {a : K} (ha : a ≠ 0) {y : L}
    (heq : y ^ m = algebraMap K L a) (hgen : K⟮y⟯ = ⊤) (hdegree : finrank K L = m)
    (P : Place K) :
    ∑ Q ∈ (Place.finite_setOf_restrict_eq (L := L) K P).toFinset, Q.inertiaDeg K =
      Nat.gcd m (P.ord a).natAbs := by
  classical
  let F := (Place.finite_setOf_restrict_eq (L := L) K P).toFinset
  let g := Nat.gcd m (P.ord a).natAbs
  let l := m / g
  have hl : 0 < l := Nat.div_pos (Nat.gcd_le_left _ hm) (Nat.gcd_pos_of_pos_left _ hm)
  have hfactor : l * g = m := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  apply Nat.eq_of_mul_eq_mul_left hl
  rw [hfactor, Finset.mul_sum, ← hdegree, ← Place.sum_ramificationIdx_mul_inertiaDeg (L := L) P]
  apply Finset.sum_congr rfl
  intro Q hQ
  have hp : Q.restrict K = P := by
    simpa only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hQ
  have hidx := kummer_ramificationIdx hm ha heq hgen Q
  rw [hp] at hidx
  rw [show l = Q.ramificationIdx K from hidx.symm]

/-- Coprime order and degree give a single place over the base place,
with the same residue degree over the constant field. -/
theorem kummer_unique_place_of_coprime {m : ℕ} (hm : 0 < m) {a : K} (ha : a ≠ 0) {y : L}
    (heq : y ^ m = algebraMap K L a) (hgen : K⟮y⟯ = ⊤) (hdegree : finrank K L = m)
    (P : Place K) (hc : Nat.Coprime m (P.ord a).natAbs) :
    ∃! Q : Place L, Q.restrict K = P ∧ Q.deg = P.deg := by
  classical
  let F := (Place.finite_setOf_restrict_eq (L := L) K P).toFinset
  have hmem (Q : Place L) : Q ∈ F ↔ Q.restrict K = P := by simp [F]
  have hs : ∑ Q ∈ F, Q.inertiaDeg K = 1 := by
    exact (kummer_sum_inertiaDeg hm ha heq hgen hdegree P).trans hc
  have hcard : F.card ≤ 1 := (kummer_fiber_card_le hm heq hdegree P).trans_eq hc
  have hne : F.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty] at hs
    contradiction
  obtain ⟨Q, hQ, huniq⟩ := Finset.card_eq_one_iff_existsUnique.mp
    (Nat.le_antisymm hcard (Finset.card_pos.mpr hne))
  have he : F = {Q} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hQ, huniq⟩
  have hi : Q.inertiaDeg K = 1 := by simpa only [he, Finset.sum_singleton] using hs
  refine ⟨Q, ⟨(hmem Q).mp hQ, ?_⟩, fun Q' h => huniq Q' ((hmem Q').mpr h.1)⟩
  rw [Q.deg_eq_inertiaDeg_mul (K := K), hi, one_mul, (hmem Q).mp hQ]

/-- The ramification contribution over one place, weighted by the degrees
of the places above it. This is the local summand in Riemann–Hurwitz. -/
theorem kummer_ramification_contribution {m : ℕ} (hm : 0 < m) {a : K} (ha : a ≠ 0) {y : L}
    (heq : y ^ m = algebraMap K L a) (hgen : K⟮y⟯ = ⊤) (hdegree : finrank K L = m)
    (P : Place K) :
    ∑ Q ∈ (Place.finite_setOf_restrict_eq (L := L) K P).toFinset,
        ((Q.ramificationIdx K : ℤ) - 1) * (Q.deg : ℤ) =
      ((m : ℤ) - (Nat.gcd m (P.ord a).natAbs : ℤ)) * (P.deg : ℤ) := by
  classical
  let F := (Place.finite_setOf_restrict_eq (L := L) K P).toFinset
  have hjoint : (∑ Q ∈ F, (Q.ramificationIdx K : ℤ) * (Q.deg : ℤ)) = (m : ℤ) * P.deg := by
    exact_mod_cast (Place.sum_ramificationIdx_mul_deg (L := L) P).trans
      (congrArg (· * P.deg) hdegree)
  have hdeg : ∑ Q ∈ F, (Q.deg : ℤ) = (Nat.gcd m (P.ord a).natAbs : ℤ) * P.deg := by
    calc
      _ = ∑ Q ∈ F, (Q.inertiaDeg K : ℤ) * (P.deg : ℤ) := by
        apply Finset.sum_congr rfl
        intro Q hQ
        have hp : Q.restrict K = P := by
          simpa only [F, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hQ
        rw [Q.deg_eq_inertiaDeg_mul (K := K), hp, Nat.cast_mul]
      _ = _ := by
        rw [← Finset.sum_mul]
        exact congrArg (fun n : ℤ => n * (P.deg : ℤ))
          (by exact_mod_cast kummer_sum_inertiaDeg hm ha heq hgen hdegree P)
  change (∑ Q ∈ F, ((Q.ramificationIdx K : ℤ) - 1) * (Q.deg : ℤ)) = _
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib, hjoint, hdeg]

/-- A nonzero polynomial in the coordinate on the projective line has
pole order equal to its degree at infinity. -/
theorem polynomial_ord_at_infinity {x : K} (hx : IsRationalGenerator x)
    (f : ℚ[X]) (hf : f ≠ 0) : (infPlace x).ord (aeval x f) = -(f.natDegree : ℤ) := by
  let P := infPlace x
  revert hf
  refine (measure (fun f : ℚ[X] => f.natDegree)).wf.induction
    (C := fun q => q ≠ 0 → P.ord (aeval x q) = -(q.natDegree : ℤ)) f ?_
  intro f ih hf
  let a := aeval x (C f.leadingCoeff * X ^ f.natDegree)
  let b := aeval x f.eraseLead
  have hcoeff : algebraMap ℚ K f.leadingCoeff ≠ 0 :=
    by simpa only [map_zero] using (algebraMap ℚ K).injective.ne (leadingCoeff_ne_zero.mpr hf)
  have ha : a ≠ 0 := by
    change aeval x (C f.leadingCoeff * X ^ f.natDegree) ≠ 0
    simpa only [map_mul, aeval_C, map_pow, aeval_X] using
      mul_ne_zero hcoeff (pow_ne_zero _ hx.ne_zero)
  have haOrd : P.ord a = -(f.natDegree : ℤ) := by
    change P.ord (aeval x (C f.leadingCoeff * X ^ f.natDegree)) = _
    rw [map_mul, aeval_C, map_pow, aeval_X, P.ord_mul hcoeff (pow_ne_zero _ hx.ne_zero),
      P.ord_algebraMap_rat, P.ord_pow, ord_infPlace hx]
    ring
  have hsplit : a + b = aeval x f := by
    dsimp [a, b]
    rw [← map_add, add_comm, eraseLead_add_C_mul_X_pow]
  by_cases hzero : f.eraseLead = 0
  · have hz : b = 0 := by simp [b, hzero]
    rw [hz, add_zero] at hsplit
    exact hsplit ▸ haOrd
  · have hsmall := (eraseLead_natDegree_lt_or_eraseLead_eq_zero f).resolve_right hzero
    have hb : b ≠ 0 := hx.aeval_ne_zero hzero
    have hbOrd := ih f.eraseLead hsmall hzero
    have hlt : P.ord a < P.ord b := by
      rw [haOrd, show P.ord b = -(f.eraseLead.natDegree : ℤ) from hbOrd]
      exact neg_lt_neg (by exact_mod_cast hsmall)
    exact hsplit ▸ (P.ord_add_eq_of_lt ha hb hlt).trans haOrd

/-- Positive orders of a squarefree polynomial at finite places of the
rational line are one, including at places of residue degree greater than one. -/
theorem polynomial_squarefree_ord_at_finite {x : K} (hx : IsRationalGenerator x)
    (f : ℚ[X]) (hsq : Squarefree f) (P : Place K) (hP : x ∈ P.1)
    (hpos : 0 < P.ord (aeval x f)) : P.ord (aeval x f) = 1 := by
  let p := P.resMinpoly hP
  have hp : Irreducible p := P.irreducible_resMinpoly hP
  have hpord : P.ord (aeval x p) = 1 := by
    rw [← ramIdx_of_mem hP,
      Divisor.ramIdx_eq_one_of_adjoin_eq_top hx.transcendental hx.adjoin_eq_top]
    rfl
  have hdiv {q : ℚ[X]} (h : 0 < P.ord (aeval x q)) : p ∣ q :=
    minpoly.dvd ℚ _ ((P.aeval_mem_nonunits_iff hP q).mp ((P.ord_pos_iff).mp h).2)
  obtain ⟨q, hq⟩ := hdiv hpos
  have hq0 : q ≠ 0 := fun hz => hsq.ne_zero (by rw [hq, hz, mul_zero])
  have hnq : ¬ 0 < P.ord (aeval x q) := by
    intro h
    obtain ⟨r, hr⟩ := hdiv h
    exact hp.not_isUnit (hsq p ⟨r, by rw [hq, hr, mul_assoc]⟩)
  have hqord : P.ord (aeval x q) = 0 :=
    le_antisymm (le_of_not_gt hnq) (P.ord_nonneg_of_mem (P.aeval_mem hP q))
  rw [hq, map_mul, P.ord_mul (hx.aeval_ne_zero hp.ne_zero) (hx.aeval_ne_zero hq0), hpord, hqord, add_zero]

private theorem exists_rational_value {E : Type*} [Field E] [CharZero E]
    (Q : QbarPoint E) (hQ : Q.deg = 1) {z : E} (hz : z ∈ Q.P.1) :
    ∃ a : ℚ, (algebraMap ℚ (AlgebraicClosure ℚ)) a = Q.eval z hz := by
  have hfield : Q.fieldOf = ⊥ := IntermediateField.finrank_eq_one_iff.mp hQ
  exact IntermediateField.mem_bot.mp (hfield ▸ Q.eval_mem_fieldOf hz)

private noncomputable def rationalValue {E : Type*} [Field E] [CharZero E]
    (Q : QbarPoint E) (hQ : Q.deg = 1) {z : E} (hz : z ∈ Q.P.1) : ℚ :=
  (exists_rational_value Q hQ hz).choose

private theorem rationalValue_spec {E : Type*} [Field E] [CharZero E]
    (Q : QbarPoint E) (hQ : Q.deg = 1) {z : E} (hz : z ∈ Q.P.1) :
    (algebraMap ℚ (AlgebraicClosure ℚ)) (rationalValue Q hQ hz) = Q.eval z hz :=
  (exists_rational_value Q hQ hz).choose_spec

omit [IsCurveField L] in
/-- A degree-one place carries a unique geometric point. -/
theorem rationalPoint_eq_of_place_eq {x y : QbarPoint L} (hx : x.deg = 1) (hP : x.P = y.P) : x = y := by
  obtain ⟨P, σ⟩ := x
  obtain ⟨Q, τ⟩ := y
  change P = Q at hP
  subst Q
  congr 1
  ext z
  obtain ⟨b, rfl⟩ := P.residue_surjective z
  obtain ⟨q, hq⟩ := exists_rational_value (⟨P, σ⟩ : QbarPoint L) hx b.2
  have hb : P.residue b = (q : P.ResidueField) := σ.injective (hq.symm.trans (map_ratCast σ q).symm)
  rw [hb, map_ratCast, map_ratCast]

/-- The affine part of the normalized Kummer model injects into the rational
solutions of its integral equation. At a branch zero, uniqueness follows
from total ramification. At the other finite points it follows from the
generator with unit derivative. -/
theorem polynomialKummer_rational_chart {t : K} (ht : IsRationalGenerator t) (f : ℤ[X])
    (hsq : Squarefree (f.map (Int.castRingHom ℚ))) {m : ℕ} (hm : 0 < m) {w : L}
    (hw : w ^ m = algebraMap K L (aeval t (f.map (Int.castRingHom ℚ))))
    (hgen : K⟮w⟯ = ⊤) (hdeg : finrank K L = m) :
    ∃ chart : {Q : QbarPoint L // Q.deg = 1 ∧ Q.P.restrict K ≠ infPlace t} → ℚ × ℚ,
      Function.Injective chart ∧ ∀ Q, OnPowerCurve f m (chart Q) := by
  let A := {Q : QbarPoint L // Q.deg = 1 ∧ Q.P.restrict K ≠ infPlace t}
  let qf := f.map (Int.castRingHom ℚ)
  let a : K := aeval t qf
  have htQ (Q : A) : t ∈ (Q.1.restrict K).P.1 := mem_of_ne_infPlace ht Q.2.2
  have htLift (Q : A) : algebraMap K L t ∈ Q.1.P.1 := htQ Q
  have haQ (Q : A) : a ∈ (Q.1.restrict K).P.1 := (Q.1.restrict K).P.aeval_mem (htQ Q) qf
  have hord₀ (Q : A) : 0 ≤ (Q.1.restrict K).P.ord a := (Q.1.restrict K).P.ord_nonneg_of_mem (haQ Q)
  have hwQ (Q : A) : w ∈ Q.1.P.1 := by
    apply Q.1.P.mem_of_ord_nonneg
    have he := Q.1.P.ord_pow w m
    rw [hw, Q.1.P.ord_algebraMap_eq_mul] at he
    have hh : 0 ≤ (m : ℤ) * Q.1.P.ord w := by
      rw [← he]
      exact mul_nonneg (Int.natCast_nonneg _) (hord₀ Q)
    exact nonneg_of_mul_nonneg_right hh (by exact_mod_cast hm)
  let chart : A → ℚ × ℚ := fun Q =>
    (rationalValue Q.1 Q.2.1 (htLift Q), rationalValue Q.1 Q.2.1 (hwQ Q))
  refine ⟨chart, ?_, ?_⟩
  · intro Q R h
    apply Subtype.ext
    have eqX : (Q.1.restrict K).eval t (htQ Q) = (R.1.restrict K).eval t (htQ R) := by
      calc
        _ = (algebraMap ℚ (AlgebraicClosure ℚ)) (chart Q).1 :=
          (Q.1.eval_restrict t (htQ Q)).trans (rationalValue_spec Q.1 Q.2.1 (htLift Q)).symm
        _ = (algebraMap ℚ (AlgebraicClosure ℚ)) (chart R).1 :=
          congrArg (fun p : ℚ × ℚ => (algebraMap ℚ (AlgebraicClosure ℚ)) p.1) h
        _ = _ := (rationalValue_spec R.1 R.2.1 (htLift R)).trans (R.1.eval_restrict t (htQ R)).symm
    have eqY : Q.1.eval w (hwQ Q) = R.1.eval w (hwQ R) := by
      calc
        _ = (algebraMap ℚ (AlgebraicClosure ℚ)) (chart Q).2 := (rationalValue_spec Q.1 Q.2.1 (hwQ Q)).symm
        _ = (algebraMap ℚ (AlgebraicClosure ℚ)) (chart R).2 :=
          congrArg (fun p : ℚ × ℚ => (algebraMap ℚ (AlgebraicClosure ℚ)) p.2) h
        _ = _ := rationalValue_spec R.1 R.2.1 (hwQ R)
    have hbase : Q.1.restrict K = R.1.restrict K := QbarPoint.eq_of_eval_eq ht eqX
    by_cases h0 : (Q.1.restrict K).P.ord a = 0
    · exact kummer_point_eq_of_value hm hw hgen Q.1 R.1 hbase h0 (hwQ Q) (hwQ R) eqY
    have h1 := polynomial_squarefree_ord_at_finite ht qf hsq (Q.1.restrict K).P (htQ Q)
      (lt_of_le_of_ne (hord₀ Q) (Ne.symm h0))
    obtain ⟨P, e, -, -⟩ := kummer_simple_fiber hm hw hdeg (Q.1.restrict K).P (by
      change ((Q.1.restrict K).P.ord (aeval t qf)).natAbs = 1
      rw [h1]
      decide)
    apply rationalPoint_eq_of_place_eq Q.2.1
    exact ((e Q.1.P).mp rfl).trans (((e R.1.P).mp (congrArg QbarPoint.P hbase).symm).symm)
  · intro Q
    apply (algebraMap ℚ (AlgebraicClosure ℚ)).injective
    change (algebraMap ℚ (AlgebraicClosure ℚ)) ((chart Q).2 ^ m) =
      (algebraMap ℚ (AlgebraicClosure ℚ)) (f.eval₂ (Int.castRingHom ℚ) (chart Q).1)
    have hl : (algebraMap ℚ (AlgebraicClosure ℚ)) ((chart Q).2 ^ m) =
        aeval ((Q.1.restrict K).eval t (htQ Q)) qf := by
      dsimp [chart]
      rw [map_pow, rationalValue_spec, ← Q.1.eval_pow (hwQ Q), Q.1.eval_congr hw,
        ← Q.1.eval_restrict a (haQ Q), (Q.1.restrict K).eval_aeval (htQ Q) qf]
    rw [hl, Q.1.eval_restrict, ← rationalValue_spec Q.1 Q.2.1 (htLift Q), Polynomial.aeval_def,
      Polynomial.eval₂_map, Polynomial.hom_eval₂]

/-- The degrees of the places cut out by a monic squarefree polynomial on
the affine rational line sum to its polynomial degree. -/
theorem degree_polynomial_zero_places {x : K} (hx : IsRationalGenerator x)
    (f : ℚ[X]) (hf : f.Monic) (hdeg : 0 < f.natDegree) (hsq : Squarefree f) :
    ∑ P ∈ (Place.finite_setOf_ord_pos (aeval x f)).toFinset, (P.deg : ℤ) = f.natDegree := by
  classical
  let a := aeval x f
  have ha : Transcendental ℚ a := hx.transcendental.aeval f hdeg.ne'
    (by rw [hf.leadingCoeff]; exact one_mem _)
  have hinf : (infPlace x).ord a = -(f.natDegree : ℤ) := polynomial_ord_at_infinity hx f hf.ne_zero
  have hsum := Place.sum_ord_mul_deg_poles a ha
  have hmem : infPlace x ∈ (Place.finite_setOf_ord_neg a).toFinset := by
    rw [Set.Finite.mem_toFinset]
    change (infPlace x).ord a < 0
    rw [hinf]
    exact neg_neg_of_pos (by exact_mod_cast hdeg)
  have huniq (P : Place K) (hP : P ∈ (Place.finite_setOf_ord_neg a).toFinset) : P = infPlace x := by
    have hz : P.ord a < 0 := by simpa only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hP
    by_contra hn
    exact hz.not_ge (P.ord_nonneg_of_mem (P.aeval_mem (mem_of_ne_infPlace hx hn) f))
  rw [Finset.sum_eq_single_of_mem _ hmem (fun P hP hn => False.elim (hn (huniq P hP))),
    hinf, neg_neg, deg_infPlace hx, Nat.cast_one, mul_one] at hsum
  rw [hsum, ← Place.sum_ord_mul_deg_zeros a ha]
  apply Finset.sum_congr rfl
  intro P hP
  have hh : 0 < P.ord a := by simpa only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hP
  have hxP : x ∈ P.1 := mem_of_ne_infPlace hx (fun e => by
    rw [e, hinf] at hh
    exact (not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg _))) hh)
  rw [polynomial_squarefree_ord_at_finite hx f hsq P hxP hh, one_mul]

/-- On a degree-`m` power cover of the projective line, at most
`gcd m (deg f)` places lie over infinity. -/
theorem polynomial_kummer_infinity_card {x : K} (hx : IsRationalGenerator x)
    (f : ℚ[X]) (hf : f ≠ 0) {m : ℕ} (hm : 0 < m) {y : L}
    (hy : y ^ m = algebraMap K L (aeval x f)) (hdegree : finrank K L = m) :
    (Place.finite_setOf_restrict_eq (L := L) K (infPlace x)).toFinset.card ≤
      Nat.gcd m f.natDegree := by
  simpa only [polynomial_ord_at_infinity hx f hf, Int.natAbs_neg, Int.natAbs_natCast] using
    kummer_fiber_card_le hm hy hdegree (infPlace x)

/-- The canonical divisor degree of a squarefree polynomial Kummer cover of
the rational line. The formula includes the complete contribution at infinity. -/
theorem polynomial_kummer_canonical_degree {x : K} (hx : IsRationalGenerator x)
    (f : ℚ[X]) (hf : f.Monic) (hdeg : 0 < f.natDegree) (hsq : Squarefree f)
    {m : ℕ} (hm : 0 < m) {y : L} (hy : y ^ m = algebraMap K L (aeval x f))
    (hgen : K⟮y⟯ = ⊤) (hdegree : finrank K L = m) :
    (Divisor.canonicalDiv (algebraMap K L x)).deg =
      (m : ℤ) * ((f.natDegree : ℤ) - 1) - (f.natDegree : ℤ) - (Nat.gcd m f.natDegree : ℤ) := by
  classical
  let a := aeval x f
  let I := infPlace x
  let Z := (Place.finite_setOf_ord_pos a).toFinset
  let S := insert I Z
  let F (P : Place K) := (Place.finite_setOf_restrict_eq (L := L) K P).toFinset
  let W (Q : Place L) : ℤ := ((Q.ramificationIdx K : ℤ) - 1) * (Q.deg : ℤ)
  let A := (finite_setOf_one_lt_ramificationIdx K L).toFinset
  have ha : a ≠ 0 := hx.aeval_ne_zero hf.ne_zero
  have hinf : I.ord a = -(f.natDegree : ℤ) := polynomial_ord_at_infinity hx f hf.ne_zero
  have hI : I ∉ Z := by
    intro hI
    have hpos : 0 < I.ord a := by
      simpa only [Z, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hI
    rw [hinf] at hpos
    exact (not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg _))) hpos
  have hzOrd (P : Place K) (hP : P ∈ Z) : P.ord a = 1 := by
    apply polynomial_squarefree_ord_at_finite hx f hsq P
    · exact mem_of_ne_infPlace hx fun e => hI ((show P = I from e) ▸ hP)
    · simpa only [Z, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hP
  have hF (P : Place K) (Q : Place L) : Q ∈ F P ↔ Q.restrict K = P := by
    simp only [F, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have hdis : (S : Set (Place K)).PairwiseDisjoint F := by
    intro P _ R _ hne
    exact Finset.disjoint_left.mpr fun Q hQP hQR =>
      hne (((hF _ _).mp hQP).symm.trans ((hF _ _).mp hQR))
  have hsub : A ⊆ S.biUnion F := by
    intro Q hQ
    let P := Q.restrict K
    have hram : 1 < Q.ramificationIdx K := by
      simpa only [A, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hQ
    have hP : P ∈ S := by
      by_cases e : P = I
      · simp [S, e]
      · have hnonneg : 0 ≤ P.ord a := P.ord_nonneg_of_mem (P.aeval_mem (mem_of_ne_infPlace hx e) f)
        have hnz : P.ord a ≠ 0 := fun hzero =>
          hram.ne' (kummer_unramified_of_order_zero hm hy hgen Q hzero)
        have hpos : 0 < P.ord a := lt_of_le_of_ne hnonneg (Ne.symm hnz)
        exact Finset.mem_insert_of_mem ((Set.Finite.mem_toFinset _).mpr hpos)
    exact Finset.mem_biUnion.mpr ⟨P, hP, (hF P Q).mpr rfl⟩
  have hsum : ∑ Q ∈ A, W Q = ∑ P ∈ S, ∑ Q ∈ F P, W Q := by
    rw [← Finset.sum_biUnion hdis]
    apply Finset.sum_subset hsub
    intro Q _ hQ
    have hN : ¬ 1 < Q.ramificationIdx K := fun h => hQ ((Set.Finite.mem_toFinset _).mpr h)
    have hOne : Q.ramificationIdx K = 1 := le_antisymm (le_of_not_gt hN) Q.ramificationIdx_pos
    simp [W, hOne]
  have hlocal (P : Place K) :
      ∑ Q ∈ F P, W Q = ((m : ℤ) - (Nat.gcd m (P.ord a).natAbs : ℤ)) * (P.deg : ℤ) :=
    kummer_ramification_contribution hm ha hy hgen hdegree P
  have hlocI : (∑ Q ∈ F I, W Q) = (m : ℤ) - (Nat.gcd m f.natDegree : ℤ) := by
    rw [hlocal, hinf, Int.natAbs_neg, Int.natAbs_natCast, deg_infPlace hx, Nat.cast_one, mul_one]
  have hlocZ : (∑ P ∈ Z, ∑ Q ∈ F P, W Q) = ((m : ℤ) - 1) * (f.natDegree : ℤ) := by
    calc
      _ = ∑ P ∈ Z, ((m : ℤ) - 1) * (P.deg : ℤ) := by
        apply Finset.sum_congr rfl
        intro P hP
        simp only [hlocal, hzOrd P hP, Int.natAbs_one, Nat.gcd_one_right, Nat.cast_one]
      _ = _ := by rw [← Finset.mul_sum, degree_polynomial_zero_places hx f hf hdeg hsq]
  have htotal : (∑ Q ∈ A, W Q) =
      ((m : ℤ) - (Nat.gcd m f.natDegree : ℤ)) + ((m : ℤ) - 1) * f.natDegree := by
    rw [hsum, show S = insert I Z from rfl, Finset.sum_insert hI, hlocI, hlocZ]
  rw [Divisor.deg_canonicalDiv_algebraMap hx.transcendental]
  change (finrank K L : ℤ) * (Divisor.canonicalDiv x).deg + ∑ Q ∈ A, W Q = _
  rw [hdegree, Divisor.deg_canonicalDiv_of_adjoin_eq_top hx.transcendental hx.adjoin_eq_top, htotal]
  ring

section RationalPowerCurve

private theorem ratFunc_ratAlgebra_eq :
    (RatFunc.instAlgebraOfPolynomial ℚ ℚ : Algebra ℚ (RatFunc ℚ)) = DivisionRing.toRatAlgebra :=
  Subsingleton.elim _ _

theorem ratFunc_rationalGenerator : IsRationalGenerator (RatFunc.X : RatFunc ℚ) := by
  refine ⟨?_, ?_⟩
  · let P (A : Algebra ℚ (RatFunc ℚ)) : Prop :=
      letI := A
      Transcendental ℚ (RatFunc.X : RatFunc ℚ)
    exact (congrArg P ratFunc_ratAlgebra_eq).mp (RatFunc.transcendental_X (K := ℚ))
  · let P (A : Algebra ℚ (RatFunc ℚ)) : Prop :=
      letI := A
      ℚ⟮(RatFunc.X : RatFunc ℚ)⟯ = ⊤
    exact (congrArg P ratFunc_ratAlgebra_eq).mp (RatFunc.adjoin_X (K := ℚ))

private theorem ratFunc_polynomial_aeval (f : ℚ[X]) :
    aeval (RatFunc.X : RatFunc ℚ) f = algebraMap ℚ[X] (RatFunc ℚ) f := by
  let P (A : Algebra ℚ (RatFunc ℚ)) : Prop :=
    letI := A
    aeval (RatFunc.X : RatFunc ℚ) f = algebraMap ℚ[X] (RatFunc ℚ) f
  exact (congrArg P ratFunc_ratAlgebra_eq).mp (RatFunc.aeval_X_left_eq_algebraMap f)

local instance : IsCurveField (RatFunc ℚ) := ratFunc_rationalGenerator.isCurveField

private abbrev PowerField (m : ℕ) (f : ℚ[X]) := AdjoinRoot (powerCurveEquation m f)

variable {m : ℕ} {f : ℚ[X]} [Fact (Irreducible (powerCurveEquation m f))]

local instance : CharZero (PowerField m f) :=
  charZero_of_injective_algebraMap (algebraMap (RatFunc ℚ) (PowerField m f)).injective

local instance : FiniteDimensional (RatFunc ℚ) (PowerField m f) :=
  (AdjoinRoot.powerBasis (Fact.out : Irreducible (powerCurveEquation m f)).ne_zero).finite

local instance : IsCurveField (PowerField m f) :=
  isCurveField_of_finite (RatFunc ℚ) (PowerField m f)

/-- The degree-`m` function-field model of the curve has at most
`gcd m (deg f)` places above the pole of its x-coordinate. The irreducibility
instance follows from `powerCurveEquation_irreducible` for squarefree `f`. -/
theorem powerCurve_infinity_places (hm : 0 < m) (hf : f ≠ 0) :
    (Place.finite_setOf_restrict_eq (L := PowerField m f) (RatFunc ℚ)
      (infPlace (RatFunc.X : RatFunc ℚ))).toFinset.card ≤ Nat.gcd m f.natDegree := by
  apply polynomial_kummer_infinity_card ratFunc_rationalGenerator f hf hm
    (y := AdjoinRoot.root (powerCurveEquation m f))
  · rw [ratFunc_polynomial_aeval]; exact powerCurveField_root m f
  · exact powerCurveField_finrank hm f

/-- The canonical degree of the explicit function field of `y^m = f(x)`.
The irreducibility instance follows from `powerCurveEquation_irreducible`. -/
theorem powerCurve_canonical_degree (hm : 0 < m) (hf : f.Monic)
    (hd : 0 < f.natDegree) (hsq : Squarefree f) :
    (Divisor.canonicalDiv (algebraMap (RatFunc ℚ) (PowerField m f) RatFunc.X)).deg =
      (m : ℤ) * ((f.natDegree : ℤ) - 1) - (f.natDegree : ℤ) - (Nat.gcd m f.natDegree : ℤ) := by
  apply polynomial_kummer_canonical_degree ratFunc_rationalGenerator f hf hd hsq hm
    (y := AdjoinRoot.root (powerCurveEquation m f))
  · rw [ratFunc_polynomial_aeval]; exact powerCurveField_root m f
  · exact IntermediateField.adjoin_root_eq_top _
  · exact powerCurveField_finrank hm f

/-- The coprime-degree power curve has one place over infinity, of degree one.
In particular this applies to the elliptic cubic model. -/
theorem powerCurve_unique_rational_infinity (hm : 0 < m) (hf : f ≠ 0)
    (hc : Nat.Coprime m f.natDegree) :
    ∃! Q : Place (PowerField m f), Q.restrict (RatFunc ℚ) = infPlace (RatFunc.X : RatFunc ℚ) ∧
      Q.deg = 1 := by
  let a := aeval (RatFunc.X : RatFunc ℚ) f
  have ha : a ≠ 0 := ratFunc_rationalGenerator.aeval_ne_zero hf
  have he := polynomial_ord_at_infinity ratFunc_rationalGenerator f hf
  have hc' : Nat.Coprime m ((infPlace (RatFunc.X : RatFunc ℚ)).ord a).natAbs := by
    change Nat.Coprime m ((infPlace (RatFunc.X : RatFunc ℚ)).ord (aeval RatFunc.X f)).natAbs
    simpa [he] using hc
  have hroot : (AdjoinRoot.root (powerCurveEquation m f)) ^ m =
      algebraMap (RatFunc ℚ) (PowerField m f) a := by
    rw [show a = aeval (RatFunc.X : RatFunc ℚ) f from rfl, ratFunc_polynomial_aeval]
    exact powerCurveField_root m f
  simpa only [deg_infPlace ratFunc_rationalGenerator] using
    kummer_unique_place_of_coprime hm ha hroot (IntermediateField.adjoin_root_eq_top _)
      (powerCurveField_finrank hm f) (infPlace (RatFunc.X : RatFunc ℚ)) hc'

open UniqueFactorizationMonoid in
/-- The canonical degree computed in the function-field model supplies the
arithmetic hypothesis for the affine superelliptic count. -/
theorem powerCurve_affine_count_of_canonical_cut {F : ℤ[X]}
    [Fact (Irreducible (powerCurveEquation m (F.map (Int.castRingHom ℚ))))]
    (hm : 0 < m) (hF : F.Monic) (hd : 0 < F.natDegree)
    (hsq : Squarefree (F.map (Int.castRingHom ℚ)))
    (hK : 2 ≤ (Divisor.canonicalDiv (algebraMap (RatFunc ℚ)
      (PowerField m (F.map (Int.castRingHom ℚ))) RatFunc.X)).deg)
    {p : MvPolynomial (Fin 1) ℚ} (hp : p ≠ 0)
    (hcut : ∀ x : ℚ, clearedValue F x ≠ 0 →
      Real.log ((radical (x.den * (clearedValue F x).natAbs) : ℕ) : ℝ) <
        ((F.natDegree : ℝ) - 1 - 1 / (16 * (m : ℝ))) * rationalHeight x →
      MvPolynomial.eval (fun _ => x) p = 0) :
    {P | OnPowerCurve F m P}.encard ≤
      (m * (p.totalDegree + (2 * monicCoefficientSize F + 1) * monicCoefficientSize F) : ℕ) := by
  have hdeg : (F.map (Int.castRingHom ℚ)).natDegree = F.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective _
  rw [powerCurve_canonical_degree hm (hF.map _) (by rwa [hdeg]) hsq, hdeg] at hK
  exact count_superelliptic_from_radical_cut_of_degree hF hd hm (by exact_mod_cast hK) hp hcut

/-- Transfer an affine point bound to the regular proper function-field
model. The points over infinity contribute at most `gcd m (deg F)`. -/
theorem powerCurve_normalized_count_from_affine {F : ℤ[X]}
    [Fact (Irreducible (powerCurveEquation m (F.map (Int.castRingHom ℚ))))]
    (hm : 0 < m) (hsq : Squarefree (F.map (Int.castRingHom ℚ))) {A : ℕ}
    (hA : {P | OnPowerCurve F m P}.encard ≤ A) :
    ENat.card {Q : QbarPoint (PowerField m (F.map (Int.castRingHom ℚ))) // Q.deg = 1} ≤
      (A + Nat.gcd m F.natDegree : ℕ) := by
  let fQ := F.map (Int.castRingHom ℚ)
  let E := PowerField m fQ
  let t := (RatFunc.X : RatFunc ℚ)
  let α := {Q : QbarPoint E // Q.deg = 1}
  let infinity : Set α := {Q | Q.1.P.restrict (RatFunc ℚ) = infPlace t}
  have hw : (AdjoinRoot.root (powerCurveEquation m fQ)) ^ m =
      algebraMap (RatFunc ℚ) E (aeval t fQ) := by
    rw [ratFunc_polynomial_aeval]; exact powerCurveField_root m fQ
  obtain ⟨chart, hc, hmem⟩ := polynomialKummer_rational_chart ratFunc_rationalGenerator F hsq hm hw
    (IntermediateField.adjoin_root_eq_top _) (powerCurveField_finrank hm fQ)
  let toAffine (Q : ↥(infinityᶜ)) : {z : QbarPoint E // z.deg = 1 ∧ z.P.restrict (RatFunc ℚ) ≠ infPlace t} :=
    ⟨Q.1.1, Q.1.2, Q.2⟩
  have htoAffine : Function.Injective toAffine := by
    intro Q R h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun a : {z : QbarPoint E // z.deg = 1 ∧ z.P.restrict (RatFunc ℚ) ≠ infPlace t} => a.1) h
  let fiber := (Place.finite_setOf_restrict_eq (L := E) (RatFunc ℚ) (infPlace t)).toFinset
  let toFiber : ↥infinity → ↥fiber := fun Q => ⟨Q.1.1.P, by
    simpa only [fiber, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using
      (show Q.1.1.P.restrict (RatFunc ℚ) = infPlace t from Q.2)⟩
  have htoFiber : Function.Injective toFiber := fun Q R h => Subtype.ext (Subtype.ext
    (rationalPoint_eq_of_place_eq Q.1.2 (congrArg Subtype.val h)))
  have hdeg : fQ.natDegree = F.natDegree := Polynomial.natDegree_map_eq_of_injective Int.cast_injective _
  have hini : infinity.encard ≤ (Nat.gcd m F.natDegree : ℕ) := by
    rw [← ENat.card_coe_set_eq]
    refine (ENat.card_le_card_of_injective htoFiber).trans ?_
    have hd := powerCurve_infinity_places hm hsq.ne_zero
    rw [show (F.map (Int.castRingHom ℚ)).natDegree = F.natDegree from hdeg] at hd
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_coe]
    exact_mod_cast (show fiber.card ≤ _ from hd)
  have htot := count_completion_from_affine infinity {P | OnPowerCurve F m P}
    (chart ∘ toAffine) (hc.comp htoAffine) (fun Q => hmem (toAffine Q)) hA hini
  simpa only [Set.encard_univ] using htot

open UniqueFactorizationMonoid in
/-- The normalized superelliptic bound from the marked-radical cut, using
the canonical degree criterion on the explicitly constructed field. -/
theorem powerCurve_normalized_count_of_canonical_cut {F : ℤ[X]}
    [Fact (Irreducible (powerCurveEquation m (F.map (Int.castRingHom ℚ))))]
    (hm : 0 < m) (hF : F.Monic) (hd : 0 < F.natDegree)
    (hsq : Squarefree (F.map (Int.castRingHom ℚ)))
    (hK : 2 ≤ (Divisor.canonicalDiv (algebraMap (RatFunc ℚ)
      (PowerField m (F.map (Int.castRingHom ℚ))) RatFunc.X)).deg)
    {p : MvPolynomial (Fin 1) ℚ} (hp : p ≠ 0)
    (hcut : ∀ x : ℚ, clearedValue F x ≠ 0 →
      Real.log ((radical (x.den * (clearedValue F x).natAbs) : ℕ) : ℝ) <
        ((F.natDegree : ℝ) - 1 - 1 / (16 * (m : ℝ))) * rationalHeight x →
      MvPolynomial.eval (fun _ => x) p = 0) :
    ENat.card {Q : QbarPoint (PowerField m (F.map (Int.castRingHom ℚ))) // Q.deg = 1} ≤
      (m * (p.totalDegree + (2 * monicCoefficientSize F + 1) * monicCoefficientSize F) +
        Nat.gcd m F.natDegree : ℕ) :=
  powerCurve_normalized_count_from_affine hm hsq (powerCurve_affine_count_of_canonical_cut hm hF hd hsq hK hp hcut)

open UniqueFactorizationMonoid in
/-- The denominator-budget bound on the finite chart of the regular proper
cubic model. The unique point over infinity is counted separately. -/
theorem elliptic_normalized_denominator_count {F : ℤ[X]}
    [Fact (Irreducible (powerCurveEquation 2 (F.map (Int.castRingHom ℚ))))]
    (hF : F.Monic) (hd : F.natDegree = 3) (hsq : Squarefree (F.map (Int.castRingHom ℚ)))
    {r s k B : ℕ} {δ η : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hB : 0 < B) (hδ : 0 < δ) (hη : 0 ≤ η)
    (hrδ : 2 ≤ (r : ℝ) * δ) (hsδ : δ + η ≤ 2 * (s : ℝ) * δ)
    (hkδ : 2 * (δ + η) ≤ (k : ℝ) * δ)
    {p : MvPolynomial (Fin r) ℚ} (hp : p ≠ 0)
    (hcut : ∀ xs : Fin r → ℚ, (∀ i, clearedValue F (xs i) ≠ 0) →
      Real.log ((radical (∏ i, (xs i).den * (clearedValue F (xs i)).natAbs) : ℕ) : ℝ) <
        (2 - 1 / (16 * (s : ℝ))) * (∑ i, rationalHeight (xs i)) → MvPolynomial.eval xs p = 0) :
    ∃ chart : {Q : QbarPoint (PowerField 2 (F.map (Int.castRingHom ℚ))) //
          Q.deg = 1 ∧ Q.P.restrict (RatFunc ℚ) ≠ infPlace (RatFunc.X : RatFunc ℚ)} → ℚ × ℚ,
      Function.Injective chart ∧ (∀ Q, OnPowerCurve F 2 (chart Q)) ∧
      {Q | DenominatorBudget B δ η (chart Q).1}.encard ≤
        (2 * (p.totalDegree + (2 * monicCoefficientSize F ^ (2 * k) + 1) * monicCoefficientSize F ^ k) : ℕ) := by
  let fQ := F.map (Int.castRingHom ℚ)
  let E := PowerField 2 fQ
  have hw : (AdjoinRoot.root (powerCurveEquation 2 fQ)) ^ 2 =
      algebraMap (RatFunc ℚ) E (aeval (RatFunc.X : RatFunc ℚ) fQ) := by
    rw [ratFunc_polynomial_aeval]; exact powerCurveField_root 2 fQ
  have hm : 0 < (2 : ℕ) := by decide
  obtain ⟨chart, hc, he⟩ := polynomialKummer_rational_chart ratFunc_rationalGenerator F hsq hm hw
    (IntermediateField.adjoin_root_eq_top _) (powerCurveField_finrank hm fQ)
  refine ⟨chart, hc, he, ?_⟩
  refine (Set.encard_le_encard_of_injOn (fun Q hQ => ?_) hc.injOn).trans
    (count_elliptic_from_radical_cut hF hd hr hs hB hδ hη hrδ hsδ hkδ hp hcut)
  exact ⟨he Q, hQ⟩

end RationalPowerCurve

#print axioms kummer_fiber_card_le
#print axioms kummer_simple_fiber
#print axioms kummer_unramified_of_order_zero
#print axioms point_eq_of_chart_generator
#print axioms kummer_point_eq_of_value
#print axioms rationalPoint_eq_of_place_eq
#print axioms polynomialKummer_rational_chart
#print axioms kummer_ramificationIdx
#print axioms kummer_sum_inertiaDeg
#print axioms kummer_unique_place_of_coprime
#print axioms kummer_ramification_contribution
#print axioms polynomial_kummer_infinity_card
#print axioms degree_polynomial_zero_places
#print axioms polynomial_kummer_canonical_degree
#print axioms powerCurve_infinity_places
#print axioms powerCurve_canonical_degree
#print axioms powerCurve_unique_rational_infinity
#print axioms powerCurve_affine_count_of_canonical_cut
#print axioms powerCurve_normalized_count_from_affine
#print axioms powerCurve_normalized_count_of_canonical_cut
#print axioms elliptic_normalized_denominator_count
#print axioms Belyi.CurveField.Divisor.deg_canonicalDiv_algebraMap

end RadicalMultiplicity
