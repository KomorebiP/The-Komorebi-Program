import RadicalMultiplicity.Bounds
import RadicalMultiplicity.Polynomials
import Mathlib.Algebra.MvPolynomial.CommRing

/-! A finite height cutoff is absorbed by a single polynomial factor. -/

namespace RadicalMultiplicity

open scoped BigOperators
open UniqueFactorizationMonoid

set_option autoImplicit false

private abbrev Box (cap : ℕ) := Fin (cap + 1) × Fin (cap + 1)

private noncomputable def boxFactor {cap : ℕ} (u : Box cap) :
    MvPolynomial (Fin 4) ℚ :=
  MvPolynomial.X 0 - MvPolynomial.C ((u.1.val : ℚ) / u.2.val)

private noncomputable def lowHeightFactor (cap : ℕ) : MvPolynomial (Fin 4) ℚ :=
  ∏ u : Box cap, boxFactor u

private theorem lowHeightFactor_nonzero (cap : ℕ) : lowHeightFactor cap ≠ 0 := by
  classical
  refine Finset.prod_ne_zero_iff.mpr fun u _ hu => ?_
  have he : (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℚ) =
      MvPolynomial.C ((u.1.val : ℚ) / u.2.val) := sub_eq_zero.mp hu
  simpa using congrArg MvPolynomial.totalDegree he

private theorem lowHeightFactor_degree (cap : ℕ) :
    (lowHeightFactor cap).totalDegree ≤ (cap + 1) ^ 2 := by
  classical
  unfold lowHeightFactor
  apply (MvPolynomial.totalDegree_finsetProd _ _).trans
  calc
    _ ≤ ∑ _u : Box cap, 1 := by
      apply Finset.sum_le_sum
      intro u _
      simpa [boxFactor] using
        MvPolynomial.totalDegree_sub_C_le
          (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℚ) ((u.1.val : ℚ) / u.2.val)
    _ = (cap + 1) ^ 2 := by simp [Box, pow_two]

private theorem lowHeightFactor_vanishes {cap : ℕ} (t : Fin 4 → Addition)
    (ht : (t 0).c ≤ cap) :
    MvPolynomial.eval (fun i => (t i).ratio) (lowHeightFactor cap) = 0 := by
  classical
  unfold lowHeightFactor
  rw [MvPolynomial.eval_prod]
  have ha := (t 0).a_lt_c
  let u : Box cap := (⟨(t 0).a, by omega⟩, ⟨(t 0).c, by omega⟩)
  apply Finset.prod_eq_zero (i := u) (Finset.mem_univ u)
  simp [boxFactor, u, Addition.ratio]

/-- The quantitative obstruction and specialization must supply an equation
for failures whose first denominator lies above a fixed cutoff. -/
def HighFirstCoordinateCut (cap degree : ℕ) : Prop :=
  ∃ p : MvPolynomial (Fin 4) ℚ, p ≠ 0 ∧ p.totalDegree ≤ degree ∧
    ∀ t : Fin 4 → Addition, cap < (t 0).c →
      radical (∏ i, (t i).termsProduct) ^ 16 < (∏ i, (t i).c) ^ 15 →
      MvPolynomial.eval (fun i => (t i).ratio) p = 0

private def pairCoordinate (t : Fin 4 → Addition) (ij : Fin 4 × Fin 2) : ℕ :=
  if ij.2 = 0 then (t ij.1).a else (t ij.1).c

def scaledPair (t : Fin 4 → Addition) {D : ℕ}
    (s : Fin 4 → Fin (D + 1)) (ij : Fin 4 × Fin 2) : ℤ :=
  ((s ij.1).val + 1 : ℤ) * pairCoordinate t ij

@[simp] theorem scaledPair_zero (t : Fin 4 → Addition) {D : ℕ}
    (s : Fin 4 → Fin (D + 1)) (i : Fin 4) :
    scaledPair t s (i,0) = ((s i).val + 1 : ℤ) * (t i).a := by
  simp [scaledPair, pairCoordinate]

@[simp] theorem scaledPair_one (t : Fin 4 → Addition) {D : ℕ}
    (s : Fin 4 → Fin (D + 1)) (i : Fin 4) :
    scaledPair t s (i,1) = ((s i).val + 1 : ℤ) * (t i).c := by
  simp [scaledPair, pairCoordinate]

/-- On the affine chart of positive additions, eventual zeros at all the integer
scales from 1 through D + 1 supply a rational high-cut equation of degree D. -/
theorem highCut_of_eventualResidueEquations {cap D : ℕ} {κ : Type*}
    (index : κ → ℕ) (K : κ → Type*) [∀ k, Field (K k)] [∀ k, CharP (K k) (index k)]
    (equation : ∀ k, MvPolynomial (Fin 4 × Fin 2) (K k))
    (unbounded : ∀ N, ∃ k, N ≤ index k)
    (nonzero : ∀ k, equation k ≠ 0)
    (degrees : ∀ k, (equation k).totalDegree ≤ D)
    (vanish : ∀ t : Fin 4 → Addition, cap < (t 0).c →
      radical (∏ i, (t i).termsProduct) ^ 16 < (∏ i, (t i).c) ^ 15 →
      ∀ s : Fin 4 → Fin (D + 1), ∃ N, ∀ k, N ≤ index k →
        MvPolynomial.eval (fun ij => (scaledPair t s ij : K k)) (equation k) = 0) :
    HighFirstCoordinateCut cap D := by
  let Targets := {t : Fin 4 → Addition // cap < (t 0).c ∧
    radical (∏ i, (t i).termsProduct) ^ 16 < (∏ i, (t i).c) ^ 15}
  let points (ts : Targets × (Fin 4 → Fin (D + 1))) := scaledPair ts.1.val ts.2
  obtain ⟨p, hp, hd, hv⟩ := specialize_in_unbounded_characteristic D points index K
    equation unbounded nonzero degrees (fun ts => vanish ts.1.val ts.1.property.1 ts.1.property.2 ts.2)
  let embed : Fin (D + 1) ↪ ℚ :=
    ⟨fun k => (k.val : ℚ) + 1, fun _ _ h => Fin.ext (by exact_mod_cast add_right_cancel h)⟩
  let grid := Finset.univ.map embed
  have hgrid : D < grid.card := by simp [grid]
  let x (a : Targets) (ij : Fin 4 × Fin 2) := (pairCoordinate a.val ij : ℚ)
  obtain ⟨q, hq, hqd, hqv⟩ := descend_scaled_equation x grid hgrid
    (fun a i => by simpa [x, pairCoordinate] using (a.val i).c_pos.ne') p hp hd (by
      intro a z hz
      have hm (i : Fin 4) : ∃ j, j ∈ (Finset.univ : Finset (Fin (D + 1))) ∧ embed j = z i :=
        Finset.mem_map.mp (hz i)
      choose s _hs hzs using hm
      have hcast : (fun ij => z ij.1 * x a ij) = (fun ij => (points (a, s) ij : ℚ)) := by
        funext ij
        rw [← hzs ij.1]
        change ((s ij.1).val + 1 : ℚ) * (pairCoordinate a.val ij : ℚ) =
          ((((s ij.1).val + 1 : ℤ) * pairCoordinate a.val ij : ℤ) : ℚ)
        push_cast
        rfl
      rw [hcast]
      exact hv (a, s))
  refine ⟨q, hq, hqd, fun t ht hFailure => ?_⟩
  simpa [x, pairCoordinate, Addition.ratio] using hqv ⟨t, ht, hFailure⟩

theorem exceptionalEquation_of_highCut {cap degree bound : ℕ}
    (h : HighFirstCoordinateCut cap degree) (hd : degree + (cap + 1) ^ 2 < bound) :
    ExceptionalEquation 4 bound := by
  obtain ⟨p, hp, hdeg, hv⟩ := h
  refine ⟨p * lowHeightFactor cap, mul_ne_zero hp (lowHeightFactor_nonzero cap), ?_, ?_⟩
  · exact (MvPolynomial.totalDegree_mul _ _).trans_lt
      ((Nat.add_le_add hdeg (lowHeightFactor_degree cap)).trans_lt hd)
  · intro t ht
    rw [map_mul]
    rcases le_or_gt (t 0).c cap with hlo | hhi
    · rw [lowHeightFactor_vanishes t hlo, mul_zero]
    · rw [hv t hhi ht, zero_mul]

/-- The finite denominator box fits within the paper's degree allowance. -/
theorem cutoff_degree_budget {H degree : ℕ} (hH : 0 < H)
    (hd : degree ≤ 2 ^ (4 * H + 2)) :
    degree + (2 ^ (2 * H) + 1) ^ 2 < 2 ^ (8 * H) := by
  have hpos : 1 ≤ (2 : ℕ) ^ (2 * H) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hbox : (2 ^ (2 * H) + 1) ^ 2 ≤ (2 : ℕ) ^ (4 * H + 2) := by
    calc
      _ ≤ (2 * (2 : ℕ) ^ (2 * H)) ^ 2 := pow_le_pow_left' (by omega) _
      _ = (2 ^ (2 * H + 1)) ^ 2 :=
        congrArg (fun n : ℕ => n ^ 2) (pow_succ' (2 : ℕ) (2 * H)).symm
      _ = 2 ^ (4 * H + 2) := by rw [← pow_mul]; congr 1; omega
  calc
    _ ≤ (2 : ℕ) ^ (4 * H + 2) + 2 ^ (4 * H + 2) := Nat.add_le_add hd hbox
    _ = 2 * 2 ^ (4 * H + 2) := by omega
    _ = 2 ^ (4 * H + 3) := (pow_succ' (2 : ℕ) (4 * H + 2)).symm
    _ < 2 ^ (8 * H) := Nat.pow_lt_pow_right (by decide) (by omega)

/-- The two arithmetic bounds of the paper follow from the indicated high
cut and the explicit finite height estimate. -/
theorem counts_of_highCut (Z : ℕ) (hZ : Z ≤ 2 ^ (1001 + 2 ^ 404)) :
    let B : ℕ := 2 ^ (Z ^ 6)
    let K : ℕ := 2 ^ (2 * B ^ 4)
    let X := K ^ 6 * B
    let H : ℕ := 2 ^ (2 * X ^ 2)
    ∀ degree : ℕ, HighFirstCoordinateCut (2 ^ (2 * H)) degree →
      degree ≤ 2 ^ (4 * H + 2) →
      (∀ R : ℕ, {t : Addition | t.rad = R}.encard < tower 6 407) ∧
      (∀ budget : ℕ, 0 < budget →
        {t : Addition | Covers budget 4 5 t}.encard < tower 6 407) := by
  dsimp only
  intro degree hcut hdegree
  have h := exceptionalEquation_of_highCut hcut
    ((cutoff_degree_budget (Nat.pow_pos (by decide)) hdegree).trans
      (finite_threshold_below_tower Z 404 (by decide) hZ))
  exact ⟨fun R => exact_radical_encard R h, fun _ hb =>
    partial_support_encard h (by decide) hb (by decide) (by decide)⟩

end RadicalMultiplicity
