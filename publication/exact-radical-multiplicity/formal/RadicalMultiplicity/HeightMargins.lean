import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Height and truncated-prime comparisons for Sections 10 and 11. -/

namespace RadicalMultiplicity

open scoped BigOperators

set_option autoImplicit false

/-- The high-height comparison in the Belyi pullback. The three errors are
the height loss, the coefficient size of the extra factors, and the content. -/
theorem belyi_image_failure {r : ℕ} {n d epsilon loss H Himage R Rimage K G q : ℝ}
    (hr : 1 ≤ r) (he : 0 ≤ epsilon) (he' : epsilon ≤ 1)
    (heq : epsilon * n = loss) (hK : 0 ≤ K) (hq : 0 ≤ q)
    (hheight : n * H - r * K ≤ Himage)
    (hrad : Rimage ≤ R + (n + 2 - d) * H + r * G + q)
    (hhigh : r * (K + G + q) ≤ loss * H)
    (hfail : R < (d - 2 - 2 * loss) * H) :
    Rimage < (1 - epsilon) * Himage := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hq' : q ≤ r * q := by nlinarith [mul_nonneg (sub_nonneg.mpr hr') hq]
  have hheight' := mul_le_mul_of_nonneg_left hheight (sub_nonneg.mpr he')
  have hK' : 0 ≤ epsilon * (r * K) := by positivity
  have hdecomp : (1 - epsilon) * (n * H - r * K) =
      (n - loss) * H - r * K + epsilon * (r * K) := by
    rw [← heq]
    ring
  rw [hdecomp] at hheight'
  linarith

private theorem denominator_weight_share {L extra h δ η share : ℝ}
    (hδ : 0 < δ) (hη : 0 ≤ η)
    (he' : extra ≤ η * L) (hh : 2 * (δ * L + extra) ≤ h)
    (hshare : share ≤ δ * L / 2) :
    share + extra ≤ (1 / 2 - δ / (4 * (δ + η))) * h := by
  have hsum : 0 < δ + η := by positivity
  have hcoef : 0 ≤ (δ / 2 + η) / (δ + η) := by positivity
  have hlocal : δ * L / 2 + extra ≤ ((δ / 2 + η) / (δ + η)) * (δ * L + extra) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hsum]
    nlinarith [mul_le_mul_of_nonneg_left he' hδ.le]
  calc
    share + extra ≤ δ * L / 2 + extra := by linarith
    _ ≤ ((δ / 2 + η) / (δ + η)) * (δ * L + extra) := hlocal
    _ ≤ ((δ / 2 + η) / (δ + η)) * (h / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hcoef
    _ = (1 / 2 - δ / (4 * (δ + η))) * h := by
      field_simp
      ring

/-- The height cutoff for arbitrary inside and outside prime weights in the
elliptic bound. Inputs are the actual additive height and radical estimates. -/
theorem elliptic_tuple_failure {r s k : ℕ} {δ η L coefficientLog R : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hδ : 0 < δ) (hη : 0 ≤ η)
    (hL : 0 ≤ L) (hcoeff : 0 ≤ coefficientLog)
    (hrδ : 2 ≤ (r : ℝ) * δ) (hsδ : δ + η ≤ 2 * (s : ℝ) * δ)
    (hkδ : 2 * (δ + η) ≤ (k : ℝ) * δ)
    (height extra : Fin r → ℝ) (he : ∀ i, 0 ≤ extra i)
    (he' : ∀ i, extra i ≤ η * L)
    (hheight : ∀ i, 2 * (δ * L + extra i) ≤ height i)
    (hhigh : ∀ i, 2 * (k : ℝ) * coefficientLog < height i)
    (hrad : R ≤ L + (∑ i, extra i) + (3 / 2 : ℝ) * (∑ i, height i) +
      r * coefficientLog / 2) :
    R < (2 - 1 / (16 * (s : ℝ))) * (∑ i, height i) := by
  have hr' : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hs' : 0 < (s : ℝ) := Nat.cast_pos.mpr hs
  have hsum : 0 < δ + η := by positivity
  have hshare : L / (r : ℝ) ≤ δ * L / 2 := by
    rw [div_le_iff₀ hr']
    nlinarith [mul_le_mul_of_nonneg_right hrδ hL]
  let gain : ℝ := δ / (8 * (δ + η))
  have hgain : 0 < gain := by dsimp [gain]; positivity
  have hmax : 1 / (16 * (s : ℝ)) ≤ gain := by
    dsimp [gain]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith
  have hsingle (i : Fin r) :
      L / r + extra i ≤ (1 / 2 - 2 * gain) * height i := by
    have heq : 2 * gain = δ / (4 * (δ + η)) := by
      dsimp [gain]
      field_simp
      ring
    rw [heq]
    exact denominator_weight_share hδ hη (he' i) (hheight i) hshare
  have hw : L + (∑ i, extra i) ≤ (1 / 2 - 2 * gain) * (∑ i, height i) := by
    have h := Finset.sum_le_sum fun (i : Fin r) (_ : i ∈ Finset.univ) => hsingle i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hr'.ne'] at h
    exact h
  have hk' : coefficientLog / 2 ≤ gain * (2 * (k : ℝ) * coefficientLog) := by
    dsimp [gain]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < 8 * (δ + η))]
    nlinarith [mul_le_mul_of_nonneg_right hkδ hcoeff]
  have hper (i : Fin r) : coefficientLog / 2 < gain * height i :=
    hk'.trans_lt (mul_lt_mul_of_pos_left (hhigh i) hgain)
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have htotal : (r : ℝ) * coefficientLog / 2 < gain * (∑ i, height i) := by
    have h := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      (fun (i : Fin r) _ => hper i)
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
    linarith
  have hnonneg : 0 ≤ ∑ i, height i :=
    Finset.sum_nonneg fun i _ =>
      (mul_nonneg (by norm_num) (add_nonneg (mul_nonneg hδ.le hL) (he i))).trans (hheight i)
  have hscale := mul_le_mul_of_nonneg_right hmax hnonneg
  linarith

/-- The canonical degree criterion gives the height margin after the
numerator and denominator contributions at a nonzero affine value. -/
theorem superelliptic_height_failure_of_degree {m d g0 height coefficientLog R : ℝ}
    (hm : 0 < m) (hdegree : 2 ≤ m * (d - 1) - d - g0)
    (hcoeff : 0 ≤ coefficientLog) (hhigh : coefficientLog < height)
    (hrad : R ≤ (g0 / m + d / m) * height + coefficientLog / m) :
    R < (d - 1 - 1 / (16 * m)) * height := by
  have hmargin : 1 / m ≤ d - 1 - 1 / (16 * m) - (g0 / m + d / m) := by
    apply (div_le_iff₀ hm).mpr
    field_simp
    nlinarith
  have hheight : 0 ≤ height := hcoeff.trans hhigh.le
  have hh := mul_le_mul_of_nonneg_right hmargin hheight
  have hstrict := (div_lt_div_iff_of_pos_right hm).mpr hhigh
  rw [one_div, inv_mul_eq_div] at hh
  linarith

/-- The same criterion in terms of the genus and the genus formula. -/
theorem superelliptic_height_failure {m d g0 genus height coefficientLog R : ℝ}
    (hm : 0 < m) (hg : 2 ≤ genus)
    (hgenus : 2 * genus - 2 = m * (d - 1) - d - g0)
    (hcoeff : 0 ≤ coefficientLog) (hhigh : coefficientLog < height)
    (hrad : R ≤ (g0 / m + d / m) * height + coefficientLog / m) :
    R < (d - 1 - 1 / (16 * m)) * height :=
  superelliptic_height_failure_of_degree hm (by linarith) hcoeff hhigh hrad

end RadicalMultiplicity
