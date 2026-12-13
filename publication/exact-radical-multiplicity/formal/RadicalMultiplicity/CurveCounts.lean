import RadicalMultiplicity.CurveDenominators
import RadicalMultiplicity.Pullback
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ENat.SuccOrder

/-! Counting rational points from an affine exceptional equation. -/

namespace RadicalMultiplicity

open scoped BigOperators

set_option autoImplicit false

def rationalHeightSize (x : ℚ) : ℕ := max x.num.natAbs x.den

noncomputable def rationalHeight (x : ℚ) : ℝ := Real.log (rationalHeightSize x)

private theorem heightSize_le_of_log_le {x : ℚ} {cap : ℕ} (hc : 0 < cap)
    (h : rationalHeight x ≤ Real.log cap) : rationalHeightSize x ≤ cap := by
  have hx : 0 < rationalHeightSize x := x.den_pos.trans_le (le_max_right ..)
  exact_mod_cast (Real.log_le_log_iff (Nat.cast_pos.mpr hx) (Nat.cast_pos.mpr hc)).mp h

def rationalBox (numerators denominators exponent : ℕ) : Finset ℚ :=
  ((Finset.Icc (-(numerators : ℤ)) numerators) ×ˢ (Finset.Icc 1 denominators)).image
    (fun (t : ℤ × ℕ) => (t.1 : ℚ) / (t.2 : ℚ) ^ exponent)

theorem rationalBox_card_le (numerators denominators exponent : ℕ) :
    (rationalBox numerators denominators exponent).card ≤ (2 * numerators + 1) * denominators := by
  unfold rationalBox
  apply Finset.card_image_le.trans
  rw [Finset.card_product, Int.card_Icc, Nat.card_Icc]
  apply Nat.mul_le_mul
  · omega
  · omega

theorem mem_rationalBox {x : ℚ} {a b e q : ℕ}
    (hnum : x.num.natAbs ≤ a) (hq : 0 < q) (hd : q ≤ b)
    (hden : x.den = q ^ e) : x ∈ rationalBox a b e := by
  apply Finset.mem_image.mpr
  refine ⟨(x.num, q), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_, Finset.mem_Icc.mpr ⟨hq, hd⟩⟩, ?_⟩
  · omega
  · rw [← Nat.cast_pow, ← hden, Rat.num_div_den]

/-- The usual affine rational points of \(y^m=f(x)\). -/
def OnPowerCurve (f : Polynomial ℤ) (m : ℕ) (P : ℚ × ℚ) : Prop :=
  P.2 ^ m = f.eval₂ (Int.castRingHom ℚ) P.1

private theorem power_fiber_card_le {m : ℕ} (hm : 0 < m) (value : ℚ) (s : Finset ℚ)
    (hs : ∀ y ∈ s, y ^ m = value) : s.card ≤ m := by
  let p : Polynomial ℚ := Polynomial.X ^ m - Polynomial.C value
  have hp : p ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hm _
  have hsub : s ⊆ p.roots.toFinset := by
    intro y hy
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
    simp [p, Polynomial.IsRoot, hs y hy]
  exact (Finset.card_le_card hsub).trans <|
    (Multiset.toFinset_card_le _).trans <| (Polynomial.card_roots' p).trans <| by
      simp [p]

private theorem points_card_le_mul {f : Polynomial ℤ} {m : ℕ} (hm : 0 < m)
    (s : Finset (ℚ × ℚ)) (xs : Finset ℚ) (hx : ∀ P ∈ s, P.1 ∈ xs)
    (hcurve : ∀ P ∈ s, OnPowerCurve f m P) :
    s.card ≤ m * xs.card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise hx]
  calc
    _ ≤ ∑ _x ∈ xs, m := by
      apply Finset.sum_le_sum
      intro x _
      let box := s.filter fun P => P.1 = x
      have hinj : Set.InjOn Prod.snd (box : Set (ℚ × ℚ)) := by
        intro P hP Q hQ h
        exact Prod.ext ((Finset.mem_filter.mp hP).2.trans (Finset.mem_filter.mp hQ).2.symm) h
      change box.card ≤ m
      rw [← Finset.card_image_of_injOn hinj]
      apply power_fiber_card_le hm (f.eval₂ (Int.castRingHom ℚ) x)
      intro y hy
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hP, he⟩ := Finset.mem_filter.mp hP
      simpa [OnPowerCurve, he] using hcurve P hP
    _ = m * xs.card := by simp [mul_comm]

/-- A cut on all tuples of high affine points bounds their distinct
x-coordinates. Taking the fibers of \(y^m=f(x)\) gives the point count. -/
theorem count_powerCurve_from_cut {f : Polynomial ℤ} {r m : ℕ} (hm : 0 < m)
    {S : Set (ℚ × ℚ)} (hcurve : ∀ P ∈ S, OnPowerCurve f m P)
    {p : MvPolynomial (Fin r) ℚ} (hp : p ≠ 0)
    (cap : ℝ) (low : Finset ℚ)
    (hlow : ∀ P ∈ S, rationalHeight P.1 ≤ cap → P.1 ∈ low)
    (hcut : ∀ t : Fin r → ℚ × ℚ, (∀ i, t i ∈ S ∧ cap < rationalHeight (t i).1) →
      MvPolynomial.eval (fun i => (t i).1) p = 0) :
    S.encard ≤ (m * (p.totalDegree + low.card) : ℕ) := by
  classical
  have hb : S.encard < (m * (p.totalDegree + low.card) + 1 : ℕ) := by
    apply encard_lt_of_finset_count
    intro t ht
    let high := t.filter fun P => cap < rationalHeight P.1
    let small := t.filter fun P => ¬ cap < rationalHeight P.1
    let grid := high.image Prod.fst
    have hg : grid.card ≤ p.totalDegree := by
      apply grid_card_le_totalDegree hp
      intro x hx
      have he (i : Fin r) : ∃ P ∈ high, P.1 = x i := Finset.mem_image.mp (hx i)
      choose points hpoints hcoord using he
      have heval : (fun i => (points i).1) = x := funext hcoord
      rw [← heval]
      exact hcut points fun i => ⟨ht (Finset.mem_filter.mp (hpoints i)).1,
        (Finset.mem_filter.mp (hpoints i)).2⟩
    have hh : high.card ≤ m * p.totalDegree :=
      (points_card_le_mul hm high grid (fun P hP => Finset.mem_image_of_mem _ hP)
        (fun P hP => hcurve P (ht (Finset.mem_filter.mp hP).1))).trans
        (Nat.mul_le_mul_left _ hg)
    have hlo : small.card ≤ m * low.card :=
      points_card_le_mul hm small low
        (fun P hP => hlow P (ht (Finset.mem_filter.mp hP).1)
          (le_of_not_gt (Finset.mem_filter.mp hP).2))
        (fun P hP => hcurve P (ht (Finset.mem_filter.mp hP).1))
    have hc : high.card + small.card = t.card :=
      Finset.card_filter_add_card_filter_not (s := t) _
    rw [Nat.mul_add]
    omega
  exact ENat.lt_natCast_add_one_iff.mp (by exact_mod_cast hb)

/-- The small-height box and the degree-two fiber bound for the
elliptic theorem, given its exceptional equation for high tuples. -/
theorem count_elliptic_from_cut {r : ℕ} {f : Polynomial ℤ}
    (hf : f.Monic) (hdeg : f.natDegree = 3)
    {S : Set (ℚ × ℚ)} (hcurve : ∀ P ∈ S, OnPowerCurve f 2 P)
    {p : MvPolynomial (Fin r) ℚ} (hp : p ≠ 0) {M : ℕ} (hM : 0 < M) (k : ℕ)
    (hcut : ∀ t : Fin r → ℚ × ℚ,
      (∀ i, t i ∈ S ∧ Real.log ((M ^ (2*k) : ℕ) : ℝ) < rationalHeight (t i).1) →
      MvPolynomial.eval (fun i => (t i).1) p = 0) :
    S.encard ≤ (2 * (p.totalDegree + (2 * M ^ (2*k) + 1) * M ^ k) : ℕ) := by
  apply (count_powerCurve_from_cut (by decide) hcurve hp _
    (rationalBox (M ^ (2*k)) (M ^ k) 2) ?_ hcut).trans
  · exact_mod_cast Nat.mul_le_mul_left 2 (Nat.add_le_add_left (rationalBox_card_le _ _ _) _)
  · intro P hP hH
    have hx := heightSize_le_of_log_le (pow_pos hM _) hH
    obtain ⟨b, hb, hd, _⟩ :=
      superelliptic_denominators hf (by decide : 0 < 2) (hcurve P hP)
    rw [hdeg] at hd
    change P.1.den = b ^ 2 at hd
    have hbK : b ≤ M ^ k := by
      have hh : b ^ 2 ≤ (M ^ k) ^ 2 := by
        rw [← hd, ← pow_mul, mul_comm k 2]
        exact (le_max_right P.1.num.natAbs P.1.den).trans hx
      by_contra! h
      exact (Nat.pow_lt_pow_left h (by decide)).not_ge hh
    exact mem_rationalBox ((le_max_left ..).trans hx) hb hbK hd

/-- The superelliptic bound for affine coordinates given the one-variable cut.
Points over infinity are a separate geometric fiber. -/
theorem count_superelliptic_affine_from_cut {f : Polynomial ℤ} {m A : ℕ}
    (hm : 0 < m) (hA : 0 < A)
    {p : MvPolynomial (Fin 1) ℚ} (hp : p ≠ 0)
    (hcut : ∀ t : Fin 1 → ℚ × ℚ,
      (∀ i, OnPowerCurve f m (t i) ∧ Real.log A < rationalHeight (t i).1) →
      MvPolynomial.eval (fun i => (t i).1) p = 0) :
    {P | OnPowerCurve f m P}.encard ≤ (m * (p.totalDegree + (2 * A + 1) * A) : ℕ) := by
  apply (count_powerCurve_from_cut hm (fun _ hP => hP) hp _
    (rationalBox A A 1) ?_ hcut).trans
  · exact_mod_cast Nat.mul_le_mul_left m (Nat.add_le_add_left (rationalBox_card_le _ _ _) _)
  · intro P _ hH
    have hx := heightSize_le_of_log_le hA hH
    exact mem_rationalBox ((le_max_left ..).trans hx) P.1.den_pos
      ((le_max_right ..).trans hx) (pow_one _).symm

end RadicalMultiplicity
