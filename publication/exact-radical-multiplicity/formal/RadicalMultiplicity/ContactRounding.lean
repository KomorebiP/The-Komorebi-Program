import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The determinant and valuation rounding estimates in the Witt target construction. -/

namespace RadicalMultiplicity

open scoped BigOperators

set_option autoImplicit false

/-- A simultaneous contact of two forms on a primitive pair divides the
determinant of the forms. -/
theorem commonContact_dvd_determinant {a c u v u' v' q : ℤ}
    (primitive : IsCoprime a c) (h : q ∣ u * a + v * c)
    (h' : q ∣ u' * a + v' * c) : q ∣ u * v' - u' * v := by
  have ha : q ∣ (u * v' - u' * v) * a := by
    have he := dvd_sub (dvd_mul_of_dvd_right h v') (dvd_mul_of_dvd_right h' v)
    convert he using 1
    ring
  have hc : q ∣ (u * v' - u' * v) * c := by
    have he := dvd_sub (dvd_mul_of_dvd_right h' u) (dvd_mul_of_dvd_right h u')
    convert he using 1
    ring
  obtain ⟨s, t, hst⟩ := primitive
  have hd := dvd_add (dvd_mul_of_dvd_right ha s) (dvd_mul_of_dvd_right hc t)
  convert hd using 1
  calc
    _ = (u * v' - u' * v) * 1 := by ring
    _ = (u * v' - u' * v) * (s * a + t * c) := by rw [hst]
    _ = _ := by ring

/-- The integer scale of the valuation pattern at one contact prime. -/
def contactScale {ι : Type*} [Fintype ι] (E : ℕ) (v : ι → ℕ) : ℕ :=
  max 1 (Finset.univ.sup v / E)

theorem contactScale_pos {ι : Type*} [Fintype ι] (E : ℕ) (v : ι → ℕ) :
    0 < contactScale E v := by
  unfold contactScale
  omega

theorem roundedOrder_lt {ι : Type*} [Fintype ι] {E : ℕ} (hE : 0 < E) (v : ι → ℕ)
    (i : ι) : v i / contactScale E v < 2 * E := by
  let b := Finset.univ.sup v
  let c := contactScale E v
  have hmax : v i ≤ b := Finset.le_sup (Finset.mem_univ i)
  have hb : b < (b / E + 1) * E := (Nat.div_lt_iff_lt_mul hE).mp (Nat.lt_succ_self _)
  have hc : b / E ≤ c := le_max_right ..
  have hc1 : 1 ≤ c := le_max_left ..
  apply (Nat.div_lt_iff_lt_mul (contactScale_pos E v)).mpr
  calc
    _ ≤ b := hmax
    _ < (b / E + 1) * E := hb
    _ ≤ (2 * c) * E := Nat.mul_le_mul_right _ (by omega)
    _ = (2 * E) * c := by ring

private theorem contactScale_charge {ι : Type*} [Fintype ι]
    (E : ℕ) (v : ι → ℕ) (hc : contactScale E v ≠ 1) :
    contactScale E v * E ≤ ∑ i, v i := by
  classical
  have hmax : Finset.univ.sup v ≤ ∑ i, v i := by
    apply Finset.sup_le
    intro i hi
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (v j)) hi
  have he : 1 ≤ Finset.univ.sup v / E := by
    by_contra! h
    apply hc
    unfold contactScale
    omega
  rw [contactScale, max_eq_right he]
  exact (Nat.div_mul_le_self _ _).trans hmax

/-- Rounding the orders at one prime loses at most the stated fraction of
their sum. The unrounded subtraction of one accounts for truncation. -/
theorem contact_rounding_loss {ι : Type*} [Fintype ι] {E : ℕ}
    (hE : 0 < E) (v : ι → ℕ) :
    (∑ i, (v i : ℝ)) - 1 -
        (contactScale E v : ℝ) * ((∑ i, (v i / contactScale E v : ℕ)) - 1 : ℝ)
      ≤ (Fintype.card ι + 1 : ℝ) * (∑ i, (v i : ℝ)) / E := by
  classical
  let c := contactScale E v
  change (∑ i, (v i : ℝ)) - 1 - (c : ℝ) * ((∑ i, (v i / c : ℕ)) - 1 : ℝ) ≤ _
  by_cases hc : c = 1
  · simp [hc]
    exact div_nonneg (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun (i : ι) _ => Nat.cast_nonneg (v i))) (Nat.cast_nonneg E)
  have hcpos : 0 < c := contactScale_pos E v
  have he : (c : ℝ) * E ≤ ∑ i, (v i : ℝ) := by
    exact_mod_cast contactScale_charge E v hc
  have hrow (i : ι) : (v i : ℝ) ≤ (c : ℝ) * (v i / c : ℕ) + c := by
    have hx := Nat.mod_add_div (v i) c
    have hx' := Nat.mod_lt (v i) hcpos
    exact_mod_cast (show v i ≤ c * (v i / c) + c by omega)
  have hsum := Finset.sum_le_sum fun (i : ι) (_ : i ∈ Finset.univ) => hrow i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hsum
  have hcharge : (Fintype.card ι + 1 : ℝ) * c ≤
      (Fintype.card ι + 1 : ℝ) * (∑ i, (v i : ℝ)) / E := by
    apply (le_div_iff₀ (Nat.cast_pos.mpr hE)).mpr
    simpa only [mul_assoc] using (mul_le_mul_of_nonneg_left he
      (by positivity : 0 ≤ (Fintype.card ι + 1 : ℝ)))
  push_cast
  linarith

end RadicalMultiplicity
