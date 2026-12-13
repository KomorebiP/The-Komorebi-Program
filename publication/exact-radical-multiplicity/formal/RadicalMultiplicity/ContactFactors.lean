import RadicalMultiplicity.ContactRounding
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic

/-! Grouping and truncation of contact factors for the digit target. -/

namespace RadicalMultiplicity

open scoped BigOperators

set_option autoImplicit false

/-- The product of the scaled prime powers in one pattern. -/
def contactGroup {J : Type*} [DecidableEq J] (S : Finset ℕ) (tag : ℕ → J)
    (scale : ℕ → ℕ) (j : J) : ℕ :=
  ∏ p ∈ S.filter (fun p => tag p = j), p ^ scale p

theorem contactGroup_pos {J : Type*} [DecidableEq J] {S : Finset ℕ}
    (prime : ∀ p ∈ S, p.Prime) (tag : ℕ → J) (scale : ℕ → ℕ) (j : J) :
    0 < contactGroup S tag scale j :=
  Finset.prod_pos fun p hp => pow_pos (prime p (Finset.mem_filter.mp hp).1).pos _

theorem contactGroup_coprime {J : Type*} [DecidableEq J] {S : Finset ℕ}
    (prime : ∀ p ∈ S, p.Prime) (tag : ℕ → J) (scale : ℕ → ℕ) :
    Pairwise fun j k => (contactGroup S tag scale j).Coprime (contactGroup S tag scale k) := by
  intro j k hjk
  apply Nat.coprime_prod_left_iff.mpr
  intro p hp
  apply Nat.coprime_prod_right_iff.mpr
  intro q hq
  obtain ⟨hp, hpj⟩ := Finset.mem_filter.mp hp
  obtain ⟨hq, hqk⟩ := Finset.mem_filter.mp hq
  have hpq : p ≠ q := fun h => hjk (hpj.symm.trans (h ▸ hqk))
  exact (((Nat.coprime_primes (prime p hp) (prime q hq)).mpr hpq).pow_left _).pow_right _

/-- Prime-by-prime orders assemble to divisibility of each marked form. -/
theorem contactGroup_pow_dvd {J : Type*} [DecidableEq J] {S : Finset ℕ}
    (prime : ∀ p ∈ S, p.Prime) (tag : ℕ → J) (scale : ℕ → ℕ)
    (j : J) (e : ℕ) (a : ℤ)
    (divides : ∀ p ∈ S, tag p = j → (p : ℤ) ^ (scale p * e) ∣ a) :
    (contactGroup S tag scale j : ℤ) ^ e ∣ a := by
  rw [contactGroup, Nat.cast_prod, ← Finset.prod_pow]
  simp only [Nat.cast_pow, ← pow_mul]
  apply Finset.prod_dvd_of_coprime
  · intro p hp q hq hpq
    have h := (Nat.coprime_primes (prime p (Finset.mem_filter.mp hp).1)
      (prime q (Finset.mem_filter.mp hq).1)).mpr hpq
    simpa only [Nat.cast_pow] using ((h.pow_left (scale p * e)).pow_right (scale q * e)).isCoprime
  · intro p hp
    exact divides p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2

theorem log_nat_product {J : Type*} (S : Finset J) (a : J → ℕ)
    (ha : ∀ j ∈ S, 0 < a j) :
    Real.log ((∏ j ∈ S, a j : ℕ) : ℝ) = ∑ j ∈ S, Real.log (a j) := by
  rw [Nat.cast_prod, Real.log_prod]
  exact fun j hj => Nat.cast_ne_zero.mpr (ha j hj).ne'

theorem contactGroup_log_sum {J : Type*} [Fintype J] [DecidableEq J] {S : Finset ℕ}
    (prime : ∀ p ∈ S, p.Prime) (tag : ℕ → J) (scale : ℕ → ℕ) (w : J → ℝ) :
    (∑ j, w j * Real.log (contactGroup S tag scale j)) =
      ∑ p ∈ S, w (tag p) * (scale p : ℝ) * Real.log p := by
  have h (j : J) : Real.log (contactGroup S tag scale j) =
      ∑ p ∈ S.filter (fun p => tag p = j), (scale p : ℝ) * Real.log p := by
    rw [contactGroup, log_nat_product]
    · simp only [Nat.cast_pow, Real.log_pow]
    · exact fun p hp => pow_pos (prime p (Finset.mem_filter.mp hp).1).pos _
  simp only [h, Finset.mul_sum, ← mul_assoc]
  calc
    _ = ∑ j, ∑ p ∈ S.filter (fun p => tag p = j),
        w (tag p) * (scale p : ℝ) * Real.log p := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p hp => ?_
      rw [(Finset.mem_filter.mp hp).2]
    _ = _ := Finset.sum_fiberwise S tag _

/-- The two logarithmic estimates for the grouped prime powers.
The identity of each selected form is arbitrary, so the lemma applies to
any number of split marks as soon as the retained valuations are known. -/
theorem contactGroup_rounding {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    {S : Finset ℕ} (prime : ∀ p ∈ S, p.Prime) {E : ℕ} (hE : 0 < E)
    (v : ℕ → I → ℕ) (tag : ℕ → J) (e : J → I → ℕ)
    (orders : ∀ p ∈ S, ∀ i, e (tag p) i = v p i / contactScale E (v p)) :
    let g := contactGroup S tag (fun p => contactScale E (v p))
    let d (j : J) : ℕ := ∑ i, e j i
    let mass := ∑ p ∈ S, (∑ i, (v p i : ℝ)) * Real.log p
    let R := ∑ p ∈ S, Real.log p
    (∑ j, (d j : ℝ) * Real.log (g j)) ≤ mass ∧
    mass - R - (Fintype.card I + 1 : ℝ) * mass / E ≤
      ∑ j, ((d j : ℝ) - 1) * Real.log (g j) := by
  intro g d mass R
  classical
  have hn (p : ℕ) (hp : p ∈ S) : 0 ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (prime p hp).one_lt.le)
  constructor
  · rw [contactGroup_log_sum prime]
    apply Finset.sum_le_sum
    intro p hp
    apply mul_le_mul_of_nonneg_right _ (hn p hp)
    have h : d (tag p) * contactScale E (v p) ≤ ∑ i, v p i := by
      change (∑ i, e (tag p) i) * contactScale E (v p) ≤ _
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => by rw [orders p hp]; exact Nat.div_mul_le_self ..
    exact_mod_cast h
  · rw [contactGroup_log_sum prime]
    have h (p : ℕ) (hp : p ∈ S) :
        (∑ i, (v p i : ℝ)) * Real.log p - Real.log p -
          ((Fintype.card I + 1 : ℝ) / E) * ((∑ i, (v p i : ℝ)) * Real.log p) ≤
        ((d (tag p) : ℝ) - 1) * (contactScale E (v p) : ℝ) * Real.log p := by
      have hlocal := contact_rounding_loss hE (v p)
      simp only [d, orders p hp]
      have h := mul_le_mul_of_nonneg_right hlocal (hn p hp)
      simp only [div_eq_mul_inv] at h ⊢
      nlinarith only [h]
    have hs := Finset.sum_le_sum h
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hs
    change mass - R - _ ≤ _ at hs
    convert hs using 1
    ring

/-- Nonnegative floor order for any positive marking margin. -/
noncomputable def contactOrder (A : ℕ) (ε : ℝ) (d : ℕ) : ℕ :=
  ⌊((d : ℝ) - 1 - ε) * A⌋₊

theorem contactOrder_le {A d : ℕ} {ε : ℝ} (hε : 0 ≤ ε) :
    contactOrder A ε d ≤ A * d := by
  unfold contactOrder
  have h : ((d : ℝ) - 1 - ε) * A ≤ ((A * d : ℕ) : ℝ) := by
    rw [Nat.cast_mul, mul_comm (A : ℝ)]
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  exact (Nat.floor_mono h).trans_eq (Nat.floor_natCast _)

/-- Passing to integral truncated coefficients costs at most
`(ε + 1/A) mass`, including patterns whose order is zero. -/
theorem contactOrder_log_budget {J : Type*} [Fintype J] (g d : J → ℕ)
    (hg : ∀ j, 0 < g j) {A : ℕ} (hA : 0 < A) {ε mass : ℝ} (hε : 0 ≤ ε)
    (hmass : (∑ j, (d j : ℝ) * Real.log (g j)) ≤ mass) :
    let W := ∏ j, (g j) ^ contactOrder A ε (d j)
    (∑ j, ((d j : ℝ) - 1) * Real.log (g j)) - (ε + 1 / (A : ℝ)) * mass ≤
      Real.log (W : ℝ) / A ∧ Real.log (W : ℝ) ≤ A * mass := by
  intro W
  classical
  have ha : 0 < (A : ℝ) := Nat.cast_pos.mpr hA
  have hlog (j : J) : 0 ≤ Real.log (g j : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.succ_le_iff.mpr (hg j))
  have hW : Real.log (W : ℝ) = ∑ j, (contactOrder A ε (d j) : ℝ) * Real.log (g j) := by
    change Real.log ((∏ j, (g j) ^ contactOrder A ε (d j) : ℕ) : ℝ) = _
    rw [log_nat_product _ _ (fun j _ => pow_pos (hg j) _)]
    simp only [Nat.cast_pow, Real.log_pow]
  rw [hW]
  constructor
  · rw [Finset.sum_div]
    have hl (j : J) : ((d j : ℝ) - 1 - (ε + 1 / (A : ℝ)) * d j) ≤
        (contactOrder A ε (d j) : ℝ) / A := by
      by_cases hd : d j = 0
      · simp only [hd, Nat.cast_zero, mul_zero, sub_zero, zero_sub]
        have hp : 0 ≤ (contactOrder A ε 0 : ℝ) / A := by positivity
        linarith
      · have hd' : 1 ≤ (d j : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
        apply (le_div_iff₀ ha).mpr
        have hf := Nat.lt_floor_add_one (((d j : ℝ) - 1 - ε) * A)
        have hc : 0 ≤ (ε * (A : ℝ) + 1) * ((d j : ℝ) - 1) :=
          mul_nonneg (by positivity) (sub_nonneg.mpr hd')
        unfold contactOrder
        calc
          _ ≤ ((d j : ℝ) - 1 - ε) * A - 1 := by
            have he : (1 / (A : ℝ)) * A = 1 := one_div_mul_cancel ha.ne'
            have hx : (ε + 1 / (A : ℝ)) * d j * A = (ε * A + 1) * d j := by
              calc
                _ = (ε * A + (1 / (A : ℝ)) * A) * d j := by ring
                _ = _ := by rw [he]
            rw [sub_mul, hx]
            linarith only [hc]
          _ ≤ _ := by linarith only [hf]
    have hs := Finset.sum_le_sum (s := (Finset.univ : Finset J)) fun j _ =>
      mul_le_mul_of_nonneg_right (hl j) (hlog j)
    simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at hs
    have hmass' := mul_le_mul_of_nonneg_left hmass (by positivity : 0 ≤ ε + 1 / (A : ℝ))
    apply (sub_le_sub_left hmass' (∑ j, ((d j : ℝ) - 1) * Real.log (g j))).trans
    simpa only [sub_mul, Finset.sum_sub_distrib, div_mul_eq_mul_div, one_mul] using hs
  · have hp (j : J) : (contactOrder A ε (d j) : ℝ) ≤ (A : ℝ) * d j := by
      exact_mod_cast (contactOrder_le (A := A) (d := d j) hε)
    calc
      (∑ j, (contactOrder A ε (d j) : ℝ) * Real.log (g j)) ≤
          ∑ j, ((A : ℝ) * d j) * Real.log (g j) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hp j) (hlog j)
      _ = A * (∑ j, (d j : ℝ) * Real.log (g j)) := by rw [Finset.mul_sum]; simp only [mul_assoc]
      _ ≤ A * mass := mul_le_mul_of_nonneg_left hmass ha.le

end RadicalMultiplicity
