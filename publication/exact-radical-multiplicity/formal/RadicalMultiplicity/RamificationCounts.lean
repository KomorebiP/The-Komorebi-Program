import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Counting places from the fundamental degree identity. -/

namespace RadicalMultiplicity

open scoped BigOperators

set_option autoImplicit false

/-- The valuation equation for a power cover forces the ramification index
to be a multiple of `m / gcd m d`, where `d` is the absolute order. -/
theorem powerCover_ramification_dvd {m d e : ℕ} (hm : 0 < m) (h : m ∣ e * d) :
    m / Nat.gcd m d ∣ e := by
  let g := Nat.gcd m d
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hm
  have hcop : Nat.Coprime (m / g) (d / g) := Nat.coprime_div_gcd_div_gcd hg
  apply hcop.dvd_of_dvd_mul_right
  obtain ⟨a, ha⟩ := h
  refine ⟨a, Nat.eq_of_mul_eq_mul_right hg ?_⟩
  calc
    _ = e * d := by rw [mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_right m d)]
    _ = m * a := ha
    _ = _ := by rw [mul_right_comm, Nat.div_mul_cancel (Nat.gcd_dvd_left m d)]

/-- Even without identifying the individual branches, the fundamental
degree identity bounds the number of places over a point by `gcd m d`. -/
theorem card_powerCover_fiber {α : Type*} (fiber : Finset α) {m d : ℕ} (hm : 0 < m)
    (e f : α → ℕ) (he : ∀ x ∈ fiber, 0 < e x) (hf : ∀ x ∈ fiber, 0 < f x)
    (hlocal : ∀ x ∈ fiber, m ∣ e x * d)
    (hdegree : ∑ x ∈ fiber, e x * f x = m) : fiber.card ≤ Nat.gcd m d := by
  let k := m / Nat.gcd m d
  have hk : 0 < k := Nat.div_pos (Nat.gcd_le_left _ hm) (Nat.gcd_pos_of_pos_left _ hm)
  have hsum : fiber.card * k ≤ m := by
    rw [← hdegree, ← Finset.sum_const_nat (f := fun _ : α => k) (fun _ _ => rfl)]
    refine Finset.sum_le_sum fun x hx => ?_
    exact (Nat.le_of_dvd (he x hx) (powerCover_ramification_dvd hm (hlocal x hx))).trans
      (by simpa using Nat.mul_le_mul_left (e x) (show 1 ≤ f x from hf x hx))
  apply Nat.le_of_mul_le_mul_right _ hk
  rwa [mul_comm (Nat.gcd m d) k, Nat.div_mul_cancel (Nat.gcd_dvd_left m d)]

/-- A nonempty fiber over a simple zero consists of a unique place,
totally ramified with residue degree one. -/
theorem simple_powerCover_fiber {α : Type*} (fiber : Finset α) {m : ℕ} (hm : 0 < m)
    (e f : α → ℕ) (he : ∀ x ∈ fiber, 0 < e x) (hf : ∀ x ∈ fiber, 0 < f x)
    (hlocal : ∀ x ∈ fiber, m ∣ e x)
    (hdegree : ∑ x ∈ fiber, e x * f x = m) :
    ∃ x, fiber = {x} ∧ e x = m ∧ f x = 1 := by
  classical
  have hcard := card_powerCover_fiber fiber (d := 1) hm e f he hf
    (fun x hx => by simpa using hlocal x hx) hdegree
  rw [Nat.gcd_one_right] at hcard
  have hnonempty : fiber.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hdegree
    exact hm.ne' hdegree.symm
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hcard (Finset.card_pos.mpr hnonempty))
  have hx : x ∈ ({x} : Finset α) := Finset.mem_singleton_self x
  rw [Finset.sum_singleton] at hdegree
  have hem : e x = m := le_antisymm
    (hdegree ▸ (by simpa using Nat.mul_le_mul_left (e x) (show 1 ≤ f x from hf x hx)))
    (Nat.le_of_dvd (he x hx) (hlocal x hx))
  have hfm : f x = 1 := by
    apply Nat.eq_of_mul_eq_mul_left hm
    simpa [hem] using hdegree
  exact ⟨x, rfl, hem, hfm⟩

end RadicalMultiplicity
