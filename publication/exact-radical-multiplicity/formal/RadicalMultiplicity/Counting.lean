import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Data.Set.Card
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Radical multiplicity

The counting argument takes a bounded-degree exceptional polynomial as an
explicit hypothesis. Positive additions are represented by their reduced
fractions a / c.
-/

namespace RadicalMultiplicity

open scoped BigOperators
open UniqueFactorizationMonoid

set_option autoImplicit false

/-- A primitive positive ordered addition a + (c - a) = c. -/
@[ext]
structure Addition where
  a : ℕ
  c : ℕ
  a_pos : 0 < a
  a_lt_c : a < c
  coprime : a.Coprime c
  deriving DecidableEq

namespace Addition

def b (t : Addition) : ℕ := t.c - t.a
def termsProduct (t : Addition) : ℕ := t.a * t.b * t.c
noncomputable def rad (t : Addition) : ℕ := radical t.termsProduct
def ratio (t : Addition) : ℚ := (t.a : ℚ) / t.c

theorem b_pos (t : Addition) : 0 < t.b := Nat.sub_pos_of_lt t.a_lt_c

theorem c_pos (t : Addition) : 0 < t.c := t.a_pos.trans t.a_lt_c

theorem sum_ab (t : Addition) : t.a + t.b = t.c := by
  dsimp [b]
  have ha := t.a_lt_c
  omega

theorem termsProduct_pos (t : Addition) : 0 < t.termsProduct :=
  Nat.mul_pos (Nat.mul_pos t.a_pos t.b_pos) t.c_pos

theorem rad_pos (t : Addition) : 0 < t.rad := Nat.radical_pos _

theorem four_mul_rad_le (t : Addition) : 4 * t.rad ≤ t.c ^ 3 := by
  have hab : 4 * t.a * t.b ≤ t.c ^ 2 := by
    have hs : (t.a : ℤ) + t.b = t.c := by exact_mod_cast t.sum_ab
    exact_mod_cast
      (show 4 * (t.a : ℤ) * t.b ≤ (t.c : ℤ) ^ 2 by
        nlinarith [sq_nonneg ((t.a : ℤ) - t.b)])
  calc
    4 * t.rad ≤ 4 * t.termsProduct :=
      Nat.mul_le_mul_left _ ((Nat.radical_le_self_iff).2 t.termsProduct_pos.ne')
    _ = (4 * t.a * t.b) * t.c := by unfold termsProduct; ring
    _ ≤ t.c ^ 2 * t.c := Nat.mul_le_mul_right _ hab
    _ = t.c ^ 3 := by ring

theorem ratio_injective : Function.Injective ratio := by
  intro x y h
  have hx : (x.c : ℚ) ≠ 0 := by exact_mod_cast x.c_pos.ne'
  have hy : (y.c : ℚ) ≠ 0 := by exact_mod_cast y.c_pos.ne'
  have hcross : x.a * y.c = y.a * x.c := by
    exact_mod_cast (div_eq_div_iff hx hy).1 h
  have hxy : x.c ∣ y.c := x.coprime.symm.dvd_of_dvd_mul_left (by
    rw [hcross]
    exact dvd_mul_left _ _)
  have hyx : y.c ∣ x.c := y.coprime.symm.dvd_of_dvd_mul_left (by
    rw [← hcross]
    exact dvd_mul_left _ _)
  have hc : x.c = y.c := Nat.dvd_antisymm hxy hyx
  have ha : x.a = y.a := by
    rw [hc] at hcross
    exact Nat.eq_of_mul_eq_mul_right y.c_pos hcross
  exact Addition.ext ha hc

end Addition

/-- A pointwise cutoff in a product of three-marked rational lines, in integer
form. The strict inequality encodes the failure at coefficient 15 / 16. -/
def ExceptionalEquation (r bound : ℕ) : Prop :=
  ∃ p : MvPolynomial (Fin r) ℚ, p ≠ 0 ∧ p.totalDegree < bound ∧
    ∀ t : Fin r → Addition,
      radical (∏ i, (t i).termsProduct) ^ 16 < (∏ i, (t i).c) ^ 15 →
      MvPolynomial.eval (fun i => (t i).ratio) p = 0

theorem grid_card_le_totalDegree {r : ℕ} {p : MvPolynomial (Fin r) ℚ}
    (hp : p ≠ 0) (s : Finset ℚ)
    (hzero : ∀ x : Fin r → ℚ, (∀ i, x i ∈ s) → MvPolynomial.eval x p = 0) :
    s.card ≤ p.totalDegree := by
  classical
  by_cases hs : s.card = 0
  · simp [hs]
  have hfilter : (Fintype.piFinset (fun _ : Fin r => s)).filter
      (fun x => MvPolynomial.eval x p = 0) = Fintype.piFinset (fun _ : Fin r => s) := by
    apply Finset.filter_eq_self.2
    intro x hx
    exact hzero x (Fintype.mem_piFinset.mp hx)
  have h := MvPolynomial.schwartz_zippel_totalDegree hp s
  rw [hfilter] at h
  have hcard : (Fintype.piFinset (fun _ : Fin r => s)).card = s.card ^ r := by simp
  rw [hcard] at h
  rw [Nat.cast_pow, div_self (pow_ne_zero _ (Nat.cast_ne_zero.mpr hs))] at h
  have hz : (0 : ℚ≥0) < s.card := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
  have hc : (s.card : ℚ≥0) ≤ p.totalDegree := by
    simpa only [one_mul] using (le_div_iff₀ hz).1 h
  exact_mod_cast hc

/-- Integer form of a lower bound num / den on the fraction of prime weight.
Divisibility requires containment in the prime support of the budget. -/
def Covers (budget num den : ℕ) (t : Addition) : Prop :=
  t.rad ∣ budget ∧ budget ^ num ≤ t.rad ^ den

theorem joint_nat_rad_dvd {ι : Type*} [Fintype ι] {budget : ℕ} (hbudget : budget ≠ 0)
    (values : ι → ℕ) (hvalues : ∀ i, values i ≠ 0) (h : ∀ i, radical (values i) ∣ budget) :
    radical (∏ i, values i) ∣ budget := by
  apply (Nat.radical_dvd_iff hbudget).2
  intro p hp
  have hfactor := Nat.mem_primeFactors.mp hp
  obtain ⟨i, -, hi⟩ := (hfactor.1.prime.dvd_finsetProd_iff values).1 hfactor.2.1
  have hp_i : p ∈ (values i).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hfactor.1, hi, hvalues i⟩
  exact ((Nat.radical_dvd_iff hbudget).1 (h i)) hp_i

theorem joint_rad_dvd {r budget : ℕ} (hbudget : budget ≠ 0) (t : Fin r → Addition)
    (h : ∀ i, (t i).rad ∣ budget) :
    radical (∏ i, (t i).termsProduct) ∣ budget :=
  joint_nat_rad_dvd hbudget (fun i => (t i).termsProduct) (fun i => (t i).termsProduct_pos.ne') h

theorem covered_tuple_fails {r budget num den : ℕ}
    (hr : 0 < r) (hb : 0 < budget) (hd : 0 < den)
    (hmass : 16 * (3 * den) ≤ 15 * (num * r)) (t : Fin r → Addition)
    (ht : ∀ i, Covers budget num den (t i)) :
    radical (∏ i, (t i).termsProduct) ^ 16 < (∏ i, (t i).c) ^ 15 := by
  let height := ∏ i, (t i).c
  have hrow : ∀ i, budget ^ num < (t i).c ^ (3 * den) := by
    intro i
    have hsmall : (t i).rad < (t i).c ^ 3 := by
      have h := (t i).four_mul_rad_le
      have hp := (t i).rad_pos
      omega
    rw [pow_mul]
    exact (ht i).2.trans_lt (Nat.pow_lt_pow_left hsmall hd.ne')
  have hprod : budget ^ (num * r) < height ^ (3 * den) := by
    have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    have hh := Finset.prod_lt_prod_of_nonempty₀
      (s := Finset.univ) (f := fun _ : Fin r => budget ^ num)
      (g := fun i : Fin r => (t i).c ^ (3 * den))
      (fun _ _ => pow_pos hb _) (fun i _ => hrow i) Finset.univ_nonempty
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
      ← Finset.prod_pow, height] using hh
  have hs : (budget ^ 16) ^ (3 * den) < (height ^ 15) ^ (3 * den) := by
    calc
      (budget ^ 16) ^ (3 * den) ≤ (budget ^ (num * r)) ^ 15 := by
        rw [← pow_mul, ← pow_mul, mul_comm (num * r) 15]
        exact pow_le_pow_right' (Nat.one_le_iff_ne_zero.mpr hb.ne') hmass
      _ < (height ^ (3 * den)) ^ 15 := Nat.pow_lt_pow_left hprod (by decide)
      _ = (height ^ 15) ^ (3 * den) := by rw [← pow_mul, ← pow_mul, mul_comm (3 * den) 15]
  have hmain : budget ^ 16 < height ^ 15 := by
    by_contra! h
    exact hs.not_ge (pow_le_pow_left' h _)
  have hrad := Nat.le_of_dvd hb (joint_rad_dvd hb.ne' t (fun i => (ht i).1))
  exact (pow_le_pow_left' hrad 16).trans_lt hmain

/-- Equation-to-count reduction for every finite selection of additions. -/
theorem count_of_exceptionalEquation {r bound : ℕ}
    (h : ExceptionalEquation r bound) (s : Finset Addition)
    (hs : ∀ t : Fin r → Addition, (∀ i, t i ∈ s) →
      radical (∏ i, (t i).termsProduct) ^ 16 < (∏ i, (t i).c) ^ 15) :
    s.card < bound := by
  classical
  obtain ⟨p, hp, hpdeg, hvanish⟩ := h
  let is : Addition ↪ ℚ := ⟨Addition.ratio, Addition.ratio_injective⟩
  have hz : ∀ x : Fin r → ℚ, (∀ i, x i ∈ s.map is) → MvPolynomial.eval x p = 0 := by
    intro x hx
    have hex : ∀ i, ∃ z ∈ s, is z = x i := fun i => Finset.mem_map.mp (hx i)
    choose t ht he using hex
    have heval : (fun i => (t i).ratio) = x := funext he
    rw [← heval]
    exact hvanish t (hs t ht)
  simpa using (grid_card_le_totalDegree hp (s.map is) hz).trans_lt hpdeg

theorem count_partial_support {r bound budget num den : ℕ}
    (h : ExceptionalEquation r bound) (hr : 0 < r) (hb : 0 < budget) (hd : 0 < den)
    (hmass : 16 * (3 * den) ≤ 15 * (num * r)) (s : Finset Addition)
    (hs : ∀ t ∈ s, Covers budget num den t) :
    s.card < bound :=
  count_of_exceptionalEquation h s fun t ht =>
    covered_tuple_fails hr hb hd hmass t fun i => hs (t i) (ht i)

def tower : ℕ → ℕ → ℕ
  | 0, b => b
  | k + 1, b => 2 ^ tower k b

theorem tower_zero (b : ℕ) : tower 0 b = b := by rw [tower]

theorem tower_succ (k b : ℕ) : tower (k + 1) b = 2 ^ tower k b := by rw [tower]

attribute [irreducible] tower

theorem tower_one (b : ℕ) : tower 1 b = 2 ^ b := by rw [tower_succ, tower_zero]

theorem pow_lt_tower_succ {x k b : ℕ} (h : x < tower k b) :
    2 ^ x < tower (k + 1) b := by
  rw [tower_succ]
  exact Nat.pow_lt_pow_right (by decide) h

theorem four_fifths {budget : ℕ} (hb : 0 < budget)
    (h : ExceptionalEquation 4 (tower 6 407)) (s : Finset Addition)
    (hs : ∀ t ∈ s, Covers budget 4 5 t) :
    s.card < tower 6 407 :=
  count_partial_support h (by decide) hb (by decide) (by decide) s hs

theorem exact_radical {R : ℕ} (h : ExceptionalEquation 4 (tower 6 407))
    (s : Finset Addition) (hs : ∀ t ∈ s, t.rad = R) :
    s.card < tower 6 407 := by
  have hbound : 0 < tower 6 407 := by
    obtain ⟨p, _, hd, _⟩ := h
    exact (Nat.zero_le p.totalDegree).trans_lt hd
  rcases s.eq_empty_or_nonempty with rfl | ⟨t, ht⟩
  · simpa using hbound
  · have hb : 0 < R := (hs t ht) ▸ t.rad_pos
    apply four_fifths hb h s
    intro x hx
    rw [Covers, hs x hx]
    exact ⟨dvd_rfl, pow_le_pow_right' hb (by decide)⟩

/-- A uniform bound on finite selections bounds the whole set, including its
finiteness. -/
theorem encard_lt_of_finset_count {α : Type*} {S : Set α} {bound : ℕ}
    (h : ∀ s : Finset α, (↑s : Set α) ⊆ S → s.card < bound) :
    S.encard < bound := by
  classical
  by_contra! hn
  obtain ⟨t, ht, hcard⟩ := Set.exists_subset_encard_eq hn
  have hfin : t.Finite := Set.encard_ne_top_iff.mp (by rw [hcard]; simp)
  have hlt := h hfin.toFinset (by simpa using ht)
  rw [hfin.encard_eq_coe_toFinset_card, Nat.cast_inj] at hcard
  omega

theorem exact_radical_encard (R : ℕ) (h : ExceptionalEquation 4 (tower 6 407)) :
    {t : Addition | t.rad = R}.encard < tower 6 407 :=
  encard_lt_of_finset_count fun s hs => exact_radical h s fun _ ht => hs ht

theorem partial_support_encard {r bound budget num den : ℕ}
    (h : ExceptionalEquation r bound) (hr : 0 < r) (hb : 0 < budget) (hd : 0 < den)
    (hmass : 16 * (3 * den) ≤ 15 * (num * r)) :
    {t : Addition | Covers budget num den t}.encard < bound :=
  encard_lt_of_finset_count fun s hs => count_partial_support h hr hb hd hmass s
    fun _ ht => hs ht

end RadicalMultiplicity
