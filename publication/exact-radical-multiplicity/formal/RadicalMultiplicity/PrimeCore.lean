import RadicalMultiplicity.Counting

namespace RadicalMultiplicity

open scoped BigOperators
open UniqueFactorizationMonoid

set_option autoImplicit false

/-- An addition may omit primes from the budget and introduce new primes.
The inequality trades missing prime weight against extra prime weight. -/
def FitsPrimeBudget (budget : ℕ) (t : Addition) : Prop :=
  ∃ inside extra : ℕ, inside ∣ budget ∧ t.rad = inside * extra ∧
    budget ^ 4 * extra ^ 11 ≤ inside ^ 5

theorem primeBudget_tuple_fails {budget : ℕ} (hb : 0 < budget) (t : Fin 4 → Addition)
    (ht : ∀ i, FitsPrimeBudget budget (t i)) :
    radical (∏ i, (t i).termsProduct) ^ 16 < (∏ i, (t i).c) ^ 15 := by
  classical
  choose inside extra hinside hrad hweight using ht
  have hpos (i : Fin 4) : 0 < inside i * extra i := hrad i ▸ (t i).rad_pos
  have hextra (i : Fin 4) : 0 < extra i := by
    by_contra! h
    have hzero : extra i = 0 := Nat.eq_zero_of_le_zero h
    simpa [hzero] using hpos i
  let insideProduct := ∏ i : Fin 4, inside i
  let extraProduct := ∏ i : Fin 4, extra i
  have hep : 0 < extraProduct := Finset.prod_pos fun i _ => hextra i
  have hpower : budget ^ 16 * extraProduct ^ 11 ≤ insideProduct ^ 5 := by
    have h := Finset.prod_le_prod (fun (i : Fin 4) (_ : i ∈ Finset.univ) => hweight i)
    simpa only [Finset.prod_mul_distrib, ← Finset.prod_pow, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← pow_mul, insideProduct, extraProduct] using h
  have hbprod := Nat.mul_pos hb hep
  have hjoint : radical (∏ i, (t i).termsProduct) ≤ budget * extraProduct := by
    apply Nat.le_of_dvd hbprod
    apply joint_rad_dvd hbprod.ne' t
    intro i
    rw [hrad i]
    exact Nat.mul_dvd_mul (hinside i) (Finset.dvd_prod_of_mem extra (Finset.mem_univ i))
  have hrow (i : Fin 4) : inside i * extra i < (t i).c ^ 3 := by
    have h₁ := (t i).four_mul_rad_le
    have h₂ := hpos i
    rw [hrad i] at h₁
    omega
  have hheight : insideProduct * extraProduct < (∏ i, (t i).c) ^ 3 := by
    have h := Finset.prod_lt_prod_of_nonempty₀
      (s := Finset.univ) (f := fun i : Fin 4 => inside i * extra i)
      (g := fun i => (t i).c ^ 3) (fun i _ => hpos i)
      (fun i _ => hrow i) Finset.univ_nonempty
    simpa only [Finset.prod_mul_distrib, ← Finset.prod_pow, insideProduct, extraProduct] using h
  calc
    _ ≤ (budget * extraProduct) ^ 16 := pow_le_pow_left' hjoint _
    _ = (budget ^ 16 * extraProduct ^ 11) * extraProduct ^ 5 := by ring
    _ ≤ insideProduct ^ 5 * extraProduct ^ 5 := Nat.mul_le_mul_right _ hpower
    _ = (insideProduct * extraProduct) ^ 5 := (mul_pow ..).symm
    _ < ((∏ i, (t i).c) ^ 3) ^ 5 := Nat.pow_lt_pow_left hheight (by decide)
    _ = _ := by rw [← pow_mul]

theorem primeBudget_encard {budget bound : ℕ} (hb : 0 < budget)
    (h : ExceptionalEquation 4 bound) :
    {t : Addition | FitsPrimeBudget budget t}.encard < bound :=
  encard_lt_of_finset_count fun s hs => count_of_exceptionalEquation h s fun t ht =>
    primeBudget_tuple_fails hb t fun i => hs (ht i)

theorem primeCore_encard {core bound : ℕ} (hc : 0 < core) (h : ExceptionalEquation 4 bound) :
    {t : Addition | ∃ extra : ℕ, t.rad = core * extra ∧ extra ^ 11 ≤ core}.encard < bound := by
  refine (Set.encard_mono ?_).trans_lt (primeBudget_encard hc h)
  rintro t ⟨extra, hrad, hweight⟩
  exact ⟨core, extra, dvd_rfl, hrad, (Nat.mul_le_mul_left _ hweight).trans_eq (by ring)⟩

end RadicalMultiplicity
