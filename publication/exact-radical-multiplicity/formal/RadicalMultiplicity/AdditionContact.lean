import RadicalMultiplicity.ContactSaving
import RadicalMultiplicity.HelperPrimes

/-! The actual rounded contact patterns of a primitive positive addition. -/

namespace RadicalMultiplicity

open scoped BigOperators
open UniqueFactorizationMonoid

set_option autoImplicit false

/-- The marks in the order a, b, c. -/
def additionMark (t : Addition) (j : Fin 3) : ℕ :=
  if j = 0 then t.a else if j = 1 then t.b else t.c

/-- Give precedence to a and b. A prime can divide at most one mark. -/
def additionMarkedIndex (t : Addition) (p : ℕ) : Fin 3 :=
  if p ∣ t.a then 0 else if p ∣ t.b then 1 else 2

theorem addition_marked_factorization (t : Addition) {p : ℕ} (prime : p.Prime) :
    (additionMark t (additionMarkedIndex t p)).factorization p = t.termsProduct.factorization p := by
  have hab : t.a.Coprime t.b := by
    have h := t.coprime
    rw [← t.sum_ab, Nat.coprime_self_add_right] at h
    exact h
  have hbc : t.b.Coprime t.c := by
    rw [← t.sum_ab, Nat.coprime_add_self_right]
    exact hab.symm
  have not_both {m n : ℕ} (h : m.Coprime n) (hm : p ∣ m) : ¬ p ∣ n := by
    intro hn
    have hp := (h.of_dvd hm hn)
    have hh : p = 1 := by simpa [Nat.Coprime] using hp
    exact prime.ne_one hh
  have hprod : t.termsProduct.factorization p =
      t.a.factorization p + t.b.factorization p + t.c.factorization p := by
    rw [Addition.termsProduct, Nat.factorization_mul (Nat.mul_pos t.a_pos t.b_pos).ne' t.c_pos.ne',
      Nat.factorization_mul t.a_pos.ne' t.b_pos.ne']
    rfl
  rw [hprod]
  by_cases ha : p ∣ t.a
  · simp [additionMarkedIndex, additionMark, ha,
      Nat.factorization_eq_zero_of_not_dvd (not_both hab ha),
      Nat.factorization_eq_zero_of_not_dvd (not_both t.coprime ha)]
  · by_cases hb : p ∣ t.b
    · simp [additionMarkedIndex, additionMark, ha, hb,
        Nat.factorization_eq_zero_of_not_dvd ha,
        Nat.factorization_eq_zero_of_not_dvd (not_both hbc hb)]
    · simp [additionMarkedIndex, additionMark, ha, hb,
        Nat.factorization_eq_zero_of_not_dvd ha, Nat.factorization_eq_zero_of_not_dvd hb]

theorem additionMark_pos (t : Addition) (j : Fin 3) : 0 < additionMark t j := by
  fin_cases j <;> simp [additionMark, t.a_pos, t.b_pos, t.c_pos]

/-- Fixed contact pattern list. At least one pair must have positive
rounded order for the polynomial construction to select its pivot. -/
abbrev AdditionContactPattern :=
  {p : Fin 4 → Fin 3 × Fin 2000 // ∃ i, 0 < (p i).2.val}

instance : Nonempty AdditionContactPattern :=
  ⟨⟨fun _ => (0, 1), ⟨0, by decide⟩⟩⟩

theorem addition_contact_pattern_card :
    Fintype.card AdditionContactPattern ≤ (3 * 2000)^4 := by
  classical
  calc
    _ ≤ Fintype.card (Fin 4 → Fin 3 × Fin 2000) :=
      Fintype.card_le_of_injective
        (Subtype.val : AdditionContactPattern → (Fin 4 → Fin 3 × Fin 2000)) Subtype.val_injective
    _ = _ := by simp

def additionContactOrder (t : Fin 4 → Addition) (p : ℕ) (i : Fin 4) : ℕ :=
  (t i).termsProduct.factorization p

def additionContactPrimes (t : Fin 4 → Addition) : Finset ℕ :=
  (∏ i, (t i).termsProduct).primeFactors

theorem addition_contact_prime {t : Fin 4 → Addition} {p : ℕ}
    (hp : p ∈ additionContactPrimes t) : p.Prime :=
  Nat.prime_of_mem_primeFactors hp

theorem addition_contact_mass (t : Fin 4 → Addition) :
    (∑ p ∈ additionContactPrimes t, (∑ i, (additionContactOrder t p i : ℝ)) * Real.log p) =
      Real.log ((∏ i, (t i).termsProduct : ℕ) : ℝ) := by
  rw [Real.log_nat_eq_sum_factorization]
  change _ = ∑ p ∈ additionContactPrimes t,
    (((∏ i, (t i).termsProduct : ℕ).factorization p : ℕ) : ℝ) * Real.log p
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Nat.factorization_prod_apply (fun (i : Fin 4) _ => (t i).termsProduct_pos.ne'), Nat.cast_sum]
  rfl

theorem addition_contact_radical (t : Fin 4 → Addition) :
    (∑ p ∈ additionContactPrimes t, Real.log (p : ℝ)) =
      Real.log (radical (∏ i, (t i).termsProduct) : ℕ) := by
  rw [Nat.radical_eq_prod_primeFactors]
  exact (log_nat_product _ _ (fun _ hp => (addition_contact_prime (t := t) hp).pos)).symm

private theorem addition_rounded_positive {t : Fin 4 → Addition} {p : ℕ}
    (hp : p ∈ additionContactPrimes t) :
    ∃ i, 0 < additionContactOrder t p i / contactScale 1000 (additionContactOrder t p) := by
  let v := additionContactOrder t p
  have hv : 0 < ∑ i, v i := by
    change p ∈ (∏ i, (t i).termsProduct : ℕ).primeFactors at hp
    have hm : (∏ i, (t i).termsProduct : ℕ).factorization p ≠ 0 :=
      Finsupp.mem_support_iff.mp hp
    rw [Nat.factorization_prod_apply (fun (i : Fin 4) _ => (t i).termsProduct_pos.ne')] at hm
    exact Nat.pos_of_ne_zero hm
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty v
  have hpos : 0 < v i := by
    by_contra! h
    have hz : ∀ j, v j = 0 := fun j => by
      have hj := Finset.le_sup (f := v) (Finset.mem_univ j)
      omega
    simp [hz] at hv
  refine ⟨i, Nat.div_pos ?_ (contactScale_pos ..)⟩
  rw [contactScale, hi]
  exact max_le hpos (Nat.div_le_self ..)

/-- Assign a pattern to each active prime using its actual valuations. -/
def additionContactTag (t : Fin 4 → Addition) (p : ℕ) : AdditionContactPattern :=
  if hp : p ∈ additionContactPrimes t then
    ⟨fun i => (additionMarkedIndex (t i) p,
      ⟨_, roundedOrder_lt (by decide : 0 < 1000) (additionContactOrder t p) i⟩),
      addition_rounded_positive hp⟩
  else ⟨fun _ => (0, 1), ⟨0, by decide⟩⟩

def additionContactDivisor (t : Fin 4 → Addition) : AdditionContactPattern → ℕ :=
  contactGroup (additionContactPrimes t) (additionContactTag t)
    (fun p => contactScale 1000 (additionContactOrder t p))

theorem addition_contact_orders_budget {A Z : ℕ} (hAZ : A ≤ Z)
    (hN : Fintype.card AdditionContactPattern ≤ Z) (hZ : 8000 ≤ Z) :
    (∑ j : AdditionContactPattern, contactOrder A (1/1000) (∑ i, (j.val i).2.val)) ≤ Z^3 := by
  have hb (j : AdditionContactPattern) : (∑ i, (j.val i).2.val) ≤ 8000 := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4))) fun i _ =>
      (j.val i).2.isLt.le
    simpa using h
  calc
    _ ≤ ∑ _j : AdditionContactPattern, Z*Z :=
      Finset.sum_le_sum fun j _ =>
        (contactOrder_le (by norm_num)).trans (Nat.mul_le_mul hAZ ((hb j).trans hZ))
    _ = Fintype.card AdditionContactPattern*(Z*Z) := by simp
    _ ≤ Z^3 := by
      calc
        _ ≤ Z*(Z*Z) := Nat.mul_le_mul_right _ hN
        _ = _ := by ring

theorem addition_contact_product_log (t : Fin 4 → Addition) :
    Real.log ((∏ j, additionContactDivisor t j : ℕ) : ℝ) ≤
      Real.log ((∏ i, (t i).termsProduct : ℕ) : ℝ) := by
  classical
  have hprime (p : ℕ) (hp : p ∈ additionContactPrimes t) := addition_contact_prime hp
  have horders (p : ℕ) (hp : p ∈ additionContactPrimes t) (i : Fin 4) :
      ((additionContactTag t p).val i).2.val =
        additionContactOrder t p i / contactScale 1000 (additionContactOrder t p) := by
    simp [additionContactTag, hp]
  have round := (contactGroup_rounding hprime (by decide : 0 < 1000)
    (additionContactOrder t) (additionContactTag t) (fun j i => (j.val i).2.val) horders).1
  rw [addition_contact_mass] at round
  have hg (j : AdditionContactPattern) : 0 < additionContactDivisor t j := contactGroup_pos hprime _ _ j
  rw [log_nat_product _ _ (fun j _ => hg j)]
  apply le_trans _ round
  apply Finset.sum_le_sum
  intro j _
  have hd : 1 ≤ ∑ i, (j.val i).2.val := by
    obtain ⟨i, hi⟩ := j.property
    exact hi.trans_le (Finset.single_le_sum (f := fun i => (j.val i).2.val)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  have hl := Real.log_nonneg (show 1 ≤ (additionContactDivisor t j : ℝ) by exact_mod_cast hg j)
  exact le_mul_of_one_le_left hl (by exact_mod_cast hd)

/-- The helper-prime supply avoids every actual contact divisor of the
target, throughout the finite obstruction's logarithmic window. -/
theorem addition_contact_helper_primes (t : Fin 4 → Addition)
    {X : ℕ} (hX : 20000 ≤ X) {Hₒ : ℝ} (hHₒ : (2:ℝ)^(X^2) < Hₒ)
    (hheight : additionHeight t ≤ Hₒ) :
    ∃ S : Finset ℕ, Real.exp (900*(X:ℝ)) ≤ S.card ∧
      ((S.card+1 : ℕ) : ℝ) ≤ Real.exp (999*(X:ℝ)) ∧
      ∀ p ∈ S, p.Prime ∧ (∀ j, (additionContactDivisor t j).Coprime p) ∧
        Real.exp (-400*(X:ℝ))*Hₒ ≤ Real.log (p:ℝ) ∧
        Real.log (p:ℝ) ≤ Real.exp (-399*(X:ℝ))*Hₒ := by
  let G : ℕ := ∏ j, additionContactDivisor t j
  have hG : 0 < G := Finset.prod_pos fun j _ =>
    contactGroup_pos (fun _ hp => addition_contact_prime hp) _ _ j
  have hp (i : Fin 4) : (t i).termsProduct ≤ (t i).c^3 := by
    have h := (t i).sum_ab
    have h₁ : (t i).a ≤ (t i).c := by omega
    have h₂ : (t i).b ≤ (t i).c := by omega
    simpa only [Addition.termsProduct, pow_succ, pow_zero, one_mul] using
      Nat.mul_le_mul_right (t i).c (Nat.mul_le_mul h₁ h₂)
  have hmass : Real.log ((∏ i, (t i).termsProduct : ℕ) : ℝ) ≤ 3*additionHeight t := by
    rw [log_nat_product _ _ (fun i _ => (t i).termsProduct_pos), additionHeight, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hl := Real.log_le_log (Nat.cast_pos.mpr (t i).termsProduct_pos) (Nat.cast_le.mpr (hp i))
    simpa only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] using hl
  have hlogG : Real.log (G : ℝ) ≤ 4*Hₒ := by
    have h := (addition_contact_product_log t).trans hmass
    have hH₀ : 0 ≤ Hₒ := (by positivity : 0 ≤ (2:ℝ)^(X^2)).trans hHₒ.le
    change Real.log (G : ℝ) ≤ _ at h
    linarith only [h,hH₀,hheight]
  obtain ⟨S,hlo,hhi,hS⟩ := finiteHelper_primes_at_cutoff hX hG hHₒ hlogG
  refine ⟨S,hlo,hhi,?_⟩
  intro p hpS
  obtain ⟨hprime,hnot,hmin,hmax⟩ := hS p hpS
  exact ⟨hprime, coprime_each_of_not_dvd_product (additionContactDivisor t) hprime hnot, hmin, hmax⟩

/-- Every pattern divisor remains valid in every integer scaling of
the original primitive pair. -/
theorem addition_contact_dvd (t : Fin 4 → Addition) (q : Fin 4 → ℕ)
    (j : AdditionContactPattern) (i : Fin 4) :
    (additionContactDivisor t j : ℤ) ^ (j.val i).2.val ∣
      (q i : ℤ) * additionMark (t i) (j.val i).1 := by
  apply contactGroup_pow_dvd (fun _ hp => addition_contact_prime hp)
  intro p hp hj
  subst j
  have hd : (additionContactTag t p).val i =
      (additionMarkedIndex (t i) p, ⟨_, roundedOrder_lt (by decide : 0 < 1000)
        (additionContactOrder t p) i⟩) := by simp [additionContactTag, hp]
  rw [hd]
  apply dvd_mul_of_dvd_right _ (q i : ℤ)
  have hprime := addition_contact_prime hp
  let c := contactScale 1000 (additionContactOrder t p)
  let n := additionContactOrder t p i
  change (p : ℤ) ^ (c * (n/c)) ∣ (additionMark (t i) (additionMarkedIndex (t i) p) : ℤ)
  have hn : p ^ (c * (n/c)) ∣ additionMark (t i) (additionMarkedIndex (t i) p) :=
    (hprime.pow_dvd_iff_le_factorization
      (additionMark_pos (t i) (additionMarkedIndex (t i) p)).ne').mpr (by
      rw [addition_marked_factorization (t i) hprime]
      exact (mul_comm c (n/c)).le.trans (Nat.div_mul_le_self n c))
  exact_mod_cast hn

/-- The contact product of an actual scaled failure has precisely the
logarithmic saving needed at the cutoff. -/
theorem addition_contact_saving {A : ℕ} (hA : 1000 ≤ A) (t : Fin 4 → Addition)
    (q : Fin 4 → ℕ) (hq : ∀ i, 0 < q i) (hH : 0 < additionHeight t)
    (hscale : 4 * Real.log 2 + 2 * ∑ i, Real.log (q i) ≤ additionHeight t / 1000)
    (failure : radical (∏ i, (t i).termsProduct) ^ 16 < (∏ i, (t i).c) ^ 15) :
    let g := additionContactDivisor t
    let W := ∏ j, (g j) ^ contactOrder A (1/1000) (∑ i, (j.val i).2.val)
    let D₀ := Real.log (W : ℝ) / additionHeight t
    A ≤ D₀ ∧ D₀ ≤ 4*(A:ℝ) ∧
      (1+1/1000)*(A:ℝ)*(scaledAdditionHeight t q / additionHeight t) + (A:ℝ)/32 ≤ D₀ := by
  intro g W D₀
  classical
  have hprime (p : ℕ) (hp : p ∈ additionContactPrimes t) := addition_contact_prime hp
  have horders (p : ℕ) (hp : p ∈ additionContactPrimes t) (i : Fin 4) :
      ((additionContactTag t p).val i).2.val =
        additionContactOrder t p i / contactScale 1000 (additionContactOrder t p) := by
    simp [additionContactTag, hp]
  have round := contactGroup_rounding hprime (by decide : 0 < 1000)
    (additionContactOrder t) (additionContactTag t) (fun j i => (j.val i).2.val) horders
  dsimp only at round
  rw [addition_contact_mass, addition_contact_radical] at round
  have hg (j : AdditionContactPattern) : 0 < g j := contactGroup_pos hprime _ _ j
  have hfloor := contactOrder_log_budget g (fun j => ∑ i, (j.val i).2.val) hg
    (show 0 < A by omega) (by norm_num : (0:ℝ) ≤ 1/1000) round.1
  dsimp only at hfloor
  obtain ⟨hlower, hupper⟩ := hfloor
  obtain ⟨hWx, hWx', hmass, hmargin⟩ := scaledAddition_height_budget t q hq hscale
  refine four_contact_saving (by exact_mod_cast hA) hH hWx hWx' hmass hmargin
    (addition_log_radical_lt failure) ?_ hupper
  have hr := round.2
  norm_num only [Fintype.card_fin, Nat.cast_ofNat] at hr
  dsimp only [W, g, additionContactDivisor] at hlower ⊢
  linarith only [hr, hlower]

/-- The arithmetic saving requires only the actual high-cut hypotheses
for the four additions and the original bounded integer scales. -/
theorem addition_contact_saving_at_cutoff {A s Z : ℕ} (hZ : 1000 ≤ Z)
    (hA : 1000 ≤ A) (hAZ : A ≤ Z) (hsZ : s ≤ Z) (t : Fin 4 → Addition) :
    let B : ℕ := 2^(Z^6)
    let k : ℕ := 2^(2*B^4)
    let H : ℕ := 2^(2*(k^6*B)^2)
    let D := 16 * eliminationStep^[8*(s-1)] (9*A)
    2^(2*H) < (t 0).c →
    radical (∏ i, (t i).termsProduct) ^ 16 < (∏ i, (t i).c) ^ 15 →
    ∀ q : Fin 4 → Fin (D+1),
      let g := additionContactDivisor t
      let W := ∏ j, (g j) ^ contactOrder A (1/1000) (∑ i, (j.val i).2.val)
      let D₀ := Real.log (W : ℝ) / additionHeight t
      A ≤ D₀ ∧ D₀ ≤ 4*(A:ℝ) ∧
        (1+1/1000)*(A:ℝ)*(scaledAdditionHeight t (fun i => (q i).val+1) /
          additionHeight t) + (A:ℝ)/32 ≤ D₀ := by
  intro B k H D ht failure q
  obtain ⟨hH, hscale⟩ :=
    four_cutoff_scale_budget hZ (by omega : 0 < A) hAZ hsZ t ht q
  exact addition_contact_saving hA t (fun i => (q i).val+1) (fun _ => by omega) hH hscale failure

end RadicalMultiplicity
