import RadicalMultiplicity.SplitContact
import Mathlib.RingTheory.Radical.NatInt

/-! Maximal prime contacts and the fixed finite pattern list for split markings. -/

namespace RadicalMultiplicity

open scoped BigOperators

set_option autoImplicit false

/-- Primitive split marked forms with bounded coefficients. -/
structure SplitMarking (d M : ℕ) where
  u : Fin d → ℤ
  v : Fin d → ℤ
  u_bound : ∀ j, |u j| ≤ (M:ℤ)
  v_bound : ∀ j, |v j| ≤ (M:ℤ)
  primitive : ∀ j, IsCoprime (u j) (v j)
  distinct : ∀ j k, j ≠ k → u j*v k-u k*v j ≠ 0

/-- Primitive coordinates for an unmarked rational point. -/
structure SplitPoint {d M : ℕ} (B : SplitMarking d M) where
  a : ℤ
  c : ℤ
  primitive : IsCoprime a c
  unmarked : ∀ j, B.u j*a+B.v j*c ≠ 0

namespace SplitPoint

variable {r d M E : ℕ} {B : SplitMarking d M}

def value (x : SplitPoint B) (j : Fin d) : ℤ := B.u j*x.a+B.v j*x.c

theorem value_ne_zero (x : SplitPoint B) (j : Fin d) : x.value j ≠ 0 := x.unmarked j

def heightMax (x : SplitPoint B) : ℕ := max x.a.natAbs x.c.natAbs

noncomputable def height (x : SplitPoint B) : ℝ := Real.log x.heightMax

theorem heightMax_pos (x : SplitPoint B) : 0 < x.heightMax := by
  by_contra! hh
  have ha : x.a = 0 := Int.natAbs_eq_zero.mp ((le_max_left ..).trans hh |> Nat.eq_zero_of_le_zero)
  have hc : x.c = 0 := Int.natAbs_eq_zero.mp ((le_max_right ..).trans hh |> Nat.eq_zero_of_le_zero)
  obtain ⟨m,n,h⟩ := x.primitive
  simp [ha,hc] at h

def jointProduct (x : Fin r → SplitPoint B) : ℕ := ∏ i, ∏ j, ((x i).value j).natAbs

theorem jointProduct_pos (x : Fin r → SplitPoint B) : 0 < jointProduct x :=
  Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => Int.natAbs_pos.mpr ((x i).value_ne_zero j)

def primes (x : Fin r → SplitPoint B) : Finset ℕ := (jointProduct x).primeFactors

theorem prime {x : Fin r → SplitPoint B} {p : ℕ} (hp : p ∈ primes x) : p.Prime :=
  Nat.prime_of_mem_primeFactors hp

noncomputable def logRadical (x : Fin r → SplitPoint B) : ℝ :=
  ∑ p ∈ primes x, Real.log p

theorem logRadical_eq_log (x : Fin r → SplitPoint B) :
    logRadical x = Real.log (UniqueFactorizationMonoid.radical (jointProduct x) : ℕ) := by
  rw [Nat.radical_eq_prod_primeFactors]
  exact (log_nat_product _ _ (fun _ hp => (prime hp).pos)).symm

noncomputable def jointHeight (x : Fin r → SplitPoint B) : ℝ :=
  ∑ i, (x i).height

noncomputable def minimal [NeZero d] (x : SplitPoint B) : Fin d :=
  (Finset.exists_min_image Finset.univ (fun j : Fin d => (x.value j).natAbs)
    Finset.univ_nonempty).choose

theorem minimal_le [NeZero d] (x : SplitPoint B) (j : Fin d) :
    (x.value x.minimal).natAbs ≤ (x.value j).natAbs :=
  (Finset.exists_min_image Finset.univ (fun j : Fin d => (x.value j).natAbs)
    Finset.univ_nonempty).choose_spec.2 j (Finset.mem_univ _)

noncomputable def maximal [NeZero d] (x : SplitPoint B) (p : ℕ) : Fin d :=
  (Finset.exists_max_image Finset.univ (fun j : Fin d => (x.value j).natAbs.factorization p)
    Finset.univ_nonempty).choose

theorem maximal_le [NeZero d] (x : SplitPoint B) (p : ℕ) (j : Fin d) :
    (x.value j).natAbs.factorization p ≤ (x.value (x.maximal p)).natAbs.factorization p :=
  (Finset.exists_max_image Finset.univ (fun j : Fin d => (x.value j).natAbs.factorization p)
    Finset.univ_nonempty).choose_spec.2 j (Finset.mem_univ _)

noncomputable def order [NeZero d] (x : Fin r → SplitPoint B) (p : ℕ) (i : Fin r) : ℕ :=
  ((x i).value ((x i).maximal p)).natAbs.factorization p

noncomputable def contactMass [NeZero d] (x : Fin r → SplitPoint B) : ℝ :=
  ∑ p ∈ primes x, (∑ i, (order x p i : ℝ)) * Real.log p

theorem contactMass_nonneg [NeZero d] (x : Fin r → SplitPoint B) : 0 ≤ contactMass x := by
  unfold contactMass
  exact Finset.sum_nonneg fun p hp => mul_nonneg (by positivity)
    (Real.log_nonneg (Nat.one_le_cast.mpr (prime hp).pos))

theorem sum_factorization [NeZero d] (x : Fin r → SplitPoint B) (p : ℕ) :
    (jointProduct x).factorization p = ∑ i, ∑ j, ((x i).value j).natAbs.factorization p := by
  unfold jointProduct
  rw [Nat.factorization_prod_apply (fun i _ =>
    (Finset.prod_pos (fun j _ => Int.natAbs_pos.mpr ((x i).value_ne_zero j))).ne')]
  exact Finset.sum_congr rfl fun i _ => Nat.factorization_prod_apply
    (fun j _ => (Int.natAbs_pos.mpr ((x i).value_ne_zero j)).ne')

theorem rounded_positive [NeZero r] [NeZero d] {x : Fin r → SplitPoint B} {p : ℕ}
    (hp : p ∈ primes x) : ∃ i, 0 < order x p i / contactScale E (order x p) := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin r))
    Finset.univ_nonempty (order x p)
  have hpos : 0 < order x p i := by
    by_contra! h
    have hz (j : Fin r) : order x p j = 0 := by
      have hj := Finset.le_sup (f := order x p) (Finset.mem_univ j)
      omega
    have hz' (i : Fin r) (j : Fin d) : ((x i).value j).natAbs.factorization p = 0 :=
      Nat.eq_zero_of_le_zero ((maximal_le (x i) p j).trans (le_of_eq (hz i)))
    have hn : (jointProduct x).factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp
    simp [sum_factorization, hz'] at hn
  refine ⟨i, Nat.div_pos ?_ (contactScale_pos ..)⟩
  rw [contactScale,hi]
  exact max_le hpos (Nat.div_le_self ..)

end SplitPoint

abbrev SplitContactPattern (r d E : ℕ) :=
  {p : Fin r → Fin d × Fin (2*E) // ∃ i, 0 < (p i).2.val}

noncomputable def splitDefaultPattern {r d E : ℕ} [NeZero r] [NeZero d] (hE : 0 < E) :
    SplitContactPattern r d E :=
  ⟨fun _ => (⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩, ⟨1, by omega⟩),
    ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne r)⟩, Nat.zero_lt_one⟩⟩

theorem splitContactPattern_card (r d E : ℕ) :
    Fintype.card (SplitContactPattern r d E) ≤ (d*(2*E+1))^r := by
  classical
  calc
    _ ≤ Fintype.card (Fin r → Fin d × Fin (2*E)) :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    _ = (d*(2*E))^r := by simp
    _ ≤ _ := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.le_succ _)) _

namespace SplitPoint

variable {r d M E : ℕ} {B : SplitMarking d M} [NeZero r] [NeZero d]

noncomputable def contactTag (hE : 0 < E) (x : Fin r → SplitPoint B) (p : ℕ) :
    SplitContactPattern r d E :=
  if hp : p ∈ primes x then
    ⟨fun i => ((x i).maximal p, ⟨_,roundedOrder_lt hE (order x p) i⟩), rounded_positive hp⟩
  else splitDefaultPattern hE

noncomputable def contactDivisor (hE : 0 < E) (x : Fin r → SplitPoint B) :
    SplitContactPattern r d E → ℕ :=
  contactGroup (primes x) (contactTag hE x) (fun p => contactScale E (order x p))

theorem contactDivisor_pos (hE : 0 < E) (x : Fin r → SplitPoint B) (j : SplitContactPattern r d E) :
    0 < contactDivisor hE x j :=
  contactGroup_pos (fun _ hp => prime hp) ..

theorem contactDivisor_coprime (hE : 0 < E) (x : Fin r → SplitPoint B) :
    Pairwise (fun j k => (contactDivisor hE x j).Coprime (contactDivisor hE x k)) :=
  fun _ _ h => contactGroup_coprime (fun _ hp => prime hp) _ _ h

theorem contactDivisor_dvd (hE : 0 < E) (x : Fin r → SplitPoint B)
    (j : SplitContactPattern r d E) (i : Fin r) :
    (contactDivisor hE x j : ℤ)^(j.val i).2.val ∣ (x i).value (j.val i).1 := by
  apply contactGroup_pow_dvd (fun _ hp => prime hp)
  intro p hp htag
  subst j
  rw [contactTag, dite_eq_left hp]
  apply Int.natAbs_dvd_natAbs.mp
  simp only [Int.natAbs_pow,Int.natAbs_natCast]
  apply ((prime hp).pow_dvd_iff_le_factorization ((x i).value_ne_zero _ |> Int.natAbs_pos.mpr).ne').mpr
  change contactScale E (order x p)*(order x p i/contactScale E (order x p)) ≤ order x p i
  rw [Nat.mul_comm]
  exact Nat.div_mul_le_self ..

theorem contactDivisor_mass (hE : 0 < E) (x : Fin r → SplitPoint B) :
    let e (j : SplitContactPattern r d E) (i : Fin r) := (j.val i).2.val
    let g := contactDivisor hE x
    (∑ j, ((∑ i, e j i : ℕ):ℝ) * Real.log (g j)) ≤ contactMass x ∧
    contactMass x - logRadical x - ((r:ℝ)+1)*contactMass x/E ≤
      ∑ j, (((∑ i, e j i : ℕ):ℝ)-1) * Real.log (g j) := by
  simpa only [Fintype.card_fin,contactMass,logRadical,contactDivisor] using
    (contactGroup_rounding (S := primes x) (fun _ hp => prime hp) hE (order x)
      (contactTag hE x) (fun j i => (j.val i).2.val) (fun p hp i => by simp [contactTag, hp]))

#print axioms contactDivisor_dvd
#print axioms contactDivisor_mass

end SplitPoint

end RadicalMultiplicity
