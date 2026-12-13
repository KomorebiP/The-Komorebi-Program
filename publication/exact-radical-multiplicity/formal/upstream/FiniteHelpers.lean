import OAI.NumberTheory.EffectiveVojta.Obstruction.SimulationPrimes
import RadicalMultiplicity.FiniteWittScales
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.ZMod.Units
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.PrincipalIdealDomain

/-! Finite simulation primes and bounded simultaneous lifts of the
helper divisors and coordinates. -/

namespace RadicalMultiplicity

open scoped BigOperators

/-- Choose the manuscript's finite set of simulation primes at the
given height, avoiding the factors of the fixed exceptional integer. -/
theorem finiteHelper_primes {X : ℕ} (hX : 20000 ≤ X) {H A : ℝ}
    (hH : (2 : ℝ) ^ (X^2) < H) (hA : A ≤ (X : ℝ) * H)
    {e : ℤ} (he : e ≠ 0) (heA : |(e : ℝ)| ≤ Real.exp A) :
    let N := ⌈Real.exp (901 * (X : ℝ))⌉₊
    Real.exp (900 * (X : ℝ)) ≤ (N : ℝ) ∧ (N : ℝ) + 1 ≤ Real.exp (999 * (X : ℝ)) ∧
    ∃ p : Fin N → ℕ, Function.Injective p ∧ ∀ i, (p i).Prime ∧
      ¬ (p i : ℤ) ∣ e ∧ (Real.exp (-400 * (X : ℝ)) * H ≤ Real.log (p i)) ∧
        Real.log (p i) ≤ Real.exp (-399 * (X : ℝ)) * H := by
  intro N
  let x : ℝ := X
  let L := Real.exp (-400 * x) * H
  have hx : 20000 ≤ x := by dsimp [x]; exact_mod_cast hX
  have hH' := finiteWitt_height_room hX hH
  have hH₀ := (Real.exp_pos _).trans hH'
  have hL : Real.exp (9600 * x) ≤ L := calc
    _ = Real.exp (-400 * x) * Real.exp (10000 * x) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ L := mul_le_mul_of_nonneg_left hH'.le (Real.exp_nonneg _)
  have hL' : 100 * x ≤ L := (show 100*x ≤ Real.exp (9600*x) by
    linarith only [Real.add_one_le_exp (9600*x), hx]).trans hL
  have hL₀ : 10 ≤ L := by linarith only [hL', hx]
  have hLpos : 0 < L := by linarith only [hL₀]
  have hn (c : ℝ) (hc : 902 ≤ c) : Real.exp (901*x) + 2 ≤ Real.exp (c*x) := by
    have hep : 1 ≤ Real.exp (901*x) := Real.one_le_exp (by positivity : 0 ≤ (901 : ℝ) * (X : ℝ))
    have hthree : 3 ≤ Real.exp ((c-901)*x) := by
      have hh := mul_le_mul_of_nonneg_right (show 1 ≤ c-901 by linarith only [hc]) (show 0 ≤ x by linarith)
      linarith only [hh, hx, Real.add_one_le_exp ((c-901)*x)]
    calc
      _ ≤ 3 * Real.exp (901*x) := by linarith only [hep]
      _ ≤ Real.exp ((c-901)*x) * Real.exp (901*x) := mul_le_mul_of_nonneg_right hthree (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hN : (N : ℝ) ≤ Real.exp (901 * x) + 1 := (Nat.ceil_lt_add_one (Real.exp_nonneg _)).le
  have hNL : (N : ℝ) ≤ L := (show (N : ℝ) ≤ Real.exp (9600*x) by
    linarith only [hN, hn 9600 (by norm_num)]).trans hL
  have hLSq : H ≤ L^2 := by
    have hexp : Real.exp (800 * x) ≤ H := (Real.exp_le_exp.mpr (by linarith only [hx])).trans hH'.le
    have hscale : 1 ≤ Real.exp (-800 * x) * H := by
      have q := mul_le_mul_of_nonneg_left hexp (Real.exp_nonneg (-800*x))
      rw [← Real.exp_add, show -800*x + 800*x = 0 by ring, Real.exp_zero] at q
      exact q
    calc
      H ≤ (Real.exp (-800*x) * H) * H := le_mul_of_one_le_left hH₀.le hscale
      _ = L^2 := by dsimp [L]; rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add,
        show -400*x + -400*x = -800*x by ring, pow_two]; ring
  have hroom : (N : ℝ) + 2*A ≤ Real.exp L := by
    have hxL : 2*x ≤ L/50 := by linarith only [hL']
    have hA' := hA.trans (mul_le_mul_of_nonneg_left hLSq (show 0 ≤ x by linarith))
    have hsq : 50 ≤ L^2 := by nlinarith only [hL₀, sq_nonneg (L-10)]
    have hz := mul_le_mul_of_nonneg_right hxL (sq_nonneg L)
    have hz' := mul_le_mul_of_nonneg_right hsq hLpos.le
    have hp := Real.pow_div_factorial_le_exp L hLpos.le 3
    norm_num [Nat.factorial] at hp
    nlinarith only [hp, hNL, hA', hz, hz', pow_nonneg hLpos.le 3]
  obtain ⟨p, inj, hp⟩ := OAI.NumberTheory.EffectiveVojta.Obstruction.Probe.helper_primes hL₀ he heA hroom
  refine ⟨(Real.exp_le_exp.mpr (by linarith only [hx])).trans (Nat.le_ceil _),
    by linarith only [hN, hn 999 (by norm_num)], p, inj, ?_⟩
  intro i
  obtain ⟨pr, no, hlo, hhi⟩ := hp i
  refine ⟨pr, no, hlo, hhi.trans ?_⟩
  have hs : 6 ≤ Real.exp x := by linarith only [hx, Real.add_one_le_exp x]
  calc
    6 * L ≤ Real.exp x * L := mul_le_mul_of_nonneg_right hs hLpos.le
    _ = _ := by dsimp [L]; rw [← mul_assoc, ← Real.exp_add, show x + -400*x = -399*x by ring]

/-- Lift the divisors modulo a positive precision modulus. Each new
divisor is (1) modulo the product of its predecessors. -/
theorem finiteHelper_divisor_lifts {M : ℕ} (hM : 1 < M) {n : ℕ} (g : Fin n → ℕ)
    (hg : ∀ i, (g i).Coprime M) :
    ∃ v : Fin n → ℕ, (∀ i, 0 < v i ∧ (v i).Coprime M ∧ v i ≡ g i [MOD M]) ∧
      Pairwise (fun i j => (v i).Coprime (v j)) ∧ ∏ i, v i ≤ M^(2^n-1) := by
  classical
  induction n with
  | zero =>
    exact ⟨g, fun i => i.elim0, fun i => i.elim0, by simp⟩
  | succ n ih =>
    obtain ⟨v, hv, pair, size⟩ := ih (g ∘ Fin.succ) (fun i => hg i.succ)
    let D := ∏ i, v i
    have hD : 0 < D := Finset.prod_pos fun i _ => (hv i).1
    have cop : M.Coprime D := Nat.coprime_fintype_prod_right_iff.mpr fun i => (hv i).2.1.symm
    let u := (Nat.chineseRemainder cop (g 0) 1 : ℕ)
    have hu : u ≡ g 0 [MOD M] := (Nat.chineseRemainder cop (g 0) 1).property.1
    have hU : u.Coprime M := hu.gcd_eq.trans (hg 0)
    have hUD : u.Coprime D := (Nat.chineseRemainder cop (g 0) 1).property.2.gcd_eq.trans (Nat.gcd_one_left _)
    have hpos : 0 < u := by
      by_contra! z
      rw [Nat.eq_zero_of_le_zero z, Nat.coprime_zero_left] at hU
      omega
    have huSize : u < M * D := Nat.chineseRemainder_lt_mul cop (g 0) 1 (by omega) hD.ne'
    refine ⟨Fin.cons u v, Fin.cases ⟨hpos, hU, hu⟩ (fun i => hv i), ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun i' => ?_) i
      · intro j
        refine Fin.cases (fun hne => (hne rfl).elim) (fun j' _ => ?_) j
        exact hUD.of_dvd_right (Finset.dvd_prod_of_mem v (Finset.mem_univ j'))
      · intro j
        refine Fin.cases (fun _ => ?_) (fun j' hne => ?_) j
        · exact (hUD.of_dvd_right (Finset.dvd_prod_of_mem v (Finset.mem_univ i'))).symm
        · exact pair (fun h => hne (congrArg Fin.succ h))
    · rw [Fin.prod_univ_succ, Fin.cons_zero, pow_succ (2 : ℕ)]
      simp only [Fin.cons_succ]
      have hp : 1 ≤ (2 : ℕ)^n := Nat.one_le_pow _ _ (by decide)
      have heq : 2^n*2-1 = 1 + (2^n-1) + (2^n-1) := by omega
      rw [heq, pow_add, pow_add, pow_one]
      exact (Nat.mul_le_mul_right D huSize.le).trans
        (Nat.mul_le_mul (Nat.mul_le_mul_left M size) size)

/-- A small integer representative of a coordinate with a prescribed
divisibility. This is used with the power of the product of all lifted
divisors. -/
theorem finiteHelper_coordinate {M D : ℕ} (hM : 0 < M) (hD : 0 < D)
    (cop : M.Coprime D) (x : ℤ) :
    ∃ y : ℤ, 0 ≤ y ∧ y < (M : ℤ)*D ∧ (D : ℤ) ∣ y ∧ (M : ℤ) ∣ y - x := by
  let a := (x % (M : ℤ)).toNat
  let t := Nat.chineseRemainder cop a 0
  have ha : (a : ℤ) = x % (M : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hM.ne'))
  have ht : (t : ℕ) < M * D := Nat.chineseRemainder_lt_mul cop a 0 hM.ne' hD.ne'
  refine ⟨t.val, by positivity, by exact_mod_cast ht, ?_, ?_⟩
  · exact_mod_cast Nat.modEq_zero_iff_dvd.mp t.property.2
  · have hu : (t.val : ℤ) ≡ (a : ℤ) [ZMOD (M : ℤ)] := by exact_mod_cast t.property.1
    apply Int.modEq_iff_dvd.mp
    rw [ha] at hu
    exact ((Int.mod_modEq _ _).symm.trans hu.symm)

/-- Coordinates on the three-marked affine chart are evaluated by
integer linear forms. -/
def finiteHelperLinear {J : Type} [Fintype J] (c x : J → ℤ) : ℤ :=
  ∑ j, c j * x j

/-- Once the new divisors have been chosen, construct helper coordinates
and integral quotients with the prescribed residues. -/
theorem finiteHelper_quotients {I A J : Type} [Fintype A] [Fintype J]
    {M E : ℕ} (hM : 0 < M)
    (g v : A → ℕ) (a : I → A) (hv : ∀ i, 0 < v i) (cop : ∀ i, (v i).Coprime M)
    (same : ∀ i, v i ≡ g i [MOD M]) (e : I → ℕ) (he : ∀ i, e i ≤ E)
    (x : J → ℤ) (q : I → ℤ) (c : I → J → ℤ)
    (target : ∀ i, (g (a i) : ℤ)^e i * q i = finiteHelperLinear (c i) x) :
    let D := (∏ i, v i)^E
    ∃ (x' : J → ℤ) (q' : I → ℤ),
      (∀ j, 0 ≤ x' j ∧ x' j < (M:ℤ)*D ∧ (M:ℤ) ∣ x' j - x j) ∧
      ∀ i, (v (a i) : ℤ)^e i * q' i = finiteHelperLinear (c i) x' ∧ (M:ℤ) ∣ q' i - q i := by
  classical
  intro D
  have hD : 0 < D := pow_pos (Finset.prod_pos fun i _ => hv i) _
  have hcop : M.Coprime D :=
    (Nat.coprime_fintype_prod_right_iff.mpr fun i => (cop i).symm).pow_right _
  choose x' hx₀ hx₁ hxD hxM using fun j => finiteHelper_coordinate hM hD hcop (x j)
  have hdiv (i : I) : ((v (a i) : ℤ)^e i) ∣ finiteHelperLinear (c i) x' := by
    have hvi : v (a i) ^ e i ∣ D :=
      (pow_dvd_pow _ (he i)).trans (pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem v (Finset.mem_univ (a i))) _)
    have hvD : ((v (a i) : ℤ)^e i) ∣ (D : ℤ) := by exact_mod_cast hvi
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (hvD.trans (hxD j)) _
  choose q' hq' using hdiv
  refine ⟨x', q', fun j => ⟨hx₀ j,hx₁ j,hxM j⟩, fun i => ⟨(hq' i).symm, ?_⟩⟩
  have hc : ((v (a i) : ℤ) : ZMod M) = ((g (a i) : ℤ) : ZMod M) := by
    simpa only [Int.cast_natCast] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr (same (a i))
  have hx (j : J) : (x j : ZMod M) = (x' j : ZMod M) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr (hxM j)
  have hsum : (finiteHelperLinear (c i) x : ZMod M) = (finiteHelperLinear (c i) x' : ZMod M) := by
    simp only [finiteHelperLinear, Int.cast_sum, Int.cast_mul, hx]
  have isUnit : IsUnit (((v (a i) : ℤ) : ZMod M)^e i) :=
    ((ZMod.coe_int_isUnit_iff_isCoprime _ _).mpr (cop (a i)).symm.isCoprime).pow _
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp
  apply isUnit.mul_left_cancel
  calc
    _ = (finiteHelperLinear (c i) x : ZMod M) := by
      simpa only [Int.cast_mul, Int.cast_pow, hc] using
        congrArg (fun z : ℤ => (z : ZMod M)) (target i)
    _ = (finiteHelperLinear (c i) x' : ZMod M) := hsum
    _ = _ := by rw [hq' i, Int.cast_mul, Int.cast_pow]

/-- Correct residue representatives of the Bézout coefficients.
Multiplying the correction vector by the current error preserves every
residue while forcing the exact integer identity. -/
theorem finiteHelper_bezout_correction {I : Type} [Fintype I]
    {M : ℕ} (hM : 0 < M) (old new h u : I → ℤ)
    (old_id : (∑ i, h i * old i) = 1)
    (new_residue : ∀ i, (M:ℤ) ∣ new i - old i)
    (unit_id : (∑ i, u i * new i) = 1) :
    ∃ v : I → ℤ, (∑ i, v i * new i) = 1 ∧
      (∀ i, (M:ℤ) ∣ v i - h i) ∧
      ∀ C D : ℤ, 0 ≤ C → 0 ≤ D → (∀ i, |new i| ≤ C) →
        (∀ i, |u i| ≤ D) → ∀ i, |v i| ≤ M + (1 + Fintype.card I * (M*C))*D := by
  let r (i : I) := h i % (M:ℤ)
  let err := 1 - ∑ i, r i * new i
  have hnew (i : I) : (old i : ZMod M) = (new i : ZMod M) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr (new_residue i)
  have hr (i : I) : (r i : ZMod M) = (h i : ZMod M) := ZMod.intCast_mod _ _
  have herr : (M:ℤ) ∣ err := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp only [err, Int.cast_sub, Int.cast_one, Int.cast_sum, Int.cast_mul, hr, ← hnew]
    have hh := congrArg (fun z : ℤ => (z : ZMod M)) old_id
    push_cast at hh
    rw [hh, sub_self]
  refine ⟨fun i => r i + err * u i, ?_, ?_, ?_⟩
  · simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, unit_id, mul_one, err]
    ring
  · intro i
    rw [add_sub_right_comm]
    exact dvd_add Int.dvd_emod_sub_self (dvd_mul_of_dvd_left herr _)
  · intro C D hC hD hnewC huD i
    have hM' : (0:ℤ) < M := by exact_mod_cast hM
    have hrM (j : I) : |r j| ≤ M := by
      rw [abs_of_nonneg (Int.emod_nonneg _ hM'.ne')]
      exact (Int.emod_lt_of_pos _ hM').le
    have hsum : |∑ j, r j * new j| ≤ Fintype.card I * ((M:ℤ)*C) := calc
      _ ≤ ∑ j, |r j * new j| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ _j : I, (M:ℤ)*C := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul (hrM j) (hnewC j) (abs_nonneg _) (by positivity)
      _ = _ := by simp
    have herrC : |err| ≤ 1 + Fintype.card I * ((M:ℤ)*C) := by
      dsimp [err]
      exact (abs_sub _ _).trans (by rw [abs_one]; exact add_le_add_right hsum 1)
    refine (abs_add_le ..).trans ?_
    rw [abs_mul]
    exact add_le_add (hrM i) (mul_le_mul herrC (huD i) (abs_nonneg _) (by positivity))

/-- Reduce a Bézout vector modulo one positive coefficient and correct
that coordinate alone. This gives a uniformly bounded Bézout vector. -/
theorem finiteHelper_small_bezout {I : Type} [Fintype I] [Nonempty I]
    (C u : I → ℤ) {A : ℤ} (hC : ∀ i, 0 < C i ∧ C i ≤ A)
    (unit_id : (∑ i, u i*C i) = 1) :
    ∃ v : I → ℤ, (∑ i, v i*C i) = 1 ∧
      ∀ i, |v i| ≤ A + 1 + Fintype.card I * (A*A) := by
  classical
  let i₀ : I := Classical.ofNonempty
  let r (i : I) := u i % C i₀
  let err := 1 - ∑ i, r i*C i
  have herr : C i₀ ∣ err := by
    have hr (j : I) : C i₀ ∣ u j - r j := by
      rw [← dvd_neg, neg_sub]
      exact Int.dvd_emod_sub_self
    have hs := Finset.dvd_sum (s := Finset.univ)
      (fun j _ => dvd_mul_of_dvd_left (hr j) (C j))
    simpa only [sub_mul, Finset.sum_sub_distrib, unit_id, err] using hs
  obtain ⟨q, hq⟩ := herr
  have hA : 0 < A := (hC i₀).1.trans_le (hC i₀).2
  have hrA (j : I) : |r j| ≤ A := by
    rw [abs_of_nonneg (Int.emod_nonneg _ (hC i₀).1.ne')]
    exact ((Int.emod_lt_of_pos _ (hC i₀).1).le).trans (hC i₀).2
  have hsum : |∑ j, r j*C j| ≤ Fintype.card I*(A*A) := calc
    _ ≤ ∑ j, |r j*C j| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _j : I, A*A := Finset.sum_le_sum fun j _ => by
      rw [abs_mul, abs_of_pos (hC j).1]
      exact mul_le_mul (hrA j) (hC j).2 (hC j).1.le hA.le
    _ = _ := by simp
  have hqA : |q| ≤ 1 + Fintype.card I*(A*A) := calc
    _ ≤ |C i₀| * |q| := le_mul_of_one_le_left (abs_nonneg _) (by
      rw [abs_of_pos (hC i₀).1]; have := (hC i₀).1; omega)
    _ = |err| := by rw [← abs_mul, ← hq]
    _ ≤ _ := (abs_sub _ _).trans (by rw [abs_one]; exact add_le_add_right hsum 1)
  refine ⟨fun i => r i + if i = i₀ then q else 0, ?_, fun i => ?_⟩
  · simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rw [mul_comm q, ← hq]
    dsimp [err]
    ring
  · refine (abs_add_le ..).trans ?_
    rw [add_assoc]
    apply add_le_add (hrA i)
    split
    · exact hqA
    · simpa only [abs_zero] using (abs_nonneg q).trans hqA

/-- Recover an integer by setting its units digit after lifting the
base and higher digits. The units digit has the original residue. -/
theorem finiteHelper_units_digit {I : Type} [Fintype I] {M : ℕ}
    (v v' base base' unit : ℤ) (digit digit' : I → ℤ) (k : I → ℕ)
    (hval : v = unit + ∑ i, digit i * base ^ k i)
    (hv : (M:ℤ) ∣ v' - v) (hb : (M:ℤ) ∣ base' - base)
    (hd : ∀ i, (M:ℤ) ∣ digit' i - digit i) :
    ∃ unit' : ℤ, v' = unit' + ∑ i, digit' i * base' ^ k i ∧ (M:ℤ) ∣ unit' - unit := by
  refine ⟨v' - ∑ i, digit' i * base'^k i, by ring, ?_⟩
  apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp
  have hv' := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr hv
  have hb' := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr hb
  have hd' (i : I) := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr (hd i)
  simp only [Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_pow, ← hv', ← hd', ← hb']
  rw [hval]
  simp only [Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_pow, add_sub_cancel_right]

/-- Encode a family of lifted integers using one lifted base. Higher
digits are least representatives and the units digits satisfy the
exact evaluation equations. -/
theorem finiteHelper_digit_label {I : Type} {J : I → Type} [∀ i, Fintype (J i)]
    {M F : ℕ} (hM : 0 < M)
    (base : ℤ) (v v' unit : I → ℤ) (digit : ∀ i, J i → ℤ) (order : ∀ i, J i → ℕ)
    (order_bound : ∀ i j, order i j ≤ F)
    (eval : ∀ i, v i = unit i + ∑ j, digit i j * base ^ order i j)
    (res : ∀ i, (M:ℤ) ∣ v' i - v i) :
    ∃ (base' : ℤ) (unit' : I → ℤ) (digit' : ∀ i, J i → ℤ),
      0 ≤ base' ∧ base' < M ∧ (M:ℤ) ∣ base' - base ∧
      (∀ i j, 0 ≤ digit' i j ∧ digit' i j < M ∧ (M:ℤ) ∣ digit' i j - digit i j) ∧
      ∀ i, v' i = unit' i + ∑ j, digit' i j * base' ^ order i j ∧
        (M:ℤ) ∣ unit' i - unit i ∧
        |unit' i| ≤ |v' i| + (Fintype.card (J i):ℤ)*((M:ℤ)*(M:ℤ)^F) := by
  let base' := base % (M:ℤ)
  let digit' (i : I) (j : J i) := digit i j % (M:ℤ)
  have hM' : (0:ℤ) < M := by exact_mod_cast hM
  have reduced (x : ℤ) : 0 ≤ x % (M:ℤ) ∧ x % (M:ℤ) < M ∧ (M:ℤ) ∣ x % (M:ℤ) - x :=
    ⟨Int.emod_nonneg _ hM'.ne', Int.emod_lt_of_pos _ hM', Int.dvd_emod_sub_self⟩
  choose unit' e' ures using fun i =>
    finiteHelper_units_digit (v i) (v' i) base base' (unit i) (digit i) (digit' i)
      (order i) (eval i) (res i) (reduced base).2.2 (fun j => (reduced (digit i j)).2.2)
  refine ⟨base', unit', digit', (reduced base).1, (reduced base).2.1, (reduced base).2.2,
    fun i j => reduced (digit i j), fun i => ⟨e' i,ures i,?_⟩⟩
  have hbase := reduced base
  have hterm (j : J i) : 0 ≤ digit' i j * base' ^ order i j ∧
      digit' i j * base' ^ order i j ≤ (M:ℤ)*(M:ℤ)^F := by
    refine ⟨mul_nonneg (reduced (digit i j)).1 (pow_nonneg hbase.1 _), ?_⟩
    exact mul_le_mul (reduced (digit i j)).2.1.le
      ((pow_le_pow_left₀ hbase.1 hbase.2.1.le _).trans
        (pow_le_pow_right₀ (by omega) (order_bound i j))) (pow_nonneg hbase.1 _) hM'.le
  have hs : |∑ j, digit' i j * base' ^ order i j| ≤ Fintype.card (J i) * ((M:ℤ)*(M:ℤ)^F) := by
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => (hterm j).1)]
    exact (Finset.sum_le_sum (fun j _ => (hterm j).2)).trans_eq (by simp)
  have he : unit' i = v' i - ∑ j, digit' i j * base' ^ order i j := by linarith only [e' i]
  rw [he]
  exact (abs_sub ..).trans (add_le_add_right hs _)

/-- The complementary products of a pairwise coprime family generate
the unit ideal over the integers. -/
theorem finiteHelper_complement_bezout {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    (a : I → ℕ) (pair : Pairwise fun i j => (a i).Coprime (a j)) :
    ∃ u : I → ℤ, (∑ i, u i * (∏ j ∈ Finset.univ.erase i, (a j : ℤ))) = 1 := by
  let C (i : I) := ∏ j ∈ Finset.univ.erase i, (a j : ℤ)
  let z := Finset.univ.gcd C
  have hz : z.natAbs = 1 := by
    by_contra hn
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hn
    have divides (i : I) : p ∣ ∏ j ∈ Finset.univ.erase i, a j := by
      have hh : z ∣ C i := Finset.gcd_dvd (Finset.mem_univ i)
      have hd := hpd.trans (Int.natAbs_dvd_natAbs.mpr hh)
      have hc : C i = ((∏ j ∈ Finset.univ.erase i, a j : ℕ) : ℤ) := by
        simp only [C, Nat.cast_prod]
      rwa [hc, Int.natAbs_natCast] at hd
    obtain ⟨i, _, hi⟩ := (Nat.prime_iff.mp hp).dvd_finsetProd_iff a |>.mp
      (divides (Classical.ofNonempty : I))
    obtain ⟨j, hj, hjp⟩ := (Nat.prime_iff.mp hp).dvd_finsetProd_iff a |>.mp (divides i)
    have hh : p.Coprime p := (pair (Finset.ne_of_mem_erase hj).symm).of_dvd hi hjp
    exact hp.ne_one (by simpa only [Nat.Coprime, Nat.gcd_self] using hh)
  obtain ⟨t, ht⟩ := Finset.gcd_eq_sum_mul Finset.univ C
  have hzz : z*z = 1 := by
    have hz' : z = 1 ∨ z = -1 := by omega
    rcases hz' with h | h <;> rw [h] <;> decide
  refine ⟨fun i => z * t i, ?_⟩
  change (∑ i, (z*t i)*C i) = 1
  simp only [mul_assoc, mul_comm (t _) (C _), ← Finset.mul_sum]
  rw [← ht]
  exact hzz

/-- Construct the divisors, coordinates, all the quotients, and the
corrected Bézout vector at a helper. Each coordinate retains its
prescribed residue and each integer defining equation holds. -/
theorem finiteHelper_integer_label {I J : Type} [Fintype J] {N M E : ℕ}
    [NeZero N] (hM : 1 < M) (g : Fin N → ℕ) (cop : ∀ i, (g i).Coprime M)
    (a : I → Fin N) (e : I → ℕ) (b : Fin N → ℕ) (he : ∀ i, e i ≤ E)
    (x : J → ℤ) (q : I → ℤ) (c : I → J → ℤ) (h : Fin N → ℤ)
    (quot : ∀ i, (g (a i) : ℤ)^e i * q i = finiteHelperLinear (c i) x)
    (bez : (∑ i, h i * ∏ j ∈ Finset.univ.erase i, (g j:ℤ)^b j) = 1) :
    ∃ (v : Fin N → ℕ) (x' : J → ℤ) (q' : I → ℤ) (h' : Fin N → ℤ),
      (∀ i, 0 < v i ∧ (v i).Coprime M ∧ v i ≡ g i [MOD M]) ∧
      Pairwise (fun i j => (v i).Coprime (v j)) ∧
      (∏ i, v i) ≤ M^(2^N-1) ∧
      (∀ j, 0 ≤ x' j ∧ x' j < (M:ℤ)*((∏ i, v i)^E:ℕ) ∧ (M:ℤ) ∣ x' j - x j) ∧
      (∀ i, (v (a i) : ℤ)^e i * q' i = finiteHelperLinear (c i) x' ∧
        (M:ℤ) ∣ q' i - q i ∧ |q' i| ≤ (∑ j, |c i j|)*((M:ℤ)*((∏ i, v i)^E:ℕ))) ∧
      (∑ i, h' i * ∏ j ∈ Finset.univ.erase i, (v j:ℤ)^b j) = 1 ∧
      (∀ i, (M:ℤ) ∣ h' i - h i) ∧
      let A := ∏ i, (v i:ℤ)^b i
      ∀ i, |h' i| ≤ M + (1 + (N:ℤ)*((M:ℤ)*A))*(A + 1 + (N:ℤ)*(A*A)) := by
  classical
  obtain ⟨v,hv,pair,size⟩ := finiteHelper_divisor_lifts hM g cop
  have hM₀ := zero_lt_one.trans hM
  obtain ⟨x',q',hx',hq'⟩ := finiteHelper_quotients hM₀ g v a
    (fun i => (hv i).1) (fun i => (hv i).2.1) (fun i => (hv i).2.2) e he x q c quot
  let old (i : Fin N) := ∏ j ∈ Finset.univ.erase i, (g j:ℤ)^b j
  let new (i : Fin N) := ∏ j ∈ Finset.univ.erase i, (v j:ℤ)^b j
  have same (i : Fin N) : (M:ℤ) ∣ new i - old i := by
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp
    have hh (j : Fin N) : (v j : ZMod M) = (g j : ZMod M) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hv j).2.2
    simp only [old,new,Int.cast_prod, Int.cast_pow, Int.cast_natCast, hh]
  obtain ⟨u, hu⟩ := finiteHelper_complement_bezout (fun i => v i ^ b i)
    (fun i j hij => ((pair hij).pow_left _).pow_right _)
  have hu' : (∑ i, u i * new i) = 1 := by simpa only [new, Nat.cast_pow] using hu
  let A : ℤ := ∏ i, (v i:ℤ)^b i
  have hpos (j : Fin N) : 0 < (v j:ℤ)^b j := pow_pos (by exact_mod_cast (hv j).1) _
  have hp (i : Fin N) : 0 < new i := Finset.prod_pos fun j _ => hpos j
  have hnewA (i : Fin N) : new i ≤ A := calc
    _ ≤ new i * (v i:ℤ)^b i := le_mul_of_one_le_right (hp i).le (by have := hpos i; omega)
    _ = A := Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  obtain ⟨u', hu', husize⟩ := finiteHelper_small_bezout new u (fun i => ⟨hp i,hnewA i⟩) hu'
  obtain ⟨h', eq, hres, hsize⟩ := finiteHelper_bezout_correction hM₀ old new h u' bez same hu'
  have hA : 0 ≤ A := Finset.prod_nonneg fun i _ => (hpos i).le
  refine ⟨v,x',q',h',hv,pair,size,hx',?_,eq,hres,?_⟩
  · intro i
    refine ⟨(hq' i).1, (hq' i).2, ?_⟩
    calc
      _ ≤ |(v (a i):ℤ)^e i| * |q' i| := le_mul_of_one_le_left (abs_nonneg _) (by
        rw [abs_of_pos (pow_pos (by exact_mod_cast (hv (a i)).1) _)]
        exact one_le_pow₀ (by exact_mod_cast (show 1 ≤ v (a i) from (hv (a i)).1)))
      _ = |finiteHelperLinear (c i) x'| := by rw [← abs_mul, (hq' i).1]
      _ ≤ ∑ j, |c i j * x' j| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ j, |c i j| * ((M:ℤ)*((∏ j, v j)^E:ℕ)) := Finset.sum_le_sum fun j _ => by
        rw [abs_mul, abs_of_nonneg (hx' j).1]
        exact mul_le_mul_of_nonneg_left (hx' j).2.1.le (abs_nonneg _)
      _ = _ := (Finset.sum_mul ..).symm
  · intro A' i
    have hh := hsize A (A + 1 + Fintype.card (Fin N)*(A*A)) hA (by positivity)
      (fun j => by rw [abs_of_pos (hp j)]; exact hnewA j) husize i
    simpa only [Fintype.card_fin, A'] using hh

/-- The upper endpoint of the prime range converts the label and
simulation exponents into their required finite height allowances. -/
theorem finiteHelper_height_room {K X ℓ : ℕ} (hK : K ≤ X) (hℓ : 0 < ℓ)
    {H T : ℝ} (hH : 0 ≤ H) (hT : 0 ≤ T)
    (upper : Real.log (ℓ:ℝ) ≤ Real.exp (-399*(X:ℝ))*H) :
    (K:ℝ)^4*Real.log (ℓ:ℝ) ≤ Real.exp (-390*(X:ℝ))*H ∧
    T*(K:ℝ)^8*Real.log (ℓ:ℝ) ≤ Real.exp (-150*(X:ℝ))*(T*H) := by
  have hlog : 0 ≤ Real.log (ℓ:ℝ) := Real.log_nonneg (by exact_mod_cast hℓ)
  have hKr : (K:ℝ) ≤ Real.exp (X:ℝ) := (Nat.cast_le.mpr hK).trans (by
    linarith only [Real.add_one_le_exp (X:ℝ)])
  have hbound (j : ℕ) : (K:ℝ)^j*Real.log (ℓ:ℝ) ≤ Real.exp (((j:ℝ)-399)*(X:ℝ))*H := calc
    _ ≤ Real.exp (X:ℝ)^j*(Real.exp (-399*(X:ℝ))*H) :=
      mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hKr _) upper hlog (by positivity)
    _ = _ := by
      rw [← Real.exp_nat_mul, ← mul_assoc, ← Real.exp_add]
      congr 2
      ring
  have promote (j : ℕ) {c : ℝ} (hc : (j:ℝ)-399 ≤ c) :
      (K:ℝ)^j*Real.log (ℓ:ℝ) ≤ Real.exp (c*(X:ℝ))*H :=
    (hbound j).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))) hH)
  refine ⟨promote 4 (by norm_num), ?_⟩
  have hs := mul_le_mul_of_nonneg_left (promote 8 (c := -150) (by norm_num)) hT
  convert hs using 1 <;> ring

#print axioms finiteHelper_primes
#print axioms finiteHelper_divisor_lifts
#print axioms finiteHelper_coordinate
#print axioms finiteHelper_quotients
#print axioms finiteHelper_bezout_correction
#print axioms finiteHelper_small_bezout
#print axioms finiteHelper_units_digit
#print axioms finiteHelper_digit_label
#print axioms finiteHelper_complement_bezout
#print axioms finiteHelper_integer_label
#print axioms finiteHelper_height_room

end RadicalMultiplicity
