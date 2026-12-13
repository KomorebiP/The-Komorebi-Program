import RadicalMultiplicity.ContactFactors
import RadicalMultiplicity.FiniteWittScales
import Mathlib.NumberTheory.Bertrand

/-! Prime supply for assembling the congruent helper labels. -/

namespace RadicalMultiplicity

open scoped BigOperators

set_option autoImplicit false

theorem coprime_each_of_not_dvd_product {I : Type*} [Fintype I] (g : I → ℕ)
    {p : ℕ} (hp : p.Prime) (h : ¬ p ∣ ∏ i, g i) (i : I) : (g i).Coprime p :=
  ((hp.coprime_iff_not_dvd).mpr
    (fun hd => h (hd.trans (Finset.dvd_prod_of_mem g (Finset.mem_univ i))))).symm

theorem primes_in_doubling_intervals (L N : ℕ) (hL : 0 < L) :
    ∃ S : Finset ℕ, S.card = N ∧ ∀ p ∈ S, p.Prime ∧ L < p ∧ p ≤ L*2^N := by
  choose p hp hlo hhi using fun i : Fin N =>
    Nat.exists_prime_lt_and_le_two_mul (L*2^i.val) (by positivity)
  have hupper (i : Fin N) : p i ≤ L*2^(i.val+1) := by
    simpa only [pow_succ, Nat.mul_comm 2, Nat.mul_assoc] using hhi i
  have hinj : Function.Injective p := by
    apply StrictMono.injective
    intro i j hij
    have hpow : 2^(i.val+1) ≤ (2:ℕ)^j.val :=
      Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt hij)
    exact ((hupper i).trans (Nat.mul_le_mul_left L hpow)).trans_lt (hlo j)
  refine ⟨Finset.univ.image p, by simp [Finset.card_image_of_injective _ hinj], ?_⟩
  intro a ha
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
  refine ⟨hp i, ?_, ?_⟩
  · exact (Nat.le_mul_of_pos_right _ (by positivity)).trans_lt (hlo i)
  · exact (hupper i).trans (Nat.mul_le_mul_left L (Nat.pow_le_pow_right (by decide) i.isLt))

/-- The helper window contains enough distinct primes even after
excluding the divisors of the contact product. -/
theorem finiteHelper_primes_at_cutoff {X G : ℕ} (hX : 20000 ≤ X) (hG : 0 < G)
    {H : ℝ} (hH : (2:ℝ)^(X^2) < H) (hlogG : Real.log (G : ℝ) ≤ 4*H) :
    ∃ S : Finset ℕ, Real.exp (900*(X:ℝ)) ≤ S.card ∧
      ((S.card+1 : ℕ) : ℝ) ≤ Real.exp (999*(X:ℝ)) ∧
      ∀ p ∈ S, p.Prime ∧ ¬p ∣ G ∧
        Real.exp (-400*(X:ℝ))*H ≤ Real.log (p:ℝ) ∧
        Real.log (p:ℝ) ≤ Real.exp (-399*(X:ℝ))*H := by
  let x : ℝ := X
  let A := Real.exp (-400*x)*H
  let L := ⌈Real.exp A⌉₊
  let N := ⌈Real.exp (950*x)⌉₊
  have hx : (20000:ℝ) ≤ x := by
    change (20000:ℝ) ≤ (X:ℝ)
    exact_mod_cast hX
  have hroom := finiteWitt_height_room hX hH
  have HH : 0 < H := (Real.exp_pos _).trans hroom
  have ha : Real.exp (9600*x) < A := by
    calc
      _ = Real.exp (-400*x)*Real.exp (10000*x) := by rw [← Real.exp_add]; congr 1; ring
      _ < _ := mul_lt_mul_of_pos_left hroom (Real.exp_pos _)
  have hA : 0 < A := (Real.exp_pos _).trans ha
  have hL₁ : Real.exp A ≤ (L : ℝ) := Nat.le_ceil _
  have hL₀ : 0 < L := Nat.cast_pos.mp ((Real.exp_pos _).trans_le hL₁)
  have hL₂ : Real.log (L : ℝ) ≤ A + Real.log 2 := by
    have hc := (Nat.ceil_lt_add_one (Real.exp_nonneg A)).le
    change (L : ℝ) ≤ _ at hc
    have he : 1 ≤ Real.exp A := Real.one_le_exp hA.le
    have hl := Real.log_le_log (Nat.cast_pos.mpr hL₀) (show (L:ℝ) ≤ Real.exp A*2 by linarith)
    rwa [Real.log_mul (Real.exp_ne_zero _) (by norm_num), Real.log_exp] at hl
  have hN₁ : Real.exp (950*x) ≤ (N : ℝ) := Nat.le_ceil _
  have hN₂ : (N : ℝ) < Real.exp (950*x) + 1 := Nat.ceil_lt_add_one (Real.exp_nonneg _)
  have hextra : (N : ℝ)+1 ≤ A := by
    have h := Real.add_one_le_exp (8650*x)
    have h' : (3:ℝ) ≤ Real.exp (8650*x) := by linarith
    have he : 1 ≤ Real.exp (950*x) := Real.one_le_exp (by linarith)
    have hmul := mul_le_mul_of_nonneg_right h' (Real.exp_nonneg (950*x))
    rw [← Real.exp_add] at hmul
    have heq : 8650*x+950*x = 9600*x := by ring
    rw [heq] at hmul
    linarith only [ha, hmul, he, hN₂]
  have hA₂ : 2*A ≤ Real.exp (-399*x)*H := by
    have he : 2 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    calc
      _ ≤ Real.exp x*A := mul_le_mul_of_nonneg_right he hA.le
      _ = _ := by dsimp [A]; rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  obtain ⟨P, hcard, hP⟩ := primes_in_doubling_intervals L N hL₀
  have hwindow (p : ℕ) (hp : p ∈ P) :
      A ≤ Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ Real.exp (-399*x)*H := by
    have hlo := Real.log_le_log (Real.exp_pos A) (hL₁.trans (Nat.cast_le.mpr (hP p hp).2.1.le))
    rw [Real.log_exp] at hlo
    have hhi := Real.log_le_log (Nat.cast_pos.mpr (hP p hp).1.pos)
      (Nat.cast_le.mpr (hP p hp).2.2)
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.log_mul (Nat.cast_ne_zero.mpr hL₀.ne')
      (by positivity), Real.log_pow] at hhi
    have h₂ : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have hlogN := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) N)
    exact ⟨hlo, by linarith only [hhi, hL₂, h₂, hlogN, hextra, hA₂]⟩
  let bad := P.filter (fun p => p ∣ G)
  let S := P \ bad
  have hbad : bad.card ≤ 4*Real.exp (400*x) := by
    have hs : bad ⊆ G.primeFactors := fun p hp =>
      Nat.mem_primeFactors.mpr ⟨(hP p (Finset.mem_filter.mp hp).1).1,
        (Finset.mem_filter.mp hp).2, hG.ne'⟩
    have hprod : (∏ p ∈ bad, p) ∣ G :=
      (Finset.prod_dvd_prod_of_subset bad G.primeFactors id hs).trans (Nat.prod_primeFactors_dvd G)
    have hlog := Real.log_le_log
      (show 0 < (((∏ p ∈ bad, p) : ℕ) : ℝ) by
        exact Nat.cast_pos.mpr (Finset.prod_pos fun p hp => (hP p (Finset.mem_filter.mp hp).1).1.pos))
      (Nat.cast_le.mpr (Nat.le_of_dvd hG hprod))
    rw [log_nat_product _ _ (fun p hp => (hP p (Finset.mem_filter.mp hp).1).1.pos)] at hlog
    have hsum := Finset.sum_le_sum (s := bad) fun p hp => (hwindow p (Finset.mem_filter.mp hp).1).1
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    have hh := (hsum.trans (hlog.trans hlogG))
    have he : Real.exp (400*x)*A = H := by
      dsimp [A]
      rw [← mul_assoc, ← Real.exp_add, show 400*x + -400*x = 0 by ring, Real.exp_zero, one_mul]
    have hmul := mul_le_mul_of_nonneg_left hh (Real.exp_nonneg (400*x))
    rw [← mul_assoc, mul_comm (Real.exp (400*x)) (bad.card : ℝ), mul_assoc (bad.card : ℝ), he] at hmul
    exact le_of_mul_le_mul_right (by linarith only [hmul]) HH
  have hsplit := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun p => p ∣ G) P)
  change S.card + bad.card = P.card at hsplit
  rw [hcard] at hsplit
  have hsplit' : (S.card : ℝ) + (bad.card : ℝ) = (N : ℝ) := by exact_mod_cast hsplit
  have hf : 5 * Real.exp (900*x) ≤ Real.exp (950*x) := by
    have he : 5 ≤ Real.exp (50*x) := by linarith [Real.add_one_le_exp (50*x)]
    have hm := mul_le_mul_of_nonneg_right he (Real.exp_nonneg (900*x))
    rwa [← Real.exp_add, show 50*x+900*x=950*x by ring] at hm
  have hb := Real.exp_le_exp.mpr (show 400*x ≤ 900*x by linarith)
  have hu : Real.exp (950*x)+2 ≤ Real.exp (999*x) := by
    have he : 3 ≤ Real.exp (49*x) := by linarith [Real.add_one_le_exp (49*x)]
    have h₁ := Real.one_le_exp (show 0 ≤ 950*x by linarith)
    have hm := mul_le_mul_of_nonneg_right he (Real.exp_nonneg (950*x))
    rw [← Real.exp_add, show 49*x+950*x=999*x by ring] at hm
    linarith only [hm, h₁]
  refine ⟨S, by linarith only [hsplit', hbad, hf, hb, hN₁], ?_, ?_⟩
  · push_cast
    linarith only [hsplit', Nat.cast_nonneg (α := ℝ) bad.card, hN₂, hu]
  · intro p hp
    obtain ⟨hPp, hn⟩ := Finset.mem_sdiff.mp hp
    exact ⟨(hP p hPp).1, fun h => hn (Finset.mem_filter.mpr ⟨hPp,h⟩), hwindow p hPp⟩

end RadicalMultiplicity
