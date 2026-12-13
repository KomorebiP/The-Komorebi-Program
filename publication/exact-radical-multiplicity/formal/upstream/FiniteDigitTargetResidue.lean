import FiniteDigitResidue
import FiniteDigitHelperAssembly
import FiniteTaylorAssembly
import RadicalMultiplicity.HelperPrimes

/-! Construct the helpers and the Taylor obstruction from a sized digit target. -/

namespace RadicalMultiplicity

open scoped BigOperators OAI.NumberTheory.Transcendence.MvPolynomialNorm
open MvPolynomial OAI.NumberTheory.ABC.Witt

set_option autoImplicit false

set_option maxHeartbeats 2300000 in
/-- The elimination family vanishes eventually from the data of the
single sized target. The helper primes, helper labels, sign matrix and
fixed Taylor obstruction are constructed inside the proof. -/
theorem finiteDigit_residue_of_sized_auxiliary {s A E N r Z : ℕ} {ε : ℝ} [NeZero s] [NeZero N] [NeZero r]
    (hs : 10^6 ≤ s) (hNZ : N ≤ Z) (hZ : 10^6 ≤ Z) (hAZ : A ≤ Z) (hsZ : s ≤ Z)
    (hrZ : 2*r+1 ≤ Z) (hEZ : E+1 ≤ Z)
    (e : Fin N → Fin r → ℕ) (he : ∀ i j, e i j ≤ E) (b : Fin N → ℕ)
    (d : Fin N → Fin r → Bool → Bool → ℤ)
    (det : ∀ i j, d i j false false*d i j true true-d i j false true*d i j true false = 1)
    (hcoeff : ∀ i j, |d i j false false|+|d i j false true| ≤ 4*(Z:ℤ)^2)
    (auxiliary : ∀ p : FiniteResiduePrime (OAI.NumberTheory.ABC.Zero.jump^[(2*r)*(s-1)] ((2*r+1)*A)),
      FiniteDigitAuxiliary (p := p.val) (s := s) (K := FiniteResidueField p) A ε e b d) :
    let D := OAI.NumberTheory.ABC.Zero.jump^[(2*r)*(s-1)] ((2*r+1)*A)
    let B₀ : ℕ := 2^(Z^6)
    let K : ℕ := 2^(2*B₀^4)
    let X := K^6*B₀
    let C : ℕ := Z^20
    let F := K*Z^8
    ∃ B : ∀ p : FiniteResiduePrime D, MvPolynomial (Fin r⊕Fin r) (FiniteResidueField p),
      (∀ p, B p ≠ 0) ∧ (∀ p, (B p).totalDegree ≤ D) ∧
      ∀ {Digit : FiniteHelperPart (Fin N×Fin r) (Fin r⊕Fin r) N → Type}
        [∀ i, Fintype (Digit i)] [Fintype (FiniteDigitAxis Digit)] [DecidableEq (FiniteDigitAxis Digit)]
        (order : ∀ i, Digit i → ℕ) (z : FiniteDigitAxis Digit → ℤ) (H D₀ : ℝ) (g : Fin N → ℕ),
        let Hₒ := ((C:ℝ)+1)*H
        let code := finiteDigitCode order
        let x (j : Fin r⊕Fin r) := code (.inl j)
        let G (i : Fin N) := code (.inr (.inl i))
        let y (i : Fin N) (j : Fin r) := code (.inr (.inr (.inl (i,j))))
        let h (i : Fin N) := code (.inr (.inr (.inr i)))
        let m₀ := ∏ i, (G i)^b i
        (2:ℝ)^(X^2) < Hₒ → 8*(K:ℝ)^3 ≤ H → 2000*((K:ℝ)*C+1) ≤ H → 1 ≤ D₀ → D₀ ≤ C →
        (∀ i, 0 < g i ∧ eval z (G i) = (g i : ℤ)) →
        Real.log ((∏ i, g i : ℕ) : ℝ) ≤ 4*Hₒ →
        (∀ i, Fintype.card (Digit i) ≤ F) → (∀ i j, order i j ≤ F) →
        Fintype.card (FiniteDigitAxis Digit) ≤ F → (∀ i, (code i).totalDegree ≤ K*Z^5) →
        (∑ i, b i) ≤ Z^3 → m₀.totalDegree ≤ K*C → ‖m₀‖ ≤ (F:ℝ)^(∑ i, b i) →
        D₀*H ≤ Real.log |(eval z m₀:ℝ)| →
        (∀ j, |(z j:ℝ)|+1 ≤ 3*Real.exp (H/K)) →
        (1+ε)*(A:ℝ)*∑ j, ((x j).totalDegree:ℝ) ≤ K*(D₀-1) →
        (∀ i j, eval z (finiteDigit_pairCode (d i) x (.inl j)) =
          (eval z (G i))^e i j * eval z (y i j)) →
        (∑ i, eval z (h i) * ∏ j ∈ Finset.univ.erase i, (eval z (G j))^b j) = 1 →
        ∃ n, ∀ p : FiniteResiduePrime D, n ≤ p.val →
          eval (fun j => (eval z (x j) : FiniteResidueField p)) (B p) = 0 := by
  intro D B₀ K X C F
  have hs₂ : 2 ≤ s := by omega
  have hcEq : (C:ℝ) = (Z:ℝ)^20 := by exact_mod_cast (rfl : C = Z^20)
  obtain ⟨B,hB,hdeg,step⟩ := finiteDigit_eventual_residue_of_auxiliary (k := K)
    hs₂ hZ hAZ hsZ hrZ hEZ hcEq e he b d det auxiliary
  refine ⟨B,hB,hdeg,?_⟩
  intro Digit inst fAxis decAxis order z H D₀ g Hₒ code x G y h m₀ hH hH₁ hH₂ hD hDC hg hprod
    hCount hOrder hAxis hCode hbs hmd hNorm hW hz hsave hq hbez
  have hZ' : 1000 < Z := by omega
  have hX : 20000 ≤ X := (finiteWitt_exact_threshold_margins hZ').2.2.2.2.2.2.2.1
  have hkX : K^6 ≤ X := (finiteWitt_exact_threshold_margins hZ').2.2.2.2.2.1
  obtain ⟨hk,hsk,hNk,hU₁,hU,hCoeff,hF⟩ := finiteHelper_cutoff_numbers hZ' hNZ hsZ
  change 20 ≤ K at hk
  change s ≤ K at hsk
  change N ≤ K at hNk
  change s*2^N*Z^3 ≤ K at hU
  change 4*Z^2 ≤ K at hCoeff
  change F ≤ K^2 at hF
  have hF₀ : 1 ≤ F := Nat.mul_pos (by omega) (by positivity)
  have hG : 0 < ∏ i, g i := Finset.prod_pos fun i _ => (hg i).1
  obtain ⟨S,hS,hS',hℓ⟩ := finiteHelper_primes_at_cutoff hX hG hH hprod
  let I := ↥S
  let ℓ (i : I) := i.val
  have hI : Real.exp (900*(X:ℝ)) ≤ Fintype.card I := by simpa only [I,Fintype.card_coe] using hS
  have hI' : (Fintype.card (Option I):ℝ) ≤ Real.exp (999*(X:ℝ)) := by
    simpa only [I,Fintype.card_option,Fintype.card_coe] using hS'
  let _ : Nonempty I := Fintype.card_pos_iff.mp (Nat.cast_pos.mp ((Real.exp_pos _).trans_le hI))
  have hprime (i : I) := hℓ (ℓ i) i.property
  have hb (i : Fin N) : b i ≤ Z^3 :=
    (Finset.single_le_sum (f := b) (fun i _ => Nat.zero_le (b i)) (Finset.mem_univ i)).trans hbs
  have hEK : E ≤ Z^3 :=
    (show E ≤ Z by omega).trans (Nat.le_pow (by decide))
  have hs₀ : 0 < s := by omega
  have help (i : I) := finiteDigit_assemble_helper ((hprime i).1.two_le) hs₀ hk hsk hNk hU hU₁
    hEK hF g (fun j => coprime_each_of_not_dvd_product g (hprime i).1 (hprime i).2.1 j)
    e b he hb d (fun a j => (hcoeff a j).trans (by exact_mod_cast hCoeff))
    order hCount hOrder z (fun j => (hg j).2) hq hbez
  choose zz hPos hQuot hBez hCong hSize using help
  let zAll : Option I → FiniteDigitAxis Digit → ℤ := fun a => Option.elim a z zz
  have hAllQuot (a) (i) (j) :
      eval (zAll a) (finiteDigit_pairCode (d i) x (.inl j)) =
        eval (zAll a) (G i)^e i j * eval (zAll a) (y i j) := by
    cases a with
    | none => exact hq i j
    | some a => exact hQuot a i j
  have hAllBez (a) : (∑ i, eval (zAll a) (h i) *
      ∏ j ∈ Finset.univ.erase i, eval (zAll a) (G j)^b j) = 1 := by
    cases a with
    | none => exact hbez
    | some a => exact hBez a
  have hAllPos (i) : eval (zAll none) (G i) ≠ 0 := by
    change eval z (G i) ≠ 0
    rw [(hg i).2]
    exact Nat.cast_ne_zero.mpr (hg i).1.ne'
  have hcardK : Fintype.card (FiniteDigitAxis Digit) ≤ K^2 := hAxis.trans hF
  have hUK : (∑ i, b i) ≤ K := by
    exact hbs.trans (by
      have h : Z^3 ≤ (s*2^N)*Z^3 := Nat.le_mul_of_pos_left (Z^3)
        (Nat.mul_pos hs₀ (by positivity))
      exact h.trans hU)
  have hEx := finiteTaylor_exclude_of_label_bounds hZ hs hsZ hD zAll m₀ ℓ hF₀
    hH hH₁ hH₂ hDC hcardK hF hUK hmd hNorm hW hz Subtype.val_injective hI hI'
    (fun i => ⟨(hprime i).1,(hprime i).2.2⟩) hSize hCong
  have hHT : Fintype.card (FiniteDigitAxis Digit) ≤ ⌈Hₒ⌉₊ := by
    have hh := finiteWitt_height_room hX hH
    have hxt : (X:ℝ) ≤ ⌈Hₒ⌉₊ := by
      linarith only [hh,Real.add_one_le_exp (10000*(X:ℝ)),Nat.cast_nonneg (α := ℝ) X,
        Nat.le_ceil Hₒ]
    have hKX : K^2 ≤ X := (pow_le_pow_right₀ (by omega : 1 ≤ K) (by decide : 2 ≤ 6)).trans hkX
    exact hcardK.trans (hKX.trans (by exact_mod_cast hxt))
  exact step order zAll ⌈Hₒ⌉₊ D₀ hHT hD hCode hbs hsave hAllQuot hAllBez hAllPos hEx

set_option maxHeartbeats 2300000 in
/-- The elimination family vanishes eventually from the data of the
single sized target. The helper primes, helper labels, sign matrix and
fixed Taylor obstruction are constructed inside the proof. -/
theorem finiteDigit_eventual_residue_of_sized_target {s A N Z : ℕ} [NeZero s] [NeZero N]
    (hs : 10^6 ≤ s) (hlog : (2:ℝ)^400 ≤ Real.log s) (hA : 2^1000*s^4 ≤ A)
    (hN : 1+2*N ≤ 2^54) (hNZ : N ≤ Z) (hZ : 10^6 ≤ Z) (hAZ : A ≤ Z) (hsZ : s ≤ Z)
    (i₀ : Fin N → Fin 4) (e : Fin N → Fin 4 → ℕ)
    (he : ∀ i j, e i j ≤ 2000) (he₀ : ∀ i, 0 < e i (i₀ i))
    (d : Fin N → Fin 4 → Bool → Bool → ℤ)
    (det : ∀ i j, d i j false false*d i j true true-d i j false true*d i j true false = 1)
    (hcoeff : ∀ i j, |d i j false false|+|d i j false true| ≤ 2) :
    let D := OAI.NumberTheory.ABC.Zero.jump^[8*(s-1)] (9*A)
    let B₀ : ℕ := 2^(Z^6)
    let K : ℕ := 2^(2*B₀^4)
    let X := K^6*B₀
    let C : ℕ := Z^20
    let F := K*Z^8
    let b (i : Fin N) := auxiliaryPatternOrder A (∑ j, e i j)
    ∃ B : ∀ p : FiniteResiduePrime D, MvPolynomial (Fin 4⊕Fin 4) (FiniteResidueField p),
      (∀ p, B p ≠ 0) ∧ (∀ p, (B p).totalDegree ≤ D) ∧
      ∀ {Digit : FiniteHelperPart (Fin N×Fin 4) (Fin 4⊕Fin 4) N → Type}
        [∀ i, Fintype (Digit i)] [Fintype (FiniteDigitAxis Digit)] [DecidableEq (FiniteDigitAxis Digit)]
        (order : ∀ i, Digit i → ℕ) (z : FiniteDigitAxis Digit → ℤ) (H D₀ : ℝ) (g : Fin N → ℕ),
        let Hₒ := ((C:ℝ)+1)*H
        let code := finiteDigitCode order
        let x (j : Fin 4⊕Fin 4) := code (.inl j)
        let G (i : Fin N) := code (.inr (.inl i))
        let y (i : Fin N) (j : Fin 4) := code (.inr (.inr (.inl (i,j))))
        let h (i : Fin N) := code (.inr (.inr (.inr i)))
        let m₀ := ∏ i, (G i)^b i
        (2:ℝ)^(X^2) < Hₒ → 8*(K:ℝ)^3 ≤ H → 2000*((K:ℝ)*C+1) ≤ H → 1 ≤ D₀ → D₀ ≤ C →
        (∀ i, 0 < g i ∧ eval z (G i) = (g i : ℤ)) →
        Real.log ((∏ i, g i : ℕ) : ℝ) ≤ 4*Hₒ →
        (∀ i, Fintype.card (Digit i) ≤ F) → (∀ i j, order i j ≤ F) →
        Fintype.card (FiniteDigitAxis Digit) ≤ F → (∀ i, (code i).totalDegree ≤ K*Z^5) →
        (∑ i, b i) ≤ Z^3 → m₀.totalDegree ≤ K*C → ‖m₀‖ ≤ (F:ℝ)^(∑ i, b i) →
        D₀*H ≤ Real.log |(eval z m₀:ℝ)| →
        (∀ j, |(z j:ℝ)|+1 ≤ 3*Real.exp (H/K)) →
        (1+1/1000)*(A:ℝ)*∑ j, ((x j).totalDegree:ℝ) ≤ K*(D₀-1) →
        (∀ i j, eval z (finiteDigit_pairCode (d i) x (.inl j)) =
          (eval z (G i))^e i j * eval z (y i j)) →
        (∑ i, eval z (h i) * ∏ j ∈ Finset.univ.erase i, (eval z (G j))^b j) = 1 →
        ∃ n, ∀ p : FiniteResiduePrime D, n ≤ p.val →
          eval (fun j => (eval z (x j) : FiniteResidueField p)) (B p) = 0 := by
  apply finiteDigit_residue_of_sized_auxiliary (E := 2000) hs hNZ hZ hAZ hsZ
    (by omega) (by omega) e he (fun i => auxiliaryPatternOrder A (∑ j, e i j)) d det
  · intro i j
    have h : (1:ℤ) ≤ Z := by exact_mod_cast (show 1 ≤ Z by omega)
    exact (hcoeff i j).trans (by nlinarith only [h,one_le_pow₀ h (n := 2)])
  · intro p
    have hN' : 1+2*Fintype.card (Fin N) ≤ 2^54 := by simpa only [Fintype.card_fin] using hN
    let c (i : Fin N) (j : Fin 4) (a b : Bool) : W p.val s (FiniteResidueField p) :=
      finitePairAdjugate (d i) j a b
    unfold FiniteDigitAuxiliary
    simpa only [Nat.cast_ofNat,show 2*(4:ℝ)+1 = 9 by norm_num, show 2*(2*4) = (16:ℕ) by decide] using
      finiteAuxiliary_four_pair_polynomial (show 2 ≤ s by omega) hlog hA
        ((le_max_right ..).trans_lt p.property.2.1) hN' i₀ e he he₀ c

#print axioms finiteDigit_residue_of_sized_auxiliary
#print axioms finiteDigit_eventual_residue_of_sized_target

end RadicalMultiplicity
