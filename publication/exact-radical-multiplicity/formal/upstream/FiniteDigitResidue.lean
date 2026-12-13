import FiniteProbeCutoffCertificate
import FiniteResidueEquation

/-! Nonzero elimination values give shallow prime-field certificates
on the actual digit labels. Excluding those certificates gives the
eventual residue equations on the same chart. -/
namespace RadicalMultiplicity

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt MvPolynomial Filter
open OAI.NumberTheory.ABC.Split (P)
open OAI.NumberTheory.ABC.Zero (jump)
open OAI.NumberTheory.Transcendence.PolyAction (Mon)
open scoped Classical

noncomputable section

private theorem largeResidue_nonzero {D : ℕ} (p : FiniteResiduePrime D) {a : ℤ}
    (ha : a ≠ 0) (hp : a.natAbs < p.val) : (a : FiniteResidueField p) ≠ 0 := by
  intro hz
  have he : (a : ZMod p.val) = 0 := by
    apply (algebraMap (ZMod p.val) (FiniteResidueField p)).injective
    simpa only [map_intCast,map_zero] using hz
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd a p.val).mp he
  have hd' : p.val ∣ a.natAbs := by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd
  exact hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr ha) hd')

set_option maxHeartbeats 2000000 in
/-- The elimination family is uniform over all target digit labels.
The eventual characteristic bound may depend on the particular target
and the fixed probe data at that target. -/
theorem finiteDigit_eventual_residue_of_auxiliary {s A E N r Z k : ℕ} {ε : ℝ} [NeZero s] [NeZero r]
    (hs : 2 ≤ s) (hZ : 10^6 ≤ Z) (hAZ : A ≤ Z) (hsZ : s ≤ Z)
    (hrZ : 2*r+1 ≤ Z) (hEZ : E+1 ≤ Z)
    {C₀ : ℝ} (hC₀ : C₀ = (Z:ℝ)^20)
    (e : Fin N → Fin r → ℕ) (he : ∀ i j, e i j ≤ E) (b : Fin N → ℕ)
    (d : Fin N → Fin r → Bool → Bool → ℤ)
    (det : ∀ i j, d i j false false*d i j true true-d i j false true*d i j true false = 1)
    (auxiliary : ∀ p : FiniteResiduePrime (jump^[(2*r)*(s-1)] ((2*r+1)*A)),
      FiniteDigitAuxiliary (p := p.val) (s := s) (K := FiniteResidueField p) A ε e b d) :
    let D := jump^[(2*r)*(s-1)] ((2*r+1)*A)
    ∃ B : ∀ p : FiniteResiduePrime D, MvPolynomial (Fin r⊕Fin r) (FiniteResidueField p),
      (∀ p, B p ≠ 0) ∧ (∀ p, (B p).totalDegree ≤ D) ∧
      ∀ {I : Type} {Digit : FiniteHelperPart (Fin N×Fin r) (Fin r⊕Fin r) N → Type}
        [∀ i, Fintype (Digit i)] [Fintype (FiniteDigitAxis Digit)] [DecidableEq (FiniteDigitAxis Digit)]
        (order : ∀ i, Digit i → ℕ) (z : Option I → FiniteDigitAxis Digit → ℤ) (T : ℕ) (D₀ : ℝ),
        let code := finiteDigitCode order
        let x : Fin r⊕Fin r → MvPolynomial (FiniteDigitAxis Digit) ℤ := fun j => code (.inl j)
        let g (i : Fin N) := code (.inr (.inl i))
        let y (i : Fin N) (j : Fin r) := code (.inr (.inr (.inl (i,j))))
        let h (i : Fin N) := code (.inr (.inr (.inr i)))
        let m₀ := ∏ i, (g i)^b i
        let C := C₀
        let ρ : ℝ := (10000*C)⁻¹
        let J := ⌊ρ*(T:ℝ)⌋₊
        let rate (a : Bool) := if a then (k:ℝ)*C else (k:ℝ)*(D₀-1/2)
        let L := finiteProbeDegree m₀ T J rate
        let hprobe := finiteProbeMultiplier m₀ T J
        Fintype.card (FiniteDigitAxis Digit) ≤ T → 1 ≤ D₀ →
        (∀ i, (code i).totalDegree ≤ k*Z^5) → (∑ i, b i) ≤ Z^3 →
        (1+ε)*(A:ℝ)*∑ j, ((x j).totalDegree:ℝ) ≤ k*(D₀-1) →
        (∀ t i j, eval (z t) (finiteDigit_pairCode (d i) x (.inl j)) =
          (eval (z t) (g i))^e i j * eval (z t) (y i j)) →
        (∀ t, ∑ i, eval (z t) (h i) * ∏ j ∈ Finset.univ.erase i, (eval (z t) (g j))^b j = 1) →
        (∀ i, eval (z none) (g i) ≠ 0) →
        (∃ M : I → Matrix (Mon (FiniteDigitAxis Digit) J) (Mon (FiniteDigitAxis Digit) (J/2)) ℤ,
          ¬ ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime),
          HasCert (fun i j => (z i j : W p s (ZMod p)))
            (fun i a => (finiteProbeShallowMatrix z L hprobe M i a).map Int.cast)
            false none ((C+4)*T*P p s) (ρ*T*P p s)) →
        ∃ n, ∀ p : FiniteResiduePrime D, n ≤ p.val →
          eval (fun j => (eval (z none) (x j) : FiniteResidueField p)) (B p) = 0 := by
  subst C₀
  intro D
  choose B hB hdeg build using fun p : FiniteResiduePrime D =>
    finiteDigit_cutoff_certificate_of_auxiliary (k := k) hs
      ((le_max_left ..).trans_lt p.property.2.1) hZ hAZ hsZ hrZ hEZ e he b d det (auxiliary p)
  refine ⟨B,hB,hdeg,?_⟩
  intro I Digit inst finAxis decAxis order z T D₀ code x g y h m₀ C ρ J rate L hprobe
    hsize hD hL hb saving quot bez hdiv hex
  obtain ⟨M,exclude⟩ := hex
  let bound := ∑ i, (eval (z none) (g i)).natAbs
  let cert (p : FiniteResiduePrime D) :=
    HasCert (fun i j => (z i j : W p.val s (ZMod p.val)))
      (fun i a => (finiteProbeShallowMatrix z L hprobe M i a).map Int.cast)
      false none ((C+4)*T*P p.val s) (ρ*T*P p.val s)
  have exclude' : ¬ ∃ᶠ q : ℕ in atTop, ∃ p : FiniteResiduePrime D, p.val = q ∧ cert p := by
    intro hf
    apply exclude
    exact hf.mono fun q ⟨p,eq,hcert⟩ => by subst q; exact ⟨⟨p.property.1⟩,hcert⟩
  have ev := Filter.not_frequently.mp exclude'
  obtain ⟨n,hn⟩ := eventually_atTop.mp ev
  refine ⟨max n (bound+1),fun p hp => not_not.mp fun hval => ?_⟩
  apply hn p.val ((le_max_left ..).trans hp)
  have hd (i : Fin N) : (eval (z none) (g i) : FiniteResidueField p) ≠ 0 := by
    apply largeResidue_nonzero p (hdiv i)
    have hsum : (eval (z none) (g i)).natAbs ≤ bound :=
      Finset.single_le_sum (fun j : Fin N => fun _ => Nat.zero_le (eval (z none) (g j)).natAbs)
        (Finset.mem_univ i)
    exact hsum.trans_lt (Nat.lt_of_succ_le ((le_max_right ..).trans hp))
  have deep := build p order z none T D₀ hsize hD hL hb saving quot bez hd hval
  exact ⟨p,rfl,finiteProbe_certificate_shallow_prime z L hprobe (Nat.div_le_self ..) M deep⟩

set_option maxHeartbeats 2000000 in
/-- The elimination family is uniform over all target digit labels.
The eventual characteristic bound may depend on the particular target
and the fixed probe data at that target. -/
theorem finiteDigit_eventual_residue {s A N Z k : ℕ} [NeZero s]
    (hs : 2 ≤ s) (hlog : (2:ℝ)^400 ≤ Real.log s) (hA : 2^1000*s^4 ≤ A)
    (hN : 1+2*N ≤ 2^54) (hZ : 10^6 ≤ Z) (hAZ : A ≤ Z) (hsZ : s ≤ Z)
    {C₀ : ℝ} (hC₀ : C₀ = (Z:ℝ)^20)
    (i₀ : Fin N → Fin 4) (e : Fin N → Fin 4 → ℕ)
    (he : ∀ i j, e i j ≤ 2000) (he₀ : ∀ i, 0 < e i (i₀ i))
    (d : Fin N → Fin 4 → Bool → Bool → ℤ)
    (det : ∀ i j, d i j false false*d i j true true-d i j false true*d i j true false = 1) :
    let D := jump^[8*(s-1)] (9*A)
    ∃ B : ∀ p : FiniteResiduePrime D, MvPolynomial (Fin 4⊕Fin 4) (FiniteResidueField p),
      (∀ p, B p ≠ 0) ∧ (∀ p, (B p).totalDegree ≤ D) ∧
      ∀ {I : Type} {Digit : FiniteHelperPart (Fin N×Fin 4) (Fin 4⊕Fin 4) N → Type}
        [∀ i, Fintype (Digit i)] [Fintype (FiniteDigitAxis Digit)] [DecidableEq (FiniteDigitAxis Digit)]
        (order : ∀ i, Digit i → ℕ) (z : Option I → FiniteDigitAxis Digit → ℤ) (T : ℕ) (D₀ : ℝ),
        let code := finiteDigitCode order
        let x : Fin 4⊕Fin 4 → MvPolynomial (FiniteDigitAxis Digit) ℤ := fun j => code (.inl j)
        let g (i : Fin N) := code (.inr (.inl i))
        let y (i : Fin N) (j : Fin 4) := code (.inr (.inr (.inl (i,j))))
        let h (i : Fin N) := code (.inr (.inr (.inr i)))
        let b (i : Fin N) := auxiliaryPatternOrder A (∑ j, e i j)
        let m₀ := ∏ i, (g i)^b i
        let C := C₀
        let ρ : ℝ := (10000*C)⁻¹
        let J := ⌊ρ*(T:ℝ)⌋₊
        let rate (a : Bool) := if a then (k:ℝ)*C else (k:ℝ)*(D₀-1/2)
        let L := finiteProbeDegree m₀ T J rate
        let hprobe := finiteProbeMultiplier m₀ T J
        Fintype.card (FiniteDigitAxis Digit) ≤ T → 1 ≤ D₀ →
        (∀ i, (code i).totalDegree ≤ k*Z^5) → (∑ i, b i) ≤ Z^3 →
        (1+1/1000)*(A:ℝ)*∑ j, ((x j).totalDegree:ℝ) ≤ k*(D₀-1) →
        (∀ t i j, eval (z t) (finiteDigit_pairCode (d i) x (.inl j)) =
          (eval (z t) (g i))^e i j * eval (z t) (y i j)) →
        (∀ t, ∑ i, eval (z t) (h i) * ∏ j ∈ Finset.univ.erase i, (eval (z t) (g j))^b j = 1) →
        (∀ i, eval (z none) (g i) ≠ 0) →
        (∃ M : I → Matrix (Mon (FiniteDigitAxis Digit) J) (Mon (FiniteDigitAxis Digit) (J/2)) ℤ,
          ¬ ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime),
          HasCert (fun i j => (z i j : W p s (ZMod p)))
            (fun i a => (finiteProbeShallowMatrix z L hprobe M i a).map Int.cast)
            false none ((C+4)*T*P p s) (ρ*T*P p s)) →
        ∃ n, ∀ p : FiniteResiduePrime D, n ≤ p.val →
          eval (fun j => (eval (z none) (x j) : FiniteResidueField p)) (B p) = 0 := by
  apply finiteDigit_eventual_residue_of_auxiliary (E := 2000) hs hZ hAZ hsZ
    (by omega) (by omega) hC₀ e he (fun i => auxiliaryPatternOrder A (∑ j, e i j)) d det
  intro p
  have hN' : 1+2*Fintype.card (Fin N) ≤ 2^54 := by simpa only [Fintype.card_fin] using hN
  let c (i : Fin N) (j : Fin 4) (a b : Bool) : W p.val s (FiniteResidueField p) :=
    finitePairAdjugate (d i) j a b
  unfold FiniteDigitAuxiliary
  simpa only [Nat.cast_ofNat,show 2*(4:ℝ)+1 = 9 by norm_num, show 2*(2*4) = (16:ℕ) by decide] using
    finiteAuxiliary_four_pair_polynomial hs hlog hA ((le_max_right ..).trans_lt p.property.2.1)
      hN' i₀ e he he₀ c

#print axioms finiteDigit_eventual_residue_of_auxiliary
#print axioms finiteDigit_eventual_residue

end
end RadicalMultiplicity
