import FiniteCutoffNetwork
import FinitePacketResidueBudget
import FiniteStackCutoffMark
import FiniteStackResidue

/-! The fixed-degree obstruction for the integer probes, using the
constructed packet system and actual common-list transport. -/
namespace RadicalMultiplicity

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Decoder OAI.NumberTheory.ABC.Transport
open OAI.NumberTheory.ABC.Cost OAI.NumberTheory.Transcendence.Tensor
open Filter
open scoped Classical

noncomputable section

set_option maxHeartbeats 2500000 in
/-- Assemble and exclude recurring certificates for fixed probes at the
six-level scales. The target and helper arithmetic appears as entry,
height, and congruence conditions on the integer data. -/
theorem finiteObstruction_exclude_cutoff
    {σ I Row Col : Type} [Fintype σ] [Fintype I] [Nonempty I] [Fintype Row] [Nonempty Row]
    [Fintype Col] [Nonempty Col] [DecidableEq Col]
    {Z s : ℕ} [NeZero s] (hZ : 1000 < Z) (hs : 10^6 ≤ s) (hsZ : s ≤ Z)
    {H γ ρ ζ W₀ R₀ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (hρ : 0 < ρ)
    (hW : 1 ≤ W₀) (hW' : 4*(s:ℝ)^3 ≤ 2*W₀) (hζ₂ : 2*ζ ≤ 1) :
    let R : ℕ := 2^(Z^5)
    let B : ℕ := 2^(Z^6)
    let k : ℕ := 2^(2*B^4)
    let n := k^6
    let X := n*B
    let T := ⌈H⌉₊
    let b := ⌊Real.exp (-10*(X:ℝ))*T⌋₊
    let C : ℝ := (Z:ℝ)^20+4
    let a := min 1 (ρ*γ)/4
    let β := a/(4*(s:ℝ)^2)
    let lam : ℝ := 1/(128*(s:ℝ)*W₀)
    let mask : ℝ := 4*(s:ℝ)^3*R
    (2:ℝ)^(X^2) < H → 40000*C*γ ≤ 1 → W₀ ≤ R →
    10000/β ≤ (Z:ℝ)^50 → 1/γ ≤ R → 1/R ≤ ζ → 1/a ≤ R → 1/a ≤ (Z:ℝ)^100 →
    (R:ℝ) ≤ R₀ → R₀^1000 < B → R₀ ≤ X → mask ≤ 2*R₀ → mask ≤ H →
    β*lam ≤ 1 → 8 ≤ β*lam*B → 1/R₀^3 ≤ (1/100)*β*lam/100 →
    (Fintype.card (Option I):ℝ) ≤ Real.exp (999*(X:ℝ)) →
    Real.log (Nat.card Row) ≤ H → Real.log (Nat.card Col) ≤ H →
    Real.log (Nat.card Row)-Real.log (Nat.card Col) ≤ (n:ℝ)*R₀^4 →
    ∀ (z : Option I → σ → ℤ) (A : Fin n → σ → ℤ) (_ : Polar.Moments A)
      (S : Option I → Bool → Matrix Row Col ℤ) (ℓ : I → ℕ) (g : ℤ),
      let y (i : Option I) (j : Fin n) := ∑ t, A j t*z i t
      Function.Injective ℓ → Real.exp (900*(X:ℝ)) ≤ Fintype.card I →
      (∀ i, (ℓ i).Prime ∧ Real.exp (-400*(X:ℝ))*H ≤ Real.log (ℓ i) ∧
        Real.log (ℓ i) ≤ Real.exp (-399*(X:ℝ))*H) →
      (∀ j, |(y none j:ℝ)| ≤ Real.exp (2*H/k)) →
      (∀ i j, |(y (some i) j:ℝ)| ≤ Real.exp (Real.exp (-389*(X:ℝ))*H)) →
      (∀ i j, (ℓ i:ℤ)^s ∣ y none j-y (some i) j) →
      (∀ a j k, |(S none a j k:ℝ)| ≤ Real.exp ((T:ℝ)*H)) →
      (∀ i j k, |((S (some i) false-S (some i) true) j k:ℝ)| ≤
        Real.exp (Real.exp (-150*(X:ℝ))*((T:ℝ)*H))) →
      (∀ i j k, (ℓ i:ℤ)^b ∣
        S none false j k-S none true j k-(S (some i) false-S (some i) true) j k) →
      (∀ j k, |(S none false j k:ℝ)| ≤ Real.exp (Real.log |(g:ℝ)|-ζ*((T:ℝ)*H))) →
      (∀ j k, g ∣ S none true j k) →
      ¬ ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime),
        HasCert (fun i j => (z i j : Witt.W p s (ZMod p))) (fun i a => red p (S i a))
          false none (C*T*(p:ℝ)^(s-1)) (ρ*T*(p:ℝ)^(s-1)) := by
  intro R B k n X T b C a β lam mask hH hCγ hWR hκ hγR hζ haR haZ hRR hBR hRX hmR hmH
    hprod hgap hc hI hRow hCol hRows z A mom S ℓ g y inj count primes target helpers congruence
    hTarget hHelper simS gain divB cert
  obtain ⟨hR,_,_,_,hnR,hnX,_,hX,_,_,_,_⟩ := finiteWitt_exact_threshold_margins hZ
  have hn : 0 < n := by dsimp [n,k]; positivity
  have hRn : R ≤ n := by
    change 2*R ≤ n at hnR
    omega
  have hsX : s ≤ X := hsZ.trans (Z.lt_two_pow_self.le.trans
    ((Nat.pow_le_pow_right (by decide) (le_self_pow₀ (by omega) (by decide))).trans (hRn.trans hnX)))
  have hH₀ : 1000 ≤ H := by
    have h := finiteWitt_height_room hX hH
    have x₀ : (20000:ℝ) ≤ X := by exact_mod_cast hX
    linarith only [h,Real.add_one_le_exp (10000*(X:ℝ)),x₀]
  have hT : H ≤ T := Nat.le_ceil _
  have hT' : (T:ℝ) ≤ 2*H := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have ha : 0 < a := by dsimp [a]; exact div_pos (lt_min (by norm_num) (mul_pos hρ hγ)) (by norm_num)
  have ha₄ : a ≤ 1/4 := div_le_div_of_nonneg_right (min_le_left ..) (by norm_num)
  have hβ : 0 < β := by dsimp [β]; positivity
  have hR' : (1000:ℝ) ≤ R := by exact_mod_cast hR
  have hmask : 1 ≤ mask := by
    dsimp [mask]
    have hs' : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
    have h' := one_le_pow₀ (n := 3) hs'
    nlinarith only [h',hR',mul_le_mul_of_nonneg_left hR' (show 0 ≤ (s:ℝ)^3 by positivity)]
  let q := ⌊(T:ℝ)/(γ*n)⌋₊
  obtain ⟨W,strong,decode⟩ := finiteDecoder_target_at_cutoff hX hn (by omega) hsX hnX
    hH hT hT' hC hγ hγ₁ hρ hCγ mom z S none
  have dim := finitePacket_residue_aspect W strong hZ hsZ ha haZ
  have dimX (p : ℕ) [Fact p.Prime] : (Fintype.card (W p).V:ℝ) ≤ (X:ℝ)*Fintype.card (W p).B := by
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card]
    exact (dim p).trans (mul_le_mul_of_nonneg_right (hRR.trans hRX) (Nat.cast_nonneg _))
  obtain ⟨U₀,hVia,hLeg,N,hD,rT,rH,hL,hLU,hU⟩ :=
    finiteWitt_cutoff_network hZ hs hsZ hW (div_nonneg (by norm_num) hβ.le) hγ hγ₁ W ℓ y
      hH hWR hκ hγR hζ haR ha ha₄ strong dimX primes target helpers congruence
  let L₀ : ℝ := (B:ℝ)/(2*W₀)
  let M := fun i j => N.leg i j*N.via
  let scene := finitePriceScene mask β lam hmask hβ (by positivity)
  have hlogA := boxTheorems.log_card (by omega : 1000 ≤ s) hL
  have hlogC := boxTheorems.log_card (by omega : 1000 ≤ s) (hL.trans hLU)
  have boxA : Real.log (Nat.card (Box s L₀)) ≤ B := by
    rw [Nat.card_eq_fintype_card]
    refine hlogA.trans ?_
    change 4*(s:ℝ)^3*((B:ℝ)/(2*W₀)) ≤ B
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < 2*W₀)).mpr
    exact mul_le_mul_of_nonneg_right hW' (Nat.cast_nonneg B) |>.trans_eq (mul_comm ..)
  have boxC : Real.log (Nat.card (Box s U₀)) ≤ mask*B := by
    rw [Nat.card_eq_fintype_card]
    exact hlogC.trans ((mul_le_mul_of_nonneg_left hU (by positivity)).trans_eq (by dsimp [mask]; ring))
  have hpos {Y : Type} [Fintype Y] [Nonempty Y] {v : ℝ}
      (h : Real.log (Nat.card Y) ≤ v) : (Fintype.card Y:ℝ) ≤ Real.exp v := by
    refine (le_of_eq ?_).trans (Real.exp_le_exp.mpr h)
    rw [Nat.card_eq_fintype_card,Real.exp_log (by positivity)]
  have hlogI : Real.log (Nat.card (Option I)) ≤ 999*(X:ℝ) := by
    rw [Nat.card_eq_fintype_card,← Real.log_exp (999*(X:ℝ))]
    exact Real.log_le_log (by positivity) hI
  have hIndex := finiteStack_index_at_cutoff (I := I) (D := N.D) (Row := Row) (Col := Col) (X := X) (n := n)
    (by dsimp [X]; push_cast; rfl) (by omega) hnX hH₀ hmH boxA boxC
    (by simpa only [Nat.card_eq_fintype_card] using hD) hRow hCol hlogI
  have simM (i : I) (j : Fin n) (u v : N.D) : (ℓ i:ℤ)^b ∣ M none j u v-M (some i) j u v := by
    have h := congrArg (fun x : Matrix N.D N.D (ZMod (ℓ i ^ b)) => x u v) (N.composite_congruence i j)
    change ((M (some i) j u v : ℤ) : ZMod (ℓ i^b)) = ((M none j u v : ℤ) : ZMod (ℓ i^b)) at h
    rw [← Nat.cast_pow,← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,h,sub_self]
  obtain ⟨P,⟨menu⟩,recover⟩ := finiteMarked_rational_price
  have allMark := finiteStack_marked_at_cutoff scene N.minus N.plus M S menu
    hX hH hT (by linarith only [hR',hRR] : 1 ≤ R₀) hRX (by
      exact (one_div_le_one_div_of_le (by positivity) hRR).trans hζ) hζ₂ hIndex ℓ inj count
    (fun i => (primes i).1) (fun i => (primes i).2.1)
    (fun i => hVia+hLeg i) (fun i j u v => (N.composite_good i j).row.entry_le u v)
    (by simpa only [div_mul_eq_mul_div] using rT) rH hTarget hHelper simM simS g gain divB
  have hLambda : lam*B = L₀/(64*(s:ℝ)) := by
    dsimp [lam,L₀]
    ring
  apply finiteStack_no_frequent_decoder W N S P recover hn hmask hβ (by positivity)
    hprod hgap (hR'.trans hRR) hBR ((one_div_le_one_div_of_le (by positivity) hRR).trans hζ)
    hmR hc (by rw [neg_mul,hLambda]) le_rfl (by simpa [X,Nat.cast_mul] using hI)
    (hpos boxA) (hpos boxC) hRows
    (fun p _ => (dim p).trans (mul_le_mul_of_nonneg_right hRR (Nat.cast_nonneg _)))
    ((s+1)*s^3) (finitePacket_residue_size W strong) ?_ ?_
  · simpa only [X,Nat.cast_mul] using allMark
  · refine (cert.and_eventually decode).mono ?_
    rintro p ⟨⟨hp,cert⟩,read⟩
    refine ⟨hp,fun masks => ?_⟩
    obtain ⟨G,hG⟩ := (@read hp cert) (fun j => (masks j).val)
    refine ⟨G,fun i Q J hJ hQ => ?_⟩
    obtain ⟨hZero,hOne⟩ := hG i Q J hJ (fun j hj => by
      change Q j = (W p).F ((masks j).val*central s (y i j))
      rw [← central_comm]
      exact hQ j hj)
    refine ⟨hZero,fun hi => ?_⟩
    convert hOne hi using 2
    ext a b
    by_cases h : a = b <;> simp [Matrix.one_apply,h]

#print axioms finiteObstruction_exclude_cutoff

end
end RadicalMultiplicity
