module

public import OAI.NumberTheory.EffectiveVojta.Obstruction.TransportCosts
public import OAI.NumberTheory.ABC.Decoder.Spec
import all OAI.NumberTheory.ABC.Decoder.Robust
import OAI.NumberTheory.ABC.Decoder.OrbitProof
import OAI.NumberTheory.ABC.Decoder.PacketRealize
import OAI.NumberTheory.ABC.Polar
import RadicalMultiplicity.FiniteWittBounds

/-! Target decoding at a fixed finite packet degree. The polarization
theorem is used at that degree, with the certificate prime varying. -/

namespace RadicalMultiplicity

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Decoder
open OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost
open Filter

public theorem finiteDecoder_target_packets
    {n s T q : ℕ} [NeZero s] (hn : 0 < n) (hs : 2 ≤ s) (hq : s^3 ≤ q)
    {C γ ρ : ℝ} (hC : 0 ≤ C) (hγ : 0 < γ) (hρ : 0 < ρ) (hCγ : 40000 * C * γ ≤ 1)
    (hlo : γ * n * q ≤ T) (hhi : (T : ℝ) ≤ 2 * γ * n * q)
    {σ I Row Col : Type} [Fintype σ] [Fintype Row] [DecidableEq Col]
    {A : Fin n → σ → ℤ} (mom : Polar.Moments A)
    (z : I → σ → ℤ) (S : I → Bool → Matrix Row Col ℤ) (target : I) :
    let a := min 1 (ρ * γ) / 4
    let β := a / (4 * (s : ℝ)^2)
    ∃ W : PacketSys (G s ℤ), W.Strong a q ∧
      ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
        HasCert (fun i j => (z i j : Witt.W p s (ZMod p))) (fun i b => Transport.red p (S i b))
          false target (C * T * (p : ℝ) ^ (s-1)) (ρ * T * (p : ℝ) ^ (s-1)) →
        CanDecode β (fun i b => Transport.red p (S i b)) target (W p).π
          (fun i j mask => (W p).F (mask * central s (∑ x, A j x * z i x))) := by
  classical
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let a : ℝ := min 1 (ρ * γ) / 4
  let β : ℝ := a / (4 * (s : ℝ)^2)
  have hs₀ : 0 < s := (by decide : 0 < 2).trans_le hs
  have hq₂ : 2 ≤ q := (by decide : 2 ≤ 2 ^ 3).trans ((Nat.pow_le_pow_left hs _).trans hq)
  obtain ⟨ha, ha₄, -, -, -⟩ := finiteWitt_decoder_certificate_budget (P := 1) hs₀ zero_le_one
    hC hγ hρ hCγ hlo hhi
  let o (p : ℕ) [Fact p.Prime] := (orbitStatement p s).some
  choose fr strong using fun (p : ℕ) [Fact p.Prime] => frame_realize p s (o p) q a hs hq ha ha₄
  refine ⟨fun p h => (@fr p h).packet, strong, ?_⟩
  filter_upwards [Polar.polar (s := s) mom hs₀ hq₂] with p hp
  intro inst cert
  change CanDecode β (fun i b => (S i b).map Int.cast) target
    (testProj p s q a) (fun i j mask => (fr p).frame (mask * central s (∑ x, A j x * z i x)))
  intro mask
  obtain ⟨pol⟩ := @hp inst
  rw [Fintype.card_fin] at pol
  obtain ⟨-, -, -, hd, hr⟩ := finiteWitt_decoder_certificate_budget (P := (p : ℝ) ^ (s-1))
    hs₀ (by positivity) hC hγ hρ hCγ hlo hhi
  obtain ⟨F, hdiff, hid⟩ := reads_certificate pol (by positivity) hd target cert (o p) mask
  have ha₁ : a ≤ 1 := ha₄.trans (by norm_num)
  refine ⟨inflate Subtype.val (Aperture.embed ha₁) F, ?_⟩
  intro i P J hJ hP
  constructor
  · exact (readJets (fr p) ha.le ha₁ hr (centers s A z mask i) F _ 0 P J hJ hP
      (hdiff i true)).trans (Matrix.kronecker_zero _)
  · rintro rfl
    exact readJets (fr p) ha.le ha₁ hr _ F _ _ P J hJ hP hid

/-- The decoder at the exact packet degree selected by the finite cutoff. -/
public theorem finiteDecoder_target_at_cutoff {X n s T : ℕ} [NeZero s]
    (hX : 20000 ≤ X) (hn : 0 < n) (hs : 2 ≤ s) (hsX : s ≤ X) (hnX : n ≤ X)
    {H C γ ρ : ℝ} (hH : (2 : ℝ) ^ (X^2) < H) (hT : H ≤ T) (hT' : (T : ℝ) ≤ 2 * H)
    (hC : 0 ≤ C) (hγ : 0 < γ) (hγ' : γ ≤ 1) (hρ : 0 < ρ) (hCγ : 40000 * C * γ ≤ 1)
    {σ I Row Col : Type} [Fintype σ] [Fintype Row] [DecidableEq Col]
    {A : Fin n → σ → ℤ} (mom : Polar.Moments A)
    (z : I → σ → ℤ) (S : I → Bool → Matrix Row Col ℤ) (target : I) :
    let q := ⌊(T : ℝ) / (γ * n)⌋₊
    let a := min 1 (ρ * γ) / 4
    let β := a / (4 * (s : ℝ)^2)
    ∃ W : PacketSys (G s ℤ), W.Strong a q ∧
      ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
        HasCert (fun i j => (z i j : Witt.W p s (ZMod p))) (fun i b => Transport.red p (S i b))
          false target (C * T * (p : ℝ) ^ (s-1)) (ρ * T * (p : ℝ) ^ (s-1)) →
        CanDecode β (fun i b => Transport.red p (S i b)) target (W p).π
          (fun i j mask => (W p).F (mask * central s (∑ x, A j x * z i x))) := by
  have hs₀ : 0 < s := (by decide : 0 < 2).trans_le hs
  obtain ⟨hq, hlo, hhi⟩ := finiteWitt_packet_degree_at_cutoff hX hs₀ hn hsX hnX hH hγ hγ' hT hT'
  exact finiteDecoder_target_packets hn hs hq hC hγ hρ hCγ hlo (by simpa only [mul_assoc] using hhi) mom z S target

#print axioms finiteDecoder_target_packets
#print axioms finiteDecoder_target_at_cutoff

end RadicalMultiplicity
