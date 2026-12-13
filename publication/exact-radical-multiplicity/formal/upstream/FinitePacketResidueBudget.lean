import FiniteDecoderPackets

/-! The packet system chosen by the decoder has uniform dimension
bounds and polynomial size in the certificate prime. -/
namespace RadicalMultiplicity

open OAI.NumberTheory.ABC.Decoder Filter
open scoped Classical

/-- At (n=k^6), the polarizing sign matrix exists for at most
(k^2) label slots. -/
theorem finitePacket_sign_rows {σ : Type} [Fintype σ] (k : ℕ)
    (hk : 2 ≤ k) (hpow : ∃ j : ℕ, k = 2^j) (hσ : Fintype.card σ ≤ k^2) :
    ∃ A : Fin (k^6) → σ → ℤ, (∀ i j, |A i j| = 1) ∧
      OAI.NumberTheory.ABC.Polar.Moments A := by
  have hQ : 2 ≤ k^2 := hk.trans (le_self_pow₀ (by omega) (by decide))
  have hQ' : ∃ j : ℕ, k^2 = 2^j := by
    obtain ⟨j,h⟩ := hpow
    rw [h,← pow_mul]
    exact ⟨j*2,rfl⟩
  exact OAI.NumberTheory.ABC.Polar.signs (k^2) hQ hQ' σ (k^6) hσ
    (by rw [← pow_mul]; exact pow_dvd_pow _ (by decide))

theorem finitePacket_residue_size {s q : ℕ} {a : ℝ} [NeZero s]
    (W : PacketSys (G s ℤ)) (h : W.Strong a q) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      Nat.card (W p).B ≤ p^((s+1)*s^3) ∧ Nat.card (W p).V ≤ p^((s+1)*s^3) := by
  filter_upwards [eventually_ge_atTop (4*s^2*q+1)] with p hp
  intro inst
  have hV : Nat.card (W p).V ≤ p^((s+1)*s^3) := by
    rw [Nat.card_eq_fintype_card,pow_mul]
    refine (h p).pop.trans (Nat.pow_le_pow_left ?_ _)
    rw [pow_succ' p s]
    have h₁ : 1 ≤ p^s := Nat.one_le_pow s p inst.out.pos
    calc
      _ ≤ (4*s^2*q+1)*p^s := by rw [add_mul,one_mul]; exact Nat.add_le_add_left h₁ _
      _ ≤ p*p^s := Nat.mul_le_mul_right _ hp
  have hBV : Nat.card (W p).B ≤ Nat.card (W p).V := by
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,← Matrix.rank_one (R := ZMod p),
      ← (W p).left_inv 1]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)
  exact ⟨hBV.trans hV,hV⟩

/-- The exponent (s^3) in the strong packet dimension fits in
the finite cutoff (2^{Z^5}). -/
theorem finitePacket_residue_aspect {s q Z : ℕ} {a : ℝ} [NeZero s]
    (W : PacketSys (G s ℤ)) (h : W.Strong a q)
    (hZ : 1000 < Z) (hsZ : s ≤ Z) (ha : 0 < a) (ha' : 1/a ≤ (Z:ℝ)^100) :
    ∀ p [Fact p.Prime], (Nat.card (W p).V:ℝ) ≤ ((2^(Z^5):ℕ):ℝ)*Nat.card (W p).B := by
  intro p inst
  have z : 1 ≤ (Z:ℝ) := by exact_mod_cast (show 1 ≤ Z by omega)
  have hs : (s:ℝ) ≤ Z := by exact_mod_cast hsZ
  have h8 : (8:ℝ) ≤ Z := by exact_mod_cast (show 8 ≤ Z by omega)
  have hco : 8*(s:ℝ)^2/a ≤ (Z:ℝ)^103 := calc
    _ = 8*(s:ℝ)^2*(1/a) := by ring
    _ ≤ (Z:ℝ)*(Z:ℝ)^2*(Z:ℝ)^100 := by gcongr
    _ = _ := by ring
  have hz2 : (Z:ℝ) ≤ 2^Z := by exact_mod_cast Z.lt_two_pow_self.le
  have h103 : Z*103 ≤ Z^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_left Z (by omega)
  have hco' : 8*(s:ℝ)^2/a ≤ 2^(Z^2) := hco.trans (calc
    _ ≤ (2^Z:ℝ)^103 := pow_le_pow_left₀ (by positivity) hz2 _
    _ = (2:ℝ)^(Z*103) := (pow_mul ..).symm
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) h103)
  have hs' : Z^2*s^3 ≤ Z^5 := calc
    _ ≤ Z^2*Z^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsZ _)
    _ = Z^5 := (pow_add ..).symm
  have hpow : (8*(s:ℝ)^2/a)^(s^3) ≤ 2^(Z^5) := calc
    _ ≤ (2^(Z^2):ℝ)^(s^3) := pow_le_pow_left₀ (by positivity) hco' _
    _ = (2:ℝ)^(Z^2*s^3) := (pow_mul ..).symm
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hs'
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Nat.cast_pow,Nat.cast_ofNat]
  exact (h p).dim.trans (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _))

#print axioms finitePacket_residue_size
#print axioms finitePacket_residue_aspect
#print axioms finitePacket_sign_rows

end RadicalMultiplicity
