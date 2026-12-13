import FiniteCutoffPlan
import FiniteWittNetwork

/-! Instantiate the geometric and arithmetic budgets of the network
with the exact powers and floor choices in the manuscript. -/

namespace RadicalMultiplicity

open OAI.NumberTheory.ABC.Decoder OAI.NumberTheory.ABC.Transport
open OAI.NumberTheory.ABC.Transport.Expansion
open OAI.NumberTheory.ABC.Effective.Fold

/-- Construct the network at the manuscript's height cutoff. The
remaining inputs are the finite packet system and the prime and label
data. All four crossings are selected in the proof. -/
theorem finiteWitt_cutoff_network {I J : Type} {Z s : ℕ} [NeZero s]
    (hZ : 1000 < Z) (hs : 10^6 ≤ s) (hsZ : s ≤ Z)
    {H W κ γ ζ a : ℝ} (hW : 1 ≤ W) (hκ : 0 ≤ κ)
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (P : PacketSys (G s ℤ)) (ℓ : I → ℕ) (y : Option I → J → ℤ) :
    let R : ℕ := 2^(Z^5)
    let B : ℕ := 2^(Z^6)
    let K : ℕ := 2^(2*B^4)
    let n := K^6
    let X := n*B
    let T := ⌈H⌉₊
    let q := ⌊(T:ℝ)/(γ*n)⌋₊
    let b := ⌊Real.exp (-10*(X:ℝ))*T⌋₊
    let L := (B:ℝ)/(2*W)
    (2:ℝ)^(X^2) < H → W ≤ R → κ ≤ (Z:ℝ)^50 →
    1/γ ≤ R → 1/R ≤ ζ → 1/a ≤ R →
    0 < a → a ≤ 1/4 → P.Strong a q →
    (∀ (p : ℕ) [Fact p.Prime], (Fintype.card (P p).V:ℝ) ≤ (X:ℝ)*Fintype.card (P p).B) →
    (∀ i, (ℓ i).Prime ∧ Real.exp (-400*(X:ℝ))*H ≤ Real.log (ℓ i) ∧
      Real.log (ℓ i) ≤ Real.exp (-399*(X:ℝ))*H) →
    (∀ j, |(y none j:ℝ)| ≤ Real.exp (2*H/K)) →
    (∀ i j, |(y (some i) j:ℝ)| ≤ Real.exp (Real.exp (-389*(X:ℝ))*H)) →
    (∀ i j, (ℓ i:ℤ)^s ∣ y none j - y (some i) j) →
    ∃ (U hVia : ℝ) (hLeg : Option I → ℝ)
      (N : FiniteWittNetwork P (fun i => ℓ i ^ b) y L U hVia
        (Real.exp (-(L/(64*(s:ℝ))))) (Real.exp (-κ*B)) hLeg),
      Real.log (Fintype.card N.D) ≤ H ∧
      (n:ℝ)*(hVia + hLeg none) ≤ (ζ/4)*((T:ℝ)*H) ∧
      (∀ i, (n:ℝ)*(hVia + hLeg (some i)) ≤ Real.exp (-200*(X:ℝ))*((T:ℝ)*H)) ∧
      (s:ℝ)^4 ≤ L ∧ L ≤ U ∧ U ≤ (R:ℝ)*B := by
  intro R B K n X T q b L hH hWR hκZ hγR hζ haR ha ha' strong dimension primes target helpers cong
  have hdom : 128*(s:ℝ)*(κ+1) ≤ R := finiteWitt_hub_leakage_room hZ hsZ hκ hκZ
  obtain ⟨hR, _, hRB, h2RB, h2Rn, hnX, hKX, hX, hroot', hroot, hr, hk⟩ :=
    finiteWitt_exact_threshold_margins hZ
  have hRr : (1000:ℝ) ≤ R := by exact_mod_cast hR
  have hBr : (10:ℝ) ≤ B := by exact_mod_cast (show 10 ≤ B by omega)
  have hKr : (20:ℝ) ≤ K := by
    have h₀ : (1000:ℝ) ≤ (R:ℝ)^10 := hRr.trans (le_self_pow₀ (by linarith) (by decide))
    linarith only [h₀, hk]
  have hBR : (R:ℝ) ≤ B := by exact_mod_cast (show R ≤ B by omega)
  change 2*R ≤ n at h2Rn
  change n ≤ X at hnX
  have hn : 0 < n := by omega
  have hXR : R ≤ X := by omega
  have hXRr : (R:ℝ) ≤ X := by exact_mod_cast hXR
  have hsR : s ≤ R := hsZ.trans (Z.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide) (le_self_pow₀ (by omega) (by decide))))
  have hsRr : (s:ℝ) ≤ R := by exact_mod_cast hsR
  have hs₁ : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have hsX := hsR.trans hXR
  have hsXr : (s:ℝ) ≤ X := by exact_mod_cast hsX
  have h2RX : 2*(R:ℝ)*B ≤ X := by
    have h := Nat.mul_le_mul_right B h2Rn
    exact_mod_cast h
  have hRX : (R:ℝ)*B ≤ X := by linarith only [h2RX, show 0 ≤ (R:ℝ)*B by positivity]
  have hκR : κ ≤ R := by
    have h := mul_le_mul_of_nonneg_right hs₁ (show 0 ≤ κ+1 by positivity)
    linarith only [h, hdom, hκ]
  have hκX : κ*B ≤ (X:ℝ)/2 := by
    linarith only [mul_le_mul_of_nonneg_right hκR (Nat.cast_nonneg (α := ℝ) B), h2RX]
  obtain ⟨word, hexp⟩ := finiteWitt_word_majorant hZ hsZ
  obtain ⟨_, _, qlow, qhigh, nq, Tq, bpos, bsize⟩ :=
    finiteWitt_ceiling_packet hX hn hnX hH hγ hγ₁ hγR
  let C : FiniteSkeletonInput (q := q) (n := n) (T := T) (X := X) (H := H) (a := a)
      P ℓ (fun _ => b) :=
    ⟨hX,hH,by omega,hsX,word.trans hXR,hn,hnX,qlow,Tq,ha,ha',haR.trans hXRr,
      strong,dimension,fun i => (primes i).1,fun i => (primes i).2.1,
      fun i => (primes i).2.2,fun _ => bpos,fun _ => bsize⟩
  obtain ⟨grid⟩ := finiteWitt_grid_scales hX hH hs₁ hsXr hRr (by exact_mod_cast hRB)
    hW hWR hκ hdom hRX hKr (by exact_mod_cast hKX)
  let U := level (s:ℝ) L grid.jHub
  let S := level (s:ℝ) U grid.jSkeleton
  let Y := level (s:ℝ) S grid.jTop
  let rootK : ℝ := ((2^(B^4):ℕ):ℝ)
  have AxAk : Real.exp (U/32)/γ ≤ Real.exp (X:ℝ) ∧ Real.exp (U/32)/γ ≤ rootK :=
    finiteWitt_hub_height (by linarith) (by linarith) hBR grid.hub_upper h2RX hγR hroot
  have htar (j : J) : |(y none j:ℝ)| ≤ Real.exp (Y/2) := by
    have hY : 10*(H/(K:ℝ)) ≤ Y := grid.top_lower
    have h₀ : 0 ≤ H/(K:ℝ) := div_nonneg
      ((Real.exp_pos _).trans (finiteWitt_height_room hX hH)).le (Nat.cast_nonneg _)
    exact (target j).trans (Real.exp_le_exp.mpr (by
      rw [show 2*H/(K:ℝ) = 2*(H/(K:ℝ)) by ring]; linarith only [hY,h₀]))
  have hstart : (L/(64*(s:ℝ))/(B:ℝ))*(B:ℝ) = L/(64*(s:ℝ)) :=
    div_mul_cancel₀ _ (by positivity)
  obtain ⟨hVia, hLeg, N, size, tHeight, hHeight⟩ := finiteWitt_network_budgeted C hs hsRr haR
    hRr hXRr grid.start_large (by exact_mod_cast word)
    (hexp.trans (le_self_pow₀ (by linarith) (by decide))) hBr hκX hstart.le
    qhigh hk hr (by exact_mod_cast hroot') (r := 1+1/(8*(s:ℝ)))
    (by have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
          (show (1:ℝ) ≤ 8*(s:ℝ) by linarith); linarith only [h])
    hγ hγR hζ nq grid.jHub grid.jBuffer grid.jTop
    (grid.hub_upper.trans hRX) grid.hub_small grid.hub_leak AxAk.1 AxAk.2
    grid.buffer_upper grid.buffer_lower grid.buffer_leak grid.hub_to_skeleton grid.skeleton_upper
    grid.top_height grid.top_upper grid.top_ratio grid.top_leak y htar helpers cong
  have he : Real.exp (-(L/(64*(s:ℝ))/(B:ℝ))*(B:ℝ)) =
      Real.exp (-(L/(64*(s:ℝ)))) := by rw [neg_mul, hstart]
  rw [← he]
  have hL : (s:ℝ)^4 ≤ L :=
    ((pow_le_pow_left₀ (by positivity) hsRr 4).trans
      (pow_le_pow_right₀ (by linarith only [hRr]) (by decide))).trans grid.start_large
  have hLU : L ≤ U := by
    change L ≤ (1+1/(8*(s:ℝ)))^grid.jHub*L
    exact le_mul_of_one_le_left ((by positivity : 0 ≤ (s:ℝ)^4).trans hL)
      (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
  exact ⟨U,hVia,hLeg,N,size,tHeight,hHeight,hL,hLU,grid.hub_upper⟩

#print axioms finiteWitt_cutoff_network

end RadicalMultiplicity
