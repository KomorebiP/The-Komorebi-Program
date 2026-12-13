import FiniteObstructionAtCutoff
import FiniteProbeTransportCertificate

/-! The obstruction on the translated shallow Taylor blocks, with
the translations chosen before any certificate prime. -/
namespace RadicalMultiplicity

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Transport
open OAI.NumberTheory.ABC.Split (P)
open OAI.NumberTheory.Transcendence.PolyAction (Mon)
open MvPolynomial Filter
open scoped Classical

noncomputable section

set_option maxHeartbeats 2000000 in
theorem finiteTaylor_exclude_cutoff {σ I : Type}
    [Fintype σ] [DecidableEq σ] [Fintype I] [Nonempty I]
    {Z s : ℕ} [NeZero s] (hZ : 1000 < Z) (hs : 10^6 ≤ s) (hsZ : s ≤ Z)
    {C₀ : ℝ} (hC₀ : C₀ = (Z:ℝ)^20)
    {H γ W₀ R₀ D₀ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hW : 1 ≤ W₀) (hW' : 4*(s:ℝ)^3 ≤ 2*W₀)
    (z : Option I → σ → ℤ) (m₀ : MvPolynomial σ ℤ) (ℓ : I → ℕ) :
    let R : ℕ := 2^(Z^5)
    let B : ℕ := 2^(Z^6)
    let k : ℕ := 2^(2*B^4)
    let n := k^6
    let X := n*B
    let T := ⌈H⌉₊
    let C := C₀
    let ρ : ℝ := (10000*C)⁻¹
    let J := ⌊ρ*(T:ℝ)⌋₊
    let b := ⌊Real.exp (-10*(X:ℝ))*T⌋₊
    let rate (u : Bool) := if u then (k:ℝ)*C else (k:ℝ)*(D₀-1/2)
    let L := finiteProbeDegree m₀ T J rate
    let h := finiteProbeMultiplier m₀ T J
    let a := min 1 (ρ*γ)/4
    let β := a/(4*(s:ℝ)^2)
    let lam : ℝ := 1/(128*(s:ℝ)*W₀)
    let mask : ℝ := 4*(s:ℝ)^3*R
    (2:ℝ)^(X^2) < H → 40000*(C+4)*γ ≤ 1 → W₀ ≤ R →
    10000/β ≤ (Z:ℝ)^50 → 1/γ ≤ R → 1/R ≤ ρ → 1/a ≤ R → 1/a ≤ (Z:ℝ)^100 →
    (R:ℝ) ≤ R₀ → R₀^1000 < B → R₀ ≤ X → mask ≤ 2*R₀ → mask ≤ H →
    β*lam ≤ 1 → 8 ≤ β*lam*B → 1/R₀^3 ≤ (1/100)*β*lam/100 →
    (Fintype.card (Option I):ℝ) ≤ Real.exp (999*(X:ℝ)) →
    Real.log (Nat.card (FiniteProbeRow σ L)) ≤ H →
    Real.log (Nat.card (Mon σ (J/2))) ≤ H →
    Real.log (Nat.card (FiniteProbeRow σ L))-Real.log (Nat.card (Mon σ (J/2))) ≤ (n:ℝ)*R₀^4 →
    ∀ (A : Fin n → σ → ℤ) (_ : Polar.Moments A) (entryBudget : I → ℝ),
      let y (i : Option I) (j : Fin n) := ∑ t, A j t*z i t
      let gain := eval (z none) m₀ ^ (T-3*J)
      Function.Injective ℓ → Real.exp (900*(X:ℝ)) ≤ Fintype.card I →
      (∀ i, (ℓ i).Prime ∧ Real.exp (-400*(X:ℝ))*H ≤ Real.log (ℓ i) ∧
        Real.log (ℓ i) ≤ Real.exp (-399*(X:ℝ))*H) →
      (∀ j, |(y none j:ℝ)| ≤ Real.exp (2*H/k)) →
      (∀ i j, |(y (some i) j:ℝ)| ≤ Real.exp (Real.exp (-389*(X:ℝ))*H)) →
      (∀ i j, (ℓ i:ℤ)^s ∣ z none j-z (some i) j) →
      J/2+b ≤ J →
      (∀ i a j t, |(finiteProbeBlock L h (z (some i)) a J j t:ℝ)| ≤ Real.exp (entryBudget i)) →
      (∀ i, Real.log 2+Real.log (Fintype.card (Mon σ J))+entryBudget i+b*Real.log (ℓ i:ℝ) ≤
        Real.exp (-150*(X:ℝ))*((T:ℝ)*H)) →
      (∀ a j t, |(finiteProbeBlock L h (z none) a (J/2) j t:ℝ)| ≤ Real.exp ((T:ℝ)*H)) →
      (∀ j t, |(finiteProbeBlock L h (z none) false (J/2) j t:ℝ)| ≤
        Real.exp (Real.log |(gain:ℝ)|-ρ*((T:ℝ)*H))) →
      ∃ M : I → Matrix (Mon σ J) (Mon σ (J/2)) ℤ,
        ¬ ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime),
          HasCert (fun i j => (z i j : W p s (ZMod p)))
            (fun i a => (finiteProbeShallowMatrix z L h M i a).map Int.cast)
            false none ((C+4)*T*P p s) (ρ*T*P p s) := by
  subst C₀
  intro R B k n X T C ρ J b rate L h a β lam mask hH hCγ hWR hκ hγR hρR haR haZ hRR hBR
    hRX hmR hmH hprod hgap hc hI hRow hCol hRows A mom entryBudget y gain inj count primes target helpers
    congruence depth deepHeight deepBudget targetHeight targetGain
  have hZ' : (1:ℝ) ≤ Z := by exact_mod_cast (show 1 ≤ Z by omega)
  have hC : 1 ≤ C := one_le_pow₀ hZ'
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρ₂ : 2*ρ ≤ 1 := by
    change 2*(10000*C)⁻¹ ≤ 1
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith only [hC])
  have modulus (i : I) : 0 < (ℓ i:ℤ) := by exact_mod_cast (primes i).1.pos
  have digitSim (i : I) (j : σ) : (ℓ i:ℤ) ∣ z none j-z (some i) j :=
    (dvd_pow_self _ (by omega : s ≠ 0)).trans (congruence i j)
  obtain ⟨M,heights,sim⟩ :=
    finiteProbe_shallow_translations z L h depth (fun i => (ℓ i:ℤ)) modulus digitSim entryBudget deepHeight
  let S := finiteProbeShallowMatrix z L h M
  have helpers' (i j t) : |((S (some i) false-S (some i) true) j t:ℝ)| ≤
      Real.exp (Real.exp (-150*(X:ℝ))*((T:ℝ)*H)) :=
    (heights i j t).trans (Real.exp_le_exp.mpr (deepBudget i))
  have momentSim (i j) : (ℓ i:ℤ)^s ∣ y none j-y (some i) j := by
    dsimp [y]
    rw [← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro t _
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (congruence i t) _
  have divB : ∀ j t, gain ∣ S none true j t :=
    finiteProbe_target_divisibility (Nat.div_le_self ..) L (z none)
  refine ⟨M,?_⟩
  exact finiteObstruction_exclude_cutoff hZ hs hsZ hγ hγ₁ hρ hW hW' hρ₂
    hH hCγ hWR hκ hγR hρR haR haZ hRR hBR hRX hmR hmH hprod hgap hc hI hRow hCol hRows
    z A mom S ℓ gain inj count primes target helpers momentSim targetHeight helpers' sim targetGain divB

#print axioms finiteTaylor_exclude_cutoff

end
end RadicalMultiplicity
