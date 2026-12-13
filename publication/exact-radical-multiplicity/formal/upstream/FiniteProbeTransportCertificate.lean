import FiniteProbeCertificate
import FiniteCertificateDescent
import Mathlib.Algebra.Field.ZMod

/-! Transport the deep certificate to the shallow target columns
and to the translated helper blocks used by the integer stacks. -/
namespace RadicalMultiplicity

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt MvPolynomial
open OAI.NumberTheory.Transcendence.PolyAction (Mon)
open scoped Classical

noncomputable section

variable {σ I Row Col Col' K : Type} {p s : ℕ}
variable [Field K] [Fact p.Prime] [Fintype Row] [Fintype Col] [DecidableEq Col] [DecidableEq Col']

theorem finiteProbe_certificate_postcompose
    (z : I → σ → W p s K) (S : I → Bool → Matrix Row Col K)
    (target : I) (ι : Col' ↪ Col) (M : I → Matrix Col Col' K)
    (hM : ∀ c d, M target c d = if c = ι d then 1 else 0)
    {degree radius : ℝ} (h : HasCert z S false target degree radius) :
    HasCert z (fun i b => S i b * M i) false target degree radius := by
  obtain ⟨G,hdeg,hjet,hid⟩ := h
  let G' : Matrix Col' Row (WP σ s K) := G.submatrix ι id
  let cMap : K →+* WP σ s K := C
  have eq (i : I) (a : Bool) (c d) :
      (G' * (S i a * M i).map cMap) c d =
        ∑ j, (G * (S i a).map cMap) (ι c) j * cMap (M i j d) := by
    rw [Matrix.map_mul,← Matrix.mul_assoc,Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.map_apply]
    rfl
  refine ⟨G',fun c r => hdeg (ι c) r,?_,?_⟩
  · intro i a c d
    rw [eq,eq]
    exact Jet.sum fun j _ => (hjet i a (ι c) j).mul_right _
  · intro c d
    rw [eq]
    refine (Jet.sum fun j _ => (hid (ι c) j).mul_right (cMap (M target j d))).trans (Jet.of_eq ?_)
    rw [show (∑ j, (1 : Matrix Col Col (WP σ s K)) (ι c) j * cMap (M target j d)) =
      ((1 : Matrix Col Col (WP σ s K)) * (M target).map cMap) (ι c) d from rfl,Matrix.one_mul,
      Matrix.map_apply,hM,Matrix.one_apply]
    by_cases hcd : c = d
    · simp [hcd]
    · simp [hcd,ι.injective.ne hcd]

variable [Fintype σ] [DecidableEq σ]

private def shallowMon {r J : ℕ} (hr : r ≤ J) : Mon σ r ↪ Mon σ J :=
  ⟨fun m => ⟨m.val,m.le.trans hr⟩,by
    rintro ⟨a,ha⟩ ⟨b,hb⟩ eq
    have h := congrArg (fun m : Mon σ J => m.val) eq
    change a = b at h
    subst b
    rfl⟩

/-- The target uses shallow Taylor coefficients. Each helper uses
the deep coefficients multiplied by its integer translation matrix. -/
def finiteProbeShallowMatrix {I : Type} (z : Option I → σ → ℤ)
    (L : Bool → ℕ) (h : Bool → MvPolynomial σ ℤ)
    {r J : ℕ} (M : I → Matrix (Mon σ J) (Mon σ r) ℤ) :
    Option I → Bool → Matrix (FiniteProbeRow σ L) (Mon σ r) ℤ
  | none, a => finiteProbeBlock L h (z none) a r
  | some t, a => finiteProbeBlock L h (z (some t)) a J * M t

/-- Choose the helper translations before the certificate prime.
Their height and simulation congruence concern the product of the
same two blocks that the certificate annihilates. -/
theorem finiteProbe_shallow_translations {I : Type} (z : Option I → σ → ℤ)
    (L : Bool → ℕ) (h : Bool → MvPolynomial σ ℤ) {r J b : ℕ} (depth : r+b ≤ J)
    (ℓ : I → ℤ) (hℓ : ∀ i, 0 < ℓ i)
    (same : ∀ i j, ℓ i ∣ z none j-z (some i) j) (c : I → ℝ)
    (height : ∀ i a j k, |(finiteProbeBlock L h (z (some i)) a J j k:ℝ)| ≤ Real.exp (c i)) :
    ∃ M : I → Matrix (Mon σ J) (Mon σ r) ℤ,
      let S := finiteProbeShallowMatrix z L h M
      (∀ i j k, |((S (some i) false-S (some i) true) j k:ℝ)| ≤
        Real.exp (Real.log 2+Real.log (Fintype.card (Mon σ J))+c i+b*Real.log (ℓ i:ℝ))) ∧
      ∀ i j k, (ℓ i)^b ∣ S none false j k-S none true j k-(S (some i) false-S (some i) true) j k := by
  choose M hheight hsim using fun i =>
    finiteProbe_helper_translation_with_height h depth (hℓ i) (same i) (height i)
  refine ⟨M,?_⟩
  intro S
  have eq (i : I) : S (some i) false-S (some i) true =
      (finiteProbeBlock L h (z (some i)) false J-finiteProbeBlock L h (z (some i)) true J)*M i := by
    rw [Matrix.sub_mul]
    rfl
  exact ⟨fun i j k => by rw [eq]; exact hheight i j k,
    fun i j k => by rw [eq]; exact Int.modEq_iff_dvd.mp (hsim i j k)⟩

set_option maxHeartbeats 3000000 in
theorem finiteProbe_certificate_shallow {I : Type}
    (z : Option I → σ → ℤ) (L : Bool → ℕ) (h : Bool → MvPolynomial σ ℤ)
    {r J : ℕ} (hr : r ≤ J) (M : I → Matrix (Mon σ J) (Mon σ r) ℤ)
    {degree radius : ℝ}
    (cert : HasCert (fun i j => (z i j : W p s K))
      (fun i a => (finiteProbeBlock L h (z i) a J).map Int.cast)
      false none degree radius) :
    HasCert (fun i j => (z i j : W p s K))
      (fun i a => (finiteProbeShallowMatrix z L h M i a).map Int.cast)
      false none degree radius := by
  let ι : Mon σ r ↪ Mon σ J := shallowMon hr
  let M' : Option I → Matrix (Mon σ J) (Mon σ r) K
    | none => Matrix.of fun c d => if c = ι d then 1 else 0
    | some t => (M t).map Int.cast
  have hm : ∀ c d, M' none c d = if c = ι d then 1 else 0 := by intro c d; rfl
  have eq (i : Option I) (a : Bool) :
      (finiteProbeBlock L h (z i) a J).map (Int.castRingHom K) * M' i =
        (finiteProbeShallowMatrix z L h M i a).map Int.cast := by
    cases i with
    | none =>
      ext c d
      rw [Matrix.mul_apply]
      simp only [hm,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      simp only [Matrix.map_apply,finiteProbeShallowMatrix,finiteProbeBlock,Matrix.of_apply,Int.coe_castRingHom]
      rfl
    | some i => exact (Matrix.map_mul (f := Int.castRingHom K)).symm
  have eq' : (fun i a => (finiteProbeBlock L h (z i) a J).map (Int.castRingHom K) * M' i) =
      (fun i a => (finiteProbeShallowMatrix z L h M i a).map Int.cast) :=
    funext fun i => funext (eq i)
  have result := finiteProbe_certificate_postcompose _ _ none ι M' hm cert
  exact eq' ▸ result

/-- Use the same integer matrices when projecting the coefficients
of the certificate to the prime field. -/
theorem finiteProbe_certificate_shallow_prime {I : Type} [Algebra (ZMod p) K]
    (z : Option I → σ → ℤ) (L : Bool → ℕ) (h : Bool → MvPolynomial σ ℤ)
    {r J : ℕ} (hr : r ≤ J) (M : I → Matrix (Mon σ J) (Mon σ r) ℤ)
    {degree radius : ℝ}
    (cert : HasCert (fun i j => (z i j : W p s K))
      (fun i a => (finiteProbeBlock L h (z i) a J).map Int.cast)
      false none degree radius) :
    HasCert (fun i j => (z i j : W p s (ZMod p)))
      (fun i a => (finiteProbeShallowMatrix z L h M i a).map Int.cast)
      false none degree radius := by
  have shallow := finiteProbe_certificate_shallow z L h hr M cert
  apply finiteProbe_certificate_descend (L := K)
  have hz (i j) :
      W.map (algebraMap (ZMod p) K) (z i j : W p s (ZMod p)) = (z i j : W p s K) :=
    map_intCast (W.map (algebraMap (ZMod p) K)) (z i j)
  have hS (i a) : ((finiteProbeShallowMatrix z L h M i a).map (Int.cast : ℤ → ZMod p)).map
      (algebraMap (ZMod p) K) = (finiteProbeShallowMatrix z L h M i a).map Int.cast := by
    ext v u
    simp only [Matrix.map_apply,map_intCast]
  simpa only [hz,hS] using shallow

#print axioms finiteProbe_certificate_postcompose
#print axioms finiteProbe_certificate_shallow
#print axioms finiteProbe_certificate_shallow_prime
#print axioms finiteProbe_shallow_translations

end
end RadicalMultiplicity
