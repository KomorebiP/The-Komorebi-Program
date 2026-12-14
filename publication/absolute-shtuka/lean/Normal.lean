import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/- Komorebi P. — Normal lattices and comparison at confluence.
   The Witt construction and the cyclotomic source of the congruences
   are established in the text. This file starts at explicit hypotheses. -/
namespace Komorebi.Normal
open Filter Topology

/-- After clearing denominators, agreement to unbounded congruence
    depths at unbounded moduli implies equality in every fixed degree. -/
theorem integralJets (a b : ℕ → ℤ)
    (h : ∀ k N : ℕ, ∃ p : ℕ, N < p ∧ ∀ i ≤ k, (p : ℤ) ∣ (a i - b i)) :
    a = b := by
  funext k
  obtain ⟨p,hp,hp'⟩ := h k (a k - b k).natAbs
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    (hp' k le_rfl) (by simpa only [Int.natAbs_natCast] using hp))

/-- Moduli can depend on the size of the jet. Each coefficient
    has a fixed nonzero common denominator. -/
theorem rationalJets (f g : ℕ → ℚ) (a b d : ℕ → ℤ)
    (hd : ∀ i, (d i : ℚ) ≠ 0)
    (hf : ∀ i, f i * d i = a i) (hg : ∀ i, g i * d i = b i)
    (h : ∀ k N : ℕ, ∃ p : ℕ, N < p ∧ ∀ i ≤ k, (p : ℤ) ∣ (a i - b i)) :
    f = g := by
  have e := integralJets a b h
  funext i
  apply mul_right_cancel₀ (hd i)
  rw [hf i, hg i, e]

noncomputable def H (q : ℝ) : ℝ :=
  if q = 1 then 1 else Real.log q / (q - 1)

theorem posH {q : ℝ} (hq : 0 < q) : 0 < H q := by
  unfold H
  split
  · exact zero_lt_one
  · rename_i hn
    rcases lt_or_gt_of_ne hn with hl | hl
    · exact div_pos_of_neg_of_neg (Real.log_neg hq hl) (sub_neg.mpr hl)
    · exact div_pos (Real.log_pos hl) (sub_pos.mpr hl)

/-- The multiplier follows from the logarithmic relation away from one. -/
theorem multiplier {q r a : ℝ} (hq : 0 < q) (hn : q ≠ 1) (hr : r ≠ 1)
    (he : Real.log r = a * Real.log q) :
    H r / H q = a * (q - 1) / (r - 1) := by
  have hl : Real.log q ≠ 0 :=
    Real.log_ne_zero.mpr ⟨hq.ne', hn, by linarith⟩
  have hq' := sub_ne_zero.mpr hn
  have hr' := sub_ne_zero.mpr hr
  rw [H, H, ite_eq_right hr, ite_eq_right hn, he]
  field_simp

/-- The closed graph has just one scalar over each pair of endpoints
    provided the normalized factors converge there. -/
theorem limitScalar {x y u : ℕ → ℝ} {a b c : ℝ}
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b))
    (hu : Tendsto u atTop (𝓝 c)) (ha : a ≠ 0)
    (h : ∀ n, u n * x n = y n) : c = b / a := by
  apply (eq_div_iff ha).mpr
  have e : (fun n => u n * x n) = y := funext h
  have h' := hu.mul hx
  rw [e] at h'
  exact tendsto_nhds_unique h' hy

def lattice (q z : ℝ) : Prop := ∃ n : ℤ, z = n * H q

theorem anchor (z : ℝ) : lattice 1 z ↔ ∃ n : ℤ, z = n := by
  simp [lattice, H]

theorem transport {q r : ℝ} (hq : 0 < q) (hr : 0 < r) (z : ℝ) :
    lattice r (H r / H q * z) ↔ lattice q z := by
  have hq' := (posH hq).ne'
  have hr' := (posH hr).ne'
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    field_simp at hn
    exact hn.trans (mul_comm _ _)
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    field_simp

theorem isometry {q r : ℝ} (hq : 0 < q) (hr : 0 < r) (z : ℝ) :
    |H r / H q * z| / H r = |z| / H q := by
  have hq' := (posH hq).ne'
  have hr' := (posH hr).ne'
  rw [abs_mul, abs_of_pos (div_pos (posH hr) (posH hq))]
  field_simp

theorem degreeSix (q : ℝ) :
    Real.log ((H q)⁻¹ ^ (15 : ℕ)) = -(15 : ℝ) * Real.log (H q) := by
  rw [Real.log_pow, Real.log_inv]
  norm_num

/-- A sequence of lengths forced to vanish in the limit cannot
    also converge to a positive length at the base point. -/
theorem noContinuousLength (c : ℝ) (hc : 0 < c) (u : ℕ → ℝ)
    (h0 : Tendsto (fun n => (u n)⁻¹) atTop (𝓝 0))
    (he : Tendsto (fun n => (u n)⁻¹ * c) atTop (𝓝 c)) : False := by
  have h := h0.mul (tendsto_const_nhds (x := c))
  rw [zero_mul] at h
  exact hc.ne (tendsto_nhds_unique h he)


section Arithmetic
variable {A : Type*} [CommRing A] {K : ℕ → Type*} [∀ n, CommRing (K n)]
variable (π : ∀ n, A →+* K n) (p : ℕ → ℕ)

/-- The residue fields can be enumerated in any order tending to
    large primes. Use the square constraint at these reductions. -/
def matchesSquare (β : ℕ → A) (b : A) : Prop :=
  ∀ᶠ n in atTop, π n b ^ p n = π n (β n) ^ 2

theorem squareCovariance {β γ : ℕ → A} {b w : A}
    (hb : matchesSquare π p β b)
    (hw : ∀ᶠ n in atTop, π n (γ n) = π n (β n) * π n w ^ p n) :
    matchesSquare π p γ (w ^ 2 * b) := by
  unfold matchesSquare at *
  filter_upwards [hb, hw] with n hn he
  rw [map_mul, map_pow, mul_pow, hn, he, mul_pow, pow_right_comm]
  exact mul_comm _ _

/-- Separation by reductions and injectivity of the residue powers
    are hypotheses. The geometric proof is in the text. -/
theorem squareUnique {β : ℕ → A} {b c : A}
    (sep : ∀ x y : A, (∀ᶠ n in atTop, π n x = π n y) → x = y)
    (inj : ∀ n, Function.Injective (fun x : K n => x ^ p n))
    (hb : matchesSquare π p β b) (hc : matchesSquare π p β c) : b = c := by
  apply sep
  unfold matchesSquare at *
  filter_upwards [hb, hc] with n h₁ h₂
  exact inj n (h₁.trans h₂.symm)

theorem noSquareOnThickening (e : A) (u : Aˣ)
    (he : e ^ 2 = 0) (hne : 2 * e ≠ 0) :
    (1 + e) ^ 2 * (u : A) ≠ (u : A) := by
  intro h
  have heq := congrArg (fun x : A => x * (↑u⁻¹ : A)) h
  change ((1 + e) ^ 2 * (u : A)) * (↑u⁻¹ : A) = (u : A) * (↑u⁻¹ : A) at heq
  rw [mul_assoc, Units.mul_inv, mul_one] at heq
  apply hne
  calc
    2 * e = (1 + e) ^ 2 - 1 - e ^ 2 := by ring
    _ = 0 := by rw [heq, he, sub_self, sub_zero]

/-- The low and high rows require no cancellation on the test algebra. -/
theorem lowWitness (P D S p b : A) (hf : P * D = S) :
    P * (p * D * b) = p * (S * b) := by
  rw [← hf]
  ring

theorem highWitness (P V S p b h : A) (he : P * V * h = p * b) :
    P * (S * V * h) = p * (S * b) := by
  calc
    _ = S * (P * V * h) := by ring
    _ = _ := by rw [he]; ring

/-- Saturation length in the monomial presentation over the special fiber. -/
theorem defectRank (l e s : ℕ) (hl : 1 ≤ l) (hs : s + 1 ≤ e) :
    (l * e - (l * (s + 1) - 1)) + (l - 1) = l * (e - s) := by
  rw [Nat.mul_sub, Nat.mul_add, Nat.mul_one]
  have he := Nat.mul_le_mul_left l hs
  rw [Nat.mul_add, Nat.mul_one] at he
  omega

theorem roundTripLow (P D S p b g l : A)
    (hf : P * D = S) (hg : P * g = p * b) :
    p * D * (l * b) = l * S * g := by
  calc
    _ = l * D * (p * b) := by ring
    _ = l * D * (P * g) := by rw [hg]
    _ = _ := by rw [← hf]; ring

/-- The relation from the coefficient of the last mixed term cannot hold
    for a nonzero nilpotent. No reducedness or field assumption is needed. -/
theorem reverseObstruction (s : A) (p : ℕ) (hp : 2 ≤ p)
    (h : IsNilpotent s) (hs : s ≠ 0) : s ^ p ≠ s := by
  intro he
  obtain ⟨n,hn⟩ := h
  have eq : ∀ m : ℕ, s ^ (p ^ m) = s := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, pow_mul, ih, he]
  have bound : ∀ j : ℕ, j ≤ p ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ m ih =>
      rw [pow_succ]
      have hpos : 0 < p ^ m := pow_pos (by omega) _
      have h₂ := Nat.mul_le_mul_left (p ^ m) hp
      omega
  have ge := bound n
  apply hs
  calc
    s = s ^ (p ^ n) := (eq n).symm
    _ = s ^ (n + (p ^ n - n)) := by rw [Nat.add_sub_of_le ge]
    _ = 0 := by rw [pow_add, hn, zero_mul]

end Arithmetic

end Komorebi.Normal

open Komorebi.Normal
#print axioms integralJets
#print axioms rationalJets
#print axioms posH
#print axioms multiplier
#print axioms limitScalar
#print axioms anchor
#print axioms transport
#print axioms isometry
#print axioms degreeSix
#print axioms noContinuousLength
#print axioms squareCovariance
#print axioms squareUnique
#print axioms noSquareOnThickening
#print axioms lowWitness
#print axioms highWitness
#print axioms defectRank
#print axioms roundTripLow
#print axioms reverseObstruction
