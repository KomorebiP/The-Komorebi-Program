import FiniteFoldedMove
import FiniteShiftedSchedule
import FiniteExpansion

/-! Numerical realization of the finite folded skeleton. -/

namespace RadicalMultiplicity

open OAI.NumberTheory.ABC.Decoder OAI.NumberTheory.ABC.Transport
open OAI.NumberTheory.ABC.Transport.Expansion
open OAI.NumberTheory.ABC.Transport.Hermite
open OAI.NumberTheory.ABC.Effective.Fold
open scoped BigOperators

/-- Finite input shared by all channels and helper labels. -/
structure FiniteSkeletonInput {I : Type} {s q n T X : ℕ} {H a : ℝ}
    (P : PacketSys (G s ℤ)) (ℓ b : I → ℕ) : Prop where
  cutoff : 20000 ≤ X
  height : (2 : ℝ) ^ (X^2) < H
  s_min : 1000 ≤ s
  s_bound : s ≤ X
  word_bound : wordLength s ≤ X
  n_pos : 0 < n
  n_bound : n ≤ X
  q_lower : H / (2 * (n : ℝ)) ≤ q
  T_upper : (T : ℝ) ≤ 2 * (n : ℝ) * q
  aperture_pos : 0 < a
  aperture_upper : a ≤ 1 / 4
  aperture_inv : 1 / a ≤ (X : ℝ)
  strong : P.Strong a q
  dimension : ∀ (p : ℕ) [Fact p.Prime],
    (Fintype.card (P p).V : ℝ) ≤ (X : ℝ) * Fintype.card (P p).B
  prime : ∀ i, (ℓ i).Prime
  prime_lower : ∀ i, Real.exp (-400 * (X : ℝ)) * H ≤ Real.log (ℓ i)
  prime_upper : ∀ i, Real.log (ℓ i) ≤ Real.exp (-399 * (X : ℝ)) * H
  precision_pos : ∀ i, 0 < b i
  precision_upper : ∀ i, (b i : ℝ) ≤ Real.exp (-10 * (X : ℝ)) * T

namespace FiniteSkeletonInput

variable {I : Type} {s q n T X : ℕ} {H a : ℝ} {P : PacketSys (G s ℤ)} {ℓ b : I → ℕ}
variable (C : FiniteSkeletonInput (q := q) (n := n) (T := T) (X := X) (H := H) (a := a) P ℓ b)
include C

private theorem H_pos : 0 < H :=
  (Real.exp_pos _).trans (finiteWitt_height_room C.cutoff C.height)

private theorem growth (u : ℝ) : Real.exp ((10000-u) * (X : ℝ)) ≤ Real.exp (-u * (X : ℝ)) * H := by
  calc
    _ = Real.exp (-u * (X : ℝ)) * Real.exp (10000 * (X : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (finiteWitt_height_room C.cutoff C.height).le (Real.exp_nonneg _)

private theorem q_pos : 0 < q := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr C.n_pos
  exact Nat.cast_pos.mp ((div_pos C.H_pos (by positivity)).trans_le C.q_lower)

private theorem exponential_room : 2 * (X : ℝ)^4 ≤ Real.exp X := by
  have hX : (20000 : ℝ) ≤ X := by exact_mod_cast C.cutoff
  have hX₀ : 0 ≤ (X : ℝ) := Nat.cast_nonneg _
  have hh := Real.pow_div_factorial_le_exp (X : ℝ) hX₀ 6
  norm_num [Nat.factorial] at hh
  have hsq : 1440 ≤ (X : ℝ)^2 := by nlinarith only [hX, sq_nonneg ((X : ℝ) - 20000)]
  refine le_trans ((le_div_iff₀ (by norm_num)).mpr ?_) hh
  nlinarith only [mul_le_mul_of_nonneg_right hsq (pow_nonneg hX₀ 4)]

private theorem floor_small : Real.exp (-(X : ℝ)) ≤ a / (2 * (s : ℝ)^3) := by
  have hs : 0 < (s : ℝ) := Nat.cast_pos.mpr (by have := C.s_min; omega)
  have hsX : (s : ℝ) ≤ X := by exact_mod_cast C.s_bound
  have ha : (1 : ℝ) ≤ X * a := (div_le_iff₀ C.aperture_pos).mp C.aperture_inv
  have hprod : 2 * (s : ℝ)^3 * (X : ℝ) ≤ Real.exp X := calc
    _ ≤ 2 * (X : ℝ)^3 * (X : ℝ) := by gcongr
    _ = 2 * (X : ℝ)^4 := by ring
    _ ≤ _ := C.exponential_room
  have ht := mul_le_mul_of_nonneg_right hprod (Real.exp_nonneg (-(X : ℝ)))
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at ht
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ (X * a) * (Real.exp (-(X : ℝ)) * (2 * (s : ℝ)^3)) := le_mul_of_one_le_left (by positivity) ha
    _ = (2 * (s : ℝ)^3 * X * Real.exp (-(X : ℝ))) * a := by ring
    _ ≤ 1 * a := mul_le_mul_of_nonneg_right ht C.aperture_pos.le
    _ = a := one_mul _

private theorem floor_room : (s : ℝ)^3 ≤ Real.exp (-(X : ℝ)) * q := by
  have hsX : (s : ℝ) ≤ X := by exact_mod_cast C.s_bound
  have hnX : (n : ℝ) ≤ X := by exact_mod_cast C.n_bound
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr C.n_pos
  have hprod : 2 * (n : ℝ) * (s : ℝ)^3 ≤ Real.exp X := calc
    _ ≤ 2 * (X : ℝ) * (X : ℝ)^3 := by gcongr
    _ = 2 * (X : ℝ)^4 := by ring
    _ ≤ _ := C.exponential_room
  calc
    _ ≤ Real.exp X / (2 * (n : ℝ)) := by
      apply (le_div_iff₀ (by positivity)).mpr
      linarith only [hprod]
    _ ≤ (Real.exp (-(X : ℝ)) * H) / (2 * (n : ℝ)) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have h : Real.exp (9999 * (X : ℝ)) ≤ Real.exp (-(X : ℝ)) * H := by
        simpa only [show (10000-1 : ℝ) = 9999 by norm_num, neg_one_mul] using C.growth 1
      exact (Real.exp_le_exp.mpr (by linarith only [Nat.cast_nonneg (α := ℝ) X])).trans h
    _ ≤ _ := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left C.q_lower (Real.exp_nonneg _)

private theorem V_large : 24 * (X : ℝ) ≤ Real.exp (-380 * (X : ℝ)) * H := by
  have hX₀ : 0 ≤ (X : ℝ) := Nat.cast_nonneg _
  exact (show 24 * (X : ℝ) ≤ Real.exp (9620 * (X : ℝ)) by
    linarith only [hX₀, Real.add_one_le_exp (9620 * (X : ℝ))]).trans
    (by simpa only [show (10000-380 : ℝ) = 9620 by norm_num] using C.growth 380)

private theorem trim_le : Real.exp (-380 * (X : ℝ)) * H ≤ Real.exp (-370 * (X : ℝ)) * H :=
  mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [Nat.cast_nonneg (α := ℝ) X])) C.H_pos.le

private theorem bound_prime (i : I) : Real.exp (3 * (X : ℝ)) ≤ ℓ i := by
  apply (Real.le_log_iff_exp_le (Nat.cast_pos.mpr (C.prime i).pos)).mp
  refine (show 3 * (X : ℝ) ≤ Real.exp (9600 * (X : ℝ)) by
    linarith only [Nat.cast_nonneg (α := ℝ) X, Real.add_one_le_exp (9600 * (X : ℝ))]).trans ?_
  have hg : Real.exp (9600 * (X : ℝ)) ≤ Real.exp (-400 * (X : ℝ)) * H := by
    simpa only [show (10000-400 : ℝ) = 9600 by norm_num] using C.growth 400
  exact hg.trans (C.prime_lower i)

private theorem precision_price (i : I) :
    (b i : ℝ) * Real.log (ℓ i) ≤ (q : ℝ) * (Real.exp (-370 * (X : ℝ)) * H) := by
  have hx : (n : ℝ) ≤ X := by exact_mod_cast C.n_bound
  have haux : 2 * (n : ℝ) ≤ Real.exp (39 * (X : ℝ)) := by
    linarith only [Nat.cast_nonneg (α := ℝ) X, hx, Real.add_one_le_exp (39 * (X : ℝ))]
  have hln : 0 ≤ Real.log (ℓ i) := Real.log_nonneg
    (by exact_mod_cast (show 1 ≤ ℓ i by have := (C.prime i).pos; omega))
  calc
    _ ≤ (Real.exp (-10 * (X : ℝ)) * T) * (Real.exp (-399 * (X : ℝ)) * H) :=
      mul_le_mul (C.precision_upper i) (C.prime_upper i) hln (by positivity)
    _ ≤ (Real.exp (-10 * (X : ℝ)) * (2 * (n : ℝ) * q)) * (Real.exp (-399 * (X : ℝ)) * H) := by
      have := C.H_pos; gcongr; exact C.T_upper
    _ = 2 * (n : ℝ) * q * (Real.exp (-409 * (X : ℝ)) * H) := by
      rw [show -409 * (X : ℝ) = -10 * X + -399 * X by ring, Real.exp_add]; ring
    _ ≤ Real.exp (39 * (X : ℝ)) * q * (Real.exp (-409 * (X : ℝ)) * H) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right haux (Nat.cast_nonneg _))
        (by have := C.H_pos; positivity)
    _ = _ := by
      rw [show -370 * (X : ℝ) = 39 * X + -409 * X by ring, Real.exp_add]; ring

private theorem slots {τ : ℝ} (hlo : Real.exp (-(X : ℝ)) ≤ τ) (hhi : τ ≤ a / (2 * (s : ℝ)^3)) :
    ∃ m ν : ℕ, 0 < m ∧ 0 < ν ∧ Fits s a τ q m ν ∧
      (q : ℝ) * Real.exp (-(X : ℝ)) / 2 ≤ ν ∧
      (m : ℝ) ≤ Real.exp (3 * (X : ℝ)) ∧ (m : ℝ) ≤ 12 * (s : ℝ)^2 / τ^2 ∧
      (m : ℝ) * ν ≤ 3 * q * Real.exp X ∧ ν ≤ q := by
  have hs₂ : 2 ≤ s := (by decide : 2 ≤ 1000).trans C.s_min
  have hX₂ : (2 : ℝ) ≤ X := by exact_mod_cast (show 2 ≤ X by have := C.cutoff; omega)
  have room := C.floor_room.trans (mul_le_mul_of_nonneg_right hlo (Nat.cast_nonneg (α := ℝ) q))
  obtain ⟨m, ν, hm, hν, fit, low, hnodes, hnodes', count⟩ :=
    finiteTransport_choose_slots hs₂ C.aperture_pos C.aperture_upper hX₂ hlo hhi room
  have hτ₁ : τ ≤ 1 := by
    have hs₁ : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
    have hd : 1 ≤ 2 * (s : ℝ)^3 := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hs₁)
    exact hhi.trans ((div_le_self C.aperture_pos.le hd).trans (C.aperture_upper.trans (by norm_num)))
  refine ⟨m, ν, hm, hν, fit, low, hnodes, hnodes'.trans ?_, ?_, ?_⟩
  · exact div_le_div_of_nonneg_right (by
      nlinarith only [one_le_pow₀ (show (1 : ℝ) ≤ s by exact_mod_cast (show 1 ≤ s by omega)) (n := 2)])
      (by positivity)
  · refine count.trans ?_
    calc
      _ ≤ (3 * (q : ℝ)) / Real.exp (-(X : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hlo
      _ = _ := by rw [Real.exp_neg, div_inv_eq_mul]
  · exact_mod_cast (fit.many.trans (mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) q) hτ₁))

/-- A uniform helper charge for any single Hermite layer at this cutoff.
It also covers the elementary moves inside the buffer. -/
theorem layer_price {m ν : ℕ} (hm : 0 < m) (hν : 0 < ν) (hνq : ν ≤ q)
    (hmX : (m : ℝ) ≤ Real.exp (3 * (X : ℝ))) (hmν : (m : ℝ) * ν ≤ 3 * q * Real.exp X)
    {U : ℝ} (hU : U ≤ Real.exp (-370 * (X : ℝ)) * H) :
    let W := Real.exp (-370 * (X : ℝ)) * H
    10 * (m : ℝ) * ν * Real.log (2 + m + Real.exp U) + (Real.log m + Real.log ν + (q : ℝ) * W) ≤
      64 * (q : ℝ) * (Real.exp (-369 * (X : ℝ)) * H) := by
  intro W
  have hW : 24 * (X : ℝ) ≤ W := C.V_large.trans C.trim_le
  have hX₂ : (2 : ℝ) ≤ X := by exact_mod_cast (show 2 ≤ X by have := C.cutoff; omega)
  have hW₀ : 0 ≤ W := by linarith only [hW, hX₂]
  have hn : (m : ℝ) ≤ Real.exp W := hmX.trans (Real.exp_le_exp.mpr (by linarith only [hW, hX₂]))
  have hlog : Real.log (2 + (m : ℝ) + Real.exp U) ≤ 2 * W := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    have hFour : 4 ≤ Real.exp W := by linarith only [hW, hX₂, Real.add_one_le_exp W]
    calc
      _ ≤ 4 * Real.exp W := by linarith only [hn, Real.exp_le_exp.mpr hU, hFour]
      _ ≤ Real.exp W * Real.exp W := mul_le_mul_of_nonneg_right hFour (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hlogm : Real.log m ≤ W := by
    have hh := Real.log_le_log (Nat.cast_pos.mpr hm) hmX
    rw [Real.log_exp] at hh
    linarith only [hh, hW, hX₂]
  have hlogν : Real.log ν ≤ (q : ℝ) := by
    have hv : (0 : ℝ) < ν := Nat.cast_pos.mpr hν
    have hvq : (ν : ℝ) ≤ q := by exact_mod_cast hνq
    linarith only [Real.log_le_sub_one_of_pos hv, hvq]
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast C.q_pos
  have hExp : 1 ≤ Real.exp (X : ℝ) := Real.one_le_exp (Nat.cast_nonneg _)
  have hexp : Real.exp X * W = Real.exp (-369 * (X : ℝ)) * H := by
    dsimp [W]; rw [← mul_assoc, ← Real.exp_add, show (X : ℝ) + -370 * X = -369 * X by ring]
  rw [← hexp]
  have h₁ := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 10 * (m : ℝ) * ν by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hmν (show 0 ≤ W by exact hW₀)
  have h₃ := mul_le_mul_of_nonneg_right hq hW₀
  have h₄ := mul_le_mul_of_nonneg_right (show 1 ≤ W by linarith only [hW, hX₂]) (Nat.cast_nonneg (α := ℝ) q)
  have h₅ := mul_le_mul_of_nonneg_right hExp (show 0 ≤ (q : ℝ) * W by positivity)
  have h₆ : 0 ≤ (q : ℝ) * Real.exp X * W := by positivity
  nlinarith only [h₁, h₂, h₃, h₄, h₅, h₆, hlogm, hlogν]

/-- The pad's leakage allowance. It uses the aperture floor for each
letter and the actual bound on the number of letters. -/
noncomputable def finitePadLeak (s X : ℕ) (a L : ℝ) : ℝ :=
  let d := Real.exp (-L / (16 * (s : ℝ)))
  (wordLength s : ℝ) * (10 * (s : ℝ)^3 * Real.exp (-(X : ℝ)) / a +
    Real.exp (-8 * (X : ℝ)) + 4 * d) + 2 * d

/-- Instantiate the buffer at the cutoff. The same repeated box provides
every helper repair and every boundary match needed by the skeleton. -/
theorem make_pad [NeZero s] {L : ℝ} (hL : Real.exp (-300 * (X : ℝ)) * H ≤ L) :
    let V := Real.exp (-380 * (X : ℝ)) * H
    let F := (wordLength s : ℝ) * (64 * (q : ℝ) * (Real.exp (-369 * (X : ℝ)) * H))
    let d := Real.exp (-L / (16 * (s : ℝ)))
    ∃ m ν : ℕ, 0 < m ∧ 0 < ν ∧ (m : ℝ) * ν ≤ 3 * q * Real.exp X ∧
      (∀ {x}, Tiny V x → Match (fun j : Box s L × Slot m ν => j.1.val) (fun j => j.1.val * x) d) ∧
      ∀ i {x y}, Tiny V x → Tiny V y → reduceHom s (ℓ i) x = reduceHom s (ℓ i) y →
        IdTrip P (ℓ i ^ b i) (fun j : Box s L × Slot m ν => j.1.val * x)
          (fun j => j.1.val * y) F (finitePadLeak s X a L) := by
  intro V F d
  obtain ⟨m, ν, hm, hν, fit, low, hnodes, _, hcard, hνq⟩ :=
    C.slots le_rfl C.floor_small
  let W := Real.exp (-370 * (X : ℝ)) * H
  have hW : (m : ℝ) ≤ Real.exp W :=
    hnodes.trans (Real.exp_le_exp.mpr (by
      have hh := C.V_large.trans C.trim_le
      linarith only [hh, Nat.cast_nonneg (α := ℝ) X]))
  refine ⟨m, ν, hm, hν, hcard, ?_, ?_⟩
  · intro x hx
    obtain ⟨hl, hsize, hx', _⟩ :=
      finiteBuffer_clearance C.cutoff C.s_min C.s_bound C.word_bound C.height hL hx hx
    exact finiteBuffer_match (J := Slot m ν) C.s_min hl hsize hx'
  · intro i x y hx hy same
    have hlarge : m ≤ ℓ i := Nat.cast_le.mp (hnodes.trans (C.bound_prime i))
    have r := finiteFolded_buffer fit C.strong hm hν C.s_min C.s_bound C.word_bound C.n_bound
      C.cutoff C.height hL C.dimension le_rfl (Nat.cast_nonneg _) le_rfl C.q_pos C.T_upper low hW
      (C.precision_pos i) (C.prime i) hlarge (C.precision_upper i) (C.precision_price i) hx hy same
    exact r.mono (mul_le_mul_of_nonneg_left (C.layer_price hm hν hνq hnodes hcard le_rfl) (Nat.cast_nonneg _)) le_rfl

set_option maxHeartbeats 1000000 in
/-- Starting from the finite simulation input, construct the entire
folded expansion using the pad repair. The height charges distinguish
the target from the uniform helper bound. -/
theorem folded_skeleton [NeZero s] {B : Type} [Fintype B] (pad : B → G s ℤ)
    {A L R F δ : ℝ} (hs : 10^6 ≤ s) (hsR : (s : ℝ) ≤ R) (haR : 1 / a ≤ R)
    (hA : R^8 ≤ A) (hL : A ≤ L) (j : ℕ) (hδ : 0 ≤ δ)
    (repair : ∀ i {x y}, Tiny (Real.exp (-380 * (X : ℝ)) * H) x →
      Tiny (Real.exp (-380 * (X : ℝ)) * H) y → reduceHom s (ℓ i) x = reduceHom s (ℓ i) y →
      IdTrip P (ℓ i ^ b i) (fun r => pad r * x) (fun r => pad r * y) F δ) :
    let Y := level (s : ℝ) L j
    let Q (i : I) := ℓ i ^ b i
    let K : ℝ := wordLength s
    let helper := 64 * (q : ℝ) * (Real.exp (-369 * (X : ℝ)) * H)
    let floorLeak := Real.exp ((s : ℝ)^2) * (10 * (s : ℝ)^3 / a) * Real.exp (-(X : ℝ))
    ∃ N : ℕ, Real.log N ≤ 100 * (s : ℝ)^4 * Y + (j : ℝ) * Real.log q ∧
      (finiteFoldedRouting P Q (finiteFoldedEncoding ℓ pad)).Shuttle
      (fun g : Box s L => g.val) (fun g : Box s Y => g.val)
      (fun i => i.elim ((q : ℝ) * Y * Real.exp (A / 32)) (fun _ => (j : ℝ) * K * (F + helper + F)))
      (Real.exp (-A / (64 * (s : ℝ))) + (j : ℝ) * floorLeak +
        (j : ℝ) * K * (δ + Real.exp (-8 * (X : ℝ)) + δ)) N := by
  intro Y Q K helper floorLeak
  let η := Real.exp (-(X : ℝ))
  let V := Real.exp (-380 * (X : ℝ)) * H
  let W := Real.exp (-370 * (X : ℝ)) * H
  let fee (i : Option I) := i.elim 0 (fun _ => F)
  have hs' : (10^6 : ℝ) ≤ s := by exact_mod_cast hs
  have hσ₀ : η ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [Nat.cast_nonneg (α := ℝ) X])
  obtain ⟨σ, budgetH, budgetE, budget, lower, sumH, sumE⟩ :=
    finiteTransport_shifted_schedule_with_floor hs' C.aperture_pos hsR haR hA hL j
      (Real.exp_nonneg _) hσ₀ C.floor_small
  let τ (i : ℕ) := if i < j then σ i else η
  have bounds (i : ℕ) : η ≤ τ i ∧ τ i ≤ a / (2 * (s : ℝ)^3) := by
    by_cases hi : i < j
    · have hh : τ i = σ i := by simp [τ, hi]
      rw [hh]
      exact ⟨(lower i hi).1, (budget i hi).small⟩
    · have hh : τ i = η := by simp [τ, hi]
      rw [hh]
      exact ⟨le_rfl, C.floor_small⟩
  choose m ν hm hν fit low hnodes hnodes' hcard hνq using fun i => C.slots (bounds i).1 (bounds i).2
  let J (i : ℕ) := Slot (m i) (ν i)
  let _ (i : ℕ) : Fintype (J i) := inferInstanceAs (Fintype (Fin (m i) × Fin (ν i)))
  let _ (i : ℕ) : Nonempty (J i) := ⟨⟨⟨0, hm i⟩, ⟨0, hν i⟩⟩⟩
  let node (i : ℕ) (z : J i) := (z.1.val : ℤ)
  let u := level (s : ℝ) L
  let ht (i : ℕ) := finiteFoldedCharge (m i) (ν i) (u i) V ((q : ℝ) * W) fee
  let e (i : ℕ) := δ + (10 * (s : ℝ)^3 * τ i / a + Real.exp (-8 * (X : ℝ))) + δ
  have hsV : 8 * (s : ℝ) ≤ V := by
    have h := C.V_large
    have hX : (s : ℝ) ≤ X := by exact_mod_cast C.s_bound
    linarith only [h, hX, Nat.cast_nonneg (α := ℝ) X]
  have hV : 8 ≤ V := by
    have h := C.V_large
    have hX : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by have := C.cutoff; omega)
    linarith only [h, hX]
  have modulus (i : I) : ((ℓ i ^ s : ℕ) : ℝ) ≤ Real.exp (V / 8) :=
    (finiteFolded_helper_room C.cutoff C.s_bound (C.prime i).pos C.height (C.prime_upper i)).2.2.2
  have htiny (i : ℕ) : (m i : ℝ) ≤ Real.exp (V / 8) :=
    (hnodes i).trans (Real.exp_le_exp.mpr (by have := C.V_large; linarith))
  have line (i : ℕ) (hi : i < j) :
      Lines (finiteFoldedRouting P Q (finiteFoldedEncoding ℓ pad)) (node i) (u i) (ht i) (e i) := by
    have offsets : (m i : ℝ) ≤ Real.exp (u i / 4) := by
      refine (hnodes' i).trans ?_
      simpa [τ, hi] using (budget i hi).offsets
    exact finiteFolded_lines (fit i) C.strong (hm i) (hν i) ℓ b C.precision_pos C.prime
      (fun k => Nat.cast_le.mp ((hnodes i).trans (C.bound_prime k))) C.dimension
      le_rfl (by exact_mod_cast C.cutoff) (Nat.cast_nonneg _) le_rfl (by exact_mod_cast C.n_bound)
      C.q_pos C.T_upper C.precision_upper (low i) C.precision_price hV hsV modulus offsets (htiny i)
      le_rfl hδ repair
  have hL' : (s : ℝ)^4 ≤ L := by
    have hs1 : (1 : ℝ) ≤ s := by linarith only [hs']
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hsR _).trans
      ((pow_le_pow_right₀ (hs1.trans hsR) (by decide : 4 ≤ 8)).trans (hA.trans hL))
  have shuttle := finiteFolded_path (L := L) C.s_min hL' j node ht e line
  have size (i : ℕ) (hi : i < j) : Real.log (Fintype.card (J i)) ≤ u i / 4 + Real.log q := by
    have offset : (m i : ℝ) ≤ Real.exp (u i / 4) := (hnodes' i).trans
      (by simpa [τ, hi] using (budget i hi).offsets)
    have a₁ := Real.log_le_log (Nat.cast_pos.mpr (hm i)) offset
    rw [Real.log_exp] at a₁
    have a₂ := Real.log_le_log (Nat.cast_pos.mpr (hν i)) (by exact_mod_cast hνq i : (ν i : ℝ) ≤ q)
    change Real.log ((Fintype.card (Fin (m i) × Fin (ν i)) : ℕ) : ℝ) ≤ _
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul,
      Real.log_mul (Nat.cast_ne_zero.mpr (hm i).ne') (Nat.cast_ne_zero.mpr (hν i).ne')]
    exact add_le_add a₁ a₂
  refine ⟨_, finiteExpansion_product_bound C.s_min hL' j size, shuttle.mono ?_ ?_⟩
  · intro z
    rw [Finset.sum_apply]
    cases z with
    | none =>
      have hstep (i : ℕ) (hi : i ∈ Finset.range j) :
          (wordLength s • ht i) none ≤ (q : ℝ) * budgetH i := by
        have hi' := Finset.mem_range.mp hi
        have hh := (budget i hi').height (Nat.cast_nonneg (α := ℝ) (wordLength s)) (boxTheorems.wordLength_le C.s_min)
          (Nat.cast_nonneg (α := ℝ) q) (Nat.cast_nonneg (α := ℝ) (m i)) (Nat.cast_nonneg (α := ℝ) (ν i))
          (by simpa [τ, hi'] using hnodes' i) (by simpa [τ, hi'] using (fit i).many)
        simpa only [ht, finiteFoldedCharge, Pi.smul_apply, nsmul_eq_mul, Pi.add_apply, fee, Option.elim,
          zero_add, add_zero, charge] using hh
      calc
        _ ≤ ∑ i ∈ Finset.range j, (q : ℝ) * budgetH i := Finset.sum_le_sum hstep
        _ ≤ _ := by
          rw [← Finset.mul_sum, mul_assoc]
          exact mul_le_mul_of_nonneg_left sumH (Nat.cast_nonneg _)
    | some i =>
      have hstep (k : ℕ) :
          (wordLength s • ht k) (some i) ≤ K * (F + helper + F) := by
        have hv : V / 8 ≤ W := (div_le_self (by have := C.V_large; positivity) (by norm_num)).trans C.trim_le
        have hh := C.layer_price (hm k) (hν k) (hνq k) (hnodes k) (hcard k) hv
        simp only [ht, finiteFoldedCharge, Pi.smul_apply, nsmul_eq_mul, Pi.add_apply, fee, Option.elim, K]
        exact mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add_right hh _) _) (Nat.cast_nonneg _)
      calc
        _ ≤ ∑ _k ∈ Finset.range j, K * (F + helper + F) :=
          Finset.sum_le_sum fun k _ => hstep k
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]; rfl
  · let extra := K * (δ + Real.exp (-8 * (X : ℝ)) + δ)
    have hstep (i : ℕ) (hi : i ∈ Finset.range j) :
        (wordLength s : ℝ) * (strip s (u i) + e i + strip s (u i)) + strip s (u i) ≤ budgetE i + extra := by
      have hi' := Finset.mem_range.mp hi
      have hh := (budget i hi').leakage (Nat.cast_nonneg (α := ℝ) (wordLength s))
        (boxTheorems.wordLength_le C.s_min)
      dsimp [extra, K, e, u]
      rw [show τ i = σ i by simp [τ, hi']]
      unfold Expansion.fee at hh
      nlinarith only [hh]
    calc
      _ ≤ ∑ i ∈ Finset.range j, (budgetE i + extra) := Finset.sum_le_sum hstep
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [mul_assoc (j : ℝ) K]
        exact add_le_add_left sumE _

#print axioms FiniteSkeletonInput.floor_small
#print axioms FiniteSkeletonInput.floor_room
#print axioms FiniteSkeletonInput.precision_price
#print axioms FiniteSkeletonInput.layer_price
#print axioms FiniteSkeletonInput.make_pad
#print axioms FiniteSkeletonInput.folded_skeleton

private theorem start_small {L : ℝ} (hL₀ : 0 ≤ L) (hL : L ≤ 2 * Real.exp (-388 * (X : ℝ)) * H)
    (x : Box s L) :
    Tiny ((Real.exp (-380 * (X : ℝ)) * H) / 8) x.val := by
  let V := (Real.exp (-380 * (X : ℝ)) * H)
  have hV₀ : 0 ≤ V := by have := C.H_pos; dsimp [V]; positivity
  have hsX : (s : ℝ) ≤ X := by exact_mod_cast C.s_bound
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by have := C.cutoff; omega)
  have hr : 16 * (s : ℝ) ≤ Real.exp (8 * (X : ℝ)) := by
    have h := Real.pow_div_factorial_le_exp (8 * (X : ℝ)) (by positivity) 2
    norm_num [Nat.factorial] at h
    nlinarith only [h, hsX, hx, mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α := ℝ) X)]
  have he : Real.exp (8 * (X : ℝ)) * (Real.exp (-388 * (X : ℝ)) * H) = V := by
    dsimp [V]
    rw [← mul_assoc, ← Real.exp_add, show 8 * (X : ℝ) + -388 * X = -380 * X by ring]
  refine Tiny.of_entry (div_nonneg hV₀ (by norm_num)) fun r => ?_
  rw [Box.entry_val, Int.cast_natCast, abs_of_nonneg (by positivity)]
  refine (x.coord_lt r).le.trans (Real.exp_le_exp.mpr ?_)
  have hH := C.H_pos
  have step : (r.step : ℝ) ≤ s := by exact_mod_cast r.step_le
  calc
    _ ≤ (s : ℝ) * (2 * Real.exp (-388 * (X : ℝ)) * H) :=
      mul_le_mul step hL hL₀ (Nat.cast_nonneg _)
    _ ≤ V / 8 := by
      have hh := mul_le_mul_of_nonneg_right hr
        (show 0 ≤ Real.exp (-388 * (X : ℝ)) * H by positivity)
      rw [he] at hh
      nlinarith only [hh]

/-- Construct one pad and one skeleton for every channel. A supplied
admissible central shift yields congruent transports of the repeated
pad. The estimates are uniform in the shifts. -/
theorem central_skeleton [NeZero s] {A L Lb R : ℝ}
    (hs : 10^6 ≤ s) (hsR : (s : ℝ) ≤ R) (haR : 1 / a ≤ R)
    (hA : R^8 ≤ A) (hL : A ≤ L) (hSk : L ≤ 2 * Real.exp (-388 * (X : ℝ)) * H)
    (hbL : Real.exp (-300 * (X : ℝ)) * H ≤ Lb) (j : ℕ) :
    let Y := level (s : ℝ) L j
    let K : ℝ := wordLength s
    let helper := 64 * (q : ℝ) * (Real.exp (-369 * (X : ℝ)) * H)
    let fee (i : Option I) := i.elim 0 (fun _ => K * helper)
    let h (i : Option I) := i.elim ((q : ℝ) * Y * Real.exp (A / 32))
      (fun _ => (j : ℝ) * K * (K * helper + helper + K * helper))
    let δ := finitePadLeak s X a Lb
    let d := Real.exp (-Lb / (16 * (s : ℝ)))
    let e := Real.exp (-A / (64 * (s : ℝ))) + (j : ℝ) *
      (Real.exp ((s : ℝ)^2) * (10 * (s : ℝ)^3 / a) * Real.exp (-(X : ℝ))) +
        (j : ℝ) * K * (δ + Real.exp (-8 * (X : ℝ)) + δ)
    ∃ m ν D : ℕ, 0 < m ∧ 0 < ν ∧ 0 < D ∧ (m : ℝ) * ν ≤ 3 * q * Real.exp X ∧
      Real.log D ≤ 100 * (s : ℝ)^4 * Y + (j : ℝ) * Real.log q ∧
      ∀ y : Option I → ℤ, |(y none : ℝ)| ≤ Real.exp (Y / 2) →
        (∀ i, |(y (some i) : ℝ)| ≤ Real.exp (Real.exp (-389 * (X : ℝ)) * H)) →
        (∀ i, (ℓ i : ℤ)^s ∣ y none - y (some i)) →
        FamilyTrip P (fun i => ℓ i ^ b i)
          (fun _ (r : Fin D × (Box s Lb × Slot m ν)) => r.2.1.val)
          (fun i r => central s (y i) * r.2.1.val)
          (fee + (h + h) + fee) ((d + δ) + (e + Real.exp (-Y / (16 * (s : ℝ))) + e) + (δ + d)) := by
  intro Y K helper fee h δ d e
  obtain ⟨m, ν, hm, hν, hcard, matching, repair⟩ := C.make_pad hbL
  have hδ : 0 ≤ δ := by
    have := C.aperture_pos
    dsimp [δ, finitePadLeak]
    positivity
  let pad (r : Box s Lb × Slot m ν) := r.1.val
  obtain ⟨D, logD, outward⟩ := C.folded_skeleton pad hs hsR haR hA hL j hδ repair
  refine ⟨m, ν, D, hm, hν, outward.pos, hcard, logD, ?_⟩
  intro y hy hhelper hmod
  let V := Real.exp (-380 * (X : ℝ)) * H
  have hV := C.V_large
  have hV₀ : 0 ≤ V := (by positivity : 0 ≤ 24 * (X : ℝ)).trans hV
  have hs₁ : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have hL₀ := (pow_nonneg (show 0 ≤ R from (zero_le_one.trans hs₁).trans hsR) 8).trans (hA.trans hL)
  have hL' : (s : ℝ)^4 ≤ L := (pow_le_pow_left₀ (Nat.cast_nonneg _) hsR _).trans
    ((pow_le_pow_right₀ (hs₁.trans hsR) (by decide : 4 ≤ 8)).trans (hA.trans hL))
  have hY : (s : ℝ)^4 ≤ Y := hL'.trans
    (le_mul_of_one_le_left hL₀ (one_le_pow₀ (le_add_of_nonneg_right (by positivity))))
  have mod (i : I) : (y none : ZMod (ℓ i ^ s)) = (y (some i) : ZMod (ℓ i ^ s)) := by
    rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_pow]
    exact hmod i
  have small (x : Box s L) : Tiny V x.val := (C.start_small hL₀ hSk x).mono (by linarith only [hV₀])
  have endSmall (i : I) (x : Box s L) : Tiny V (central s (y (some i)) * x.val) := by
    have he : Real.exp (-389 * (X : ℝ)) * H ≤ V / 8 := by
      have hX : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by have := C.cutoff; omega)
      have h8 : 8 ≤ Real.exp (9 * (X : ℝ)) := by linarith only [hX, Real.add_one_le_exp (9 * (X : ℝ))]
      have hprod := mul_le_mul_of_nonneg_right h8
        (by have := C.H_pos; positivity : 0 ≤ Real.exp (-389 * (X : ℝ)) * H)
      have heq : Real.exp (9 * (X : ℝ)) * (Real.exp (-389 * (X : ℝ)) * H) = V := by
        dsimp [V]
        rw [← mul_assoc, ← Real.exp_add, show 9 * (X : ℝ) + -389 * X = -380 * X by ring]
      rw [heq] at hprod
      nlinarith only [hprod]
    have ht : Tiny (V / 8) (central s (y (some i))) :=
      Tiny.central (s := s) (div_nonneg hV₀ (by norm_num)) ((hhelper i).trans (Real.exp_le_exp.mpr he))
    have hxs := ht.mul (C.start_small hL₀ hSk x)
    have hsX : (s : ℝ) ≤ X := by exact_mod_cast C.s_bound
    exact hxs.mono (by linarith only [hV, hsX, hV₀])
  have modulus (i : I) :
      ((ℓ i ^ s : ℕ) : ℝ) ≤ Real.exp V := (finiteFolded_helper_room C.cutoff C.s_bound
        (C.prime i).pos C.height (C.prime_upper i)).2.2.2.trans
          (Real.exp_le_exp.mpr (by linarith only [hV₀]))
  exact finiteFolded_transport_pad outward C.s_min hY y hy mod (fun i => (C.prime i).pos)
    hV₀ modulus le_rfl hδ small endSmall (fun x => matching (small x)) repair

#print axioms FiniteSkeletonInput.central_skeleton

end FiniteSkeletonInput
end RadicalMultiplicity
