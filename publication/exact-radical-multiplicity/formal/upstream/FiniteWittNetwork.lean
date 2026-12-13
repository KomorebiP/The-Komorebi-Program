import FiniteSkeleton
import FiniteNetworkAssembly

/-! The actual common-list network at finite packet degree. -/

namespace RadicalMultiplicity

open OAI.NumberTheory.ABC.Decoder OAI.NumberTheory.ABC.Transport
open OAI.NumberTheory.ABC.Transport.Expansion
open OAI.NumberTheory.ABC.Transport.Hermite
open OAI.NumberTheory.ABC.Effective.Fold
open scoped BigOperators

/-- Common input and output masks, the initial transport, and the
individual translated legs. The numerical allowances are parameters. -/
structure FiniteWittNetwork {I J : Type} {s : ℕ} [NeZero s]
    (P : PacketSys (G s ℤ)) (Q : I → ℕ) (y : Option I → J → ℤ)
    (L U hVia eVia eLeg : ℝ) (hLeg : Option I → ℝ) where
  D : Type
  [finiteD : Fintype D]
  [nonemptyD : Nonempty D]
  minus : D → Box s L
  plus : D → Box s U
  evenMinus : EvenFibers minus
  evenPlus : EvenFibers plus
  via : Matrix D D ℤ
  leg : Option I → J → Matrix D D ℤ
  goodVia : Good P (fun d => (minus d).val) (fun d => (plus d).val) via hVia eVia
  goodLeg (i : Option I) (j : J) : Good P (fun d => (plus d).val)
    (fun d => central s (y i j) * (plus d).val) (leg i j) (hLeg i) eLeg
  congruence (i : I) (j : J) : red (Q i) (leg (some i) j) = red (Q i) (leg none j)

attribute [instance] FiniteWittNetwork.finiteD FiniteWittNetwork.nonemptyD

private def FiniteWittNetwork.enlarge_leakage {I J : Type} {s : ℕ} [NeZero s]
    {P : PacketSys (G s ℤ)} {Q : I → ℕ} {y : Option I → J → ℤ}
    {L U hVia eVia eLeg eVia' eLeg' : ℝ} {hLeg : Option I → ℝ}
    (N : FiniteWittNetwork P Q y L U hVia eVia eLeg hLeg)
    (hv : eVia ≤ eVia') (he : eLeg ≤ eLeg') :
    FiniteWittNetwork P Q y L U hVia eVia' eLeg' hLeg where
  D := N.D
  minus := N.minus
  plus := N.plus
  evenMinus := N.evenMinus
  evenPlus := N.evenPlus
  via := N.via
  leg := N.leg
  goodVia := N.goodVia.mono le_rfl hv
  goodLeg i j := (N.goodLeg i j).mono le_rfl he
  congruence := N.congruence

set_option maxHeartbeats 1000000 in
/-- Realize the initial and outward expansions and the folded central
transport at the same degree. The stated bound counts the logarithms
of the three path products and the single buffer repetition. -/
theorem finiteWitt_network {I J : Type} {s q n T X : ℕ} [NeZero s] {H a : ℝ}
    {P : PacketSys (G s ℤ)} {ℓ b : I → ℕ}
    (C : FiniteSkeletonInput (q := q) (n := n) (T := T) (X := X) (H := H) (a := a) P ℓ b)
    {L Lsk R : ℝ} (hs : 10^6 ≤ s) (hsR : (s : ℝ) ≤ R) (haR : 1 / a ≤ R)
    (hL : R^8 ≤ L) (j₁ j₂ j₃ : ℕ)
    (hU : level (s : ℝ) L j₁ ≤ X) (hUH : level (s : ℝ) L j₁ ≤ H)
    (hLb : level (s : ℝ) (level (s : ℝ) L j₁) j₂ ≤ H)
    (hbL : Real.exp (-300 * (X : ℝ)) * H ≤ level (s : ℝ) (level (s : ℝ) L j₁) j₂)
    (hsk : level (s : ℝ) L j₁ ≤ Lsk) (hsk' : Lsk ≤ 2 * Real.exp (-388 * (X : ℝ)) * H)
    (y : Option I → J → ℤ)
    (target : ∀ j, |(y none j : ℝ)| ≤ Real.exp (level (s : ℝ) Lsk j₃ / 2))
    (helpers : ∀ i j, |(y (some i) j : ℝ)| ≤ Real.exp (Real.exp (-389 * (X : ℝ)) * H))
    (cong : ∀ i j, (ℓ i : ℤ)^s ∣ y none j - y (some i) j) :
    let u := level (s : ℝ) L j₁
    let Lb := level (s : ℝ) u j₂
    let Y := level (s : ℝ) Lsk j₃
    let K : ℝ := wordLength s
    let helper := 64 * (q : ℝ) * (Real.exp (-369 * (X : ℝ)) * H)
    let fee (i : Option I) := i.elim 0 (fun _ => K * helper)
    let h (i : Option I) := i.elim ((q : ℝ) * Y * Real.exp (u / 32))
      (fun _ => (j₃ : ℝ) * K * (K * helper + helper + K * helper))
    let δ := FiniteSkeletonInput.finitePadLeak s X a Lb
    let d := Real.exp (-Lb / (16 * (s : ℝ)))
    let e := Real.exp (-u / (64 * (s : ℝ))) + (j₃ : ℝ) *
      (Real.exp ((s : ℝ)^2) * (10 * (s : ℝ)^3 / a) * Real.exp (-(X : ℝ))) +
        (j₃ : ℝ) * K * (δ + Real.exp (-8 * (X : ℝ)) + δ)
    let outerH := (q : ℝ) * Lb * Real.exp (u / 32)
    let outerE := Real.exp (-u / (64 * (s : ℝ)))
    let legH (i : Option I) := outerH + (fee + (h + h) + fee) i + outerH
    let legE := outerE + ((d + δ) + (e + Real.exp (-Y / (16 * (s : ℝ))) + e) + (δ + d)) + outerE
    ∃ N : FiniteWittNetwork P (fun i => ℓ i ^ b i) y L u
      ((q : ℝ) * u * Real.exp (L / 32)) (Real.exp (-L / (64 * (s : ℝ)))) legE legH,
      Real.log (Fintype.card N.D) ≤
        100 * (s : ℝ)^4 * (u + Lb + Y) + 4 * (s : ℝ)^3 * Lb +
          3 * (X : ℝ) + ((j₁ : ℝ) + j₂ + j₃ + 1) * Real.log q := by
  intro u Lb Y K helper fee h δ d e outerH outerE legH legE
  have hs₁ : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have hL₀ : 0 ≤ L := (pow_nonneg (zero_le_one.trans (hs₁.trans hsR)) _).trans hL
  have huL : L ≤ u :=
    le_mul_of_one_le_left hL₀ (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
  have hu := hL.trans huL
  obtain ⟨m, first, hmLog⟩ := finiteExpansion_shifted_at_cutoff C.cutoff C.n_pos hs C.n_bound C.s_bound
    C.height C.q_lower C.aperture_pos C.aperture_upper hsR haR hL le_rfl (huL.trans hU) j₁ hUH P C.strong
  obtain ⟨k, outer, hkLog⟩ := finiteExpansion_shifted_at_cutoff C.cutoff C.n_pos hs C.n_bound C.s_bound
    C.height C.q_lower C.aperture_pos C.aperture_upper hsR haR hu le_rfl hU j₂ hLb P C.strong
  obtain ⟨mb, νb, D, hmb, hνb, hD, hcard, hDLog, middle⟩ :=
    C.central_skeleton hs hsR haR hu hsk hsk' hbL j₃
  let B := Fin D × (Box s Lb × Slot mb νb)
  let _ : NeZero D := ⟨hD.ne'⟩
  let _ : Nonempty (Fin mb) := ⟨⟨0, hmb⟩⟩
  let _ : Nonempty (Fin νb) := ⟨⟨0, hνb⟩⟩
  let _ : Nonempty B := inferInstanceAs (Nonempty (Fin D × (Box s Lb × Slot mb νb)))
  let mask (r : B) := r.2.1
  have evenMask : EvenFibers mask := EvenFibers.fst.comp EvenFibers.snd
  choose M paid similar using fun j => middle (fun i => y i j) (target j)
    (fun i => helpers i j) (fun i => cong i j)
  let Q (i : Option I) := i.elim 1 (fun k => ℓ k ^ b k)
  have congruent (i : Option I) (j : J) :
      red (Q i) (M j i) = red (Q i) (M j none) := by
    cases i with
    | none => rfl
    | some i => exact similar j i
  obtain ⟨minus, plus, via, leg, size, em, ep, gv, gl, gc⟩ :=
    finiteNetwork_assemble first outer mask evenMask (fun i j => central s (y i j)) Q none
      (fun i j => M j i) (fun i j => paid j i) congruent
  let _ : NeZero (m * k) := ⟨(Nat.mul_pos first.pos outer.pos).ne'⟩
  let N : FiniteWittNetwork P (fun i => ℓ i ^ b i) y L u
      ((q : ℝ) * u * Real.exp (L / 32)) (Real.exp (-L / (64 * (s : ℝ)))) legE legH :=
    { D := B × Fin (m * k)
      minus := minus
      plus := plus
      evenMinus := em
      evenPlus := ep
      via := via
      leg := leg
      goodVia := gv
      goodLeg := gl
      congruence := fun i j => gc (some i) j }
  have hLb' : (s : ℝ)^4 ≤ Lb := by
    have nhu : 0 ≤ u := hL₀.trans huL
    have hbox := (pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) s) hsR _).trans
      ((pow_le_pow_right₀ (hs₁.trans hsR) (by decide : 4 ≤ 8)).trans hu)
    exact hbox.trans
      (le_mul_of_one_le_left nhu (one_le_pow₀ (le_add_of_nonneg_right (by positivity))))
  have hBox := boxTheorems.log_card C.s_min hLb'
  have hq₀ : 0 < (q : ℝ) := by
    have hp : 0 < H := (Real.exp_pos _).trans (finiteWitt_height_room C.cutoff C.height)
    exact (div_pos hp (by have : 0 < (n : ℝ) := Nat.cast_pos.mpr C.n_pos; positivity)).trans_le C.q_lower
  have hLogSlots : Real.log ((mb : ℝ) * νb) ≤ 3 * (X : ℝ) + Real.log q := by
    have hpos : 0 < (mb : ℝ) * νb := mul_pos (Nat.cast_pos.mpr hmb) (Nat.cast_pos.mpr hνb)
    have hh := Real.log_le_log hpos hcard
    rw [Real.log_mul (by positivity) (Real.exp_ne_zero _),
      Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hq₀.ne', Real.log_exp] at hh
    have hX : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by have := C.cutoff; omega)
    linarith only [hh, hX, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  refine ⟨N, ?_⟩
  change Real.log (Fintype.card (B × Fin (m*k))) ≤ _
  have hmc : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr first.pos.ne'
  have hkc : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr outer.pos.ne'
  rw [size, Nat.cast_mul, Nat.cast_mul, Real.log_mul (mul_ne_zero hmc hkc) (by positivity),
    Real.log_mul hmc hkc]
  have hB : Real.log (Fintype.card B) ≤ Real.log D + 4 * (s : ℝ)^3 * Lb + 3 * (X : ℝ) + Real.log q := by
    simp only [B, Slot, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    linarith only [hBox, hLogSlots]
  nlinarith only [hmLog, hkLog, hDLog, hB]

#print axioms finiteWitt_network

/-- Compress the actual network list product to the manuscript's
`log D ≤ H` allowance. -/
theorem finiteWitt_network_length {X s q N j₁ j₂ j₃ : ℕ} {L Lsk H R k : ℝ}
    (hX : 20000 ≤ X) (hH : (2 : ℝ) ^ (X^2) < H) (hR : 1000 ≤ R) (hRX : R ≤ X)
    (hs : 1 ≤ s) (hsR : (s : ℝ) ≤ R) (hL : 1 ≤ L) (hsk : 1 ≤ Lsk)
    (hq : 0 < q) (hqUpper : (q : ℝ) ≤ 2 * R * H) (hk : 4 * R^10 ≤ k)
    (hU : level (s : ℝ) L j₁ ≤ Real.exp (-388 * (X : ℝ)) * H)
    (hLb : level (s : ℝ) (level (s : ℝ) L j₁) j₂ ≤ 2 * Real.exp (-300 * (X : ℝ)) * H)
    (hY : level (s : ℝ) Lsk j₃ ≤ H) (hYk : level (s : ℝ) Lsk j₃ ≤ 20 * (H / k))
    (length : Real.log N ≤
      100 * (s : ℝ)^4 * (level (s : ℝ) L j₁ + level (s : ℝ) (level (s : ℝ) L j₁) j₂ +
        level (s : ℝ) Lsk j₃) + 4 * (s : ℝ)^3 * level (s : ℝ) (level (s : ℝ) L j₁) j₂ +
        3 * (X : ℝ) + ((j₁ : ℝ) + j₂ + j₃ + 1) * Real.log q) :
    Real.log N ≤ H := by
  let U := level (s : ℝ) L j₁
  let Lb := level (s : ℝ) U j₂
  let Y := level (s : ℝ) Lsk j₃
  let Z := Real.log H
  have hs₁ : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hs₀ := zero_lt_one.trans_le hs₁
  have hR₁ : 1 ≤ R := by linarith
  have hH' := finiteWitt_height_room hX hH
  have hH₀ := (Real.exp_pos _).trans hH'
  have hX₁ : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hZ : 10000 * (X : ℝ) ≤ Z := by
    rw [← Real.log_exp (10000 * (X : ℝ))]
    exact Real.log_le_log (Real.exp_pos _) hH'.le
  have hZ₁ : 1 ≤ Z := by linarith only [hZ, hX₁]
  have hZ₀ : 0 ≤ Z := zero_le_one.trans hZ₁
  have hXH : 2 * (X : ℝ) ≤ H := by linarith only [hH', hX₁, Real.add_one_le_exp (10000 * (X : ℝ))]
  have hqH : (q : ℝ) ≤ H^2 := hqUpper.trans (by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (by linarith only [hRX, hXH]) hH₀.le)
  have hqlog := Real.log_le_log (Nat.cast_pos.mpr hq) hqH
  rw [Real.log_pow, Nat.cast_ofNat] at hqlog
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hU₁ : 1 ≤ U := hL.trans
    (le_mul_of_one_le_left (zero_le_one.trans hL) (one_le_pow₀ (le_add_of_nonneg_right (by positivity))))
  have hLb₁ : 1 ≤ Lb := hU₁.trans
    (le_mul_of_one_le_left (zero_le_one.trans hU₁) (one_le_pow₀ (le_add_of_nonneg_right (by positivity))))
  have hUH : U ≤ H := hU.trans (mul_le_of_le_one_left hH₀.le
    (Real.exp_le_one_iff.mpr (by linarith only [hX₁])))
  have hLbH : Lb ≤ H := hLb.trans (mul_le_of_le_one_left hH₀.le (by
    have hh : 2 ≤ Real.exp (300 * (X : ℝ)) := by linarith only [hX₁, Real.add_one_le_exp (300 * (X : ℝ))]
    have hh' := mul_le_mul_of_nonneg_right hh (Real.exp_nonneg (-300 * (X : ℝ)))
    rwa [← Real.exp_add, show 300 * (X : ℝ) + -300 * X = 0 by ring, Real.exp_zero] at hh'))
  have hj₁ := finiteExpansion_step_count hs₁ hL j₁ hUH
  have hj₂ := finiteExpansion_step_count hs₁ hU₁ j₂ hLbH
  have hj₃ := finiteExpansion_step_count hs₁ hsk j₃ hY
  have hsum : (j₁ : ℝ) + j₂ + j₃ + 1 ≤ 27 * (s : ℝ) * Z + 1 := by linarith only [hj₁,hj₂,hj₃]
  have hlogterm := mul_le_mul hsum hqlog (Real.log_nonneg hq1) (by positivity : 0 ≤ 27 * (s : ℝ) * Z + 1)
  have hz2 : Z ≤ Z^2 := le_self_pow₀ hZ₁ (by decide : 2 ≠ 0)
  have hsPow : (s : ℝ)^4 ≤ R^4 := pow_le_pow_left₀ hs₀.le hsR _
  have hsPow3 : (s : ℝ)^3 ≤ R^4 :=
    (pow_le_pow_left₀ hs₀.le hsR _).trans (pow_le_pow_right₀ hR₁ (by decide))
  have hBig : 2000 * R^4 ≤ R^10 := calc
    _ ≤ R^6 * R^4 := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact (by norm_num : (2000 : ℝ) ≤ (1000 : ℝ)^6).trans (pow_le_pow_left₀ (by norm_num) hR _)
    _ = _ := by ring
  have hU' : 100 * (s : ℝ)^4 ≤ R^10 := by nlinarith only [hsPow, hBig, pow_nonneg (zero_le_one.trans hR₁) 4]
  have hLb' : 100 * (s : ℝ)^4 + 4 * (s : ℝ)^3 ≤ R^10 := by
    nlinarith only [hsPow, hsPow3, hBig, pow_nonneg (zero_le_one.trans hR₁) 4]
  have hY' : 2000 * (s : ℝ)^4 ≤ R^10 := by nlinarith only [hsPow, hBig]
  have hK : 0 < k := (by positivity : 0 < 4 * R^10).trans_le hk
  have htail : 54 * (s : ℝ) + 3 ≤ R^10 := by
    have hr : R ≤ R^4 := le_self_pow₀ hR₁ (by decide : 4 ≠ 0)
    nlinarith only [hsR, hr, hBig, hR]
  have hmisc : 3 * (X : ℝ) + ((j₁ : ℝ) + j₂ + j₃ + 1) * Real.log q ≤ R^10 * Z^2 := by
    nlinarith only [hlogterm, hz2, hZ, mul_le_mul_of_nonneg_right htail (sq_nonneg Z)]
  calc
    _ ≤ _ := length
    _ ≤ R^10 * (H / k + Lb + U + Z^2) := by
      have hu := mul_le_mul_of_nonneg_right hU' (zero_le_one.trans hU₁)
      have hb := mul_le_mul_of_nonneg_right hLb' (zero_le_one.trans hLb₁)
      have hy' := mul_le_mul_of_nonneg_left (show Y ≤ 20 * (H / k) from hYk)
        (show 0 ≤ 100 * (s : ℝ)^4 by positivity)
      have hy'' := mul_le_mul_of_nonneg_right hY' (div_nonneg hH₀.le hK.le)
      nlinarith only [hu, hb, hy', hy'', hmisc]
    _ ≤ _ := finiteWitt_transport_list_budget hX hH hR₁ hRX hk hLb hU

#print axioms finiteWitt_network_length

/-- The skeleton's step count is controlled by the ratio of the two
box scales. -/
theorem finiteWitt_skeleton_steps {s L X : ℝ} (hs : 1 ≤ s) (hL : 0 < L) (j : ℕ)
    (hY : level s L j ≤ Real.exp (500 * X) * L) : (j : ℝ) ≤ 4500 * s * X := by
  have h : level s 1 j ≤ Real.exp (500 * X) := by
    unfold level at *
    rw [mul_one]
    exact (mul_le_mul_iff_of_pos_right hL).mp hY
  have hb := finiteExpansion_step_count hs (le_refl (1 : ℝ)) j h
  rw [Real.log_exp] at hb
  linarith only [hb]

/-- The helper-only part of the round trip has a uniform height bound,
including both directions and both buffer connectors. -/
theorem finiteWitt_helper_middle_height {R X K j q H : ℝ} (hR : 1000 ≤ R) (hX : 1 ≤ X)
    (hK : 0 ≤ K) (hKR : K ≤ R) (_hj : 0 ≤ j) (hjR : j ≤ 4500 * R * X)
    (hq : 0 ≤ q) (hH : 0 ≤ H) :
    let P := 64 * q * (Real.exp (-369 * X) * H)
    let F := K * P
    F + (j * K * (F + P + F) + j * K * (F + P + F)) + F ≤
      R^19 * X * q * (Real.exp (-369 * X) * H) := by
  intro P F
  have hR₁ : 1 ≤ R := by linarith
  have hR₀ := zero_le_one.trans hR₁
  have jR : j ≤ R^3 * X := by
    refine hjR.trans (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hX))
    have hp : 4500 ≤ R^2 := (by norm_num : (4500 : ℝ) ≤ 1000^2).trans
      (pow_le_pow_left₀ (by norm_num) hR _)
    nlinarith only [mul_le_mul_of_nonneg_right hp hR₀]
  have hcoeff : 64 * (2 * K + 2 * j * K * (2 * K + 1)) ≤ R^19 * X := calc
    _ ≤ 64 * (2 * R + 2 * (R^3 * X) * R * (3 * R)) := by
      have htwice : 2 * K + 1 ≤ 3 * R := by linarith only [hR₁, hKR]
      gcongr
    _ ≤ 512 * R^5 * X := by
      have hRR : R ≤ R^5 := le_self_pow₀ hR₁ (by decide : 5 ≠ 0)
      nlinarith only [hRR, mul_le_mul_of_nonneg_left hX (pow_nonneg hR₀ 5)]
    _ ≤ _ := by
      have hh : 512 ≤ R^14 := (by norm_num : (512 : ℝ) ≤ (1000 : ℝ)^14).trans
        (pow_le_pow_left₀ (by norm_num) hR _)
      have hh' := mul_le_mul_of_nonneg_right hh (show 0 ≤ R^5 * X by positivity)
      nlinarith only [hh']
  calc
    _ = (64 * (2 * K + 2 * j * K * (2 * K + 1))) * (q * (Real.exp (-369 * X) * H)) := by
      dsimp [P, F]; ring
    _ ≤ (R^19 * X) * (q * (Real.exp (-369 * X) * H)) := by gcongr
    _ = _ := by ring

#print axioms finiteWitt_skeleton_steps
#print axioms finiteWitt_helper_middle_height

/-- The actual path prices fit the normalized target and helper
allowances. The same helper price applies simultaneously to all
simulation labels. -/
theorem finiteWitt_network_heights {L U Lb Y H X R k rootK r γ ζ n q T K j : ℝ}
    (hX : 1 ≤ X) (hH : 0 < H) (hR : 1000 ≤ R) (hRX : R ≤ X)
    (hroot : 320 * R ≤ rootK) (hk : rootK^2 = k) (hr : r ≤ 2)
    (hγ : 0 < γ) (hγR : 1 / γ ≤ R) (hζ : 1 / R ≤ ζ)
    (hAk : Real.exp (U / 32) / γ ≤ rootK) (hAX : Real.exp (U / 32) / γ ≤ Real.exp X)
    (hLU : L ≤ U) (hU₀ : 0 ≤ U) (hb₀ : 0 ≤ Lb) (hY₀ : 0 ≤ Y)
    (hb : Lb ≤ 2 * Real.exp (-300 * X) * H) (hU : U ≤ Real.exp (-388 * X) * H)
    (hY : Y ≤ 10 * r * (H / k)) (hn : 0 ≤ n) (hq : 0 ≤ q) (hT : 0 ≤ T)
    (hnq : n * q ≤ T / γ) (hK : 0 ≤ K) (hKR : K ≤ R) (hj : 0 ≤ j) (hjR : j ≤ 4500 * R * X) :
    let common := q * U * Real.exp (L / 32) + 2 * q * Lb * Real.exp (U / 32)
    let P := 64 * q * (Real.exp (-369 * X) * H)
    let F := K * P
    n * (common + 2 * q * Y * Real.exp (U / 32)) ≤ (ζ / 4) * (T * H) ∧
      n * (common + (F + (j * K * (F + P + F) + j * K * (F + P + F)) + F)) ≤
        Real.exp (-200 * X) * (T * H) := by
  intro common P F
  let A := Real.exp (U / 32) / γ
  let G := U + 2 * Lb
  let W := Real.exp (-369 * X) * H
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hR₁ : 1 ≤ R := by linarith
  obtain ⟨target, helper⟩ :=
    finiteWitt_transport_height_budget hX hH hR₁ hRX hroot hk hr hζ hA hAk hAX hb hU
  have hCommon : common ≤ q * Real.exp (U / 32) * G := by
    have hh := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (show L / 32 ≤ U / 32 by linarith))
      (show 0 ≤ q * U by positivity)
    dsimp [common, G]
    nlinarith only [hh]
  have ht : 0 ≤ T * H := by positivity
  constructor
  · calc
      _ ≤ n * q * (Real.exp (U / 32) * (G + 2 * Y)) := by
        nlinarith only [mul_le_mul_of_nonneg_left hCommon hn]
      _ ≤ (T / γ) * (Real.exp (U / 32) * (G + 2 * Y)) := mul_le_mul_of_nonneg_right hnq (by positivity)
      _ ≤ (T / γ) * (Real.exp (U / 32) * (G + 20 * r * (H / k))) := by
        have hh : G + 2 * Y ≤ G + 20 * r * (H / k) := by linarith only [hY]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (Real.exp_nonneg _)) (by positivity)
      _ = (A * (20 * r / k + G / H)) * (T * H) := by
        have hk₀ : 0 < k := hk ▸ sq_pos_of_pos ((by positivity : 0 < 320 * R).trans_le hroot)
        dsimp [A]
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right target ht
  · have hmid := finiteWitt_helper_middle_height hR hX hK hKR hj hjR hq hH.le
    have hW : 0 ≤ W := by dsimp [W]; positivity
    calc
      _ ≤ n * q * (Real.exp (U / 32) * G + R^19 * X * W) := by
        have hh := mul_le_mul_of_nonneg_left (add_le_add hCommon hmid) hn
        exact hh.trans_eq (by ring)
      _ ≤ (T / γ) * (Real.exp (U / 32) * G + R^19 * X * W) :=
        mul_le_mul_of_nonneg_right hnq (by positivity)
      _ ≤ T * A * G + T * R^20 * X * W := by
        have hh := mul_le_mul_of_nonneg_right hγR (show 0 ≤ T * R^19 * X * W by positivity)
        calc
          _ = T * A * G + (1/γ) * (T * R^19 * X * W) := by dsimp [A]; ring
          _ ≤ T * A * G + R * (T * R^19 * X * W) := add_le_add_right hh _
          _ = _ := by ring
      _ = (A * (G / H) + R^20 * X * Real.exp (-369 * X)) * (T * H) := by
        dsimp [W]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right helper ht

#print axioms finiteWitt_network_heights

/-- The explicit leakage overhead from the interpolation floor and the
buffer fits the remaining fraction of the round-trip allowance. -/
theorem finiteWitt_leakage_cutoff {X R κ B : ℝ} (hX : 20000 ≤ X)
    (hR : 1 ≤ R) (hRX : R ≤ X) (hB : 10 ≤ B) (hκ : κ * B ≤ X / 2) :
    5 * Real.exp (-(κ + 1) * B) + R^20 * X * Real.exp (-X) ≤ Real.exp (-κ * B) := by
  have hX₀ : 0 ≤ X := by linarith
  have hR₀ := zero_le_one.trans hR
  have hbig : 2 * R^20 * X ≤ Real.exp (X / 2) := by
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hR₀ hRX 20) (by norm_num)) hX₀) ?_
    have h := Real.pow_div_factorial_le_exp (X / 2) (by positivity) 40
    refine le_trans ((le_div_iff₀ (by positivity : 0 < (Nat.factorial 40 : ℝ))).mpr ?_) h
    rw [div_pow, le_div_iff₀ (by positivity : 0 < (2 : ℝ)^40)]
    have h' : 2 * (Nat.factorial 40 : ℝ) * 2^40 ≤ X^19 := by
      refine (show 2 * (Nat.factorial 40 : ℝ) * 2^40 ≤ (20000 : ℝ)^19 by norm_num [Nat.factorial]).trans
        (pow_le_pow_left₀ (by norm_num) hX _)
    nlinarith only [mul_le_mul_of_nonneg_right h' (pow_nonneg hX₀ 21)]
  have term₁ : 5 * Real.exp (-(κ + 1) * B) ≤ Real.exp (-κ * B) / 2 := by
    have hh : 10 ≤ Real.exp B := by linarith only [hB, Real.add_one_le_exp B]
    have hg := mul_le_mul_of_nonneg_right hh (Real.exp_nonneg (-(κ+1)*B))
    rw [← Real.exp_add, show B + -(κ+1)*B = -κ*B by ring] at hg
    linarith only [hg]
  have term₂ : R^20 * X * Real.exp (-X) ≤ Real.exp (-κ * B) / 2 := by
    have hh := mul_le_mul_of_nonneg_right hbig (Real.exp_nonneg (-X))
    rw [← Real.exp_add] at hh
    have hg : Real.exp (X / 2 + -X) ≤ Real.exp (-κ * B) :=
      Real.exp_le_exp.mpr (by linarith only [hκ])
    linarith only [hh, hg]
  linarith only [term₁, term₂]

/-- The combined leakage of the two outer legs, two skeleton directions,
central match and two buffer connectors at the finite cutoff. -/
theorem finiteWitt_network_leakage {X R κ B s a U Lb Y K j : ℝ}
    (hX : 20000 ≤ X) (hR : 1000 ≤ R) (hRX : R ≤ X)
    (hB : 10 ≤ B) (hκ : κ * B ≤ X / 2)
    (hs : 1 ≤ s) (hsR : s ≤ R) (ha : 0 < a) (haR : 1 / a ≤ R)
    (hK : 0 ≤ K) (hKR : K ≤ R) (_hj : 0 ≤ j) (hjR : j ≤ R^3 * X)
    (hword : Real.exp (s^2) ≤ R^2)
    (hU : (κ + 1) * B ≤ U / (64*s)) (hLb : X ≤ Lb / (16*s))
    (hY : (κ + 1) * B ≤ Y / (16*s)) :
    let η := Real.exp (-X)
    let d := Real.exp (-Lb / (16*s))
    let δ := K * (10 * s^3 * η / a + Real.exp (-8*X) + 4*d) + 2*d
    let α := Real.exp (-U / (64*s))
    let e := α + j * (Real.exp (s^2) * (10*s^3/a) * η) + j * K * (δ + Real.exp (-8*X) + δ)
    α + ((d + δ) + (e + Real.exp (-Y / (16*s)) + e) + (δ + d)) + α ≤ Real.exp (-κ*B) := by
  intro η d δ α e
  have hR₁ : 1 ≤ R := by linarith
  have hR₀ := zero_le_one.trans hR₁
  have hX₁ : 1 ≤ X := by linarith
  have hη : 0 ≤ η := Real.exp_nonneg _
  have hd : d ≤ η := Real.exp_le_exp.mpr (by rw [neg_div]; exact neg_le_neg hLb)
  have h8 : Real.exp (-8*X) ≤ η := Real.exp_le_exp.mpr (by linarith only [hX₁])
  have hc : 10 * s^3 / a ≤ R^5 := calc
    _ = 10 * s^3 * (1 / a) := by ring
    _ ≤ R * R^3 * R := by
      have h10 : 10 ≤ R := by linarith
      gcongr
    _ = _ := by ring
  have hδ : δ ≤ R^7 * η := by
    have hA₀ : 0 ≤ 10 * s^3 * η / a := by positivity
    have haη : 10 * s^3 * η / a ≤ R^5 * η := by
      rw [show 10 * s^3 * η / a = (10 * s^3 / a) * η by ring]
      exact mul_le_mul_of_nonneg_right hc hη
    have hb : K * (10 * s^3 * η / a + Real.exp (-8*X) + 4*d) ≤ R * (R^5 * η + η + 4*η) :=
      mul_le_mul hKR (by linarith only [haη, h8, hd]) (by positivity) hR₀
    have hr5 : 10 ≤ R^5 := (by norm_num : (10 : ℝ) ≤ 1000^5).trans (pow_le_pow_left₀ (by norm_num) hR _)
    have hpoly : R * (R^5 + 5) + 2 ≤ R^7 := by
      have hh := mul_le_mul_of_nonneg_right (show 3 ≤ R by linarith) (pow_nonneg hR₀ 6)
      have hrr : R ≤ R^6 := le_self_pow₀ hR₁ (by decide)
      nlinarith only [hh, hrr, hR, mul_le_mul_of_nonneg_right hr5 hR₀]
    dsimp [δ]
    nlinarith only [hb, hd, mul_le_mul_of_nonneg_right hpoly hη]
  have hfloor : Real.exp (s^2) * (10*s^3/a) * η ≤ R^7 * η := by
    calc
      _ ≤ R^2 * R^5 * η := by gcongr
      _ = _ := by ring
  have hδ₀ : 0 ≤ δ := by dsimp [δ]; positivity
  have hfix : δ + Real.exp (-8*X) + δ ≤ (3 * R^7) * η := by
    have hh : 1 ≤ R^7 := one_le_pow₀ hR₁
    nlinarith only [hδ,h8,mul_le_mul_of_nonneg_right hh hη]
  have hα : α ≤ Real.exp (-(κ+1)*B) :=
    Real.exp_le_exp.mpr (by rw [neg_div, neg_mul]; exact neg_le_neg hU)
  have hy : Real.exp (-Y / (16*s)) ≤ Real.exp (-(κ+1)*B) :=
    Real.exp_le_exp.mpr (by rw [neg_div, neg_mul]; exact neg_le_neg hY)
  have hStep : j * (Real.exp (s^2) * (10*s^3/a) * η) + j * K * (δ + Real.exp (-8*X) + δ) ≤
      R^10 * X * η + 3 * R^11 * X * η := by
    have h₁ := mul_le_mul hjR hfloor (by positivity : 0 ≤ Real.exp (s^2) * (10*s^3/a) * η)
      (by positivity : 0 ≤ R^3 * X)
    have h₂ := mul_le_mul (mul_le_mul hjR hKR hK (by positivity)) hfix
      (show 0 ≤ δ + Real.exp (-8*X) + δ by positivity) (by positivity)
    nlinarith only [h₁, h₂]
  have hpoly : 2 + 2 * R^7 + 2 * (R^10 * X + 3 * R^11 * X) ≤ R^20 * X := by
    have hr₇ : R^7 ≤ R^11 := pow_le_pow_right₀ hR₁ (by decide)
    have hr₁₀ : R^10 ≤ R^11 := pow_le_pow_right₀ hR₁ (by decide)
    have hr₁₁ : 1 ≤ R^11 := one_le_pow₀ hR₁
    have hbig : 12 * R^11 ≤ R^20 := by
      have h9 : 12 ≤ R^9 := (by norm_num : (12 : ℝ) ≤ 1000^9).trans (pow_le_pow_left₀ (by norm_num) hR _)
      nlinarith only [mul_le_mul_of_nonneg_right h9 (pow_nonneg hR₀ 11)]
    nlinarith only [mul_le_mul_of_nonneg_right hr₇ (by positivity : 0 ≤ X),
      mul_le_mul_of_nonneg_right hr₁₀ (by positivity : 0 ≤ X),
      mul_le_mul_of_nonneg_right hr₁₁ (by positivity : 0 ≤ X),
      mul_le_mul_of_nonneg_left hX₁ (pow_nonneg hR₀ 7),
      mul_le_mul_of_nonneg_right hbig (by positivity : 0 ≤ X), hX₁]
  calc
    _ ≤ 5 * Real.exp (-(κ+1)*B) + R^20 * X * η := by
      dsimp [e]
      nlinarith only [hy, hα, hStep, hd, hδ, mul_le_mul_of_nonneg_right hpoly hη]
    _ ≤ _ := finiteWitt_leakage_cutoff hX hR₁ hRX hB hκ

#print axioms finiteWitt_leakage_cutoff
#print axioms finiteWitt_network_leakage

set_option maxHeartbeats 1000000 in
/-- The finite network with the obstruction's normalized size, height,
and leakage bounds, from the finite simulation data and scale
inequalities. -/
theorem finiteWitt_network_budgeted {I J : Type} {s q n T X : ℕ} [NeZero s]
    {H a : ℝ} {P : PacketSys (G s ℤ)} {ℓ b : I → ℕ}
    (C : FiniteSkeletonInput (q := q) (n := n) (T := T) (X := X) (H := H) (a := a) P ℓ b)
    {L Lsk R B lam κ k rootK r γ ζ : ℝ} (hs : 10^6 ≤ s) (hsR : (s : ℝ) ≤ R)
    (haR : 1/a ≤ R) (hR : 1000 ≤ R) (hRX : R ≤ X) (hL : R^8 ≤ L)
    (hK : (wordLength s : ℝ) ≤ R) (hword : Real.exp ((s : ℝ)^2) ≤ R^2)
    (hB : 10 ≤ B) (hκ : κ * B ≤ (X : ℝ)/2) (hInitLeak : lam * B ≤ L / (64 * (s : ℝ)))
    (hq : (q : ℝ) ≤ 2 * R * H) (hk : 4 * R^10 ≤ k)
    (hroot : 320 * R ≤ rootK) (hrk : rootK^2 = k) (hr : r ≤ 2)
    (hγ : 0 < γ) (hγR : 1 / γ ≤ R) (hζ : 1 / R ≤ ζ) (hnq : (n : ℝ) * q ≤ T / γ)
    (j₁ j₂ j₃ : ℕ)
    (hU : level (s : ℝ) L j₁ ≤ X) (hU' : level (s : ℝ) L j₁ ≤ Real.exp (-388 * (X : ℝ)) * H)
    (hU_leak : (κ+1)*B ≤ level (s : ℝ) L j₁ / (64 * (s : ℝ)))
    (hAx : Real.exp (level (s : ℝ) L j₁ / 32) / γ ≤ Real.exp X)
    (hAk : Real.exp (level (s : ℝ) L j₁ / 32) / γ ≤ rootK)
    (hLb : level (s : ℝ) (level (s : ℝ) L j₁) j₂ ≤ 2 * Real.exp (-300 * (X : ℝ)) * H)
    (hbL : Real.exp (-300 * (X : ℝ)) * H ≤ level (s : ℝ) (level (s : ℝ) L j₁) j₂)
    (hLb_leak : (X : ℝ) ≤ level (s : ℝ) (level (s : ℝ) L j₁) j₂ / (16 * (s : ℝ)))
    (hsk : level (s : ℝ) L j₁ ≤ Lsk) (hsk' : Lsk ≤ 2 * Real.exp (-388 * (X : ℝ)) * H)
    (hY : level (s : ℝ) Lsk j₃ ≤ H) (hYk : level (s : ℝ) Lsk j₃ ≤ 10 * r * (H / k))
    (hYratio : level (s : ℝ) Lsk j₃ ≤ Real.exp (500 * (X : ℝ)) * Lsk)
    (hY_leak : (κ+1)*B ≤ level (s : ℝ) Lsk j₃ / (16 * (s : ℝ)))
    (y : Option I → J → ℤ)
    (target : ∀ j, |(y none j : ℝ)| ≤ Real.exp (level (s : ℝ) Lsk j₃ / 2))
    (helpers : ∀ i j, |(y (some i) j : ℝ)| ≤ Real.exp (Real.exp (-389 * (X : ℝ)) * H))
    (cong : ∀ i j, (ℓ i : ℤ)^s ∣ y none j - y (some i) j) :
    ∃ (hVia : ℝ) (hLeg : Option I → ℝ) (N : FiniteWittNetwork P (fun i => ℓ i ^ b i) y
      L (level (s : ℝ) L j₁) hVia (Real.exp (-lam*B)) (Real.exp (-κ*B)) hLeg),
      Real.log (Fintype.card N.D) ≤ H ∧
      (n : ℝ) * (hVia + hLeg none) ≤ (ζ / 4) * (T * H) ∧
      ∀ i, (n : ℝ) * (hVia + hLeg (some i)) ≤ Real.exp (-200 * (X : ℝ)) * (T * H) := by
  let U := level (s : ℝ) L j₁
  let Lb := level (s : ℝ) U j₂
  let Y := level (s : ℝ) Lsk j₃
  have hs₁ : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have hL₁ : 1 ≤ L := (one_le_pow₀ (hs₁.trans hsR)).trans hL
  have huL : L ≤ U :=
    le_mul_of_one_le_left (zero_le_one.trans hL₁) (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
  have hH : 0 < H := (Real.exp_pos _).trans (finiteWitt_height_room C.cutoff C.height)
  have hLb₀ : 0 ≤ Lb := (mul_nonneg (Real.exp_nonneg _) hH.le).trans hbL
  have hX₁ : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by have := C.cutoff; omega)
  have hX' : (20000 : ℝ) ≤ X := by exact_mod_cast C.cutoff
  have hUH : U ≤ H := hU'.trans (mul_le_of_le_one_left hH.le
    (Real.exp_le_one_iff.mpr (by linarith only [hX₁])))
  have hLbH : Lb ≤ H := hLb.trans (mul_le_of_le_one_left hH.le (by
    have hh : 2 ≤ Real.exp (300 * (X : ℝ)) := by linarith only [hX₁, Real.add_one_le_exp (300 * (X : ℝ))]
    have hh' := mul_le_mul_of_nonneg_right hh (Real.exp_nonneg (-300 * (X : ℝ)))
    rwa [← Real.exp_add, show 300 * (X : ℝ) + -300 * X = 0 by ring, Real.exp_zero] at hh'))
  obtain ⟨N, length⟩ := finiteWitt_network C hs hsR haR hL j₁ j₂ j₃ hU hUH hLbH hbL hsk hsk' y target helpers cong
  have hsk₁ := (hL₁.trans huL).trans hsk
  have hj := finiteWitt_skeleton_steps hs₁ (zero_lt_one.trans_le hsk₁) j₃ hYratio
  have hj' : (j₃ : ℝ) ≤ 4500 * R * X := hj.trans (by gcongr)
  have hj'' : (j₃ : ℝ) ≤ R^3 * X := hj'.trans (mul_le_mul_of_nonneg_right
    (by nlinarith only [mul_le_mul_of_nonneg_right (show (4500 : ℝ) ≤ R^2 by nlinarith [sq_nonneg (R - 1000)]) (show 0 ≤ R by linarith)])
    (Nat.cast_nonneg _))
  have hl := finiteWitt_network_leakage hX' hR hRX hB hκ hs₁ hsR C.aperture_pos haR
    (Nat.cast_nonneg (α := ℝ) (wordLength s)) hK (Nat.cast_nonneg (α := ℝ) j₃) hj'' hword hU_leak hLb_leak hY_leak
  have hv : Real.exp (-L / (64 * (s : ℝ))) ≤ Real.exp (-lam * B) :=
    Real.exp_le_exp.mpr (by rw [neg_div, neg_mul]; exact neg_le_neg hInitLeak)
  have hY₀ : 0 ≤ Y := by dsimp [Y, level]; positivity
  have Tcost := finiteWitt_network_heights hX₁ hH hR hRX hroot hrk hr hγ hγR hζ hAk hAx
    huL (zero_le_one.trans (hL₁.trans huL)) hLb₀ hY₀ hLb hU' hYk (Nat.cast_nonneg (α := ℝ) n)
    (Nat.cast_nonneg (α := ℝ) q) (Nat.cast_nonneg (α := ℝ) T) hnq (Nat.cast_nonneg (α := ℝ) (wordLength s))
    hK (Nat.cast_nonneg (α := ℝ) j₃) hj'
  have hk₀ : 0 < k := (by positivity : 0 < 4 * R^10).trans_le hk
  have hY₂ : Y ≤ 20 * (H / k) :=
    hYk.trans (mul_le_mul_of_nonneg_right (by linarith only [hr]) (div_nonneg hH.le hk₀.le))
  have hq₀ : 0 < q := by
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr C.n_pos
    exact Nat.cast_pos.mp ((div_pos hH (by positivity)).trans_le C.q_lower)
  have hd := finiteWitt_network_length C.cutoff C.height hR hRX (by omega : 1 ≤ s) hsR hL₁ hsk₁
    hq₀ hq hk hU' hLb hY hY₂ length
  refine ⟨_, _, N.enlarge_leakage hv hl, hd, ?_, ?_⟩
  · have ht := Tcost.1
    dsimp only [Option.elim, Pi.add_apply]
    nlinarith only [ht]
  · intro i
    have ht := Tcost.2
    dsimp only [Option.elim, Pi.add_apply]
    nlinarith only [ht]

#print axioms finiteWitt_network_budgeted

/-- Use the sum of the root steps for the endpoint alphabets. This gives
the sharper count needed at the two ends of the network. -/
theorem finiteWitt_endpoint_box {s : ℕ} {L : ℝ} (hL : 0 ≤ L) :
    Real.log (Fintype.card (Box s L)) ≤
      (∑ r : Root s, (r.step : ℝ)) * L + (Fintype.card (Root s) : ℝ) * Real.log 2 := by
  classical
  have width_pos (r : Root s) : 0 < boxWidth L r := Nat.ceil_pos.mpr (Real.exp_pos _)
  have width_le (r : Root s) :
      Real.log (boxWidth L r) ≤ (r.step : ℝ) * L + Real.log 2 := by
    let A := Real.exp ((r.step : ℝ) * L)
    have hA : 1 ≤ A := Real.one_le_exp (by positivity)
    have hw : (boxWidth L r : ℝ) ≤ 2 * A := by
      exact (Nat.ceil_lt_add_one (show 0 ≤ A by positivity)).le.trans (by linarith only [hA])
    have hh := Real.log_le_log (Nat.cast_pos.mpr (width_pos r)) hw
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by dsimp [A]; positivity)] at hh
    dsimp [A] at hh
    rw [Real.log_exp] at hh
    linarith only [hh]
  rw [Fintype.card_congr (Box.equivCoord (s := s) (L := L)), Fintype.card_pi]
  simp only [Fintype.card_fin, Nat.cast_prod]
  rw [Real.log_prod (fun r _ => Nat.cast_ne_zero.mpr (width_pos r).ne')]
  calc
    _ ≤ ∑ r : Root s, ((r.step : ℝ) * L + Real.log 2) := Finset.sum_le_sum fun r _ => width_le r
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

#print axioms finiteWitt_endpoint_box

end RadicalMultiplicity
