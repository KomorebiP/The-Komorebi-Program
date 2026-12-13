import OAI.NumberTheory.ABC.Transport.HermiteMain
import OAI.NumberTheory.ABC.Transport.BoxBoundary
import OAI.NumberTheory.ABC.Transport.Match
import OAI.NumberTheory.ABC.Effective.Fold.CongruentTransport
import OAI.NumberTheory.ABC.Effective.Fold.IntegralWord
import OAI.NumberTheory.EffectiveVojta.Obstruction.HighPrecisionTransport
import RadicalMultiplicity.FiniteWittBounds

/-! A congruence-corrected Hermite layer at finite packet degree. -/

namespace RadicalMultiplicity

open OAI.NumberTheory.ABC.Decoder
open OAI.NumberTheory.ABC.Transport OAI.NumberTheory.ABC.Transport.Hermite
open OAI.NumberTheory.ABC.Effective.Fold (Tiny IdTrip FamilyTrip alphabet reduceHom)
open OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport.Precision
open scoped Pointwise

/-- A prescribed integral Hermite transport can be simulated modulo the
finite prime power. Its charge is the ordinary leakage plus `exp (-8X)`. -/
theorem finiteTransport_corrected_layer {s m ν q n T b ℓ : ℕ}
    {a σ X bound D : ℝ} {W : PacketSys (G s ℤ)}
    (fit : Fits s a σ q m ν) (strong : W.Strong a q)
    (hm : 0 < m) (hν : 0 < ν) (hb : 0 < b) (hp : ℓ.Prime) (hlarge : m ≤ ℓ)
    (dim : ∀ (p : ℕ) [Fact p.Prime], (Fintype.card (W p).V : ℝ) ≤ D * Fintype.card (W p).B)
    (hD : D ≤ bound) (hX : 20000 ≤ X) (hbound : 0 ≤ bound) (hboundX : bound ≤ X)
    (hnX : (n : ℝ) ≤ X) (hq : 0 < q) (hT : (T : ℝ) ≤ 2 * (n : ℝ) * q)
    (hbT : (b : ℝ) ≤ Real.exp (-10 * X) * T) (hνq : (q : ℝ) * Real.exp (-X) / 2 ≤ ν)
    (i : Fin s) (g : G s ℤ) {t₀ t : ℤ} (ht : (ℓ : ℤ) ∣ t₀ - t)
    {R₀ : Matrix (Slot m ν) (Slot m ν) ℤ} (target : R₀ = matrix t₀ ∨ t₀ = 0 ∧ R₀ = 1) :
    ∃ R, Good W (fun j : Slot m ν => g * simple i (j.1.val : ℤ))
        (fun j => g * simple i (t + j.1.val)) R
        (10 * m * ν * Real.log (2 + m + |(t : ℝ)|) + (Real.log m + Real.log ν + b * Real.log ℓ))
        (10 * (s : ℝ)^3 * σ / a + Real.exp (-8 * X)) ∧
      red (ℓ^b) R = red (ℓ^b) R₀ := by
  obtain ⟨R, hR, hc⟩ := correct hm hν hb hp hlarge dim
    (fun j => g * simple i (t + j.val)) (fit.good W strong i g t) ht target
  refine ⟨R, hR.mono le_rfl (add_le_add le_rfl ?_), hc⟩
  exact finiteWitt_repair_precision_bound hX hbound hboundX (Nat.cast_nonneg _) hnX
    (Nat.cast_pos.mpr hq) hT (Nat.cast_nonneg _) hbT hD hνq

#print axioms finiteTransport_corrected_layer

/-- Choose the actual finite Hermite slots with the lower multiplicity
bound needed for prime-power correction. -/
theorem finiteTransport_choose_slots {s q : ℕ} (hs : 2 ≤ s) {a σ X : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1 / 4) (hX : 2 ≤ X)
    (hlo : Real.exp (-X) ≤ σ) (hhi : σ ≤ a / (2 * (s : ℝ)^3))
    (hroom : (s : ℝ)^3 ≤ σ * q) :
    ∃ m ν : ℕ, 0 < m ∧ 0 < ν ∧ Fits s a σ q m ν ∧
      (q : ℝ) * Real.exp (-X) / 2 ≤ ν ∧
      (m : ℝ) ≤ Real.exp (3 * X) ∧ (m : ℝ) ≤ 3 / σ^2 ∧ (m : ℝ) * ν ≤ 3 * q / σ := by
  have hσ := (Real.exp_pos _).trans_le hlo
  have hs₂ : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hs₁ : (1 : ℝ) ≤ s := le_trans (by norm_num) hs₂
  have ha₁ : a ≤ 1 := ha'.trans (by norm_num)
  have hσ₁ : σ ≤ 1 := hhi.trans ((div_le_self ha.le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hs₁))).trans ha₁)
  have hcapacity := hs₂.trans ((le_self_pow₀ hs₁ (by decide : 3 ≠ 0)).trans hroom)
  let m := ⌈2 / σ^2⌉₊
  let ν := ⌊σ * q⌋₊
  have hm : 2 / σ^2 ≤ (m : ℝ) := Nat.le_ceil _
  have hν : σ * q / 2 ≤ (ν : ℝ) := by
    have hh : σ * q < (ν : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [hcapacity, hh]
  have hν' : (ν : ℝ) ≤ σ * q := Nat.floor_le (by positivity)
  have hm' : (m : ℝ) ≤ 3 / σ^2 := by
    refine (Nat.ceil_lt_add_one (show 0 ≤ 2 / σ^2 by positivity)).le.trans ?_
    rw [div_add_one (by positivity : σ^2 ≠ 0)]
    exact div_le_div_of_nonneg_right (by linarith only [pow_le_one₀ hσ.le hσ₁ (n := 2)]) (by positivity)
  have fit : Fits s a σ q m ν := by
    refine ⟨hσ, hhi, hroom, hν', ?_⟩
    calc
      4 * (s : ℝ)^2 * q = 2 * 2 * (s : ℝ)^2 * q := by norm_num
      _ ≤ 2 * s * (s : ℝ)^2 * q := by gcongr
      _ = (2 * (s : ℝ)^3 * σ / 1) * (2 / σ^2 * (σ * q / 2)) := by field_simp
      _ ≤ _ := by gcongr
  have hnodes : (m : ℝ) ≤ Real.exp (3 * X) := calc
    _ ≤ _ := hm'
    _ ≤ 3 / Real.exp (-X)^2 := by gcongr
    _ = 3 * Real.exp (2 * X) := by
      rw [pow_two, ← Real.exp_add, show -X + -X = -(2 * X) by ring, Real.exp_neg, div_inv_eq_mul]
    _ ≤ Real.exp X * Real.exp (2 * X) := mul_le_mul_of_nonneg_right
      (by linarith only [hX, Real.add_one_le_exp X]) (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
  refine ⟨m, ν, Nat.cast_pos.mp ((by positivity : 0 < 2 / σ^2).trans_le hm),
    Nat.cast_pos.mp (lt_of_lt_of_le (by linarith only [hcapacity]) hν), fit, ?_, hnodes, hm', ?_⟩
  · refine le_trans ?_ hν
    rw [mul_comm (q : ℝ) (Real.exp (-X))]
    gcongr
  · calc
      _ ≤ (3 / σ^2) * (σ * q) :=
        mul_le_mul hm' hν' (Nat.cast_nonneg _) (by positivity)
      _ = _ := by field_simp

#print axioms finiteTransport_choose_slots

private theorem buffer_match_batch {M I J : Type} [Fintype I] [Fintype J]
    {x y : I × J → M} {e : ℝ}
    (m : ∀ j, Match (fun i => x (i, j)) (fun i => y (i, j)) e) : Match x y e := by
  choose π hπ using m
  let f := Equiv.prodCongrLeft π
  refine ⟨f, ?_⟩
  let E : {a // x a ≠ y (f a)} ≃ Σ j, {i // x (i, j) ≠ y (π j i, j)} :=
    ⟨fun ⟨⟨i, j⟩, hj⟩ => ⟨j, i, hj⟩, fun ⟨j, i, hj⟩ => ⟨(i, j), hj⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr E, Nat.card_sigma, Nat.cast_sum]
  refine (Finset.sum_le_sum fun j _ => hπ j).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod,
    Nat.cast_mul, mul_comm, mul_assoc]

private theorem buffer_word {s ℓ Q : ℕ} {P : PacketSys (G s ℤ)} {I : Type} [Fintype I]
    {W h e d : ℝ} {g : I → G s ℤ} {z : G s ℤ} {k : ℕ}
    (move : ∀ a ∈ alphabet s ℓ W, Match g (fun i => g i * a) d ∧
      IdTrip P Q g (fun i => g i * a) h e)
    (hz : z ∈ alphabet s ℓ W ^ k) :
    IdTrip P Q g (fun i => g i * z) (k * h) (k * (e + 2 * d)) := by
  induction k generalizing z with
  | zero =>
    rw [pow_zero, Set.mem_one] at hz
    simpa [hz] using IdTrip.refl P Q g
  | succ k ih =>
    rw [pow_succ'] at hz
    obtain ⟨a, ha, b, hb, rfl⟩ := hz
    obtain ⟨m, trip⟩ := move a ha
    simp only [← mul_assoc]
    refine (trip.trans (IdTrip.rematch (· * b) m.symm (ih hb))).mono ?_ ?_ <;>
      rw [Nat.cast_succ] <;> exact le_of_eq (by ring)

private theorem buffer_stable {s : ℕ} {L W : ℝ} (hs : 1000 ≤ s) (hL : (s : ℝ)^4 ≤ L)
    (hsize : W + L / (8 * (s : ℝ)) ≤ L) {z : G s ℤ} (hz : Tiny W z) :
    Match Box.val (fun g : Box s L => g.val * z) (Real.exp (-L / (16 * (s : ℝ)))) := by
  have hL₀ : 0 ≤ L := (by positivity : 0 ≤ (s : ℝ)^4).trans hL
  have sc := BoxAux.Scales.of_ge hs hL
  have matchBox := (Box.match_right (z := z) sc (BoxAux.bound_dil_sub fun r =>
    (hz r.i r.j).trans (Real.exp_le_exp.mpr (show W ≤ - (L / (8 * (s : ℝ))) + r.step * L by
      have hp : (1 : ℝ) ≤ r.step := by exact_mod_cast r.step_pos
      nlinarith only [hsize, mul_le_mul_of_nonneg_right hp hL₀])))).symm
  convert matchBox using 1
  congr 1
  ring

/-- Right translation of the repeated pad has a uniform boundary
matching cost. The second factor indexes the repetitions. -/
theorem finiteBuffer_match {s : ℕ} {J : Type} [Fintype J]
    {L W : ℝ} (hs : 1000 ≤ s) (hL : (s : ℝ)^4 ≤ L)
    (hsize : W + L / (8 * (s : ℝ)) ≤ L) {z : G s ℤ} (hz : Tiny W z) :
    Match (fun b : Box s L × J => b.1.val) (fun b => b.1.val * z)
      (Real.exp (-L / (16 * (s : ℝ)))) :=
  buffer_match_batch (x := fun b : Box s L × J => b.1.val) (y := fun b => b.1.val * z)
    (fun _ => buffer_stable hs hL hsize hz)

set_option maxHeartbeats 800000 in
/-- A repeated box is a buffer for masks congruent modulo the prime to
power `s`. The resulting repair is the identity modulo the full
simulation modulus. Each rematching adds leakage and has zero row height. -/
theorem finiteBuffer_repair {s ℓ Q : ℕ} [NeZero s]
    {P : PacketSys (G s ℤ)} {J : Type} [Fintype J] (node : J → ℤ)
    {L W h e : ℝ} (hs : 1000 ≤ s) (hL : (s : ℝ)^4 ≤ L)
    (hW : 0 ≤ W) (hsize : W + L / (8 * (s : ℝ)) ≤ L)
    (hnodes : ∀ j, |(node j : ℝ)| ≤ Real.exp W)
    (layer : ∀ (i : Fin s) (g : G s ℤ) (t : ℤ), |(t : ℝ)| ≤ Real.exp W → (ℓ : ℤ) ∣ t →
      IdTrip P Q (fun j => g * simple i (node j)) (fun j => g * simple i (t + node j)) h e)
    {x y : G s ℤ} (hx : Tiny W x) (hxy : Tiny W (x⁻¹ * y))
    (same : reduceHom s ℓ x = reduceHom s ℓ y) :
    let d := Real.exp (-L / (16 * (s : ℝ)))
    IdTrip P Q (fun b : Box s L × J => b.1.val * x) (fun b => b.1.val * y)
      (wordLength s * h) (wordLength s * (e + 4 * d) + 2 * d) := by
  intro d
  have stable {z : G s ℤ} (hz : Tiny W z) :
      Match Box.val (fun g : Box s L => g.val * z) d := buffer_stable hs hL hsize hz
  let base (b : Box s L × J) := b.1.val
  have move : ∀ a ∈ alphabet s ℓ W, Match base (fun b => base b * a) d ∧
      IdTrip P Q base (fun b => base b * a) h (e + 2 * d) := by
    rintro _ ⟨i, t, ht, hd, rfl⟩
    refine ⟨buffer_match_batch (x := base) (y := fun b => base b * simple i t)
      (fun _ => stable (Tiny.simple i hW ht)), ?_⟩
    have offsets : Match base (fun b => base b * simple i (node b.2)) d := by
      refine buffer_match_batch (I := Box s L) (J := J)
        (x := base) (y := fun b => base b * simple i (node b.2)) ?_
      intro j
      have tiny : Tiny W (simple i (node j)) := Tiny.simple i (z := node j) hW (hnodes j)
      exact stable (z := simple i (node j)) tiny
    let offset (b : Box s L × J) := base b * simple i (node b.2)
    let post (u : G s ℤ) := u * simple i t
    have along : IdTrip P Q offset (post ∘ offset) h e := by
      refine IdTrip.batch (x := offset) (y := post ∘ offset) fun g => ?_
      simp only [base, offset, post, Function.comp_apply, mul_assoc, ← simple_add, add_comm _ t]
      exact layer i g.val t ht hd
    exact IdTrip.rematch (x := base) (y := offset) post offsets along
  have word := buffer_word (z := x⁻¹ * y) move
    (hxy.word (by rw [map_mul, map_inv, same, inv_mul_cancel]))
  have initial : Match base (fun b => base b * x) d :=
    buffer_match_batch (x := base) (y := fun b => base b * x) (fun _ => stable hx)
  have repaired := IdTrip.rematch (x := fun b => base b * x) (y := base)
    (· * (x⁻¹ * y)) initial.symm word
  have hcost : (wordLength s : ℝ) * (e + 2*d + 2*d) + 2*d =
      (wordLength s : ℝ) * (e + 4*d) + 2*d := by ring
  simpa only [base, Function.comp_def, mul_assoc, mul_inv_cancel_left, hcost] using repaired

#print axioms finiteBuffer_repair
#print axioms finiteBuffer_match

/-- The manuscript's mask truncation and buffer scale leave room for
right multiplication and for the quotient of the two small masks. -/
theorem finiteBuffer_clearance {s X : ℕ} [NeZero s] (hX : 20000 ≤ X)
    (hs : 1000 ≤ s) (hsX : s ≤ X) (hword : wordLength s ≤ X)
    {H L : ℝ} (hH : (2 : ℝ) ^ (X^2) < H) (hL : Real.exp (-300 * (X : ℝ)) * H ≤ L)
    {x y : G s ℤ} (hx : Tiny (Real.exp (-380 * (X : ℝ)) * H) x)
    (hy : Tiny (Real.exp (-380 * (X : ℝ)) * H) y) :
    let W := Real.exp (-370 * (X : ℝ)) * H
    (s : ℝ)^4 ≤ L ∧ W + L / (8 * (s : ℝ)) ≤ L ∧ Tiny W x ∧ Tiny W (x⁻¹ * y) := by
  intro W
  have hX₀ : 0 ≤ (X : ℝ) := Nat.cast_nonneg _
  have hX₁ : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hs₁ : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have hsX' : (s : ℝ) ≤ X := by exact_mod_cast hsX
  have hwX : (wordLength s : ℝ) ≤ X := by exact_mod_cast hword
  have ht := finiteWitt_height_room hX hH
  have hH₀ := (Real.exp_pos _).trans ht
  have scale (a : ℝ) : Real.exp ((10000-a) * (X : ℝ)) ≤ Real.exp (-a * (X : ℝ)) * H := by
    calc
      _ = Real.exp (-a * (X : ℝ)) * Real.exp (10000 * (X : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ht.le (Real.exp_nonneg _)
  have hpow := Real.pow_div_factorial_le_exp (9700 * (X : ℝ)) (by positivity) 4
  norm_num [Nat.factorial] at hpow
  have hbox : (s : ℝ)^4 ≤ L := calc
    _ ≤ (X : ℝ)^4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hsX' _
    _ ≤ (9700 * (X : ℝ))^4 / 24 := by rw [mul_pow]; nlinarith only [pow_nonneg hX₀ 4]
    _ ≤ _ := hpow
    _ ≤ _ := by simpa only [show (10000 - 300 : ℝ) = 9700 by norm_num] using (scale 300).trans hL
  have hcut : 2 * W ≤ L := by
    have htwo : 2 ≤ Real.exp (70 * (X : ℝ)) := by
      linarith only [hX₁, Real.add_one_le_exp (70 * (X : ℝ))]
    calc
      _ ≤ Real.exp (70 * (X : ℝ)) * W := mul_le_mul_of_nonneg_right htwo (by dsimp [W]; positivity)
      _ = Real.exp (-300 * (X : ℝ)) * H := by
        dsimp [W]
        rw [← mul_assoc, ← Real.exp_add, show 70 * (X : ℝ) + -370 * (X : ℝ) = -300 * X by ring]
      _ ≤ _ := hL
  let V := Real.exp (-380 * (X : ℝ)) * H
  have hsV : (s : ℝ) ≤ V := by
    refine hsX'.trans ((show (X : ℝ) ≤ Real.exp (9620 * (X : ℝ)) by
      linarith only [hX₀, Real.add_one_le_exp (9620 * (X : ℝ))]).trans ?_)
    simpa only [show (10000 - 380 : ℝ) = 9620 by norm_num] using scale 380
  have hV : 0 ≤ V := (Nat.cast_nonneg _).trans hsV
  have hWV : Real.exp (10 * (X : ℝ)) * V = W := by
    dsimp [V, W]
    rw [← mul_assoc, ← Real.exp_add, show 10 * (X : ℝ) + -380 * (X : ℝ) = -370 * X by ring]
  have hE : 2 * (X : ℝ) + 2 ≤ Real.exp (10 * (X : ℝ)) := by
    linarith only [hX₁, Real.add_one_le_exp (10 * (X : ℝ))]
  refine ⟨hbox, ?_, hx.mono ?_, ((hx.inv hV).mul hy).mono ?_⟩
  · have hL₀ := (pow_nonneg (Nat.cast_nonneg (α := ℝ) s) 4).trans hbox
    have hd : L / (8 * (s : ℝ)) ≤ L / 2 :=
      div_le_div_of_nonneg_left hL₀ (by norm_num) (by linarith only [hs₁])
    linarith only [hcut, hd]
  · exact (le_mul_of_one_le_left hV (by linarith only [hE, hX₁])).trans_eq hWV
  · calc
      _ ≤ V + (X : ℝ) * (V + V) + V := by gcongr
      _ = (2 * (X : ℝ) + 2) * V := by ring
      _ ≤ Real.exp (10 * (X : ℝ)) * V := mul_le_mul_of_nonneg_right hE hV
      _ = W := hWV

#print axioms finiteBuffer_clearance

/-- The fixed-degree Hermite slots supply every letter of the buffer repair
with a uniform row-height bound. The modulus is `ℓ^b` throughout the word. -/
theorem finiteBuffer_repair_at_cutoff {s m ν q n T b ℓ : ℕ} [NeZero s]
    {a σ X bound D L W : ℝ} {P : PacketSys (G s ℤ)}
    (fit : Fits s a σ q m ν) (strong : P.Strong a q)
    (hm : 0 < m) (hν : 0 < ν) (hb : 0 < b) (hp : ℓ.Prime) (hlarge : m ≤ ℓ)
    (dim : ∀ (p : ℕ) [Fact p.Prime], (Fintype.card (P p).V : ℝ) ≤ D * Fintype.card (P p).B)
    (hD : D ≤ bound) (hX : 20000 ≤ X) (hbound : 0 ≤ bound) (hboundX : bound ≤ X)
    (hnX : (n : ℝ) ≤ X) (hq : 0 < q) (hT : (T : ℝ) ≤ 2 * (n : ℝ) * q)
    (hbT : (b : ℝ) ≤ Real.exp (-10 * X) * T) (hνq : (q : ℝ) * Real.exp (-X) / 2 ≤ ν)
    (hs : 1000 ≤ s) (hL : (s : ℝ)^4 ≤ L) (hW : 0 ≤ W)
    (hsize : W + L / (8 * (s : ℝ)) ≤ L) (hmW : (m : ℝ) ≤ Real.exp W)
    {x y : G s ℤ} (hx : Tiny W x) (hxy : Tiny W (x⁻¹ * y))
    (same : reduceHom s ℓ x = reduceHom s ℓ y) :
    let d := Real.exp (-L / (16 * (s : ℝ)))
    let h := 10 * (m : ℝ) * ν * Real.log (2 + m + Real.exp W) +
      (Real.log m + Real.log ν + b * Real.log ℓ)
    let e := 10 * (s : ℝ)^3 * σ / a + Real.exp (-8 * X)
    IdTrip P (ℓ^b) (fun r : Box s L × Slot m ν => r.1.val * x) (fun r => r.1.val * y)
      (wordLength s * h) (wordLength s * (e + 4 * d) + 2 * d) := by
  intro d h e
  refine finiteBuffer_repair (fun j : Slot m ν => (j.1.val : ℤ))
    hs hL hW hsize ?_ ?_ hx hxy same
  · intro j
    push_cast
    rw [abs_of_nonneg (by positivity)]
    exact (Nat.cast_le.mpr j.1.isLt.le).trans hmW
  · intro i g t ht hd
    have hd' : (ℓ : ℤ) ∣ 0 - t := by simpa using hd
    obtain ⟨A, good, cong⟩ := finiteTransport_corrected_layer fit strong hm hν hb hp hlarge dim
      hD hX hbound hboundX hnX hq hT hbT hνq i g hd' (.inr ⟨rfl, rfl⟩)
    have hlog := Real.log_le_log (show 0 < 2 + (m : ℝ) + |(t : ℝ)| by positivity)
      (add_le_add_right ht (2 + (m : ℝ)))
    exact IdTrip.mk (good.mono
      (add_le_add_left (mul_le_mul_of_nonneg_left hlog (by positivity)) _) le_rfl)
      (cong.trans (red_one _))

#print axioms finiteBuffer_repair_at_cutoff

/-- Put the target Hermite matrix and all of its prime-power simulations
on the same slot list. The row-height charge depends on the scenario. -/
theorem finiteTransport_family_layer {s m ν q n T : ℕ} {I : Type} {a σ X bound D : ℝ}
    {P : PacketSys (G s ℤ)} (fit : Fits s a σ q m ν) (strong : P.Strong a q)
    (hm : 0 < m) (hν : 0 < ν) (ℓ b : I → ℕ) (hb : ∀ i, 0 < b i)
    (prime : ∀ i, (ℓ i).Prime) (hlarge : ∀ i, m ≤ ℓ i)
    (dim : ∀ (p : ℕ) [Fact p.Prime], (Fintype.card (P p).V : ℝ) ≤ D * Fintype.card (P p).B)
    (hD : D ≤ bound) (hX : 20000 ≤ X) (hbound : 0 ≤ bound) (hboundX : bound ≤ X)
    (hnX : (n : ℝ) ≤ X) (hq : 0 < q) (hT : (T : ℝ) ≤ 2 * (n : ℝ) * q)
    (hbT : ∀ i, (b i : ℝ) ≤ Real.exp (-10 * X) * T)
    (hνq : (q : ℝ) * Real.exp (-X) / 2 ≤ ν)
    (r : Fin s) (g : Option I → G s ℤ) (t : Option I → ℤ)
    (congruent : ∀ i, (ℓ i : ℤ) ∣ t none - t (some i)) :
    let cost (i : Option I) := 10 * (m : ℝ) * ν * Real.log (2 + m + |(t i : ℝ)|)
    let h (i : Option I) := cost i + i.elim 0 (fun j => Real.log m + Real.log ν + b j * Real.log (ℓ j))
    FamilyTrip P (fun i => ℓ i ^ b i)
      (fun i (j : Slot m ν) => g i * simple r (j.1.val : ℤ))
      (fun i j => g i * simple r (t i + j.1.val)) h
      (10 * (s : ℝ)^3 * σ / a + Real.exp (-8 * X)) := by
  intro cost h
  choose M good reduce using fun i =>
    finiteTransport_corrected_layer fit strong hm hν (hb i) (prime i) (hlarge i) dim
      hD hX hbound hboundX hnX hq hT (hbT i) hνq r (g (some i)) (congruent i) (.inl rfl)
  refine ⟨fun i => i.elim (matrix (t none)) M, ?_, reduce⟩
  intro i
  cases i with
  | none =>
    exact (fit.good P strong r (g none) (t none)).mono
      (by dsimp [h, cost]; rw [add_zero]) (le_add_of_nonneg_right (Real.exp_nonneg _))
  | some i => exact good i

#print axioms finiteTransport_family_layer

end RadicalMultiplicity
