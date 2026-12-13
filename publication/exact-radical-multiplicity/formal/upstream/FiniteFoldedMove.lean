import FiniteTransportLayer
import FiniteFoldedNetwork
import OAI.NumberTheory.ABC.Effective.Fold.SmallMasks

/-! Realize the elementary moves of the folded path by reducing masks on
the helper labels, applying a corrected Hermite move, and reconnecting
the two ends on the same buffer. -/

namespace RadicalMultiplicity

open OAI.NumberTheory.ABC.Decoder OAI.NumberTheory.ABC.Transport
open OAI.NumberTheory.ABC.Transport.Hermite
open OAI.NumberTheory.ABC.Effective.Fold

noncomputable section

private def residueShift (s ℓ : ℕ) (t : ℤ) : ℤ := t % (ℓ ^ s : ℕ)

private theorem residueShift_small {s ℓ : ℕ} (hℓ : 0 < ℓ) (t : ℤ) :
    |(residueShift s ℓ t : ℝ)| ≤ ((ℓ ^ s : ℕ) : ℝ) := by
  have hp : 0 < ((ℓ ^ s : ℕ) : ℤ) := by exact_mod_cast pow_pos hℓ s
  exact_mod_cast (abs_of_nonneg (Int.emod_nonneg t hp.ne')).le.trans
    (Int.emod_lt_of_pos t hp).le

private theorem residueMask_small {s ℓ : ℕ} (hℓ : 0 < ℓ) {V : ℝ} (hV : 0 ≤ V)
    (modulus : ((ℓ ^ s : ℕ) : ℝ) ≤ Real.exp V) (g : G s ℤ) :
    Tiny V (reduce ℓ g) := by
  apply Tiny.of_entry hV
  intro r
  rw [reduce, entry_ofEntry]
  exact (residueShift_small hℓ (entry g r)).trans modulus

private def maskRep {s : ℕ} {I : Type} (ℓ : I → ℕ) (g : G s ℤ) : Option I → G s ℤ
  | none => g
  | some i => reduce (ℓ i) g

private def shiftRep (s : ℕ) {I : Type} (ℓ : I → ℕ) (t : ℤ) : Option I → ℤ
  | none => t
  | some i => residueShift s (ℓ i) t

private theorem shiftRep_zero {s : ℕ} {I : Type} (ℓ : I → ℕ) (i : Option I) :
    shiftRep s ℓ 0 i = 0 := by cases i <;> simp [shiftRep, residueShift]

private theorem shiftRep_congr {s : ℕ} [NeZero s] {I : Type} (ℓ : I → ℕ) (t : ℤ) (i : I) :
    (ℓ i : ℤ) ∣ shiftRep s ℓ t none - shiftRep s ℓ t (some i) := by
  exact dvd_trans (b := ((ℓ i ^ s : ℕ) : ℤ))
    (by exact_mod_cast dvd_pow_self (ℓ i) (NeZero.ne s)) Int.dvd_self_sub_emod

private def maskAtNode {s : ℕ} {I : Type} (ℓ : I → ℕ)
    (g : G s ℤ) (r : Fin s) (t node : ℤ) (i : Option I) : G s ℤ :=
  maskRep ℓ g i * simple r (shiftRep s ℓ t i + node)

private theorem maskAtNode_mod {s : ℕ} {I : Type} (ℓ : I → ℕ)
    (g : G s ℤ) (r : Fin s) (t node : ℤ) (i : I) :
    reduceHom s (ℓ i) (maskAtNode ℓ g r t node (some i)) =
    reduceHom s (ℓ i) (maskAtNode ℓ g r t node none) := by
  simp only [maskAtNode, shiftRep, residueShift, maskRep, map_mul, reduceHom_reduce, reduceHom_simple,
    Int.cast_add, ZMod.intCast_mod]

private theorem maskAtNode_small {s : ℕ} {I : Type} {ℓ : I → ℕ} (hℓ : ∀ i, 0 < ℓ i)
    {V : ℝ} (hV : 8 ≤ V) (hsV : 8 * (s : ℝ) ≤ V)
    (modulus : ∀ i, ((ℓ i ^ s : ℕ) : ℝ) ≤ Real.exp (V / 8))
    (g : G s ℤ) (r : Fin s) (t node : ℤ) (hnode : |(node : ℝ)| ≤ Real.exp (V / 8)) (i : I) :
    Tiny V (maskAtNode ℓ g r t node (some i)) := by
  have hV₀ : 0 ≤ V := by linarith
  have hr := residueMask_small (hℓ i) (by positivity : 0 ≤ V / 8) (modulus i) g
  have ht : |((shiftRep s ℓ t (some i) + node : ℤ) : ℝ)| ≤ Real.exp (V / 4) := by
    have hs := (residueShift_small (s := s) (hℓ i) t).trans (modulus i)
    have htwo : 2 ≤ Real.exp (V / 8) := by linarith only [hV, Real.add_one_le_exp (V / 8)]
    push_cast
    calc
      _ ≤ |(shiftRep s ℓ t (some i) : ℝ)| + |(node : ℝ)| := abs_add_le ..
      _ ≤ Real.exp (V / 8) + Real.exp (V / 8) := add_le_add hs hnode
      _ ≤ Real.exp (V / 8) * Real.exp (V / 8) := by
        linarith only [mul_le_mul_of_nonneg_right htwo (Real.exp_nonneg (V / 8))]
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  exact (hr.mul (Tiny.simple r (by positivity : 0 ≤ V / 4) ht)).mono (by linarith only [hsV, hV₀])

/-- The canonical representative in each scenario is multiplied on the
left by the buffer mask. -/
def finiteFoldedEncoding {s : ℕ} {I B : Type} (ℓ : I → ℕ) (pad : B → G s ℤ) :
    Option I → G s ℤ → B → G s ℤ :=
  fun i g b => pad b * maskRep ℓ g i

/-- A corrected node layer can be connected to the canonical encoding
on both ends using just the identity repairs on the pad. -/
theorem finiteFolded_node_transport {s : ℕ} {I B J : Type} [Fintype B] [Fintype J]
    {P : PacketSys (G s ℤ)} {ℓ Q : I → ℕ} {pad : B → G s ℤ} {node : J → ℤ}
    {V e δ : ℝ} {h fee : Option I → ℝ}
    (hℓ : ∀ i, 0 < ℓ i) (hV : 8 ≤ V) (hsV : 8 * (s : ℝ) ≤ V)
    (modulus : ∀ i, ((ℓ i ^ s : ℕ) : ℝ) ≤ Real.exp (V / 8))
    (hnode : ∀ j, |(node j : ℝ)| ≤ Real.exp (V / 8))
    (hfee : 0 ≤ fee none) (hδ : 0 ≤ δ)
    (repair : ∀ i {x y}, Tiny V x → Tiny V y → reduceHom s (ℓ i) x = reduceHom s (ℓ i) y →
      IdTrip P (Q i) (fun b => pad b * x) (fun b => pad b * y) (fee (some i)) δ)
    (g v : G s ℤ) (r : Fin s) (t : ℤ)
    (layer : FamilyTrip P Q
      (fun i j => maskAtNode ℓ (v * g) r 0 (node j) i)
      (fun i j => maskAtNode ℓ (v * g) r t (node j) i) h e) :
    FamilyTrip P Q
      (encode (finiteFoldedEncoding ℓ pad) v (fun j => g * simple r (node j)))
      (encode (finiteFoldedEncoding ℓ pad) v (fun j => (g * simple r t) * simple r (node j)))
      (fee + h + fee) (δ + e + δ) := by
  let f := finiteFoldedEncoding ℓ pad
  let a (u : ℤ) (i : Option I) (j : J) := maskAtNode ℓ (v * g) r u (node j) i
  let left (u : ℤ) (j : J) := g * simple r (u + node j)
  have eq (u : ℤ) (j : J) : a u none j = v * left u j := by
    simp only [a, left, maskAtNode, maskRep, shiftRep, mul_assoc]
  have comp (u : ℤ) (j : J) (i : I) :
      reduceHom s (ℓ i) (a u (some i) j) = reduceHom s (ℓ i) (maskRep ℓ (v * left u j) (some i)) := by
    exact (maskAtNode_mod ℓ (v * g) r u (node j) i).trans (by
      change reduceHom s (ℓ i) (a u none j) = _
      rw [eq]; simp [maskRep])
  have small (u : ℤ) (j : J) (i : I) : Tiny V (a u (some i) j) :=
    maskAtNode_small hℓ hV hsV modulus (v * g) r u (node j) (hnode j) i
  have repSmall (u : ℤ) (j : J) (i : I) : Tiny V (maskRep ℓ (v * left u j) (some i)) :=
    (residueMask_small (hℓ i) (by positivity : 0 ≤ V / 8) (modulus i) _).mono (by linarith)
  have into (j : J) : FamilyTrip P Q (fun i b => f i (v * left 0 j) b) (fun i b => pad b * a 0 i j) fee δ := by
    apply finiteFolded_amend (funext fun b => by simp only [f, finiteFoldedEncoding, maskRep, eq]) hfee hδ
    intro i
    exact repair i (repSmall 0 j i) (small 0 j i) (comp 0 j i).symm
  have out (j : J) : FamilyTrip P Q (fun i b => pad b * a t i j) (fun i b => f i (v * left t j) b) fee δ := by
    apply finiteFolded_amend (funext fun b => by simp only [f, finiteFoldedEncoding, maskRep, eq]) hfee hδ
    intro i
    exact repair i (small t j i) (repSmall t j i) (comp t j i)
  have key := finiteFolded_attach (v := v) (x := left 0) (y := left t) into layer out
  have start : left 0 = (fun j => g * simple r (node j)) := by funext j; simp only [left, zero_add]
  have stop : left t = (fun j => (g * simple r t) * simple r (node j)) := by
    funext j
    simp only [left, simple_add, mul_assoc]
  rw [start, stop] at key
  exact key

#print axioms finiteFolded_node_transport

/-- Row-height charge at one folded move. The helper bound is uniform
across the simulation primes. -/
def finiteFoldedCharge {I : Type} (m ν : ℕ) (U V cap : ℝ) (fee : Option I → ℝ) :
    Option I → ℝ :=
  fee + (fun i => i.elim
    (10 * (m : ℝ) * ν * Real.log (2 + m + Real.exp (2 * U)))
    (fun _ => 10 * (m : ℝ) * ν * Real.log (2 + m + Real.exp (V / 8)) +
      (Real.log m + Real.log ν + cap))) + fee

/-- The ordinary and corrected Hermite matrices, together with the
buffer repairs, supply the folded box expansion's elementary moves. -/
theorem finiteFolded_lines {s m ν q n T : ℕ} [NeZero s] {I B : Type} [Fintype B]
    {a σ X bound D U V cap δ : ℝ} {P : PacketSys (G s ℤ)} {pad : B → G s ℤ}
    {fee : Option I → ℝ} (fit : Fits s a σ q m ν) (strong : P.Strong a q)
    (hm : 0 < m) (hν : 0 < ν) (ℓ b : I → ℕ) (hb : ∀ i, 0 < b i)
    (prime : ∀ i, (ℓ i).Prime) (hlarge : ∀ i, m ≤ ℓ i)
    (dim : ∀ (p : ℕ) [Fact p.Prime], (Fintype.card (P p).V : ℝ) ≤ D * Fintype.card (P p).B)
    (hD : D ≤ bound) (hX : 20000 ≤ X) (hbound : 0 ≤ bound) (hboundX : bound ≤ X)
    (hnX : (n : ℝ) ≤ X) (hq : 0 < q) (hT : (T : ℝ) ≤ 2 * (n : ℝ) * q)
    (hbT : ∀ i, (b i : ℝ) ≤ Real.exp (-10 * X) * T)
    (hνq : (q : ℝ) * Real.exp (-X) / 2 ≤ ν)
    (hcap : ∀ i, (b i : ℝ) * Real.log (ℓ i) ≤ cap)
    (hV : 8 ≤ V) (hsV : 8 * (s : ℝ) ≤ V)
    (modulus : ∀ i, ((ℓ i ^ s : ℕ) : ℝ) ≤ Real.exp (V / 8))
    (hmU : (m : ℝ) ≤ Real.exp (U / 4)) (hmV : (m : ℝ) ≤ Real.exp (V / 8))
    (hfee : 0 ≤ fee none) (hδ : 0 ≤ δ)
    (repair : ∀ i {x y}, Tiny V x → Tiny V y → reduceHom s (ℓ i) x = reduceHom s (ℓ i) y →
      IdTrip P (ℓ i ^ b i) (fun j => pad j * x) (fun j => pad j * y) (fee (some i)) δ) :
    Expansion.Lines (finiteFoldedRouting P (fun i => ℓ i ^ b i) (finiteFoldedEncoding ℓ pad))
      (fun j : Slot m ν => (j.1.val : ℤ)) U (finiteFoldedCharge m ν U V cap fee)
      (δ + (10 * (s : ℝ)^3 * σ / a + Real.exp (-8 * X)) + δ) := by
  let E := 10 * (s : ℝ)^3 * σ / a + Real.exp (-8 * X)
  let h : Option I → ℝ := fun i => i.elim
    (10 * (m : ℝ) * ν * Real.log (2 + m + Real.exp (2*U)))
    (fun _ => 10 * (m : ℝ) * ν * Real.log (2 + m + Real.exp (V/8)) +
      (Real.log m + Real.log ν + cap))
  let node (j : Slot m ν) := (j.1.val : ℤ)
  have nodeBound (B : ℝ) (hB : (m : ℝ) ≤ Real.exp B) (j : Slot m ν) :
      |(node j : ℝ)| ≤ Real.exp B := by
    dsimp [node]; push_cast
    rw [abs_of_nonneg (by positivity)]
    exact (Nat.cast_le.mpr j.1.isLt.le).trans hB
  refine ⟨nodeBound _ hmU, ?_⟩
  intro r g t ht
  let f := finiteFoldedEncoding ℓ pad
  let Q (i : I) := ℓ i ^ b i
  have charge {u : ℤ} {z : ℝ} (hu : |(u : ℝ)| ≤ Real.exp z) :
      10 * (m : ℝ) * ν * Real.log (2 + m + |(u : ℝ)|) ≤
      10 * (m : ℝ) * ν * Real.log (2 + m + Real.exp z) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (add_le_add_right hu _)) (by positivity)
  have raw (u : ℤ) (hu : |(u : ℝ)| ≤ Real.exp (2 * U)) (g₀ : G s ℤ) :
      FamilyTrip P Q (fun i j => maskAtNode ℓ g₀ r 0 (node j) i)
        (fun i j => maskAtNode ℓ g₀ r u (node j) i) h E := by
    have raw₀ := finiteTransport_family_layer fit strong hm hν ℓ b hb prime hlarge dim
      hD hX hbound hboundX hnX hq hT hbT hνq r (maskRep ℓ g₀) (shiftRep s ℓ u)
      (shiftRep_congr ℓ u)
    simp only [maskAtNode, shiftRep_zero, zero_add]
    refine raw₀.mono (fun i => ?_) le_rfl
    cases i with
    | none => simpa only [h, Option.elim, shiftRep, add_zero] using charge hu
    | some i =>
      have hun := (residueShift_small (s := s) (prime i).pos u).trans (modulus i)
      dsimp [h]
      exact add_le_add (charge (u := shiftRep s ℓ u (some i)) hun)
        (add_le_add_right (hcap i) _)
  have go (g₀ v : G s ℤ) (u : ℤ) (hu : |(u : ℝ)| ≤ Real.exp (2 * U)) :
      FamilyTrip P Q (encode f v (fun j => g₀ * simple r (node j)))
        (encode f v (fun j => (g₀ * simple r u) * simple r (node j)))
        (fee + h + fee) (δ + E + δ) :=
    finiteFolded_node_transport (fun i => (prime i).pos) hV hsV modulus (nodeBound _ hmV)
      hfee hδ repair g₀ v r u (raw u hu (v * g₀))
  have hmight : h none ≤ (fee + h + fee) none := by
    change h none ≤ fee none + h none + fee none
    linarith only [hfee]
  have leak : 10 * (s : ℝ)^3 * σ / a ≤ δ + E + δ := by
    dsimp [E]; linarith only [hδ, Real.exp_nonneg (-8 * X)]
  have ht' : |((-t : ℤ) : ℝ)| ≤ Real.exp (2*U) := by rwa [Int.cast_neg, abs_neg]
  have cancel : (fun j : Slot m ν => ((g * simple r t) * simple r (-t)) * simple r (node j)) =
      (fun j => g * simple r (node j)) := by
    funext j
    rw [mul_assoc g, ← simple_add, add_neg_cancel, simple_zero, mul_one]
  change FoldRide P Q f (fun j => g * simple r (node j))
    (fun j => (g * simple r t) * simple r (node j)) (fee + h + fee) (δ + E + δ)
  refine ⟨⟨⟨matrix t, ?_⟩, ⟨matrix (-t), ?_⟩⟩, fun v => go g v t ht, fun v => ?_⟩
  · have g₀ := (fit.good P strong r g t).mono ((charge ht).trans hmight) leak
    simpa only [node, mul_assoc, ← simple_add] using g₀
  · have g₀ := (fit.good P strong r (g * simple r t) (-t)).mono ((charge ht').trans hmight) leak
    have goBack : Good P (fun j => (g * simple r t) * simple r (node j))
        (fun j => ((g * simple r t) * simple r (-t)) * simple r (node j)) (matrix (-t))
        ((fee + h + fee) none) (δ + E + δ) := by
      simpa only [node, mul_assoc, ← simple_add, add_assoc] using g₀
    rwa [cancel] at goBack
  · have back := go (g * simple r t) v (-t) ht'
    rwa [cancel] at back

#print axioms finiteFolded_lines

/-- At the finite height cutoff, the least representatives and the node
offsets fit inside the small mask truncation. -/
theorem finiteFolded_helper_room {s X ℓ : ℕ} (hX : 20000 ≤ X) (hsX : s ≤ X) (hℓ : 0 < ℓ)
    {H : ℝ} (hH : (2 : ℝ) ^ (X^2) < H) (hprime : Real.log ℓ ≤ Real.exp (-399 * (X : ℝ)) * H) :
    let V := Real.exp (-380 * (X : ℝ)) * H
    8 ≤ V ∧ 8 * (s : ℝ) ≤ V ∧ Real.exp (3 * (X : ℝ)) ≤ Real.exp (V / 8) ∧
      ((ℓ ^ s : ℕ) : ℝ) ≤ Real.exp (V / 8) := by
  intro V
  have hX₁ : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hsX' : (s : ℝ) ≤ X := by exact_mod_cast hsX
  have ht := finiteWitt_height_room hX hH
  have hH₀ := (Real.exp_pos _).trans ht
  have hV : 24 * (X : ℝ) ≤ V := calc
    _ ≤ Real.exp (9620 * (X : ℝ)) := by linarith only [hX₁, Real.add_one_le_exp (9620 * (X : ℝ))]
    _ = Real.exp (-380 * (X : ℝ)) * Real.exp (10000 * (X : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    _ ≤ V := mul_le_mul_of_nonneg_left ht.le (Real.exp_nonneg _)
  refine ⟨by linarith only [hV, hX₁], by linarith only [hsX', hV, hX₁],
    Real.exp_le_exp.mpr (by linarith only [hV]), ?_⟩
  have hpow : 0 < (ℓ : ℝ)^s := pow_pos (Nat.cast_pos.mpr hℓ) _
  rw [Nat.cast_pow, ← Real.log_le_iff_le_exp hpow, Real.log_pow]
  have hsroom : 8 * (s : ℝ) ≤ Real.exp (19 * (X : ℝ)) := by
    linarith only [hsX', hX₁, Real.add_one_le_exp (19 * (X : ℝ))]
  have hm := mul_le_mul_of_nonneg_right hsroom
    (show 0 ≤ Real.exp (-399 * (X : ℝ)) * H by positivity)
  have he : Real.exp (19 * (X : ℝ)) * (Real.exp (-399 * (X : ℝ)) * H) = V := by
    dsimp [V]
    rw [← mul_assoc, ← Real.exp_add, show 19 * (X : ℝ) + -399 * X = -380 * X by ring]
  rw [he] at hm
  nlinarith only [hm, mul_le_mul_of_nonneg_left hprime (Nat.cast_nonneg (α := ℝ) s)]

/-- The finite pad provides both directions of the connector for every
pair of small congruent representatives. The row cost uses a common
upper bound on the precision charge. -/
theorem finiteFolded_buffer {s m ν q n T X : ℕ} [NeZero s]
    {a σ bound D H L cap : ℝ} {P : PacketSys (G s ℤ)}
    (fit : Fits s a σ q m ν) (strong : P.Strong a q) (hm : 0 < m) (hν : 0 < ν)
    (hs : 1000 ≤ s) (hsX : s ≤ X) (hword : wordLength s ≤ X) (hnX : n ≤ X)
    (hX : 20000 ≤ X) (hH : (2 : ℝ) ^ (X^2) < H) (hL : Real.exp (-300 * (X : ℝ)) * H ≤ L)
    (dim : ∀ (p : ℕ) [Fact p.Prime], (Fintype.card (P p).V : ℝ) ≤ D * Fintype.card (P p).B)
    (hD : D ≤ bound) (hbound : 0 ≤ bound) (hboundX : bound ≤ X)
    (hq : 0 < q) (hT : (T : ℝ) ≤ 2 * (n : ℝ) * q) (hνq : (q : ℝ) * Real.exp (-(X : ℝ)) / 2 ≤ ν)
    (hmW : (m : ℝ) ≤ Real.exp (Real.exp (-370 * (X : ℝ)) * H))
    {ℓ b : ℕ} (hb : 0 < b) (prime : ℓ.Prime) (hlarge : m ≤ ℓ)
    (hbT : (b : ℝ) ≤ Real.exp (-10 * (X : ℝ)) * T) (hcap : (b : ℝ) * Real.log ℓ ≤ cap)
    {x y : G s ℤ} (hx : Tiny (Real.exp (-380 * (X : ℝ)) * H) x)
    (hy : Tiny (Real.exp (-380 * (X : ℝ)) * H) y)
    (congruent : reduceHom s ℓ x = reduceHom s ℓ y) :
    let W := Real.exp (-370 * (X : ℝ)) * H
    let d := Real.exp (-L / (16 * (s : ℝ)))
    IdTrip P (ℓ^b) (fun j : Box s L × Slot m ν => j.1.val * x) (fun j => j.1.val * y)
      (wordLength s * (10 * (m : ℝ) * ν * Real.log (2 + m + Real.exp W) +
        (Real.log m + Real.log ν + cap)))
      (wordLength s * (10 * (s : ℝ)^3 * σ / a + Real.exp (-8 * (X : ℝ)) + 4*d) + 2*d) := by
  intro W d
  obtain ⟨hL', hsize, hx', hxy'⟩ := finiteBuffer_clearance hX hs hsX hword hH hL hx hy
  have hW : 0 ≤ W := by dsimp [W]; have := (Real.exp_pos _).trans (finiteWitt_height_room hX hH); positivity
  have r := finiteBuffer_repair_at_cutoff fit strong hm hν hb prime hlarge dim hD
    (by exact_mod_cast hX) hbound hboundX (by exact_mod_cast hnX) hq hT hbT hνq hs hL' hW hsize hmW hx' hxy' congruent
  exact r.mono (mul_le_mul_of_nonneg_left (add_le_add_right (add_le_add_right hcap _) _) (Nat.cast_nonneg _)) le_rfl

#print axioms finiteFolded_helper_room
#print axioms finiteFolded_buffer

/-- The folded round trip becomes a simultaneous translation of the pad.
The canonical start and end representatives are connected by the same
identity repair used at the Hermite nodes. -/
theorem finiteFolded_transport_pad {s : ℕ} [NeZero s] {I B : Type} [Fintype B]
    {P : PacketSys (G s ℤ)} {ℓ Q : I → ℕ} {pad : B → G s ℤ}
    {L Y V e δ d : ℝ} {D : ℕ} {h fee : Option I → ℝ}
    (outward : (finiteFoldedRouting P Q (finiteFoldedEncoding ℓ pad)).Shuttle
      (fun v : Box s L => v.val) (fun v : Box s Y => v.val) h e D)
    (hs : 1000 ≤ s) (hY : (s : ℝ)^4 ≤ Y) (y : Option I → ℤ)
    (hy : |(y none : ℝ)| ≤ Real.exp (Y / 2))
    (hyMod : ∀ i, (y none : ZMod (ℓ i ^ s)) = (y (some i) : ZMod (ℓ i ^ s)))
    (hℓ : ∀ i, 0 < ℓ i) (hV : 0 ≤ V)
    (modulus : ∀ i, ((ℓ i ^ s : ℕ) : ℝ) ≤ Real.exp V)
    (hfee : 0 ≤ fee none) (hδ : 0 ≤ δ)
    (small : ∀ x : Box s L, Tiny V x.val)
    (tinyEnd : ∀ (i : I) (x : Box s L), Tiny V (central s (y (some i)) * x.val))
    (matching : ∀ x : Box s L, Match pad (fun b => pad b * x.val) d)
    (repair : ∀ i {x y}, Tiny V x → Tiny V y → reduceHom s (ℓ i) x = reduceHom s (ℓ i) y →
      IdTrip P (Q i) (fun j => pad j * x) (fun j => pad j * y) (fee (some i)) δ) :
    FamilyTrip P Q (fun _ (j : Fin D × B) => pad j.2) (fun i j => central s (y i) * pad j.2)
      (fee + (h + h) + fee) ((d + δ) + (e + Real.exp (-Y / (16 * (s : ℝ))) + e) + (δ + d)) := by
  let f := finiteFoldedEncoding ℓ pad
  obtain ⟨start, _, path⟩ := finiteFolded_central outward hs hY (y none) hy
  have into (j : Fin D) : FamilyTrip P Q (fun _ b => pad b * (start j).val)
      (fun i b => f i (start j).val b) fee δ := by
    apply finiteFolded_amend (by rfl) hfee hδ
    intro i
    exact repair i (small (start j)) (residueMask_small (hℓ i) hV (modulus i) _)
      ((reduceHom_reduce (ℓ i) _).symm)
  have out (j : Fin D) : FamilyTrip P Q (fun i b => f i (central s (y none) * (start j).val) b)
      (fun i b => pad b * (central s (y i) * (start j).val)) fee δ := by
    apply finiteFolded_amend (by rfl) hfee hδ
    intro i
    apply repair i (residueMask_small (hℓ i) hV (modulus i) _) (tinyEnd i (start j))
    simp only [reduceHom_reduce, map_mul, reduceHom_central, hyMod i]
  exact finiteFolded_wrap (fun i b => (central_comm s (y i) (pad b)).symm)
    (fun j => matching (start j)) into path out

#print axioms finiteFolded_transport_pad

end
end RadicalMultiplicity
