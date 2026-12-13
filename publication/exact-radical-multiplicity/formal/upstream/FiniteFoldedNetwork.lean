import OAI.NumberTheory.ABC.Effective.Fold.FoldableTransport
import OAI.NumberTheory.ABC.Effective.Fold.IdentityTransport
import OAI.NumberTheory.ABC.Transport.ExpansionMain
import OAI.NumberTheory.ABC.Transport.BoxMain

/-! Folded routing and the central round trip with finite lists and
scenario-dependent heights. -/

namespace RadicalMultiplicity

open OAI.NumberTheory.ABC.Decoder OAI.NumberTheory.ABC.Transport
open OAI.NumberTheory.ABC.Effective.Fold (FamilyTrip FoldRide encode IdTrip)
open scoped BigOperators

/-- The folded routing works over any encoding and prime-power moduli. -/
def finiteFoldedRouting {G I B : Type} [Semigroup G] [Fintype B]
    (P : PacketSys G) (Q : I → ℕ) (f : Option I → G → B → G) : Routing G (Option I → ℝ) where
  ride := FoldRide P Q f
  mono := FoldRide.mono
  symm := FoldRide.symm
  trans := FoldRide.trans
  reindex := FoldRide.reindex
  of_match := FoldRide.of_match
  batch := FoldRide.batch
  leftTranslate _ := FoldRide.leftTranslate

/-- If the target representatives coincide, repairs reducing to the
identity at the helpers give a congruent change of representatives. -/
theorem finiteFolded_amend {G I B : Type} [Mul G] [Fintype B]
    {P : PacketSys G} {Q : I → ℕ} {x y : Option I → B → G}
    {h : Option I → ℝ} {e : ℝ}
    (target : x none = y none) (h₀ : 0 ≤ h none) (he : 0 ≤ e)
    (helpers : ∀ i, IdTrip P (Q i) (x (some i)) (y (some i)) (h (some i)) e) :
    FamilyTrip P Q x y h e := by
  classical
  choose A good id using helpers
  refine ⟨fun i => i.elim 1 A, ?_, fun i => (id i).trans (red_one (Q i)).symm⟩
  intro i
  cases i with
  | none =>
    apply (Good.one P ?_).mono h₀ le_rfl
    rw [target]
    simpa using mul_nonneg he (Nat.cast_nonneg (α := ℝ) (Fintype.card B))
  | some i => exact good i

/-- Attach the repairs at either end of a simultaneous Hermite layer.
The buffer index is shared across the node blocks. -/
theorem finiteFolded_attach {G I B J : Type} [Semigroup G] [Fintype B] [Fintype J]
    {P : PacketSys G} {Q : I → ℕ} {f : Option I → G → B → G}
    {pad : B → G} {x y : J → G} {v : G}
    {r s : Option I → J → G} {h₁ h₂ h₃ : Option I → ℝ} {e₁ e₂ e₃ : ℝ}
    (first : ∀ j, FamilyTrip P Q (fun i b => f i (v * x j) b)
      (fun i b => pad b * r i j) h₁ e₁)
    (layer : FamilyTrip P Q r s h₂ e₂)
    (last : ∀ j, FamilyTrip P Q (fun i b => pad b * s i j)
      (fun i b => f i (v * y j) b) h₃ e₃) :
    FamilyTrip P Q (encode f v x) (encode f v y) (h₁ + h₂ + h₃) (e₁ + e₂ + e₃) := by
  let raw (t : Option I → J → G) (i : Option I) (jb : J × B) := pad jb.2 * t i jb.1
  have into : FamilyTrip P Q (encode f v x) (raw r) h₁ e₁ :=
    FamilyTrip.batch (x := encode f v x) (y := raw r) first
  have along : FamilyTrip P Q (raw r) (raw s) h₂ e₂ :=
    FamilyTrip.batch_right (x := raw r) (y := raw s) fun b => layer.leftTranslate fun _ => pad b
  have out : FamilyTrip P Q (raw s) (encode f v y) h₃ e₃ :=
    FamilyTrip.batch (x := raw s) (y := encode f v y) last
  exact (into.trans along).trans out

/-- The geometric box word lifts a folded Hermite layer with its full
scenario-dependent cost and with the actual size of the index list. -/
theorem finiteFolded_step {s : ℕ} {I B J : Type} [Fintype B] [Fintype J] [Nonempty J]
    {P : PacketSys (G s ℤ)} {Q : I → ℕ} {f : Option I → G s ℤ → B → G s ℤ}
    {X Y : ℝ} {node : J → ℤ} {h : Option I → ℝ} {e : ℝ}
    (hs : 1000 ≤ s) (hX : (s : ℝ)^4 ≤ X) (hY : Y = (1 + 1 / (8 * (s : ℝ))) * X)
    (move : Expansion.Lines (finiteFoldedRouting P Q f) node X h e) :
    (finiteFoldedRouting P Q f).Shuttle (fun g : Box s X => g.val) (fun g : Box s Y => g.val)
      (wordLength s • h) (wordLength s * (Expansion.strip s X + e + Expansion.strip s X) +
        Expansion.strip s X) (Fintype.card (Box s Y × Box s X × J)) :=
  Expansion.word_shuttle boxTheorems hs hX hY move

/-- Compose a finite folded path without inflating any list to a power of
the packet degree. The height sum is tracked separately at each label. -/
theorem finiteFolded_path {s : ℕ} {I B : Type} [Fintype B] {J : ℕ → Type}
    [∀ i, Fintype (J i)] [∀ i, Nonempty (J i)]
    {P : PacketSys (G s ℤ)} {Q : I → ℕ} {f : Option I → G s ℤ → B → G s ℤ}
    {L : ℝ} (hs : 1000 ≤ s) (hL : (s : ℝ)^4 ≤ L) (j : ℕ)
    (node : ∀ i, J i → ℤ) (h : ℕ → Option I → ℝ) (e : ℕ → ℝ)
    (moves : ∀ i < j, Expansion.Lines (finiteFoldedRouting P Q f)
      (node i) (Expansion.level s L i) (h i) (e i)) :
    let u := Expansion.level (s : ℝ) L
    let d i := Expansion.strip (s : ℝ) (u i)
    (finiteFoldedRouting P Q f).Shuttle (fun g : Box s L => g.val) (fun g : Box s (u j) => g.val)
      (∑ i ∈ Finset.range j, wordLength s • h i)
      (∑ i ∈ Finset.range j, (wordLength s * (d i + e i + d i) + d i))
      (Fintype.card (Box s L) * ∏ i ∈ Finset.range j, Fintype.card (Box s (u (i+1)) × Box s (u i) × J i)) := by
  let R := finiteFoldedRouting P Q f
  have hs₀ : 0 < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hscale (i : ℕ) : (s : ℝ)^4 ≤ Expansion.level s L i :=
    hL.trans (le_mul_of_one_le_left ((pow_nonneg hs₀.le 4).trans hL)
      (one_le_pow₀ (le_add_of_nonneg_right (by positivity))))
  induction j with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Finset.prod_empty, mul_one]
    let Statement (v : ℝ) := R.Shuttle (fun g : Box s L => g.val)
      (fun g : Box s v => g.val) 0 0 (Fintype.card (Box s L))
    have hbase : Statement L := Routing.Shuttle.refl R (fun g : Box s L => g.val)
    exact Eq.mp (congrArg Statement (show L = Expansion.level (s : ℝ) L 0 by simp [Expansion.level])) hbase
  | succ j ih =>
    intro u d
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.prod_range_succ, ← Nat.mul_assoc]
    exact (ih (fun i hi => moves i (Nat.lt_succ_of_lt hi))).trans
      (finiteFolded_step hs (hscale j) (Expansion.level_succ (s : ℝ) L j)
        (moves j (Nat.lt_succ_self j)))

/-- A folded expansion, a top matching, and the translated return furnish
the central part of the transport on equally repeated starting masks. -/
theorem finiteFolded_roundTrip {G I B A C : Type} [Monoid G] [Fintype B] [Fintype A] [Fintype C]
    {P : PacketSys G} {Q : I → ℕ} {f : Option I → G → B → G}
    {x : A → G} {y : C → G} {h : Option I → ℝ} {e d : ℝ} {D : ℕ}
    (outward : (finiteFoldedRouting P Q f).Shuttle x y h e D) (u : G)
    (top : Match y (fun t => u * y t) d) :
    ∃ start : Fin D → A, EvenFibers start ∧
      FamilyTrip P Q (encode f 1 (x ∘ start)) (encode f 1 (fun t => u * x (start t)))
        (h + h) (e + d + e) := by
  let R := finiteFoldedRouting P Q f
  have size : Fintype.card (Fin D) = D := Fintype.card_fin D
  obtain ⟨start, evenStart⟩ := EvenFibers.exists_of_dvd (size.symm ▸ outward.left)
  obtain ⟨stop, evenStop⟩ := EvenFibers.exists_of_dvd (size.symm ▸ outward.right)
  have r : FoldRide P Q f (x ∘ start) (y ∘ stop) h e :=
    outward.ride (size.symm ▸ dvd_refl D) evenStart evenStop
  have m : FoldRide P Q f (y ∘ stop) (fun t => u * y (stop t)) 0 d :=
    R.pullback (R.of_match top) evenStop
  exact ⟨start, evenStart, by simpa only [add_zero, Function.comp_def] using
    ((r.trans m).trans (r.symm.leftTranslate u)).forward 1⟩

/-- Use the actual central matching of the large box in the folded
round trip. -/
theorem finiteFolded_central {s : ℕ} [NeZero s] {I B : Type} [Fintype B]
    {P : PacketSys (G s ℤ)} {Q : I → ℕ} {f : Option I → G s ℤ → B → G s ℤ}
    {L Y : ℝ} {h : Option I → ℝ} {e : ℝ} {D : ℕ}
    (outward : (finiteFoldedRouting P Q f).Shuttle
      (fun v : Box s L => v.val) (fun v : Box s Y => v.val) h e D)
    (hs : 1000 ≤ s) (hY : (s : ℝ)^4 ≤ Y) (t : ℤ) (ht : |(t : ℝ)| ≤ Real.exp (Y / 2)) :
    ∃ start : Fin D → Box s L, EvenFibers start ∧
      FamilyTrip P Q (encode f 1 (fun j => (start j).val))
        (encode f 1 (fun j => central s t * (start j).val)) (h + h)
        (e + Real.exp (-Y / (16 * (s : ℝ))) + e) :=
  finiteFolded_roundTrip outward (central s t) (boxTheorems.match_central hs hY t ht)

/-- Turn a folded central round trip into a family of translations of the
buffer itself. The two boundary matches have zero row-height charge. -/
theorem finiteFolded_wrap {G I B J : Type} [Monoid G] [Fintype B] [Fintype J]
    {P : PacketSys G} {Q : I → ℕ} {f : Option I → G → B → G} {pad : B → G}
    {x : J → G} {shift : Option I → G} {h₁ h₂ h₃ : Option I → ℝ} {e₁ e₂ e₃ d : ℝ}
    (comm : ∀ i b, pad b * shift i = shift i * pad b)
    (matching : ∀ j, Match pad (fun b => pad b * x j) d)
    (enter : ∀ j, FamilyTrip P Q (fun _ b => pad b * x j) (fun i b => f i (x j) b) h₁ e₁)
    (path : FamilyTrip P Q (encode f 1 x) (encode f 1 (fun j => shift none * x j)) h₂ e₂)
    (leave : ∀ j, FamilyTrip P Q (fun i b => f i (shift none * x j) b)
      (fun i b => pad b * (shift i * x j)) h₃ e₃) :
    FamilyTrip P Q (fun _ (jb : J × B) => pad jb.2)
      (fun i jb => shift i * pad jb.2)
      (h₁ + h₂ + h₃) ((d + e₁) + e₂ + (e₃ + d)) := by
  have first (j : J) :
      FamilyTrip P Q (fun _ => pad) (fun i b => f i (x j) b) h₁ (d + e₁) := by
    have m : FamilyTrip P Q (fun _ => pad) (fun _ b => pad b * x j) 0 d :=
      FamilyTrip.of_match P (matching j) (fun _ => id)
    simpa only [zero_add] using m.trans (enter j)
  have last (j : J) :
      FamilyTrip P Q (fun i b => f i (shift none * x j) b)
        (fun i b => shift i * pad b) h₃ (e₃ + d) := by
    have m : FamilyTrip P Q (fun i b => shift i * (pad b * x j)) (fun i b => shift i * pad b) 0 d :=
      FamilyTrip.of_match P (matching j).symm (fun i g => shift i * g)
    have eq (i : Option I) (b : B) :
        pad b * (shift i * x j) = shift i * (pad b * x j) := by
      rw [← mul_assoc, comm, mul_assoc]
    have m' : FamilyTrip P Q (fun i b => pad b * (shift i * x j)) (fun i b => shift i * pad b) 0 d := by
      simpa only [eq] using m
    simpa only [add_zero] using (leave j).trans m'
  have ff : FamilyTrip P Q (fun _ (jb : J × B) => pad jb.2) (fun i jb => f i (x jb.1) jb.2)
      h₁ (d + e₁) := FamilyTrip.batch first
  have ll : FamilyTrip P Q (fun i (jb : J × B) => f i (shift none * x jb.1) jb.2)
      (fun i jb => shift i * pad jb.2) h₃ (e₃ + d) := FamilyTrip.batch last
  have p : FamilyTrip P Q (fun i (jb : J × B) => f i (x jb.1) jb.2)
      (fun i jb => f i (shift none * x jb.1) jb.2) h₂ e₂ := by
    have enc (z : J → G) : encode f 1 z = (fun i jb => f i (z jb.1) jb.2) := by
      funext i jb
      change f i (1 * z jb.1) jb.2 = f i (z jb.1) jb.2
      rw [one_mul]
    rw [enc x, enc (fun j => shift none * x j)] at path
    exact path
  exact (ff.trans p).trans ll

#print axioms finiteFolded_amend
#print axioms finiteFolded_attach
#print axioms finiteFolded_step
#print axioms finiteFolded_path
#print axioms finiteFolded_roundTrip
#print axioms finiteFolded_central
#print axioms finiteFolded_wrap

end RadicalMultiplicity
