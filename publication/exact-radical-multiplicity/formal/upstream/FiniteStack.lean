module

import all OAI.NumberTheory.ABC.Cost.StackBoundApply
public import FinitePlaneRectangle
public import OAI.NumberTheory.ABC.Cost.RestoreTest
public import OAI.NumberTheory.ABC.Cost.FocusSpec
import OAI.NumberTheory.ABC.Cost.ProbeRank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.ZMod.Basic
public import OAI.NumberTheory.EffectiveVojta.Obstruction.CongruenceCost
public import OAI.NumberTheory.EffectiveVojta.Obstruction.TransportCosts

/-! The helper and target stacks use the same mask, channel, and probe
indices for characteristic-zero pricing and the rectangle test. -/

@[expose] public section

namespace RadicalMultiplicity

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ABC.Cost.Restore
open OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost (CanDecode)
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.Transcendence.MatrixApprox
open scoped Kronecker Classical

noncomputable section

variable {F I D A C B V Row Col : Type} {n : ℕ}

abbrev FiniteStackBase (n : ℕ) (I D A C Col : Type) :=
  (Fin n → A) × (Fin n → D) × (Option I × Unit × (Fin n → D) × Col) × (Fin n → C)

abbrev finiteStackLayout (s : FourSiteScene) (n : ℕ) (I D A C Row Col : Type) :
    Layout Plane (FiniteStackBase n I D A C Col × Row) :=
  StackBound.layout s.A s.L s.M s.T _ _ _ _ _

/-- The entries of a stack, with both endpoint masks enforced. -/
def finiteStack [CommRing F] (m : D → A) (l : D → C)
    (R : Option I → Fin n → Matrix D D F) (P : Option I → Unit → Matrix Row Col F) :
    FiniteStackBase n I D A C Col × Row → F :=
  fun ((a,x,(i,j,y,k),e),r) =>
    if a = m ∘ x ∧ e = l ∘ y then (∏ t, R i t (y t) (x t))*P i j r k else 0

def finiteStackHelpers [AddGroup F] (S : Option I → Bool → Matrix Row Col F) :
    Option I → Unit → Matrix Row Col F
  | none, _ => 0
  | some i, _ => S (some i) false - S (some i) true

def finiteStackTarget [Zero F] (P : Matrix Row Col F) : Option I → Unit → Matrix Row Col F
  | none, _ => P
  | some _, _ => 0

/-- Read one helper block at the target tag, and read the zero target
block at all other tags. The marking bit and tag are both at M. -/
def finiteStackRead (i : I) (bit : Bool) (z : FiniteStackBase n I D A C Col × Row) :
    FiniteStackBase n I D A C Col × Row :=
  let ((a,x,(label,j,y,k),e),r) := z
  ((a,x,(if bit then label.elim (some i) (fun _ => none) else label,j,y,k),e),r)

private theorem finiteStack_read_local (s : FourSiteScene) (i : I) :
    let L := finiteStackLayout s n I D A C Row Col
    ((Layout.atom s.M Bool).prod L).Local L
      (fun (b,z) => finiteStackRead i b z) := by
  intro L
  rintro t ⟨b, ⟨a,x,m,e⟩,r⟩ ⟨b', ⟨a',x',m',e'⟩,r'⟩ ⟨hb,⟨ha,hx,hm,he⟩,hr⟩
  refine ⟨⟨ha,hx,fun hit => ?_,he⟩,hr⟩
  obtain rfl : b = b' := hb hit
  obtain rfl : m = m' := hm hit
  rfl

open OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost (markedTensor_pull transfer_markedTensor)

/-- Both price transfers on the actual stack layout used by the
benchmark and the rectangle test. -/
theorem finiteStack_marked_price [Field F] [NumberField F]
    [Fintype I] [Nonempty I] [Finite D] [Finite A] [Finite C]
    [Finite Row] [Finite Col]
    (s : FourSiteScene) (P : ColdPrice F) (menu : HeightPrice.Menu P)
    {sites : Finset Plane} (hM : s.M ∈ sites)
    (hL : (finiteStackLayout s n I D A C Row Col).supp ⊆ sites)
    {m : ℕ} {ζ h e : ℝ} (hζ : 0 < ζ) (hζ' : 2*ζ ≤ 1) (hh : 0 ≤ h)
    (he : 0 ≤ e) (hm : (m:ℝ)*e ≤ ζ*h/4)
    (size : 16 + 8 * Real.log (Nat.card (Fin m × (Fin m →
      FiniteStackBase n I D A C Col × Row))) ≤ ζ*h)
    (U Δ Z : FiniteStackBase n I D A C Col × Row → ℤ)
    (heightU : ∀ j, |(U j:ℝ)| ≤ Real.exp e)
    (heightΔ : ∀ j, |(Δ j:ℝ)| ≤ Real.exp (4*h))
    (heightZ : ∀ j, |(Z j:ℝ)| ≤ Real.exp (4*h))
    (d : I → ℤ) (hd : Pairwise fun i j => IsCoprime (d i) (d j))
    (gainΔ : ∀ j, |(Δ j:ℝ)| ≤ Real.exp (Real.log |(↑(∏ i, d i):ℝ)|-3*ζ*h/4))
    (congΔ : ∀ i j, d i ∣ Δ j - U (finiteStackRead i true j))
    (g : ℤ) (gainZ : ∀ j, |(Z j:ℝ)| ≤ Real.exp (Real.log |(g:ℝ)|-3*ζ*h/4))
    (congZ : ∀ j, g ∣ Z j - Δ j) :
    let L := finiteStackLayout s n I D A C Row Col
    let up := Int.castRingHom F
    P.val (wave L s.M m) (markedTensor m (up ∘ U) (up ∘ Z)) ≤
      m • P.val L (up ∘ U) + ↑((Flat.width sites+1)*300/ζ) := by
  intro L up
  let fee := (Flat.width sites+1)*300/(2*ζ)
  have cheap (i : I) : P.val (wave L s.M m)
      (markedTensor m (up ∘ U) (up ∘ U ∘ finiteStackRead i true)) ≤ m • P.val L (up ∘ U) :=
    markedTensor_pull P m _ _ (fun (b,z) => finiteStackRead i b z) (finiteStack_read_local s i)
      (by rintro ⟨⟨_,_,⟨_,_,_,_⟩,_⟩,_⟩; rfl) (fun _ => rfl)
  have h₁ : P.val (wave L s.M m) (markedTensor m (up ∘ U) (up ∘ Δ)) ≤
      m • P.val L (up ∘ U) + ↑fee :=
    transfer_markedTensor menu hL hM hζ hζ' hh size U he heightU hm d hd Δ
      (fun i => U ∘ finiteStackRead i true) heightΔ gainΔ congΔ cheap
  have h₂ : P.val (wave L s.M m) (markedTensor m (up ∘ U) (up ∘ Z)) ≤
      (m • P.val L (up ∘ U) + ↑fee) + ↑fee := by
    refine transfer_markedTensor menu hL hM hζ hζ' hh size U he heightU hm
      (fun _ : Unit => g) (fun _ _ neq => (neq (Subsingleton.elim ..)).elim) Z (fun _ => Δ)
      heightZ ?_ (fun _ => congZ) (fun _ => h₁)
    simpa only [Fintype.prod_unique] using gainZ
  rw [add_assoc, ← WithBot.coe_add] at h₂
  have eFee : fee + fee = (Flat.width sites+1)*300/ζ := by dsimp [fee]; field_simp; ring
  rwa [eFee] at h₂

theorem finiteStack_isStack [Field F] (m : D → A) (l : D → C)
    (R : Option I → Fin n → Matrix D D F) (P : Option I → Unit → Matrix Row Col F) :
    IsStack m l R P (finiteStack m l R P) := fun _ _ _ _ _ _ _ _ => rfl

theorem finiteStack_map {G : Type} [CommRing F] [CommRing G] (f : F →+* G)
    (m : D → A) (l : D → C) (R : Option I → Fin n → Matrix D D F)
    (P : Option I → Unit → Matrix Row Col F) :
    f ∘ finiteStack m l R P = finiteStack m l (fun i j => (R i j).map f) (fun i j => (P i j).map f) := by
  funext ⟨⟨a,x,⟨i,j,y,k⟩,e⟩,r⟩
  by_cases h : a = m ∘ x ∧ e = l ∘ y <;> simp [finiteStack,h]

private theorem finiteStack_copied [Field F] (m : D → A) (l : D → C)
    (R : Option I → Fin n → Matrix D D F) (P : Option I → Unit → Matrix Row Col F) :
    StackBound.Copied (finiteStack m l R P) (fun x => m ∘ x) := by
  intro a x v b i h
  rcases v with ⟨j,u,y,k⟩
  simp only [finiteStack] at h
  split at h
  · exact ‹_ ∧ _›.1
  · exact (h rfl).elim

/-- Upper bound for the helper stack and lower bound for its full
target block on the same four-site layout. -/
theorem finiteStack_benchmark [Field F] [Finite I] [Fintype D] [Nonempty D]
    [Fintype A] [Nonempty A] [Fintype C] [Nonempty C]
    [Fintype Row] [Nonempty Row] [Fintype Col] [Nonempty Col]
    (P : PlanePrice (trivAV F)) (s : FourSiteScene)
    (m : D → A) (l : D → C) (even_m : Transport.EvenFibers m) (even_l : Transport.EvenFibers l)
    (R : Option I → Fin n → Matrix D D F) (S : Option I → Bool → Matrix Row Col F)
    (fullR : ∀ j, (R none j).det ≠ 0)
    (fullS : StackBound.HasLeftInv (S none false)) :
    let layout := finiteStackLayout s n I D A C Row Col
    let ref : ℝ := StackBound.benchmark s.A s.L s.M s.T (Fin n → A) (Fin n → D) (Fin n → C) Row
    let loss := 2*(StackBound.fee s.A s.L s.M s.T (Fin n → A) (Fin n → D) (Fin n → C) -
      StackBound.fee s.A s.L0 s.M0 s.T (Fin n → A) (Fin n → D) (Fin n → C) +
      dist s.M s.T * (Real.log (Nat.card Row) - Real.log (Nat.card Col)))
    P.val layout (finiteStack m l R (finiteStackHelpers S)) ≤ ↑ref ∧
    (↑(ref-loss):WithBot ℝ) ≤ P.val layout (finiteStack m l R (finiteStackTarget (S none false))) := by
  intro layout ref loss
  let U := finiteStack m l R (finiteStackHelpers S)
  let Z := finiteStack m l R (finiteStackTarget (S none false))
  have priceU := StackBound.stackBound P s.A s.L s.M s.T U _ (finiteStack_copied _ _ _ _)
  have priceZ := StackBound.stackBound P s.A s.L s.M s.T Z _ (finiteStack_copied _ _ _ _)
  have block : StackBound.Block Z (fun x => m ∘ x) (fun y => l ∘ y)
      (piKronecker (R none)) (S none false) (fun y k => (none,(),y,k)) := by
    refine ⟨fun a x y k b r => ?_, StackBound.balanced_pi even_m, StackBound.balanced_pi even_l,
      rfl, ?_, fullS⟩
    · by_cases h : a = m ∘ x ∧ b = l ∘ y
      · simp only [Z, finiteStack, finiteStackTarget, piKronecker_apply, ite_eq_left h]
      · simp only [Z, finiteStack, finiteStackTarget, piKronecker_apply, ite_eq_right h]
    · have hu : IsUnit (piKronecker (R none)) := isUnit_piKronecker fun j => by
        rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
        exact fullR j
      obtain ⟨Q,hQ⟩ := hu.exists_left_inv
      refine ⟨Q, ?_⟩
      convert hQ using 1
      ext a b
      by_cases h : a = b <;> simp [Matrix.one_apply, h]
  exact ⟨priceU.1, priceZ.2 s.mirror block⟩

/-- One certificate prime gives a left inverse for the original
integer target probe in any characteristic-zero field. -/
theorem finiteStack_target_rank [Field F] [CharZero F] [Nonempty C] {p : ℕ} [Fact p.Prime]
    [Fintype b] [Nonempty b] [Fintype V] [Fintype Row] [Fintype Col]
    {β : ℝ} (hβ : 0 ≤ β) (S : Option I → Bool → Matrix Row Col ℤ)
    (π : Matrix b V (ZMod p)) (g : Option I → Fin n → C → Matrix V b (ZMod p))
    (proj : ∀ i j c, π*g i j c = 1)
    (decode : CanDecode β (fun i j => (S i j).map (Int.castRingHom (ZMod p))) none π g) :
    StackBound.HasLeftInv ((S none false).map (Int.castRingHom F)) := by
  let e : Fin n → C := fun _ => Classical.ofNonempty
  obtain ⟨dec,hd⟩ := decode e
  have empty : ((∅ : Finset (Fin n)).card : ℝ) ≤ β*n := by
    simpa using mul_nonneg hβ (Nat.cast_nonneg n)
  have h := (hd none (fun j => g none j (e j)) ∅ empty (fun j _ => rfl)).2 rfl
  simp only [proj, piKronecker_one, Matrix.one_kronecker_one] at h
  obtain ⟨Q, hQ⟩ := leftInverse_of_kronecker h
  obtain ⟨T,hT⟩ : ∃ T : Matrix Col Row F, T*(S none false).map (Int.castRingHom F) = 1 :=
    leftInverse_detect (ZMod.ringHom_surjective (Int.castRingHom (ZMod p))) Int.cast_injective hQ
  exact ⟨T,hT⟩

/-- The restored decoder turns the charged rectangle into both
errors of the two-site test, by inserting the two mask wires and the
probe row wire. -/
theorem finiteStack_rectangle_test [Field F] [Finite I] [Finite D] [Finite A] [Finite C]
    [Fintype B] [Fintype V] [Fintype Row] [Fintype Col]
    (s : FourSiteScene) (P : UpperPrice F) {β cost : ℝ} (hβ : 0 ≤ β)
    (m : D → A) (l : D → C) (R : Option I → Fin n → Matrix D D F)
    (S : Option I → Bool → Matrix Row Col F)
    (π : Matrix B V F) (f : A → Matrix V B F) (g : Option I → Fin n → C → Matrix V B F)
    (hf : ∀ a, π*f a = 1) (hg : ∀ i j c, π*g i j c = 1)
    (decode : CanDecode β S none π g)
    (tail : P.Cheap
      (quad s.A s.L s.M s.T (Fin n → B) (Fin n → D) (Option I × (Fin n → D)) (Fin n → V))
      (tailTensor β m l R f g) cost) :
    HasTest P s.A s.T (Fin n → B) (Fin n → V) (finiteStackLayout s n I D A C Row Col)
      (finiteStack m l R (finiteStackHelpers S)) (finiteStack m l R (finiteStackTarget (S none false)))
      (cost + StackBound.fee s.A s.L s.M s.T (Fin n → A) Unit (Fin n → C) +
        dist s.M s.T * Real.log (Nat.card Row)) := by
  let U := finiteStackHelpers S
  let Z := finiteStackTarget (I := I) (S none false)
  have rest (e : Fin n → C) :
      ∃ D₀ : Matrix ((Fin n → B) × Row) ((Fin n → V) × Row) F,
        (∀ i j, Robust β D₀ π (fun k => g i k (e k)) (U i j) 0) ∧
        ∀ i j, Robust β D₀ π (fun k => g i k (e k)) (Z i j) (Z i j) := by
    obtain ⟨dec,hd⟩ := decode e
    refine ⟨(1 ⊗ₖ S none false)*dec, ?_, ?_⟩
    · intro i j
      cases i with
      | none => exact Robust.zero _ _
      | some i =>
        intro x E hE hx
        simp only [U, finiteStackHelpers]
        rw [Matrix.mul_assoc, (hd (some i) x E hE hx).1, Matrix.mul_zero, Matrix.kronecker_zero]
    · intro i j
      cases i with
      | some i => exact Robust.zero _ _
      | none =>
        intro x E hE hx
        simp only [Z, finiteStackTarget]
        rw [Matrix.mul_assoc, (hd none x E hE hx).2 rfl, ← Matrix.mul_kronecker_mul,
          Matrix.one_mul, Matrix.mul_one]
  choose D₀ hD using rest
  have routeCheap (Q : Option I → Unit → Matrix Row Col F) :
      P.Cheap ((finiteStackLayout s n I D A C Row Col).prod (.wire s.A s.T (Fin n → B)))
        (route (fun x => m ∘ x) (fun y => l ∘ y) (tailTensor β m l R f g) Q D₀)
        (cost + StackBound.fee s.A s.L s.M s.T (Fin n → A) Unit (Fin n → C) +
          dist s.M s.T * Real.log (Nat.card Row)) := by
    have h₁ := P.tmul' tail (P.wire s.A s.L (Fin n → A))
    have h₂ := P.tmul' h₁ (P.wire s.M s.T (Fin n → C))
    have h₃ := P.tmul' h₂ (P.wire s.M s.T Row)
    have hroute := route_res (fun (x : Fin n → D) => m ∘ x) (fun (y : Fin n → D) => l ∘ y)
      (tailTensor β m l R f g) Q D₀ s.A s.L s.M s.T
    have hout := P.res' h₃ hroute
    simpa only [StackBound.fee, Nat.card_unique, Nat.cast_one, Real.log_one, mul_zero,
      add_zero, add_assoc] using hout
  refine ⟨feed f, readKernel D₀, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    funext p v
    unfold feed
    rw [hxy.1.1 rfl]
  · intro x y hxy
    funext q v r
    unfold readKernel
    rw [hxy.1.2.2.2 rfl, hxy.2 rfl]
  · have heq := test_error (finiteStack_isStack m l R U) (IsStack.zero m l R) hβ hf hg
      (fun e i j => (hD e).1 i j)
    have hz : tmul (0 : FiniteStackBase n I D A C Col × Row → F) (wire (Fin n → B) F) = 0 := by
      funext x
      simp
    rw [hz, sub_zero] at heq
    rw [heq]
    exact routeCheap U
  · rw [test_error (finiteStack_isStack m l R Z) (finiteStack_isStack m l R Z) hβ hf hg
      (fun e i j => (hD e).2 i j)]
    exact routeCheap Z

#print axioms finiteStack_benchmark
#print axioms finiteStack_marked_price
#print axioms finiteStack_target_rank
#print axioms finiteStack_rectangle_test

end
end RadicalMultiplicity
