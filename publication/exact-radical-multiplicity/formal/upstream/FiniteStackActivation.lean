import FiniteAdelicComparison
import FiniteStackNumerics

/-! The activation inequality on the assembled rational stacks,
with the same integral tensors used for reduction and recovery. -/

namespace RadicalMultiplicity

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField
open scoped Classical

noncomputable section

variable {I D A C Row Col : Type} {n : ℕ}

theorem finiteStack_layout_support (s : FourSiteScene) :
    (finiteStackLayout s n I D A C Row Col).supp ⊆ s.sites := by
  change (StackBound.layout s.A s.L s.M s.T _ _ _ _ _).supp ⊆ s.sites
  unfold StackBound.layout
  repeat' first
    | refine (Layout.supp_prod ..).trans (Set.union_subset ?_ ?_)
    | refine (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr ?_)
  all_goals simp [FourSiteScene.sites]

private theorem finiteStack_reduce {k : Type} [Field k] (red : 𝓞 ℚ →+* k)
    (V : FiniteStackBase n I D A C Col × Row → ℤ) :
    red ∘ (Int.castRingHom (𝓞 ℚ) ∘ V) = Int.castRingHom k ∘ V := by
  funext j
  exact map_intCast red (V j)

/-- Feed the benchmark, all marked transfers, and the rectangle test
into activation on the actual stack indices. The two recovery
budgets concern the same tensor and layout used in the comparison. -/
theorem finiteStack_activation_at_cutoff
    [Fintype I] [Fintype D] [Nonempty D] [Fintype A] [Nonempty A]
    [Fintype C] [Nonempty C] [Fintype Row] [Nonempty Row] [Fintype Col] [Nonempty Col]
    {b V : Type} [Fintype b] [Nonempty b] [Fintype V] [Nonempty V]
    {k : Type} [Field k] (red : 𝓞 ℚ →+* k) (Q : UpperPrice k) (P : ColdPrice ℚ)
    (mask β lam : ℝ) (hm : 1 ≤ mask) (hβ : 0 < β) (hlam : 0 ≤ lam) (hprod : β*lam ≤ 1)
    (m : D → A) (l : D → C) (even_m : Transport.EvenFibers m) (even_l : Transport.EvenFibers l)
    (R : Option I → Fin n → Matrix D D ℤ) (S : Option I → Bool → Matrix Row Col ℤ)
    (fullR : ∀ j, ((R none j).map (Int.castRingHom ℚ)).det ≠ 0)
    (fullS : StackBound.HasLeftInv ((S none false).map (Int.castRingHom ℚ)))
    {R₀ B ζ widthBudget : ℝ} {sizeBudget : ℕ}
    (hn : 0 < n) (hR : 1000 ≤ R₀) (hB : R₀^1000 < B) (hζ : 1/R₀ ≤ ζ)
    (hmR : mask ≤ 2*R₀) (hc : 1/R₀^3 ≤ (1/100)*β*lam/100)
    (hA : Real.log (Nat.card (Fin n → A)) ≤ (n:ℝ)*B)
    (hC : Real.log (Nat.card (Fin n → C)) ≤ mask*((n:ℝ)*B))
    (hRows : Real.log (Nat.card Row)-Real.log (Nat.card Col) ≤ (n:ℝ)*R₀^4)
    (hDim : (Nat.card V:ℝ) ≤ R₀*Nat.card b) :
    let s := finitePriceScene mask β lam hm hβ hlam
    let L := finiteStackLayout s n I D A C Row Col
    let Z := finiteStack m l R (finiteStackTarget (S none false))
    let U := finiteStack m l R (finiteStackHelpers S)
    let uInt := Int.castRingHom (𝓞 ℚ) ∘ U
    let zInt := Int.castRingHom (𝓞 ℚ) ∘ Z
    let X := (n:ℝ)*B
    let gap := Flat.width s.sites-dist s.A s.T
    let c₀ := (1/100:ℝ)*β*lam/100
    let mStar := ⌈Real.exp (100*X)⌉₊
    let ref := StackBound.benchmark s.A s.L s.M s.T (Fin n → A) (Fin n → D) (Fin n → C) Row
    let fee := (Flat.width s.sites+1)*300/ζ
    U ≠ 0 →
    (∀ j, 1 ≤ j → j ≤ mStar →
      P.val (wave L s.M j)
        (markedTensor j (Int.castRingHom ℚ ∘ U) (Int.castRingHom ℚ ∘ Z)) ≤
        ↑((j:ℝ) * P.real L (Int.castRingHom ℚ ∘ U) + fee)) →
    Q.Recovers widthBudget sizeBudget P red (focal L s.M s.A s.T mStar) (focus mStar uInt zInt) →
    Flat.width s.sites ≤ widthBudget →
    Nat.card (FocusIdx mStar (FiniteStackBase n I D A C Col × Row)) *
      Nat.card (Fin n → b)^2 ≤ sizeBudget →
    HasTest Q s.A s.T (Fin n → b) (Fin n → V) L
      (finiteStack m l (fun i j => (R i j).map (Int.castRingHom k))
        (finiteStackHelpers fun i j => (S i j).map (Int.castRingHom k)))
      (finiteStack m l (fun i j => (R i j).map (Int.castRingHom k))
        (finiteStackTarget ((S none false).map (Int.castRingHom k))))
      (ref+dist s.A s.T*Real.log (Nat.card (Fin n → b))-19*c₀*X) →
    False := by
  intro s L Z U uInt zInt X gap c₀ mStar ref fee hU mark recover width size test
  let loss := 2*(StackBound.fee s.A s.L s.M s.T (Fin n → A) (Fin n → D) (Fin n → C) -
    StackBound.fee s.A s.L0 s.M0 s.T (Fin n → A) (Fin n → D) (Fin n → C) +
    dist s.M s.T*(Real.log (Nat.card Row)-Real.log (Nat.card Col)))
  obtain ⟨hLoss,hWire,hBudget⟩ := finiteStack_activation_budgets
    (A := A) (D := D) (C := C) (Row := Row) (Col := Col) (b := b) (V := V)
    hn hR hB hζ hm hmR hβ hlam hprod hc hA hC hRows hDim
  have hr₁ : 1 ≤ R₀ := by linarith only [hR]
  have hb₁ : 1 ≤ B := (one_le_pow₀ hr₁).trans hB.le
  have hx₁ : 1 ≤ X := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn) hb₁
  have hmStar : 2 ≤ mStar := by
    exact_mod_cast ((show (2:ℝ) ≤ Real.exp (100*X) by
      linarith only [Real.add_one_le_exp (100*X),hx₁]).trans (Nat.le_ceil _))
  let up := Int.castRingHom ℚ
  let u := P.real L (up ∘ U)
  have nz : up ∘ U ≠ 0 := by
    intro hz
    apply hU
    funext j
    apply Int.cast_injective (α := ℚ)
    simpa using congrFun hz j
  have pU : P.val L (up ∘ U) = ↑u := P.val_eq_real _ nz
  have mapU {F : Type} [Field F] (e : ℤ →+* F) :
      e ∘ U = finiteStack m l (fun i j => (R i j).map e)
        (finiteStackHelpers fun i j => (S i j).map e) := by
    rw [show U = finiteStack m l R (finiteStackHelpers S) from rfl,finiteStack_map]
    congr 1
    funext i j
    cases i <;> ext a b <;> simp [finiteStackHelpers]
  have mapZ {F : Type} [Field F] (e : ℤ →+* F) :
      e ∘ Z = finiteStack m l (fun i j => (R i j).map e)
        (finiteStackTarget ((S none false).map e)) := by
    rw [show Z = finiteStack m l R (finiteStackTarget (S none false)) from rfl,finiteStack_map]
    congr 1
    funext i j
    cases i <;> ext a b <;> simp [finiteStackTarget]
  obtain ⟨pUmax,pZmin⟩ := finiteStack_benchmark P.toPrice s m l even_m even_l
    (fun i j => (R i j).map up) (fun i j => (S i j).map up) fullR fullS
  rw [← mapU, pU, WithBot.coe_le_coe] at pUmax
  rw [← mapZ] at pZmin
  obtain ⟨gap₀,gap_room,tri,bonus⟩ := FourSiteScene.width_at_cutoff mask β lam hm hβ hlam hprod
  have hFee : 0 ≤ fee := by
    have hw : 0 ≤ Flat.width s.sites := by
      have hd : 0 ≤ dist s.A s.T := dist_nonneg
      change 0 ≤ gap at gap₀
      dsimp only [gap] at gap₀
      linarith only [gap₀,hd]
    have hζ₀ : 0 < ζ := (by positivity : 0 < 1/R₀).trans_le hζ
    dsimp only [fee]
    positivity
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hc₀ : 0 ≤ c₀ := by dsimp [c₀]; positivity
  have hm₁ : 0 < mStar := (by decide : (0:ℕ) < 2).trans_le hmStar
  have logM : 100*X ≤ Real.log mStar := by
    rw [← Real.log_exp (100*X)]
    exact Real.log_le_log (Real.exp_pos _) (Nat.le_ceil _)
  have logM' : Real.log mStar ≤ 100*X+Real.log 2 := by
    have h : (mStar:ℝ) ≤ 2*Real.exp (100*X) :=
      (Nat.ceil_lt_add_one (Real.exp_nonneg _)).le.trans
        (by linarith only [Real.one_le_exp (show 0 ≤ 100*X by positivity)])
    refine (Real.log_le_log (Nat.cast_pos.mpr hm₁) h).trans_eq ?_
    rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _),Real.log_exp,add_comm]
  have cmp := finiteAdelic_margin_of_loss (X := X) (gap := gap) (c₀ := c₀) (loss := 8)
    (err := ref+dist s.A s.T*Real.log (Nat.card (Fin n → b))-19*c₀*X)
    (ref := ref) (u := u) (c := ref-loss) (row := 0)
    (distance := dist s.A s.T) (w := Flat.width s.sites)
    (logB := Real.log (Nat.card (Fin n → b))) (logV := Real.log (Nat.card (Fin n → V)))
    hX gap₀ gap_room (by dsimp [gap]; linarith) tri logM logM'
    (by simpa using pUmax) (by linarith only [hLoss])
    (by linarith only [mul_nonneg hc₀ hX])
    hWire (by simpa only [zero_add,show (90:ℝ)-8 = 82 by norm_num] using hBudget)
  have lifts (F : FiniteStackBase n I D A C Col × Row → ℤ) :
      algebraMap (𝓞 ℚ) ℚ ∘ (Int.castRingHom (𝓞 ℚ) ∘ F) = up ∘ F := by
    funext j
    exact map_intCast (algebraMap (𝓞 ℚ) ℚ) (F j)
  have hrec := recover
  refine finiteAdelic_activation hmStar (by simp [FourSiteScene.sites]) (by simp [FourSiteScene.sites])
    (by simp [FourSiteScene.sites]) bonus ⟨_,rfl⟩ (finiteStack_layout_support s)
    ?_ ?_ hFee ?_ hrec width size ?_ cmp
  · rw [show uInt = Int.castRingHom (𝓞 ℚ) ∘ U from rfl, lifts]
    exact pU
  · rw [show zInt = Int.castRingHom (𝓞 ℚ) ∘ Z from rfl, lifts]
    exact pZmin
  · intro j hj htop
    rw [show uInt = Int.castRingHom (𝓞 ℚ) ∘ U from rfl, lifts,
      show zInt = Int.castRingHom (𝓞 ℚ) ∘ Z from rfl, lifts]
    exact mark j hj htop
  · rw [show uInt = Int.castRingHom (𝓞 ℚ) ∘ U from rfl, finiteStack_reduce,
      show zInt = Int.castRingHom (𝓞 ℚ) ∘ Z from rfl, finiteStack_reduce, mapU, mapZ]
    exact test

#print axioms finiteStack_activation_at_cutoff

end
end RadicalMultiplicity
