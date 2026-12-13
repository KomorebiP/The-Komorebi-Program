import FiniteStackActivation
import FiniteMarkedTensor

/-! Charge the two marked transfers directly on the channel and probe
indices used by the finite activation proof. -/
namespace RadicalMultiplicity

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical

noncomputable section

private theorem logCardProduct {A B : Type} [Finite A] [Finite B] [Nonempty A] [Nonempty B] :
    Real.log (Nat.card (A×B)) = Real.log (Nat.card A)+Real.log (Nat.card B) := by
  rw [Nat.card_prod,Nat.cast_mul,Real.log_mul
    (Nat.cast_ne_zero.mpr (Nat.card_pos (α := A)).ne')
    (Nat.cast_ne_zero.mpr (Nat.card_pos (α := B)).ne')]

private theorem logCardChannels {A : Type} [Finite A] {n : ℕ} :
    Real.log (Nat.card (Fin n → A)) = (n:ℝ)*Real.log (Nat.card A) := by
  rw [Nat.card_fun,Nat.card_fin,Nat.cast_pow,Real.log_pow]

theorem finiteStack_index_at_cutoff {I D A C Row Col : Type} {n X : ℕ}
    [Finite I] [Finite D] [Nonempty D] [Finite A] [Nonempty A]
    [Finite C] [Nonempty C] [Finite Row] [Nonempty Row] [Finite Col] [Nonempty Col]
    {B H mask : ℝ} (hX : (n:ℝ)*B = X) (hx : 1 ≤ X) (hnX : n ≤ X)
    (hH : 1000 ≤ H) (hm : mask ≤ H)
    (hA : Real.log (Nat.card A) ≤ B) (hC : Real.log (Nat.card C) ≤ mask*B)
    (hD : Real.log (Nat.card D) ≤ H) (hRow : Real.log (Nat.card Row) ≤ H)
    (hCol : Real.log (Nat.card Col) ≤ H)
    (hI : Real.log (Nat.card (Option I)) ≤ 999*(X:ℝ)) :
    Real.log (Nat.card (FiniteStackBase n I D A C Col × Row)) ≤ 10*(X:ℝ)*H := by
  simp only [FiniteStackBase,logCardProduct,logCardChannels,Nat.card_unique,Nat.cast_one,Real.log_one,
    zero_add]
  have hn : (n:ℝ) ≤ X := by exact_mod_cast hnX
  have hx' : (1:ℝ) ≤ X := by exact_mod_cast hx
  have h₁ := mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg (α := ℝ) n)
  have h₂ := mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg (α := ℝ) n)
  have h₃ := mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg (α := ℝ) n)
  have h₄ := mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) X)
  have h₅ := mul_le_mul_of_nonneg_right hn (show 0 ≤ H by linarith only [hH])
  have h₆ := mul_le_mul_of_nonneg_right hx' (show 0 ≤ H by linarith only [hH])
  have h₇ := mul_le_mul_of_nonneg_right hH (Nat.cast_nonneg (α := ℝ) X)
  rw [← show mask*((n:ℝ)*B) = (n:ℝ)*(mask*B) by ring,hX] at h₂
  rw [hX] at h₁
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,hI,hRow,hCol,Nat.cast_nonneg (α := ℝ) X]

set_option maxHeartbeats 1800000 in
/-- Attach the prime supply and channel bounds to the exact stacked
helper, target difference, and first target block. -/
theorem finiteStack_marked_at_cutoff {I D A C Row Col : Type} {n X T : ℕ}
    [Fintype I] [Nonempty I] [Fintype D] [Nonempty D] [Fintype A] [Nonempty A]
    [Fintype C] [Nonempty C] [Fintype Row] [Nonempty Row] [Fintype Col] [Nonempty Col]
    (s : FourSiteScene) (m : D → A) (l : D → C)
    (R : Option I → Fin n → Matrix D D ℤ) (S : Option I → Bool → Matrix Row Col ℤ)
    {P : ColdPrice ℚ} (menu : HeightPrice.Menu P)
    {H R₀ ζ : ℝ} (hX : 20000 ≤ X) (hH : (2:ℝ)^(X^2) < H) (hT : H ≤ (T:ℝ))
    (hR : 1 ≤ R₀) (hRx : R₀ ≤ X) (hζ : 1/R₀ ≤ ζ) (hζ' : 2*ζ ≤ 1)
    (hIndex : Real.log (Nat.card (FiniteStackBase n I D A C Col × Row)) ≤ 10*(X:ℝ)*H)
    (primes : I → ℕ) (inj : Function.Injective primes)
    (count : Real.exp (900*(X:ℝ)) ≤ Fintype.card I) (prime : ∀ i, (primes i).Prime)
    (prime_lo : ∀ i, Real.exp (-400*(X:ℝ))*H ≤ Real.log (primes i))
    (r : Option I → ℝ) (hRentry : ∀ i j y x, |(R i j y x:ℝ)| ≤ Real.exp (r i))
    (rT : (n:ℝ)*r none ≤ ζ*((T:ℝ)*H)/4)
    (rH : ∀ i, (n:ℝ)*r (some i) ≤ Real.exp (-200*(X:ℝ))*((T:ℝ)*H))
    (hTarget : ∀ a j k, |(S none a j k:ℝ)| ≤ Real.exp ((T:ℝ)*H))
    (hHelper : ∀ i j k, |((S (some i) false-S (some i) true) j k:ℝ)| ≤
      Real.exp (Real.exp (-150*(X:ℝ))*((T:ℝ)*H)))
    (simR : ∀ i j y x, (primes i:ℤ)^⌊Real.exp (-10*(X:ℝ))*T⌋₊ ∣
      R none j y x - R (some i) j y x)
    (simS : ∀ i j k, (primes i:ℤ)^⌊Real.exp (-10*(X:ℝ))*T⌋₊ ∣
      S none false j k - S none true j k - (S (some i) false-S (some i) true) j k)
    (g : ℤ) (gain : ∀ j k, |(S none false j k:ℝ)| ≤ Real.exp (Real.log |(g:ℝ)| - ζ*((T:ℝ)*H)))
    (divB : ∀ j k, g ∣ S none true j k) :
    let lay := finiteStackLayout s n I D A C Row Col
    let U := finiteStack m l R (finiteStackHelpers S)
    let Z := finiteStack m l R (finiteStackTarget (S none false))
    ∀ j, 1 ≤ j → j ≤ ⌈Real.exp (100*(X:ℝ))⌉₊ →
      P.val (wave lay s.M j) (markedTensor j (Int.castRingHom ℚ ∘ U) (Int.castRingHom ℚ ∘ Z)) ≤
      j • P.val lay (Int.castRingHom ℚ ∘ U) + ↑((Flat.width s.sites+1)*300/ζ) := by
  intro lay U Z j hj hj'
  let h := (T:ℝ)*H
  let b := ⌊Real.exp (-10*(X:ℝ))*T⌋₊
  let d (i : I) := (primes i:ℤ)^b
  let Δ := finiteStack m l R (finiteStackTarget (S none false-S none true))
  let E := (Fin n → D) × (Fin n → D) × Row × Col
  let channel (i : Option I) (u : E) (j : Fin n) := R i j (u.2.1 j) (u.1 j)
  let probe (a : Bool) (u : E) := S none a u.2.2.1 u.2.2.2
  let helper (i : I) (u : E) := (S (some i) false-S (some i) true) u.2.2.1 u.2.2.2
  have hH₁ : 1 ≤ H := by
    have h := finiteWitt_height_room hX hH
    exact (Real.one_le_exp (by positivity)).trans h.le
  have hh : 1 ≤ h := one_le_mul_of_one_le_of_one_le (hH₁.trans hT) hH₁
  have hζ₀ : 0 < ζ := (by positivity : 0 < 1/R₀).trans_le hζ
  obtain ⟨small,mid,first,cong,firstGain,div⟩ :=
    finiteMarked_transport_entries (Nat.cast_nonneg X) hh (by linarith only [hζ'])
      channel (probe false) (probe true) helper d g (r none) (fun i => r (some i))
      (fun u j => hRentry none j ..) (fun i u j => hRentry (some i) j ..) rT rH
      (fun u => hTarget false ..) (fun u => hTarget true ..) (fun i u => hHelper i ..)
      (fun i u j => simR i j ..) (fun i u => simS i ..) (fun u => gain ..) (fun u => divB ..)
  have pair : Pairwise fun i k => IsCoprime (d i) (d k) := fun i k hik =>
    (((Nat.coprime_primes (prime i) (prime k)).mpr (inj.ne hik)).pow b b).isCoprime
  have mass : 5*h ≤ Real.log |(↑(∏ i, d i) : ℝ)| := by
    rw [show (↑(∏ i, d i):ℝ) = ((∏ i, primes i ^ b : ℕ):ℝ) by
      simp only [d,Int.cast_prod,Int.cast_pow,Int.cast_natCast,Nat.cast_prod,Nat.cast_pow]]
    rw [abs_of_nonneg (by positivity)]
    exact finiteWitt_simulation_supply hX hH hT primes count prime prime_lo
  obtain ⟨he,size⟩ := finiteMarked_budget hX hH hT hR hRx hζ (by omega : 0 < j) hj' hIndex
  have heightU (w : FiniteStackBase n I D A C Col × Row) :
      |(U w:ℝ)| ≤ Real.exp (2*Real.exp (-150*(X:ℝ))*h) := by
    rcases w with ⟨⟨a,x,⟨i,u,y,k⟩,c⟩,v⟩
    by_cases h : a = m ∘ x ∧ c = l ∘ y
    · cases i with
      | none => simp [U,finiteStack,finiteStackHelpers,h,Real.exp_nonneg]
      | some i => simpa only [U,finiteStack,finiteStackHelpers,ite_eq_left h] using small i (x,y,v,k)
    · simp [U,finiteStack,h,Real.exp_nonneg]
  have heightΔ (w : FiniteStackBase n I D A C Col × Row) :
      |(Δ w:ℝ)| ≤ Real.exp (4*h) := by
    rcases w with ⟨⟨a,x,⟨i,u,y,k⟩,c⟩,v⟩
    by_cases h : a = m ∘ x ∧ c = l ∘ y
    · cases i with
      | none => simpa only [Δ,finiteStack,finiteStackTarget,ite_eq_left h,Matrix.sub_apply] using mid (x,y,v,k)
      | some i => simp [Δ,finiteStack,finiteStackTarget,h,Real.exp_nonneg]
    · simp [Δ,finiteStack,h,Real.exp_nonneg]
  have heightZ (w : FiniteStackBase n I D A C Col × Row) :
      |(Z w:ℝ)| ≤ Real.exp (4*h) := by
    rcases w with ⟨⟨a,x,⟨i,u,y,k⟩,c⟩,v⟩
    by_cases h : a = m ∘ x ∧ c = l ∘ y
    · cases i with
      | none => simpa only [Z,finiteStack,finiteStackTarget,ite_eq_left h] using first (x,y,v,k)
      | some i => simp [Z,finiteStack,finiteStackTarget,h,Real.exp_nonneg]
    · simp [Z,finiteStack,h,Real.exp_nonneg]
  have sim (i : I) (w : FiniteStackBase n I D A C Col × Row) :
      d i ∣ Δ w - U (finiteStackRead i true w) := by
    rcases w with ⟨⟨a,x,⟨t,u,y,k⟩,c⟩,v⟩
    by_cases h : a = m ∘ x ∧ c = l ∘ y
    · cases t with
      | none => simpa only [Δ,U,finiteStack,finiteStackRead,finiteStackHelpers,
          finiteStackTarget,ite_true,Option.elim,ite_eq_left h,Matrix.sub_apply,
          channel,probe,helper] using cong i (x,y,v,k)
      | some t => simp [Δ,U,finiteStack,finiteStackRead,finiteStackTarget,finiteStackHelpers,h]
    · simp [Δ,U,finiteStack,finiteStackRead,h]
  have targetGain (w : FiniteStackBase n I D A C Col × Row) :
      |(Z w:ℝ)| ≤ Real.exp (Real.log |(g:ℝ)|-3*ζ*h/4) := by
    rcases w with ⟨⟨a,x,⟨i,u,y,k⟩,c⟩,v⟩
    by_cases h : a = m ∘ x ∧ c = l ∘ y
    · cases i with
      | none => simpa only [Z,finiteStack,finiteStackTarget,ite_eq_left h] using firstGain (x,y,v,k)
      | some i => simp [Z,finiteStack,finiteStackTarget,h,Real.exp_nonneg]
    · simp [Z,finiteStack,h,Real.exp_nonneg]
  have targetDiv (w : FiniteStackBase n I D A C Col × Row) : g ∣ Z w - Δ w := by
    rcases w with ⟨⟨a,x,⟨i,u,y,k⟩,c⟩,v⟩
    by_cases h : a = m ∘ x ∧ c = l ∘ y
    · cases i with
      | none => simpa only [Z,Δ,finiteStack,finiteStackTarget,ite_eq_left h,Matrix.sub_apply] using div (x,y,v,k)
      | some i => simp [Z,Δ,finiteStack,finiteStackTarget,h]
    · simp [Z,Δ,finiteStack,h]
  have midGain (w : FiniteStackBase n I D A C Col × Row) :
      |(Δ w:ℝ)| ≤ Real.exp (Real.log |(↑(∏ i, d i):ℝ)|-3*ζ*h/4) := by
    refine (heightΔ w).trans (Real.exp_le_exp.mpr ?_)
    nlinarith only [mass, hh, mul_le_mul_of_nonneg_right hζ' (show 0 ≤ h by linarith only [hh])]
  exact finiteStack_marked_price s P menu (by simp [FourSiteScene.sites])
    (finiteStack_layout_support s) hζ₀ hζ' (by linarith only [hh]) (by positivity)
    he size U Δ Z heightU heightΔ heightZ d pair midGain sim g targetGain targetDiv

#print axioms finiteStack_marked_at_cutoff
#print axioms finiteStack_index_at_cutoff

end
end RadicalMultiplicity
