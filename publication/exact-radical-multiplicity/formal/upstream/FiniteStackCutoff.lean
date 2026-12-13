import FiniteStack
import FiniteDecoderCheck

/-! Reinsert the masks, probes, and packet wire using the actual
four-site spacing of the finite obstruction. -/

namespace RadicalMultiplicity

open OAI.NumberTheory.ABC.Cost OAI.NumberTheory.ABC.Cost.Restore
open OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost (CanDecode)
open OAI.NumberTheory.Transcendence.Tensor
open Real
open scoped Classical

noncomputable section

/-- The finite-price geometry uses a horizontal side of length
`1/100` and the prescribed vertical displacement. -/
def finitePriceScene (mask β lam : ℝ) (hm : 1 ≤ mask) (hβ : 0 < β) (hlam : 0 ≤ lam) :
    FourSiteScene :=
  ⟨1/100, 2*mask, ((1/100)*β*lam/100)/(100*(1000+mask+5)), by norm_num,
    by linarith only [hm], by positivity⟩

/-- At the cutoff the packet aspect and the midpoint toll fit in the
rectangle allowance. Both use the same positive constant `c₀`. -/
theorem finitePrice_packet_wire_room {B R c₀ g : ℝ} {n : ℕ} {b V : Type}
    [Finite b] [Nonempty b] [Finite V] [Nonempty V]
    (hR : 1000 ≤ R) (hB : R^1000 < B) (hn : 0 < n)
    (hc : 0 < c₀) (hcR : 1/c₀ ≤ R^3) (hg : 0 ≤ g) (hgR : g ≤ 4*R)
    (dim : (Nat.card V:ℝ) ≤ R*Nat.card b) :
    log 2 ≤ c₀*((n:ℝ)*B) ∧
    g*(log (Nat.card (Fin n → V))-log (Nat.card (Fin n → b))) ≤ c₀*((n:ℝ)*B) := by
  have hR₁ : 1 ≤ R := by linarith only [hR]
  have hR₀ : 0 < R := by linarith only [hR]
  have hP : 4*R^5 ≤ B := calc
    _ ≤ R^6 := by
      rw [show R^6 = R*R^5 by ring]
      exact mul_le_mul_of_nonneg_right (by linarith only [hR]) (by positivity)
    _ ≤ R^1000 := pow_le_pow_right₀ hR₁ (by decide)
    _ ≤ _ := hB.le
  have hc' : 1 ≤ R^3*c₀ := (div_le_iff₀ hc).mp hcR
  have hbudget : (4*R^2)*(n:ℝ) ≤ c₀*((n:ℝ)*B) := by
    have h₁ := mul_le_mul_of_nonneg_left hc' (show 0 ≤ 4*R^2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hP hc.le
    have h₃ : 4*R^2 ≤ c₀*B := by linarith only [h₁,h₂]
    linarith only [mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg (α := ℝ) n)]
  constructor
  · have h₀ : (1:ℝ) ≤ n := by exact_mod_cast hn
    have h₁ : (1:ℝ) ≤ R^2 := one_le_pow₀ hR₁
    have h₂ : (1:ℝ) ≤ 4*R^2*(n:ℝ) := by
      nlinarith only [h₁,mul_le_mul_of_nonneg_left h₀ (show 0 ≤ R^2 by positivity)]
    have ht : log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]
    exact ht.trans (h₂.trans hbudget)
  · have hv : 0 < (Nat.card V:ℝ) := Nat.cast_pos.mpr Nat.card_pos
    have hb : 0 < (Nat.card b:ℝ) := Nat.cast_pos.mpr Nat.card_pos
    have hlog := log_le_log hv dim
    rw [log_mul hR₀.ne' hb.ne'] at hlog
    have hdiff : log (Nat.card V)-log (Nat.card b) ≤ R := by
      linarith only [hlog,Real.log_le_sub_one_of_pos hR₀]
    rw [Nat.card_fun,Nat.card_fun,Nat.card_fin,Nat.cast_pow,Nat.cast_pow,log_pow,log_pow]
    have hn₀ : (0:ℝ) ≤ n := by positivity
    have h := mul_le_mul_of_nonneg_left hdiff (mul_nonneg hg hn₀)
    have h' := mul_le_mul_of_nonneg_right hgR (mul_nonneg hn₀ hR₀.le)
    linarith only [h,h',hbudget]

/-- Feed the finite split rank estimates into the rectangle on the
manuscript's layout, then restore the masks and probes on that same
layout. The packet wire overhead uses the actual long site distance. -/
theorem finiteStack_test_at_cutoff {I D A C b V Row Col F : Type} {n : ℕ}
    [Field F] [Fintype I] [Fintype D] [Nonempty D] [Fintype A] [Fintype C]
    [Fintype b] [Nonempty b] [Fintype V] [Nonempty V] [Fintype Row] [Fintype Col]
    (β lam B mask : ℝ) (m : D → A) (l : D → C)
    (R : Option I → Fin n → Matrix D D F) (S : Option I → Bool → Matrix Row Col F)
    (proj : Matrix b V F) (f : A → Matrix V b F) (g : Option I → Fin n → C → Matrix V b F)
    (hf : ∀ a, proj*f a = 1) (hg : ∀ i j c, proj*g i j c = 1)
    (decode : CanDecode β S none proj g)
    (hm : 1 ≤ mask) (hB : 0 ≤ B) (hβ : 0 < β) (hlam : 0 ≤ lam) (hβlam : β*lam ≤ 1)
    (hgap : 8 ≤ β*lam*B)
    (hI : (Fintype.card (Option I):ℝ) ≤ exp (999*((n:ℝ)*B)))
    (hA : (Fintype.card A:ℝ) ≤ exp B) (hC : (Fintype.card C:ℝ) ≤ exp (mask*B))
    (split : HasSplit lam (10000/β) B
      (fun i j => OAI.NumberTheory.ABC.Transport.discrepancy (f ∘ m) (g i j ∘ l) (R i j)))
    (P : UpperPrice F) {w : ℝ} {k : ℕ} (mid : P.HasMid w k)
    (hw : (2:ℝ)/100 ≤ w) (size : Nat.card (TailIdx n (Option I) D b V) ≤ k) :
    let s := finitePriceScene mask β lam hm hβ hlam
    let X := (n:ℝ)*B
    let c₀ := (1/100:ℝ)*β*lam/100
    log 2 ≤ c₀*X →
    s.g*(log (Nat.card (Fin n → V)) - log (Nat.card (Fin n → b))) ≤ c₀*X →
    HasTest P s.A s.T (Fin n → b) (Fin n → V) (finiteStackLayout s n I D A C Row Col)
      (finiteStack m l R (finiteStackHelpers S)) (finiteStack m l R (finiteStackTarget (S none false)))
      (StackBound.benchmark s.A s.L s.M s.T (Fin n → A) (Fin n → D) (Fin n → C) Row +
        dist s.A s.T*log (Nat.card (Fin n → b)) - 19*c₀*X) := by
  intro s X c₀ log₂ wire
  obtain ⟨hrank,vrank⟩ := finiteDecoder_rank_bounds β lam B mask m l R f g hB hβ hlam hβlam
    hgap hI hA hC split
  have hcut' : (hcut (tailTensor β m l R f g)).rank ≤
      exp ((n:ℝ)*log (Fintype.card (D×b))-β*lam*X/4) := by
    rw [sub_eq_add_neg, add_comm, exp_add, exp_nat_mul, exp_log (by positivity)]
    exact hrank
  have hw' : 2*s.l ≤ w := by
    change 2*(1/100:ℝ) ≤ w
    linarith only [hw]
  have raw := finitePrice_rectangle P s mid hw' size hcut' vrank
  have ht₀ : 0 ≤ s.t := s.ht
  have ht : s.t*(1000+mask) ≤ c₀ := by
    change c₀/(100*(1000+mask+5))*(1000+mask) ≤ c₀
    have hc : 0 ≤ c₀ := by dsimp [c₀]; positivity
    have hden : 0 < 100*(1000+mask+5) := by linarith only [hm]
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hden).mpr (mul_le_mul_of_nonneg_left (by linarith only [hm]) hc)
  have hX : 0 ≤ X := by dsimp [X]; positivity
  let cost := s.l*(n:ℝ)*log (Fintype.card (D×b)) +
    (log (Nat.card (Fin n → b)) + s.g*log (Nat.card (Fin n → V))) - 20*c₀*X
  have tail : P.Cheap
      (quad s.A s.L s.M s.T (Fin n → b) (Fin n → D) (Option I × (Fin n → D)) (Fin n → V))
      (tailTensor β m l R f g) cost := by
    refine raw.mono ?_
    simp only [cost, Nat.card_eq_fintype_card]
    have hpay : s.l*(β*lam*X/4) = 25*c₀*X := by dsimp [s,c₀,finitePriceScene]; ring
    have htX : s.t*((1000+mask)*X) ≤ c₀*X := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ht hX
    have hcX : 0 ≤ c₀*X := by dsimp [c₀]; positivity
    have htoll : s.l*log 2 ≤ log 2 :=
      mul_le_of_le_one_left (log_nonneg (by norm_num)) (by change (1/100:ℝ) ≤ 1; norm_num)
    linarith only [hpay, htX, htoll, log₂, hcX]
  have route := finiteStack_rectangle_test s P hβ.le m l R S proj f g hf hg decode tail
  have hlog : (n:ℝ)*log (Fintype.card (D×b)) =
      log (Nat.card (Fin n → D)) + log (Nat.card (Fin n → b)) := by
    rw [Fintype.card_prod,Nat.cast_mul,log_mul (by positivity) (by positivity)]
    simp only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,log_pow,mul_add]
  obtain ⟨test,read,localA,localT,hU,hC'⟩ := route
  have price : cost + StackBound.fee s.A s.L s.M s.T (Fin n → A) Unit (Fin n → C) +
      dist s.M s.T*log (Nat.card Row) ≤
      StackBound.benchmark s.A s.L s.M s.T (Fin n → A) (Fin n → D) (Fin n → C) Row +
        dist s.A s.T*log (Nat.card (Fin n → b)) - 19*c₀*X := by
    simp only [StackBound.benchmark,StackBound.fee,cost,s.dist_LM,s.dist_AT,Nat.card_unique,
      Nat.cast_one,log_one,mul_zero,add_zero]
    have hlog' := congrArg (s.l * ·) hlog
    linarith only [hlog',wire]
  exact ⟨test,read,localA,localT,hU.mono price,hC'.mono price⟩

#print axioms finiteStack_test_at_cutoff
#print axioms finitePrice_packet_wire_room

end
end RadicalMultiplicity
