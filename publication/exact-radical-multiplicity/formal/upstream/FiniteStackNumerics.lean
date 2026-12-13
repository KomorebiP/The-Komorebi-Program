import FinitePriceGeometry
import FiniteProbes

/-! Budget the mirrored stack, the packet wire, and the recovery
tolls at the finite parameter powers. -/

namespace RadicalMultiplicity

open OAI.NumberTheory.ABC.Cost OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.PolyAction
open Real

noncomputable section

/-- The actual Taylor row and shallow column counts give the row-wire
premium used by the activation estimate at (n=K^6). -/
theorem finiteStack_probe_row_log {σ : Type} [Fintype σ] {L : Bool → ℕ} {r K : ℕ}
    (hK : 4 ≤ K) (hσ : Fintype.card σ ≤ K^2)
    (hL : ∀ a, L a+1 ≤ K^3*(r+1)) :
    log (Nat.card (FiniteProbeRow σ L))-log (Nat.card (Mon σ r)) ≤ (K:ℝ)^6 := by
  letI : Nonempty (Mon σ r) := ⟨⟨0,by simp⟩⟩
  letI : Nonempty (FiniteProbeRow σ L) := ⟨⟨false,⟨0,by simp⟩⟩⟩
  have hc := finiteProbe_row_aspect (σ := σ) (L := L) (r := r) (k := K^3)
    (by positivity : 0 < K^3) hL
  have hc' : (Fintype.card (FiniteProbeRow σ L):ℝ) ≤
      2*((K:ℝ)^3)^Fintype.card σ*Fintype.card (Mon σ r) := by exact_mod_cast hc
  have hRow : 0 < (Fintype.card (FiniteProbeRow σ L):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hCol : 0 < (Fintype.card (Mon σ r):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have k₄ : (4:ℝ) ≤ K := by exact_mod_cast hK
  have k₀ : (0:ℝ) < K := by linarith only [k₄]
  have k₁ : (1:ℝ) ≤ K := by linarith only [k₄]
  have hlog := log_le_log hRow hc'
  rw [log_mul (by positivity) hCol.ne',log_mul (by norm_num) (by positivity),
    log_pow,log_pow,Nat.cast_ofNat] at hlog
  simp only [Nat.card_eq_fintype_card]
  have hσ' : (Fintype.card σ:ℝ) ≤ (K:ℝ)^2 := by exact_mod_cast hσ
  have hlogK : log (K:ℝ) ≤ K := by linarith only [log_le_sub_one_of_pos k₀]
  have hh := mul_le_mul hσ' (mul_le_mul_of_nonneg_left hlogK (by norm_num : (0:ℝ)≤3))
    (log_nonneg k₁ |> mul_nonneg (by norm_num : (0:ℝ)≤3)) (by positivity)
  have h₂ : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h₃ : (4:ℝ) ≤ (K:ℝ)^3 := (by norm_num : (4:ℝ) ≤ (4:ℝ)^3).trans
    (pow_le_pow_left₀ (by norm_num) k₄ _)
  have h₄ := mul_le_mul_of_nonneg_right h₃ (show 0 ≤ (K:ℝ)^3 by positivity)
  nlinarith only [hlog,hh,h₂,h₃,h₄]

set_option maxHeartbeats 1000000 in
theorem finiteStack_activation_budgets {A D C Row Col b V : Type} [Finite b] [Nonempty b]
    [Finite V] [Nonempty V] {n : ℕ} (hn : 0 < n) {R B ζ mask β lam : ℝ}
    (hR : 1000 ≤ R) (hB : R^1000 < B) (hζ : 1/R ≤ ζ)
    (hm : 1 ≤ mask) (hmR : mask ≤ 2*R) (hβ : 0 < β) (hlam : 0 ≤ lam)
    (hprod : β*lam ≤ 1) (hc : 1/R^3 ≤ (1/100)*β*lam/100)
    (hA : log (Nat.card (Fin n → A)) ≤ (n:ℝ)*B)
    (hC : log (Nat.card (Fin n → C)) ≤ mask*((n:ℝ)*B))
    (hRows : log (Nat.card Row)-log (Nat.card Col) ≤ (n:ℝ)*R^4)
    (hDim : (Nat.card V:ℝ) ≤ R*Nat.card b) :
    let s := finitePriceScene mask β lam hm hβ hlam
    let X := (n:ℝ)*B
    let gap := Flat.width s.sites-dist s.A s.T
    let wire := 6*(n:ℝ)*R^2
    let fee := (Flat.width s.sites+1)*300/ζ
    (2*(StackBound.fee s.A s.L s.M s.T (Fin n → A) (Fin n → D) (Fin n → C) -
      StackBound.fee s.A s.L0 s.M0 s.T (Fin n → A) (Fin n → D) (Fin n → C) +
      dist s.M s.T*(log (Nat.card Row)-log (Nat.card Col))) ≤ 8*gap*X) ∧
    (dist s.A s.T*log (Nat.card (Fin n → V)) ≤ dist s.A s.T*log (Nat.card (Fin n → b))+wire) ∧
    fee + max wire ((Flat.width s.sites+gap)*log 2) +
      2*Flat.width s.sites*log 2+1 < 82*gap*X := by
  intro s X gap wire fee
  have r₁ : 1 ≤ R := by linarith only [hR]
  have r₀ : 0 < R := by linarith only [hR]
  have n₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hb₀ : 0 ≤ B := (by positivity : 0 ≤ R^1000).trans hB.le
  have hX₀ : 0 ≤ X := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hb₀
  have hc₀ : 0 ≤ (1/100:ℝ)*β*lam/100 := by positivity
  have hc₁ : (1/100:ℝ)*β*lam/100 ≤ 1 := by linarith only [hprod]
  have t₁ : s.t ≤ 1 := by
    change (1/100:ℝ)*β*lam/100/(100*(1000+mask+5)) ≤ 1
    exact (div_le_one (by positivity)).mpr (by linarith only [hm,hc₁])
  have t₀ : 1/R^5 ≤ s.t := calc
    _ = (1/R^3)/(R^2) := by rw [div_div,← pow_add]
    _ ≤ ((1/100:ℝ)*β*lam/100)/(R^2) := div_le_div_of_nonneg_right hc (by positivity)
    _ ≤ ((1/100:ℝ)*β*lam/100)/(100*(1000+mask+5)) :=
      div_le_div_of_nonneg_left hc₀ (by positivity) (by
        nlinarith only [hmR,hR,mul_nonneg (sub_nonneg.mpr hR) r₀.le])
  have gapBounds := s.width_gap rfl (by change 1 ≤ 2*mask; linarith only [hm]) t₁
  have gap₁ : 1/(6*R^10) ≤ gap := calc
    _ = (1/R^5)^2/6 := by rw [div_pow,one_pow,← pow_mul,div_div,mul_comm]
    _ ≤ s.t^2/6 := div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) t₀ 2) (by norm_num)
    _ ≤ gap := gapBounds.1
  have gap₂ : gap ≤ 1 := gapBounds.2.1.trans (by nlinarith only [t₁,mul_nonneg s.ht (sub_nonneg.mpr t₁)])
  have gap₀ : 0 ≤ gap := (by positivity : 0 ≤ 1/(6*R^10)).trans gap₁
  have huge : (n:ℝ)*R^6 < gap*X := by
    have hr : 6*R^16 ≤ R^1000 := calc
      _ ≤ R^17 := by
        rw [show (17:ℕ) = 1+16 from rfl,pow_add,pow_one]
        exact mul_le_mul_of_nonneg_right (show (6:ℝ) ≤ R by linarith only [hR]) (by positivity)
      _ ≤ _ := pow_le_pow_right₀ r₁ (by decide)
    have mm : R^6 < gap*B := by
      have h := mul_lt_mul_of_pos_left (hr.trans_lt hB) (show 0 < 1/(6*R^10) by positivity)
      have eq : (1/(6*R^10))*(6*R^16) = R^6 := by
        field_simp
      rw [eq] at h
      exact h.trans_le (mul_le_mul_of_nonneg_right gap₁ hb₀)
    dsimp only [X]
    rw [mul_left_comm gap]
    exact mul_lt_mul_of_pos_left mm (Nat.cast_pos.mpr hn)
  have dist₁ : dist s.A s.T ≤ 5*R := by
    rw [s.dist_AT]
    change 1+1/100+2*mask ≤ 5*R
    linarith only [hmR,hR]
  have width₁ : Flat.width s.sites ≤ 6*R := by dsimp only [gap] at gap₂; linarith only [gap₂,dist₁,hR]
  have width₀ : 0 ≤ Flat.width s.sites := by
    rw [s.width_perimeter]
    have a₀ : 0 ≤ dist s.A s.L := dist_nonneg
    have b₀ : 0 ≤ dist s.M s.T := dist_nonneg
    have c₀ : 0 ≤ dist s.A s.T := dist_nonneg
    exact div_nonneg (by linarith only [s.hl,a₀,b₀,c₀]) (by norm_num)
  have mt₁ : dist s.M s.T ≤ 5*R := by
    rw [FourSiteScene.M,FourSiteScene.T,Scene.dist_pt,show s.l+s.g-s.l = s.g by ring,
      zero_sub,neg_sq]
    have ht₂ : s.t^2 ≤ 1 := by nlinarith only [t₁,mul_nonneg s.ht (sub_nonneg.mpr t₁)]
    have hsg : s.g ≤ 4*R := by change 2*mask ≤ 4*R; linarith only [hmR]
    have hsg₂ := pow_le_pow_left₀ s.hg.le hsg 2
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith only [hsg₂,ht₂,sq_nonneg (R-1),hR]⟩
  have row₁ : 2*dist s.M s.T*(log (Nat.card Row)-log (Nat.card Col)) ≤ gap*X := by
    refine le_of_lt ((?_ : _ ≤ (n:ℝ)*R^6).trans_lt huge)
    calc
      _ ≤ 2*dist s.M s.T*((n:ℝ)*R^4) :=
        mul_le_mul_of_nonneg_left hRows (by positivity)
      _ ≤ (10*R)*((n:ℝ)*R^4) := mul_le_mul_of_nonneg_right
        (by linarith only [mt₁]) (by positivity)
      _ = (n:ℝ)*(10*R^5) := by ring
      _ ≤ _ := by
        have hp : 10*R^5 ≤ R^6 := by
          rw [show (6:ℕ) = 1+5 from rfl,pow_add,pow_one]
          exact mul_le_mul_of_nonneg_right (by linarith only [hR]) (by positivity)
        exact mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)
  have hMirror := s.mirror_loss hm rfl t₁ (D := Fin n → D) hA hC hX₀
  have wireRoom : dist s.A s.T*log (Nat.card (Fin n → V)) ≤
      dist s.A s.T*log (Nat.card (Fin n → b))+wire := by
    have v₀ : (0:ℝ) < Nat.card V := Nat.cast_pos.mpr Nat.card_pos
    have b₀ : (0:ℝ) < Nat.card b := Nat.cast_pos.mpr Nat.card_pos
    have hd := log_le_log v₀ hDim
    rw [log_mul r₀.ne' b₀.ne'] at hd
    have hh : log (Nat.card (Fin n → V))-log (Nat.card (Fin n → b)) ≤ (n:ℝ)*R := by
      rw [Nat.card_fun,Nat.card_fun,Nat.card_fin,Nat.cast_pow,Nat.cast_pow,log_pow,log_pow,← mul_sub]
      exact mul_le_mul_of_nonneg_left (by linarith only [hd,log_le_sub_one_of_pos r₀]) (by positivity)
    have h₁ := mul_le_mul_of_nonneg_left hh (dist_nonneg (x := s.A) (y := s.T))
    have h₂ := mul_le_mul_of_nonneg_right dist₁ (show 0 ≤ (n:ℝ)*R by positivity)
    dsimp only [wire]
    nlinarith only [h₁,h₂,mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg R)]
  have fees : fee + max wire ((Flat.width s.sites+gap)*log 2) +
      2*Flat.width s.sites*log 2+1 ≤ (n:ℝ)*R^6 := by
    have log₂ : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have ζ₀ : 0 < ζ := (by positivity : 0 < 1/R).trans_le hζ
    have fee₁ : fee ≤ 2100*R^2 := calc
      _ ≤ (Flat.width s.sites+1)*300/(1/R) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hζ
      _ ≤ (7*R)*300/(1/R) := by gcongr; linarith only [width₁,hR]
      _ = _ := by rw [div_div_eq_mul_div]; ring
    have max₁ : max wire ((Flat.width s.sites+gap)*log 2) ≤ 7*(n:ℝ)*R^2 := by
      apply max_le
      · dsimp only [wire]
        gcongr
        norm_num
      · calc
          _ ≤ (7*R)*1 := by
            exact mul_le_mul (by linarith only [width₁,gap₂,hR]) log₂ (log_nonneg (by norm_num))
              (by positivity)
          _ ≤ _ := by
            rw [mul_one,pow_two]
            nlinarith only [mul_le_mul_of_nonneg_left n₁ (show 0 ≤ R*R by positivity),
              mul_le_mul_of_nonneg_right r₁ r₀.le]
    have bits : 2*Flat.width s.sites*log 2 ≤ 12*R := by
      have h := mul_le_mul_of_nonneg_left log₂ (mul_nonneg (by norm_num : (0:ℝ)≤2) width₀)
      linarith only [h,width₁]
    have h₁ : R ≤ R^2 := le_self_pow₀ r₁ (by decide)
    have h₂ : 1 ≤ R^2 := one_le_pow₀ r₁
    have h₃ : R^2 ≤ (n:ℝ)*R^2 := le_mul_of_one_le_left (by positivity) n₁
    have h₄ : (2120:ℝ) ≤ R^4 := (by norm_num : (2120:ℝ) ≤ 1000^4).trans
      (pow_le_pow_left₀ (by norm_num) hR 4)
    have h₅ := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ (n:ℝ)*R^2 by positivity)
    linarith only [fee₁,max₁,bits,h₁,h₂,h₃,h₅,show (n:ℝ)*R^2*R^4 = n*R^6 by ring]
  exact ⟨by linarith only [hMirror,row₁],wireRoom,fees.trans_lt (huge.trans_le
    (by nlinarith only [mul_nonneg gap₀ hX₀]))⟩

#print axioms finiteStack_activation_budgets
#print axioms finiteStack_probe_row_log

end
end RadicalMultiplicity
