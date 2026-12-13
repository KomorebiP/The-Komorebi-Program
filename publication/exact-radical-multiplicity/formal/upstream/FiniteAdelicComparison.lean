import OAI.NumberTheory.ABC.Cost.FocusResult

/-! The finite numerical contradiction at the end of the adelic
comparison, independent of the upstream probe size parameters. -/

namespace RadicalMultiplicity

open OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField

/-- Cancel the packet-wire cost and compare the position gain against the
fees. The two error branches are charged as a maximum, as in activation. -/
theorem finiteAdelic_margin_of_loss
    {X gap c₀ distance w tri logm logB logV ref u c err fee row wire loss : ℝ}
    (hX : 0 ≤ X) (hgap : 0 ≤ gap) (hc₀ : 100 * gap ≤ c₀)
    (hw : w ≤ distance + gap) (htri : distance + 9/10 * gap ≤ tri)
    (hm : 100 * X ≤ logm) (hm' : logm ≤ 100 * X + Real.log 2)
    (hu : u ≤ ref + row) (hc : ref - loss * gap * X ≤ c)
    (he : err ≤ ref + distance * logB - c₀ * X)
    (hv : distance * logV ≤ distance * logB + wire)
    (budget : fee + max (row + wire) ((w + gap) * Real.log 2) + 2 * w * Real.log 2 + 1 <
      (90-loss)*gap*X) :
    fee + max (u + distance * logm + distance * logV) (err + w * (logm + Real.log 2)) +
        2 * w * Real.log 2 + 1 <
      c + tri * logm + distance * logB := by
  let base := ref + distance * logm + distance * logB
  have hm₀ : 0 ≤ logm := (mul_nonneg (by norm_num) hX).trans hm
  have top : base + (90-loss)*gap*X ≤ c + tri * logm + distance * logB := by
    have h₁ := mul_le_mul_of_nonneg_right htri hm₀
    have h₂ := mul_le_mul_of_nonneg_left hm (show 0 ≤ 9/10 * gap by positivity)
    dsimp [base]
    linarith only [h₁, h₂, hc]
  have one : u + distance * logm + distance * logV ≤ base + (row + wire) := by
    dsimp [base]
    linarith only [hu, hv]
  have two : err + w * (logm + Real.log 2) ≤ base + (w + gap) * Real.log 2 := by
    have h₁ := mul_le_mul_of_nonneg_right hw hm₀
    have h₂ := mul_le_mul_of_nonneg_left hm' hgap
    have h₃ := mul_le_mul_of_nonneg_right hc₀ hX
    dsimp [base]
    linarith only [he, h₁, h₂, h₃]
  have cap : max (u + distance * logm + distance * logV) (err + w * (logm + Real.log 2)) ≤
      base + max (row + wire) ((w + gap) * Real.log 2) :=
    max_le (one.trans (add_le_add_right (le_max_left _ _) _))
    (two.trans (add_le_add_right (le_max_right _ _) _))
  exact lt_of_lt_of_le (by linarith only [cap, budget]) top

theorem finiteAdelic_margin
    {X gap c₀ distance w tri logm logB logV ref u c err fee row wire : ℝ}
    (hX : 0 ≤ X) (hgap : 0 ≤ gap) (hc₀ : 100 * gap ≤ c₀)
    (hw : w ≤ distance + gap) (htri : distance + 9/10 * gap ≤ tri)
    (hm : 100 * X ≤ logm) (hm' : logm ≤ 100 * X + Real.log 2)
    (hu : u ≤ ref + row) (hc : ref - 5 * gap * X ≤ c)
    (he : err ≤ ref + distance * logB - c₀ * X)
    (hv : distance * logV ≤ distance * logB + wire)
    (budget : fee + max (row + wire) ((w + gap) * Real.log 2) + 2 * w * Real.log 2 + 1 < 85 * gap * X) :
    fee + max (u + distance * logm + distance * logV) (err + w * (logm + Real.log 2)) +
        2 * w * Real.log 2 + 1 <
      c + tri * logm + distance * logB :=
  finiteAdelic_margin_of_loss hX hgap hc₀ hw htri hm hm' hu hc he hv
    (by simpa only [show (90:ℝ)-5 = 85 by norm_num] using budget)

/-- The activation contradiction is available on any fixed field,
layout, and stage satisfying its tensor and recovery hypotheses. -/
theorem finiteAdelic_activation {K k : Type} [Field K] [NumberField K] [Field k]
    {X H B V : Type} [Finite X] [Fintype H] [Finite B] [Nonempty B] [Fintype V]
    {A M T : Plane} {s : Finset Plane} {m : ℕ} {L : Layout Plane (X × H)}
    {U C : X × H → 𝓞 K} {P : ColdPrice K} {R : UpperPrice k} {red : 𝓞 K →+* k}
    {u c fee err widthBudget : ℝ} {sizeBudget : ℕ}
    (hm : 2 ≤ m) (hA : A ∈ s) (hM : M ∈ s) (hT : T ∈ s) (bonus : Bonus s {A, M, T})
    (shape : ∃ D : Layout Plane X, L = D.prod (Layout.atom T H)) (hL : L.supp ⊆ s)
    (hU : P.val L (algebraMap _ K ∘ U) = ↑u) (hC : (↑c : WithBot ℝ) ≤ P.val L (algebraMap _ K ∘ C))
    (hFee : 0 ≤ fee)
    (hMarked : ∀ i : ℕ, 1 ≤ i → i ≤ m →
      P.val (wave L M i) (markedTensor i (algebraMap _ K ∘ U) (algebraMap _ K ∘ C)) ≤
        ↑((i : ℝ) * u + fee))
    (recover : R.Recovers widthBudget sizeBudget P red (focal L M A T m) (focus m U C))
    (hWidth : Flat.width s ≤ widthBudget) (hSize : Nat.card (FocusIdx m (X × H)) * Nat.card B ^ 2 ≤ sizeBudget)
    (test : HasTest R A T B V L (red ∘ U) (red ∘ C) err)
    (margin : fee + max
        (u + dist A T * Real.log m + dist A T * Real.log (Nat.card V))
        (err + Flat.width s * (Real.log m + Real.log 2)) + 2 * Flat.width s * Real.log 2 + 1 <
      c + Flat.width {A, M, T} * Real.log m + dist A T * Real.log (Nat.card B)) :
    False :=
  margin.not_ge (activation hm hA hM hT bonus shape hL hU hC hFee hMarked recover hWidth hSize test)

#print axioms finiteAdelic_margin
#print axioms finiteAdelic_margin_of_loss
#print axioms finiteAdelic_activation

end RadicalMultiplicity
