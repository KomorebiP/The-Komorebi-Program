import FiniteStackCutoff
import OAI.NumberTheory.ABC.Cost.Copy
import OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry

/-! Widths and the partial direct-sum bonus for the four-site layout.
The support-function proof follows the pinned OpenAI cost geometry. -/

namespace RadicalMultiplicity.FourSiteScene

open OAI.NumberTheory.ABC.Cost OAI.NumberTheory.Transcendence.Tensor
open Scene (pt)
open MeasureTheory Flat Cap
open scoped Classical RealInnerProductSpace

noncomputable section

variable (s : FourSiteScene)

def sites : Finset Plane := {s.A,s.L,s.M,s.T}

private theorem support_identity (v : Plane) :
    Cap.support s.sites v + Cap.support {s.A,s.M} v =
      Cap.support {s.A,s.M,s.T} v + Cap.support {s.A,s.M,s.L} v := by
  rw [show s.sites = {s.L,s.T,s.A,s.M} by ext; simp [sites]; tauto]
  rw [show ({s.A,s.M,s.T} : Finset Plane) = {s.T,s.A,s.M} by ext; simp; tauto]
  rw [show ({s.A,s.M,s.L} : Finset Plane) = {s.L,s.A,s.M} by ext; simp; tauto]
  rw [ins (Finset.insert_nonempty ..),ins (Finset.insert_nonempty ..),
    ins (Finset.insert_nonempty ..)]
  rcases le_total 0 (v 0) with hv | hv
  · have hl : ⟪s.L,v⟫ ≤ Cap.support {s.A,s.M} v := by
      refine le_trans ?_ (le_support (show s.M ∈ ({s.A,s.M}:Finset Plane) by simp) v)
      simp [L,M,pt,PiLp.inner_apply,Fin.sum_univ_two]
      exact mul_nonneg hv s.hl.le
    rw [max_eq_right (hl.trans (le_max_right ..)),max_eq_right hl]
  · have ht : ⟪s.T,v⟫ ≤ Cap.support {s.A,s.M} v := by
      refine le_trans ?_ (le_support (show s.A ∈ ({s.A,s.M}:Finset Plane) by simp) v)
      simp [T,A,pt,PiLp.inner_apply,Fin.sum_univ_two]
      linarith only [hv,mul_nonpos_of_nonneg_of_nonpos (add_pos s.hl s.hg).le hv]
    rw [max_eq_right ht,add_comm]

/-- The additional width is exactly the semiperimeter increment
for inserting the left transport site into the other three sites. -/
theorem width_increment :
    width s.sites = width {s.A,s.M,s.T} +
      (dist s.A s.L + dist s.M s.L - dist s.A s.M)/2 := by
  have hid : width s.sites + dist s.A s.M =
      width {s.A,s.M,s.T} + width {s.A,s.M,s.L} := by
    rw [← width_pair,width_eq,width_eq,width_eq,width_eq,← mul_add,← mul_add,
      ← integral_add (Cap.integrable _) (Cap.integrable _),
      ← integral_add (Cap.integrable _) (Cap.integrable _)]
    exact congrArg _ (integral_congr_ae (.of_forall (support_identity s)))
  linarith only [hid,dist_comm s.L s.A,
    show width {s.A,s.M,s.L} = (dist s.A s.M + dist s.M s.L + dist s.L s.A)/2
      from width_triangle ..]

theorem width_perimeter :
    width s.sites = (dist s.A s.L + s.l + dist s.M s.T + dist s.A s.T)/2 := by
  rw [s.width_increment,width_triangle,perim3,dist_comm s.M s.L,dist_comm s.T s.A,s.dist_LM]
  ring

/-- The actual four sites admit the triangle bonus used by activation. -/
theorem bonus : Bonus s.sites {s.A,s.M,s.T} := by
  have e : s.sites = insert s.L {s.A,s.M,s.T} := Finset.insert_comm ..
  rw [e]
  refine @bonus_insert {s.A,s.M,s.T} s.A s.M s.L (by simp) (by simp) ?_
  rw [← e]
  exact s.width_increment

private theorem sqrtGap (a t : ℝ) (ha : 0 < a) :
    let u := Real.sqrt (a^2+t^2)-a
    0 ≤ u ∧ u*(u+2*a) = t^2 := by
  intro u
  have hq : (Real.sqrt (a^2+t^2))^2 = a^2+t^2 := Real.sq_sqrt (by positivity)
  have hle : a ≤ Real.sqrt (a^2+t^2) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [hq]
    exact le_add_of_nonneg_right (sq_nonneg t)
  exact ⟨sub_nonneg.mpr hle,by dsimp only [u]; nlinarith only [hq]⟩

/-- The triangle bonus retains nine tenths of the excess width at
the horizontal separation used by the finite cutoff. -/
theorem width_gap (hl : s.l = 1/100) (hg : 1 ≤ s.g) (ht : s.t ≤ 1) :
    let gap := width s.sites - dist s.A s.T
    s.t^2/6 ≤ gap ∧ gap ≤ s.t^2 ∧
      dist s.A s.T + (9/10)*gap ≤ width {s.A,s.M,s.T} := by
  intro gap
  let x := Real.sqrt (1+s.t^2)-1
  let y := Real.sqrt ((1+s.l)^2+s.t^2)-(1+s.l)
  let z := Real.sqrt (s.g^2+s.t^2)-s.g
  have hAL : dist s.A s.L = 1+x := by
    rw [A,L,Scene.dist_pt]
    norm_num [x]
  have hAM : dist s.A s.M = 1+s.l+y := by
    rw [A,M,Scene.dist_pt]
    simp only [sub_zero,y,sub_neg_eq_add]
    rw [add_comm s.l 1,add_sub_cancel]
  have hMT : dist s.M s.T = s.g+z := by
    rw [M,T,Scene.dist_pt,show s.l+s.g-s.l = s.g by ring]
    simp [z]
  have hx : 0 ≤ x ∧ x*(x+2) = s.t^2 := by
    simpa only [x,one_pow,mul_one] using sqrtGap 1 s.t (by norm_num)
  obtain ⟨hy₀,hy⟩ := sqrtGap (1+s.l) s.t (by linarith only [s.hl])
  obtain ⟨hz₀,hz⟩ := sqrtGap s.g s.t s.hg
  change 0 ≤ y at hy₀
  change y*(y+2*(1+s.l)) = s.t^2 at hy
  change 0 ≤ z at hz₀
  change z*(z+2*s.g) = s.t^2 at hz
  have hgap : gap = (x+z)/2 := by
    dsimp only [gap]
    rw [s.width_perimeter,hAL,hMT,s.dist_AT]
    ring
  have htriangle : width {s.A,s.M,s.T} = dist s.A s.T+(y+z)/2 := by
    rw [width_triangle,perim3,hAM,hMT,dist_comm s.T s.A,s.dist_AT]
    ring
  have hx₁ : x ≤ 1 := by
    have ht₂ : s.t^2 ≤ 1 := by
      nlinarith only [mul_nonneg (show 0 ≤ 1+s.t by linarith only [s.ht])
        (sub_nonneg.mpr ht)]
    nlinarith only [hx.2,ht₂,sq_nonneg x]
  have hyx : y ≤ x := by
    by_contra! h
    have hpos : 0 < y+2*(1+s.l) := by linarith only [hy₀,s.hl]
    have h₁ := mul_lt_mul_of_pos_right h hpos
    have h₂ := mul_le_mul_of_nonneg_left (show x+2 ≤ y+2*(1+s.l) by linarith only [h,s.hl]) hx.1
    rw [hy] at h₁
    rw [hx.2] at h₂
    exact h₁.not_ge h₂
  have hratio : x ≤ (1+s.l)*y := by
    have hden : y+2*(1+s.l) ≤ (1+s.l)*(x+2) := by
      nlinarith only [hyx,mul_nonneg s.hl.le hx.1]
    have h := mul_le_mul_of_nonneg_left hden hy₀
    rw [hy,← hx.2,← mul_assoc,mul_comm y] at h
    exact le_of_mul_le_mul_right h (by linarith only [hx.1])
  rw [hgap,htriangle]
  have hlow : s.t^2 ≤ 3*x := by
    nlinarith only [hx.2,mul_nonneg hx.1 (sub_nonneg.mpr hx₁)]
  have hhigh : x+z ≤ 2*s.t^2 := by
    nlinarith only [hx.2,hz,sq_nonneg x,sq_nonneg z,
      mul_nonneg hz₀ (sub_nonneg.mpr hg),hx.1,hz₀]
  rw [hl] at hratio
  exact ⟨by linarith only [hlow,hz₀],by linarith only [hhigh],
    by linarith only [hratio,hy₀,hz₀]⟩

/-- All width inequalities used by the numerical activation margin
hold on the same layout as the verified stack and rectangle. -/
theorem width_at_cutoff (mask β lam : ℝ) (hm : 1 ≤ mask) (hβ : 0 < β) (hlam : 0 ≤ lam)
    (hprod : β*lam ≤ 1) :
    let s := finitePriceScene mask β lam hm hβ hlam
    let gap := width s.sites - dist s.A s.T
    let c₀ := (1/100:ℝ)*β*lam/100
    0 ≤ gap ∧ 100*gap ≤ c₀ ∧
      dist s.A s.T + (9/10)*gap ≤ width {s.A,s.M,s.T} ∧
      Bonus s.sites {s.A,s.M,s.T} := by
  intro s gap c₀
  have hc₀ : 0 ≤ c₀ := by dsimp only [c₀]; positivity
  have hc₁ : c₀ ≤ 1 := by dsimp only [c₀]; linarith only [hprod]
  have hsmall : s.t ≤ c₀/100 := by
    change c₀/(100*(1000+mask+5)) ≤ c₀/100
    refine div_le_div_of_nonneg_left hc₀ (by norm_num) ?_
    linarith only [hm]
  have ht₁ : s.t ≤ 1 := by linarith only [hsmall,hc₁]
  have hg₁ : 1 ≤ s.g := by change 1 ≤ 2*mask; linarith only [hm]
  obtain ⟨hl,hu,htri⟩ := s.width_gap rfl hg₁ ht₁
  have ht₂ : s.t^2 ≤ s.t := by
    nlinarith only [mul_nonneg s.ht (sub_nonneg.mpr ht₁)]
  exact ⟨(by positivity : 0 ≤ s.t^2/6).trans hl,by linarith only [hu,ht₂,hsmall],htri,s.bonus⟩

/-- The mask legs of the mirrored benchmark cost at most seven
times the excess width times the number-scale parameter. -/
theorem mirror_loss {mask X : ℝ} (hm : 1 ≤ mask) (hg : s.g = 2*mask) (ht : s.t ≤ 1)
    {A D C : Type} (hA : Real.log (Nat.card A) ≤ X)
    (hC : Real.log (Nat.card C) ≤ mask*X) (hX : 0 ≤ X) :
    2*(StackBound.fee s.A s.L s.M s.T A D C - StackBound.fee s.A s.L0 s.M0 s.T A D C) ≤
      7*(width s.sites-dist s.A s.T)*X := by
  let x := Real.sqrt (1+s.t^2)-1
  let z := Real.sqrt (s.g^2+s.t^2)-s.g
  have hAL : dist s.A s.L = 1+x := by
    rw [FourSiteScene.A,L,Scene.dist_pt]
    norm_num [x]
  have hMT : dist s.M s.T = s.g+z := by
    rw [M,T,Scene.dist_pt,show s.l+s.g-s.l = s.g by ring]
    simp [z]
  have hx : 0 ≤ x ∧ x*(x+2) = s.t^2 := by
    simpa only [x,one_pow,mul_one] using sqrtGap 1 s.t (by norm_num)
  obtain ⟨hz₀,hz⟩ := sqrtGap s.g s.t s.hg
  change 0 ≤ z at hz₀
  change z*(z+2*s.g) = s.t^2 at hz
  have hx₁ : x ≤ 1 := by
    have ht₂ : s.t^2 ≤ 1 := by
      nlinarith only [mul_nonneg (show 0 ≤ 1+s.t by linarith only [s.ht])
        (sub_nonneg.mpr ht)]
    nlinarith only [hx.2,ht₂,sq_nonneg x]
  have hcomp : 4*mask*z ≤ 3*x := by
    rw [hg] at hz
    nlinarith only [hx.2,hz,sq_nonneg z,mul_nonneg hx.1 (sub_nonneg.mpr hx₁)]
  have hgap : width s.sites-dist s.A s.T = (x+z)/2 := by
    rw [s.width_perimeter,hAL,hMT,s.dist_AT]
    ring
  rw [StackBound.fee,StackBound.fee,hAL,hMT,s.dist_LM,s.dist_AL0,s.dist_L0M0,s.dist_M0T,hgap]
  have h₁ := mul_le_mul_of_nonneg_left hA hx.1
  have h₂ := mul_le_mul_of_nonneg_left hC hz₀
  have h₃ := mul_le_mul_of_nonneg_right hcomp hX
  nlinarith only [h₁,h₂,h₃,mul_nonneg hz₀ hX]

#print axioms FourSiteScene.width_perimeter
#print axioms FourSiteScene.bonus
#print axioms FourSiteScene.width_gap
#print axioms FourSiteScene.width_at_cutoff
#print axioms FourSiteScene.mirror_loss

end
end RadicalMultiplicity.FourSiteScene
