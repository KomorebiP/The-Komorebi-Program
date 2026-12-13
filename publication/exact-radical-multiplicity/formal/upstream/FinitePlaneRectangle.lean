module

public import OAI.NumberTheory.ABC.Cost.Scene
public import OAI.NumberTheory.ABC.Cost.RestoreRoute
public import OAI.NumberTheory.ABC.Cost.StackBoundSpec
public import OAI.NumberTheory.ABC.Cost.UpperDefs
public import OAI.NumberTheory.ABC.Cost.TailCuts
import all OAI.NumberTheory.ABC.Cost.TailRectangle

/-! The rectangle with a variable horizontal side, as required by
the four-site geometry at the finite cutoff. -/

@[expose] public section

noncomputable section

namespace RadicalMultiplicity

open OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.ABC.Cost.Restore (quad)
open OAI.NumberTheory.Transcendence.Tensor
open Scene (pt)

/-- The packet wires extend one unit to the left and `g` to the
right of the rectangle of horizontal length `l` and height `t`. -/
structure FourSiteScene where
  l : ℝ
  g : ℝ
  t : ℝ
  hl : 0 < l
  hg : 0 < g
  ht : 0 ≤ t

namespace FourSiteScene

variable (s : FourSiteScene)

def A (_s : FourSiteScene) : Plane := pt (-1) 0
def L : Plane := pt 0 s.t
def M : Plane := pt s.l s.t
def T : Plane := pt (s.l+s.g) 0
def L0 (_s : FourSiteScene) : Plane := pt 0 0
def M0 : Plane := pt s.l 0
def L' : Plane := pt 0 (-s.t)
def M' : Plane := pt s.l (-s.t)

theorem dist_AL0 : dist s.A s.L0 = 1 := by simp [A,L0,Scene.dist_pt]
theorem dist_M0T : dist s.M0 s.T = s.g := by
  simp [M0,T,Scene.dist_pt, Real.sqrt_sq s.hg.le]
theorem dist_L0M0 : dist s.L0 s.M0 = s.l := by
  simp [L0,M0,Scene.dist_pt, Real.sqrt_sq s.hl.le]
theorem dist_LM : dist s.L s.M = s.l := by
  simp [L,M,Scene.dist_pt, Real.sqrt_sq s.hl.le]
theorem dist_AT : dist s.A s.T = 1+s.l+s.g := by
  rw [A,T,Scene.dist_pt, sub_self, pow_two (0:ℝ), zero_mul, add_zero,
    show s.l+s.g - -1 = 1+s.l+s.g by ring]
  exact Real.sqrt_sq (by linarith only [s.hl,s.hg])

theorem mirror : StackBound.Mirror s.A s.L s.M s.T s.L' s.M' s.L0 s.M0 where
  al := by simp [A,L',L,Scene.dist_pt]
  lm := by simp [L',M',L,M,Scene.dist_pt]
  mt := by simp [T,M',M,Scene.dist_pt]
  l_mid := by ext i; fin_cases i <;> simp [L0,L,L',pt]
  m_mid := by ext i; fin_cases i <;> simp [M0,M,M',pt] <;> ring
  path := by rw [s.dist_AT,s.dist_AL0,s.dist_L0M0,s.dist_M0T]

end FourSiteScene

open Real

private theorem mapQuad {A L M T S S' : Type} (f : S → S') (a l m t : S) :
    (quad a l m t A L M T).map f = quad (f a) (f l) (f m) (f t) A L M T := by
  simp only [quad, Layout.map_prod, Layout.map_atom]

/-- The midpoint of the two collapses charges `l` times the log
horizontal rank and `t` times the log vertical rank. Move the packet
legs to the exterior sites using the two prescribed wires. -/
theorem finitePrice_rectangle {A L M T F : Type} [Field F] [Fintype A] [Fintype L]
    [Fintype M] [Fintype T] (R : UpperPrice F) (s : FourSiteScene)
    {w : ℝ} {n : ℕ} (mid : R.HasMid w n) (hw : 2*s.l ≤ w) (hn : Nat.card (A×L×M×T) ≤ n)
    {Z : A×L×M×T → F} {h v : ℝ} (hh : (hcut Z).rank ≤ exp h) (hv : (vcut Z).rank ≤ exp v) :
    R.Cheap (quad s.A s.L s.M s.T A L M T) Z
      (s.l*h+s.t*v+s.l*log 2+(log (Fintype.card A)+s.g*log (Fintype.card T))) := by
  let layout := quad ((0,0):ℝ × ℝ) (0,s.t) (s.l,s.t) (s.l,0) A L M T
  let horizontal : ℝ × ℝ → Plane := fun z => pt (2*z.1) 0
  let vertical : ℝ × ℝ → Plane := fun z => pt 0 (2*z.2)
  have dx : dist (pt (2*s.l) 0) (pt 0 0) = 2*s.l := by
    rw [dist_comm, Scene.dist_pt]
    simpa using Real.sqrt_sq (by linarith only [s.hl] : 0 ≤ 2*s.l)
  have dy : dist (pt 0 (2*s.t)) (pt 0 0) = 2*s.t := by
    rw [dist_comm, Scene.dist_pt]
    simpa using Real.sqrt_sq (by linarith only [s.ht] : 0 ≤ 2*s.t)
  have horiz_layout : layout.map horizontal = quad (pt 0 0) (pt 0 0) (pt (2*s.l) 0) (pt (2*s.l) 0) A L M T := by
    simp [layout,horizontal]
  have horiz : R.Cheap (layout.map horizontal) Z (2*s.l*h) := by
    simpa only [horiz_layout,dx] using UpperPrice.cheap_horizontal R (pt 0 0) (pt (2*s.l) 0) hh
  have vert : R.Cheap (layout.map vertical) Z (2*s.t*v) := by
    simpa only [layout,mapQuad,vertical,mul_zero,dy] using UpperPrice.cheap_vertical R (pt 0 0) (pt 0 (2*s.t)) hv
  let sites : Finset Plane := {pt (2*s.l) 0,pt 0 0}
  have supp : (layout.map horizontal).supp ⊆ (sites:Set Plane) := by
    rw [horiz_layout]
    unfold quad
    repeat' first
      | refine (Layout.supp_prod ..).trans (Set.union_subset ?_ ?_)
      | refine (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr ?_)
    all_goals simp [sites]
  have width : Flat.width sites = 2*s.l := (Flat.Cap.width_pair ..).trans dx
  have middle := mid vert horiz (by simp [sites]) supp (width.le.trans hw) hn
  have point (x y : ℝ) :
      ((2:ℝ)⁻¹ • vertical + (2:ℝ)⁻¹ • horizontal) (x,y) = pt x y := by
    ext i
    fin_cases i <;> simp [horizontal,vertical,pt]
  rw [width] at middle
  simp only [layout,mapQuad,point] at middle
  have hc : R.Cheap (quad s.L0 s.L s.M s.M0 A L M T) Z (s.l*h+s.t*v+s.l*log 2) :=
    middle.mono (by linarith only)
  simpa only [dist_comm s.L0 s.A,s.dist_AL0,s.dist_M0T,one_mul,
    Nat.card_eq_fintype_card] using UpperPrice.move R s.A s.T hc

#print axioms finitePrice_rectangle

end RadicalMultiplicity
end
