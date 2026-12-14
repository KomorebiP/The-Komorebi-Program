import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecificLimits.Basic

/- Komorebi P., draft 0.7. Independent lemmas for the forward comparison.
   Geometric, analytic and convergence hypotheses are stated at each use. -/
namespace Komorebi.Forward
open Filter Topology

section Quotient
variable {A : Type*} [CommRing A]

def inc (d x h y k : A) : A := x*k + y*h + d*h*k

theorem productTarget (d x h y k : A) :
    x*y + d*inc d x h y k = (x + d*h)*(y + d*k) := by
  unfold inc
  ring

theorem interchange (d x h y k a b : A) :
    inc d x (h+a) y (k+b) =
    inc d x h y k + inc d (x+d*h) a (y+d*k) b := by
  unfold inc
  ring

theorem evalNull (d e x y h k : A) (he : e*e = d*e) :
    (x + h*e)*(y + k*e) = x*y + inc d x h y k * e := by
  unfold inc
  calc
    _ = x*y + (x*k + y*h)*e + h*k*(e*e) := by ring
    _ = _ := by rw [he]; ring

theorem reframe (d v x h : A) :
    x+(d*v)*h=x+d*(v*h) := by rw [mul_assoc]

theorem shearCocycle (a b c j k : A) :
    (a - j*b) + j*(b - k*c) = a - (j*k)*c := by ring

theorem primeEntry (a s : A) : a*s - a = a*(s-1) := by ring
end Quotient

section Maps
variable {G : Type*} [Group G]

theorem cancelFrames (x y z a b : G) :
    (x*a*y⁻¹)*(y*b*z⁻¹) = x*(a*b)*z⁻¹ := by
  simp only [mul_assoc, inv_mul_cancel_left]

theorem mixedSquare (g h wi wj t r : G) (e : t*g=h*r) :
    (h*wj⁻¹)*(wj*r*wi⁻¹) = t*(g*wi⁻¹) := by
  rw [← mul_assoc t, e]
  simp only [mul_assoc, inv_mul_cancel_left]
/-- The two actions with the same target parameter give a loop.
    Two commuting squares for an arbitrary third action imply naturality. -/
theorem splitLoop (a b c d v w : G)
    (ha : a*w=v*c) (hb : b*w=v*d) :
    (a*b⁻¹)*v = v*(c*d⁻¹) := by
  have h : b⁻¹*v = w*d⁻¹ := by
    calc
      _ = b⁻¹ * (v*d) * d⁻¹ := by simp [mul_assoc]
      _ = _ := by rw [← hb]; simp
  rw [mul_assoc, h, ← mul_assoc, ha, mul_assoc]

theorem loopInFrame (x y d : G) :
    (x*d*y⁻¹)*(x*y⁻¹)⁻¹ = x*d*x⁻¹ := by
  simp [mul_assoc]

end Maps

/-- Joint approximant at a place where the first weight tends to one. -/
theorem returning {w f g : ℕ → ℝ} {a b : ℝ}
    (hw : Tendsto w atTop (𝓝 1)) (hf : Tendsto f atTop (𝓝 a))
    (hg : Tendsto g atTop (𝓝 b)) :
    Tendsto (fun n => w n * f n - (1-w n)*g n) atTop (𝓝 a) := by
  have h := (hw.mul hf).sub (((tendsto_const_nhds (x := (1 : ℝ))).sub hw).mul hg)
  simpa using h

/-- The real specialization of the same elementary limit identity. -/
theorem escaping {w f g : ℕ → ℝ} {a b : ℝ}
    (hw : Tendsto w atTop (𝓝 0)) (hf : Tendsto f atTop (𝓝 a))
    (hg : Tendsto g atTop (𝓝 b)) :
    Tendsto (fun n => w n * f n - (1-w n)*g n) atTop (𝓝 (-b)) := by
  have h := (hw.mul hf).sub (((tendsto_const_nhds (x := (1 : ℝ))).sub hw).mul hg)
  simpa using h

/-- In logarithmic coordinates the unit winding gives invariance
    under a strict contraction. Continuity is only needed at zero. -/
theorem unitRigidity (f : ℝ → ℝ) (hc : ContinuousAt f 0)
    (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1)
    (he : ∀ x : ℝ, f (r*x) = f x) (x : ℝ) :
    f x = f 0 := by
  have e : ∀ n : ℕ, f (r^n*x) = f x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_assoc, he, ih]
  have ht : Tendsto (fun n : ℕ => r^n*x) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1).mul_const x
  have hf : Tendsto (fun n : ℕ => f (r^n*x)) atTop (𝓝 (f 0)) := hc.tendsto.comp ht
  have g : (fun n : ℕ => f (r^n*x)) = fun _ => f x := funext e
  rw [g] at hf
  exact tendsto_nhds_unique tendsto_const_nhds hf

theorem offDiagonal {a b x : ℝ} (hn : a ≠ b) (he : a*x = x*b) :
    x = 0 := by
  apply (mul_eq_zero.mp (show (a-b)*x = 0 by rw [sub_mul, he, mul_comm x b, sub_self])).resolve_left
  exact sub_ne_zero.mpr hn

theorem oddEuler (L w : ℝ) : -2*L - (-2*L)*w = -2*(1-w)*L := by ring

theorem firstShear (z : ℝ) : (-2*z)*((2:ℝ)^3-1) = -14*z := by ring

/-- The upper corrections at infinity are independent of all later grades. -/
theorem infinityY (u R h : ℚ) :
    (-u/2)*R^2 - R*(-(h*R*u)/2) = u*R^2*(h-1)/2 := by ring

theorem infinityXY (u R h : ℚ) :
    (-u^2/12)*R^2 - (-(h*R*u)^2/12) = (u*R)^2*(h^2-1)/12 := by ring

theorem stepXY (u : ℚ) :
    -(u^2)/12 + u*(-u/2) + u^2 = u^2/2 - u^2/12 := by ring

theorem windingCoeff {h b x y : ℚ} (hh : h ≠ 1)
    (hx : (1-h)*x=b) (hy : (1-h)*y=b) : x=y := by
  exact mul_left_cancel₀ (sub_ne_zero.mpr hh.symm) (hx.trans hy.symm)

section Span
variable {A : Type*} [CommRing A]
def leg (a b m : A) (v : A × A × A) : A × A × A :=
  (v.1 + a*v.2.2, v.2.1 + b*v.2.2, m*v.2.2)
def num (a b m : A) (v : A × A × A) : A × A × A :=
  (m*v.1 - a*v.2.2, m*v.2.1 - b*v.2.2, v.2.2)
theorem legNum (a b m : A) (v : A × A × A) :
    leg a b m (num a b m v) = (m*v.1,m*v.2.1,m*v.2.2) := by
  simp [leg,num]
theorem numLeg (a b m : A) (v : A × A × A) :
    num a b m (leg a b m v) = (m*v.1,m*v.2.1,m*v.2.2) := by
  simp [leg,num,mul_add,mul_left_comm]
theorem spanStep (u f : A) :
    u*(6*u) + (2*u^2*f-u^2)*6 = 12*u^2*f := by ring
end Span

theorem factorialChain {i r j : ℕ} (h : i ≤ r) (g : r ≤ j) :
    Nat.factorial i ∣ Nat.factorial r ∧ Nat.factorial r ∣ Nat.factorial j :=
  ⟨Nat.factorial_dvd_factorial h, Nat.factorial_dvd_factorial g⟩

end Komorebi.Forward
open Komorebi.Forward
#print axioms productTarget
#print axioms interchange
#print axioms evalNull
#print axioms reframe
#print axioms shearCocycle
#print axioms primeEntry
#print axioms cancelFrames
#print axioms mixedSquare
#print axioms splitLoop
#print axioms loopInFrame
#print axioms returning
#print axioms escaping
#print axioms unitRigidity
#print axioms offDiagonal
#print axioms oddEuler
#print axioms firstShear
#print axioms infinityY
#print axioms infinityXY
#print axioms stepXY
#print axioms windingCoeff
#print axioms legNum
#print axioms numLeg
#print axioms spanStep
#print axioms factorialChain
