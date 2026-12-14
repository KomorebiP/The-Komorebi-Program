import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/- Komorebi P. Algebra for the five-point row and the finite-precision tests.
The geometric pentagon, path specialization and period comparisons are inputs
to the manuscript. Here we isolate the algebraic implications. -/
namespace Komorebi.Kernel

section Scalar
variable {K : Type*} [Field K]

theorem leftFactor (t : K) (ht : t ≠ 0) (h1 : t ≠ 1) :
    -((t-1)*(1-t⁻¹))/(t⁻¹-1) = t-1 := by
  have h : t⁻¹ - 1 ≠ 0 := by
    intro e
    have hh := sub_eq_zero.mp e
    have h2 : t * t⁻¹ = t * 1 := congrArg (fun x => t * x) hh
    rw [mul_inv_cancel₀ ht, mul_one] at h2
    exact h1 h2.symm
  apply (div_eq_iff h).mpr
  ring

theorem rightFactor (t : K) (h1 : t ≠ 1) : (t-1)^2/(t-1) = t-1 := by
  apply (div_eq_iff (sub_ne_zero.mpr h1)).mpr
  ring

theorem ratioProduct (a b c d r : K) (h : a*d-b*c = 1)
    (ha : a ≠ 0) (hr : a+c*r ≠ 0) :
    (b+d*r)/(a+c*r) = b/a + r/(a*(a+c*r)) := by
  apply (div_eq_iff hr).mpr
  have hx : r / (a*(a+c*r)) = r / a / (a+c*r) := (div_div r a _).symm
  rw [add_mul, hx, div_mul_cancel₀ _ hr]
  field_simp
  linear_combination r * h

theorem ratioOffset (a b c d r : K) (h : a*d-b*c = 1)
    (ha : a ≠ 0) (_hr : d-c*r ≠ 0) :
    (a*r-b)/(d-c*r) = a^2*(r-b/a)/(1-a*c*(r-b/a)) := by
  have e : 1-a*c*(r-b/a) = a*(d-c*r) := by
    field_simp
    linear_combination -h
  rw [e]
  field_simp

theorem poleCancel (u v : K) (hu : u ≠ 1) (hv : v ≠ 1) :
    ((u-v)/(1-u))/(1-v) = 1/(1-u)-1/(1-v) := by
  have a := sub_ne_zero.mpr (Ne.symm hu)
  have b := sub_ne_zero.mpr (Ne.symm hv)
  field_simp
  ring

end Scalar

section General
variable {R : Type*} [CommRing R]

theorem pentagonRow [IsDomain R] (d w r k l : R) (hd : d ≠ 0)
    (he : (1+w, -(1+w)*d*r, -w) = ((1:R), d*(k+l), (0:R))) :
    w = 0 ∧ r = -k-l := by
  have h := congrArg (fun v : R × R × R => v.2.2) he
  change -w = 0 at h
  have hw := neg_eq_zero.mp h
  refine ⟨hw, ?_⟩
  have e := congrArg (fun v : R × R × R => v.2.1) he
  change -(1+w)*d*r = d*(k+l) at e
  rw [hw] at e
  apply mul_left_cancel₀ hd
  linear_combination -e

theorem commutatorTerms (a b : R) :
    a*b*(a-b)-b*a*(b-a) = 2*a*b*(a-b) := by ring

theorem commonWeight (a : R) : a^2*(a^2-1) = a^4-a^2 := by ring

theorem pairEval (a b c d e f : R) (h : e^2+e=f) :
    (a+b*e)*(c+d*e) = a*c+b*d*f+(a*d+b*c-b*d)*e := by
  linear_combination b*d*h

theorem conjugate (e f : R) (h : e^2+e=f) :
    (-1-e)^2 + (-1-e) = f := by
  linear_combination h

theorem quadraticCert (e f : R) (h : e^2+e=f) :
    (1+2*e)^2 = 1+4*f := by
  linear_combination 4*h

theorem signMargin (i D E a : R) :
    -i*D-E*(1+2*a) = -(i*D-E*(1+2*a))-2*E*(1+2*a) := by ring

theorem twoDigitError (u v : R) :
    (1+2*u)^2-(1+4*v) = 4*(u^2+u-v) := by ring

theorem oppositeDefect (a b r : R) :
    (1+2*a)*((1+2*a)+2*b*(2*r))-1 =
    4*(a+a^2+b*r+2*a*b*r) := by ring

theorem unitAdjust (j s r : R) :
    2*(j-(1-r)*s) = -( (1-r)*(2*s)-2*j ) := by ring

end General
#print axioms leftFactor
#print axioms rightFactor
#print axioms ratioProduct
#print axioms ratioOffset
#print axioms poleCancel
#print axioms pentagonRow
#print axioms commutatorTerms
#print axioms commonWeight
#print axioms pairEval
#print axioms conjugate
#print axioms quadraticCert
#print axioms signMargin
#print axioms twoDigitError
#print axioms oppositeDefect
#print axioms unitAdjust
end Komorebi.Kernel
