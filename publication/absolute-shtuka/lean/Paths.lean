import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/- Komorebi P. Supplement 155. Selected algebraic parts of the argument. -/
namespace Komorebi.Paths
section Algebra
variable {K : Type*} [Field K]

theorem trace_third (a z A B : K) :
    (1-a*z*A*B+a*(a*z*A^2)) + (1+a*z*A*B) = 2+a^2*z*A^2 := by ring

theorem scaled_lower (z A B : K) :
    (-z*A*B)^2 + (-z*B^2)*(z*A^2) = 0 := by ring

theorem scalar_unique (x y : K) (he : x^2 = y^2) (h : x+y ≠ 0) : x=y := by
  have e : (x-y)*(x+y)=0 := by linear_combination he
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right h)

theorem normalized_scalar (a z x y : K) (ha : a ≠ 0) (hz : z ≠ 0)
    (e : 2+a^2*z*x^2 = 2+y) : x^2 = y/(a^2*z) := by
  apply (eq_div_iff (mul_ne_zero (pow_ne_zero 2 ha) hz)).mpr
  linear_combination e

theorem normalized_row (x y c r a : K) (hc : c ≠ 0) :
    (c*(r*x+a*y))/c = r*x+a*y := by field_simp

theorem cocycle_row (x y r s a b : K) :
    s*x+b*(r*x+a*y) = (s+b*r)*x + (a*b)*y := by ring

theorem gamma_difference (n l : K) (hn : n ≠ 0)
    (h₁ : n-l ≠ 0) (h₂ : n+l ≠ 0) :
    1/(n-l)+1/(n+l)-2/n = 2*l^2/(n*(n-l)*(n+l)) := by
  field_simp
  ring

theorem gamma_recurrence (n s : K) :
    (n+s)^2 - n*(n+2*s) = s^2 := by ring

theorem trace_sign (a b : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (ht : a+a⁻¹=b+b⁻¹) : b=a ∨ b=a⁻¹ := by
  have h : (b-a)*(b-a⁻¹)=0 := by
    calc
      _ = b^2 - (a+a⁻¹)*b + a*a⁻¹ := by ring
      _ = 0 := by rw [ht, mul_inv_cancel₀ ha]; field_simp; ring
  simpa only [mul_eq_zero, sub_eq_zero] using h

theorem difference_cube (a b u v : K) :
    u + a^3*v - (v+b^3*u) = (1-b^3)*u+(a^3-1)*v := by ring

theorem Kummer_corner (j n : K) :
    j + (1+j*n)*(-j) = -n*j^2 := by ring

theorem fourth_root_lift (u y d : K) (h : 1+2*y=d) :
    4*(y^2+y-u) = d^2-(1+4*u) := by rw [← h]; ring

theorem signed_ratio (x y z : K) (h : (1+2*x)*(1+z)=1+2*y) :
    2*(y-x)=2*z*x+z := by linear_combination -h

theorem fifth_inverse (R S a b h c : K)
    (e : R + a^3*b=0) (f : S + a^5*h+a^3*c*b=0) :
    a^5*h = -S+c*R := by linear_combination f - c*e

theorem root_class (v r : K) (h : 1+v^2 = v*r) :
    2*r*(v+1)*(v+v^2)=2*(1+v^2)*(v+1)^2 := by
  rw [h]
  ring
end Algebra

section Binary
variable {K : Type*} [Field K] [CharP K 2]

omit [CharP K 2] in
theorem AS_inverse (x : K) (hu : x-1 ≠ 0) :
    (1/(x-1))^2 + 1/(x-1) = x/(x-1)^2 := by
  field_simp
  ring

theorem AS_reduction (t : K) :
    (t^3+t^2)^2+(t^3+t^2)+(t^5+t) = t^6+t^5+t^4+t^3+t^2+t := by
  have h : (2:K)=0 := CharP.cast_eq_zero K 2
  linear_combination t^5*h

omit [CharP K 2] in
theorem AS_fixed (x : K) (h : x^2=x) : x=0 ∨ x=1 := by
  have e : x*(x-1)=0 := by linear_combination h
  simpa only [mul_eq_zero, sub_eq_zero] using e

theorem inverse_orientation (x : K) (hx : x ≠ 0) (hu : x ≠ 1) :
    1/(x⁻¹-1)+1/(x-1)=1 := by
  have d : x⁻¹ ≠ 1 := by simpa using hu
  have g := sub_ne_zero.mpr hu
  have f := sub_ne_zero.mpr d
  have h : (2:K)=0 := CharP.cast_eq_zero K 2
  calc
    1/(x⁻¹-1)+1/(x-1) = -(1:K) := by field_simp; ring
    _ = 1 := by linear_combination -h

theorem paired_sum (x : K) : x+x=0 := by
  have h : (2:K)=0 := CharP.cast_eq_zero K 2
  linear_combination x*h

theorem square_error (x y : K) :
    (x+y)^2 = x^2+y^2 := by
  have h : (2:K)=0 := CharP.cast_eq_zero K 2
  linear_combination x*y*h

end Binary

theorem residue_square (n : ℤ) : n%2 = n^2%4 := by
  have e : n=2*(n/2)+n%2 := by omega
  rcases (show n%2=0 ∨ n%2=1 by omega) with h|h
  · have a : n^2 = 4*((n/2)^2) := by
      have k : n = 2*(n/2) := by omega
      conv => lhs; rw [k]
      ring
    rw [a,h]; omega
  · have a : n^2 = 4*((n/2)^2+n/2)+1 := by
      have k : n = 2*(n/2)+1 := by omega
      conv => lhs; rw [k]
      ring
    rw [a,h]; omega

theorem mod_four_obstruction (r s : ℤ) (h : r%2=1) :
    ((1-(-1)^3)*r+(5^3-1)*s)%4=2 := by norm_num; omega


theorem mass_second : (-7*(3/5 : ℚ)+1)/2 = -8/5 := by norm_num

theorem coefficient_5 (x : ℤ) :
    (1-(2+5^2)*1+4*x)%4=2 := by omega

theorem inverse_order_test (r a b c : ℤ) (hr : r%2=1)
    (ha : a%4=r%4) (hb : (r+5^3*b)%4=0)
    (hc : (a+5^5*c+2*5^3*b)%4=0) : (c-b)%4=2 := by
  have eq : (5:ℤ)^3*b=b+4*(31*b) := by ring
  have eq' : (5:ℤ)^5*c=c+4*(781*c) := by ring
  rw [eq, ← add_assoc, Int.add_mul_emod_self_left] at hb
  rw [eq', show (2:ℤ)*5^3*b=2*b+4*(62*b) by ring,
    show a+(c+4*(781*c))+(2*b+4*(62*b))=a+c+2*b+4*(781*c+62*b) by ring,
    Int.add_mul_emod_self_left] at hc
  omega

theorem even_kernel (x : ℤ) (hx : x%2=0) : (-x)%4=x%4 := by omega

theorem opposite_phases (m n : ℤ) (h : m=20+16) (k : n=20) :
    (m-n)%32=16 := by omega

theorem lift_scaled {K : Type*} [Field K] (x u : K) (hu : u ≠ 0)
    (h : x^2+x=1/u^5+1/u) :
    (u^3*x)^2+u^3*(u^3*x)=u+u^5 := by
  calc
    _ = u^6*(x^2+x) := by ring
    _ = _ := by rw [h]; field_simp

theorem paired_coefficient {K : Type*} [Field K] (a z : K)
    (ha : z ≠ 0) (hb : z ≠ 1) :
    a/(z-1)+(-a)/(z⁻¹-1) = a*(1+2/(z-1)) := by
  have f : z⁻¹ ≠ 1 := by simpa using hb
  have g := sub_ne_zero.mpr f
  have h := sub_ne_zero.mpr hb
  field_simp
  ring


theorem distribution_factor {K : Type*} [Field K] (t z : K)
    (ht : t ≠ 0) (hh : t+4 ≠ 0) :
    (1-(z^2+4*z)/(t*(t+4)))*(1+4/t) = (1-z/t)*(1+(4+z)/t) := by
  field_simp
  ring

theorem distribution_cancel {K : Type*} [Field K] (w a b c d : K) (hw : w ≠ 0)
    (h : (1+w*(2+w)*a)*(1+w*d) = (1+w*b)*(1+w*c)) :
    (2+w)*a*(1+w*d)+d = b+c+w*b*c := by
  apply mul_left_cancel₀ hw
  linear_combination h

theorem distribution_mod_eight (x y z m : ℤ)
    (h : (2*x)%8=(2*y-4*(2*m+1)*z)%8) : y%4=(x+2*z)%4 := by
  rw [show 2*y-4*(2*m+1)*z = (2*y-4*z)+8*(-m*z) by ring,
      Int.add_mul_emod_self_left] at h
  omega

theorem quotient_shift {K : Type*} [Field K] (x y : K)
    (h : x ≠ 0) (hx : x+1 ≠ 0) (hx5 : x^5+1 ≠ 0) (hy : y ≠ 0) :
    ((x^3/y+y/x^2)/(x+1))/((x^3+1/x^2)/(x+1)) =
       (x^5/y+y)/(x^5+1) := by
  have hn : x^3+1/x^2 ≠ 0 := by
    intro he
    apply hx5
    field_simp at he
    simpa using he
  field_simp

theorem odd_part_propagation {T : Type*} (c : ℕ → T) (a : T) (M : ℕ)
    (dup : ∀ i, c (2*i) = c i)
    (odd : ∀ i, i%2=1 → i ≤ M → c i=a)
    (j : ℕ) (hj : 0<j) (hb : j ≤ M+1) (hm : M%2=1) : c j=a := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases ho : j%2=1
    · exact odd j ho (by omega)
    · have d : j=2*(j/2) := by omega
      calc
        c j = c (2*(j/2)) := congrArg c d
        _ = c (j/2) := dup _
        _ = a := ih (j/2) (by omega) (by omega) (by omega)

#print axioms trace_third
#print axioms scaled_lower
#print axioms scalar_unique
#print axioms normalized_scalar
#print axioms normalized_row
#print axioms cocycle_row
#print axioms gamma_difference
#print axioms gamma_recurrence
#print axioms trace_sign
#print axioms difference_cube
#print axioms Kummer_corner
#print axioms fourth_root_lift
#print axioms signed_ratio
#print axioms fifth_inverse
#print axioms root_class
#print axioms AS_inverse
#print axioms AS_reduction
#print axioms AS_fixed
#print axioms inverse_orientation
#print axioms paired_sum
#print axioms square_error
#print axioms residue_square
#print axioms mod_four_obstruction
#print axioms mass_second
#print axioms coefficient_5
#print axioms inverse_order_test
#print axioms even_kernel
#print axioms opposite_phases
#print axioms lift_scaled
#print axioms paired_coefficient
#print axioms distribution_factor
#print axioms distribution_cancel
#print axioms distribution_mod_eight
#print axioms quotient_shift
#print axioms odd_part_propagation
end Komorebi.Paths
