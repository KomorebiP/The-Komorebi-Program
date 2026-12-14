import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/- Komorebi P. Supplement 153. Algebraic implications for the spectral
   coordinate, row equation, two realizations and mixed transports. -/
namespace Komorebi.Binomial

section Spectral
variable {K : Type*} [Field K]
def delta (x : K) := x + x⁻¹ - 2

theorem centered_second (q : K) (hq : q ≠ 0) :
    (1+q+q^2)/q-3 = delta q := by
  unfold delta
  field_simp
  ring

theorem root_eq (x : K) (hx : x ≠ 0) :
    x^2-(delta x+2)*x+1=0 := by
  unfold delta
  field_simp
  ring

theorem eigenpair (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) :
    delta x = delta y ↔ x = y ∨ x*y=1 := by
  have aux : (delta x-delta y)*(x*y) = (x-y)*(x*y-1) := by
    unfold delta
    field_simp
    ring
  rw [← sub_eq_zero, ← mul_eq_zero_iff_right (mul_ne_zero hx hy), aux]
  simp only [mul_eq_zero,sub_eq_zero]

theorem node_factor (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≠ 1) :
    1 - delta y / delta x = (1-x*y)*(1-x/y)/(1-x)^2 := by
  have hd : delta x = (x-1)^2/x := by
    unfold delta
    field_simp
    ring
  rw [hd]
  unfold delta
  have h' := sub_ne_zero.mpr h
  have h'' := sub_ne_zero.mpr (Ne.symm h)
  field_simp
  ring

theorem square_pullback (q y a : K) (hq : q ≠ 0) (hy : y ≠ 0)
    (ha : y-1 = (q-1)*a) : delta y = (q/y)*a^2*delta q := by
  have h : delta y = (y-1)^2/y := by
    unfold delta
    field_simp
    ring
  rw [h,ha]
  unfold delta
  field_simp
  ring

theorem return_product (A U : ℕ → K) (h : ∀ i, A (i+1)=U i*A i)
    (h0 : A 0 = 1) (n : ℕ) : A n = ∏ j ∈ Finset.range n, U j := by
  induction n with
  | zero => simpa using h0
  | succ n ih => rw [h n,Finset.prod_range_succ,ih,mul_comm]

theorem prime_quotient (a b c d : K) (hb : b ≠ 0)
    (h : a=b*c) (hd : d ≠ 0) : (-a*d)/(-b*d)=c := by
  rw [h]
  field_simp

end Spectral

section Ring
variable {R : Type*} [CommRing R]

theorem row_difference (a b c z f : R) (h : c+b-2*a=z*f*a) :
    c=(1+z*f)*a+(a-b) ∧ c-a=z*f*a+(a-b) := by
  constructor <;> linear_combination h

theorem scalar_return (X z u e : R) (h : (1-X)*e = -X*z*u) :
    (X-1)*e = z*X*u := by
  linear_combination -h

theorem mixed_translation (a b v x y z : R) (h : a=b*v*z) :
    x+a*y = x+b*v*(z*y) := by rw [h,mul_assoc]

theorem reflection_forced (a b b' e : R) [IsDomain R] (ha : 2-a ≠ 0)
    (h : (2-a)*b=e) (h' : (2-a)*b'=e) : b=b' :=
  mul_left_cancel₀ ha (h.trans h'.symm)

theorem complementary_even (a b s z : R) [IsDomain R] (ha : 2-a ≠ 0)
    (hb : b=(a-2)*z) (hs : (2-a)*s=2*b) :
    b+s=(a-4)*z := by
  apply mul_left_cancel₀ ha
  rw [mul_add,hs,hb]
  ring

end Ring

section Mixed
variable {R : Type*} [Ring R]

theorem tangent_powers (t a b : R) (h : t*a=b*t) (n : ℕ) :
    t*a^n = b^n*t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, h, ← mul_assoc, ← pow_succ]

theorem tangent_polynomial (t a b : R) (h : t*a=b*t)
    (c : ℕ → R) (hc : ∀ i, t*c i=c i*t) (n : ℕ) :
    t*(∑ i ∈ Finset.range n, c i*a^i) =
    (∑ i ∈ Finset.range n, c i*b^i)*t := by
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc,hc i,mul_assoc,tangent_powers t a b h i,mul_assoc]

theorem tangent_products (t a b u v : R) (h : t*a=b*t) (k : t*u=v*t) :
    t*(a*u)=(b*v)*t := by
  rw [← mul_assoc,h,mul_assoc,k,← mul_assoc]

theorem invisible_slot (a : R) (d p j : ℕ) (h : a^(d+1)=0) (hj : d < p^j) :
    a^(p^j)=0 := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show d+1 ≤ p^j from hj)
  rw [hk,pow_add,h,zero_mul]

end Mixed

#print axioms centered_second
#print axioms root_eq
#print axioms eigenpair
#print axioms node_factor
#print axioms square_pullback
#print axioms return_product
#print axioms prime_quotient
#print axioms row_difference
#print axioms scalar_return
#print axioms mixed_translation
#print axioms reflection_forced
#print axioms complementary_even
#print axioms tangent_powers
#print axioms tangent_polynomial
#print axioms tangent_products
#print axioms invisible_slot
end Komorebi.Binomial
