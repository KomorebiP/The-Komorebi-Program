import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/- Komorebi P. Supplement 154. Algebraic steps only. -/
namespace Komorebi.Mixed

section Trace
variable {K : Type*} [Field K]

theorem adjoint_double (s : K) :
    s^2-2*s-3 = (s-3)^2+4*(s-3) := by ring

theorem field_identity (z r : K) (hr : r^2 = z*(z+4)) :
    (z+2+r)*(z+2-r) = 4 := by
  linear_combination -hr

theorem differential (z : K) :
    (2*z+4)^2 * (z*(z+4)) = 4*((z*z+4*z)*(z*z+4*z+4)) := by ring

theorem square_pullback (q : K) (h : q ≠ 0) :
    q*(q+q⁻¹-2) = (q-1)^2 := by field_simp; ring

theorem scalar_quotient (q t b : K) (hq : q ≠ 0) (ht : t ≠ 0)
    (hb : t-1 = (q-1)*b) :
    t*(t+t⁻¹-2) = q*(q+q⁻¹-2)*b^2 := by
  rw [square_pullback t ht, square_pullback q hq, hb, mul_pow]

theorem local_coefficient (p a c d : K) (hp : p ≠ 0)
    (h : (p*a-p)*c = p*d) : (a-1)*c = d := by
  apply mul_left_cancel₀ hp
  calc
    p*((a-1)*c) = (p*a-p)*c := by ring
    _ = _ := h

theorem omitted_prime (l : K) (hl : l ≠ 0) :
    (l-l^2)*(1/l) = 1-l := by field_simp

theorem conjugate_quadratic (p b h : K) :
    b+p*h-h*p^2 = b+(p-p^2)*h := by ring

theorem exchange (X Y a b : K) (h : X+Y=1) (hx : X ≠ 0) (hy : Y ≠ 0) :
    Y*(a+b*X/(X-1)) + X*(b+a*Y/(Y-1)) = 0 := by
  have e : X-1 = -Y := by linear_combination h
  have f : Y-1 = -X := by linear_combination h
  rw [e,f]
  field_simp
  ring

theorem gauge_injectivity (m : K) (r a : ℕ)
    (hm : m ≠ 0) (hne : m^(a+r) ≠ 1) : (m^r)⁻¹ ≠ m^a := by
  intro he
  apply hne
  rw [pow_add, ← he, inv_mul_cancel₀ (pow_ne_zero r hm)]

end Trace

section Descent
variable {G : Type*} [Group G]

theorem column_change (C₁ C₂ J D : G) (h : C₁ = J*C₂) :
    C₁*D⁻¹ = J*(C₂*D⁻¹) := by rw [h, mul_assoc]

theorem constant_quotient (C₁ C₂ D₁ D₂ J : G)
    (a : C₁ = J*C₂) (b : D₁ = J*D₂) :
    C₁⁻¹*D₁ = C₂⁻¹*D₂ := by rw [a,b,mul_inv_rev, mul_assoc, inv_mul_cancel_left]

theorem triple_transport (Ca Cb Cc Jg Jf : G) :
    (Cc⁻¹*Jg*Cb)*(Cb⁻¹*Jf*Ca) = Cc⁻¹*(Jg*Jf)*Ca := by
  simp only [mul_assoc, mul_inv_cancel_left]

theorem choice_independent (Ca Cb Qa Qb J : G) :
    (Qb*Cb)⁻¹*(Qb*J*Qa⁻¹)*(Qa*Ca) = Cb⁻¹*J*Ca := by
  simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left]

theorem transport_translation (E C C' : G) (h : C' = E*C) :
    C'⁻¹*C = C⁻¹*E⁻¹*C := by rw [h, mul_inv_rev]

theorem normalize_torsor (E E' C C' U : G) (h : C'=U*C) (g : E'=U*E) :
    E'⁻¹*C'=E⁻¹*C := constant_quotient E' E C' C U g h

end Descent

section Projection
variable {A : Type*} [Monoid A]

theorem projected_cocycle (project : A → A) (J₁₂ J₂₃ J₁₃ : A)
    (lin : ∀ x, project (J₁₂*x) = J₁₂*project x) (h : J₁₂*J₂₃ = J₁₃) :
    project J₁₃ = J₁₂*project J₂₃ := by rw [← h, lin]

theorem coefficient_powers (U : ℕ → A) (e : U 0 = 1)
    (h : ∀ a b, U (a+b) = U a * U b) (n : ℕ) : U n = U 1 ^ n := by
  induction n with
  | zero => simp [e]
  | succ n ih => rw [h, ih, pow_succ]

end Projection

theorem invariant_frame (Q H L : ℝ) (hq : 0 ≤ Q) (hl : L = Real.sqrt Q * H) :
    L^2 = Q*H^2 := by rw [hl, mul_pow, Real.sq_sqrt hq]

theorem normalized_exponent (q t a : ℝ) (ha : a ≠ 0)
    (hq : q ≠ 1) (ht : t ≠ 1) (h : Real.log t = a * Real.log q) :
    (t-1)/(a*(q-1)) * (Real.log t/(t-1)) = Real.log q/(q-1) := by
  rw [h]
  have hn := sub_ne_zero.mpr hq
  have hm := sub_ne_zero.mpr ht
  field_simp

section Ghost
variable {K : Type*} [Field K]

theorem ghost_pair (A B s t x y : K)
    (e : A*s+B*t=0) (f : A*x+B*y=0) (d : s*y-x*t ≠ 0) :
    A=0 ∧ B=0 := by
  constructor
  · apply (mul_eq_zero.mp (show A*(s*y-x*t)=0 by linear_combination y*e-t*f)).resolve_right d
  · apply (mul_eq_zero.mp (show B*(s*y-x*t)=0 by linear_combination s*f-x*e)).resolve_right d

theorem dyadic_step (x : K) :
    (1+2*x)^2-1 = 4*(x+x^2) := by ring

theorem dyadic_residue (a b : K) (h : a+b=1) (c : (2:K)=0)
    (e : a^2+b^2=a*b) : a*b=1 := by
  calc
    a*b = (a+b)^2 - 2*a*b := by linear_combination -e
    _ = 1 := by rw [h,c]; ring

theorem mixed_third_control : (170 : ℤ) - 2 ≠ 9 * 18 ∧
    ((170 : ℤ) - 2) % 9 ≠ 0 := by decide

theorem six_cycle (x : K) (h : x^2-x+1=0) :
    x^3 = -1 ∧ x^6 = 1 := by
  have k : x^3 = -1 := by linear_combination (x+1)*h
  exact ⟨k, by rw [show (6:ℕ) = 3*2 from rfl, pow_mul, k]; ring⟩

end Ghost

theorem conjugate_square {A : Type*} [MonoidWithZero A] (X U V : A)
    (h : U*V=1) (e : X*X=0) : (V*X*U)*(V*X*U)=0 := by
  calc
    _ = V*(X*((U*V)*X))*U := by simp only [mul_assoc]
    _ = 0 := by rw [h,one_mul,e,mul_zero,zero_mul]

section Prefixes
variable {A : Type*} [Monoid A]

theorem semilinear_rows (S : A →* A) (U r a : A) :
    U*S (r*a) = (U*S r)*S a := by rw [map_mul, mul_assoc]

theorem row_composite (S₁ S₂ : A →* A) (U₁ U₂ r : A) :
    U₂*S₂ (U₁*S₁ r) = (U₂*S₂ U₁)*S₂ (S₁ r) := by rw [map_mul, mul_assoc]

theorem excluded_letter (S : A →* A) (U V Z b r : A)
    (inv : U*V=1) (h : S Z = V*(b*Z)*U) :
    U*S (Z*r) = b*Z*(U*S r) := by
  rw [map_mul, h]
  calc
    _ = (U*V)*(b*Z)*(U*S r) := by simp only [mul_assoc]
    _ = _ := by rw [inv, one_mul]

theorem numerator_both_sides (D H U V t : A) (i : U*V=1) (j : V*U=1)
    (a : D*H=t) (b : H*D=t) (cent : t*U=U*t) :
    (D*U)*(V*H)=t ∧ (V*H)*(D*U)=t := by
  constructor
  · rw [mul_assoc, ← mul_assoc U, i, one_mul, a]
  · rw [mul_assoc, ← mul_assoc H, b, cent, ← mul_assoc, j, one_mul]

end Prefixes

section Metric
variable {K : Type*} [Field K]

theorem reciprocal_ratio (Lw Lt : K) (hw : Lw ≠ 0) (ht : Lt ≠ 0) :
    Lw⁻¹ / Lt⁻¹ = Lt/Lw := by field_simp

theorem correction_square (w t h Lw Lt : K) (hw : Lw ≠ 0) (ht : t ≠ 0)
    (e : h^2*w*Lw^2 = t*Lt^2) : (Lt/Lw)^2 = h^2*w/t := by
  rw [div_pow]
  apply (div_eq_div_iff (pow_ne_zero 2 hw) ht).mpr
  rw [mul_comm (Lt^2), ← e]

theorem determinant_adjust (s L : K) (hl : L ≠ 0) (h : s^2 = L) :
    s^2 * L⁻¹ = 1 := by rw [h, mul_inv_cancel₀ hl]

theorem first_band_rigidity (a b c : K) (hb : b ≠ 0) (ha : a ≠ 1)
    (h : a*b*c=b*c) : c=0 := by
  have h0 : (a-1)*(b*c)=0 := by linear_combination h
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left
     (sub_ne_zero.mpr ha))).resolve_left hb

theorem reciprocal_four_letters :
    (1/24 : ℚ)^2 - 3/640 = -17/5760 := by norm_num

end Metric

#print axioms adjoint_double
#print axioms field_identity
#print axioms differential
#print axioms square_pullback
#print axioms scalar_quotient
#print axioms local_coefficient
#print axioms omitted_prime
#print axioms conjugate_quadratic
#print axioms exchange
#print axioms gauge_injectivity
#print axioms column_change
#print axioms constant_quotient
#print axioms triple_transport
#print axioms choice_independent
#print axioms transport_translation
#print axioms normalize_torsor
#print axioms projected_cocycle
#print axioms coefficient_powers
#print axioms invariant_frame
#print axioms normalized_exponent
#print axioms ghost_pair
#print axioms dyadic_step
#print axioms dyadic_residue
#print axioms mixed_third_control
#print axioms six_cycle
#print axioms conjugate_square
#print axioms semilinear_rows
#print axioms row_composite
#print axioms excluded_letter
#print axioms numerator_both_sides
#print axioms reciprocal_ratio
#print axioms correction_square
#print axioms determinant_adjust
#print axioms first_band_rigidity
#print axioms reciprocal_four_letters
end Komorebi.Mixed
