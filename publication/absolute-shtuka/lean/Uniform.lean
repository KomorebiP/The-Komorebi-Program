import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/- Komorebi P. Algebraic steps for the uniform comparison in Supplement 155.
The Laurent convergence, valuation arguments, and path realization are in the text. -/
namespace Komorebi.Uniform

section Local
variable {K : Type*} [Field K]

theorem reflect (x : K) (hx : x ≠ 0) (h : 1 - x ≠ 0) :
    1 / (1 - x⁻¹) = -x / (1 - x) := by
  have ht : x - 1 ≠ 0 := by simpa using (neg_ne_zero.mpr h)
  rw [show 1 - x⁻¹ = (x - 1) / x by field_simp]
  field_simp
  ring

theorem firstDifference (x : K) (hx : 1-x ≠ 0) (hh : 1-x^3 ≠ 0)
    :
    1/(1-x^3) - 1/(1-x) = -x*(1+x)/(1-x^3) := by
  field_simp
  ring

theorem signSquare (x : K) (_h : x^2-1 ≠ 0) :
    1-x^4 = -(x^2-1)^2*((x^2+1)/(x^2-1)) := by
  field_simp
  ring

theorem unitShape (x : K) (h : x^2-1 ≠ 0) :
    (x^2+1)/(x^2-1) = 1+2/(x^2-1) := by
  field_simp
  ring

theorem gaussianShift (c : K) (h : (1+c)^2 = -1) :
    c^2 = -2*(1+c) := by
  linear_combination h

theorem inverseShift (c : K) (h : c^2 = -2*(1+c))
    (hc : c ≠ 0) (h2 : (2:K) ≠ 0) :
    c/2 = -1-1/c := by
  field_simp
  linear_combination h

theorem localExpansion (y c : K) (hy : y ≠ 0) (hp : y+2 ≠ 0)
    (hc : c^2 = -2*(1+c)) :
    1+2/(y*(y+2))-(1+c/y)^2 =
      4*(1-1/y)/y^2 + 2*c*(1-y)/y^2 + 8/(y^3*(y+2)) := by
  field_simp
  linear_combination -(y * (y+2)) * hc

theorem replaceShift (c y : K) (hc : c ≠ 0) (hy : y ≠ 0) :
    (1-1/y + (-1-1/c)*(1-y))/y^2 =
     (1+y)/(c*y^2) + 1/y + 1/y^3 - 2/(c*y^2) - 2/y^3 := by
  field_simp
  ring

theorem secondTerm (y : K) (hy : y ≠ 0) :
    (1+y)^3/y^4 - (1/y+1/y^3) =
      (1/y^4+1/y^2) + 2/y^3+2/y^2 := by
  field_simp
  ring
end Local

section Elementary
variable {R : Type*} [CommRing R]

theorem fourLifts (x i : R) (hi : i^2 = -1) :
    (1-x)*(1+x)*(1-i*x)*(1+i*x) = 1-x^4 := by
  linear_combination (x^4-x^2)*hi

theorem liftAS (s : R) : (1+2*s)^2 = 1+4*(s^2+s) := by ring

theorem liftPair (f g : R) :
    (1+4*f)*(1+4*g) = 1+4*(f+g)+16*f*g := by ring

theorem reverseWeight (a b : R) (h : a=b) :
    a+b=2*a := by rw [h];ring
end Elementary

theorem tailOrder (N j : ℕ) (hn : 8 ≤ N) (hj : 2 ≤ j) :
    2*(j+1) < N*(j-1) := by
  have h := Nat.mul_le_mul_right (j-1) hn
  omega

theorem correctionMargin (N : ℕ) (h : 8 ≤ N) :
    N+2 < 2*N-2 ∧ 2 < N/2 ∧ 4*N < 8*N-2*(N+2) := by omega

theorem weightBit (j r : ℕ) :
    (2*(j+r)+1).choose (4*r+1) % 2 = ((j+r)/2).choose r % 2 := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (p:=2) (n:=2*(j+r)+1) (k:=4*r+1)
  rw [show (2*(j+r)+1)%2 = 1 by omega, show (4*r+1)%2 = 1 by omega,
    show (2*(j+r)+1)/2 = j+r by omega, show (4*r+1)/2 = 2*r by omega,
    Nat.choose_self, one_mul] at h
  have h' := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (p:=2) (n:=j+r) (k:=2*r)
  rw [show 2*r%2 = 0 by omega, show 2*r/2 = r by omega, Nat.choose_zero_right,
    one_mul] at h'
  exact h.trans h'

def rowBit (j r : ℕ) : ℕ :=
  if (j+r)%2=1 then ((j+r-1)/2).choose r % 2 else 0

theorem weightEdge (j r : ℕ) :
    (2*(j+r)+1).choose (4*r+1) % 2 = rowBit j r + rowBit (j+1) r := by
  rw [weightBit]
  unfold rowBit
  by_cases h : (j+r)%2=1
  · rw [ite_eq_left h, ite_eq_right (show ¬ (j+1+r)%2 = 1 by omega),
      show (j+r-1)/2=(j+r)/2 by omega, add_zero]
  · rw [ite_eq_right h, ite_eq_left (show (j+1+r)%2 = 1 by omega),
      show (j+1+r-1)/2=(j+r)/2 by omega, zero_add]

theorem evenMode (j r : ℕ) :
    (2*j).choose (2*r+1) % 2 = 0 := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (p:=2) (n:=2*j) (k:=2*r+1)
  rw [show 2*j%2 = 0 by omega, show (2*r+1)%2 = 1 by omega,
    Nat.choose_eq_zero_of_lt (by decide : 0 < 1), zero_mul] at h
  exact h

theorem poleExponent (L r : ℕ) (h : 2*r+1 < L) :
    4*L + 2 = 2*(2*r+1)+4+4*(L-1-r) := by omega

theorem restoredOrder (k b : ℕ) (h : 3 ≤ b) :
    k*(b+2) < 2*(k*b)+1 := by nlinarith

theorem badBand (k : ℕ) (h : 2 ≤ k) :
    2*k+1 < k*(1+2) := by omega

theorem frobeniusPole (p : ℕ) (n : ℤ) (hp : 2 ≤ p) (hn : n < 0) :
    (p : ℤ) * n < n := by
  have : (2:ℤ) ≤ (p:ℤ) := by exact_mod_cast hp
  nlinarith

theorem reflectedCocycle {M : Type*} [AddCommGroup M] (E B T : M)
    (h : E + T = B + (-E)) : (E + E) + T = B := by
  calc
    _ = E + (E+T) := add_assoc _ _ _
    _ = E + (B + -E) := by rw [h]
    _ = B := by rw [← add_assoc,add_comm E B,add_assoc,add_neg_cancel,add_zero]


theorem reducedBudget (j m : ℕ) (hm : 1 ≤ m) (hj : m ≤ j) :
    2*m+3 < 2*(2*j+1) := by omega

theorem restoredGain (j m : ℤ) (hm : 1 ≤ m) (hj : m ≤ j) :
    1 ≤ 2*(2*j+1) - (2*m+3) := by omega

theorem overlapInvariance {M : Type*} [AddCommGroup M] (T : M →+ M) (x : M)
    (h : 0 + T x = x + 0) : T x = x := by simpa using h

theorem reducedTranslation {M : Type*} [AddCommGroup M] (T : M →+ M) (S A d : M) :
    (d + S - T S) - A + T A = d + (S-A) - T (S-A) := by
  rw [map_sub]
  simp only [sub_eq_add_neg, neg_add_rev, neg_neg]
  ac_rfl

theorem differenceFixed {M : Type*} [AddCommGroup M] (T : M →+ M) (x y z : M)
    (h : (T x - x) - (T y - y) = T z - z) :
    T (x-y-z) = x-y-z := by
  rw [map_sub,map_sub]
  apply sub_eq_zero.mp
  calc
    _ = ((T x - x) - (T y - y)) - (T z - z) := by
      abel
    _ = 0 := sub_eq_zero.mpr h

theorem shearComposition {R : Type*} [CommRing R] (A B D r s h : R) :
    A*((B-D)*r+h*(B*s)) + A*r*D = A*B*(r+h*s) := by ring

theorem discrepancyCancellation {R : Type*} [CommRing R] (a t b c : R)
    (h : b+c=0) (k : 2*t*a = -b) : b+2*t*a=0 ∧ c-2*t*a=0 := by
  rw [k, add_neg_cancel, sub_neg_eq_add, add_comm c b, h]
  exact ⟨rfl,rfl⟩


section Kernel
variable {G M : Type*} [Group G] [AddCommGroup M]
variable (J : G → M) (T : G → (M →+ M))
variable (coc : ∀ a b : G, J (a*b) = J a + T a (J b))
include coc

theorem kernelConjugate (a t : G)
    (ha : ∀ v, T (a*t*a⁻¹) v = v) :
    J (a*t*a⁻¹) = T a (J t) := by
  have h := coc (a*t*a⁻¹) a
  rw [mul_assoc (a*t), inv_mul_cancel, mul_one, ha, coc a t, add_comm (J a)] at h
  exact (add_right_cancel h).symm

theorem negativeSquare (s : G) (hs : ∀ v, T s v = -v) :
    J (s*s) = 0 := by
  rw [coc, hs, add_neg_cancel]

theorem kernelCommutator (s b : G) (hs : ∀ v, T s v = -v)
    (h : ∀ v, T (s*b*s⁻¹*b⁻¹) v = v) :
    J (s*b*s⁻¹*b⁻¹) = (J s - T b (J s)) - (J b + J b) := by
  have e := coc (s*b*s⁻¹*b⁻¹) (b*s)
  rw [mul_assoc (s*b*s⁻¹), ← mul_assoc b⁻¹, inv_mul_cancel, one_mul,
    mul_assoc (s*b), inv_mul_cancel, mul_one, coc s b, hs, h, coc b s] at e
  rw [eq_sub_iff_add_eq.mpr e.symm]
  abel
end Kernel

#print axioms reflect
#print axioms firstDifference
#print axioms signSquare
#print axioms unitShape
#print axioms gaussianShift
#print axioms inverseShift
#print axioms localExpansion
#print axioms replaceShift
#print axioms secondTerm
#print axioms fourLifts
#print axioms liftAS
#print axioms liftPair
#print axioms reverseWeight
#print axioms tailOrder
#print axioms correctionMargin
#print axioms weightBit
#print axioms weightEdge
#print axioms evenMode
#print axioms poleExponent
#print axioms restoredOrder
#print axioms badBand
#print axioms frobeniusPole
#print axioms reflectedCocycle
#print axioms reducedBudget
#print axioms restoredGain
#print axioms overlapInvariance
#print axioms reducedTranslation
#print axioms differenceFixed
#print axioms shearComposition
#print axioms discrepancyCancellation
#print axioms kernelConjugate
#print axioms negativeSquare
#print axioms kernelCommutator
end Komorebi.Uniform
