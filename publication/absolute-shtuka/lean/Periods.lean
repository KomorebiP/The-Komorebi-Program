import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecificLimits.Basic

/- Komorebi P.  Bounded comparison and endpoint residues, Part 9.
   The trace identities and topology are explicit inputs where needed. -/
namespace Komorebi.Periods
open Filter Topology

section Ring
variable {R : Type*} [CommRing R]

def obstruction (b x y : R) := x + (b-1)*y

theorem evaluation_change (b x y f : R) :
    obstruction b (x - (b-1)*f) (y+f) = obstruction b x y := by
  unfold obstruction
  ring

theorem evaluation_split (b x y : R) :
    (∃ f : R, x = (b-1)*f ∧ y = -f) ↔ obstruction b x y = 0 := by
  constructor
  · rintro ⟨f,rfl,rfl⟩
    unfold obstruction
    ring
  · intro h
    refine ⟨-y, ?_, (neg_neg y).symm⟩
    rw [mul_neg]
    exact eq_neg_of_add_eq_zero_left h

theorem pure_target_impossible (b x y : R) (H : obstruction b x y ≠ 0) :
    ¬ ∃ f : R, x = (b-1)*f ∧ y = -f :=
  fun h => H ((evaluation_split b x y).mp h)

theorem weighted_compose (b c x y z : R) :
    c * (b*x + y) + z = c*b*x + (c*y + z) := by ring

theorem change_compose (b c x y f g h : R) :
    c*(x - (b*f-g)) + (y - (c*g-h)) =
      (c*x+y) - ((c*b)*f-h) := by ring

theorem unit_constants (u v x y : R) (h : v*x+y = u*y+x) :
    (v-1)*x = (u-1)*y := by
  calc
    _ = (v*x+y)-x-y := by ring
    _ = _ := by rw [h]; ring

theorem kernel_numerator (a b : R) (hab : a*b=1) :
    (a+b-2)*(a-1)=a^2-3*a+3-b := by
  calc
    _ = a^2-3*a+3-b+(a*b-1) := by ring
    _ = _ := by rw [hab]; ring

theorem reciprocal_quadratic (x y : R) (h : x*y=1) :
    x^2*(y^2-y+1) = x^2-x+1 := by
  calc
    _ = (x*y)^2-x*(x*y)+x^2 := by ring
    _ = _ := by rw [h]; ring

theorem orbit_jets (actual shifted estimate : R) :
    (estimate - (shifted - actual)) - actual = estimate - shifted := by ring

theorem weighted_real_square (a b x y z t : R) :
    (x-a*y)+a*(y-b*t)=(x-b*z)+b*(z-a*t) := by ring

end Ring

section Field
variable {K : Type*} [Field K]

theorem root_constancy (p a b c : K) (hp : p ≠ 1)
    (h : (p - 1)*c = 0) (hξ : a-b = -c) : a = b := by
  have h0 := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hp)
  exact sub_eq_zero.mp (by rw [hξ,h0,neg_zero])

theorem jet_rigidity (e x : K) (he : e ≠ 1) (h : x-e*x=0) : x=0 := by
  have z : (1-e)*x=0 := by rw [sub_mul,one_mul,h]
  exact (mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr (Ne.symm he))

theorem normalize_one_weight (b x y scale : K) (hs : scale ≠ 0) :
    ∃! c : K, obstruction b (x - c*scale) y = 0 := by
  refine ⟨(x+(b-1)*y)/scale, ?_, ?_⟩
  · dsimp only [obstruction]
    rw [div_mul_cancel₀ _ hs]
    ring
  · intro c hc
    apply (eq_div_iff hs).2
    unfold obstruction at hc
    linear_combination -hc

theorem coefficient_from_trace (p n m sign V c lam : K)
    (hp : 1-p ≠ 0) (hn : n-1 ≠ 0)
    (h : lam * ((n-1)/(1-p)) =
      -c * ((sign*(n-1)/m)*V) / (1-p)) :
    lam = -c*(sign/m)*V := by
  apply mul_right_cancel₀ (div_ne_zero hn hp)
  rw [h]
  ring

theorem average_nonzero (p V : K) (h : p*V ≠ 0) : V ≠ 0 := by
  intro e
  apply h
  rw [e,mul_zero]

theorem cubic_obstruction (p V : K) (hp : p ≠ 0) (hV : V ≠ 0) :
    -(p^3)*V ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hp)) hV

theorem initial_unit_factor (z a b c : K) (hz : z ≠ 0) (ha : a ≠ 0)
    (hb : b ≠ 0) (hc : c ≠ 0) :
    (c*z/a)/(a/(z*b))*(a/(c*z)) = z*b/a := by
  field_simp

theorem two_pole_pair (a b c : K) (hc : c ≠ 0) :
    a/c - b/c = (a-b)/c := by
  field_simp

end Field

section Trace
variable {K : Type*} [CommRing K]

def diff (F : ℕ → K) : ℕ → K
  | 0 => F 0
  | n+1 => F (n+1) - F n

def raysum (F : ℕ → K) (n : ℕ) := ∑ j ∈ Finset.range (n+1), F j

theorem trace_telescope (F : ℕ → K) (n : ℕ) :
    raysum (diff F) n = F n := by
  unfold raysum
  induction n with
  | zero => simp [diff]
  | succ n ih => rw [Finset.sum_range_succ,ih,diff]; ring

theorem geometric_trace (p a : K) (n : ℕ) :
    (1-p)*raysum (fun j => p^j * a) n = (1-p^(n+1))*a := by
  unfold raysum
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,mul_add,ih,pow_succ p (n+1)]
    ring

theorem trace_coboundary (F G : ℕ → K) (n : ℕ) :
    raysum (fun i => G i + diff F i) n = raysum G n + F n := by
  unfold raysum
  rw [Finset.sum_add_distrib]
  exact congrArg (fun x => (∑ j ∈ Finset.range (n+1), G j) + x) (trace_telescope F n)

theorem trace_difference [TopologicalSpace K] [IsTopologicalRing K]
    (F G : ℕ → K) (a : K) (hf : Tendsto F atTop (𝓝 a))
    (hg : Tendsto G atTop (𝓝 a)) :
    Tendsto (fun n => raysum (diff F) n - raysum (diff G) n) atTop (𝓝 0) := by
  simpa only [trace_telescope,sub_self] using hf.sub hg

end Trace

section Obstruction
variable {K : Type*} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [T2Space K]

theorem geometric_coboundary_zero (F G : ℕ → K) (a p c : K)
    (hf : Tendsto F atTop (𝓝 a)) (hg : Tendsto G atTop (𝓝 a))
    (hp : Tendsto (fun n : ℕ => p^(n+1)) atTop (𝓝 0))
    (h : ∀ j, diff F j - diff G j = p^j * c) : c = 0 := by
  have z : ∀ n, (1-p)*(F n-G n) = (1-p^(n+1))*c := by
    intro n
    rw [← geometric_trace p c n]
    congr 1
    rw [← trace_telescope F n, ← trace_telescope G n]
    unfold raysum
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j _ => h j)
  have left : Tendsto (fun n => (1-p)*(F n-G n)) atTop (𝓝 0) := by
    simpa only [sub_self,mul_zero] using (hf.sub hg).const_mul (1-p)
  have right : Tendsto (fun n : ℕ => (1-p^(n+1))*c) atTop (𝓝 c) := by
    have one : Tendsto (fun _ : ℕ => (1 : K)) atTop (𝓝 1) := tendsto_const_nhds
    simpa only [sub_zero,one_mul] using (one.sub hp).mul_const c
  rw [funext z] at left
  exact tendsto_nhds_unique right left

theorem profile_unique (F G : ℕ → K) (a p c d : K)
    (hf : Tendsto F atTop (𝓝 a)) (hg : Tendsto G atTop (𝓝 a))
    (hp : Tendsto (fun n : ℕ => p^(n+1)) atTop (𝓝 0))
    (h : ∀ j, p^j*c + diff F j = p^j*d + diff G j) : c = d := by
  apply Eq.symm
  apply sub_eq_zero.mp
  apply geometric_coboundary_zero F G a p (d-c) hf hg hp
  intro j
  linear_combination h j

end Obstruction

section Recursion
variable {A : Type*} [Ring A]

theorem operator_telescope (X : A) (n : ℕ) :
    (1-X) * (∑ i ∈ Finset.range n, X^i) = 1-X^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,mul_add,ih,sub_mul,one_mul,← pow_succ']
    abel

theorem operator_complement (X : A) (n : ℕ) (h : X^n=0) :
    (1-X) * (∑ i ∈ Finset.range n, X^i) = 1 ∧
    (∑ i ∈ Finset.range n, X^i) * (1-X) = 1 := by
  constructor
  · rw [operator_telescope,h,sub_zero]
  · have comm : Commute (1-X) (∑ i ∈ Finset.range n, X^i) := by
      apply Commute.sum_right
      intro i _
      exact ((Commute.one_left X).sub_left (Commute.refl X)).pow_right i
    rw [← comm.eq,operator_telescope,h,sub_zero]

theorem operator_unique (X : A) (n : ℕ) (h : X^n=0) (b : A) :
    ∃! x : A, (1-X)*x=b := by
  obtain ⟨e,f⟩ := operator_complement X n h
  refine ⟨(∑ i ∈ Finset.range n, X^i)*b, ?_, ?_⟩
  · dsimp only
    rw [← mul_assoc,e,one_mul]
  · intro y hy
    change (1-X)*y=b at hy
    rw [← hy,← mul_assoc,f,one_mul]

end Recursion

#print axioms evaluation_change
#print axioms evaluation_split
#print axioms pure_target_impossible
#print axioms weighted_compose
#print axioms change_compose
#print axioms unit_constants
#print axioms kernel_numerator
#print axioms reciprocal_quadratic
#print axioms orbit_jets
#print axioms weighted_real_square
#print axioms root_constancy
#print axioms jet_rigidity
#print axioms normalize_one_weight
#print axioms coefficient_from_trace
#print axioms average_nonzero
#print axioms cubic_obstruction
#print axioms initial_unit_factor
#print axioms two_pole_pair
#print axioms trace_telescope
#print axioms geometric_trace
#print axioms trace_coboundary
#print axioms trace_difference
#print axioms geometric_coboundary_zero
#print axioms profile_unique
#print axioms operator_telescope
#print axioms operator_complement
#print axioms operator_unique
end Komorebi.Periods
