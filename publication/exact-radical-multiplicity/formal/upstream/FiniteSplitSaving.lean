import FiniteSplitCutoffNumerics
import RadicalMultiplicity.SplitHeights

/-! The saving for the actual scaled split-marked points. -/

namespace RadicalMultiplicity

open scoped BigOperators

set_option autoImplicit false

namespace SplitPoint

variable {r d w M : ℕ} {B : SplitMarking d M} [NeZero r] [NeZero d]

noncomputable def scaleError (_x : Fin r → SplitPoint B) (q : Fin r → ℕ) : ℝ :=
  (r:ℝ)*(d+2)*Real.log (2*(M:ℝ)) +
    (r:ℝ)*(d:ℝ)^2*Real.log (2*(M:ℝ)^2) + 2*∑ i, Real.log (q i)

theorem split_contactBudget_pos (hw : 1 ≤ w) : 0 < splitContactBudget r d w := by
  unfold splitContactBudget
  positivity

theorem split_scaled_saving {A : ℕ}
    (hd : 3 ≤ d) (hw : 16 ≤ w) (hM : 1 ≤ M) (hA : splitMarginDenominator d w ≤ A)
    (x : Fin r → SplitPoint B) (q : Fin r → ℕ) (hq : ∀ i, 0 < q i)
    (hH : 0 < jointHeight x) (herr : scaleError x q ≤ jointHeight x/(1000*(w:ℝ)))
    (failure : logRadical x < ((d:ℝ)-2-1/(w:ℝ))*jointHeight x) :
    let E := splitContactBudget r d w
    let ε : ℝ := 1/splitMarginDenominator d w
    let hE : 0 < E := split_contactBudget_pos (by omega : 1 ≤ w)
    let g := contactDivisor hE x
    let b (j : SplitContactPattern r d E) := contactOrder A ε (∑ i, (j.val i).2.val)
    let W := ∏ j, (g j)^(b j)
    let D₀ := Real.log (W:ℝ)/jointHeight x
    let Wx := scaledHeight hM x (fun i => (x i).minimal) q
    Wx ≤ 3*jointHeight x ∧ contactMass x ≤ (d+1:ℝ)*jointHeight x ∧
    A ≤ D₀ ∧ D₀ ≤ (d+1:ℝ)*A ∧
    (1+ε)*A*(Wx/jointHeight x)+A/(2*(w:ℝ)) ≤ D₀ := by
  intro E ε hE g b W D₀ Wx
  let H := jointHeight x
  let V := minimumHeight x
  let L := Real.log (2*(M:ℝ))
  let L' := Real.log (2*(M:ℝ)^2)
  let Q := 2*∑ i, Real.log (q i)
  let mass := contactMass x
  let u := H/(1000*(w:ℝ))
  have hw' : (1:ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w by omega)
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hM' : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hL : 0 ≤ L := Real.log_nonneg (by linarith only [hM'])
  have hL' : 0 ≤ L' := Real.log_nonneg (by nlinarith only [one_le_pow₀ hM' (n := 2)])
  have hQ : 0 ≤ Q := mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun i _ => Real.log_nonneg (Nat.one_le_cast.mpr (hq i)))
  have hrL : 0 ≤ (r:ℝ)*L := by positivity
  have hU : (r:ℝ)*(d+2)*L+(r:ℝ)*(d:ℝ)^2*L'+Q ≤ u := herr
  have h1 : (r:ℝ)*L ≤ u := by
    nlinarith only [hU,hQ,hrL,mul_nonneg (show (0:ℝ) ≤ (r:ℝ)*(d:ℝ)^2 by positivity) hL',
      mul_nonneg hrL (show (0:ℝ) ≤ d by positivity)]
  have h2 : (r:ℝ)*d*L ≤ u := by
    nlinarith only [hU,hQ,hrL,mul_nonneg (show (0:ℝ) ≤ (r:ℝ)*(d:ℝ)^2 by positivity) hL']
  have h3 : 2*(r:ℝ)*L+Q ≤ u := by
    nlinarith only [hU,mul_nonneg (show (0:ℝ) ≤ (r:ℝ)*(d:ℝ)^2 by positivity) hL',
      mul_nonneg hrL (show (0:ℝ) ≤ d by positivity)]
  have hou : u ≤ H := (div_le_iff₀ (by positivity)).mpr
    (le_mul_of_one_le_right hH.le (by linarith only [hw']))
  obtain ⟨hm₁,hm₂⟩ := contactMass_bounds x hM
  obtain ⟨hW₁,hW₂,hV⟩ := scaledHeight_bounds hM x q hq
  change H-(r:ℝ)*L ≤ Wx at hW₁
  change Wx ≤ H+V+(r:ℝ)*L+Q at hW₂
  change V ≤ H+(r:ℝ)*L at hV
  change ((d:ℝ)-1)*H+V-r*((d:ℝ)-1)*L-r*(d:ℝ)^2*L' ≤ mass at hm₁
  change mass ≤ d*H+r*d*L at hm₂
  have hwx : H-u ≤ Wx := by linarith only [hW₁,h1]
  have hwx' : Wx ≤ 3*H := by linarith only [hW₂,hV,h3,hou]
  have hmass : mass ≤ (d+1:ℝ)*H := by linarith only [hm₂,h2,hou]
  have hmain : H/w-u ≤ mass-logRadical x-Wx := by
    have hf : logRadical x < (d:ℝ)*H-2*H-H/w :=
      failure.trans_eq (by ring)
    nlinarith only [hW₂,hm₁,hU,hf,hrL]
  let k (j : SplitContactPattern r d E) := ∑ i, (j.val i).2.val
  obtain ⟨hmass₀,hround⟩ := contactDivisor_mass hE x
  have hε : 0 ≤ ε := by dsimp only [ε]; positivity
  have hA₀ : 0 < A := by
    have ha : 0 < splitMarginDenominator d w := by unfold splitMarginDenominator; positivity
    omega
  obtain ⟨hfloor,hlogW⟩ := contactOrder_log_budget g k (contactDivisor_pos hE x) hA₀ hε hmass₀
  have hεE : ((r:ℝ)+1)/(E:ℝ) = ε := by
    dsimp only [E,ε,splitContactBudget,splitMarginDenominator]
    push_cast
    have : (0:ℝ) < w := by linarith only [hw']
    field_simp
  have hround' : mass-logRadical x-ε*mass ≤ ∑ j, ((k j:ℝ)-1)*Real.log (g j) := by
    rw [← hεE,div_mul_eq_mul_div]
    exact hround
  have hfloor' : mass-logRadical x-ε*mass-(ε+1/(A:ℝ))*mass ≤ Real.log (W:ℝ)/A :=
    (sub_le_sub_right hround' _).trans hfloor
  have hAr : 1000*(w:ℝ)*((d:ℝ)+1) ≤ A := by exact_mod_cast hA
  have hε' : ε = 1/(1000*(w:ℝ)*((d:ℝ)+1)) := by simp [ε,splitMarginDenominator]
  have saving := split_contact_saving hd' hw' hH hAr hwx hwx' (contactMass_nonneg x)
    hmass hmain hlogW (by rw [← hε']; exact hfloor')
  exact ⟨hwx',hmass,by simpa only [← hε'] using saving⟩

#print axioms split_scaled_saving

/-- At the six-level calibration the exact determinant and scale errors
are absorbed by the saving margin. -/
theorem split_scaleError_at_cutoff {Z K X : ℕ}
    (hr : r ≤ Z) (hd : d ≤ Z) (hM : M ≤ Z) (hM₀ : 1 ≤ M)
    (hw : w ≤ Z) (hw₀ : 1 ≤ w) (hZK : Z ≤ K) (hK : 2 ≤ K)
    (hKX : K^6 ≤ X) (x : Fin r → SplitPoint B) (q : Fin r → ℕ)
    (hq : ∀ i, 0 < q i) (hqK : ∀ i, q i ≤ K)
    (hH : 10000*(X:ℝ) ≤ jointHeight x) :
    scaleError x q ≤ jointHeight x/(1000*(w:ℝ)) := by
  have hr' : (r:ℝ) ≤ K := by exact_mod_cast hr.trans hZK
  have hd' : (d:ℝ) ≤ K := by exact_mod_cast hd.trans hZK
  have hM' : (M:ℝ) ≤ K := by exact_mod_cast hM.trans hZK
  have hM₁ : (1:ℝ) ≤ M := by exact_mod_cast hM₀
  have hw' : (w:ℝ) ≤ K := by exact_mod_cast hw.trans hZK
  have hw₁ : (0:ℝ) < w := by exact_mod_cast hw₀
  have hK' : (2:ℝ) ≤ K := by exact_mod_cast hK
  have h₁ : Real.log (2*(M:ℝ)) ≤ 2*(K:ℝ) := by
    have := Real.log_le_sub_one_of_pos (show 0 < 2*(M:ℝ) by positivity)
    linarith only [this,hM']
  have h₂ : Real.log (2*(M:ℝ)^2) ≤ 2*(K:ℝ)^2 := by
    have := Real.log_le_sub_one_of_pos (show 0 < 2*(M:ℝ)^2 by positivity)
    linarith only [this,pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) M) hM' 2]
  have h₃ : (∑ i, Real.log (q i)) ≤ (K:ℝ)^2 := by
    calc
      _ ≤ ∑ _i : Fin r, (K:ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        have hi : (0:ℝ) < q i := by exact_mod_cast hq i
        have hi' : (q i:ℝ) ≤ K := by exact_mod_cast hqK i
        linarith only [Real.log_le_sub_one_of_pos hi,hi']
      _ = (r:ℝ)*K := by simp
      _ ≤ _ := by rw [pow_two]; gcongr
  have hfirst : (r:ℝ)*(d+2)*Real.log (2*(M:ℝ)) ≤ 4*(K:ℝ)^3 := calc
    _ ≤ (K:ℝ)*(2*K)*(2*K) := by
      have hl : 0 ≤ Real.log (2*(M:ℝ)) := Real.log_nonneg (by linarith only [hM₁])
      have hd₂ : (d:ℝ)+2 ≤ 2*K := by linarith only [hd',hK']
      gcongr
    _ = _ := by ring
  have hsecond : (r:ℝ)*(d:ℝ)^2*Real.log (2*(M:ℝ)^2) ≤ 2*(K:ℝ)^5 := calc
    _ ≤ (K:ℝ)*K^2*(2*K^2) := by
      have hl : 0 ≤ Real.log (2*(M:ℝ)^2) :=
        Real.log_nonneg (by nlinarith only [one_le_pow₀ hM₁ (n := 2)])
      gcongr
    _ = _ := by ring
  have h₅ : scaleError x q ≤ 8*(K:ℝ)^5 := by
    have hp (j : ℕ) (hj : j ≤ 5) : (K:ℝ)^j ≤ (K:ℝ)^5 :=
      pow_le_pow_right₀ (by linarith only [hK']) hj
    dsimp only [scaleError]
    linarith only [hfirst,hsecond,h₃,hp 3 (by decide),hp 2 (by decide)]
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ (8*(K:ℝ)^5)*(1000*K) := (mul_le_mul_of_nonneg_right h₅ (by positivity)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw' (by norm_num)) (by positivity))
    _ = 8000*(K:ℝ)^6 := by ring
    _ ≤ _ := by
      have h' : (K:ℝ)^6 ≤ X := by exact_mod_cast hKX
      linarith only [hH,h',Nat.cast_nonneg (α := ℝ) X]

#print axioms split_scaleError_at_cutoff

/-- Because every active pattern has positive total order, the product of
all contact divisors is bounded by the retained contact mass. -/
theorem split_log_divisors {E : ℕ} (hE : 0 < E) (x : Fin r → SplitPoint B) :
    Real.log ((∏ j, contactDivisor hE x j : ℕ):ℝ) ≤ contactMass x := by
  let g := contactDivisor hE x
  have hg (j) : 0 < g j := contactDivisor_pos hE x j
  rw [log_nat_product _ _ (fun j _ => hg j)]
  refine le_trans ?_ (contactDivisor_mass hE x).1
  apply Finset.sum_le_sum
  intro j _
  have hj : 1 ≤ ∑ i, (j.val i).2.val := by
    obtain ⟨i,hi⟩ := j.property
    exact hi.trans_le (Finset.single_le_sum (f := fun i => (j.val i).2.val)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  exact le_mul_of_one_le_left (Real.log_nonneg (Nat.one_le_cast.mpr (hg j))) (by exact_mod_cast hj)

theorem split_order_budget {E A Z : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (hA : A ≤ Z)
    (hcard : Fintype.card (SplitContactPattern r d E) ≤ Z) (hE : r*(2*E) ≤ Z) :
    (∑ j : SplitContactPattern r d E, contactOrder A ε (∑ i, (j.val i).2.val)) ≤ Z^3 := by
  have hj (j : SplitContactPattern r d E) : (∑ i, (j.val i).2.val) ≤ Z := by
    refine le_trans ?_ hE
    calc
      _ ≤ ∑ _i : Fin r, 2*E := Finset.sum_le_sum fun i _ => (j.val i).2.isLt.le
      _ = _ := by simp
  calc
    _ ≤ ∑ _j : SplitContactPattern r d E, Z*Z := Finset.sum_le_sum fun j _ =>
      (contactOrder_le hε).trans (Nat.mul_le_mul hA (hj j))
    _ = Fintype.card (SplitContactPattern r d E)*(Z*Z) := by simp
    _ ≤ Z^3 := by rw [show Z^3 = Z*(Z*Z) by ring]; exact Nat.mul_le_mul_right _ hcard

#print axioms split_log_divisors
#print axioms split_order_budget

end SplitPoint
end RadicalMultiplicity
