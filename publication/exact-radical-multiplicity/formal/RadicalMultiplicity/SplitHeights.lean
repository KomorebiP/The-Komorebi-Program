import RadicalMultiplicity.SplitCharts

/-! Real-place estimates and the determinant loss for split-marked targets. -/

namespace RadicalMultiplicity
namespace SplitPoint

open scoped BigOperators

set_option autoImplicit false

variable {r d M : ℕ} {B : SplitMarking d M}

noncomputable def minimumHeight [NeZero d] (x : Fin r → SplitPoint B) : ℝ :=
  ∑ i, Real.log ((x i).value (x i).minimal).natAbs

theorem chartValue_bound (hM : 1 ≤ M) (x : SplitPoint B) (j : Fin d) (a : Bool) :
    (x.chartValue hM j a).natAbs ≤ 2*M*x.heightMax := by
  have h (b : Bool) : |B.chart hM j a b| ≤ (M:ℤ) := B.chart_bound hM j a b
  have ha : |x.a| ≤ (x.heightMax:ℤ) := by simp [heightMax,Nat.cast_max,Nat.cast_natAbs]
  have hc : |x.c| ≤ (x.heightMax:ℤ) := by simp [heightMax,Nat.cast_max,Nat.cast_natAbs]
  apply Int.ofNat_le.mp
  push_cast [Nat.cast_natAbs]
  calc
    |x.chartValue hM j a| ≤ |B.chart hM j a false*x.a|+|B.chart hM j a true*x.c| := abs_add_le ..
    _ = _ := by rw [abs_mul,abs_mul]
    _ ≤ (M:ℤ)*x.heightMax+(M:ℤ)*x.heightMax := add_le_add
      (mul_le_mul (h false) ha (abs_nonneg _) (by positivity))
      (mul_le_mul (h true) hc (abs_nonneg _) (by positivity))
    _ = _ := by ring

theorem value_log_upper (hM : 1 ≤ M) (x : SplitPoint B) (j : Fin d) :
    Real.log ((x.value j).natAbs : ℝ) ≤ x.height+Real.log (2*(M:ℝ)) := by
  have h : ((x.value j).natAbs : ℝ) ≤ 2*(M:ℝ)*x.heightMax :=
    by exact_mod_cast (chartValue_bound hM x j false)
  have h₀ : (0:ℝ) < (x.value j).natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr (x.value_ne_zero j))
  have h₁ : (0:ℝ) < x.heightMax := Nat.cast_pos.mpr x.heightMax_pos
  have hm : (0:ℝ) < M := by exact_mod_cast hM
  have hl := Real.log_le_log h₀ h
  rw [Real.log_mul (by positivity : 2*(M:ℝ) ≠ 0) h₁.ne',add_comm] at hl
  exact hl

theorem value_log_lower [NeZero d] (hM : 1 ≤ M) (x : SplitPoint B)
    (j : Fin d) (hj : j ≠ x.minimal) :
    x.height-Real.log (2*(M:ℝ)) ≤ Real.log ((x.value j).natAbs : ℝ) := by
  have hmin : |x.value x.minimal| ≤ |x.value j| := by
    simpa only [Int.abs_eq_natAbs, Int.ofNat_le] using x.minimal_le j
  have h := split_nonminimum_height B.u B.v B.u_bound B.v_bound
    (B.distinct x.minimal j hj.symm) hmin
  have hi : (x.heightMax:ℤ) ≤ 2*(M:ℤ)*((x.value j).natAbs:ℤ) := by
    simpa only [heightMax,Nat.cast_max,← Int.abs_eq_natAbs,value] using h
  have hh : ((x.heightMax:ℕ):ℝ) ≤ 2*(M:ℝ)*(x.value j).natAbs := by exact_mod_cast hi
  have h₀ : (0:ℝ) < x.heightMax := Nat.cast_pos.mpr x.heightMax_pos
  have h₁ : (0:ℝ) < (x.value j).natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr (x.value_ne_zero j))
  have hm : (0:ℝ) < M := by exact_mod_cast hM
  have hl := Real.log_le_log h₀ hh
  rw [Real.log_mul (by positivity : 2*(M:ℝ) ≠ 0) h₁.ne'] at hl
  exact sub_le_iff_le_add'.mpr hl

theorem determinant_log_bound (hM : 1 ≤ M) (j k : Fin d) (hj : j ≠ k) :
    Real.log ((B.u j*B.v k-B.u k*B.v j).natAbs : ℝ) ≤ Real.log (2*(M:ℝ)^2) := by
  have h : |B.u j*B.v k-B.u k*B.v j| ≤ 2*(M:ℤ)^2 := calc
    _ ≤ |B.u j*B.v k|+|B.u k*B.v j| := abs_sub ..
    _ = _ := by rw [abs_mul,abs_mul]
    _ ≤ (M:ℤ)*M+(M:ℤ)*M := add_le_add
      (mul_le_mul (B.u_bound j) (B.v_bound k) (abs_nonneg _) (by positivity))
      (mul_le_mul (B.u_bound k) (B.v_bound j) (abs_nonneg _) (by positivity))
    _ = _ := by ring
  apply Real.log_le_log (Nat.cast_pos.mpr (Int.natAbs_pos.mpr (B.distinct j k hj)))
  have hi : ((B.u j*B.v k-B.u k*B.v j).natAbs : ℤ) ≤ 2*(M:ℤ)^2 := by
    simpa only [← Int.abs_eq_natAbs] using h
  exact_mod_cast hi

/-- The retained mass is controlled by the archimedean height and the
determinant losses, using the simpler upper bound d squared for the pair count. -/
theorem contactMass_bounds [NeZero d] (x : Fin r → SplitPoint B) (hM : 1 ≤ M) :
    let L := Real.log (2*(M:ℝ))
    let L' := Real.log (2*(M:ℝ)^2)
    let H := jointHeight x
    let V := minimumHeight x
    ((d:ℝ)-1)*H+V-r*((d:ℝ)-1)*L-r*(d:ℝ)^2*L' ≤ contactMass x ∧
    contactMass x ≤ d*H+r*d*L := by
  intro L L' H V
  classical
  let val (i : Fin r) (j : Fin d) (p : ℕ) := ((x i).value j).natAbs.factorization p
  let logSum := ∑ i, ∑ j, Real.log ((x i).value j).natAbs
  have htotal : logSum = Real.log (jointProduct x) := by
    rw [jointProduct,log_nat_product _ _ (fun i _ =>
      Finset.prod_pos (fun j _ => Int.natAbs_pos.mpr ((x i).value_ne_zero j)))]
    exact Finset.sum_congr rfl fun i _ => (log_nat_product _ _
      (fun j _ => Int.natAbs_pos.mpr ((x i).value_ne_zero j))).symm
  have hval : Real.log (jointProduct x) =
      ∑ p ∈ primes x, (∑ i, ∑ j, (val i j p : ℝ))*Real.log p := by
    rw [Real.log_nat_eq_sum_factorization]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    rw [sum_factorization]
    push_cast
    rfl
  have hup : contactMass x ≤ logSum := by
    rw [htotal,hval]
    apply Finset.sum_le_sum
    intro p hp
    apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (Nat.one_le_cast.mpr (prime hp).pos))
    apply Finset.sum_le_sum
    intro i _
    exact Finset.single_le_sum (f := fun j => (val i j p:ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (Finset.mem_univ ((x i).maximal p))
  have hM' : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hL' : 0 ≤ L' := Real.log_nonneg (by nlinarith only [one_le_pow₀ hM' (n := 2)])
  have hdet (i : Fin r) :
      (∑ p ∈ primes x, ((∑ j, (val i j p:ℝ)) - order x p i)*Real.log p) ≤ (d:ℝ)^2*L' := by
    refine (split_discarded_contact_log B.u B.v (x i).primitive (x i).unmarked B.distinct
      (primes x) (fun p hp => prime hp) (x i).maximal (fun p _ j => (x i).maximal_le p j)).trans ?_
    let U : Finset (Fin d × Fin d) := Finset.univ.filter (fun jk => jk.1 < jk.2)
    calc
      _ ≤ ∑ _ ∈ U, L' := Finset.sum_le_sum fun jk hj =>
        determinant_log_bound hM _ _ (Finset.mem_filter.mp hj).2.ne
      _ = (U.card:ℝ)*L' := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by
        have hU : U.card ≤ d*d := by simpa only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin]
          using (Finset.card_filter_le (s := (Finset.univ : Finset (Fin d × Fin d))) _)
        simpa only [pow_two,Nat.cast_mul] using (Nat.cast_le.mpr hU : (U.card:ℝ) ≤ ((d*d:ℕ):ℝ))) hL'
  have hlower : logSum-contactMass x ≤ r*(d:ℝ)^2*L' := by
    rw [htotal,hval,contactMass,← Finset.sum_sub_distrib]
    have eq :
        (∑ p ∈ primes x, ((∑ i, ∑ j, (val i j p:ℝ))*Real.log p -
          (∑ i, (order x p i:ℝ))*Real.log p)) =
        ∑ i, ∑ p ∈ primes x, ((∑ j, (val i j p:ℝ)) - order x p i)*Real.log p := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      simp only [Finset.sum_mul, Finset.sum_sub_distrib, sub_mul]
    rw [eq]
    calc
      _ ≤ ∑ _i : Fin r, (d:ℝ)^2*L' := Finset.sum_le_sum fun i _ => hdet i
      _ = _ := by simp; ring
  have hsumUpper : logSum ≤ d*H+r*d*L := by
    calc
      _ ≤ ∑ i, ∑ _j : Fin d, ((x i).height + L) := by
        exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => value_log_upper hM (x i) j
      _ = _ := by simp [H,jointHeight,Finset.sum_add_distrib,mul_add,Finset.mul_sum]; ring
  have hsumLower : ((d:ℝ)-1)*H+V-r*((d:ℝ)-1)*L ≤ logSum := by
    have hj (i : Fin r) : ((d:ℝ)-1)*((x i).height-L)+
        Real.log ((x i).value (x i).minimal).natAbs ≤ ∑ j, Real.log ((x i).value j).natAbs := by
      let k := (x i).minimal
      have hc : (((Finset.univ : Finset (Fin d)).erase k).card:ℝ) = (d:ℝ)-1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ k),Finset.card_univ,Fintype.card_fin,
          Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)),Nat.cast_one]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k), ← hc]
      apply add_le_add_left
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun j hj => value_log_lower hM (x i) j (Finset.ne_of_mem_erase hj)
    calc
      _ = ∑ i, (((d:ℝ)-1)*((x i).height-L)+Real.log ((x i).value (x i).minimal).natAbs) := by
        simp [H,V,jointHeight,minimumHeight,Finset.sum_add_distrib,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
        ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => hj i
  exact ⟨by linarith only [hlower,hsumLower],hup.trans hsumUpper⟩

#print axioms contactMass_bounds

noncomputable def scaledHeight (hM : 1 ≤ M) (x : Fin r → SplitPoint B)
    (chart : Fin r → Fin d) (q : Fin r → ℕ) : ℝ :=
  ∑ j, Real.log (max 1 (scaledChart hM x chart q j).natAbs : ℕ)

theorem heightMax_le_chart (hM : 1 ≤ M) (x : SplitPoint B) (j : Fin d) :
    x.heightMax ≤ 2*M*max (x.chartValue hM j false).natAbs (x.chartValue hM j true).natAbs := by
  let T := B.chart hM j
  let X := x.chartValue hM j false
  let Y := x.chartValue hM j true
  let n := max X.natAbs Y.natAbs
  have ha : x.a = T true true*X-T false true*Y := by
    calc
      _ = (T false false*T true true-T false true*T true false)*x.a := by
        rw [show T false false*T true true-T false true*T true false = 1 from B.chart_det hM j,one_mul]
      _ = _ := by dsimp only [T,X,Y,chartValue]; ring
  have hc : x.c = T false false*Y-T true false*X := by
    calc
      _ = (T false false*T true true-T false true*T true false)*x.c := by
        rw [show T false false*T true true-T false true*T true false = 1 from B.chart_det hM j,one_mul]
      _ = _ := by dsimp only [T,X,Y,chartValue]; ring
  have hX : |X| ≤ (n:ℤ) := by simp [n,Nat.cast_max,Nat.cast_natAbs]
  have hY : |Y| ≤ (n:ℤ) := by simp [n,Nat.cast_max,Nat.cast_natAbs]
  have hb {α β A C : ℤ} (hα : |α| ≤ (M:ℤ)) (hβ : |β| ≤ (M:ℤ))
      (hA : |A| ≤ (n:ℤ)) (hC : |C| ≤ (n:ℤ)) : |α*A-β*C| ≤ 2*(M:ℤ)*n := calc
    _ ≤ |α*A| + |β*C| := abs_sub ..
    _ = _ := by rw [abs_mul,abs_mul]
    _ ≤ (M:ℤ)*n+(M:ℤ)*n := add_le_add
      (mul_le_mul hα hA (abs_nonneg _) (by positivity))
      (mul_le_mul hβ hC (abs_nonneg _) (by positivity))
    _ = _ := by ring
  change _ ≤ 2*M*n
  apply Int.ofNat_le.mp
  push_cast [heightMax,Nat.cast_max,Nat.cast_natAbs]
  exact max_le (ha ▸ hb (B.chart_bound hM j true true) (B.chart_bound hM j false true) hX hY)
    (hc ▸ hb (B.chart_bound hM j false false) (B.chart_bound hM j true false) hY hX)

theorem scaledHeight_bounds [NeZero d] (hM : 1 ≤ M) (x : Fin r → SplitPoint B)
    (q : Fin r → ℕ) (hq : ∀ i, 0 < q i) :
    let Wx := scaledHeight hM x (fun i => (x i).minimal) q
    let L := Real.log (2*(M:ℝ))
    let H := jointHeight x
    let V := minimumHeight x
    H-r*L ≤ Wx ∧ Wx ≤ H+V+r*L+2*∑ i, Real.log (q i) ∧ V ≤ H+r*L := by
  intro Wx L H V
  have hM₀ : (0:ℝ) < M := by exact_mod_cast hM
  let y (i : Fin r) (a : Bool) := (x i).chartValue hM (x i).minimal a
  let ℓ (i : Fin r) (a : Bool) := Real.log (max 1 (((q i:ℤ)*y i a).natAbs) : ℕ)
  have hWx : Wx = ∑ i, (ℓ i false+ℓ i true) := by
    simp [Wx,scaledHeight,scaledChart,Fintype.sum_sum_type,ℓ,y,Finset.sum_add_distrib]
  let Q (i : Fin r) (a : Bool) := max 1 (((q i:ℤ)*y i a).natAbs)
  have hQ (i : Fin r) (a : Bool) : 1 ≤ Q i a := le_max_left ..
  have hq₀ (i : Fin r) : (0:ℝ) < q i := by exact_mod_cast hq i
  have Qpos (i : Fin r) (a : Bool) : (0:ℝ) < Q i a := by exact_mod_cast hQ i a
  have logq (i : Fin r) (a : Bool) :
      ℓ i a ≤ Real.log (q i) + Real.log (max 1 (y i a).natAbs : ℕ) := by
    have h : Q i a ≤ q i * max 1 (y i a).natAbs := by
      dsimp only [Q]
      rw [Int.natAbs_mul,Int.natAbs_natCast]
      exact max_le (Nat.mul_pos (hq i) (by positivity))
        (Nat.mul_le_mul_left _ (le_max_right ..))
    have hl := Real.log_le_log (Qpos i a) (by exact_mod_cast h :
      (Q i a:ℝ) ≤ (q i:ℝ)*(max 1 (y i a).natAbs:ℕ))
    rw [Real.log_mul (hq₀ i).ne' (by positivity)] at hl
    exact hl
  have hcoord (i : Fin r) (a : Bool) : (y i a).natAbs ≤ Q i a := calc
    _ ≤ q i*(y i a).natAbs := le_mul_of_one_le_left (Nat.zero_le _) (hq i)
    _ ≤ _ := by dsimp only [Q]; rw [Int.natAbs_mul,Int.natAbs_natCast]; exact le_max_right ..
  have hlo (i : Fin r) : (x i).height-L ≤ ℓ i false+ℓ i true := by
    have ht : (x i).heightMax ≤ 2*M*(Q i false*Q i true) := by
      refine (heightMax_le_chart hM (x i) (x i).minimal).trans (Nat.mul_le_mul_left _ ?_)
      exact max_le ((hcoord i false).trans (Nat.le_mul_of_pos_right _ (hQ i true)))
        ((hcoord i true).trans (Nat.le_mul_of_pos_left _ (hQ i false)))
    have hl := Real.log_le_log (Nat.cast_pos.mpr (x i).heightMax_pos)
      (by exact_mod_cast ht : ((x i).heightMax:ℝ) ≤ (2*(M:ℝ))*((Q i false:ℝ)*Q i true))
    rw [Real.log_mul (by positivity : (2*(M:ℝ)) ≠ 0) (by positivity),
      Real.log_mul (Qpos i false).ne' (Qpos i true).ne'] at hl
    change (x i).height ≤ L + (ℓ i false+ℓ i true) at hl
    linarith only [hl]
  have hup (i : Fin r) : ℓ i false+ℓ i true ≤ (x i).height +
      Real.log ((x i).value (x i).minimal).natAbs + L + 2*Real.log (q i) := by
    have h₁ := logq i false
    rw [show y i false = (x i).value (x i).minimal from rfl,
      max_eq_right (Int.natAbs_pos.mpr ((x i).value_ne_zero _))] at h₁
    have h₂ := logq i true
    have hb : max 1 (y i true).natAbs ≤ 2*M*(x i).heightMax := max_le
      (show 0 < 2*M*(x i).heightMax by have hp := (x i).heightMax_pos; positivity)
      (chartValue_bound hM (x i) (x i).minimal true)
    have h₃ := Real.log_le_log (by positivity : (0:ℝ) < (max 1 (y i true).natAbs:ℕ))
      (by exact_mod_cast hb :
        (max 1 (y i true).natAbs:ℕ) ≤ (2*(M:ℝ))*(x i).heightMax)
    rw [Real.log_mul (by positivity : 2*(M:ℝ) ≠ 0)
      (Nat.cast_pos.mpr (x i).heightMax_pos).ne'] at h₃
    change _ ≤ L+(x i).height at h₃
    linarith only [h₁,h₂,h₃]
  rw [hWx]
  have h₁ := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin r))) (fun i _ => hlo i)
  have h₂ := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin r))) (fun i _ => hup i)
  have h₃ := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin r)))
    (fun i _ => value_log_upper hM (x i) (x i).minimal)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum] at h₁ h₂ h₃
  simpa only [H,V,jointHeight,minimumHeight,Finset.sum_add_distrib] using And.intro h₁ (And.intro h₂ h₃)

#print axioms scaledHeight_bounds

end SplitPoint
end RadicalMultiplicity
