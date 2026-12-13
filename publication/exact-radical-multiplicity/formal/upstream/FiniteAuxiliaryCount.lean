import FiniteAuxiliaryGrid
import FiniteAuxiliaryWitt

/-! Complete the finite monomial count by attaching the independent
base exponents to each positive-slot part. -/

namespace RadicalMultiplicity

open OAI.NumberTheory.ABC.Witt
open Finsupp (weight)
open scoped BigOperators Classical

noncomputable section

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s : ℕ} [NeZero s]

def auxiliaryTail (a : σ×Fin s →₀ ℕ) : σ×Fin s →₀ ℕ :=
  a.filter fun j => j.2 ≠ 0

private def auxiliaryAddBase (x : σ×Fin s →₀ ℕ) (b : σ → ℕ) : σ×Fin s →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => if j.2 = 0 then b j.1 else x j

private theorem auxiliaryAddBase_apply (x : σ×Fin s →₀ ℕ) (b : σ → ℕ) (j : σ×Fin s) :
    auxiliaryAddBase x b j = if j.2 = 0 then b j.1 else x j := rfl

private theorem auxiliaryAddBase_energy (p : ℕ) (x : σ×Fin s →₀ ℕ) (b : σ → ℕ) :
    weight (energy p) (auxiliaryAddBase x b) = weight (energy p) x := by
  simp only [Finsupp.weight_eq_sum, nsmul_eq_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j.2 = 0
  · simp [hj,energy]
  · rw [auxiliaryAddBase_apply, ite_eq_right hj]

private theorem auxiliaryAddBase_total (p : ℕ) (x : σ×Fin s →₀ ℕ)
    (hbase : ∀ i, x (i,0) = 0) (b : σ → ℕ) :
    weight (wt p) (auxiliaryAddBase x b) = weight (wt p) x + ∑ i, (b i:ℝ) := by
  have h (j : σ×Fin s) :
      (auxiliaryAddBase x b j:ℝ)*wt p j = (x j:ℝ)*wt p j + if j.2 = 0 then (b j.1:ℝ) else 0 := by
    rw [auxiliaryAddBase_apply]
    rcases j with ⟨i,j⟩
    by_cases hj : j = 0
    · subst j
      simp [wt,hbase]
    · simp [hj]
  simp only [Finsupp.weight_eq_sum,nsmul_eq_mul,h,Finset.sum_add_distrib]
  congr 1
  rw [Fintype.sum_prod_type]
  simp

private theorem auxiliaryTotal_split (p : ℕ) (x : σ×Fin s →₀ ℕ) :
    weight (wt p) x = ∑ i, weight (finiteAuxiliary_variable_weight p i) x := by
  symm
  simp only [Finsupp.weight_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j.1]
  · simp [finiteAuxiliary_variable_weight]
  · intro i _ hi
    simp [finiteAuxiliary_variable_weight, hi.symm]
  · simp

theorem auxiliaryDegree_split (p : ℕ) (G : σ) (a : σ×Fin s →₀ ℕ) :
    weight (finiteAuxiliary_variable_weight p G) a =
      (a (G,0):ℝ)+weight (finiteAuxiliary_variable_weight p G) (auxiliaryTail a) := by
  classical
  simp only [Finsupp.weight_eq_sum,nsmul_eq_mul]
  have eq : (∑ j : σ×Fin s, if j = (G,0) then (a (G,0):ℝ) else 0) = (a (G,0):ℝ) := by
    simp
  rw [← eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases j with ⟨i,j⟩
  by_cases hj : j = 0
  · subst j
    by_cases hi : i = G <;>
      simp [hi,auxiliaryTail,Finsupp.filter_apply,finiteAuxiliary_variable_weight,wt]
  · simp [hj,auxiliaryTail,Finsupp.filter_apply]

/-- A typical positive-slot part uses at most the allowed share of
the common variable's degree. Its remaining degree is a lower bound
on the base exponent, hence on the polynomial's base divisibility. -/
theorem finiteAuxiliary_normalized_gain {K : Type} [Field K] (p : ℕ) (G : σ)
    (f : WP σ s K) {D δ lower : ℝ} {b : ℕ}
    (hdeg : Low (finiteAuxiliary_variable_weight p G) lower f)
    (typical : ∀ a ∈ f.support, auxiliaryTypical (finiteAuxiliary_variable_weight p) D δ (auxiliaryTail a))
    (room : (b:ℝ)+D+2*δ ≤ lower) :
    (MvPolynomial.X (G,0))^b ∣ f := by
  apply finiteAuxiliary_base_term_divides
  intro a ha
  have h₁ := hdeg a ha
  change lower ≤ weight (finiteAuxiliary_variable_weight p G) a at h₁
  rw [auxiliaryDegree_split] at h₁
  have h₂ := (abs_le.mp (typical a ha G)).2
  exact_mod_cast (show (b:ℝ) ≤ a (G,0) by linarith only [h₁,h₂,room])

private theorem auxiliaryGrid_base (p cap : ℕ) {L : ℝ} {x : σ×Fin s →₀ ℕ}
    (hx : x ∈ auxiliaryGrid p σ s cap L) (j : σ) : x (j,0) = 0 := by
  have h := (mem_auxiliaryGrid_iff.mp hx).1 (j,0)
  simpa using h

private theorem auxiliaryAddBase_inj {G : Finset (σ×Fin s →₀ ℕ)} {L : ℝ} {p cap a : ℕ}
    (hG : G ⊆ auxiliaryGrid p σ s cap L) :
    Set.InjOn (fun (z : (σ×Fin s →₀ ℕ) × (σ → Fin (a+1))) =>
      auxiliaryAddBase z.1 (fun j => (z.2 j).val))
      (↑(G ×ˢ (Finset.univ : Finset (σ → Fin (a+1)))) : Set _) := by
  intro z hz z' hz' h
  have h₀ := hG (Finset.mem_product.mp hz).1
  have h₁ := hG (Finset.mem_product.mp hz').1
  apply Prod.ext
  · ext j
    rcases j with ⟨i,k⟩
    by_cases hk : k = 0
    · subst k
      rw [auxiliaryGrid_base p cap h₀, auxiliaryGrid_base p cap h₁]
    · have h' := congrArg (fun t : σ×Fin s →₀ ℕ => t (i,k)) h
      simpa only [auxiliaryAddBase_apply,ite_eq_right hk] using h'
  · funext i
    apply Fin.ext
    have h' := congrArg (fun t : σ×Fin s →₀ ℕ => t (i,0)) h
    simpa only [auxiliaryAddBase_apply,ite_true] using h'

/-- Construct the nonzero auxiliary polynomial from the finite
concentration inequality. Each prescribed expression is linear in
the polynomial, preserves its energy bound, and has the stated total
degree bound. Every surviving monomial of every expression has
typical positive-slot degrees. -/
theorem finiteAuxiliary_from_grid {K ι : Type} [Field K] [Fintype ι] [Nonempty σ]
    {p D C cap : ℕ} {τ ε γ L : ℝ} (hp : 0 < p) (hD : 0 < D)
    (hτ : 0 < τ) (hτ' : τ ≤ 1) (hγ : 0 ≤ γ) (hγ' : γ ≤ 1/2)
    (hcap : C*D ≤ cap) (hε : (Fintype.card σ:ℝ)*τ ≤ ε)
    (expr : ι → WP σ s K →ₗ[K] WP σ s K)
    (exprDegree : ∀ i f, Deg (wt p) (((Fintype.card σ:ℝ)+1)*D) f →
      Deg (wt p) ((C:ℝ)*D) (expr i f))
    (exprEnergy : ∀ i f, Deg (energy p) L f → Deg (energy p) L (expr i f))
    (margin : (Fintype.card ι:ℝ)*γ*((C:ℝ)+1)^Fintype.card σ <
      (1/2:ℝ)*(τ/(2*Fintype.card σ))^Fintype.card σ)
    (hne : 0 < (auxiliaryGrid p σ s cap L).card)
    (count : let G := auxiliaryGrid p σ s cap L
      ((G.filter fun x => ¬ auxiliaryTypical (finiteAuxiliary_variable_weight p) (D:ℝ)
        (τ*D/(8*Fintype.card σ)) x).card:ℝ) < γ*G.card) :
    ∃ f : WP σ s K, f ≠ 0 ∧ Deg (wt p) (((Fintype.card σ:ℝ)+1)*D) f ∧
      Deg (energy p) L f ∧
      (∀ i, Deg (finiteAuxiliary_variable_weight p i) ((1+ε)*D) f) ∧
      ∀ i a, a ∈ (expr i f).support →
        auxiliaryTypical (finiteAuxiliary_variable_weight p) (D:ℝ)
          (τ*D/(8*Fintype.card σ)) (auxiliaryTail a) := by
  let m := Fintype.card σ
  let G := auxiliaryGrid p σ s cap L
  let typical : (σ×Fin s →₀ ℕ) → Prop :=
    auxiliaryTypical (finiteAuxiliary_variable_weight (σ := σ) (s := s) p) (D:ℝ) (τ*D/(8*m))
  let Ggood := G.filter typical
  let Gbad := G.filter fun x => ¬ typical x
  let a₀ := ⌊τ*D/(2*m)⌋₊
  let source := (Ggood ×ˢ (Finset.univ : Finset (σ → Fin (a₀+1)))).image
    (fun (z : (σ×Fin s →₀ ℕ) × (σ → Fin (a₀+1))) => auxiliaryAddBase z.1 (fun j => (z.2 j).val))
  let bad := (Gbad ×ˢ (Finset.univ : Finset (σ → Fin (C*D+1)))).image
    (fun (z : (σ×Fin s →₀ ℕ) × (σ → Fin (C*D+1))) => auxiliaryAddBase z.1 (fun j => (z.2 j).val))
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr Fintype.card_pos
  have hDr : (0:ℝ) < D := Nat.cast_pos.mpr hD
  have hsum : Ggood.card + Gbad.card = G.card := Finset.card_filter_add_card_filter_not (s := G) typical
  have hg : (1/2:ℝ)*G.card ≤ Ggood.card := by
    have h := mul_le_mul_of_nonneg_right hγ' (Nat.cast_nonneg (α := ℝ) G.card)
    have hh : (Ggood.card:ℝ)+Gbad.card = G.card := by exact_mod_cast hsum
    change (Gbad.card:ℝ) < γ*G.card at count
    linarith only [h,hh,count]
  have sourceSize : source.card = Ggood.card*(a₀+1)^m := by
    dsimp only [source]
    rw [Finset.card_image_of_injOn (auxiliaryAddBase_inj (Finset.filter_subset ..))]
    simp only [Finset.card_product,Finset.card_univ,Fintype.card_fun,Fintype.card_fin]
    rfl
  have badSize : bad.card ≤ Gbad.card*(C*D+1)^m :=
    Finset.card_image_le.trans_eq (by
      simp only [Finset.card_product,Finset.card_univ,Fintype.card_fun,Fintype.card_fin]
      rfl)
  have hbase : τ*(D:ℝ)/(2*m) ≤ (a₀:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have hdim : (1/2:ℝ)*(τ/(2*m))^m*(D:ℝ)^m*G.card ≤ source.card := calc
    _ = ((1/2:ℝ)*G.card)*(τ*D/(2*m))^m := by
      rw [show τ*(D:ℝ)/(2*m) = (τ/(2*m))*D by ring,mul_pow]
      ring
    _ ≤ (Ggood.card:ℝ)*((a₀:ℝ)+1)^m :=
      mul_le_mul hg (pow_le_pow_left₀ (by positivity) hbase _) (by positivity) (by positivity)
    _ = _ := by rw [sourceSize]; push_cast; rfl
  have ways : (bad.card:ℝ) ≤ γ*G.card*((C:ℝ)*D+1)^m := by
    have hb : (bad.card:ℝ) ≤ (Gbad.card:ℝ)*((C:ℝ)*D+1)^m := by exact_mod_cast badSize
    exact hb.trans (mul_le_mul_of_nonneg_right count.le (by positivity))
  have neq : (∑ _i : ι, bad.card) < source.card := by
    apply finiteAuxiliary_dimension_budget (m := m) (D := D) (τ := τ) (γ := γ)
      (C := C) (count := G.card) (expressions := Fintype.card ι)
      (by exact_mod_cast hD) (Nat.cast_pos.mpr hne) hγ (by positivity) (by positivity) hdim
    · have eq : (∑ _i : ι, bad.card) = Fintype.card ι*bad.card := by simp
      rw [eq,Nat.cast_mul]
      convert mul_le_mul_of_nonneg_left ways (Nat.cast_nonneg (α := ℝ) (Fintype.card ι)) using 1 <;> ring
    · exact margin
  obtain ⟨f,hf,supp,zero⟩ := finiteAuxiliary_kernel source (fun _ => bad) expr neq
  have sourceTypical (u : σ×Fin s →₀ ℕ) (hu : u ∈ source) :
      ∃ x ∈ Ggood, ∃ b : σ → Fin (a₀+1), u = auxiliaryAddBase x (fun i => (b i).val) := by
    obtain ⟨⟨x,b⟩,hz,rfl⟩ := Finset.mem_image.mp hu
    exact ⟨x,(Finset.mem_product.mp hz).1,b,rfl⟩
  have degSource (a : σ×Fin s →₀ ℕ) (ha : a ∈ source) :
      weight (wt p) a ≤ ((m:ℝ)+τ)*D := by
    obtain ⟨x,hx,b,rfl⟩ := sourceTypical a ha
    obtain ⟨hxG,hxt⟩ := Finset.mem_filter.mp hx
    rw [auxiliaryAddBase_total _ _ (auxiliaryGrid_base p cap hxG), auxiliaryTotal_split]
    have hupper (j : σ) : weight (finiteAuxiliary_variable_weight p j) x ≤ D+2*(τ*D/(8*m)) :=
      sub_le_iff_le_add'.mp (abs_le.mp (hxt j)).2
    have hl := Finset.sum_le_sum (s := (Finset.univ : Finset σ)) (fun j _ => hupper j)
    have hab (j : σ) : ((b j).val:ℝ) ≤ τ*D/(2*m) :=
      (Nat.cast_le.mpr (Nat.le_of_lt_succ (b j).isLt)).trans (Nat.floor_le (by positivity))
    have hr := Finset.sum_le_sum (s := (Finset.univ : Finset σ)) (fun j _ => hab j)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hl hr
    have hcancel₁ : (m:ℝ)*(D+2*(τ*D/(8*m))) = m*D+τ*D/4 := by field_simp; ring
    have hcancel₂ : (m:ℝ)*(τ*D/(2*m)) = τ*D/2 := by field_simp
    linarith only [hl,hr,hcancel₁,hcancel₂,mul_nonneg hτ.le hDr.le]
  have energyF : Deg (energy p) L f := by
    intro a ha
    obtain ⟨x,hx,b,rfl⟩ := sourceTypical a (supp ha)
    rw [auxiliaryAddBase_energy]
    exact (mem_auxiliaryGrid_iff.mp (Finset.mem_filter.mp hx).1).2
  have totalF : Deg (wt p) (((m:ℝ)+1)*D) f := fun a ha =>
    (degSource a (supp ha)).trans (mul_le_mul_of_nonneg_right (add_le_add_right hτ' _) hDr.le)
  refine ⟨f,hf,totalF,energyF,?_,?_⟩
  · intro i u hu
    have hu' := supp hu
    apply finiteAuxiliary_variable_degree _ hDr.le i ?_
      ((auxiliaryTotal_split p u).symm.trans_le (degSource u hu')) hε
    intro j
    obtain ⟨x,hx,b,rfl⟩ := sourceTypical u hu'
    have hh := (abs_le.mp ((Finset.mem_filter.mp hx).2 j)).1
    have hj : weight (finiteAuxiliary_variable_weight p j) x ≤
        weight (finiteAuxiliary_variable_weight p j) (auxiliaryAddBase x fun k => (b k).val) := by
      simp only [Finsupp.weight_eq_sum,nsmul_eq_mul]
      refine Finset.sum_le_sum fun k _ => ?_
      apply mul_le_mul_of_nonneg_right _ (by unfold finiteAuxiliary_variable_weight wt; split <;> positivity)
      rcases k with ⟨i,k⟩
      by_cases hk : k = 0
      · subst k
        simp [auxiliaryAddBase_apply,auxiliaryGrid_base p cap (Finset.mem_filter.mp hx).1]
      · rw [auxiliaryAddBase_apply,ite_eq_right hk]
    have hn : 2*(τ*D/(8*m)) ≤ τ*D := by
      have hm₁ : (1:ℝ) ≤ m := by exact_mod_cast Fintype.card_pos
      rw [← mul_div_assoc]
      apply (div_le_iff₀ (by positivity)).mpr
      have hsmall : (2:ℝ) ≤ 8*m := by linarith only [hm₁]
      linarith only [mul_le_mul_of_nonneg_left hsmall (show 0 ≤ τ*(D:ℝ) by positivity)]
    nlinarith only [hh,hj,hn]
  · intro i u hu
    by_contra hbad
    apply (MvPolynomial.mem_support_iff.mp hu)
    apply zero i u
    have hdeg := exprDegree i f totalF u hu
    have hen := exprEnergy i f energyF u hu
    have hcoord (j : σ×Fin s) : u j ≤ C*D := by
      have hw : 1 ≤ wt p j := one_le_pow₀ (Nat.one_le_cast.mpr hp)
      have hs : (u j:ℝ)*wt p j ≤ weight (wt p) u := by
        simp only [Finsupp.weight_eq_sum,nsmul_eq_mul]
        exact Finset.single_le_sum (fun k _ => mul_nonneg (Nat.cast_nonneg _) (by unfold wt; positivity) : ∀ k ∈ Finset.univ,
          0 ≤ (u k:ℝ)*wt p k) (Finset.mem_univ j)
      exact_mod_cast (le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) (u j)) hw).trans (hs.trans hdeg)
    have ht : auxiliaryTail u ∈ G := by
      apply mem_auxiliaryGrid_iff.mpr
      refine ⟨fun j => ?_,?_⟩
      · rw [auxiliaryTail,Finsupp.filter_apply,auxiliaryBox_apply]
        by_cases hj : j.2 = 0
        · simp [hj]
        · have hj' : j.2.val ≠ 0 := fun h => hj (Fin.ext h)
          simpa only [ite_eq_left (show ¬ j.2 = 0 from hj), ite_eq_right hj'] using
            (hcoord j).trans hcap
      · change weight (energy p) (auxiliaryTail u) ≤ L
        suffices weight (energy p) (auxiliaryTail u) = weight (energy p) u by rw [this]; exact hen
        simp only [Finsupp.weight_eq_sum,nsmul_eq_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : j.2 = 0 <;> simp [auxiliaryTail,Finsupp.filter_apply,h,energy]
    let b (j : σ) : Fin (C*D+1) := ⟨u (j,0),Nat.lt_succ_of_le (hcoord _)⟩
    refine Finset.mem_image.mpr ⟨(auxiliaryTail u,b),
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨ht,hbad⟩,Finset.mem_univ _⟩,?_⟩
    ext j
    rcases j with ⟨i,k⟩
    by_cases hk : k = 0
    · subst k
      simp [auxiliaryAddBase_apply,b]
    · simp [auxiliaryAddBase_apply,auxiliaryTail,Finsupp.filter_apply,hk]

#print axioms finiteAuxiliary_from_grid
#print axioms finiteAuxiliary_normalized_gain

end
end RadicalMultiplicity
