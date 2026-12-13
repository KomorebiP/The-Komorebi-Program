import RadicalMultiplicity.ContactFactors

/-! The determinant loss and the real-place estimate for a general
finite split marking on a primitive pair. -/

namespace RadicalMultiplicity

open scoped BigOperators

set_option autoImplicit false

private def splitValue {d : ℕ} (a c : ℤ) (u v : Fin d → ℤ) (j : Fin d) : ℤ :=
  u j * a + v j * c

private def splitDet {d : ℕ} (u v : Fin d → ℤ) (j k : Fin d) : ℤ :=
  u j * v k - u k * v j

/-- Any nonminimizing marked value controls the original pair's
archimedean height, with the same factor `2*M` as in the paper. -/
theorem split_nonminimum_height {d : ℕ} {a c M : ℤ}
    (u v : Fin d → ℤ) (hu : ∀ j, |u j| ≤ M) (hv : ∀ j, |v j| ≤ M)
    {j k : Fin d} (hdet : u j * v k - u k * v j ≠ 0)
    (hmin : |u j*a+v j*c| ≤ |u k*a+v k*c|) :
    max |a| |c| ≤ 2*M*|u k*a+v k*c| := by
  change splitDet u v j k ≠ 0 at hdet
  let A := splitValue a c u v j
  let B := splitValue a c u v k
  let Δ := splitDet u v j k
  have hΔ : 1 ≤ |Δ| := by
    have h : 0 < |Δ| := abs_pos.mpr hdet
    omega
  have heqa : Δ*a = v k*A-v j*B := by dsimp [Δ, A, B, splitDet, splitValue]; ring
  have heqc : Δ*c = u j*B-u k*A := by dsimp [Δ, A, B, splitDet, splitValue]; ring
  have hb {α β : ℤ} (hα : |α| ≤ M) (hβ : |β| ≤ M) :
      |α*A - β*B| ≤ 2*M*|B| := calc
    _ ≤ |α*A| + |β*B| := abs_sub ..
    _ = |α| * |A| + |β| * |B| := by rw [abs_mul, abs_mul]
    _ ≤ M * |B| + M * |B| := add_le_add
      (mul_le_mul hα hmin (abs_nonneg _) ((abs_nonneg α).trans hα))
      (mul_le_mul_of_nonneg_right hβ (abs_nonneg _))
    _ = _ := by ring
  have ha : |a| ≤ 2*M*|B| := calc
    _ ≤ |Δ| * |a| := le_mul_of_one_le_left (abs_nonneg _) hΔ
    _ = |v k*A-v j*B| := by rw [← abs_mul, heqa]
    _ ≤ _ := hb (hv k) (hv j)
  have hc : |c| ≤ 2*M*|B| := calc
    _ ≤ |Δ| * |c| := le_mul_of_one_le_left (abs_nonneg _) hΔ
    _ = |u k*A-u j*B| := by rw [← abs_mul, heqc, abs_sub_comm]
    _ ≤ _ := hb (hu k) (hu j)
  exact max_le ha hc

private theorem split_common_order_le_det {d : ℕ} {a c : ℤ}
    (u v : Fin d → ℤ) (primitive : IsCoprime a c) {p : ℕ} (hp : p.Prime)
    {j k : Fin d} (hj : splitValue a c u v j ≠ 0) (hk : splitValue a c u v k ≠ 0)
    (hdet : splitDet u v j k ≠ 0) :
    min ((splitValue a c u v j).natAbs.factorization p)
      ((splitValue a c u v k).natAbs.factorization p) ≤ (splitDet u v j k).natAbs.factorization p := by
  let e := min ((splitValue a c u v j).natAbs.factorization p)
    ((splitValue a c u v k).natAbs.factorization p)
  have horder (i : Fin d) (hi : splitValue a c u v i ≠ 0)
      (h : e ≤ (splitValue a c u v i).natAbs.factorization p) :
      (p : ℤ)^e ∣ splitValue a c u v i := by
    have hd := (hp.pow_dvd_iff_le_factorization (Int.natAbs_pos.mpr hi).ne').mpr h
    apply Int.natAbs_dvd_natAbs.mp
    simpa only [Int.natAbs_pow, Int.natAbs_natCast] using hd
  have hdiv := commonContact_dvd_determinant primitive
    (horder j hj (min_le_left ..)) (horder k hk (min_le_right ..))
  apply (hp.pow_dvd_iff_le_factorization (Int.natAbs_pos.mpr hdet).ne').mp
  simpa only [splitDet, Int.natAbs_pow, Int.natAbs_natCast] using
    Int.natAbs_dvd_natAbs.mpr hdiv

private theorem partial_factorization_log_le (S : Finset ℕ) (n : ℕ) :
    (∑ p ∈ S, (n.factorization p : ℝ) * Real.log p) ≤ Real.log (n : ℝ) := by
  classical
  rw [Real.log_nat_eq_sum_factorization]
  change _ ≤ ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log p
  calc
    _ ≤ ∑ p ∈ S ∪ n.primeFactors, (n.factorization p : ℝ) * Real.log p := by
      refine Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun p hp hs => ?_
      have hprime := Nat.prime_of_mem_primeFactors ((Finset.mem_union.mp hp).resolve_left hs)
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hprime.one_lt.le))
    _ = _ := by
      symm
      refine Finset.sum_subset Finset.subset_union_right fun p _ hp => ?_
      have hz : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
      simp [hz]

/-- On an arbitrary split marking, retain a maximal valuation at each
prime. All discarded logarithmic mass is paid by the determinants of
the unordered pairs of marks. -/
theorem split_discarded_contact_log {d : ℕ} {a c : ℤ} (u v : Fin d → ℤ)
    (primitive : IsCoprime a c)
    (hvalues : ∀ j, u j*a+v j*c ≠ 0)
    (hdet : ∀ j k, j ≠ k → u j*v k-u k*v j ≠ 0)
    (S : Finset ℕ) (prime : ∀ p ∈ S, p.Prime) (pivot : ℕ → Fin d)
    (maximal : ∀ p ∈ S, ∀ j, (u j*a+v j*c).natAbs.factorization p ≤
      (u (pivot p)*a+v (pivot p)*c).natAbs.factorization p) :
    (∑ p ∈ S, ((∑ j, ((u j*a+v j*c).natAbs.factorization p : ℝ)) -
      (u (pivot p)*a+v (pivot p)*c).natAbs.factorization p) * Real.log p) ≤
      ∑ jk ∈ (Finset.univ : Finset (Fin d × Fin d)).filter (fun jk => jk.1 < jk.2),
        Real.log ((u jk.1*v jk.2-u jk.2*v jk.1).natAbs : ℝ) := by
  classical
  let pairs := (Finset.univ : Finset (Fin d × Fin d)).filter (fun jk => jk.1 < jk.2)
  let order (p : ℕ) (j : Fin d) := (splitValue a c u v j).natAbs.factorization p
  let detOrder (p : ℕ) (jk : Fin d × Fin d) := (splitDet u v jk.1 jk.2).natAbs.factorization p
  have hlocal (p : ℕ) (hp : p ∈ S) :
      (∑ j, (order p j : ℝ)) - order p (pivot p) ≤ ∑ jk ∈ pairs, (detOrder p jk : ℝ) := by
    let k := pivot p
    let pair (j : Fin d) := (min j k, max j k)
    have hsum := Finset.sum_erase_add (Finset.univ : Finset (Fin d))
      (fun j => (order p j : ℝ)) (Finset.mem_univ k)
    rw [← hsum, add_sub_cancel_right]
    apply Finset.sum_le_sum_of_injOn pair
    · intro j hj l hl he
      have hs (i : Fin d) : (min i k).val + (max i k).val = i.val + k.val := by
        rcases le_total i k with h | h
        · simp [min_eq_left h, max_eq_right h]
        · simp [min_eq_right h, max_eq_left h, add_comm]
      have h1 := congrArg (fun pr : Fin d × Fin d => pr.1.val) he
      have h2 := congrArg (fun pr : Fin d × Fin d => pr.2.val) he
      change (min j k).val = (min l k).val at h1
      change (max j k).val = (max l k).val at h2
      have hj' := hs j
      have hl' := hs l
      exact Fin.ext (by omega)
    · intro jk hjk
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hjk
      have hjk := Finset.ne_of_mem_erase hj
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by
        rcases lt_or_gt_of_ne hjk with h | h
        · simpa [pair, min_eq_left h.le, max_eq_right h.le] using h
        · simpa [pair, min_eq_right h.le, max_eq_left h.le] using h⟩
    · intro j hj
      have hjk := Finset.ne_of_mem_erase hj
      have hm : order p j ≤ order p k := maximal p hp j
      have hp' := prime p hp
      have hbound : order p j ≤ detOrder p (pair j) := by
        rcases lt_or_gt_of_ne hjk with h | h
        · simpa only [pair, min_eq_left h.le, max_eq_right h.le, detOrder, order,
            min_eq_left hm] using split_common_order_le_det u v primitive hp'
              (hvalues j) (hvalues k) (hdet j k hjk)
        · simpa only [pair, min_eq_right h.le, max_eq_left h.le, detOrder, order,
            min_eq_right hm] using split_common_order_le_det u v primitive hp'
              (hvalues k) (hvalues j) (hdet k j hjk.symm)
      exact_mod_cast hbound
    · intro jk _ _
      positivity
  calc
    _ ≤ ∑ p ∈ S, (∑ jk ∈ pairs, (detOrder p jk : ℝ)) * Real.log p :=
      Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (hlocal p hp)
        (Real.log_nonneg (by exact_mod_cast (prime p hp).one_lt.le))
    _ = ∑ jk ∈ pairs, ∑ p ∈ S, (detOrder p jk : ℝ) * Real.log p := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
    _ ≤ _ := Finset.sum_le_sum fun jk _ => partial_factorization_log_le S _

/-- The normalized saving for arbitrary split-marking cardinality.
The contact loss uses `(r+1)/E = ε`. The argument applies after the
real-place and determinant errors have been bounded by `H/(1000*w)`. -/
theorem split_contact_saving {A d w H Wx mass R L : ℝ}
    (hd : 3 ≤ d) (hw : 1 ≤ w) (hH : 0 < H) (hA : 1000*w*(d+1) ≤ A)
    (hwx : H - H/(1000*w) ≤ Wx) (hwx' : Wx ≤ 3*H)
    (hmass : 0 ≤ mass) (hmass' : mass ≤ (d+1)*H)
    (hmarg : H/w - H/(1000*w) ≤ mass - R - Wx)
    (hupper : L ≤ A*mass) :
    let ε := 1/(1000*w*(d+1))
    mass - R - ε*mass - (ε+1/A)*mass ≤ L/A →
      A ≤ L/H ∧ L/H ≤ (d+1)*A ∧ (1+ε)*A*(Wx/H) + A/(2*w) ≤ L/H := by
  intro ε hlower
  let u := H/(1000*w)
  have hw₀ : 0 < w := by linarith
  have hd₀ : 0 < d+1 := by linarith
  have hea : 0 < 1000*w*(d+1) := by positivity
  have hA₀ : 0 < A := hea.trans_le hA
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hmul : ε*((d+1)*H) = u := by dsimp [ε,u]; field_simp
  have hcost : ε*mass ≤ u := (mul_le_mul_of_nonneg_left hmass' hε).trans_eq hmul
  have hrecip : 1/A ≤ ε := one_div_le_one_div_of_le hea hA
  have hcost' : (ε+1/A)*mass ≤ 2*u := by
    have h := mul_le_mul_of_nonneg_right hrecip hmass
    linarith only [h, hcost]
  have hwxb : Wx ≤ (d+1)*H := hwx'.trans
    (mul_le_mul_of_nonneg_right (by linarith only [hd]) hH.le)
  have hcost'' : ε*Wx ≤ u := (mul_le_mul_of_nonneg_left hwxb hε).trans_eq hmul
  have hu₁ : H/w = 1000*u := by dsimp [u]; field_simp
  have hu₂ : H/(2*w) = 500*u := by dsimp [u]; field_simp; ring
  rw [hu₁, show H/(1000*w) = u from rfl] at hmarg
  have hsaving : (1+ε)*Wx + H/(2*w) ≤ L/A := by
    rw [hu₂, add_mul, one_mul]
    linarith only [hmarg, hlower, hcost, hcost', hcost'', hu]
  have hu₃ : u ≤ H := by
    dsimp [u]
    exact (div_le_iff₀ (by positivity)).mpr
      (le_mul_of_one_le_right hH.le (by linarith only [hw]))
  have hWx₀ : 0 ≤ Wx := sub_nonneg.mpr hu₃ |>.trans hwx
  have hlow : H ≤ L/A := by
    rw [hu₂, add_mul, one_mul] at hsaving
    have h : 0 ≤ ε*Wx := mul_nonneg hε hWx₀
    exact (show H ≤ Wx + ε*Wx + 500*u by linarith only [hwx,h,hu]).trans hsaving
  refine ⟨(le_div_iff₀ hH).mpr ?_, (div_le_iff₀ hH).mpr ?_, (le_div_iff₀ hH).mpr ?_⟩
  · simpa only [mul_comm A H] using (le_div_iff₀ hA₀).mp hlow
  · exact hupper.trans (by
      rw [mul_comm (d+1) A, mul_assoc]
      exact mul_le_mul_of_nonneg_left hmass' hA₀.le)
  · have he : ((1+ε)*A*(Wx/H) + A/(2*w))*H = ((1+ε)*Wx + H/(2*w))*A := by
      field_simp
    rw [he]
    exact (le_div_iff₀ hA₀).mp hsaving

end RadicalMultiplicity
