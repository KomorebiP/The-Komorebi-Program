import RadicalMultiplicity.SplitContactPatterns

/-! Integral determinant-one charts for split marked forms. -/

namespace RadicalMultiplicity

set_option autoImplicit false

/-- A primitive row admits a determinant-one complement inside the same
coefficient box. Reduce one Bézout coefficient modulo the other entry. -/
theorem split_bounded_complement {u v M : ℤ} (hM : 1 ≤ M)
    (hu : |u| ≤ M) (hv : |v| ≤ M) (hcop : IsCoprime u v) :
    ∃ b c : ℤ, u*c-v*b = 1 ∧ |b| ≤ M ∧ |c| ≤ M := by
  obtain ⟨x,y,hxy⟩ := hcop
  by_cases hu₀ : u = 0
  · subst u
    have h : v*y = 1 := by simpa [mul_comm] using hxy
    have hy : |v| * |y| = 1 := by rw [← abs_mul,h,abs_one]
    have hv₁ : 1 ≤ |v| := by
      have h' : v ≠ 0 := by intro hz; simp [hz] at h
      have := abs_pos.mpr h'
      omega
    refine ⟨-y,0,by simp [h],?_,by simpa using (show 0 ≤ M by omega)⟩
    rw [abs_neg]
    exact (calc |y| ≤ |v| * |y| := le_mul_of_one_le_left (abs_nonneg _) hv₁
                _ = 1 := hy).trans hM
  by_cases hv₀ : v = 0
  · subst v
    have h : u*x = 1 := by simpa [mul_comm] using hxy
    have hx : |u| * |x| = 1 := by rw [← abs_mul,h,abs_one]
    have hu₁ : 1 ≤ |u| := by have := abs_pos.mpr hu₀; omega
    refine ⟨0,x,by simp [h],by simpa using (show 0 ≤ M by omega),?_⟩
    exact (calc |x| ≤ |u| * |x| := le_mul_of_one_le_left (abs_nonneg _) hu₁
                _ = 1 := hx).trans hM
  let c := x%v
  let b := -(y+u*(x/v))
  have hc₀ : 0 ≤ c := Int.emod_nonneg x hv₀
  have hc : |c| + 1 ≤ |v| := by
    rw [abs_of_nonneg hc₀]
    have h := Int.emod_lt x hv₀
    rw [← Int.abs_eq_natAbs] at h
    change c < |v| at h
    omega
  have ht : u*c-v*b = 1 := calc
    _ = (x%v+x/v*v)*u+y*v := by dsimp only [c,b]; ring
    _ = 1 := by rw [Int.emod_add_ediv_mul, hxy]
  have hu₁ : 1 ≤ |u| := by have := abs_pos.mpr hu₀; omega
  have hab : |v| * |b| ≤ |u| * |v| := calc
    _ = |u*c-1| := by rw [← abs_mul, show v*b=u*c-1 by linarith only [ht]]
    _ ≤ |u*c| + |1| := abs_sub ..
    _ = |u| * |c| + 1 := by rw [abs_mul,abs_one]
    _ ≤ |u| * (|c| + 1) := by rw [mul_add,mul_one]; linarith only [hu₁]
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (abs_nonneg _)
  have hvpos := abs_pos.mpr hv₀
  have hb : |b| ≤ |u| := le_of_mul_le_mul_left (by rwa [mul_comm |v| |u|]) hvpos
  exact ⟨b,c,ht,hb.trans hu,
    (show |c| ≤ |v| by omega).trans hv⟩

namespace SplitMarking

variable {d M : ℕ} (B : SplitMarking d M)

/-- The selected first row is a marked form, and the second row is its
bounded integral complement. -/
noncomputable def chart (hM : 1 ≤ M) (j : Fin d) : Bool → Bool → ℤ
  | false, false => B.u j
  | false, true => B.v j
  | true, false => (split_bounded_complement (by exact_mod_cast hM)
      (B.u_bound j) (B.v_bound j) (B.primitive j)).choose
  | true, true => (split_bounded_complement (by exact_mod_cast hM)
      (B.u_bound j) (B.v_bound j) (B.primitive j)).choose_spec.choose

theorem chart_det (hM : 1 ≤ M) (j : Fin d) :
    let T := B.chart hM j
    T false false*T true true - T false true*T true false = 1 :=
  (split_bounded_complement (by exact_mod_cast hM) (B.u_bound j)
    (B.v_bound j) (B.primitive j)).choose_spec.choose_spec.1

theorem chart_bound (hM : 1 ≤ M) (j : Fin d) (a b : Bool) : |B.chart hM j a b| ≤ (M:ℤ) := by
  cases a <;> cases b
  · exact B.u_bound j
  · exact B.v_bound j
  · exact (split_bounded_complement (by exact_mod_cast hM) (B.u_bound j)
      (B.v_bound j) (B.primitive j)).choose_spec.choose_spec.2.1
  · exact (split_bounded_complement (by exact_mod_cast hM) (B.u_bound j)
      (B.v_bound j) (B.primitive j)).choose_spec.choose_spec.2.2

private def adj (T : Bool → Bool → ℤ) : Bool → Bool → ℤ
  | false, false => T true true
  | false, true => -T false true
  | true, false => -T true false
  | true, true => T false false

/-- A marked form together with its complement, expressed in the fixed
chart of a possibly different marked form. -/
noncomputable def chartRows (hM : 1 ≤ M) (j k : Fin d) (a b : Bool) : ℤ :=
  B.chart hM k a false * adj (B.chart hM j) false b +
    B.chart hM k a true * adj (B.chart hM j) true b

theorem chartRows_det (hM : 1 ≤ M) (j k : Fin d) :
    let S := B.chartRows hM j k
    S false false*S true true-S false true*S true false = 1 := by
  intro S
  calc
    _ = (B.chart hM j false false*B.chart hM j true true -
          B.chart hM j false true*B.chart hM j true false) *
        (B.chart hM k false false*B.chart hM k true true -
          B.chart hM k false true*B.chart hM k true false) := by
      dsimp only [S, chartRows, adj]
      ring
    _ = _ := by rw [B.chart_det hM j, B.chart_det hM k]; rfl

theorem chartRows_bound (hM : 1 ≤ M) (j k : Fin d) (a b : Bool) :
    |B.chartRows hM j k a b| ≤ 2*(M:ℤ)^2 := by
  have h (a b : Bool) : |adj (B.chart hM j) a b| ≤ (M:ℤ) := by
    cases a <;> cases b <;> simpa only [adj,abs_neg] using B.chart_bound hM j _ _
  unfold chartRows
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  calc
    _ ≤ (M:ℤ)*M+(M:ℤ)*M := add_le_add
      (mul_le_mul (B.chart_bound hM k a false) (h false b) (abs_nonneg _) (by positivity))
      (mul_le_mul (B.chart_bound hM k a true) (h true b) (abs_nonneg _) (by positivity))
    _ = _ := by ring

end SplitMarking

namespace SplitPoint

variable {d M : ℕ} {B : SplitMarking d M}

/-- The actual pair in the chosen determinant-one chart. -/
noncomputable def chartValue (hM : 1 ≤ M) (x : SplitPoint B) (j : Fin d) (a : Bool) : ℤ :=
  B.chart hM j a false*x.a+B.chart hM j a true*x.c

theorem chartValue_mark (hM : 1 ≤ M) (x : SplitPoint B) (j : Fin d) :
    x.chartValue hM j false = x.value j := rfl

theorem chartRows_eval (hM : 1 ≤ M) (x : SplitPoint B) (j k : Fin d) :
    B.chartRows hM j k false false*x.chartValue hM j false +
      B.chartRows hM j k false true*x.chartValue hM j true = x.value k := by
  let T := B.chart hM j
  have ht : T false false*T true true-T false true*T true false = 1 := B.chart_det hM j
  calc
    _ = (T false false*T true true-T false true*T true false)*x.value k := by
      rw [← chartValue_mark hM x k]
      dsimp only [SplitMarking.chartRows, SplitMarking.adj, chartValue, T]
      ring
    _ = _ := by rw [ht,one_mul]

/-- The integral target coordinates after independently scaling the pairs. -/
noncomputable def scaledChart {r : ℕ} (hM : 1 ≤ M) (x : Fin r → SplitPoint B)
    (chart : Fin r → Fin d) (q : Fin r → ℕ) : Fin r ⊕ Fin r → ℤ :=
  Sum.elim (fun i => (q i:ℤ)*(x i).chartValue hM (chart i) false)
    (fun i => (q i:ℤ)*(x i).chartValue hM (chart i) true)

end SplitPoint

#print axioms split_bounded_complement
#print axioms SplitPoint.chartRows_eval

end RadicalMultiplicity
