import FiniteSplitTargetResidue
import FiniteAdditionSizing

/-! Construct the sized digit data from the bounded integer target. -/

namespace RadicalMultiplicity

open MvPolynomial
open scoped BigOperators Classical OAI.NumberTheory.Transcendence.MvPolynomialNorm

set_option autoImplicit false

set_option maxHeartbeats 2000000 in
/-- Encode the coordinates, contact divisors, quotients and Bézout
coefficients in one common digit label. The resulting label satisfies
the degree and norm requirements used by the Taylor obstruction. -/
theorem finiteSplit_encode_target {r N Z K A : ℕ} {ε H D₀ ω : ℝ}
    (hZ : 1000 ≤ Z) (hK : 0 < K) (hH : 0 < H)
    (hparts : Fintype.card (FiniteHelperPart (Fin N × Fin r) (Fin r ⊕ Fin r) N) ≤ Z^2)
    (hε : 0 ≤ ε)
    (hround : (1+ε)*(2*(r:ℝ)) ≤ (K:ℝ)/(4*ω)) (hA : 1 ≤ (A:ℝ)/(4*ω))
    (x : Fin r ⊕ Fin r → ℤ) (g : Fin N → ℕ) (y : Fin N × Fin r → ℤ)
    (h : Fin N → ℤ) (e : Fin N → Fin r → ℕ) (b : Fin N → ℕ)
    (d : Fin N → Fin r → Bool → Bool → ℤ)
    (hg : ∀ i, 0 < g i) (hb : ∑ i, b i ≤ K)
    (hsize : ∀ i, digitLogSize (finiteHelperValues g x y h i) ≤ (Z:ℝ)^4*H)
    (hW : Real.log ((∏ i, g i^b i : ℕ):ℝ) = D₀*H)
    (hsave : (1+ε)*(A:ℝ)*((∑ i, digitLogSize (x i))/H)+A/(2*ω) ≤ D₀)
    (hquot : ∀ i j, finitePairValue (d i) x (.inl j) = (g i:ℤ)^e i j*y (i,j))
    (hbez : ∑ i, h i*∏ j ∈ Finset.univ.erase i, (g j:ℤ)^b j = 1) :
    let F := K*Z^8
    let Part := FiniteHelperPart (Fin N × Fin r) (Fin r ⊕ Fin r) N
    ∃ (len : Part → ℕ) (z : FiniteDigitAxis (fun i => Fin (len i)) → ℤ),
      let order (i : Part) (j : Fin (len i)) := j.val+1
      let code := finiteDigitCode order
      let X (j : Fin r ⊕ Fin r) := code (.inl j)
      let G (i : Fin N) := code (.inr (.inl i))
      let Y (i : Fin N) (j : Fin r) := code (.inr (.inr (.inl (i,j))))
      let h' (i : Fin N) := code (.inr (.inr (.inr i)))
      let m₀ := ∏ i, (G i)^b i
      (∀ i, len i+1 ≤ F) ∧
      Fintype.card (FiniteDigitAxis (fun i => Fin (len i))) ≤ F ∧
      (∀ i, (code i).totalDegree ≤ K*Z^5) ∧
      (∀ i, eval z (X i) = x i) ∧ (∀ i, eval z (G i) = (g i:ℤ)) ∧
      (∀ j, |(z j:ℝ)|+1 ≤ 3*Real.exp (H/K)) ∧
      (m₀.totalDegree:ℝ) ≤ K*(D₀+1) ∧ ‖m₀‖ ≤ (F:ℝ)^(∑ i,b i) ∧
      D₀*H ≤ Real.log |(eval z m₀:ℝ)| ∧
      (1+ε)*(A:ℝ)*∑ j, ((X j).totalDegree:ℝ) ≤ K*(D₀-1) ∧
      (∀ i j, eval z (finiteDigit_pairCode (d i) X (.inl j)) = eval z (G i)^e i j * eval z (Y i j)) ∧
      (∑ i, eval z (h' i)*∏ j ∈ Finset.univ.erase i, eval z (G j)^b j) = 1 := by
  intro F Part
  let v := finiteHelperValues g x y h
  let base := ⌈Real.exp (H/K)⌉₊
  let len (i : Part) := Nat.log base (v i).natAbs
  let order (i : Part) (j : Fin (len i)) := j.val+1
  have hk : (0:ℝ) < K := Nat.cast_pos.mpr hK
  obtain ⟨z,_,hev,hdeg,hlog,hz⟩ := finiteDigit_encode_at_height hH hk v
  change ∀ i, eval z (finiteDigitCode order i) = v i at hev
  change ∀ i, ((finiteDigitCode order i).totalDegree:ℝ) ≤ K/H*digitLogSize (v i)+1 at hlog
  have hlen (i : Part) : len i ≤ K*Z^4 := by
    have h := (finiteDigit_log_length_at_height hH hk (v i)).trans
      (mul_le_mul_of_nonneg_left (hsize i) (div_nonneg hk.le hH.le))
    change (len i:ℝ) ≤ K/H*((Z:ℝ)^4*H) at h
    have heq : (K:ℝ)/H*((Z:ℝ)^4*H) = K*(Z:ℝ)^4 := by field_simp
    rw [heq] at h
    exact_mod_cast h
  obtain ⟨hlen',hcard⟩ := finiteTarget_digit_dimensions hZ hK hparts len hlen
  let code := finiteDigitCode order
  let X (j : Fin r ⊕ Fin r) := code (.inl j)
  let G (i : Fin N) := code (.inr (.inl i))
  let Y (i : Fin N) (j : Fin r) := code (.inr (.inr (.inl (i,j))))
  let h' (i : Fin N) := code (.inr (.inr (.inr i)))
  let m₀ := ∏ i, (G i)^b i
  have hvX (j) : eval z (X j) = x j := hev (.inl j)
  have hvG (j) : eval z (G j) = (g j:ℤ) := hev (.inr (.inl j))
  have hvY (i j) : eval z (Y i j) = y (i,j) := hev (.inr (.inr (.inl (i,j))))
  have hvh (i) : eval z (h' i) = h i := hev (.inr (.inr (.inr i)))
  have hF (i : Part) : len i+1 ≤ F := (hlen' i).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide : 5 ≤ 8)))
  have hprodD : (m₀.totalDegree:ℝ) ≤ K*(D₀+1) := by
    apply finiteTarget_base_product_degree G g b hH hg _ hW (by exact_mod_cast hb)
    intro i
    have h := hlog (.inr (.inl i))
    change ((G i).totalDegree:ℝ) ≤ K/H*digitLogSize (g i:ℤ)+1 at h
    rwa [digitLogSize_of_positive_nat (hg i)] at h
  have hnorm : ‖m₀‖ ≤ (F:ℝ)^(∑ i,b i) := finiteTarget_base_product_norm G b
    fun i => (finiteDigitCode_finNorm len (.inr (.inl i))).trans (Nat.cast_le.mpr (hF _))
  have hlog_m₀ : D₀*H ≤ Real.log |(eval z m₀:ℝ)| := by
    rw [show eval z m₀ = ((∏ i, g i^b i : ℕ):ℤ) by
      simp only [m₀,map_prod,map_pow,hvG,Nat.cast_prod,Nat.cast_pow],
      Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _),hW]
  have hXsize : (∑ i, ((X i).totalDegree:ℝ)) ≤
      K*((∑ i, digitLogSize (x i))/H)+2*(r:ℝ) := by
    calc
      _ ≤ ∑ i, (K/H*digitLogSize (x i)+1) :=
        Finset.sum_le_sum (fun i _ => hlog (.inl i))
      _ = _ := by simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
        Finset.card_univ,Fintype.card_sum,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,mul_one]; ring
  have hsave' := finiteDigit_first_budget (Nat.cast_nonneg (α := ℝ) A) hk.le hε
    hround hA hsave hXsize
  refine ⟨len,z,hF,hcard,fun i => (hdeg i).trans (hlen' i),hvX,hvG,hz,hprodD,hnorm,
    hlog_m₀,hsave',?_,?_⟩
  · intro i j
    change eval z (finiteDigit_pairCode (d i) X (.inl j)) =
      eval z (G i)^e i j * eval z (Y i j)
    simp only [finiteDigit_pairCode,finitePairValue,Sum.elim_inl,map_add,map_mul,eval_C,hvX,hvG,hvY]
    exact hquot i j
  · change (∑ i, eval z (h' i)*∏ j ∈ Finset.univ.erase i, eval z (G j)^b j) = 1
    simpa only [hvh,hvG] using hbez

#print axioms finiteSplit_encode_target

end RadicalMultiplicity
