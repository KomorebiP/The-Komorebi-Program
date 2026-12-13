import OAI.NumberTheory.ABC.Witt.JetInverse

/-! Combine the individual divisor jets by the complementary-product
Bézout identity at the integer labels. -/

namespace RadicalMultiplicity

open OAI.NumberTheory.ABC.Witt MvPolynomial

noncomputable section

variable {I σ R : Type} [Fintype I] [DecidableEq I] [CommRing R]
variable {p s : ℕ} [Fact p.Prime]

/-- The individual quotient representatives glue to a representative
divisible by the full product of the marked factors. -/
theorem finiteProbe_glue_factors {z : σ → W p s R} {r : ℝ} {f : WP σ s R}
    (g h q : I → WP σ s R)
    (factors : ∀ i, Jet z r f (g i*q i))
    (bezout : Jet z r (∑ i, h i*∏ j ∈ Finset.univ.erase i, g j) 1) :
    Jet z r f ((∏ i, g i)*(∑ i, h i*q i)) := by
  have expansion : Jet z r f (∑ i, (h i*∏ j ∈ Finset.univ.erase i, g j)*f) := by
    simpa only [one_mul,Finset.sum_mul] using (bezout.mul_right f).symm
  refine expansion.trans ((Jet.sum fun i _ => (factors i).mul_left _).trans (Jet.of_eq ?_))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.prod_erase_mul Finset.univ g (Finset.mem_univ i)]
  ring

private theorem finiteProbe_integer_frobenius_jet {K : Type} [Field K] [CharP K p]
    {z : σ → W p s K} {f : WP σ s K} {n : ℤ}
    (hn : waeval z f = n) {r : ℝ} {v : ℕ} (hr : r < (p^v:ℕ)) :
    Jet z r (f^(p^v)) n := by
  have eq : (n : WP σ s K)^(p^v) = n := by
    rw [← iterateFrobenius_def,map_intCast]
  rw [← eq,← Jet.sub_zero_iff,← sub_pow_char_pow]
  exact jet_pow_zero (by rw [map_sub,hn,map_intCast,sub_self]) hr

/-- An integer Bézout identity becomes the corresponding polynomial
identity on every jet of order below the last Witt-slot weight. -/
theorem finiteProbe_integer_bezout {K : Type} [Field K] [CharP K p]
    {z : σ → W p s K} {r : ℝ}
    (hr : r < (p^(s-1):ℕ)) (G H : I → WP σ s K) (b : I → ℕ)
    (g h : I → ℤ) (hg : ∀ i, waeval z (G i) = g i) (hh : ∀ i, waeval z (H i) = h i)
    (bezout : ∑ i, h i*∏ j ∈ Finset.univ.erase i, g j ^ b j = 1) :
    Jet z r (∑ i, (H i)^p^(s-1)*∏ j ∈ Finset.univ.erase i, ((G j)^p^(s-1))^b j) 1 := by
  let φ := algebraMap ℤ (WP σ s K)
  have gjet (i : I) : Jet z r ((G i)^p^(s-1)) (φ (g i)) :=
    finiteProbe_integer_frobenius_jet (hg i) hr
  have hjet (i : I) : Jet z r ((H i)^p^(s-1)) (φ (h i)) :=
    finiteProbe_integer_frobenius_jet (hh i) hr
  refine (Jet.sum fun i _ => (hjet i).mul (Jet.prod fun j _ => (gjet j).pow (b j))).trans
    (Jet.of_eq ?_)
  simpa only [map_sum,map_mul,map_prod,map_pow,map_one] using congrArg φ bezout

#print axioms finiteProbe_glue_factors
#print axioms finiteProbe_integer_bezout

end
end RadicalMultiplicity
