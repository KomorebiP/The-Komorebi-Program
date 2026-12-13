import RadicalMultiplicity.BelyiBezout

/-! The numerical Belyi pullback from the three-marked exceptional equation. -/

namespace RadicalMultiplicity

open scoped BigOperators
open UniqueFactorizationMonoid

set_option autoImplicit false

/-- Dividing the image coordinates by a common factor preserves the two
arithmetic inequalities used in the numerical Belyi pullback. -/
theorem belyi_normalized_log_bounds {r n e : ℕ} {U V F G : MvPolynomial (Fin 2) ℤ}
    (hn : 0 < n) (hU : U.IsHomogeneous n) (hV : V.IsHomogeneous n)
    (hG : G.IsHomogeneous e) (hG₀ : G ≠ 0)
    (hroot : ∀ x : Fin 2 → AlgebraicClosure ℚ, x ≠ 0 →
      U.eval₂ (Int.castRingHom (AlgebraicClosure ℚ)) x = 0 →
      V.eval₂ (Int.castRingHom (AlgebraicClosure ℚ)) x ≠ 0)
    {q : ℕ} (hq : 0 < q)
    (hsupport : ∀ x : Fin 2 → ℤ, x ≠ 0 → F.eval x ≠ 0 → G.eval x ≠ 0 →
      (U * V * (U - V)).eval x ≠ 0 ∧
      radical ((U * V * (U - V)).eval x).natAbs ∣ q * (F.eval x).natAbs * (G.eval x).natAbs) :
    ∃ K : ℕ, 0 < K ∧ ∀ (x : Fin r → Fin 2 → ℤ) (u v : Fin r → ℤ) (g : Fin r → ℕ),
      (∀ i, IsCoprime (x i 0) (x i 1)) →
      (∀ i, F.eval (x i) ≠ 0) → (∀ i, G.eval (x i) ≠ 0) →
      (∀ i, U.eval (x i) = (g i : ℤ) * u i) → (∀ i, V.eval (x i) = (g i : ℤ) * v i) →
      let H := ∑ i, Real.log (max (x i 0).natAbs (x i 1).natAbs : ℕ)
      (n : ℝ) * H - (r : ℝ) * Real.log K ≤ ∑ i, Real.log (max (u i).natAbs (v i).natAbs : ℕ) ∧
      Real.log ((radical (∏ i, (u i * v i * (u i - v i)).natAbs) : ℕ) : ℝ) ≤
        Real.log ((radical (∏ i, (F.eval (x i)).natAbs) : ℕ) : ℝ) +
          (e : ℝ) * H + (r : ℝ) * Real.log (coefficientL1 G) + Real.log q := by
  obtain ⟨K, hK, hheight⟩ := binary_heightSize_lower hn hU hV hroot
  refine ⟨K, hK, ?_⟩
  intro x u v g hprim hF hGx hu hv
  let size (i : Fin r) := max (x i 0).natAbs (x i 1).natAbs
  let imageSize (i : Fin r) := max (u i).natAbs (v i).natAbs
  let raw (i : Fin r) := (U * V * (U - V)).eval (x i)
  let canceled (i : Fin r) := u i * v i * (u i - v i)
  have hnz (i : Fin r) : x i 0 ≠ 0 ∨ x i 1 ≠ 0 := (hprim i).ne_zero_or_ne_zero
  have hsz (i : Fin r) : 0 < size i := (hnz i).elim
    (fun hz => (Int.natAbs_pos.mpr hz).trans_le (le_max_left ..))
    (fun hz => (Int.natAbs_pos.mpr hz).trans_le (le_max_right ..))
  have hr (i : Fin r) := hsupport (x i) (fun h => (hnz i).elim
    (fun hz => hz (congrFun h 0)) (fun hz => hz (congrFun h 1))) (hF i) (hGx i)
  have hscaled (i : Fin r) : raw i = (g i : ℤ)^3 * canceled i := by
    simp only [raw, canceled, map_mul, map_sub, hu i, hv i]
    ring
  have hcnz (i : Fin r) : canceled i ≠ 0 := fun h => (hr i).1 (show raw i = 0 by rw [hscaled, h, mul_zero])
  have hIz (i : Fin r) : 0 < imageSize i :=
    (Int.natAbs_pos.mpr (show u i ≠ 0 from fun h => hcnz i (by simp [canceled, h]))).trans_le (le_max_left ..)
  have hlog (i : Fin r) : (n : ℝ) * Real.log (size i) - Real.log K ≤ Real.log (imageSize i) := by
    have hi := Real.log_le_log (pow_pos (Nat.cast_pos.mpr (hsz i)) n)
      (show (size i : ℝ) ^ n ≤ (K : ℝ) * (imageSize i : ℝ) by
        exact_mod_cast hheight (x i) (u i) (v i) (g i) (hprim i) (hu i) (hv i))
    rw [Real.log_pow, Real.log_mul (by exact_mod_cast hK.ne') (by exact_mod_cast (hIz i).ne')] at hi
    linarith
  have hH := Finset.sum_le_sum fun (i : Fin r) (_ : i ∈ Finset.univ) => hlog i
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hH
  refine ⟨hH, ?_⟩
  apply belyi_joint_radical_log hq (fun i => (F.eval (x i)).natAbs) (fun i => (G.eval (x i)).natAbs)
    (fun i => (raw i).natAbs) (fun i => (canceled i).natAbs) size
    (fun i => Int.natAbs_pos.mpr (hF i)) (fun i => Int.natAbs_pos.mpr (hGx i))
    hsz (coefficientL1_pos hG₀) (fun i => binary_eval_natAbs_le hG (x i))
  · intro i
    exact ⟨Int.natAbs_ne_zero.mpr (hcnz i), Int.natAbs_ne_zero.mpr (hr i).1,
      Int.natAbs_dvd_natAbs.mpr ⟨_, (hscaled i).trans (mul_comm _ _)⟩⟩
  · exact fun i => (hr i).2

private def pairSize {r : ℕ} (x : PairCoordinates r → ℤ) (i : Fin r) : ℕ :=
  max (x (i, 0)).natAbs (x (i, 1)).natAbs

/-- The sum of the logarithmic heights of a tuple of primitive pairs. -/
noncomputable def tupleHeight {r : ℕ} (x : PairCoordinates r → ℤ) : ℝ :=
  ∑ i, Real.log (pairSize x i)

/-- The large-height and finite-box alternatives with the explicit cutoff
used in the manuscript. The image hypothesis is only needed away from the
extra marks. -/
theorem numericalBelyiPullback {r n d e s q K A : ℕ} {L : Type*} [Field L] [Infinite L]
    (f : ℚ →+* L) (first : Fin r) (hn : 0 < n) (hs : 0 < s) (he : e + d = n + 2)
    (hq : 0 < q) (hK : 0 < K) (hA : 0 < A)
    (images : PairCoordinates r → MvPolynomial (PairCoordinates r) ℚ)
    (hdegree : ∀ i, (images i).totalDegree ≤ n)
    (himages : ∀ i, (images i).IsWeightedHomogeneous pairWeight (n • pairWeight i))
    (hsurj : Function.Surjective fun x : PairCoordinates r → L =>
      fun i => MvPolynomial.eval x (MvPolynomial.map f (images i)))
    (target : MvPolynomial (PairCoordinates r) ℚ) (htarget : target ≠ 0)
    {targetDegrees : Fin r →₀ ℕ} (htargetD : IsSeparatelyHomogeneous target targetDegrees)
    (extra : Fin r → MvPolynomial (PairCoordinates r) ℚ)
    (hextra : ∀ i, extra i ≠ 0) (hed : ∀ i, (extra i).totalDegree ≤ e)
    (hextraD : ∀ i, (extra i).IsWeightedHomogeneous pairWeight (e • pairWeight (i, 0)))
    (eligible : (PairCoordinates r → ℤ) → Prop)
    (hrows : ∀ x, eligible x → ∀ i, x (i, 0) ≠ 0 ∨ x (i, 1) ≠ 0)
    (normalized : (PairCoordinates r → ℤ) → PairCoordinates r → ℚ)
    (scales : (PairCoordinates r → ℤ) → Fin r → ℚ)
    (himage : ∀ x, eligible x → (∀ i, MvPolynomial.eval (fun j => (x j : ℚ)) (extra i) ≠ 0) →
      (∀ i, scales x i ≠ 0) ∧ ∀ j,
        MvPolynomial.eval (fun i => (x i : ℚ)) (images j) = scales x j.1 * normalized x j)
    (R Rimage Himage : (PairCoordinates r → ℤ) → ℝ)
    (hheight : ∀ x, eligible x → (∀ i, MvPolynomial.eval (fun j => (x j : ℚ)) (extra i) ≠ 0) →
      n * tupleHeight x - r * Real.log K ≤ Himage x)
    (hrad : ∀ x, eligible x → (∀ i, MvPolynomial.eval (fun j => (x j : ℚ)) (extra i) ≠ 0) →
      Rimage x ≤ R x + e * tupleHeight x + r * Real.log A + Real.log q)
    (hcut : ∀ x, eligible x → (∀ i, MvPolynomial.eval (fun j => (x j : ℚ)) (extra i) ≠ 0) →
      Rimage x < (1 - 1 / (32 * (n : ℝ) * s)) * Himage x →
      MvPolynomial.eval (normalized x) target = 0) :
    ∃ p : MvPolynomial (PairCoordinates r) ℚ, p ≠ 0 ∧
      (∃ degrees, IsSeparatelyHomogeneous p degrees) ∧
      p.totalDegree ≤ n * target.totalDegree + r * e + (2 * (q * K * A) ^ (32 * s * r) + 1) ^ 2 ∧
      ∀ x, eligible x → R x < ((d : ℝ) - 2 - 1 / (16 * (s : ℝ))) * tupleHeight x →
        MvPolynomial.eval (fun j => (x j : ℚ)) p = 0 := by
  classical
  let cap := (q * K * A) ^ (32 * s * r)
  let fails (x : PairCoordinates r → ℤ) :=
    eligible x ∧ R x < ((d : ℝ) - 2 - 1 / (16 * (s : ℝ))) * tupleHeight x
  let loss : ℝ := 1 / (32 * (s : ℝ))
  let eps : ℝ := 1 / (32 * (n : ℝ) * s)
  have hr : 1 ≤ r := Nat.zero_lt_of_lt first.isLt
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hLoss : 0 < loss := by dsimp [loss]; positivity
  have hEps₀ : 0 ≤ eps := by dsimp [eps]; positivity
  have hEps₁ : eps ≤ 1 := by
    dsimp [eps]
    apply (div_le_one (by positivity)).mpr
    have h := mul_le_mul hn' hs' (by norm_num : (0 : ℝ) ≤ 1) (by positivity : 0 ≤ (n : ℝ))
    nlinarith
  have hscale : eps * (n : ℝ) = loss := by dsimp [eps, loss]; field_simp
  have hscale₂ : 2 * loss = 1 / (16 * (s : ℝ)) := by dsimp [loss]; field_simp; ring
  have hdeg : (e : ℝ) = (n : ℝ) + 2 - d := by
    have he' : (e : ℝ) + d = (n : ℝ) + 2 := by exact_mod_cast he
    linarith
  have hcap : 0 < cap := pow_pos (Nat.mul_pos (Nat.mul_pos hq hK) hA) _
  have hlog : loss * Real.log (cap : ℝ) = (r : ℝ) * (Real.log K + Real.log A + Real.log q) := by
    unfold cap loss
    simp only [Nat.cast_pow, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    field_simp
    ring
  obtain ⟨p, hp, hpD, hd, hv⟩ := exceptionalEquation_pullback f first images hdegree himages hsurj
    target htarget (separatelyHomogeneous_iff_weighted.mp htargetD) extra hextra hed hextraD fails (cap := cap) (by
      intro x hx
      by_cases hz : ∃ i, MvPolynomial.eval (fun j => (x j : ℚ)) (extra i) = 0
      · exact Or.inr (Or.inl hz)
      have hall : ∀ i, MvPolynomial.eval (fun j => (x j : ℚ)) (extra i) ≠ 0 := fun i h => hz ⟨i, h⟩
      by_cases hhigh : Real.log (cap : ℝ) ≤ tupleHeight x
      · left
        obtain ⟨hscale₀, heval⟩ := himage x hx.1 hall
        rw [funext heval]
        apply (eval_separatelyHomogeneous_scale_eq_zero_iff htargetD (scales x) hscale₀ (normalized x)).mpr
        apply hcut x hx.1 hall
        apply belyi_image_failure (R := R x) (d := (d : ℝ)) (G := Real.log A)
          hr hEps₀ hEps₁ hscale (Real.log_natCast_nonneg K)
          (Real.log_natCast_nonneg q) (hheight x hx.1 hall)
        · simpa only [← hdeg] using hrad x hx.1 hall
        · rw [← hlog]
          exact mul_le_mul_of_nonneg_left hhigh hLoss.le
        · simpa only [hscale₂] using hx.2
      · right; right
        have hrow := hrows x hx.1 first
        have hsz : 0 < pairSize x first := hrow.elim
          (fun hn => (Int.natAbs_pos.mpr hn).trans_le (le_max_left _ _))
          (fun hn => (Int.natAbs_pos.mpr hn).trans_le (le_max_right _ _))
        have hf : Real.log (pairSize x first : ℝ) ≤ tupleHeight x :=
          Finset.single_le_sum (f := fun i => Real.log (pairSize x i : ℝ))
            (fun i _ => Real.log_natCast_nonneg _) (Finset.mem_univ _)
        have hle : pairSize x first ≤ cap := by
          exact_mod_cast (Real.log_le_log_iff (Nat.cast_pos.mpr hsz) (Nat.cast_pos.mpr hcap)).mp
            (hf.trans (le_of_not_ge hhigh))
        exact ⟨hrow, (le_max_left ..).trans hle, (le_max_right ..).trans hle⟩)
  exact ⟨p, hp, hpD, hd, fun x hx hf => hv x ⟨hx, hf⟩⟩

private noncomputable def pairForm {r : ℕ} (i : Fin r) (P : MvPolynomial (Fin 2) ℤ) :
    MvPolynomial (PairCoordinates r) ℚ :=
  MvPolynomial.rename (Prod.mk i) (MvPolynomial.map (Int.castRingHom ℚ) P)

private theorem eval_pairForm {r : ℕ} (i : Fin r) (P : MvPolynomial (Fin 2) ℤ)
    (x : PairCoordinates r → ℤ) :
    (pairForm i P).eval (fun j => (x j : ℚ)) = (P.eval (fun j => x (i, j)) : ℚ) := by
  rw [pairForm, MvPolynomial.eval_rename_prod_mk, ← MvPolynomial.eval₂_eq_eval_map]
  exact (P.hom_eval₂ (RingHom.id ℤ) (Int.castRingHom ℚ) (fun j => x (i, j))).symm

private theorem pairForm_weighted {r D : ℕ} (i : Fin r) {P : MvPolynomial (Fin 2) ℤ}
    (hP : P.IsHomogeneous D) : (pairForm i P).IsWeightedHomogeneous pairWeight (D • pairWeight (i, 0)) := by
  classical
  intro m hm
  have hinj : Function.Injective (Prod.mk i : Fin 2 → PairCoordinates r) := fun _ _ h => congrArg Prod.snd h
  have h := MvPolynomial.mem_support_iff.mpr hm
  rw [pairForm, MvPolynomial.support_rename_of_injective hinj, Finset.mem_image] at h
  obtain ⟨u, hu, rfl⟩ := h
  have he := (hP.map (Int.castRingHom ℚ)).degree_eq_sum_deg_support hu
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index
    (h := fun (k : PairCoordinates r) (a : ℕ) => a • pairWeight k)
    (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  change (u.sum fun _ a => a • pairWeight (i, 0)) = _
  rw [Finsupp.sum, ← Finset.sum_smul]
  exact congrArg (fun t : ℕ => t • pairWeight (i, 0)) he.symm

private theorem primitiveReduction (a c : ℤ) : ∃ (g : ℕ) (u v : ℤ), 0 < g ∧
    ((a ≠ 0 ∨ c ≠ 0) → IsCoprime u v) ∧ a = (g : ℤ) * u ∧ c = (g : ℤ) * v := by
  by_cases h : a ≠ 0 ∨ c ≠ 0
  · have hg : 0 < a.gcd c := h.elim (Int.gcd_pos_of_ne_zero_left c) (fun hc =>
      Int.gcd_comm c a ▸ Int.gcd_pos_of_ne_zero_left a hc)
    obtain ⟨g, u, v, hgp, hp, hu, hv⟩ := Int.exists_gcd_one' hg
    exact ⟨g, u, v, hgp, fun _ => Int.isCoprime_iff_gcd_eq_one.mpr hp,
      hu.trans (mul_comm _ _), hv.trans (mul_comm _ _)⟩
  · push Not at h
    exact ⟨1, 0, 0, by decide, (by simp [h]), (by simp [h]), (by simp [h])⟩

/-- Instantiate the numerical pullback on primitive integral pairs for a
selected homogeneous cover and extra divisor. The exceptional equation is
the sole input from the three-marked problem. -/
theorem integralBelyiPullback {r n d e s q : ℕ} (first : Fin r)
    {U V F G : MvPolynomial (Fin 2) ℤ} (hn : 0 < n) (hs : 0 < s) (he : e+d=n+2)
    (hU : U.IsHomogeneous n) (hV : V.IsHomogeneous n) (hG : G.IsHomogeneous e) (hG₀ : G ≠ 0)
    (hroot : ∀ x : Fin 2 → AlgebraicClosure ℚ, x ≠ 0 →
      U.eval₂ (Int.castRingHom (AlgebraicClosure ℚ)) x = 0 →
      V.eval₂ (Int.castRingHom (AlgebraicClosure ℚ)) x ≠ 0)
    (hsurj : Function.Surjective (fun x : Fin 2 → AlgebraicClosure ℚ =>
      ![U.eval₂ (Int.castRingHom (AlgebraicClosure ℚ)) x,
        V.eval₂ (Int.castRingHom (AlgebraicClosure ℚ)) x]))
    (hq : 0 < q)
    (hsupport : ∀ x : Fin 2 → ℤ, x ≠ 0 → F.eval x ≠ 0 → G.eval x ≠ 0 →
      (U * V * (U - V)).eval x ≠ 0 ∧
      radical ((U * V * (U - V)).eval x).natAbs ∣ q * (F.eval x).natAbs * (G.eval x).natAbs)
    {target : MvPolynomial (PairCoordinates r) ℚ} (htarget : target ≠ 0)
    {targetDegrees : Fin r →₀ ℕ} (htargetD : IsSeparatelyHomogeneous target targetDegrees)
    (hcut : ∀ y : PairCoordinates r → ℤ, (∀ i, IsCoprime (y (i, 0)) (y (i, 1))) →
      (∀ i, y (i, 0) * y (i, 1) * (y (i, 0) - y (i, 1)) ≠ 0) →
      Real.log ((radical (∏ i : Fin r, (y (i, 0) * y (i, 1) * (y (i, 0) - y (i, 1))).natAbs) : ℕ) : ℝ)
        < (1 - 1 / (32 * (n : ℝ) * s)) * tupleHeight y →
      target.eval (fun j => (y j : ℚ)) = 0) :
    ∃ K : ℕ, 0 < K ∧ ∃ p : MvPolynomial (PairCoordinates r) ℚ, p ≠ 0 ∧
      (∃ degrees, IsSeparatelyHomogeneous p degrees) ∧
      p.totalDegree ≤ n * target.totalDegree + r * e + (2 * (q * K * coefficientL1 G) ^ (32 * s * r) + 1) ^ 2 ∧
      ∀ x : PairCoordinates r → ℤ, (∀ i, IsCoprime (x (i, 0)) (x (i, 1))) →
        (∀ i, F.eval (fun j => x (i, j)) ≠ 0) →
        Real.log ((radical (∏ i : Fin r, (F.eval (fun j => x (i, j))).natAbs) : ℕ) : ℝ) <
          ((d : ℝ) - 2 - 1 / (16 * (s : ℝ))) * tupleHeight x →
        p.eval (fun j => (x j : ℚ)) = 0 := by
  classical
  obtain ⟨K, hK, hBounds⟩ := belyi_normalized_log_bounds (r := r) hn hU hV hG hG₀ hroot hq hsupport
  let row (x : PairCoordinates r → ℤ) (i : Fin r) := fun j => x (i, j)
  let form : Fin 2 → MvPolynomial (Fin 2) ℤ := ![U, V]
  have hform (j : Fin 2) : (form j).IsHomogeneous n := by fin_cases j <;> assumption
  let images : PairCoordinates r → MvPolynomial (PairCoordinates r) ℚ := fun j => pairForm j.1 (form j.2)
  let extra := fun (i : Fin r) => pairForm i G
  let eligible (x : PairCoordinates r → ℤ) :=
    (∀ i, IsCoprime (x (i, 0)) (x (i, 1))) ∧ ∀ i, F.eval (row x i) ≠ 0
  have hrows (x) (hx : eligible x) (i) := (hx.1 i).ne_zero_or_ne_zero
  choose g u v hg hprim hu hv using fun (x : PairCoordinates r → ℤ) (i : Fin r) =>
    primitiveReduction (U.eval (row x i)) (V.eval (row x i))
  let y (x : PairCoordinates r → ℤ) (j : PairCoordinates r) : ℤ := ![u x j.1, v x j.1] j.2
  let radF (x : PairCoordinates r → ℤ) :=
    Real.log ((radical (∏ i : Fin r, (F.eval (row x i)).natAbs) : ℕ) : ℝ)
  let radY (x : PairCoordinates r → ℤ) :=
    Real.log ((radical (∏ i : Fin r, (u x i * v x i * (u x i - v x i)).natAbs) : ℕ) : ℝ)
  have hnz (x) (hx : eligible x) (i : Fin r) : row x i ≠ 0 := fun h =>
    (hrows x hx i).elim (fun h' => h' (congrFun h 0)) (fun h' => h' (congrFun h 1))
  have hOff (x) (h : ∀ i, (extra i).eval (fun j => (x j : ℚ)) ≠ 0) (i : Fin r) : G.eval (row x i) ≠ 0 := by
    intro hz
    apply h i
    change (pairForm i G).eval (fun j => (x j : ℚ)) = 0
    rw [eval_pairForm]
    exact_mod_cast hz
  have hY (x) (hx : eligible x) (ho : ∀ i, G.eval (row x i) ≠ 0) (i : Fin r) :
      u x i * v x i * (u x i - v x i) ≠ 0 := by
    intro hz
    apply (hsupport (row x i) (hnz x hx i) (hx.2 i) (ho i)).1
    simp only [map_mul, map_sub, hu x i, hv x i]
    calc
      _ = (g x i : ℤ)^3 * (u x i * v x i * (u x i - v x i)) := by ring
      _ = 0 := by rw [hz, mul_zero]
  have himageD (j : PairCoordinates r) := pairForm_weighted j.1 (hform j.2)
  have hdeg (j : PairCoordinates r) : (images j).totalDegree ≤ n :=
    (MvPolynomial.totalDegree_rename_le _ _).trans ((hform j.2).map _).totalDegree_le
  have hsurj' : Function.Surjective fun x : PairCoordinates r → AlgebraicClosure ℚ =>
      fun j => ((images j).map (algebraMap ℚ (AlgebraicClosure ℚ))).eval x := by
    intro z
    choose a ha using fun i : Fin r => hsurj (fun j => z (i, j))
    refine ⟨fun j => a j.1 j.2, funext fun j => ?_⟩
    have hj : (algebraMap ℚ (AlgebraicClosure ℚ)).comp (Int.castRingHom ℚ) =
        Int.castRingHom (AlgebraicClosure ℚ) := by ext z; simp
    change ((pairForm j.1 (form j.2)).map _).eval _ = _
    rw [pairForm, MvPolynomial.map_rename, MvPolynomial.map_map, hj,
      MvPolynomial.eval_rename_prod_mk, ← MvPolynomial.eval₂_eq_eval_map]
    rcases j with ⟨i, j⟩
    fin_cases j
    · exact congrFun (ha i) (0 : Fin 2)
    · exact congrFun (ha i) (1 : Fin 2)
  have hxne (i : Fin r) : extra i ≠ 0 := by
    intro hz
    apply hG₀
    apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    apply MvPolynomial.rename_injective (Prod.mk i) (fun _ _ h => congrArg Prod.snd h)
    rw [map_zero, map_zero]
    exact hz
  have hxd (i : Fin r) : (extra i).totalDegree ≤ e :=
    (MvPolynomial.totalDegree_rename_le _ _).trans (hG.map _).totalDegree_le
  have hxd' (i : Fin r) := pairForm_weighted i hG
  obtain ⟨p, hp, hpD, hd, hpval⟩ := numericalBelyiPullback (algebraMap ℚ (AlgebraicClosure ℚ)) first
    hn hs he hq hK (coefficientL1_pos hG₀) images hdeg himageD hsurj' target htarget htargetD extra hxne hxd hxd'
    eligible hrows (fun x j => (y x j : ℚ)) (fun x i => (g x i : ℚ)) (by
      intro x hx ho
      refine ⟨fun i => by exact_mod_cast (hg x i).ne', ?_⟩
      intro j
      change (pairForm j.1 (form j.2)).eval _ = _
      rw [eval_pairForm]
      rcases j with ⟨i, j⟩
      fin_cases j
      · exact_mod_cast hu x i
      · exact_mod_cast hv x i) radF radY (fun x => tupleHeight (y x))
    (fun x hx ho => (hBounds (row x) (u x) (v x) (g x) hx.1 hx.2 (hOff x ho) (hu x) (hv x)).1)
    (fun x hx ho => (hBounds (row x) (u x) (v x) (g x) hx.1 hx.2 (hOff x ho) (hu x) (hv x)).2) (by
      intro x hx ho hlt
      apply hcut (y x) ?_ (hY x hx (hOff x ho)) hlt
      intro i
      apply hprim x i
      by_contra! hz
      exact (hsupport (row x i) (hnz x hx i) (hx.2 i) (hOff x ho i)).1 (by simp [map_mul, hz.1]))
  exact ⟨K, hK, p, hp, hpD, hd, fun x hx hm => hpval x ⟨hx, hm⟩⟩

end RadicalMultiplicity
