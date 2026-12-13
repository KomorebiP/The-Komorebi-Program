import FiniteProbes
import OAI.NumberTheory.ABC.Split.DisplacementEncoding
import OAI.NumberTheory.ABC.Split.Pairing
import OAI.NumberTheory.ABC.Witt.JetInverse
import OAI.NumberTheory.EffectiveVojta.Obstruction.AmplifiedAgreement

/-! Certificate at the full agreement radius when the common
polynomial has nonzero target value. The displacement encoding
follows the pinned OpenAI power-splitting proof. -/

namespace RadicalMultiplicity

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Split OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.Transcendence.PolyAction MvPolynomial

noncomputable section

variable {σ ι K : Type} {p s : ℕ} [Fact p.Prime] [NeZero s] [Field K] [CharP K p] [Fintype σ] [DecidableEq σ]

omit [Fintype σ] [DecidableEq σ] in
private theorem finiteProbe_pair_cast (u : σ → ℤ) (h : MvPolynomial σ ℤ)
    (I m : σ →₀ ℕ) :
    let zw (j : σ) : W p s (K) := u j
    let x := center zw
    let h' := map (Int.castRingHom (K)) h
    C (σ := σ × Fin s)
        (Int.castRingHom (K) (coeff m (translate u (h * monomial I 1)))) =
      coeff m (ordShift x (ordinary h') * ordShift x (monomial I 1)) := by
  intro zw x h'
  have hx : Int.castRingHom (K) ∘ u = x := by
    funext j
    simp only [Function.comp_apply, Int.coe_castRingHom, x, center, zw, map_intCast]
    let primeField : ZMod p →+* K := ZMod.castHom (dvd_refl p) K
    simpa only [map_pow,map_intCast] using
      (congrArg primeField (ZMod.pow_card_pow (n := s-1) (u j : ZMod p))).symm
  rw [← coeff_map, ← coeff_ordinary, map_translate, hx, ordinary_translate]
  rw [map_mul (map (Int.castRingHom (K))), map_monomial, map_one,
    map_mul ordinary, ordinary_monomial, map_one, map_mul]

omit [Fintype σ] [DecidableEq σ] in
private theorem finiteProbe_move_base (q : MvPolynomial σ ℤ) (T : ℕ) :
    (aeval (basePow p s) (map (algebraMap ℤ (K)) q)) ^ T =
      aeval (fun i => (X (i, 0) : WP σ s (K))) q ^ (T * p ^ (s - 1)) := by
  rw [mul_comm T, pow_mul, ← iterateFrobenius_def, map_aeval, aeval_map_algebraMap,
    aeval_eq_eval₂Hom]
  rw [show RingHom.comp _ _ = algebraMap ℤ (WP σ s (K)) from Subsingleton.elim ..]
  rfl

private theorem finiteProbe_encode {T J : ℕ} {E b : ℝ} {R : WP σ s (K)}
    (q : MvPolynomial σ ℤ) (hM : Deg (wt p) (b * (T * P p s)) R)
    (hE : Deg (energy p) (E * (T * P p s)) R)
    (hf : Fintype.card σ ≤ T) (hj : 2*J ≤ T) :
    DisplacementEncoded p (2*J) (map (algebraMap ℤ (K)) (q ^ (T - 2*J)))
      ((E + 2) * (T * P p s)) ⌈b * T + 2*J*q.totalDegree⌉₊
      (C (aeval (fun i => X (i, 0)) q ^ (T * p ^ (s - 1)) * R)) := by
  let n := q.totalDegree
  have hd : (map (algebraMap ℤ (K)) q).totalDegree ≤ n :=
    Finset.sup_mono (support_map_subset ..)
  have hw : E * (T * P p s) + Fintype.card σ * P p s + P p s * ↑(2*J) ≤
      (E + 2) * (T * P p s) := by
    have := @P_nonneg p s
    linear_combination
      (P p s) * ((Nat.cast_le (α := ℝ)).mpr hf) +
      (P p s) * ((Nat.cast_le (α := ℝ)).mpr hj)
  have h := displacementEncoded_prod (b := fun _ : Unit => T) (n := fun _ => n)
    (M := b*T + T*n) (fun _ => hd)
    (by rw [Fintype.sum_unique, add_sub_cancel_right, mul_assoc]; exact hM) hE hw
  have he : b*T + T*n - ↑((T - 2*J) * n) = b*T + 2*J*n := by
    rw [Nat.cast_mul, Nat.cast_sub hj]; push_cast; ring
  rw [map_pow]
  simpa only [Fintype.prod_unique, Fintype.sum_unique, he, finiteProbe_move_base] using h

/-- Certify the actual supported blocks from common jets and a
nonzero target value. Each block's prescribed row degree pays for
its displacement encoding and the normalization monomials. -/
theorem finiteProbe_certificate
    {T J : ℕ} {E d : ℝ} {z : ι → σ → ℤ} (target : ι) (hf : Fintype.card σ ≤ T)
    (hj : 2*J ≤ T) (hr : d < P p s * (J+1)) (m₀ : MvPolynomial σ ℤ)
    (b rate : Bool → ℝ)
    (rows : ∀ a, ⌈b a*T + 2*J*(if a then m₀ else 1).totalDegree⌉₊+J ≤
      finiteProbeDegree m₀ T J rate a) :
    let zw (i : ι) (t : σ) : W p s (K) := z i t
    ∀ Φ : WP σ s (K), waeval (zw target) Φ ≠ 0 →
    (∀ a, ∃ R : WP σ s (K),
      Deg (wt p) (b a * (T * P p s)) R ∧ Deg (energy p) (E * (T * P p s)) R ∧
      ∀ i, Jet (zw i) d
        (aeval (fun j => X (j,0)) (if a then m₀ else 1) ^ (T * p^(s-1)) * R) Φ) →
    HasCert zw
      (fun i a => (finiteProbeBlock (finiteProbeDegree m₀ T J rate)
        (finiteProbeMultiplier m₀ T J) (z i) a J).map Int.cast)
      false target ((E+2)*(T*P p s)+d) d := by
  classical
  intro zw Φ hu reps
  let q (a : Bool) := if a then m₀ else 1
  let H (a : Bool) : Mixed σ s (K) :=
    ordinary (map (algebraMap ℤ (K)) (q a ^ (T - 2*J)))
  let x (i : ι) := center (zw i)
  have data (a : Bool) : ∃ B : Mixed σ s (K),
      WittDeg p ((E+2)*(T*P p s)) B ∧
      B.totalDegree+J ≤ finiteProbeDegree m₀ T J rate a ∧
      ∀ i, Rect (zw i) d J (ordShift (x i) (H a * B)) (C Φ) := by
    obtain ⟨R,hM,hE,hz⟩ := reps a
    obtain ⟨B,hW,hL,hrect⟩ := finiteProbe_encode (q a) hM hE hf hj
    refine ⟨B,hW,(Nat.add_le_add_right hL J).trans (rows a),fun i => ?_⟩
    refine (hrect.rect hr (zw i)).trans ?_
    rw [ordShift_C]
    exact Rect.C (hz i)
  choose B hW hL hrect using data
  obtain ⟨V,hV,hunit⟩ := exists_jet_inverse (isUnit_iff_ne_zero.mpr hu) d
  refine hasCert_pairing x (fun i a t => if t = a then ordShift (x i) (H a) else 0)
    B (fun _ => C Φ) ?_ hW hL ?_ (normalizes_witt hV hunit _) le_rfl
  · intro i a t I m
    rw [Matrix.map_apply,finiteProbeBlock,Matrix.of_apply]
    by_cases h : t = a
    · rw [ite_eq_left h,ite_eq_left h]
      have hm : finiteProbeMultiplier m₀ T J a = q a ^ (T - 2*J) := by
        cases a <;> simp [finiteProbeMultiplier,q]
      rw [hm]
      exact finiteProbe_pair_cast (z i) (q a ^ (T - 2*J)) I.val m.val
    · rw [ite_eq_right h,ite_eq_right h,zero_mul,coeff_zero_apply,Int.cast_zero,map_zero]
  · intro i a
    simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
    rw [← map_mul]
    exact hrect a i

open OAI.NumberTheory.EffectiveVojta.Obstruction.Probe (patchPower deg_patchPower jet_patchPower)

/-- Amplify agreement at weight (P/2) to a certificate at weight
(ho TP) on the two blocks at the same integer Taylor depth. -/
theorem finiteProbe_certify_agreement
    {T : ℕ} {E ρ low extra high : ℝ} {z : ι → σ → ℤ}
    (target : ι) (hf : Fintype.card σ ≤ T) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1/2)
    (hE : 0 ≤ E) (hx : 0 ≤ extra) (hh : 0 ≤ high) (m₀ : MvPolynomial σ ℤ) (rate : Bool → ℝ)
    (hlow : low + 2*ρ*extra ≤ rate false) (hhigh : high+m₀.totalDegree ≤ rate true) :
    let J := ⌊ρ*T⌋₊
    let zw (i : ι) (t : σ) : W p s (K) := z i t
    let base : WP σ s (K) := aeval (fun j => X (j,0)) m₀
    ∀ F U : WP σ s (K),
    Deg (wt p) (low*P p s) F → Deg (wt p) ((low+extra)*P p s) (base^p^(s-1)*U) →
    Deg (wt p) (high*P p s) U →
    Deg (energy p) (E*P p s) F → Deg (energy p) (E*P p s) U →
    waeval (zw target) (base^p^(s-1)*U) ≠ 0 →
    (∀ i, Jet (zw i) (P p s/2) F (base^p^(s-1)*U)) →
    HasCert zw
      (fun i a => (finiteProbeBlock (finiteProbeDegree m₀ T J rate)
        (finiteProbeMultiplier m₀ T J) (z i) a J).map Int.cast)
      false target ((E+2+ρ)*(T*P p s)) (ρ*T*P p s) := by
  intro J zw base F U hdF hdG hdU heF heU hu hjet
  let G := base^p^(s-1)*U
  let b : Bool → ℝ := fun a => if a then high else low+2*ρ*extra
  have hP : 0 < P p s := P_pos
  have hJ : (J:ℝ) ≤ ρ*T := Nat.floor_le (by positivity)
  have hj : 2*J ≤ T := by
    exact_mod_cast (show 2*(J:ℝ) ≤ T by
      linarith only [hJ,mul_le_mul_of_nonneg_right hρ' (Nat.cast_nonneg (α := ℝ) T)])
  have hdepth : ρ*T*P p s < P p s*(J+1) := by
    rw [mul_comm (P p s)]
    exact mul_lt_mul_of_pos_right (Nat.lt_floor_add_one _) hP
  have hrow (a : Bool) :
      ⌈b a*T + 2*J*(if a then m₀ else 1).totalDegree⌉₊+J ≤ finiteProbeDegree m₀ T J rate a := by
    cases a
    · simpa [b,finiteProbeDegree,finiteProbeMultiplier] using
        Nat.ceil_mono (mul_le_mul_of_nonneg_right hlow (Nat.cast_nonneg (α := ℝ) T))
    · let n := m₀.totalDegree
      have hm : (finiteProbeMultiplier m₀ T J true).totalDegree ≤ (T-2*J)*n :=
        totalDegree_pow _ _
      apply Nat.le_sub_of_add_le
      rw [add_assoc,add_comm J,← add_assoc]
      apply Nat.add_le_add_right
      refine (Nat.add_le_add_left hm _).trans ?_
      change ⌈high*T+2*J*n⌉₊+(T-2*J)*n ≤ ⌈rate true*T⌉₊
      -- Use the integer translation of ceiling after establishing a nonnegative lower endpoint.
      have he : high*T+2*J*n+(↑((T-2*J)*n):ℝ) = (high+n)*T := by
        rw [Nat.cast_mul, Nat.cast_sub hj, Nat.cast_mul, Nat.cast_ofNat]
        ring
      rw [← Nat.ceil_add_natCast (show 0 ≤ high*T+2*J*n by positivity),he]
      exact Nat.ceil_mono (mul_le_mul_of_nonneg_right hhigh (Nat.cast_nonneg (α := ℝ) T))
  have hebase : Deg (energy p) 0 base := by
    have hz : Deg 0 0 m₀ := fun _ _ => le_of_eq (OAI.NumberTheory.ABC.Witt.weight_zero _)
    exact hz.aeval (fun i => Deg.X (by simp [energy]))
  have heG : Deg (energy p) (E*P p s) G := by
    simpa only [mul_zero,zero_add] using (hebase.pow (p^(s-1))).mul heU
  have hcut : 0 ≤ 2*ρ*T := by positivity
  have cert := finiteProbe_certificate target hf hj hdepth m₀ b rate hrow (G^T)
    (by rw [map_pow]; exact pow_ne_zero _ hu) (E := E) (by
      rintro (_ | _)
      · refine ⟨patchPower T (2*ρ*T) F G,?_,?_,fun i => ?_⟩
        · have h := deg_patchPower T (2*ρ*T) (show 0 ≤ extra*P p s by positivity) hdF
            (by simpa only [add_mul] using hdG)
          exact h.mono (by dsimp [b]; apply le_of_eq; ring)
        · exact (deg_patchPower T (2*ρ*T) le_rfl heF (by simpa using heG)).mono
            (by apply le_of_eq; ring)
        · simp only [Bool.false_eq_true,ite_false,map_one,one_pow,one_mul]
          exact (jet_patchPower T hcut (by positivity) (hjet i)).mono (by apply le_of_eq; ring)
      · refine ⟨U^T,(hdU.pow T).mono (by dsimp [b]; apply le_of_eq; ring),
          (heU.pow T).mono (by apply le_of_eq; ring),fun _ => Jet.of_eq ?_⟩
        simp only [ite_true]
        rw [mul_comm T,pow_mul,← mul_pow])
  convert cert using 1 <;> ring

#print axioms finiteProbe_certificate
#print axioms finiteProbe_certify_agreement

end
end RadicalMultiplicity
