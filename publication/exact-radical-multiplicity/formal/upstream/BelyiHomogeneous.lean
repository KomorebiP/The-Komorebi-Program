import Belyi.NoncriticalP1.Main
import RadicalMultiplicity.HomogeneousCover
import RadicalMultiplicity.PolynomialHurwitz
import RadicalMultiplicity.BelyiTransfer
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Algebra.Polynomial.Lifts

/-! Homogeneous rational forms for the elementary-map Belyi construction. -/

namespace RadicalMultiplicity

open Belyi.NoncriticalP1 MvPolynomial

noncomputable section

private abbrev Forms := Fin 2 → MvPolynomial (Fin 2) ℚ

private def evalForms (p : Forms) (x : Fin 2 → Qbar) (i : Fin 2) : Qbar :=
  (p i).eval₂ (algebraMap ℚ Qbar) x

private theorem evalForms_eq (p : Forms) (x : Fin 2 → Qbar) :
    evalForms p x = fun i => (map (algebraMap ℚ Qbar) (p i)).eval x :=
  funext fun i => eval₂_eq_eval_map _ x (p i)

private def representative : Pt → Fin 2 → Qbar
  | none => ![1, 0]
  | some z => ![z, 1]

private theorem representative_ne_zero (z : Pt) : representative z ≠ 0 := by
  cases z with
  | none => exact fun h => one_ne_zero (congrFun h 0)
  | some z => exact fun h => one_ne_zero (congrFun h 1)

private theorem projective_representative (z : Pt) :
    projectiveCoordinate (representative z) = z := by
  cases z <;> simp [representative, projectiveCoordinate]

private theorem evalForms_scale {p : Forms} {n : ℕ} (hp : ∀ i, (p i).IsHomogeneous n)
    (c : Qbar) (x : Fin 2 → Qbar) (i : Fin 2) :
    evalForms p (fun j => c * x j) i = c ^ n * evalForms p x i := by
  simpa only [evalForms, eval_map] using
    eval_homogeneous_scale ((hp i).map (algebraMap ℚ Qbar)) x c

private def elementaryForms : ElemMap → Forms
  | .mob a b c d _ => ![C a * X 0 + C b * X 1, C c * X 0 + C d * X 1]
  | .poly p _ => p.toTupleMvPolynomial

private theorem elementaryForms_degree (h : ElemMap) (i : Fin 2) :
    (elementaryForms h i).IsHomogeneous h.degree := by
  cases h with
  | mob a b c d hdet =>
    fin_cases i
    · exact ((isHomogeneous_X ℚ 0).C_mul a).add ((isHomogeneous_X ℚ 1).C_mul b)
    · exact ((isHomogeneous_X ℚ 0).C_mul c).add ((isHomogeneous_X ℚ 1).C_mul d)
  | poly p hp => exact p.isHomogeneous_toTupleMvPolynomial i

private theorem linearForms_ne_zero {a b c d : Qbar} (hdet : a * d - b * c ≠ 0)
    {x : Fin 2 → Qbar} (hx : x ≠ 0) :
    ![a * x 0 + b * x 1, c * x 0 + d * x 1] ≠ 0 := by
  intro hz
  have h0 : a * x 0 + b * x 1 = 0 := congrFun hz 0
  have h1 : c * x 0 + d * x 1 = 0 := congrFun hz 1
  apply hx
  funext i
  fin_cases i
  · exact (mul_eq_zero.mp (show (a * d - b * c) * x 0 = 0 by linear_combination d * h0 - b * h1)).resolve_left hdet
  · exact (mul_eq_zero.mp (show (a * d - b * c) * x 1 = 0 by linear_combination a * h1 - c * h0)).resolve_left hdet

private theorem elementaryForms_representative (h : ElemMap) (z : Pt) :
    evalForms (elementaryForms h) (representative z) ≠ 0 ∧
      projectiveCoordinate (evalForms (elementaryForms h) (representative z)) = h.apply z := by
  cases h with
  | mob a b c d hdet =>
    let x := representative z
    have he : evalForms (elementaryForms (.mob a b c d hdet)) x =
        ![(a : Qbar) * x 0 + (b : Qbar) * x 1, (c : Qbar) * x 0 + (d : Qbar) * x 1] := by
      funext i
      fin_cases i <;> simp [elementaryForms, evalForms, eq_ratCast]
    change evalForms (elementaryForms (.mob a b c d hdet)) x ≠ 0 ∧ _
    simp only [← show x = representative z from rfl, he]
    refine ⟨linearForms_ne_zero (by exact_mod_cast hdet) (representative_ne_zero z), ?_⟩
    cases z with
    | none =>
      by_cases hc : c = 0 <;> simp [x, representative, projectiveCoordinate, ElemMap.apply_mob_none, hc]
    | some z => simp [x, representative, projectiveCoordinate, ElemMap.apply_mob_some]
  | poly p hp =>
    cases z with
    | none =>
      have he : evalForms (elementaryForms (.poly p hp)) (representative none) =
          ![(p.leadingCoeff : Qbar), 0] := by
        funext i
        fin_cases i
        · change (p.homogenize p.natDegree).eval₂ (algebraMap ℚ Qbar) ![1, 0] =
            (p.leadingCoeff : Qbar)
          rw [eval₂_eq_eval_map, ← Polynomial.homogenize_map, eval_homogenize_infinity, Polynomial.coeff_map]
          exact eq_ratCast (algebraMap ℚ Qbar) _
        · simp [evalForms, elementaryForms, Polynomial.toTupleMvPolynomial, representative, zero_pow hp.ne']
      rw [he]
      refine ⟨fun hz => ?_, by simp [projectiveCoordinate]⟩
      have hz₀ : (p.leadingCoeff : Qbar) = 0 := congrFun hz 0
      exact (Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.ne_zero_of_natDegree_gt hp)) (by exact_mod_cast hz₀)
    | some z =>
      have he : evalForms (elementaryForms (.poly p hp)) (representative (some z)) =
          ![Polynomial.aeval z p, 1] := by
        funext i
        fin_cases i
        · exact Polynomial.aeval_homogenize_of_eq_one le_rfl _ rfl
        · simp [evalForms, elementaryForms, Polynomial.toTupleMvPolynomial, representative]
      rw [he]
      exact ⟨(fun hz => one_ne_zero (congrFun hz 1)), by simp [projectiveCoordinate]⟩

private theorem elementaryForms_lift (h : ElemMap) (x : Fin 2 → Qbar) (hx : x ≠ 0) :
    evalForms (elementaryForms h) x ≠ 0 ∧
      projectiveCoordinate (evalForms (elementaryForms h) x) = h.apply (projectiveCoordinate x) := by
  let z := projectiveCoordinate x
  obtain ⟨c, hc, he⟩ := exists_scale_of_projectiveCoordinate_eq (representative_ne_zero z) hx
    (projective_representative z)
  have heval : evalForms (elementaryForms h) x =
      fun i => c ^ h.degree * evalForms (elementaryForms h) (representative z) i := by
    rw [← funext he]
    exact funext (evalForms_scale (elementaryForms_degree h) c _)
  obtain ⟨hn, hp⟩ := elementaryForms_representative h z
  rw [heval, projectiveCoordinate_scale _ (pow_ne_zero _ hc)]
  exact ⟨fun hz => hn (funext fun i =>
    (mul_eq_zero.mp (congrFun hz i)).resolve_left (pow_ne_zero _ hc)), hp⟩

theorem belyiMob_injective {a b c d : ℚ} (hdet : a * d - b * c ≠ 0) :
    Function.Injective (ElemMap.mob a b c d hdet).apply := by
  let h := ElemMap.mob a b c d hdet
  intro z w heq
  let x := representative z
  let y := representative w
  obtain ⟨hx, hz⟩ := elementaryForms_representative h z
  obtain ⟨hy, hw⟩ := elementaryForms_representative h w
  obtain ⟨e, he, hscale⟩ := exists_scale_of_projectiveCoordinate_eq hx hy
    (hz.trans (heq.trans hw.symm))
  have heval (v : Fin 2 → Qbar) : evalForms (elementaryForms h) v =
      ![(a : Qbar) * v 0 + (b : Qbar) * v 1, (c : Qbar) * v 0 + (d : Qbar) * v 1] := by
    funext i
    fin_cases i <;> simp [h, elementaryForms, evalForms, eq_ratCast]
  have hxys : evalForms (elementaryForms h) (fun i => e * x i) =
      evalForms (elementaryForms h) y := by
    funext i
    rw [evalForms_scale (elementaryForms_degree h)]
    simpa only [h, ElemMap.degree, pow_one] using hscale i
  let v (i : Fin 2) := e * x i - y i
  have hdet' : (a : Qbar) * (d : Qbar) - (b : Qbar) * (c : Qbar) ≠ 0 := by exact_mod_cast hdet
  have hv : v = 0 := by
    by_contra hn
    apply linearForms_ne_zero hdet' hn
    have h₀ := congrFun hxys 0
    have h₁ := congrFun hxys 1
    simp only [heval, Matrix.cons_val_zero, Matrix.cons_val_one] at h₀ h₁
    funext i
    fin_cases i
    · change (a : Qbar) * v 0 + (b : Qbar) * v 1 = 0
      dsimp only [v]
      linear_combination h₀
    · change (c : Qbar) * v 0 + (d : Qbar) * v 1 = 0
      dsimp only [v]
      linear_combination h₁
  have hv' : (fun i => e * x i) = y := funext fun i => sub_eq_zero.mp (congrFun hv i)
  calc
    z = projectiveCoordinate x := (projective_representative z).symm
    _ = projectiveCoordinate (fun i => e * x i) := (projectiveCoordinate_scale x he).symm
    _ = projectiveCoordinate y := congrArg projectiveCoordinate hv'
    _ = w := projective_representative w

private def compositeForms : List ElemMap → Forms
  | [] => X
  | h :: hs => fun i => substitute (elementaryForms h) (compositeForms hs i)

private theorem compositeForms_degree (hs : List ElemMap) (i : Fin 2) :
    (compositeForms hs i).IsHomogeneous (degreeComp hs) := by
  induction hs with
  | nil => exact isHomogeneous_X _ _
  | cons h hs ih => exact ih.eval₂ C _ (isHomogeneous_C _) (elementaryForms_degree h)

private theorem compositeForms_lift (hs : List ElemMap) (x : Fin 2 → Qbar) (hx : x ≠ 0) :
    evalForms (compositeForms hs) x ≠ 0 ∧
      projectiveCoordinate (evalForms (compositeForms hs) x) = evalComp hs (projectiveCoordinate x) := by
  induction hs generalizing x with
  | nil =>
    have he : evalForms (compositeForms []) x = x := funext fun i => eval₂_X _ _ _
    simpa only [he, evalComp_nil, and_true] using hx
  | cons h hs ih =>
    obtain ⟨hy, he⟩ := elementaryForms_lift h x hx
    have hcomp : evalForms (compositeForms (h :: hs)) x =
        evalForms (compositeForms hs) (evalForms (elementaryForms h) x) := by
      rw [evalForms_eq (compositeForms (h :: hs)), evalForms_eq (compositeForms hs),
        evalForms_eq (elementaryForms h)]
      funext i
      change (map (algebraMap ℚ Qbar) (eval₂ C (elementaryForms h) (compositeForms hs i))).eval x = _
      rw [map_eval₂]
      exact eval_substitute (map (algebraMap ℚ Qbar) ∘ elementaryForms h) _ x
    rw [hcomp, evalComp_cons, ← he]
    exact ih _ hy

/-- The elementary Belyi cover has a homogeneous lift over the rationals,
of the exact degree of the composite, with no common geometric zero. -/
theorem exists_homogeneousBelyi (hs : List ElemMap) :
    ∃ p : Forms, (∀ i, (p i).IsHomogeneous (degreeComp hs)) ∧
      (∀ x : Fin 2 → Qbar, x ≠ 0 → evalForms p x ≠ 0 ∧
        projectiveCoordinate (evalForms p x) = evalComp hs (projectiveCoordinate x)) ∧
      Function.Surjective (evalForms p) := by
  refine ⟨compositeForms hs, compositeForms_degree hs, compositeForms_lift hs, ?_⟩
  have h := homogeneousPair_surjective (degreeComp_pos hs)
    (fun i => map (algebraMap ℚ Qbar) (compositeForms hs i))
    (fun i => (compositeForms_degree hs i).map _) _ (evalComp_surjective hs)
    (fun x hx => evalForms_eq (compositeForms hs) x ▸ compositeForms_lift hs x hx)
  intro y
  obtain ⟨x, hx⟩ := h y
  exact ⟨x, (evalForms_eq _ _).trans hx⟩

#print axioms exists_homogeneousBelyi

/-- Clear denominators of the homogeneous Belyi lift with a single scalar.
The resulting integral pair has the same degree and projective map. -/
theorem exists_integralBelyi (hs : List ElemMap) :
    ∃ q : Fin 2 → MvPolynomial (Fin 2) ℤ,
      (∀ i, (q i).IsHomogeneous (degreeComp hs)) ∧
      ∀ x : Fin 2 → Qbar, x ≠ 0 →
        evalForms (fun i => map (Int.castRingHom ℚ) (q i)) x ≠ 0 ∧
          projectiveCoordinate (evalForms (fun i => map (Int.castRingHom ℚ) (q i)) x) =
            evalComp hs (projectiveCoordinate x) := by
  obtain ⟨p, hp, hlift, _⟩ := exists_homogeneousBelyi hs
  obtain ⟨c, q, hc, hd, hq⟩ := clearHomogeneousPair p hp
  refine ⟨q, hd, fun x hx => ?_⟩
  obtain ⟨hn, he⟩ := hlift x hx
  have hc' : (c : Qbar) ≠ 0 := by exact_mod_cast hc
  have hscale : evalForms (fun i => map (Int.castRingHom ℚ) (q i)) x =
      fun i => (c : Qbar) * evalForms p x i := by
    funext i
    change (map (Int.castRingHom ℚ) (q i)).eval₂ (algebraMap ℚ Qbar) x =
      (c : Qbar) * (p i).eval₂ (algebraMap ℚ Qbar) x
    rw [hq, eval₂_mul, eval₂_C, map_intCast]
  rw [hscale, projectiveCoordinate_scale _ hc']
  exact ⟨fun hz => hn (funext fun i => (mul_eq_zero.mp (congrFun hz i)).resolve_left hc'), he⟩

#print axioms exists_integralBelyi

private theorem elem_ramIdx_pos (h : ElemMap) (z : Pt) : 0 < h.ramIdx z := by
  cases h with
  | mob => exact Nat.one_pos
  | poly p hp =>
    cases z with
    | none => exact hp
    | some z =>
      let q := p.map (algebraMap ℚ Qbar) - Polynomial.C (Polynomial.aeval z p)
      have hd : q.natDegree = p.natDegree := by simp [q]
      have hq : q ≠ 0 := by
        intro he
        rw [he, Polynomial.natDegree_zero] at hd
        exact hp.ne' hd.symm
      exact (Polynomial.rootMultiplicity_pos hq).2 (by simp [q, Polynomial.IsRoot])

private theorem comp_ramIdx_pos (hs : List ElemMap) (z : Pt) : 0 < ramIdxComp hs z := by
  induction hs generalizing z with
  | nil => exact Nat.one_pos
  | cons h hs ih => exact Nat.mul_pos (elem_ramIdx_pos h z) (ih (h.apply z))

private theorem elem_preimage_card (h : ElemMap) (A : Finset Pt)
    (crit : ∀ z, 1 < h.ramIdx z → h.apply z ∈ A) :
    ∃ B : Finset Pt, (∀ z, z ∈ B ↔ h.apply z ∈ A) ∧
      (B.card : ℤ) = (h.degree : ℤ) * ((A.card : ℤ) - 2) + 2 := by
  cases h with
  | mob a b c d hdet =>
    let g := Equiv.ofBijective (ElemMap.mob a b c d hdet).apply
      ⟨belyiMob_injective hdet, ElemMap.apply_mob_surjective hdet⟩
    refine ⟨A.map g.symm.toEmbedding, fun z => ?_, ?_⟩
    · change z ∈ A.map g.symm.toEmbedding ↔ g z ∈ A
      simp
    · simp [ElemMap.degree]
  | poly p hp =>
    let q := p.map (algebraMap ℚ Qbar)
    have hq : q.natDegree = p.natDegree := by simp [q]
    have hd : 0 < q.natDegree := hq.symm ▸ hp
    let F := polynomialPreimage q A.eraseNone
    have hcrit (x : Qbar) (hx : q.derivative.IsRoot x) : q.eval x ∈ A.eraseNone := by
      have hx' : Polynomial.aeval x p.derivative = 0 := by
        simpa [q, Polynomial.IsRoot, Polynomial.derivative_map, Polynomial.eval_map_algebraMap] using hx
      have hram := (ElemMap.one_lt_ramIdx_poly_some_iff hp x).mpr hx'
      exact Finset.mem_eraseNone.mpr (by simpa [q, Polynomial.eval_map_algebraMap] using crit (some x) hram)
    have hc := card_polynomialPreimage hd A.eraseNone hcrit
    change F.card + (q.natDegree - 1) = _ at hc
    have hmem (x : Qbar) : x ∈ F ↔ (ElemMap.poly p hp).apply (some x) ∈ A := by
      rw [mem_polynomialPreimage hd, Finset.mem_eraseNone, ElemMap.apply_poly_some]
      simp [q, Polynomial.eval_map_algebraMap]
    by_cases hnone : (none : Pt) ∈ A
    · refine ⟨F.insertNone, fun z => ?_, ?_⟩
      · cases z with
        | none => simp [hnone]
        | some x => simpa only [Finset.some_mem_insertNone] using hmem x
      · have hA : 1 ≤ A.card := Finset.card_pos.mpr ⟨none, hnone⟩
        have hh := Finset.card_eraseNone_of_mem hnone
        rw [hq] at hc
        have hc' : (F.card : ℤ) + ((p.natDegree : ℤ) - 1) =
            (p.natDegree : ℤ) * ((A.card : ℤ) - 1) := by
          have hcast : (F.card : ℤ) + ((p.natDegree - 1 : ℕ) : ℤ) =
              (p.natDegree : ℤ) * (A.eraseNone.card : ℤ) := by exact_mod_cast hc
          rwa [hh, Nat.cast_sub hp, Nat.cast_sub hA, Nat.cast_one] at hcast
        simp only [Finset.card_insertNone, Nat.cast_add, Nat.cast_one, ElemMap.degree]
        linarith
    · refine ⟨F.map Function.Embedding.some, fun z => ?_, ?_⟩
      · cases z with
        | none => simp [hnone]
        | some x => simpa using hmem x
      · have hle : p.natDegree ≤ 1 := by
          by_contra! h'
          exact hnone (crit none h')
        have hone : p.natDegree = 1 := Nat.le_antisymm hle hp
        simp only [hq, hone, Nat.sub_self, add_zero, one_mul,
          Finset.card_eraseNone_of_not_mem hnone] at hc
        simp [Finset.card_map, ElemMap.degree, hone, hc]

/-- The degree formula for the reduced preimage of a finite set containing
every critical value. This counts distinct projective points. -/
theorem belyi_preimage_card (hs : List ElemMap) (A : Finset Pt)
    (crit : ∀ z, 1 < ramIdxComp hs z → evalComp hs z ∈ A) :
    ∃ B : Finset Pt, (∀ z, z ∈ B ↔ evalComp hs z ∈ A) ∧
      (B.card : ℤ) = (degreeComp hs : ℤ) * ((A.card : ℤ) - 2) + 2 := by
  induction hs generalizing A with
  | nil => exact ⟨A, fun _ => Iff.rfl, by simp [degreeComp]⟩
  | cons h hs ih =>
    have htail (z : Pt) (hz : 1 < ramIdxComp hs z) : evalComp hs z ∈ A := by
      obtain ⟨w, rfl⟩ := h.apply_surjective z
      apply crit w
      rw [ramIdxComp_cons]
      exact hz.trans_le (by simpa using Nat.mul_le_mul_right (ramIdxComp hs (h.apply w)) (elem_ramIdx_pos h w))
    obtain ⟨B, hB, hb⟩ := ih A htail
    have hhead (z : Pt) (hz : 1 < h.ramIdx z) : h.apply z ∈ B := by
      apply (hB _).2
      apply crit z
      rw [ramIdxComp_cons]
      exact hz.trans_le (by simpa using Nat.mul_le_mul_left (h.ramIdx z) (comp_ramIdx_pos hs (h.apply z)))
    obtain ⟨C, hC, hc⟩ := elem_preimage_card h B hhead
    refine ⟨C, fun z => (hC z).trans (hB (h.apply z)), ?_⟩
    rw [hc, hb]
    simp only [degreeComp, List.map_cons, List.prod_cons, Nat.cast_mul]
    ring

/-- For a Belyi map the reduced inverse image of the three marked
points of the projective line has exactly `n + 2` points. -/
theorem belyi_three_preimages {hs : List ElemMap}
    (crit : ∀ z, 1 < ramIdxComp hs z → evalComp hs z ∈ zeroOneInf) :
    ∃ B : Finset Pt, (∀ z, z ∈ B ↔ evalComp hs z ∈ zeroOneInf) ∧
      B.card = degreeComp hs + 2 := by
  let A : Finset Pt := {none, some 0, some 1}
  have hA (z : Pt) : z ∈ A ↔ z ∈ zeroOneInf := by simp [A, zeroOneInf]
  have hcard : A.card = 3 := by simp [A]
  obtain ⟨B, hB, hb⟩ := belyi_preimage_card hs A fun z hz => (hA _).2 (crit z hz)
  refine ⟨B, fun z => (hB z).trans (hA _), ?_⟩
  rw [hcard] at hb
  norm_num at hb
  exact_mod_cast hb

#print axioms belyi_three_preimages

/-- Remove the prescribed source marks from the reduced preimage. -/
theorem belyi_extra_marks {hs : List ElemMap} (S : Finset Pt)
    (hS : ∀ z ∈ S, evalComp hs z ∈ zeroOneInf)
    (crit : ∀ z, 1 < ramIdxComp hs z → evalComp hs z ∈ zeroOneInf) :
    ∃ G : Finset Pt, (∀ z, z ∈ G ↔ evalComp hs z ∈ zeroOneInf ∧ z ∉ S) ∧
      G.card = degreeComp hs + 2 - S.card := by
  obtain ⟨B, hB, hcard⟩ := belyi_three_preimages crit
  have hsub : S ⊆ B := fun z hz => (hB z).mpr (hS z hz)
  refine ⟨B \ S, fun z => ?_, ?_⟩
  · rw [Finset.mem_sdiff, hB]
  · rw [Finset.card_sdiff_of_subset hsub, hcard]

#print axioms belyi_extra_marks

/-- The simple-root product for a finite Galois-stable set of affine marks
descends from the algebraic closure to the rationals. -/
theorem rational_polynomial_of_stable_marks (A : Finset Qbar)
    (stable : ∀ σ : Qbar ≃ₐ[ℚ] Qbar, ∀ z ∈ A, σ z ∈ A) :
    ∃ p : Polynomial ℚ,
      p.natDegree = A.card ∧
      p.map (algebraMap ℚ Qbar) = ∏ z ∈ A, (Polynomial.X - Polynomial.C z) := by
  let q : Polynomial Qbar := ∏ z ∈ A, (Polynomial.X - Polynomial.C z)
  have hmap (σ : Qbar ≃ₐ[ℚ] Qbar) : q.map σ.toRingHom = q := by
    let e : Qbar ↪ Qbar := ⟨σ, σ.injective⟩
    have he : A.map e = A := Finset.eq_of_subset_of_card_le (by
      intro z hz
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hz
      exact stable σ w hw) (by simp)
    change (∏ z ∈ A, (Polynomial.X - Polynomial.C z)).map σ.toRingHom = q
    simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rw [show (∏ z ∈ A, (Polynomial.X - Polynomial.C (σ.toRingHom z))) =
      ∏ z ∈ A.map e, (Polynomial.X - Polynomial.C z) from
        (Finset.prod_map A e (fun z => Polynomial.X - Polynomial.C z)).symm, he]
  have hlifts : q ∈ Polynomial.lifts (algebraMap ℚ Qbar) :=
    (Polynomial.lifts_iff_coeff_lifts (f := algebraMap ℚ Qbar) q).mpr fun i =>
      (InfiniteGalois.mem_range_algebraMap_iff_fixed (q.coeff i)).mpr fun σ => by
        have h := congrArg (fun r : Polynomial Qbar => r.coeff i) (hmap σ)
        rw [Polynomial.coeff_map] at h
        exact h
  obtain ⟨p, hp, _⟩ := Polynomial.exists_support_eq_of_mem_lifts hlifts
  refine ⟨p, ?_, hp⟩
  rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ Qbar).injective, hp]
  change (∏ z ∈ A, (Polynomial.X - Polynomial.C z)).natDegree = A.card
  rw [Polynomial.natDegree_prod_of_monic A _ (fun z _ => Polynomial.monic_X_sub_C z)]
  simp

/-- For a marked Belyi map, the affine part of the extra marked divisor
has a rational equation with the prescribed simple linear factors. -/
theorem rational_polynomial_of_belyi_extra_marks {hs : List ElemMap} (S : Finset Pt)
    (stable : ∀ σ : Qbar ≃ₐ[ℚ] Qbar, ∀ z ∈ S, z.map σ ∈ S)
    (hS : ∀ z ∈ S, evalComp hs z ∈ zeroOneInf)
    (crit : ∀ z, 1 < ramIdxComp hs z → evalComp hs z ∈ zeroOneInf) :
    ∃ (G : Finset Pt) (p : Polynomial ℚ),
      (∀ z, z ∈ G ↔ evalComp hs z ∈ zeroOneInf ∧ z ∉ S) ∧
      G.card = degreeComp hs + 2 - S.card ∧ p.natDegree = G.eraseNone.card ∧
      p.map (algebraMap ℚ Qbar) = ∏ z ∈ G.eraseNone, (Polynomial.X - Polynomial.C z) := by
  obtain ⟨G, hG, hcard⟩ := belyi_extra_marks S hS crit
  have hstable (σ : Qbar ≃ₐ[ℚ] Qbar) (z : Qbar) (hz : z ∈ G.eraseNone) :
      σ z ∈ G.eraseNone := by
    rw [Finset.mem_eraseNone, hG] at hz ⊢
    refine ⟨?_, ?_⟩
    · have e := evalComp_map σ hs (some z)
      change evalComp hs (some (σ z)) = _ at e
      rw [e]
      rcases mem_zeroOneInf.mp hz.1 with h | h | h <;> simp [h, zeroOneInf]
    · intro h
      have h' := stable σ.symm (some (σ z)) h
      exact hz.2 (by simpa using h')
  obtain ⟨p, hp, hf⟩ := rational_polynomial_of_stable_marks G.eraseNone hstable
  exact ⟨G, p, hG, hcard, hp, hf⟩

#print axioms rational_polynomial_of_belyi_extra_marks

/-- An integral binary form of exactly the number of marks, including a
single factor at infinity when infinity is marked. -/
private theorem integralForm_of_finite_root_product (S : Finset Pt) (p : Polynomial ℚ)
    (hdegree : p.natDegree = S.eraseNone.card)
    (hp : p.map (algebraMap ℚ Qbar) = ∏ z ∈ S.eraseNone, (Polynomial.X - Polynomial.C z)) :
    ∃ P : MvPolynomial (Fin 2) ℤ, P ≠ 0 ∧ P.IsHomogeneous S.card ∧
      ∀ v : Fin 2 → Qbar, v ≠ 0 →
        (P.eval₂ (Int.castRingHom Qbar) v = 0 ↔ projectiveCoordinate v ∈ S) := by
  let j := algebraMap ℚ Qbar
  let P0 := IsLocalization.integerNormalization (nonZeroDivisors ℤ) p
  obtain ⟨c, hc, h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) p
  rw [← Int.cast_smul_eq_zsmul ℚ, Polynomial.qsmul_eq_C_mul] at h
  have hc0 : (c : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hc
  have hc1 : (c : Qbar) ≠ 0 := by exact_mod_cast nonZeroDivisors.ne_zero hc
  have hQ : P0.map (algebraMap ℤ ℚ) = Polynomial.C (c : ℚ) * p := by simpa using h
  have hP0 : P0.natDegree = S.eraseNone.card := by
    rw [← Polynomial.natDegree_map_eq_of_injective
        (show Function.Injective (algebraMap ℤ ℚ) from Int.cast_injective), hQ,
      Polynomial.natDegree_C_mul hc0, hdegree]
  have hPmap : P0.map (Int.castRingHom Qbar) = Polynomial.C (c : Qbar) * (p.map j) := by
    rw [← show j.comp (algebraMap ℤ ℚ) = Int.castRingHom Qbar by ext x; simp [j],
      ← Polynomial.map_map, hQ, Polynomial.map_mul, Polynomial.map_C, map_intCast]
  have hprod_ne : p.map j ≠ 0 := by
    rw [hp]
    exact Finset.prod_ne_zero_iff.mpr fun z _ => Polynomial.X_sub_C_ne_zero z
  have hPne : P0 ≠ 0 := fun he => (mul_ne_zero (Polynomial.C_ne_zero.mpr hc1) hprod_ne) (by
    rw [← hPmap, he, Polynomial.map_zero])
  have hle : P0.natDegree ≤ S.card := hP0 ▸ Finset.card_eraseNone_le S
  let P := P0.homogenize S.card
  have hhom : P.IsHomogeneous S.card := Polynomial.isHomogeneous_homogenize _
  refine ⟨P, (Polynomial.homogenize_eq_zero_iff hle).not.mpr hPne, hhom, ?_⟩
  have hrep : ∀ z : Pt, P.eval₂ (Int.castRingHom Qbar) (representative z) = 0 ↔ z ∈ S := by
    intro z
    cases z with
    | none =>
      change P.eval₂ (Int.castRingHom Qbar) ![1, 0] = 0 ↔ _
      change (P0.homogenize S.card).eval₂ (Int.castRingHom Qbar) ![1, 0] = 0 ↔ _
      rw [eval₂_eq_eval_map, ← Polynomial.homogenize_map, eval_homogenize_infinity, Polynomial.coeff_map,
        map_eq_zero_iff _ Int.cast_injective]
      by_cases hn : (none : Pt) ∈ S
      · have hpLt : P0.natDegree < S.card := by
          rw [hP0, Finset.card_eraseNone_of_mem hn]
          exact Nat.sub_lt (Finset.card_pos.mpr ⟨none, hn⟩) Nat.zero_lt_one
        simp [hn, Polynomial.coeff_eq_zero_of_natDegree_lt hpLt]
      · have he : P0.natDegree = S.card := hP0.trans (Finset.card_eraseNone_of_not_mem hn)
        rw [← he, Polynomial.coeff_natDegree]
        simp [hn, Polynomial.leadingCoeff_ne_zero.mpr hPne]
    | some z =>
      change (P0.homogenize S.card).eval₂ (Int.castRingHom Qbar) ![z, 1] = 0 ↔ _
      rw [Polynomial.eval₂_homogenize_of_eq_one hle _ _ (by rfl), ← Polynomial.eval_map,
        hPmap, Polynomial.eval_mul, Polynomial.eval_C, hp, Polynomial.eval_prod]
      simp only [mul_eq_zero, hc1, false_or, Finset.prod_eq_zero_iff, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero, ← Finset.mem_eraseNone]
      exact ⟨fun ⟨w, hw, he⟩ => (show z = w from he) ▸ hw, fun h => ⟨z, h, rfl⟩⟩
  intro v hv
  let z := projectiveCoordinate v
  obtain ⟨a, ha, hscale⟩ := exists_scale_of_projectiveCoordinate_eq (representative_ne_zero z) hv
    (projective_representative z)
  have hv' : (fun i => a * representative z i) = v := funext hscale
  have heval : P.eval₂ (Int.castRingHom Qbar) v =
      a ^ S.card * P.eval₂ (Int.castRingHom Qbar) (representative z) := by
    simpa only [hv', eval_map] using eval_homogeneous_scale
      (hhom.map (Int.castRingHom Qbar)) (representative z) a
  rw [heval, mul_eq_zero, or_iff_right (pow_ne_zero _ ha)]
  exact hrep z

/-- The exact integral prime-support statement for the three marked values
of the lift. It uses a degree-`n + 2 - d` integral form for the extra marks. -/
theorem belyi_integral_radical_support {hs : List ElemMap} {d : ℕ} (S : Finset Pt)
    (hcard : S.card = d) (stable : ∀ σ : Qbar ≃ₐ[ℚ] Qbar, ∀ z ∈ S, z.map σ ∈ S)
    (hsend : ∀ z ∈ S, evalComp hs z ∈ zeroOneInf)
    (crit : ∀ z, 1 < ramIdxComp hs z → evalComp hs z ∈ zeroOneInf)
    (F : MvPolynomial (Fin 2) ℤ) (hf : F ≠ 0) (hfD : F.IsHomogeneous d)
    (hmarks : ∀ v : Fin 2 → Qbar, v ≠ 0 →
      (F.eval₂ (Int.castRingHom Qbar) v = 0 ↔ projectiveCoordinate v ∈ S)) :
    ∃ (U : Fin 2 → MvPolynomial (Fin 2) ℤ) (G : MvPolynomial (Fin 2) ℤ),
      d ≤ degreeComp hs + 2 ∧ (∀ i, (U i).IsHomogeneous (degreeComp hs)) ∧ G ≠ 0 ∧
      G.IsHomogeneous (degreeComp hs + 2 - d) ∧
      (∀ v : Fin 2 → Qbar, v ≠ 0 →
        evalForms (fun i => map (Int.castRingHom ℚ) (U i)) v ≠ 0 ∧
        projectiveCoordinate (evalForms (fun i => map (Int.castRingHom ℚ) (U i)) v) =
          evalComp hs (projectiveCoordinate v)) ∧
      0 < (binaryContent (U 0 * U 1 * (U 0 - U 1))).natAbs ∧
      ∀ x : Fin 2 → ℤ, x ≠ 0 → F.eval x ≠ 0 → G.eval x ≠ 0 →
        (U 0 * U 1 * (U 0 - U 1)).eval x ≠ 0 ∧
        UniqueFactorizationMonoid.radical ((U 0 * U 1 * (U 0 - U 1)).eval x).natAbs ∣
          (binaryContent (U 0 * U 1 * (U 0 - U 1))).natAbs * (F.eval x).natAbs * (G.eval x).natAbs := by
  obtain ⟨U, hUd, hU⟩ := exists_integralBelyi hs
  obtain ⟨B, p, hB, hBc, hpd, hpp⟩ := rational_polynomial_of_belyi_extra_marks S stable hsend crit
  obtain ⟨G, hG, hGd, hGb⟩ := integralForm_of_finite_root_product B p hpd hpp
  have hd : d ≤ degreeComp hs + 2 := by
    obtain ⟨A, hA, hAc⟩ := belyi_three_preimages crit
    rw [← hcard, ← hAc]
    exact Finset.card_le_card fun z hz => (hA z).mpr (hsend z hz)
  rw [hcard] at hBc
  refine ⟨U, G, hd, hUd, hG, hBc ▸ hGd, hU, ?_⟩
  let V := U 0 * U 1 * (U 0 - U 1)
  let j := Int.castRingHom Qbar
  have htuple (v : Fin 2 → Qbar) :
      evalForms (fun i => map (Int.castRingHom ℚ) (U i)) v = fun i => (U i).eval₂ j v := by
    funext i
    rw [evalForms, MvPolynomial.eval₂_map]
    congr 1
  have hzero (v : Fin 2 → Qbar) : V.eval₂ j v = 0 ↔
      projectiveCoordinate (fun i => (U i).eval₂ j v) ∈ zeroOneInf := by
    unfold V
    simp only [eval₂_mul, eval₂_sub, mul_eq_zero, sub_eq_zero]
    by_cases h : (U 1).eval₂ j v = 0
    · simp [projectiveCoordinate, h, zeroOneInf]
    · simp [projectiveCoordinate, mem_zeroOneInf, div_eq_iff, h]
  have hcov (v : Fin 2 → Qbar) (hv : v ≠ 0) (h : V.eval₂ j v = 0) : (F * G).eval₂ j v = 0 := by
    have he := (hU v hv).2
    rw [htuple v] at he
    have hm := (hzero v).mp h
    rw [he] at hm
    rw [eval₂_mul, mul_eq_zero]
    by_cases hS : projectiveCoordinate v ∈ S
    · exact Or.inl ((hmarks v hv).mpr hS)
    · exact Or.inr ((hGb v hv).mpr ((hB _).mpr ⟨hm, hS⟩))
  have hV : V ≠ 0 := by
    obtain ⟨z, hz⟩ := evalComp_surjective hs (some (2 : Qbar))
    have he := (hU (representative z) (representative_ne_zero z)).2
    rw [htuple, projective_representative, hz] at he
    intro he0
    have hm := (hzero (representative z)).mp (by rw [he0, eval₂_zero])
    rw [he, mem_zeroOneInf] at hm
    norm_num at hm
  have hVd := ((hUd 0).mul (hUd 1)).mul ((hUd 0).sub (hUd 1))
  refine ⟨binaryContent_pos hVd hV, ?_⟩
  intro x hx hfx hgx
  have hFG := hfD.mul hGd
  have hpos : 0 < d + B.card := by
    rw [hBc, Nat.add_sub_of_le hd]
    positivity
  have hrad := radical_of_binary_zero_cover hVd hFG hV (mul_ne_zero hf hG) hpos hcov x
    (by simpa only [map_mul] using mul_ne_zero hfx hgx)
  refine ⟨?_, by simpa only [map_mul, Int.natAbs_mul, mul_assoc] using hrad⟩
  intro hv0
  let y : Fin 2 → Qbar := fun i => j (x i)
  have hy : y ≠ 0 := fun h => hx (funext fun i => by
    exact_mod_cast (show (x i : Qbar) = 0 from congrFun h i))
  have hev (P : MvPolynomial (Fin 2) ℤ) : P.eval₂ j y = j (P.eval x) := by
    exact (P.hom_eval₂ (RingHom.id ℤ) j x).symm
  have hz : V.eval₂ j y = 0 := by rw [hev, hv0, map_zero]
  have hfz := hcov y hy hz
  rw [hev, map_eq_zero_iff _ Int.cast_injective, map_mul, mul_eq_zero] at hfz
  exact hfz.elim hfx hgx

#print axioms belyi_integral_radical_support

open scoped BigOperators in
open UniqueFactorizationMonoid in
/-- The projective numerical transfer for the selected marked Belyi cover.
Both the content and the extra form in the degree bound come from that cover. -/
theorem belyi_projective_pullback {hs : List ElemMap} {d r s : ℕ}
    (S : Finset Pt) (hcard : S.card = d)
    (stable : ∀ σ : Qbar ≃ₐ[ℚ] Qbar, ∀ z ∈ S, z.map σ ∈ S)
    (hsend : ∀ z ∈ S, evalComp hs z ∈ zeroOneInf)
    (crit : ∀ z, 1 < ramIdxComp hs z → evalComp hs z ∈ zeroOneInf)
    (F : MvPolynomial (Fin 2) ℤ) (hf : F ≠ 0) (hfD : F.IsHomogeneous d)
    (hmarks : ∀ v : Fin 2 → Qbar, v ≠ 0 →
      (F.eval₂ (Int.castRingHom Qbar) v = 0 ↔ projectiveCoordinate v ∈ S))
    (first : Fin r) (hs₀ : 0 < s)
    {target : MvPolynomial (PairCoordinates r) ℚ} (htarget : target ≠ 0)
    {targetDegrees : Fin r →₀ ℕ} (htargetD : IsSeparatelyHomogeneous target targetDegrees)
    (hcut : ∀ y : PairCoordinates r → ℤ, (∀ i, IsCoprime (y (i, 0)) (y (i, 1))) →
      (∀ i, y (i, 0) * y (i, 1) * (y (i, 0) - y (i, 1)) ≠ 0) →
      Real.log ((radical (∏ i : Fin r, (y (i, 0) * y (i, 1) * (y (i, 0) - y (i, 1))).natAbs) : ℕ) : ℝ)
        < (1 - 1 / (32 * (degreeComp hs : ℝ) * s)) * tupleHeight y →
      target.eval (fun j => (y j : ℚ)) = 0) :
    ∃ (U : Fin 2 → MvPolynomial (Fin 2) ℤ) (G : MvPolynomial (Fin 2) ℤ) (K : ℕ),
      (∀ i, (U i).IsHomogeneous (degreeComp hs)) ∧ G ≠ 0 ∧ G.IsHomogeneous (degreeComp hs + 2 - d) ∧ 0 < K ∧
      (∀ v : Fin 2 → Qbar, v ≠ 0 →
        evalForms (fun i => map (Int.castRingHom ℚ) (U i)) v ≠ 0 ∧
        projectiveCoordinate (evalForms (fun i => map (Int.castRingHom ℚ) (U i)) v) =
          evalComp hs (projectiveCoordinate v)) ∧
      ∃ p : MvPolynomial (PairCoordinates r) ℚ, p ≠ 0 ∧ (∃ deg, IsSeparatelyHomogeneous p deg) ∧
        p.totalDegree ≤ degreeComp hs * target.totalDegree + r * (degreeComp hs + 2 - d) +
          (2 * ((binaryContent (U 0 * U 1 * (U 0 - U 1))).natAbs * K * coefficientL1 G) ^ (32 * s * r) + 1) ^ 2 ∧
        ∀ x : PairCoordinates r → ℤ, (∀ i, IsCoprime (x (i, 0)) (x (i, 1))) →
          (∀ i, F.eval (fun j => x (i, j)) ≠ 0) →
          Real.log ((radical (∏ i : Fin r, (F.eval (fun j => x (i, j))).natAbs) : ℕ) : ℝ) <
            ((d : ℝ) - 2 - 1 / (16 * (s : ℝ))) * tupleHeight x →
          p.eval (fun j => (x j : ℚ)) = 0 := by
  obtain ⟨U, G, hd, hUd, hG, hGd, hU, hq, hsupport⟩ :=
    belyi_integral_radical_support S hcard stable hsend crit F hf hfD hmarks
  have he : degreeComp hs + 2 - d + d = degreeComp hs + 2 := Nat.sub_add_cancel hd
  let j := Int.castRingHom Qbar
  have hForm (x : Fin 2 → Qbar) :
      evalForms (fun i => map (Int.castRingHom ℚ) (U i)) x = (fun i => (U i).eval₂ j x) := by
    funext i
    rw [evalForms, MvPolynomial.eval₂_map]
    congr 1
  have hroot (x : Fin 2 → Qbar) (hx : x ≠ 0) (ha : (U 0).eval₂ j x = 0) : (U 1).eval₂ j x ≠ 0 := by
    intro hb
    apply (hU x hx).1
    rw [hForm]
    funext i
    fin_cases i <;> assumption
  have hsurj := homogeneousPair_surjective (degreeComp_pos hs) (fun i => map j (U i))
    (fun i => (hUd i).map j) (evalComp hs) (evalComp_surjective hs) (by
      intro x hx
      simpa only [hForm, eval₂_eq_eval_map] using hU x hx)
  have hsurj' : Function.Surjective (fun x : Fin 2 → Qbar => ![(U 0).eval₂ j x, (U 1).eval₂ j x]) := by
    intro y
    obtain ⟨x, hx⟩ := hsurj y
    refine ⟨x, funext fun i => ?_⟩
    fin_cases i
    · change (U 0).eval₂ j x = y 0
      rw [eval₂_eq_eval_map]
      exact congrFun hx (0 : Fin 2)
    · change (U 1).eval₂ j x = y 1
      rw [eval₂_eq_eval_map]
      exact congrFun hx (1 : Fin 2)
  obtain ⟨K, hK, p, hp, hpdeg, hb, hpval⟩ := integralBelyiPullback first (degreeComp_pos hs) hs₀ he
    (hUd 0) (hUd 1) hGd hG hroot hsurj' hq hsupport htarget htargetD hcut
  exact ⟨U, G, K, hUd, hG, hGd, hK, hU, p, hp, hpdeg, hb, hpval⟩

#print axioms belyi_projective_pullback

end

end RadicalMultiplicity
