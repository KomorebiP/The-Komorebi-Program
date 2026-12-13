import FiniteProbeTransportCertificate
import FiniteDigitNumerics
import FiniteDigitTarget

/-! Degree and radius of the probe certificate at the manuscript's
fixed numerical cutoff. -/
namespace RadicalMultiplicity

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt MvPolynomial
open OAI.NumberTheory.ABC.Split (P P_pos)
open OAI.NumberTheory.ABC.Zero (jump)
open scoped Classical

noncomputable section

variable {σ I K : Type} [Field K] [Fintype σ] [DecidableEq σ]
variable {p s : ℕ} [Fact p.Prime] [NeZero s] [CharP K p]

/-- Amplify the bounded representatives into a certificate on the
prescribed Taylor blocks, with the same scale and radius as the decoder. -/
theorem finiteProbe_cutoff_certificate {T : ℕ} {Z k D₀ : ℝ}
    (hZ : 1 ≤ Z) (hk : 0 ≤ k) (hD₀ : 1 ≤ D₀)
    (target : I) (z : I → σ → ℤ) (hf : Fintype.card σ ≤ T) (m₀ : MvPolynomial σ ℤ)
    (hm₀ : (m₀.totalDegree:ℝ) ≤ k*Z^20/2) (F U : WP σ s K)
    (hF : Deg (wt p) (k*(D₀-1)*P p s) F)
    (hU : Deg (wt p) ((k*Z^20/2)*P p s) U)
    (hV : Deg (wt p) ((k*Z^20/2)*P p s) ((finiteDigit_base m₀)^p^(s-1)*U))
    (hFe : Deg (energy p) (Z^20*P p s) F) (hUe : Deg (energy p) (Z^20*P p s) U)
    (hval : waeval (fun j => (z target j : W p s K)) ((finiteDigit_base m₀)^p^(s-1)*U) ≠ 0)
    (hjet : ∀ i, Jet (fun j => (z i j : W p s K)) (P p s/2) F ((finiteDigit_base m₀)^p^(s-1)*U)) :
    let ρ : ℝ := (10000*Z^20)⁻¹
    let J := ⌊ρ*(T:ℝ)⌋₊
    let rate (a : Bool) := if a then k*Z^20 else k*(D₀-1/2)
    HasCert (fun i j => (z i j : W p s K))
      (fun i a => (finiteProbeBlock (finiteProbeDegree m₀ T J rate)
        (finiteProbeMultiplier m₀ T J) (z i) a J).map Int.cast)
      false target ((Z^20+4)*T*P p s) (ρ*T*P p s) := by
  intro ρ J rate
  have hC : 1 ≤ Z^20 := one_le_pow₀ hZ
  have hC₀ : 0 < Z^20 := by positivity
  have hρ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρ' : ρ ≤ 1/2 := by
    change (10000*Z^20)⁻¹ ≤ 1/2
    rw [inv_eq_one_div,div_le_div_iff₀ (show 0 < (10000:ℝ)*Z^20 by positivity)
      (show (0:ℝ) < 2 by norm_num)]
    nlinarith only [hC]
  have h₀ : 0 ≤ k*(D₀-1) := by positivity
  have hlow : k*(D₀-1)+2*ρ*(k*Z^20) ≤ rate false := by
    change k*(D₀-1)+2*ρ*(k*Z^20) ≤ k*(D₀-1/2)
    have heq : 2*ρ*(k*Z^20) = k/5000 := by
      dsimp [ρ]
      field_simp [hC₀.ne'] <;> ring
    rw [heq]
    nlinarith only [hk]
  have hhigh : k*Z^20/2+(m₀.totalDegree:ℝ) ≤ rate true := by
    change k*Z^20/2+(m₀.totalDegree:ℝ) ≤ k*Z^20
    linarith only [hm₀]
  have hV' : Deg (wt p) ((k*(D₀-1)+k*Z^20)*P p s) ((finiteDigit_base m₀)^p^(s-1)*U) := by
    apply hV.mono (mul_le_mul_of_nonneg_right _ P_pos.le)
    linarith only [h₀,mul_nonneg hk hC₀.le]
  obtain ⟨G,hdeg,ha,ht⟩ := finiteProbe_certify_agreement target hf hρ hρ'
    hC₀.le (mul_nonneg hk hC₀.le) (by positivity) m₀ rate hlow hhigh F U hF hV' hU hFe hUe hval hjet
  refine ⟨G,fun j i => (hdeg j i).mono ?_,ha,ht⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [hρ']) (mul_nonneg (Nat.cast_nonneg T) P_pos.le)

set_option maxHeartbeats 2000000 in
/-- The same elimination polynomial serves all admissible sets of
target and helper labels. Its nonvanishing produces a bounded
certificate at the manuscript's fixed Taylor orders. -/
theorem finiteDigit_cutoff_certificate_of_auxiliary [PerfectRing K p] {A E N r Z k : ℕ} [NeZero r] {ε : ℝ}
    (hs : 2 ≤ s) (hpElim : jump^[(2*r)*(s-1)] ((2*r+1)*A) < p)
    (hZ : 10^6 ≤ Z) (hAZ : A ≤ Z) (hsZ : s ≤ Z)
    (hrZ : 2*r+1 ≤ Z) (hEZ : E+1 ≤ Z)
    (e : Fin N → Fin r → ℕ) (he : ∀ i j, e i j ≤ E) (b : Fin N → ℕ)
    (d : Fin N → Fin r → Bool → Bool → ℤ)
    (det : ∀ i j, d i j false false*d i j true true-d i j false true*d i j true false = 1)
    (auxiliary : FiniteDigitAuxiliary (p := p) (s := s) (K := K) A ε e b d) :
    ∃ B : MvPolynomial (Fin r⊕Fin r) K, B ≠ 0 ∧
      B.totalDegree ≤ jump^[(2*r)*(s-1)] ((2*r+1)*A) ∧
      ∀ {Λ : Type} {Digit : FiniteHelperPart (Fin N×Fin r) (Fin r⊕Fin r) N → Type}
        [∀ i, Fintype (Digit i)] [Fintype (FiniteDigitAxis Digit)] [DecidableEq (FiniteDigitAxis Digit)]
        (order : ∀ i, Digit i → ℕ) (z : Λ → FiniteDigitAxis Digit → ℤ) (target : Λ)
        (T : ℕ) (D₀ : ℝ),
        let code := finiteDigitCode order
        let x : Fin r⊕Fin r → MvPolynomial (FiniteDigitAxis Digit) ℤ := fun j => code (.inl j)
        let g (i : Fin N) := code (.inr (.inl i))
        let y (i : Fin N) (j : Fin r) := code (.inr (.inr (.inl (i,j))))
        let h (i : Fin N) := code (.inr (.inr (.inr i)))
        let m₀ := ∏ i, (g i)^b i
        let C : ℝ := (Z:ℝ)^20
        let ρ : ℝ := (10000*C)⁻¹
        let J := ⌊ρ*(T:ℝ)⌋₊
        let rate (a : Bool) := if a then (k:ℝ)*C else (k:ℝ)*(D₀-1/2)
        Fintype.card (FiniteDigitAxis Digit) ≤ T → 1 ≤ D₀ →
        (∀ i, (code i).totalDegree ≤ k*Z^5) → (∑ i, b i) ≤ Z^3 →
        (1+ε)*(A:ℝ)*∑ j, ((x j).totalDegree:ℝ) ≤ k*(D₀-1) →
        (∀ t i j, eval (z t) (finiteDigit_pairCode (d i) x (.inl j)) =
          (eval (z t) (g i))^e i j * eval (z t) (y i j)) →
        (∀ t, ∑ i, eval (z t) (h i) * ∏ j ∈ Finset.univ.erase i, (eval (z t) (g j))^b j = 1) →
        (∀ i, (eval (z target) (g i) : K) ≠ 0) →
        eval (fun j => (eval (z target) (x j) : K)) B ≠ 0 →
        HasCert (fun i j => (z i j : W p s K))
          (fun i a => (finiteProbeBlock (finiteProbeDegree m₀ T J rate)
            (finiteProbeMultiplier m₀ T J) (z i) a J).map Int.cast)
          false target ((C+4)*T*P p s) (ρ*T*P p s) := by
  obtain ⟨f,B,hf,hB,hdeg,hvar,reps⟩ :=
    finiteDigit_representatives_of_auxiliary hs hpElim e he b d det auxiliary
  refine ⟨B,hB,hdeg,?_⟩
  intro Λ Digit inst Fin Dec order z target T D₀ code x g y h m₀ C ρ J rate hsize hD hL hb saving quot bez hdiv hn
  let L := k*Z^5
  let P₀ := p^(s-1)
  let Lr : ℝ := L
  let G : WP (FiniteDigitAxis Digit) s K := finiteDigit_base m₀
  obtain ⟨α,U,hα,hF,hFe,hU,hV,hUe,hVe,hn₀,hn₁,hjet⟩ :=
    reps order z target L hL quot bez hdiv hn
  have hLr : Lr = (k:ℝ)*(Z:ℝ)^5 := by dsimp [Lr,L]; push_cast; rfl
  have hm₀ : m₀.totalDegree ≤ L*Z^3 :=
    (finiteDigit_base_product_degree g b (fun i => hL (.inr (.inl i)))).trans (Nat.mul_le_mul_left L hb)
  have hm₀' : (m₀.totalDegree:ℝ) ≤ Lr*(Z:ℝ)^3 := by
    change (m₀.totalDegree:ℝ) ≤ (L:ℝ)*(Z:ℝ)^3
    exact_mod_cast hm₀
  have hZ' : (10:ℝ)^6 ≤ Z := by exact_mod_cast hZ
  have ⟨hbound,hebound⟩ := finiteDigit_second_budget (s := (s:ℝ)) (m := 2*(r:ℝ)+1) (E := (E:ℝ)+1) hZ' (Nat.cast_nonneg (α := ℝ) A)
    (by exact_mod_cast hAZ) (by exact_mod_cast (show 1 ≤ s by omega)) (by exact_mod_cast hsZ)
    (by positivity) (by exact_mod_cast hrZ) (by positivity) (by exact_mod_cast hEZ)
    (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_nonneg (α := ℝ) L) (le_of_eq hLr) hm₀'
  have hP : (P₀:ℝ) = P p s := by simp [P₀,P]
  have hP' : 0 ≤ P p s := P_pos.le
  have hcap := mul_le_mul_of_nonneg_right hbound hP'
  have hecap := mul_le_mul_of_nonneg_right hebound hP'
  have hM : (m₀.totalDegree:ℝ) ≤ (k:ℝ)*C/2 := by
    refine le_trans ?_ hbound
    exact le_add_of_nonneg_left (by positivity)
  let F : WP (FiniteDigitAxis Digit) s K :=
    waeval (fun i => digitCoordinate (p := p) (s := s) (K := K) (x i)) (invDeriv p α f)
  have hF' : Deg (wt p) ((k:ℝ)*(D₀-1)*P p s) F := hF.mono (by
    have av := mul_le_mul_of_nonneg_right saving hP'
    dsimp [P₀] at hP
    push_cast at hP ⊢
    rw [hP]
    nlinarith only [av])
  have hV' : Deg (wt p) (((k:ℝ)*C/2)*P p s) (G^P₀*U) := hV.mono (by
    push_cast
    dsimp [P₀] at hP
    push_cast at hP
    rw [hP]
    nlinarith only [hcap])
  have hU' : Deg (wt p) (((k:ℝ)*C/2)*P p s) U := by
    refine finiteDigit_quotient_degree (wt_nonneg p) ?_ hV'
    intro eq
    apply hn₁
    change waeval (fun j => (z target j : W p s K)) (G^P₀*U) = 0
    rw [eq,zero_mul,map_zero]
  have en : ((s:ℝ)-1)*((2*(r:ℝ)+1)*((A*P₀:ℕ):ℝ)) ≤ C*P p s := by
    push_cast
    rw [hP]
    nlinarith only [hecap]
  exact finiteProbe_cutoff_certificate (by linarith only [hZ'] : (1:ℝ) ≤ Z)
    (Nat.cast_nonneg k) hD target z hsize m₀ hM F U hF' hU' hV'
    (hFe.mono en) (hUe.mono en) hn₁ (by rwa [← hP])

set_option maxHeartbeats 2000000 in
/-- The same elimination polynomial serves all admissible sets of
target and helper labels. Its nonvanishing produces a bounded
certificate at the manuscript's fixed Taylor orders. -/
theorem finiteDigit_four_pair_cutoff_certificate [IsAlgClosed K] {A N Z k : ℕ}
    (hs : 2 ≤ s) (hlog : (2:ℝ)^400 ≤ Real.log s) (hA : 2^1000*s^4 ≤ A)
    (hp : 2000 < p) (hpElim : jump^[8*(s-1)] (9*A) < p)
    (hN : 1+2*N ≤ 2^54) (hZ : 10^6 ≤ Z) (hAZ : A ≤ Z) (hsZ : s ≤ Z)
    (i₀ : Fin N → Fin 4) (e : Fin N → Fin 4 → ℕ)
    (he : ∀ i j, e i j ≤ 2000) (he₀ : ∀ i, 0 < e i (i₀ i))
    (d : Fin N → Fin 4 → Bool → Bool → ℤ)
    (det : ∀ i j, d i j false false*d i j true true-d i j false true*d i j true false = 1) :
    ∃ B : MvPolynomial (Fin 4⊕Fin 4) K, B ≠ 0 ∧
      B.totalDegree ≤ jump^[8*(s-1)] (9*A) ∧
      ∀ {Λ : Type} {Digit : FiniteHelperPart (Fin N×Fin 4) (Fin 4⊕Fin 4) N → Type}
        [∀ i, Fintype (Digit i)] [Fintype (FiniteDigitAxis Digit)] [DecidableEq (FiniteDigitAxis Digit)]
        (order : ∀ i, Digit i → ℕ) (z : Λ → FiniteDigitAxis Digit → ℤ) (target : Λ)
        (T : ℕ) (D₀ : ℝ),
        let code := finiteDigitCode order
        let x : Fin 4⊕Fin 4 → MvPolynomial (FiniteDigitAxis Digit) ℤ := fun j => code (.inl j)
        let g (i : Fin N) := code (.inr (.inl i))
        let y (i : Fin N) (j : Fin 4) := code (.inr (.inr (.inl (i,j))))
        let h (i : Fin N) := code (.inr (.inr (.inr i)))
        let b (i : Fin N) := auxiliaryPatternOrder A (∑ j, e i j)
        let m₀ := ∏ i, (g i)^b i
        let C : ℝ := (Z:ℝ)^20
        let ρ : ℝ := (10000*C)⁻¹
        let J := ⌊ρ*(T:ℝ)⌋₊
        let rate (a : Bool) := if a then (k:ℝ)*C else (k:ℝ)*(D₀-1/2)
        Fintype.card (FiniteDigitAxis Digit) ≤ T → 1 ≤ D₀ →
        (∀ i, (code i).totalDegree ≤ k*Z^5) → (∑ i, b i) ≤ Z^3 →
        (1+1/1000)*(A:ℝ)*∑ j, ((x j).totalDegree:ℝ) ≤ k*(D₀-1) →
        (∀ t i j, eval (z t) (finiteDigit_pairCode (d i) x (.inl j)) =
          (eval (z t) (g i))^e i j * eval (z t) (y i j)) →
        (∀ t, ∑ i, eval (z t) (h i) * ∏ j ∈ Finset.univ.erase i, (eval (z t) (g j))^b j = 1) →
        (∀ i, (eval (z target) (g i) : K) ≠ 0) →
        eval (fun j => (eval (z target) (x j) : K)) B ≠ 0 →
        HasCert (fun i j => (z i j : W p s K))
          (fun i a => (finiteProbeBlock (finiteProbeDegree m₀ T J rate)
            (finiteProbeMultiplier m₀ T J) (z i) a J).map Int.cast)
          false target ((C+4)*T*P p s) (ρ*T*P p s) := by
  have hN' : 1+2*Fintype.card (Fin N) ≤ 2^54 := by simpa only [Fintype.card_fin] using hN
  let c (i : Fin N) (j : Fin 4) (a b : Bool) : W p s K := finitePairAdjugate (d i) j a b
  exact finiteDigit_cutoff_certificate_of_auxiliary (k := k) (E := 2000)
    hs hpElim hZ hAZ hsZ (by omega) (by omega) e he
    (fun i => auxiliaryPatternOrder A (∑ j, e i j)) d det
    (by
      unfold FiniteDigitAuxiliary
      simpa only [Nat.cast_ofNat,show 2*(4:ℝ)+1 = 9 by norm_num, show 2*(2*4) = (16:ℕ) by decide] using
        finiteAuxiliary_four_pair_polynomial hs hlog hA hp hN' i₀ e he he₀ c)

#print axioms finiteDigit_cutoff_certificate_of_auxiliary
#print axioms finiteProbe_cutoff_certificate
#print axioms finiteDigit_four_pair_cutoff_certificate

end
end RadicalMultiplicity
