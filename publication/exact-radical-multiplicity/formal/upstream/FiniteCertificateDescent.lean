import OAI.NumberTheory.ABC.Certificate
import OAI.NumberTheory.ABC.Witt.JetBasic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! The certificate equations are linear over the prime field, so a
certificate over an extension descends by projecting coefficients. -/

namespace RadicalMultiplicity

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt MvPolynomial

noncomputable section

variable {K L σ : Type} [Field K] [Field L] [Algebra K L]

private def project (φ : L →ₗ[K] K) : MvPolynomial σ L →+ MvPolynomial σ K where
  toFun := AddMonoidAlgebra.map φ.toAddMonoidHom
  map_zero' := AddMonoidAlgebra.map_zero _
  map_add' f g := by
    ext m
    exact φ.map_add _ _

private theorem coeff_project (φ : L →ₗ[K] K) (f : MvPolynomial σ L) (m : σ →₀ ℕ) :
    (project φ f).coeff m = φ (f.coeff m) := by
  change (AddMonoidAlgebra.map φ.toAddMonoidHom f).coeff m = _
  rw [AddMonoidAlgebra.coeff_map,Finsupp.mapRange_apply]
  rfl

private theorem project_map (φ : L →ₗ[K] K)
    (hφ : ∀ k, φ (algebraMap K L k) = k) (f : MvPolynomial σ K) :
    project φ (map (algebraMap K L) f) = f := by
  ext m
  rw [coeff_project,coeff_map,hφ]

private theorem project_mul (φ : L →ₗ[K] K) (f : MvPolynomial σ K) (g : MvPolynomial σ L) :
    project φ (map (algebraMap K L) f * g) = f * project φ g := by
  classical
  ext m
  simp only [coeff_project,coeff_mul,map_sum,coeff_map]
  refine Finset.sum_congr rfl fun _ _ => ?_
  simpa [Algebra.smul_def] using φ.map_smul _ _

private theorem project_monomial (φ : L →ₗ[K] K) (m : σ →₀ ℕ) (c : L) :
    project φ (monomial m c) = monomial m (φ c) := by
  classical
  ext i
  by_cases h : m = i <;> simp [coeff_project,coeff_monomial,h]

private theorem project_shift {p s : ℕ} [Fact p.Prime]
    (φ : L →ₗ[K] K) (z : σ → W p s K) (f : WP σ s L) :
    project φ (shift (fun i => W.map (algebraMap K L) (z i)) f) =
      shift z (project φ f) := by
  induction f using MvPolynomial.induction_on' with
  | add f g hf hg => simp only [map_add,hf,hg]
  | monomial m c =>
    have eq : monomial m c = map (algebraMap K L) (monomial m 1) * C c := by
      rw [map_monomial,map_one,mul_comm,C_mul_monomial,mul_one]
    conv_lhs => rw [eq,map_mul,← map_shift,shift_C,project_mul,
      ← show monomial 0 c = C c from rfl,project_monomial]
    rw [project_monomial]
    change shift z (monomial m 1) * C (φ c) = shift z (monomial m (φ c))
    rw [← shift_C z (φ c),← map_mul,mul_comm,C_mul_monomial,mul_one]

/-- Certificates over any extension descend to the original field
with the same radius, row types, and degree budget. -/
theorem finiteProbe_certificate_descend {I Alt Row Col : Type} [Fintype Row] [DecidableEq Col]
    {p s : ℕ} [Fact p.Prime] (z : I → σ → W p s K) (probe : I → Alt → Matrix Row Col K)
    (first : Alt) (target : I) {degree radius : ℝ}
    (cert : HasCert (fun i j => W.map (algebraMap K L) (z i j))
      (fun i a => (probe i a).map (algebraMap K L)) first target degree radius) :
    HasCert z probe first target degree radius := by
  obtain ⟨φ,hφ⟩ := (Algebra.linearMap K L).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (algebraMap K L).injective)
  have hφ' (k : K) : φ (algebraMap K L k) = k :=
    DFunLike.congr_fun hφ k
  obtain ⟨G,hdeg,ha,ht⟩ := cert
  let G₀ := G.map (project φ)
  have projectJet (i : I) {f g : WP σ s L}
      (h : Jet (fun j => W.map (algebraMap K L) (z i j)) radius f g) :
      Jet (z i) radius (project φ f) (project φ g) := by
    refine Jet.iff_coeff.mpr fun m hm => ?_
    rw [← project_shift,← project_shift,coeff_project,coeff_project,h.coeff hm]
  have product (i : I) (a : Alt) (c c' : Col) :
      project φ ((G * ((probe i a).map (algebraMap K L)).map (C (σ := σ × Fin s))) c c') =
        (G₀ * (probe i a).map (C (σ := σ × Fin s))) c c' := by
    rw [Matrix.mul_apply,Matrix.mul_apply,map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.map_apply,G₀]
    rw [mul_comm,← map_C,project_mul,mul_comm]
  refine ⟨G₀,?_ ,?_ ,?_⟩
  · intro c r m hm
    apply hdeg c r m
    apply mem_support_iff.mpr
    intro hz
    exact mem_support_iff.mp hm (by
      change (project φ (G c r)).coeff m = 0
      rw [coeff_project,hz,map_zero])
  · intro i a c c'
    simpa only [product] using projectJet i (ha i a c c')
  · intro c c'
    have hone : project φ ((1 : Matrix Col Col (WP σ s L)) c c') =
        (1 : Matrix Col Col (WP σ s K)) c c' := by
      rw [Matrix.one_apply,Matrix.one_apply]
      split
      · rw [← map_one (map (σ := σ × Fin s) (algebraMap K L)),project_map _ hφ']
      · exact map_zero _
    simpa only [product,hone] using projectJet target (ht c c')

#print axioms finiteProbe_certificate_descend

end
end RadicalMultiplicity
