import Belyi.NoncriticalP1.Main

namespace RadicalMultiplicity

open Belyi.NoncriticalP1

/-- The existence part of the marked Belyi lemma, in the upstream
representation of rational covers by composites of elementary maps. -/
theorem exists_markedBelyi (S : Finset Pt)
    (stable : ∀ σ : Qbar ≃ₐ[ℚ] Qbar, ∀ z ∈ S, z.map σ ∈ S) :
    ∃ hs : List ElemMap, 0 < degreeComp hs ∧ Function.Surjective (evalComp hs) ∧
      (∀ z ∈ S, evalComp hs z ∈ zeroOneInf) ∧
      ∀ z, 1 < ramIdxComp hs z → evalComp hs z ∈ zeroOneInf := by
  classical
  let bad := S.eraseNone.preimage (fun q : ℚ => (q : Qbar)) Rat.cast_injective.injOn
  obtain ⟨τ, hτ⟩ := Infinite.exists_notMem_finset bad
  have ht : ratPt (some τ) ∉ S := by
    intro h
    apply hτ
    exact Finset.mem_preimage.mpr (Finset.mem_eraseNone.mpr h)
  obtain ⟨hs, h⟩ := exists_isNoncriticalBelyi S stable (some τ) ht
  exact ⟨hs, degreeComp_pos hs, evalComp_surjective hs, h.maps_to, h.unramified⟩

end RadicalMultiplicity

#print axioms RadicalMultiplicity.exists_markedBelyi
