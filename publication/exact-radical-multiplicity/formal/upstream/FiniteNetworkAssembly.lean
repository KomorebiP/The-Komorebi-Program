import OAI.NumberTheory.ABC.Transport.Shuttle

/-! Assemble the common lists and matrices of the two outer expansions and
a congruent middle transport. The list length is exact. -/

namespace RadicalMultiplicity

open OAI.NumberTheory.ABC.Decoder OAI.NumberTheory.ABC.Transport

/-- A middle transport on a repeated pad lifts to the same input and output
lists for every label and channel. The return leg uses the same numerical
matrix in each label. Thus a congruence to the reference label on the pad
is preserved for the entire round trip. -/
theorem finiteNetwork_assemble
    {G A B C I L J : Type} [Monoid G]
    [Fintype A] [Fintype B] [Fintype C] [Fintype I] [Nonempty I]
    {W : PacketSys G} {x : A → G} {y : B → G} {z : C → G}
    {m n : ℕ} {h₁ h₂ e₁ e₂ e₃ : ℝ} {h₃ : L → J → ℝ}
    (first : Shuttle W x y h₁ e₁ m) (outer : Shuttle W y z h₂ e₂ n)
    (pad : I → C) (evenPad : EvenFibers pad)
    (shift : L → J → G) (Q : L → ℕ) (ref : L)
    (M : L → J → Matrix I I ℤ)
    (middle : ∀ i j, Good W (z ∘ pad) (fun t => shift i j * z (pad t)) (M i j) (h₃ i j) e₃)
    (congruence : ∀ i j, red (Q i) (M i j) = red (Q i) (M ref j)) :
    let D := I × Fin (m * n)
    ∃ (minus : D → A) (plus : D → B) (via : Matrix D D ℤ) (leg : L → J → Matrix D D ℤ),
      Fintype.card D = m * n * Fintype.card I ∧ EvenFibers minus ∧ EvenFibers plus ∧
      Good W (x ∘ minus) (y ∘ plus) via h₁ e₁ ∧
      (∀ i j, Good W (y ∘ plus) (fun t => shift i j * y (plus t)) (leg i j)
        (h₂ + h₃ i j + h₂) (e₂ + e₃ + e₂)) ∧
      ∀ i j, red (Q i) (leg i j) = red (Q i) (leg ref j) := by
  classical
  intro D
  have size : Fintype.card D = m * n * Fintype.card I := by simp [D, Nat.mul_comm]
  let _ : NeZero (m * n) := ⟨(Nat.mul_pos first.pos outer.pos).ne'⟩
  have dm : m ∣ Fintype.card D := size.symm ▸ dvd_mul_of_dvd_left (dvd_mul_right m n) _
  have dn : n ∣ Fintype.card D := size.symm ▸ dvd_mul_of_dvd_left (dvd_mul_left n m) _
  obtain ⟨minus, evenMinus⟩ := EvenFibers.exists_of_dvd (first.left.trans dm)
  obtain ⟨plus, evenPlus⟩ := EvenFibers.exists_of_dvd (first.right.trans dm)
  obtain ⟨via, goodVia⟩ := (first.ride dm evenMinus evenPlus).forward
  have evenBuffer : EvenFibers (fun t : D => pad t.1) := evenPad.comp EvenFibers.fst
  obtain ⟨⟨F, forward⟩, ⟨B, back⟩⟩ := outer.ride dn evenPlus evenBuffer
  let leg (i : L) (j : J) : Matrix D D ℤ :=
    B * (Matrix.blockDiagonal (fun _ : Fin (m * n) => M i j) * F)
  refine ⟨minus, plus, via, leg, size, evenMinus, evenPlus, goodVia, ?_, ?_⟩
  · intro i j
    have hm : Good W (fun t : D => z (pad t.1)) (fun t : D => shift i j * z (pad t.1))
        (Matrix.blockDiagonal (fun _ : Fin (m * n) => M i j)) (h₃ i j) e₃ :=
      Good.blockDiagonal fun _ => middle i j
    exact (forward.trans hm).trans (back.leftTranslate (shift i j))
  · intro i j
    have hblock : red (Q i) (Matrix.blockDiagonal (fun _ : Fin (m * n) => M i j)) =
        red (Q i) (Matrix.blockDiagonal (fun _ : Fin (m * n) => M ref j)) := by
      rw [red_blockDiagonal, red_blockDiagonal]
      exact congrArg Matrix.blockDiagonal (funext fun _ => congruence i j)
    simp only [leg, red_mul, hblock]

#print axioms finiteNetwork_assemble

end RadicalMultiplicity
