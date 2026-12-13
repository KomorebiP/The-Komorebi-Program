/-
Adapted from OpenAI math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1,
`OAI/NumberTheory/EffectiveVojta/Jacobian/DerivativeIdealDescent.lean`.
Licensed under Apache-2.0. See OPENAI-APACHE-2.0.txt.
This adaptation uses a larger derivative budget to keep the degree
recurrence unchanged through the Frobenius descent.
-/
module

public import FiniteDerivativeFiltration
public import OAI.NumberTheory.ABC.Zero.Statement
import OAI.NumberTheory.ABC.Witt.Determinant
import all OAI.NumberTheory.ABC.Zero.Eliminate
import OAI.NumberTheory.ABC.Zero.Main
import OAI.NumberTheory.ABC.Zero.Wronskian

noncomputable section
namespace RadicalMultiplicity.FiniteElimination

open OAI.NumberTheory.ABC.Witt MvPolynomial
open OAI.NumberTheory.ABC.Zero hiding eliminate eliminate_set eliminate_all kill_base descend project

variable {σ K : Type*} [Field K] {p s : ℕ} [Fact p.Prime] [CharP K p]
variable {F f : WP σ s K} {e a : ℕ} {d r bound : ℝ} {k l : Fin s}

local notation "P[" k "]" => (p : ℝ) ^ Fin.val (k : Fin s)

private theorem DerivativeCertificate.tangent (hf : DerivativeCertificate p bound F e d r f)
    (i : σ) (k : Fin s) (n : ℕ) :
    DerivativeCertificate p bound F e d (r - n * P[k]) ((D p i k)^[n] f) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ, add_mul, one_mul, ← sub_sub, D_apply]
    simpa [Finsupp.weight_single, wt] using ih.derivative (Finsupp.single (i, k) 1)

/-- Kill one tangent component in slot k by forming a Wronskian with
respect to its p-th root in slot k-1. -/
private theorem eliminate (hkl : k.val = l.val + 1) (i : σ)
    (hf₀ : f ≠ 0) (hf : DerivativeCertificate p bound F e (a * P[k]) r f) :
    ∃ g, g ≠ 0 ∧ DerivativeCertificate p bound F e (jump a * P[k]) (r - a * P[l]) g ∧
      D p i k g = 0 ∧ ∀ j, D p j k f = 0 → D p j k g = 0 := by
  obtain ⟨n, hn, hne, hkill⟩ := lastD i k hf₀ (vanishD i k hf.deg)
  let M := Matrix.of fun x y : Fin (n + 1) =>
    (D p i l)^[x.val] ((D p i k)^[y.val] f)
  obtain ⟨hne', hz⟩ := wronskian_kill _ _ p (iterate_D p i l k hkl) f n hne hkill
  refine ⟨M.det, hne', ?_, hz, ?_⟩
  · have hM (x y : Fin (n + 1)) : Deg (wt p) (a * P[k]) (M x y) :=
      degD' i l (degD' i k hf.deg _) _
    -- In column zero, only the lower derivatives reduce the index.
    have col (x : Fin (n + 1)) : DerivativeCertificate p bound F e (a * P[k]) (r - a * P[l]) (M x 0) :=
      (hf.tangent i l x.val).mono le_rfl (by gcongr; omega)
    refine (DerivativeCertificate.det hM 0 col).mono ?_ le_rfl
    rw [Fintype.card_fin, jump, Nat.cast_mul, mul_assoc]
    gcongr
    omega
  · intro j hj
    exact killed_det _ _ (fun x y => preserve i l (preserve i k hj _) _)

private theorem eliminate_set (hkl : k.val = l.val + 1)
    (hf₀ : f ≠ 0) (hf : DerivativeCertificate p bound F e (a * P[k]) r f) (t : Finset σ) :
    ∃ g, g ≠ 0 ∧ DerivativeCertificate p bound F e (jump^[t.card] a * P[k]) (r - jump^[t.card] a * P[l]) g ∧
      ∀ i ∈ t, D p i k g = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨f, hf₀, hf.mono le_rfl (sub_le_self _ (by positivity)), by simp⟩
  | @insert i t hit ih =>
    obtain ⟨g, hg₀, hg, hkill⟩ := ih
    obtain ⟨q, hq₀, hq, hqi, hpres⟩ := eliminate hkl i hg₀ hg
    rw [Finset.card_insert_of_notMem hit, Function.iterate_succ_apply']
    refine ⟨q, hq₀, hq.mono le_rfl ?_, ?_⟩
    · rw [sub_sub, ← add_mul, ← Nat.cast_add]
      gcongr
      exact double_le_jump _
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact hqi
      · exact hpres j (hkill j h)

local notation "b" => Fintype.card σ

variable [NeZero s]

/-- Kill the base derivations by taking cheap further derivatives.
The top kills ensure nilpotency with exponent at most `p ^ k`. -/
private theorem kill_base (hf₀ : f ≠ 0) (hf : DerivativeCertificate p bound F e d r f)
    (h : ∀ i, D p i k f = 0) (t : Finset σ) :
    ∃ g, g ≠ 0 ∧ DerivativeCertificate p bound F e d (r - t.card * P[k]) g ∧
      (∀ i, D p i k g = 0) ∧ ∀ i ∈ t, D p i 0 g = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨f, hf₀, by simpa, h, by simp⟩
  | @insert i t hit ih =>
    obtain ⟨g, hg₀, hg, htop, hbase⟩ := ih
    have he := htop i
    rw [← iterate_D_base] at he
    obtain ⟨n, hn, hne, hz⟩ := lastD i 0 hg₀ he
    rw [Finset.card_insert_of_notMem hit]
    refine ⟨_, hne, (hg.tangent i 0 n).mono le_rfl ?_, fun j => preserve i 0 (htop j) n, ?_⟩
    · rw [Fin.val_zero, pow_zero, mul_one, Nat.cast_add_one,
        add_mul, one_mul, ← sub_sub]
      gcongr
      exact_mod_cast hn.le
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | h
      · simpa only [Function.iterate_succ_apply'] using hz (n + 1) (by omega)
      · exact preserve i 0 (hbase j h) n


variable [PerfectRing K p] [Fintype σ]

private theorem le_jump_iterate (a n : ℕ) : a ≤ jump^[n] a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans ((show jump^[n] a ≤ jump (jump^[n] a) from by
      rw [jump, mul_comm]
      exact Nat.le_mul_of_pos_right _ (by omega)))

/-- Before removing a level, budget one full slot weight for all the
Wronskians and one for each coordinate used to take the Frobenius root. -/
private def room (m k : ℕ) : ℝ := 1 + ((m:ℝ)+1)*(k:ℝ)

private theorem descend {m : ℕ} (hm : m = Fintype.card σ) (hkl : k.val = l.val + 1)
    (ha : jump^[m] a ≤ p) (hf₀ : f ≠ 0)
    (hf : DerivativeCertificate p bound F e (a * P[k]) (room m k.val * P[k]) f) :
    ∃ g, g ≠ 0 ∧ DerivativeCertificate p bound F (e + 1)
      (jump^[m] a * P[l]) (room m l.val * P[l]) g := by
  classical
  subst m
  obtain ⟨q, hq₀, hq, hkill⟩ := eliminate_set hkl hf₀ hf Finset.univ
  rw [Finset.card_univ] at hq
  obtain ⟨u, hu₀, hu, _, hbase⟩ :=
    kill_base hq₀ hq (fun i => hkill i (Finset.mem_univ i)) Finset.univ
  obtain ⟨g, rfl⟩ := root_of_D p u (fun i => hbase i (Finset.mem_univ i))
  rw [Finset.card_univ] at hu
  have hp : p ≠ 0 := (Fact.out (p := p.Prime)).ne_zero
  have hdeg : (↑(jump^[Fintype.card σ] a):ℝ)*P[k] =
      (p:ℝ)*((↑(jump^[Fintype.card σ] a):ℝ)*P[l]) := by
    rw [hkl, pow_succ']
    ring
  have hloss : (↑(jump^[Fintype.card σ] a):ℝ)*P[l] ≤ P[k] := by
    rw [hkl, pow_succ']
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha) (by positivity)
  have hroom : room (Fintype.card σ) k.val * P[k] =
      room (Fintype.card σ) l.val * P[k] + ((Fintype.card σ:ℝ)+1)*P[k] := by
    simp only [room, hkl, Nat.cast_add, Nat.cast_one]
    ring
  have hr : (p:ℝ)*(room (Fintype.card σ) l.val * P[l]) ≤
      room (Fintype.card σ) k.val * P[k] -
      (↑(jump^[Fintype.card σ] a):ℝ)*P[l] - (Fintype.card σ:ℝ)*P[k] := by
    have hx : (p:ℝ)*(room (Fintype.card σ) l.val * P[l]) =
        room (Fintype.card σ) l.val * P[k] := by rw [hkl, pow_succ']; ring
    rw [hx,hroom]
    linarith only [hloss]
  exact ⟨g, (pow_ne_zero_iff hp).mp hu₀, (hu.mono hdeg.le hr).root⟩

/-- The degree multiplier is exactly one application of `jump` per
coordinate of each level removed. -/
private theorem project (k a : ℕ) (hk : k < s) (he : e + k = s - 1)
    (ha : jump^[Fintype.card σ*k] a < p) (hf₀ : f ≠ 0)
    (hf : DerivativeCertificate p bound F e (a*(p:ℝ)^k) (room (Fintype.card σ) k*(p:ℝ)^k) f) :
    ∃ g : MvPolynomial σ K, g ≠ 0 ∧ g.totalDegree ≤ jump^[Fintype.card σ*k] a ∧
      IdealRep p bound F ((p:ℝ)^(s-1)*jump^[Fintype.card σ*k] a)
        (aeval (fun i => X (i,0)^p^(s-1)) g) := by
  induction k generalizing a e f with
  | zero =>
    rw [Nat.add_zero] at he
    subst e
    simp only [mul_zero, Function.iterate_zero_apply] at ha ⊢
    rw [pow_zero, mul_one] at hf
    obtain ⟨g, rfl, hd⟩ := hf.deg.exists_base (by exact_mod_cast ha)
    have hg : g ≠ 0 := fun h => hf₀ (by rw [h, map_zero])
    refine ⟨map (iterateFrobenius K p (s-1)) g, ?_, (deg_one_nat_iff _).mp (hd.map _), ?_⟩
    · exact (map_ne_zero_iff _ (MvPolynomial.map_injective _ (RingHom.injective _))).mpr hg
    · have repr := hf.rep 0 (by simp [room])
      rw [invDeriv_zero, ← iterateFrobenius_def, rename_eq_aeval, map_aeval] at repr
      rw [aeval_eq_eval₂Hom, eval₂Hom_map_hom, RingHom.iterateFrobenius_comm]
      exact repr
  | succ k ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply] at ha ⊢
    obtain ⟨q, hq₀, hq⟩ := descend (k := ⟨_,hk⟩) (l := ⟨k,by omega⟩) rfl rfl
      ((le_jump_iterate (jump^[Fintype.card σ] a) (Fintype.card σ*k)).trans ha.le) hf₀ hf
    exact ih _ (by omega) (by omega) ha hq₀ hq

/-- For length at least two, the Witt derivative ideal contains a
nonzero equation in the base slots at the manuscript's degree
recurrence and derivative weight budget. The multiplier degrees are
bounded by the same recurrence times the top-slot weight. -/
public theorem identity_at_recurrence {a : ℕ} [Nonempty σ] (hs : 1 < s)
    (hp : jump^[Fintype.card σ*(s-1)] a < p)
    (hf : F ≠ 0) (hd : Deg (wt p) (a*(p:ℝ)^(s-1)) F) :
    ∃ g : MvPolynomial σ K, g ≠ 0 ∧ g.totalDegree ≤ jump^[Fintype.card σ*(s-1)] a ∧
      ∃ (I : Finset (σ × Fin s →₀ ℕ)) (R : (σ × Fin s →₀ ℕ) → WP σ s K),
        (∀ i ∈ I, Finsupp.weight (wt p) i ≤
          2*(Fintype.card σ:ℝ)*s*(p:ℝ)^(s-1) ∧
          Deg (wt p) ((jump^[Fintype.card σ*(s-1)] a:ℕ)*(p:ℝ)^(s-1)) (R i)) ∧
        aeval (fun i => X (i,0)^p^(s-1)) g = ∑ i ∈ I, R i*invDeriv p i F := by
  let W := 2*(Fintype.card σ:ℝ)*s*(p:ℝ)^(s-1)
  have hm : (1:ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have hk : s-1 < s := by omega
  have hroom : room (Fintype.card σ) (s-1)*(p:ℝ)^(s-1) ≤ W := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hs' : ((s-1:ℕ):ℝ) + 1 = s := by exact_mod_cast (show (s-1)+1 = s by omega)
    have hm' := mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) s)
    dsimp only [room]
    rw [show ((s-1:ℕ):ℝ) = (s:ℝ)-1 by linarith only [hs']]
    nlinarith only [hm,hm']
  have init := (DerivativeCertificate.initial (bound := W) (by positivity) hd).mono le_rfl hroom
  obtain ⟨g,hg,hdeg,R,hR,heq⟩ := project (s-1) a hk (Nat.zero_add _) hp hf init
  exact ⟨g,hg,hdeg,derivativeIndices p W F,R,
    fun i hi => ⟨(Finset.mem_filter.mp hi).2, by simpa only [mul_comm] using hR i⟩, heq⟩

/-- The stronger multiplier bound implies the explicit sum-of-steps
bound in the stated elimination identity. -/
public theorem identity_at_claimed_degrees {a : ℕ} [Nonempty σ] (hs : 1 < s)
    (hf : F ≠ 0) (hd : Deg (wt p) (a*(p:ℝ)^(s-1)) F) :
    let J := Fintype.card σ*(s-1)
    jump^[J] a < p →
    ∃ g : MvPolynomial σ K, g ≠ 0 ∧ g.totalDegree ≤ jump^[J] a ∧
      ∃ (I : Finset (σ × Fin s →₀ ℕ)) (R : (σ × Fin s →₀ ℕ) → WP σ s K),
        (∀ i ∈ I, Finsupp.weight (wt p) i ≤ 2*(Fintype.card σ:ℝ)*s*(p:ℝ)^(s-1) ∧
          Deg (wt p) (((J + ∑ j ∈ Finset.range J, jump^[j+1] a : ℕ):ℝ)*(p:ℝ)^(s-1)) (R i)) ∧
        aeval (fun i => X (i,0)^p^(s-1)) g = ∑ i ∈ I, R i*invDeriv p i F := by
  intro J hp
  obtain ⟨g,hg,hdeg,I,R,hR,eq⟩ := identity_at_recurrence hs hp hf hd
  have hJ : 0 < J := Nat.mul_pos Fintype.card_pos (by omega)
  have hj : J-1 < J := by omega
  have hsum : jump^[J] a ≤ ∑ j ∈ Finset.range J, jump^[j+1] a := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ J by omega)] using
      (Finset.single_le_sum (f := fun j => jump^[j+1] a) (fun j _ => Nat.zero_le _)
        (Finset.mem_range.mpr hj))
  have hsize : jump^[J] a ≤ J + ∑ j ∈ Finset.range J, jump^[j+1] a := by omega
  refine ⟨g,hg,hdeg,I,R,fun i hi => ⟨(hR i hi).1,(hR i hi).2.mono ?_⟩,eq⟩
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsize) (by positivity)

#print axioms identity_at_recurrence
#print axioms identity_at_claimed_degrees

end RadicalMultiplicity.FiniteElimination
