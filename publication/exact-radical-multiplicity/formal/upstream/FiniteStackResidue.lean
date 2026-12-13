import FiniteStackActivation
import FiniteWittDecoder
import FiniteMarkedTensor

/-! Select one common prime for the decoder, the split transport, the
rectangle, and the two-sided recovery of the assembled tensor. -/
namespace RadicalMultiplicity

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost OAI.NumberTheory.ABC.Decoder
open OAI.NumberTheory.ABC.Transport
open OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost (CanDecode)
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField Filter
open scoped Classical

noncomputable section

set_option maxHeartbeats 2000000 in
/-- For the actual common-list transport and fixed integer probe stack,
recurring decoders contradict activation. Both size budgets are paid
at one residue prime, after the integer tensors have been fixed. -/
theorem finiteStack_no_frequent_decoder
    {I Row Col : Type} [Fintype I] [Fintype Row] [Fintype Col] [Nonempty Row] [Nonempty Col]
    {n s : ℕ} [NeZero s] (W : PacketSys (G s ℤ)) {q : I → ℕ}
    {y : Option I → Fin n → ℤ} {L₀ U₀ hVia eVia eLeg : ℝ} {hLeg : Option I → ℝ}
    (N : FiniteWittNetwork W q y L₀ U₀ hVia eVia eLeg hLeg)
    (S : Option I → Bool → Matrix Row Col ℤ) (P : ColdPrice ℚ) (recover : Recovery P)
    {mask β lam B R₀ ζ : ℝ} (hn : 0 < n) (hm : 1 ≤ mask) (hβ : 0 < β)
    (hlam : 0 ≤ lam) (hprod : β*lam ≤ 1) (hgap : 8 ≤ β*lam*B)
    (hR : 1000 ≤ R₀) (hB : R₀^1000 < B) (hζ : 1/R₀ ≤ ζ) (hmR : mask ≤ 2*R₀)
    (hc : 1/R₀^3 ≤ (1/100)*β*lam/100)
    (hv : eVia ≤ Real.exp (-lam*B)) (he : eLeg ≤ Real.exp (-(10000/β)*B))
    (hI : (Fintype.card (Option I):ℝ) ≤ Real.exp (999*((n:ℝ)*B)))
    (hA : (Fintype.card (Box s L₀):ℝ) ≤ Real.exp B)
    (hC : (Fintype.card (Box s U₀):ℝ) ≤ Real.exp (mask*B))
    (hRows : Real.log (Nat.card Row)-Real.log (Nat.card Col) ≤ (n:ℝ)*R₀^4)
    (hDim : ∀ p [Fact p.Prime], (Nat.card (W p).V:ℝ) ≤ R₀*Nat.card (W p).B)
    (e : ℕ) (hSize : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      Nat.card (W p).B ≤ p^e ∧ Nat.card (W p).V ≤ p^e) :
    let scene := finitePriceScene mask β lam hm hβ hlam
    let R := fun i j => N.leg i j * N.via
    let lay := finiteStackLayout scene n I N.D (Box s L₀) (Box s U₀) Row Col
    let Z := finiteStack N.minus N.plus R (finiteStackTarget (S none false))
    let U := finiteStack N.minus N.plus R (finiteStackHelpers S)
    let mStar := ⌈Real.exp (100*((n:ℝ)*B))⌉₊
    (∀ j, 1 ≤ j → j ≤ mStar →
      P.val (wave lay scene.M j)
        (markedTensor j (Int.castRingHom ℚ ∘ U) (Int.castRingHom ℚ ∘ Z)) ≤
        j • P.val lay (Int.castRingHom ℚ ∘ U) + ↑((Flat.width scene.sites+1)*300/ζ)) →
    ¬ ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime),
      CanDecode β (fun i a => red p (S i a)) none (W p).π
        (fun i j (t : Box s U₀) => (W p).F (central s (y i j) * t.val)) := by
  intro scene R lay Z U mStar mark frequent
  let dec (p : ℕ) [Fact p.Prime] :=
    CanDecode β (fun i a => red p (S i a)) none (W p).π
      (fun i j (t : Box s U₀) => (W p).F (central s (y i j) * t.val))
  let split (p : ℕ) [Fact p.Prime] :=
    HasSplit lam (10000/β) B (fun i j =>
      discrepancy ((W p).F ∘ fun d => (N.minus d).val)
        ((W p).F ∘ fun d => central s (y i j) * (N.plus d).val) (red p (R i j)))
  let Witness (p : ℕ) := { hp : Fact p.Prime // @dec p hp ∧ @split p hp }
  let packet (p : ℕ) (r : Witness p) : ℕ := by
    letI : Fact p.Prime := r.1
    exact Nat.card (W p).B
  let ambient (p : ℕ) (r : Witness p) : ℕ := by
    letI : Fact p.Prime := r.1
    exact Nat.card (W p).V
  let c := Nat.card (Option I)*(Nat.card N.D^n)^2
  let width := max 2 (Flat.width scene.sites)
  let up := Int.castRingHom (𝓞 ℚ)
  have data : ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime) (r : Witness p),
      packet p r ≤ p^e ∧ ambient p r ≤ p^e := by
    refine (frequent.and_eventually ((N.eventually_split hv he).and hSize)).mono ?_
    rintro p ⟨⟨hp,hd⟩,hs,sz⟩
    refine ⟨hp,⟨hp,hd,@hs hp⟩,?_⟩
    exact @sz hp
  obtain ⟨p,hp,r,red₀,Q,b,back,szF,szT⟩ :=
    finiteMarked_recovery (focal lay scene.M scene.A scene.T mStar)
      (focus mStar (up ∘ U) (up ∘ Z)) P recover width n c e packet ambient data
  letI : Fact p.Prime := hp
  letI : DecidableEq (W p).B := Classical.decEq _
  let f (a : Box s L₀) := (W p).F a.val
  let g (i : Option I) (j : Fin n) (a : Box s U₀) := (W p).F (central s (y i j) * a.val)
  have hproj (a : G s ℤ) : (W p).π*(W p).F a = 1 := by
    convert (W p).left_inv a using 1
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply,h]
  have hf (a : Box s L₀) : (W p).π*f a = 1 := hproj _
  have hg (i j a) : (W p).π*g i j a = 1 := hproj _
  have hd : dec p := r.property.1
  have hsp : split p := r.property.2
  have hszT : Nat.card (TailIdx n (Option I) N.D (W p).B (W p).V) ≤ b := by
    refine le_trans (le_of_eq ?_) szT
    simp only [TailIdx,Nat.card_prod,Nat.card_fun,Nat.card_fin,packet,ambient,c,pow_two]
    ac_rfl
  have fullR (j : Fin n) : ((R none j).map (Int.castRingHom ℚ)).det ≠ 0 := by
    change ((Int.castRingHom ℚ).mapMatrix (R none j)).det ≠ 0
    rw [← (Int.castRingHom ℚ).map_det]
    intro hz
    exact (N.composite_good none j).det_ne (Int.cast_injective (α := ℚ)
      (hz.trans (map_zero (Int.castRingHom ℚ)).symm))
  have fullS := finiteStack_target_rank (F := ℚ) hβ.le S (W p).π g hg hd
  let c₀ := (1/100:ℝ)*β*lam/100
  have hRpos : 0 < R₀ := by linarith only [hR]
  have hBpos : 0 < B := (by positivity : 0 < R₀^1000).trans hB
  have hc' : 0 < c₀ := (by positivity : 0 < 1/R₀^3).trans_le hc
  have hcR : 1/c₀ ≤ R₀^3 := by
    apply (div_le_iff₀ hc').mpr
    have h := (div_le_iff₀ (by positivity : 0 < R₀^3)).mp hc
    change 1 ≤ c₀*R₀^3 at h
    rwa [mul_comm] at h
  have hgR : scene.g ≤ 4*R₀ := by change 2*mask ≤ _; linarith only [hmR]
  have ⟨log2,wireRoom⟩ := finitePrice_packet_wire_room hR hB hn hc' hcR scene.hg.le hgR (hDim p)
  have hwMid : (2:ℝ)/100 ≤ width := (by norm_num : (2:ℝ)/100 ≤ 2).trans (le_max_left ..)
  have test := finiteStack_test_at_cutoff β lam B mask N.minus N.plus
    (fun i j => red p (R i j)) (fun i a => red p (S i a)) (W p).π f g hf hg hd
    hm hBpos.le hβ hlam hprod hgap hI hA hC hsp Q back.mid hwMid hszT log2 wireRoom
  have logBox {X : Type} [Fintype X] [Nonempty X] {c : ℝ}
      (h : (Fintype.card X:ℝ) ≤ Real.exp c) :
      Real.log (Nat.card (Fin n → X)) ≤ (n:ℝ)*c := by
    have hc := Real.log_le_log (by positivity : 0 < (Fintype.card X:ℝ)) h
    rw [Real.log_exp] at hc
    simp only [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Real.log_pow]
    gcongr
  let incl := Int.castRingHom ℚ
  have hZ : P.val lay (incl ∘ Z) ≠ ⊥ := by
    have bm := (finiteStack_benchmark P.toPrice scene N.minus N.plus N.evenMinus N.evenPlus
      (fun i j => (R i j).map incl) (fun i a => (S i a).map incl) fullR fullS).2
    have hZmap : incl ∘ Z = finiteStack N.minus N.plus (fun i j => (R i j).map incl)
        (finiteStackTarget ((S none false).map incl)) := by
      rw [show Z = finiteStack N.minus N.plus R (finiteStackTarget (S none false)) from rfl,
        finiteStack_map]
      congr 1
      funext i j
      cases i <;> ext a b <;> simp [finiteStackTarget]
    rw [← hZmap] at bm
    intro eq
    exact WithBot.coe_ne_bot (le_bot_iff.mp (bm.trans_eq eq))
  have hUval : P.val lay (incl ∘ U) ≠ ⊥ := by
    intro hzero
    have hj : 1 ≤ mStar := by
      exact_mod_cast ((Real.one_le_exp (by positivity)).trans (Nat.le_ceil _))
    have low := mark 1 le_rfl hj
    rw [one_smul,hzero,WithBot.bot_add,le_bot_iff,P.val_eq_bot] at low
    have hz : incl ∘ Z = 0 := by
      funext x
      simpa [markedTensor] using congrFun low (0,fun _ => x)
    exact hZ (P.val_eq_bot.mpr hz)
  have hU : U ≠ 0 := by
    intro eq
    apply hUval
    rw [P.val_eq_bot,eq]
    funext x
    exact map_zero incl
  have hV : P.val lay (incl ∘ U) = ↑(P.real lay (incl ∘ U)) :=
    P.val_eq_real _ (fun eq => hUval (P.val_eq_bot.mpr eq))
  have mark' (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ mStar) :
      P.val (wave lay scene.M j) (markedTensor j (incl ∘ U) (incl ∘ Z)) ≤
        ↑((j:ℝ)*P.real lay (incl ∘ U)+(Flat.width scene.sites+1)*300/ζ) := by
    have h := mark j hj hj'
    change _ ≤ j • P.val lay (incl ∘ U) + ↑((Flat.width scene.sites+1)*300/ζ) at h
    rwa [hV,← WithBot.coe_nsmul,nsmul_eq_mul,← WithBot.coe_add] at h
  exact finiteStack_activation_at_cutoff red₀ Q P mask β lam hm hβ hlam hprod
    N.minus N.plus N.evenMinus N.evenPlus R S fullR fullS hn hR hB hζ hmR hc
    (logBox hA) (by simpa only [mul_comm mask,mul_assoc] using logBox hC)
    hRows (hDim p) hU mark' back (le_max_right ..)
    (by simpa only [Nat.card_fun,Nat.card_fin,packet] using szF) test

#print axioms finiteStack_no_frequent_decoder

end
end RadicalMultiplicity
