import OAI.NumberTheory.EffectiveVojta.Obstruction.CongruenceCost
import OAI.NumberTheory.ABC.Cost.UpperRecovery
import OAI.NumberTheory.ABC.HeightPrice.Close
import RadicalMultiplicity.FiniteWittScales
import Mathlib.SetTheory.Cardinal.NatCard

/-! The local readout at the label site, two marked-tensor transfers,
and recovery at a sufficiently large finite certificate prime. -/

namespace RadicalMultiplicity

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField Filter

/-- The helper stack has a zero block at the distinguished label. -/
def finiteHelperStack {I X : Type} (u : I → X → ℤ) (z : X × Option I) : ℤ :=
  z.2.elim 0 (fun i => u i z.1)

/-- The target block occupies only the distinguished label. -/
def finiteTargetStack {I X : Type} (t : X → ℤ) (z : X × Option I) : ℤ :=
  z.2.elim (t z.1) (fun _ => 0)

private def readHelper {I X : Type} (i : I) (b : Bool) (z : X × Option I) : X × Option I :=
  if b then (z.1, z.2.elim (some i) (fun _ => none)) else z

private theorem readHelper_local {I X : Type} (i : I) (M : Plane) (L : Layout Plane X) :
    ((Layout.atom M Bool).prod (L.prod (Layout.atom M (Option I)))).Local
      (L.prod (Layout.atom M (Option I))) (fun (b,z) => readHelper i b z) := by
  rintro s ⟨b, x, j⟩ ⟨b', x', j'⟩ ⟨hb, hx, hj⟩
  refine ⟨?_, ?_⟩
  · simpa [readHelper, apply_ite] using hx
  · intro hs
    obtain rfl : b = b' := hb hs
    obtain rfl : j = j' := hj hs
    cases b <;> simp [readHelper]

/-- The target difference is obtained from the helper stack by one
transfer. A second transfer inserts the actual first target block.
The label selection is a local operation at the label site. -/
theorem finiteMarked_stack_price {I X K : Type} [Fintype I] [Nonempty I] [Finite X]
    [Field K] [NumberField K] (L₀ : Layout Plane X) (M : Plane)
    {s : Finset Plane} (hM : M ∈ s) {P : ColdPrice K} (menu : HeightPrice.Menu P)
    {m : ℕ} {ζ h e : ℝ} (hζ : 0 < ζ) (hζ' : 2 * ζ ≤ 1) (hh : 0 ≤ h)
    (he : 0 ≤ e) (hme : (m : ℝ) * e ≤ ζ * h / 4)
    (size : 16 + 8 * Real.log (Nat.card (Fin m × (Fin m → X × Option I))) ≤ ζ * h)
    (u : I → X → ℤ) (delta first : X → ℤ)
    (heightU : ∀ i x, |(u i x : ℝ)| ≤ Real.exp e)
    (delta_size : ∀ x, |(delta x : ℝ)| ≤ Real.exp (4 * h))
    (first_size : ∀ x, |(first x : ℝ)| ≤ Real.exp (4 * h))
    (d : I → ℤ) (hd : Pairwise fun i j => IsCoprime (d i) (d j))
    (delta_gain : ∀ x, |(delta x : ℝ)| ≤ Real.exp (Real.log |(↑(∏ i, d i) : ℝ)| - 3 * ζ * h / 4))
    (cong : ∀ i x, d i ∣ delta x - u i x)
    (g : ℤ) (first_gain : ∀ x, |(first x : ℝ)| ≤ Real.exp (Real.log |(g : ℝ)| - 3 * ζ * h / 4))
    (first_cong : ∀ x, g ∣ first x - delta x)
    (hL : (L₀.prod (Layout.atom M (Option I))).supp ⊆ s) :
    let L := L₀.prod (Layout.atom M (Option I))
    let U := Int.castRingHom K ∘ finiteHelperStack u
    let C := Int.castRingHom K ∘ finiteTargetStack (I := I) first
    P.val (wave L M m) (markedTensor m U C) ≤
      m • P.val L U + ↑((Flat.width s + 1) * 300 / ζ) := by
  intro L U C
  let U₀ := finiteHelperStack u
  let C₀ := finiteTargetStack (I := I) first
  let Δ := finiteTargetStack (I := I) delta
  let fee := (Flat.width s + 1) * 300 / (2 * ζ)
  let up := Int.castRingHom K
  have sizeU (z : X × Option I) : |(U₀ z : ℝ)| ≤ Real.exp e := by
    rcases z with ⟨x, _ | i⟩
    · simp only [U₀, finiteHelperStack, Option.elim, Int.cast_zero, abs_zero, Real.exp_nonneg]
    · exact heightU i x
  have cheap (i : I) : P.val (wave L M m) (markedTensor m U (up ∘ U₀ ∘ readHelper i true)) ≤
      m • P.val L U :=
    markedTensor_pull P m _ _ (fun (b,z) => readHelper i b z)
      (readHelper_local i M L₀) (fun _ => rfl) (fun _ => rfl)
  have modHelper (i : I) (z : X × Option I) : d i ∣ Δ z - (U₀ ∘ readHelper i true) z := by
    rcases z with ⟨x, _ | j⟩
    · exact cong i x
    · change d i ∣ (0 : ℤ) - 0
      simp
  have lift_bound {v : X → ℤ} {a : ℝ} (hv : ∀ x, |(v x : ℝ)| ≤ Real.exp a)
      (z : X × Option I) : |(finiteTargetStack v z : ℝ)| ≤ Real.exp a := by
    rcases z with ⟨x, _ | i⟩
    · exact hv x
    · simp only [finiteTargetStack, Option.elim, Int.cast_zero, abs_zero, Real.exp_nonneg]
  have first_step : P.val (wave L M m) (markedTensor m U (up ∘ Δ)) ≤ m • P.val L U + ↑fee :=
    transfer_markedTensor menu hL hM hζ hζ' hh size U₀ he sizeU hme d hd Δ
      (fun i => U₀ ∘ readHelper i true) (lift_bound delta_size) (lift_bound delta_gain) modHelper cheap
  have second_step : P.val (wave L M m) (markedTensor m U C) ≤ (m • P.val L U + ↑fee) + ↑fee := by
    refine transfer_markedTensor menu hL hM hζ hζ' hh size U₀ he sizeU hme (fun _ : Unit => g)
      (fun _ _ h => (h (Subsingleton.elim ..)).elim) C₀ (fun _ => Δ) (lift_bound first_size) ?_ ?_ ?_
    · simpa only [Fintype.prod_unique] using lift_bound first_gain
    · intro _ z
      rcases z with ⟨x, _ | i⟩
      · exact first_cong x
      · change g ∣ (0 : ℤ) - 0
        simp
    · intro _
      exact first_step
  rw [add_assoc, ← WithBot.coe_add] at second_step
  have eFee : fee + fee = (Flat.width s + 1) * 300 / ζ := by dsimp [fee]; field_simp; ring
  rwa [eFee] at second_step

/-- Choose one sufficiently large certificate prime after all the
characteristic-zero tensors and their layouts have been fixed. The
bound covers the focal tensor and the rectangle calculation. -/
theorem finiteMarked_recovery {X : Type} [Finite X] (L : Layout Plane X) (F : X → 𝓞 ℚ)
    (P : ColdPrice ℚ) (recover : Recovery P) (w : ℝ) (n c e : ℕ)
    {Witness : ℕ → Type} (pack ambient : ∀ p, Witness p → ℕ)
    (certificates : ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime) (r : Witness p),
      pack p r ≤ p^e ∧ ambient p r ≤ p^e) :
    ∃ (p : ℕ) (_ : Fact p.Prime) (r : Witness p) (red : 𝓞 ℚ →+* ZMod p)
      (R : UpperPrice (ZMod p)) (budget : ℕ),
      R.Recovers w budget P red L F ∧
      Nat.card X * (pack p r ^ n)^2 ≤ budget ∧
      c * (pack p r ^ n * ambient p r ^ n) ≤ budget := by
  obtain ⟨p, ⟨hp, r, hb, hv⟩, hr, hx, hc⟩ :=
    (certificates.and_eventually ((recover L F w (1 + e * n * 2)).and
      ((eventually_ge_atTop (Nat.card X)).and (eventually_ge_atTop c)))).exists
  let red : 𝓞 ℚ →+* ZMod p := (Int.castRingHom _).comp Rat.ringOfIntegersEquiv.toRingHom
  obtain ⟨R, hR⟩ := hr red
  refine ⟨p, hp, r, red, R, _, hR, ?_, ?_⟩
  · exact (Nat.mul_le_mul hx (pow_le_pow_left' (pow_le_pow_left' hb n) 2)).trans_eq (by
      simp [pow_add, pow_mul])
  · exact (Nat.mul_le_mul hc (Nat.mul_le_mul (pow_le_pow_left' hb n) (pow_le_pow_left' hv n))).trans_eq (by
      simp [pow_add, pow_mul, pow_two, mul_assoc])

/-- The finite marked word meets both transfer size conditions at the
height cutoff. The bound is uniform up to the last permitted position. -/
theorem finiteMarked_budget {X m : ℕ} {A : Type} [Finite A] [Nonempty A]
    (hX : 20000 ≤ X) {H T R ζ : ℝ} (hH : (2:ℝ)^(X^2) < H) (hT : H ≤ T)
    (hR : 1 ≤ R) (hRX : R ≤ X) (hζ : 1/R ≤ ζ)
    (hm : 0 < m) (hm' : m ≤ ⌈Real.exp (100*(X:ℝ))⌉₊)
    (hA : Real.log (Nat.card A) ≤ 10*(X:ℝ)*H) :
    (m:ℝ) * (2 * Real.exp (-150*(X:ℝ)) * (T*H)) ≤ ζ*(T*H)/4 ∧
      16+8*Real.log (Nat.card (Fin m × (Fin m → A))) ≤ ζ*(T*H) := by
  let x : ℝ := X
  have hx : 20000 ≤ x := by dsimp [x]; exact_mod_cast hX
  have hx₀ : 0 ≤ x := by linarith only [hx]
  have hR₀ := zero_lt_one.trans_le hR
  have hheight := finiteWitt_height_room hX hH
  have hH₀ := (Real.exp_pos _).trans hheight
  have hT₀ := hH₀.trans_le hT
  have hHbig : 100 ≤ H := by linarith only [hx,hheight,Real.add_one_le_exp (10000*x)]
  have hmR : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hExp : 1 ≤ Real.exp (100*x) := Real.one_le_exp (by positivity)
  have hmU : (m:ℝ) ≤ 2*Real.exp (100*x) :=
    ((Nat.cast_le.mpr hm').trans (Nat.ceil_lt_add_one (Real.exp_nonneg _)).le).trans
      (by linarith only [hExp])
  have hRexp : 16*R ≤ Real.exp (50*x) := by linarith only [hRX, hx, Real.add_one_le_exp (50*x)]
  have he : 4 * Real.exp (-50*x) ≤ ζ/4 := by
    have h := mul_le_mul_of_nonneg_right hRexp (Real.exp_nonneg (-50*x))
    rw [← Real.exp_add, show 50*x + -50*x = 0 by ring, Real.exp_zero] at h
    refine (show 4 * Real.exp (-50*x) ≤ (1/R)/4 by
      rw [div_div]
      apply (le_div_iff₀ (show 0 < R*4 by positivity)).mpr
      linarith only [h]).trans ?_
    exact div_le_div_of_nonneg_right hζ (by norm_num)
  constructor
  · calc
      _ ≤ (2*Real.exp (100*x)) * (2 * Real.exp (-150*x) * (T*H)) :=
        mul_le_mul_of_nonneg_right hmU (by positivity)
      _ = (4*Real.exp (-50*x))*(T*H) := by
        rw [show -50*x = 100*x + -150*x by ring, Real.exp_add]; ring
      _ ≤ (ζ/4)*(T*H) := mul_le_mul_of_nonneg_right he (by positivity)
      _ = _ := by ring
  · have hab : 0 < (Nat.card A : ℝ) := Nat.cast_pos.mpr Nat.card_pos
    have hlog : Real.log (m:ℝ) ≤ 101*x := by
      have h := Real.log_le_log hmR hmU
      rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (Real.exp_ne_zero _), Real.log_exp] at h
      linarith only [h,hx,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.cast_mul, Nat.cast_pow,
      Real.log_mul hmR.ne' (pow_ne_zero _ hab.ne'), Real.log_pow]
    have hbudget : 16+8*(Real.log (m:ℝ) + (m:ℝ)*Real.log (Nat.card A)) ≤ 200*x*Real.exp (100*x)*H := by
      have h₁ := mul_le_mul hA hmU hmR.le (by positivity : 0 ≤ 10*x*H)
      have hb₁ : 100*x ≤ x*Real.exp (100*x)*H := by
        have hh := mul_le_mul hHbig hExp (by norm_num : (0:ℝ) ≤ 1) hH₀.le
        nlinarith only [mul_le_mul_of_nonneg_right hh hx₀]
      nlinarith only [h₁,hlog,hb₁,hx]
    have hbig : 200*R*x ≤ Real.exp (9900*x) := by
      have h := Real.pow_div_factorial_le_exp (9900*x) (by positivity) 2
      norm_num [Nat.factorial] at h
      nlinarith only [h, mul_le_mul_of_nonneg_right hRX hx₀, sq_nonneg x]
    have hlarge : 200*R*x*Real.exp (100*x) ≤ H := calc
      _ ≤ Real.exp (9900*x)*Real.exp (100*x) := mul_le_mul_of_nonneg_right hbig (Real.exp_nonneg _)
      _ = Real.exp (10000*x) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ H := hheight.le
    refine hbudget.trans ?_
    have hdiv : 200*x*Real.exp (100*x) ≤ H/R := (le_div_iff₀ hR₀).mpr (by
      nlinarith only [hlarge])
    calc
      _ ≤ H/R*H := mul_le_mul_of_nonneg_right hdiv hH₀.le
      _ ≤ T/R*H := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hT hR₀.le) hH₀.le
      _ = (1/R)*(T*H) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hζ (by positivity)

/-- At the chosen packet precision, the simulation-prime supply and the
finite word budget pay for the first transfer and both word sizes. Only
the gain modulus of the target block needs a separate entry estimate. -/
theorem finiteMarked_cutoff_price {I X K : Type} [Fintype I] [Nonempty I]
    [Finite X] [Nonempty X] [Field K] [NumberField K]
    (L₀ : Layout Plane X) (M : Plane) {s : Finset Plane} (hM : M ∈ s)
    {P : ColdPrice K} (menu : HeightPrice.Menu P) {x T : ℕ} (hx : 20000 ≤ x)
    {H R ζ : ℝ} (hH : (2:ℝ)^(x^2) < H) (hT : H ≤ (T:ℝ))
    (hR : 1 ≤ R) (hRx : R ≤ x) (hζ : 1/R ≤ ζ) (hζ' : 2*ζ ≤ 1)
    {m : ℕ} (hm : 0 < m) (hm' : m ≤ ⌈Real.exp (100*(x:ℝ))⌉₊)
    (hIndex : Real.log (Nat.card (X × Option I)) ≤ 10*(x:ℝ)*H)
    (primes : I → ℕ) (inj : Function.Injective primes)
    (count : Real.exp (900*(x:ℝ)) ≤ Fintype.card I) (prime : ∀ i, (primes i).Prime)
    (prime_lo : ∀ i, Real.exp (-400*(x:ℝ))*H ≤ Real.log (primes i))
    (u : I → X → ℤ) (delta first : X → ℤ)
    (hu : ∀ i j, |(u i j:ℝ)| ≤ Real.exp (2*Real.exp (-150*(x:ℝ))*((T:ℝ)*H)))
    (hdelta : ∀ j, |(delta j:ℝ)| ≤ Real.exp (4*((T:ℝ)*H)))
    (hfirst : ∀ j, |(first j:ℝ)| ≤ Real.exp (4*((T:ℝ)*H)))
    (cong : ∀ i j, (primes i:ℤ)^⌊Real.exp (-10*(x:ℝ))*T⌋₊ ∣ delta j - u i j)
    (g : ℤ) (gain : ∀ j, |(first j:ℝ)| ≤ Real.exp (Real.log |(g:ℝ)| - 3*ζ*((T:ℝ)*H)/4))
    (gcong : ∀ j, g ∣ first j - delta j)
    (hL : (L₀.prod (Layout.atom M (Option I))).supp ⊆ s) :
    let L := L₀.prod (Layout.atom M (Option I))
    let U := Int.castRingHom K ∘ finiteHelperStack u
    let C := Int.castRingHom K ∘ finiteTargetStack (I := I) first
    P.val (wave L M m) (markedTensor m U C) ≤
      m • P.val L U + ↑((Flat.width s + 1)*300/ζ) := by
  let b := ⌊Real.exp (-10*(x:ℝ))*T⌋₊
  let d (i : I) := (primes i : ℤ)^b
  have pair : Pairwise fun i j => IsCoprime (d i) (d j) := fun i j hij => by
    have h := ((Nat.coprime_primes (prime i) (prime j)).mpr (inj.ne hij)).pow b b
    simpa only [d, ← Nat.cast_pow] using h.isCoprime
  have hprod : (↑(∏ i, d i) : ℝ) = ((∏ i, primes i ^ b : ℕ) : ℝ) := by
    simp only [d, Int.cast_prod, Int.cast_pow, Int.cast_natCast, Nat.cast_prod, Nat.cast_pow]
  have hmass : 5*((T:ℝ)*H) ≤ Real.log |(↑(∏ i, d i) : ℝ)| := by
    rw [hprod, abs_of_nonneg (by positivity)]
    exact finiteWitt_simulation_supply hx hH hT primes count prime prime_lo
  have hH₀ := (Real.exp_pos _).trans (finiteWitt_height_room hx hH)
  have h₀ : 0 ≤ (T:ℝ)*H := by positivity
  have hζ₀ : 0 < ζ := (by positivity : 0 < 1/R).trans_le hζ
  obtain ⟨hmul, hsize⟩ := finiteMarked_budget hx hH hT hR hRx hζ hm hm' hIndex
  refine finiteMarked_stack_price L₀ M hM menu hζ₀ hζ' h₀ (by positivity)
    hmul hsize u delta first hu hdelta hfirst d pair ?_ cong g gain gcong hL
  intro j
  refine (hdelta j).trans (Real.exp_le_exp.mpr ?_)
  nlinarith only [hmass, h₀, mul_le_mul_of_nonneg_right hζ' h₀]

/-- The rational height price and its recovery property can be fixed
before choosing any of the certificate primes. -/
theorem finiteMarked_rational_price :
    ∃ P : ColdPrice ℚ, Nonempty (HeightPrice.Menu P) ∧ Recovery P := by
  obtain ⟨P, menu, pf⟩ := HeightPrice.exists_price ℚ
  exact ⟨P, ⟨menu⟩, recovery_of_productFormulaAt P pf⟩

/-- Charge the channel height separately from the probe height. The
transported probe entry is the product of the channel entries times
one probe entry. -/
theorem finiteMarked_transport_size {n : ℕ} (v : Fin n → ℤ) (probe : ℤ)
    {r c : ℝ} (hv : ∀ j, |(v j:ℝ)| ≤ Real.exp r)
    (hp : |(probe:ℝ)| ≤ Real.exp c) :
    |(((∏ j, v j)*probe : ℤ):ℝ)| ≤ Real.exp ((n:ℝ)*r+c) := by
  rw [Int.cast_mul, Int.cast_prod, abs_mul, Finset.abs_prod, Real.exp_add, Real.exp_nat_mul]
  refine mul_le_mul ?_ hp (abs_nonneg _) (by positivity)
  calc
    _ ≤ ∏ _j : Fin n, Real.exp r :=
      Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) (fun j _ => hv j)
    _ = _ := by simp

/-- The channel congruences and the probe congruence combine with the
same simulation modulus on the transported entry. -/
theorem finiteMarked_transport_congruence {n : ℕ} (v w : Fin n → ℤ)
    (probe helper modulus : ℤ) (hv : ∀ j, modulus ∣ v j - w j)
    (hp : modulus ∣ probe - helper) :
    modulus ∣ (∏ j, v j)*probe - (∏ j, w j)*helper := by
  apply Int.modEq_iff_dvd.mp
  have h (j : Fin n) : w j ≡ v j [ZMOD modulus] := Int.modEq_iff_dvd.mpr (hv j)
  have prod : (∏ j, w j) ≡ (∏ j, v j) [ZMOD modulus] := by
    classical
    let S : Finset (Fin n) := Finset.univ
    change (∏ j ∈ S, w j) ≡ (∏ j ∈ S, v j) [ZMOD modulus]
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.prod_insert has, Finset.prod_insert has]
      exact (h a).mul ih
  exact prod.mul (Int.modEq_iff_dvd.mpr hp)

/-- The target channel budget uses one quarter of the gain in the
first probe block, leaving the three quarters needed by the transfer. -/
theorem finiteMarked_transport_gain {n : ℕ} (v : Fin n → ℤ) (probe g : ℤ)
    {r h ζ : ℝ} (hv : ∀ j, |(v j:ℝ)| ≤ Real.exp r)
    (hr : (n:ℝ)*r ≤ ζ*h/4)
    (hp : |(probe:ℝ)| ≤ Real.exp (Real.log |(g:ℝ)|-ζ*h)) :
    |(((∏ j, v j)*probe : ℤ):ℝ)| ≤ Real.exp (Real.log |(g:ℝ)|-3*ζ*h/4) :=
  (finiteMarked_transport_size v probe hv hp).trans
    (Real.exp_le_exp.mpr (by linarith only [hr]))

/-- Assemble the integer entries of all three stacks from the same
transport channels. The output conditions are the entry hypotheses
of `finiteMarked_cutoff_price`. -/
theorem finiteMarked_transport_entries {I X : Type} {n : ℕ} {x h ζ : ℝ}
    (hx : 0 ≤ x) (hh : 1 ≤ h) (hζ : ζ ≤ 1)
    (v : Option I → X → Fin n → ℤ) (A B : X → ℤ) (D : I → X → ℤ)
    (d : I → ℤ) (g : ℤ) (rT : ℝ) (rH : I → ℝ)
    (hT : ∀ j k, |(v none j k:ℝ)| ≤ Real.exp rT)
    (hH : ∀ i j k, |(v (some i) j k:ℝ)| ≤ Real.exp (rH i))
    (rT_bound : (n:ℝ)*rT ≤ ζ*h/4)
    (rH_bound : ∀ i, (n:ℝ)*rH i ≤ Real.exp (-200*x)*h)
    (hA : ∀ j, |(A j:ℝ)| ≤ Real.exp h) (hB : ∀ j, |(B j:ℝ)| ≤ Real.exp h)
    (hD : ∀ i j, |(D i j:ℝ)| ≤ Real.exp (Real.exp (-150*x)*h))
    (simV : ∀ i j k, d i ∣ v none j k - v (some i) j k)
    (simD : ∀ i j, d i ∣ A j - B j - D i j)
    (gainA : ∀ j, |(A j:ℝ)| ≤ Real.exp (Real.log |(g:ℝ)|-ζ*h))
    (divB : ∀ j, g ∣ B j) :
    let U (i : I) (j : X) := (∏ k, v (some i) j k)*D i j
    let Δ (j : X) := (∏ k, v none j k)*(A j-B j)
    let C (j : X) := (∏ k, v none j k)*A j
    (∀ i j, |(U i j:ℝ)| ≤ Real.exp (2*Real.exp (-150*x)*h)) ∧
    (∀ j, |(Δ j:ℝ)| ≤ Real.exp (4*h)) ∧
    (∀ j, |(C j:ℝ)| ≤ Real.exp (4*h)) ∧
    (∀ i j, d i ∣ Δ j - U i j) ∧
    (∀ j, |(C j:ℝ)| ≤ Real.exp (Real.log |(g:ℝ)|-3*ζ*h/4)) ∧
    ∀ j, g ∣ C j - Δ j := by
  intro U Δ C
  have Hroom : Real.exp (-200*x)*h ≤ Real.exp (-150*x)*h :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hx])) (by linarith only [hh])
  have Troom : (n:ℝ)*rT ≤ h/4 := rT_bound.trans (by
    linarith only [mul_le_mul_of_nonneg_right hζ (show 0 ≤ h by linarith only [hh])])
  have hAB (j : X) : |((A j-B j:ℤ):ℝ)| ≤ Real.exp (2*h) := by
    rw [Int.cast_sub, show 2*h = h+h by ring, Real.exp_add]
    refine (abs_sub _ _).trans ((add_le_add (hA j) (hB j)).trans ?_)
    have exp₂ : 2 ≤ Real.exp h := by linarith only [Real.add_one_le_exp h, hh]
    linarith only [mul_le_mul_of_nonneg_right exp₂ (Real.exp_nonneg h)]
  refine ⟨fun i j => ?_, fun j => ?_, fun j => ?_, fun i j => ?_, fun j => ?_, fun j => ?_⟩
  · exact (finiteMarked_transport_size _ _ (hH i j) (hD i j)).trans
      (Real.exp_le_exp.mpr (by linarith only [rH_bound i,Hroom]))
  · exact (finiteMarked_transport_size _ _ (hT j) (hAB j)).trans
      (Real.exp_le_exp.mpr (by linarith only [Troom,hh]))
  · exact (finiteMarked_transport_size _ _ (hT j) (hA j)).trans
      (Real.exp_le_exp.mpr (by linarith only [Troom,hh]))
  · exact finiteMarked_transport_congruence _ _ _ _ _ (simV i j) (simD i j)
  · exact finiteMarked_transport_gain _ _ _ (hT j) rT_bound (gainA j)
  · change g ∣ (∏ k, v none j k)*A j - (∏ k, v none j k)*(A j-B j)
    rw [← mul_sub, sub_sub_cancel]
    exact dvd_mul_of_dvd_right (divB j) _

/-- The two copied channel lists and the tagged probe indices fit
the stack-index budget used for marked words. -/
theorem finiteMarked_index_budget {D B I : Type} [Finite D] [Nonempty D]
    [Finite B] [Nonempty B] [Finite I] {X n : ℕ} (hX : 1 ≤ X) (hn : n ≤ X)
    {H : ℝ} (hH : 1000 ≤ H)
    (hD : Real.log (Nat.card D) ≤ H) (hB : Real.log (Nat.card B) ≤ 2*H)
    (hI : (Nat.card I:ℝ)+1 ≤ Real.exp (999*(X:ℝ))) :
    Real.log (Nat.card ((Fin n → D) × (Fin n → D) × B × Option I)) ≤ 10*(X:ℝ)*H := by
  have dpos : (0:ℝ) < Nat.card D := Nat.cast_pos.mpr Nat.card_pos
  have bpos : (0:ℝ) < Nat.card B := Nat.cast_pos.mpr Nat.card_pos
  have ipos : (0:ℝ) < (Nat.card I:ℝ)+1 := by positivity
  have h := Real.log_le_log ipos hI
  rw [Real.log_exp] at h
  simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin, Finite.card_option, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_add, Nat.cast_one]
  have tail := mul_pos bpos ipos
  have all := mul_pos (pow_pos dpos n) tail
  rw [Real.log_mul (pow_ne_zero _ dpos.ne') all.ne',
    Real.log_mul (pow_ne_zero _ dpos.ne') tail.ne',
    Real.log_mul bpos.ne' ipos.ne', Real.log_pow]
  have h₀ : (1:ℝ) ≤ X := by exact_mod_cast hX
  have hn' : (n:ℝ) ≤ X := by exact_mod_cast hn
  have h₁ := mul_le_mul hD hn' (by positivity : (0:ℝ) ≤ n) (by linarith only [hH])
  have h₂ := mul_le_mul_of_nonneg_right h₀ (show 0 ≤ H by linarith only [hH])
  have h₃ := mul_le_mul_of_nonneg_right hH (Nat.cast_nonneg (α := ℝ) X)
  linarith only [h₁,h₂,h₃,hB,h]

#print axioms finiteMarked_stack_price
#print axioms finiteMarked_recovery
#print axioms finiteMarked_budget
#print axioms finiteMarked_cutoff_price
#print axioms finiteMarked_rational_price
#print axioms finiteMarked_transport_size
#print axioms finiteMarked_transport_congruence
#print axioms finiteMarked_transport_gain
#print axioms finiteMarked_transport_entries
#print axioms finiteMarked_index_budget

end RadicalMultiplicity
