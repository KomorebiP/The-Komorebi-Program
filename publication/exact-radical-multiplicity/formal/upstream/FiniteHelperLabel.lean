import FiniteHelpers
import FiniteCutoffPlan

/-! Assemble all integer helper data into the same digit slots as the
target, with one uniform height bound. -/

namespace RadicalMultiplicity

open scoped BigOperators

abbrev FiniteHelperPart (I J : Type) (N : ℕ) := J ⊕ (Fin N ⊕ (I ⊕ Fin N))

/-- The integer encoded by each part of a label. -/
def finiteHelperValues {I J : Type} {N : ℕ}
    (g : Fin N → ℕ) (x : J → ℤ) (q : I → ℤ) (h : Fin N → ℤ) :
    FiniteHelperPart I J N → ℤ
  | .inl j => x j
  | .inr (.inl i) => g i
  | .inr (.inr (.inl i)) => q i
  | .inr (.inr (.inr i)) => h i

/-- The base, units digits, and the existing higher-digit slots. -/
def finiteHelperLabel {I : Type} {J : I → Type}
    (base : ℤ) (unit : I → ℤ) (digit : ∀ i, J i → ℤ) :
    Option ((i : I) × Option (J i)) → ℤ
  | none => base
  | some ⟨i, none⟩ => unit i
  | some ⟨i, some j⟩ => digit i j

private theorem finiteHelper_bezout_power {A M N L : ℤ} (hL : 2 ≤ L)
    (hA : 0 ≤ A) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hAL : A ≤ L) (hML : M ≤ L) (hNL : N ≤ L) :
    M + (1 + N*(M*A))*(A+1+N*(A*A)) ≤ L^9 := by
  have hL₀ : 0 ≤ L := by omega
  have h₁ : 1 ≤ L^3 := one_le_pow₀ (by omega)
  have h₂ : L ≤ L^3 := le_self_pow₀ (by omega) (by decide)
  have h₃ : N*(M*A) ≤ L^3 := by
    convert mul_le_mul hNL (mul_le_mul hML hAL hA hL₀) (mul_nonneg hM hA) hL₀ using 1 <;> ring
  have h₄ : N*(A*A) ≤ L^3 := by
    convert mul_le_mul hNL (mul_le_mul hAL hAL hA hL₀) (mul_nonneg hA hA) hL₀ using 1 <;> ring
  have h₅ : 7 ≤ L^3 := (by decide : (7:ℤ) ≤ 2^3).trans (pow_le_pow_left₀ (by decide) hL _)
  calc
    _ ≤ L + (2*L^3)*(3*L^3) := add_le_add hML (mul_le_mul
      (by linarith only [h₁,h₃]) (by linarith only [h₁,h₂,h₄,hAL]) (by positivity) (by positivity))
    _ ≤ 7*L^6 := by
      have hh : L ≤ L^6 := le_self_pow₀ (by omega) (by decide)
      linarith only [hh]
    _ ≤ _ := by
      simpa only [← pow_add] using (mul_le_mul_of_nonneg_right h₅ (pow_nonneg hL₀ 6))

/-- The CRT and Bézout sizes bound every encoded integer by the same
prime power. The parameter `E` here is the maximal quotient exponent
and `U` bounds it and each Bézout exponent. -/
private theorem finiteHelper_integer_power {I J : Type} [Fintype J]
    {ℓ s N E U K : ℕ} (hℓ : 2 ≤ ℓ) (hK : 1 ≤ K) (hs : s ≤ K) (hN : N ≤ K)
    (hU : s*2^N*U ≤ K) (hU₁ : 1 ≤ U) (hE : E ≤ U)
    (b : Fin N → ℕ) (hb : ∀ i, b i ≤ U)
    (v : Fin N → ℕ) (hv : ∀ i, 0 < v i) (hprod : (∏ i, v i) ≤ (ℓ^s)^(2^N-1))
    (x : J → ℤ) (q : I → ℤ) (h : Fin N → ℤ) (c : I → J → ℤ)
    (hc : ∀ i, ∑ j, |c i j| ≤ (K:ℤ))
    (hx : ∀ j, 0 ≤ x j ∧ x j < ((ℓ^s : ℕ):ℤ)*((∏ i, v i)^E:ℕ))
    (hq : ∀ i, |q i| ≤ (∑ j, |c i j|)*(((ℓ^s : ℕ):ℤ)*((∏ i, v i)^E:ℕ)))
    (hh : let A := ∏ i, (v i:ℤ)^b i
      ∀ i, |h i| ≤ (ℓ^s : ℕ) + (1+(N:ℤ)*(((ℓ^s : ℕ):ℤ)*A))*(A+1+(N:ℤ)*(A*A))) :
    ∀ i, |finiteHelperValues v x q h i| ≤ (ℓ:ℤ)^(9*K) := by
  classical
  let L := (ℓ:ℤ)^K
  let P : ℕ := ∏ i, v i
  have hℓ₀ : (0:ℤ) ≤ ℓ := by positivity
  have hℓ₁ : 1 ≤ ℓ := by omega
  have hL : 2 ≤ L := by
    have hle := pow_le_pow_right₀ (show (1:ℤ) ≤ ℓ by exact_mod_cast hℓ₁) hK
    have hℓ₂ : (2:ℤ) ≤ ℓ := by exact_mod_cast hℓ
    exact hℓ₂.trans (by simpa [L] using hle)
  have hL₁ : 1 ≤ L := by omega
  have hL₀ : 0 ≤ L := by omega
  have hKℓ : (K:ℤ) ≤ L := by
    dsimp [L]
    exact_mod_cast (K.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hℓ K))
  have hM : ((ℓ^s : ℕ):ℤ) ≤ L := by
    dsimp [L]
    exact_mod_cast (pow_le_pow_right₀ hℓ₁ hs)
  have powP (t : ℕ) (ht : t ≤ U) : ((P ^ t : ℕ):ℤ) ≤ L := by
    have hent : s*(2^N-1)*t ≤ K := calc
      _ ≤ s*2^N*U := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.sub_le ..)) ht
      _ ≤ K := hU
    have hp : P^t ≤ ℓ^K := calc
      _ ≤ ((ℓ^s)^(2^N-1))^t := Nat.pow_le_pow_left hprod _
      _ = ℓ^(s*(2^N-1)*t) := by rw [pow_mul, pow_mul]
      _ ≤ _ := pow_le_pow_right₀ hℓ₁ hent
    dsimp [L]
    exact_mod_cast hp
  have hA : (∏ i, (v i:ℤ)^b i) ≤ L := calc
    _ ≤ ∏ i, (v i:ℤ)^U := Finset.prod_le_prod₀ (fun i _ => by positivity)
      (fun i _ => pow_le_pow_right₀ (by exact_mod_cast (hv i)) (hb i))
    _ = ((P ^ U : ℕ):ℤ) := by simp only [P, Nat.cast_pow, Nat.cast_prod, Finset.prod_pow]
    _ ≤ L := powP U le_rfl
  have hcoord : ((ℓ^s : ℕ):ℤ)*((P^E:ℕ):ℤ) ≤ L^2 := by
    simpa only [pow_two] using mul_le_mul hM (powP E hE) (by positivity) hL₀
  have hP (i : Fin N) : (v i:ℤ) ≤ L := by
    have hi : (v i:ℕ) ≤ P := Finset.single_le_prod
      (fun j _ => show 1 ≤ v j from hv j) (Finset.mem_univ i)
    exact (Int.ofNat_le.mpr hi).trans (by simpa only [pow_one] using powP 1 hU₁)
  have hNL : (N:ℤ) ≤ L := (Int.ofNat_le.mpr hN).trans hKℓ
  intro i
  rw [mul_comm (9:ℕ) K, pow_mul]
  change |finiteHelperValues v x q h i| ≤ L^9
  rcases i with j | i
  · rw [finiteHelperValues, abs_of_nonneg (hx j).1]
    exact ((hx j).2.le.trans hcoord).trans (pow_le_pow_right₀ hL₁ (by decide))
  · rcases i with i | i
    · rw [finiteHelperValues, abs_of_nonneg (by positivity : 0 ≤ (v i:ℤ))]
      exact (hP i).trans (le_self_pow₀ hL₁ (by decide))
    · rcases i with i | i
      · rw [finiteHelperValues]
        have hi : (∑ j, |c i j|)*(((ℓ^s:ℕ):ℤ)*((P^E:ℕ):ℤ)) ≤ L^3 := by
          convert mul_le_mul ((hc i).trans hKℓ) hcoord (by positivity) hL₀ using 1 <;> ring
        exact ((hq i).trans hi).trans (pow_le_pow_right₀ hL₁ (by decide))
      · exact (hh i).trans (finiteHelper_bezout_power hL (by positivity) (by positivity)
          (by positivity) hA hM hNL)

private theorem finiteHelper_digit_power {ℓ s K F : ℕ}
    (hℓ : 2 ≤ ℓ) (hK : 20 ≤ K) (hs : s ≤ K) (hF : F ≤ K^2)
    {c : ℕ} (hc : c ≤ F) :
    (ℓ:ℤ)^(9*K) + (c:ℤ)*(((ℓ^s:ℕ):ℤ)*((ℓ^s:ℕ):ℤ)^F) ≤ (ℓ:ℤ)^(K^4) := by
  let e := K^3+10*K
  have hℓ₁ : (1:ℤ) ≤ ℓ := by exact_mod_cast (show 1 ≤ ℓ by omega)
  have hℓ₂ : (2:ℤ) ≤ ℓ := by exact_mod_cast hℓ
  have hcℓ : (c:ℤ) ≤ (ℓ:ℤ)^(2*K) := by
    rw [mul_comm, pow_mul]
    exact_mod_cast ((hc.trans hF).trans
      (Nat.pow_le_pow_left (K.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hℓ K)) 2))
  have hsize : 2*K+s+s*F ≤ e := by
    have hh := Nat.mul_le_mul hs hF
    rw [← pow_succ'] at hh
    change s*F ≤ K^3 at hh
    dsimp [e]
    omega
  have he : e+1 ≤ K^4 := by
    have hK₂ : 11 ≤ K^2 := (by decide : 11 ≤ 20^2).trans (Nat.pow_le_pow_left hK _)
    have h₀ := Nat.mul_le_mul_right K hK₂
    have h₁ := Nat.mul_le_mul_right (K^3) (show 2 ≤ K by omega)
    rw [← pow_succ] at h₀
    rw [← pow_succ'] at h₁
    change 11*K ≤ K^3 at h₀
    change 2*K^3 ≤ K^4 at h₁
    dsimp [e]
    omega
  have hd : (c:ℤ)*(((ℓ^s:ℕ):ℤ)*((ℓ^s:ℕ):ℤ)^F) ≤ (ℓ:ℤ)^e := calc
    _ ≤ (ℓ:ℤ)^(2*K)*(((ℓ^s:ℕ):ℤ)*((ℓ^s:ℕ):ℤ)^F) := mul_le_mul_of_nonneg_right hcℓ (by positivity)
    _ = (ℓ:ℤ)^(2*K+s+s*F) := by
      push_cast
      rw [← pow_mul (ℓ:ℤ) s F, ← pow_add, ← pow_add]
      congr 1
      omega
    _ ≤ _ := pow_le_pow_right₀ hℓ₁ hsize
  calc
    _ ≤ (ℓ:ℤ)^e+(ℓ:ℤ)^e := add_le_add (pow_le_pow_right₀ hℓ₁ (by dsimp [e]; omega)) hd
    _ ≤ (ℓ:ℤ)^(e+1) := by
      rw [← two_mul, pow_succ']
      exact mul_le_mul_of_nonneg_right hℓ₂ (by positivity)
    _ ≤ _ := pow_le_pow_right₀ hℓ₁ he

/-- Construct the actual integral label on the target's digit slots.
All defining equations hold for the lifted integer values, every slot
is congruent modulo the full mask modulus, and every slot has absolute
value at most the common power `ℓ^(K^4)`. -/
theorem finiteHelper_label_at_cutoff {I J : Type} [Fintype J] {ℓ s N E U F K : ℕ}
    [NeZero N] {Digit : FiniteHelperPart I J N → Type} [∀ i, Fintype (Digit i)]
    (hℓ : 2 ≤ ℓ) (hs₀ : 0 < s) (hK : 20 ≤ K) (hs : s ≤ K) (hN : N ≤ K)
    (hU : s*2^N*U ≤ K) (hU₁ : 1 ≤ U) (hE : E ≤ U) (hF : F ≤ K^2)
    (g : Fin N → ℕ) (cop : ∀ i, (g i).Coprime ℓ)
    (a : I → Fin N) (e : I → ℕ) (b : Fin N → ℕ) (he : ∀ i, e i ≤ E) (hb : ∀ i, b i ≤ U)
    (x : J → ℤ) (q : I → ℤ) (c : I → J → ℤ) (h : Fin N → ℤ)
    (hc : ∀ i, ∑ j, |c i j| ≤ (K:ℤ))
    (quot : ∀ i, (g (a i):ℤ)^e i * q i = finiteHelperLinear (c i) x)
    (bez : (∑ i, h i*∏ j ∈ Finset.univ.erase i, (g j:ℤ)^b j) = 1)
    (base : ℤ) (unit : FiniteHelperPart I J N → ℤ)
    (digit : ∀ i, Digit i → ℤ) (order : ∀ i, Digit i → ℕ)
    (count : ∀ i, Fintype.card (Digit i) ≤ F) (ord : ∀ i j, order i j ≤ F)
    (eval : ∀ i, finiteHelperValues g x q h i = unit i + ∑ j, digit i j*base^order i j) :
    ∃ (v : Fin N → ℕ) (x' : J → ℤ) (q' : I → ℤ) (h' : Fin N → ℤ)
      (base' : ℤ) (unit' : FiniteHelperPart I J N → ℤ) (digit' : ∀ i, Digit i → ℤ),
      (∀ i, 0 < v i ∧ (v i).Coprime ℓ) ∧ Pairwise (fun i j => (v i).Coprime (v j)) ∧
      (∀ i, (v (a i):ℤ)^e i*q' i = finiteHelperLinear (c i) x') ∧
      (∑ i, h' i*∏ j ∈ Finset.univ.erase i, (v j:ℤ)^b j) = 1 ∧
      (∀ i, finiteHelperValues v x' q' h' i = unit' i + ∑ j, digit' i j*base'^order i j) ∧
      (∀ j, (ℓ:ℤ)^s ∣ finiteHelperLabel base' unit' digit' j - finiteHelperLabel base unit digit j) ∧
      ∀ j, |finiteHelperLabel base' unit' digit' j| ≤ (ℓ:ℤ)^(K^4) := by
  classical
  let M := ℓ^s
  have hℓ₁ : 1 ≤ ℓ := by omega
  have hℓM : ℓ ≤ M := le_self_pow₀ hℓ₁ hs₀.ne'
  have hM : 1 < M := (show 1 < ℓ by omega).trans_le hℓM
  obtain ⟨v,x',q',h',hv,pair,size,hx',hq',eq,hres,hbezsize⟩ :=
    finiteHelper_integer_label hM g (fun i => (cop i).pow_right s) a e b he x q c h quot bez
  have intval := finiteHelper_integer_power hℓ (show 1 ≤ K by omega) hs hN hU hU₁ hE b hb v
    (fun i => (hv i).1) size x' q' h' c hc (fun j => ⟨(hx' j).1,(hx' j).2.1⟩)
    (fun i => (hq' i).2.2) hbezsize
  have residue (i : FiniteHelperPart I J N) :
      (M:ℤ) ∣ finiteHelperValues v x' q' h' i - finiteHelperValues g x q h i := by
    rcases i with j | (i | (i | i))
    · exact (hx' j).2.2
    · have hi : (v i:ℤ) ≡ (g i:ℤ) [ZMOD (M:ℤ)] := by exact_mod_cast (hv i).2.2
      exact Int.modEq_iff_dvd.mp hi.symm
    · exact (hq' i).2.1
    · exact hres i
  obtain ⟨base',unit',digit',hbase₀,hbase₁,hbase,hdigit,heval⟩ :=
    finiteHelper_digit_label (zero_lt_one.trans hM) base _ _ unit digit order ord eval residue
  have modulus_le : (M:ℤ) ≤ (ℓ:ℤ)^(K^4) := by
    have hsK : s ≤ K^4 := hs.trans (le_self_pow₀ (by omega) (by decide))
    exact_mod_cast (pow_le_pow_right₀ hℓ₁ hsK)
  refine ⟨v,x',q',h',base',unit',digit',fun i => ⟨(hv i).1, ?_⟩,pair,fun i => (hq' i).1,
    eq,fun i => (heval i).1, ?_, ?_⟩
  · exact (hv i).2.1.of_dvd_right (dvd_pow_self _ hs₀.ne')
  · intro j
    rw [← Nat.cast_pow]
    rcases j with _ | ⟨i, _ | j⟩
    · exact hbase
    · exact (heval i).2.1
    · exact (hdigit i j).2.2
  · intro j
    rcases j with _ | ⟨i, _ | j⟩
    · exact (by simpa only [finiteHelperLabel, abs_of_nonneg hbase₀] using hbase₁.le.trans modulus_le)
    · exact ((heval i).2.2.trans (add_le_add_left (intval i) _)).trans
        (finiteHelper_digit_power hℓ hK hs hF (count i))
    · exact (by simpa only [finiteHelperLabel, abs_of_nonneg (hdigit i j).1] using
        (hdigit i j).2.1.le.trans modulus_le)

/-- The common slot-wise integer bound implies the uniform helper
height used by the transport network. -/
theorem finiteHelper_label_height {A : Type} {K X ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hK : K ≤ X)
    {H : ℝ} (hH : 0 ≤ H) (upper : Real.log (ℓ:ℝ) ≤ Real.exp (-399*(X:ℝ))*H)
    (z : A → ℤ) (hz : ∀ j, |z j| ≤ (ℓ:ℤ)^(K^4)) :
    ∀ j, |(z j:ℝ)| ≤ Real.exp (Real.exp (-390*(X:ℝ))*H) := by
  intro j
  have hl := (finiteHelper_height_room hK (show 0 < ℓ by omega) hH (T := 0) (by simp) upper).1
  have hp : (ℓ:ℝ)^(K^4) = Real.exp ((K:ℝ)^4 * Real.log (ℓ:ℝ)) := by
    rw [show (K:ℝ)^4 = ((K^4:ℕ):ℝ) by norm_cast, Real.exp_nat_mul, Real.exp_log (by positivity)]
  calc
    _ ≤ (ℓ:ℝ)^(K^4) := by exact_mod_cast hz j
    _ = _ := hp
    _ ≤ _ := Real.exp_le_exp.mpr hl

/-- The exact cutoff powers pay the integer and digit budgets for
the manuscript's choices `U = Z^3` and `F = K*Z^8`. -/
theorem finiteHelper_cutoff_numbers {Z N s : ℕ} (hZ : 1000 < Z) (hN : N ≤ Z) (hs : s ≤ Z) :
    let B : ℕ := 2^(Z^6)
    let K : ℕ := 2^(2*B^4)
    20 ≤ K ∧ s ≤ K ∧ N ≤ K ∧ 1 ≤ Z^3 ∧
      s*2^N*Z^3 ≤ K ∧ 4*Z^2 ≤ K ∧ K*Z^8 ≤ K^2 := by
  intro B K
  let R : ℕ := 2^(Z^5)
  obtain ⟨hR, hZR, _, hRB, _⟩ := finiteWitt_exact_threshold_margins hZ
  change 1000 ≤ R at hR
  change Z^64 ≤ R at hZR
  change 2*R ≤ B at hRB
  have hZ₁ : 1 ≤ Z := by omega
  have hB : 1 ≤ B := by omega
  have hBpow : B ≤ B^4 := le_self_pow₀ hB (by decide)
  have hBexp : B ≤ 2*B^4 := by omega
  have hBK : B ≤ K := B.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) hBexp)
  have hZB : Z^64 ≤ B := hZR.trans (by omega)
  have hZK : Z ≤ K := (le_self_pow₀ hZ₁ (by decide : 64 ≠ 0)).trans (hZB.trans hBK)
  have hbudget : s*2^N*Z^3 ≤ K := calc
    _ ≤ Z*2^Z*Z^3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul hs (Nat.pow_le_pow_right (by decide) hN))
    _ = Z^4*2^Z := by ring
    _ ≤ (2^Z)^4*2^Z := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left Z.lt_two_pow_self.le _)
    _ = 2^(5*Z) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    _ ≤ K := by
      have hz₂ : 5*Z ≤ Z^2 := by
        simpa only [pow_two] using Nat.mul_le_mul_right Z (show 5 ≤ Z by omega)
      exact Nat.pow_le_pow_right (by decide)
        (hz₂.trans ((pow_le_pow_right₀ hZ₁ (by decide)).trans (hZB.trans hBexp)))
  have hcoeff : 4*Z^2 ≤ Z^3 := by
    rw [show Z^3 = Z*Z^2 from pow_succ' Z 2]
    exact Nat.mul_le_mul_right (Z^2) (show 4 ≤ Z by omega)
  refine ⟨by omega, hs.trans hZK, hN.trans hZK, one_le_pow₀ hZ₁, hbudget,
    hcoeff.trans ((pow_le_pow_right₀ hZ₁ (by decide)).trans (hZB.trans hBK)), ?_⟩
  simpa only [pow_two K] using Nat.mul_le_mul_left K
    ((pow_le_pow_right₀ hZ₁ (show 8 ≤ 64 by decide)).trans (hZB.trans hBK))

#print axioms finiteHelper_label_at_cutoff
#print axioms finiteHelper_label_height
#print axioms finiteHelper_cutoff_numbers

end RadicalMultiplicity
