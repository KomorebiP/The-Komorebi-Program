import FiniteAuxiliaryFourPair
import RadicalMultiplicity.ContactFactors

/-! Numerical bounds for the auxiliary construction with split markings. -/

namespace RadicalMultiplicity

set_option autoImplicit false

def splitScale (r d w l : ℕ) : ℕ := 10^6*(r+d+w+l)^4
def splitContactBudget (r d w : ℕ) : ℕ := 1000*w*(r+1)*(d+1)
def splitMarginDenominator (d w : ℕ) : ℕ := 1000*w*(d+1)
def splitPatternBudget (r d w : ℕ) : ℕ := (d*(2*splitContactBudget r d w+1))^r
def splitWittLength (v : ℕ) : ℕ := 2^(2^(v^2))
def splitAuxiliaryDegree (v s : ℕ) : ℕ := 2^(2*v)*s^4

instance (v : ℕ) : NeZero (splitWittLength v) :=
  ⟨Nat.ne_of_gt (by unfold splitWittLength; positivity)⟩

theorem split_pow_four_le {v : ℕ} (hv : 32 ≤ v) : v^4 ≤ 2^v := by
  have h := Nat.lt_two_pow_self (n := v/8)
  have h₁ : v ≤ 8*2^(v/8) := by omega
  calc
    v^4 ≤ (8*2^(v/8))^4 := Nat.pow_le_pow_left h₁ _
    _ = 2^(12+(v/8)*4) := by rw [mul_pow,← pow_mul, pow_add]; rfl
    _ ≤ 2^v := Nat.pow_le_pow_right (by decide) (by omega)

/-- The elementary-size input parameters fit below the exponent in the
general split-marking auxiliary construction. -/
theorem splitScale_input_bounds {r d w l : ℕ}
    (hr : 1 ≤ r) (hd : 3 ≤ d) (hw : 16 ≤ w) :
    let v := splitScale r d w l
    let E := splitContactBudget r d w
    let t := splitMarginDenominator d w
    let N := splitPatternBudget r d w
    32 ≤ v ∧ 10*(2*r) ≤ v ∧ 1 ≤ t ∧ t ≤ v ∧ 2*E+1 ≤ v ∧
      1+2*N ≤ 2^v := by
  intro v E t N
  let a := r+d+w+l
  have ha : 1 ≤ a := by dsimp [a]; omega
  have hra : r ≤ a := by dsimp [a]; omega
  have hda : d ≤ a := by dsimp [a]; omega
  have hwa : w ≤ a := by dsimp [a]; omega
  have hra' : r+1 ≤ a := by dsimp [a]; omega
  have hda' : d+1 ≤ a := by dsimp [a]; omega
  have h43 : a^3 ≤ a^4 := Nat.pow_le_pow_right ha (by decide)
  have h14 : a ≤ a^4 := Nat.le_pow (by decide)
  have hE : E ≤ 1000*a^3 := by
    calc
      E ≤ 1000*a*a*a :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hwa) hra') hda'
      _ = _ := by ring
  have ht : t ≤ E := by
    dsimp only [t, E, splitMarginDenominator, splitContactBudget]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))
  have hE4 : E ≤ 1000*a^4 := by exact hE.trans (Nat.mul_le_mul_left _ h43)
  have ha₄ : 1 ≤ a^4 := by exact ha.trans h14
  have hv : v = 10^6*a^4 := by rfl
  have hlog : 2+r*(d+2*E+1) ≤ v := by
    have h₁ : d+2*E+1 ≤ 2002*a^3 := by
      have ha₃ : a ≤ a^3 := Nat.le_pow (by decide)
      omega
    calc
      _ ≤ 2+a*(2002*a^3) := Nat.add_le_add_left (Nat.mul_le_mul hra h₁) _
      _ = 2+2002*a^4 := by ring
      _ ≤ v := by omega
  have hN : N ≤ 2^(r*(d+2*E+1)) := by
    change (d*(2*E+1))^r ≤ _
    rw [show d+2*E+1 = d+(2*E+1) by omega,Nat.mul_comm r _,pow_mul,pow_add]
    exact Nat.pow_le_pow_left
      (Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le) _
  have hq : 0 < (2:ℕ)^(r*(d+2*E+1)) := by positivity
  have ht₁ : 0 < t := by dsimp [t,splitMarginDenominator]; positivity
  have hsize : 1+2*N ≤ 2^v := calc
    _ ≤ 4*2^(r*(d+2*E+1)) := by omega
    _ = 2^(2+r*(d+2*E+1)) := by rw [pow_add]; rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hlog
  exact ⟨by omega, by omega, ht₁, ht.trans (by omega), by omega, hsize⟩

/-- Uniform rounding, concentration, dimension, and increment margins
for any number of pairs at the split-marking Witt length. -/
theorem splitAuxiliary_margins {v m E t N s A : ℕ}
    (hv : 32 ≤ v) (hm : 0 < m) (hmv : 10*m ≤ v)
    (ht : 1 ≤ t) (htv : t ≤ v) (hE : E+1 ≤ v)
    (hC : (E+1)*(m+1)+1 ≤ 2^v) (hN : 1+2*N ≤ 2^v)
    (hs : s = splitWittLength v) (hA : A = splitAuxiliaryDegree v s) :
    let τ : ℝ := 1/2^v
    let γ : ℝ := 1/2^(v^2)
    let ε : ℝ := 1/t
    let C := (E+1)*(m+1)
    2 ≤ s ∧ 0 < A ∧
    (m:ℝ)*τ ≤ ε ∧ (s:ℝ) ≤ τ*A/(8*m) ∧
    6*(m:ℝ) < γ*(τ*auxiliaryHarmonic s/(8*m))^2 ∧
    (1+2*(N:ℝ))*γ*((C:ℝ)+1)^m < (1/2:ℝ)*(τ/(2*m))^m ∧
    ((E:ℝ)+s)*(2*m*s+1) ≤ ε*A/2 ∧
    2*(τ/(8*m))*((m:ℝ)*E+1) ≤ ε/2 := by
  intro τ γ ε C
  have hmv' : m ≤ v := by omega
  have hv4 := split_pow_four_le hv
  have hv1 : 1 ≤ v := by omega
  have hvv : 32*v ≤ v^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right v hv
  have hs₂ : 2 ≤ s := by
    rw [hs,splitWittLength]
    change (2:ℕ)^1 ≤ _
    exact Nat.pow_le_pow_right (by decide) (show 0 < (2:ℕ)^(v^2) by positivity)
  have hs₁ : 1 ≤ s := by omega
  have hAr : (A:ℝ) = (2:ℝ)^(2*v)*(s:ℝ)^4 := by
    rw [hA,splitAuxiliaryDegree]
    push_cast
    rfl
  have hA₀ : 0 < A := by rw [hA,splitAuxiliaryDegree]; positivity
  have hp : (1:ℝ) ≤ 2 := by norm_num
  have hmvR : (m:ℝ) ≤ v := by exact_mod_cast hmv'
  have hvR : (2:ℝ) ≤ v := by exact_mod_cast (show 2 ≤ v by omega)
  have hmr : (0:ℝ) < m := by exact_mod_cast hm
  have htr : (0:ℝ) < t := by exact_mod_cast ht
  have htR : (t:ℝ) ≤ v := by exact_mod_cast htv
  have hEr : (E:ℝ)+1 ≤ v := by exact_mod_cast hE
  have hsR : (1:ℝ) ≤ s := by exact_mod_cast hs₁
  have hVR : (v:ℝ)^4 ≤ (2:ℝ)^v := by exact_mod_cast hv4
  have h8m : 8*(m:ℝ) ≤ (2:ℝ)^v := by
    have h8 : (8:ℝ) ≤ (v:ℝ)^3 := by
      convert pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hvR 3 using 1 <;> norm_num
    calc
      _ ≤ (v:ℝ)^3*v := mul_le_mul h8 hmvR hmr.le (by positivity)
      _ = (v:ℝ)^4 := by ring
      _ ≤ _ := hVR
  have h2m : 2*(m:ℝ) ≤ (2:ℝ)^v := by linarith only [h8m,hmr]
  have hτ : τ*(2:ℝ)^v = 1 := by dsimp [τ]; field_simp
  have hτ₀ : 0 < τ := by dsimp [τ]; positivity
  have hγ₀ : 0 < γ := by dsimp [γ]; positivity
  refine ⟨hs₂,hA₀,?_,?_,?_,?_,?_,?_⟩
  · dsimp only [τ,ε]
    rw [mul_one_div]
    apply (div_le_div_iff₀ (by positivity) htr).mpr
    rw [one_mul]
    calc
      _ ≤ (v:ℝ)^2 := by rw [pow_two]; gcongr
      _ ≤ (v:ℝ)^4 := pow_le_pow_right₀ (by linarith only [hvR]) (by decide)
      _ ≤ _ := hVR
  · apply (le_div_iff₀ (by positivity)).mpr
    have eq : τ*(A:ℝ) = (2:ℝ)^v*(s:ℝ)^4 := by
      rw [hAr,show 2*v=v+v by omega,pow_add]
      calc
        _ = (τ*(2:ℝ)^v)*((2:ℝ)^v*(s:ℝ)^4) := by ring
        _ = _ := by rw [hτ,one_mul]
    rw [eq,mul_comm (s:ℝ)]
    exact mul_le_mul h8m (by
      simpa only [pow_one] using pow_le_pow_right₀ hsR (show 1 ≤ 4 by decide))
        (Nat.cast_nonneg _) (by positivity)
  · have hlog : (2:ℝ)^(v^2-2) ≤ auxiliaryHarmonic s := by
      apply le_trans _ (finiteAuxiliary_log_le_harmonic hs₂)
      exact finiteAuxiliary_log_tower (q := v^2-2) (by
        rw [hs,splitWittLength, Nat.sub_add_cancel (by nlinarith only [hv] : 2 ≤ v^2)])
    have hratio : (2:ℝ)^(v^2-2-2*v) ≤ τ*auxiliaryHarmonic s/(8*m) := by
      apply (le_div_iff₀ (by positivity)).mpr
      calc
        _ ≤ (2:ℝ)^(v^2-2-2*v)*(2:ℝ)^v :=
          mul_le_mul_of_nonneg_left h8m (by positivity)
        _ = τ*(2:ℝ)^(v^2-2) := by
          have eq : v^2-2 = (v^2-2-2*v)+v+v := by omega
          conv_rhs => rw [eq, pow_add, pow_add]
          calc
            _ = (τ*(2:ℝ)^v)*((2:ℝ)^(v^2-2-2*v)*(2:ℝ)^v) := by rw [hτ,one_mul]
            _ = _ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hlog hτ₀.le
    have hsq : γ*((2:ℝ)^(v^2-2-2*v))^2 =
        (2:ℝ)^(v^2-4-4*v) := by
      rw [← pow_mul,show (v^2-2-2*v)*2 = (v^2-4-4*v)+v^2 by omega,pow_add]
      dsimp only [γ]
      field_simp
    calc
      _ < (2:ℝ)^v := lt_of_lt_of_le (by linarith only [hmr]) h8m
      _ ≤ (2:ℝ)^(v^2-4-4*v) := pow_le_pow_right₀ hp (by omega)
      _ = _ := hsq.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio 2) hγ₀.le
  · have hCr : (C:ℝ)+1 ≤ (2:ℝ)^v := by exact_mod_cast hC
    have hNr : 1+2*(N:ℝ) ≤ (2:ℝ)^v := by exact_mod_cast hN
    have hratio : 1/(2:ℝ)^(2*v) ≤ τ/(2*m) := by
      rw [show 2*v=v+v by omega,pow_add,← div_div]
      exact div_le_div_of_nonneg_left hτ₀.le (by positivity) h2m
    have hmSq : 10*(v*m) ≤ v^2 := by
      rw [pow_two,show 10*(v*m) = v*(10*m) by ring]
      exact Nat.mul_le_mul_left _ hmv
    have hexp : v*m+v+(2*v*m+1) < v^2 := by
      rw [show 2*v*m = 2*(v*m) by ring]
      omega
    calc
      _ ≤ (2:ℝ)^v*γ*((2:ℝ)^v)^m :=
        mul_le_mul (mul_le_mul_of_nonneg_right hNr hγ₀.le)
          (pow_le_pow_left₀ (by positivity) hCr _) (by positivity) (by positivity)
      _ = (2:ℝ)^(v*m+v)/(2:ℝ)^(v^2) := by
        rw [← pow_mul,pow_add]; dsimp only [γ]; ring
      _ < (1/2:ℝ)*(1/(2:ℝ)^(2*v))^m := by
        rw [div_pow,one_pow,← pow_mul,div_mul_div_comm,one_mul,← pow_succ']
        apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
        rw [one_mul,← pow_add]
        exact pow_lt_pow_right₀ (by norm_num) hexp
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio _) (by norm_num)
  · have hc : ((E:ℝ)+1)*(2*m+1)*t*2 ≤ (2:ℝ)^(2*v) := by
      calc
        _ ≤ (v:ℝ)^4 := by
          have hm' : 2*(m:ℝ)+1 ≤ v := by exact_mod_cast (show 2*m+1 ≤ v by omega)
          rw [show (v:ℝ)^4 = v*v*v*v by ring]
          gcongr
        _ ≤ _ := hVR.trans (pow_le_pow_right₀ hp (by omega))
    have hinc : ((E:ℝ)+s)*(2*m*s+1) ≤ ((E:ℝ)+1)*(2*m+1)*(s:ℝ)^2 := by
      rw [pow_two,show ((E:ℝ)+1)*(2*m+1)*(s*s)=(((E:ℝ)+1)*s)*((2*m+1)*s) by ring]
      gcongr <;> nlinarith only [hsR,mul_nonneg (Nat.cast_nonneg (α := ℝ) E)
        (sub_nonneg.mpr hsR)]
    dsimp only [ε]
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    rw [one_div_mul_eq_div]
    apply (le_div_iff₀ htr).mpr
    rw [hAr]
    calc
      _ ≤ (((E:ℝ)+1)*(2*m+1)*t*2)*(s:ℝ)^2 := by
        nlinarith only [mul_le_mul_of_nonneg_right hinc (show (0:ℝ) ≤ 2*t by positivity)]
      _ ≤ _ := mul_le_mul hc (pow_le_pow_right₀ hsR (by decide)) (by positivity) (by positivity)
  · have hdev : 4*((m:ℝ)*E+1)*t ≤ (2:ℝ)^v := by
      calc
        _ ≤ (v:ℝ)^4 := by
          have h4 : (4:ℝ) ≤ v := by exact_mod_cast (show 4 ≤ v by omega)
          have hme : (m:ℝ)*E+1 ≤ v*v := by
            have h := mul_le_mul_of_nonneg_left hEr (Nat.cast_nonneg (α := ℝ) v)
            have h' := mul_le_mul_of_nonneg_right hmvR (Nat.cast_nonneg (α := ℝ) E)
            linarith only [h,h',hvR]
          rw [show (v:ℝ)^4 = v*(v*v)*v by ring]
          gcongr
        _ ≤ _ := hVR
    dsimp only [τ,ε]
    have h8 : (1:ℝ) ≤ 8*m := by exact_mod_cast (show 1 ≤ 8*m by omega)
    rw [show 2*(1/(2:ℝ)^v/(8*m))*((m:ℝ)*E+1) =
      (2*((m:ℝ)*E+1))/((2:ℝ)^v*(8*m)) by ring,
      div_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [one_mul]
    calc
      _ = 4*((m:ℝ)*E+1)*t := by ring
      _ ≤ _ := hdev.trans (le_mul_of_one_le_right (by positivity) h8)

#print axioms splitScale_input_bounds
#print axioms splitAuxiliary_margins

/-- The dimension and increment budgets at the exact manuscript scales. -/
theorem splitScale_auxiliary_margins {r d w l : ℕ} (hr : 1 ≤ r) (hd : 3 ≤ d) (hw : 16 ≤ w) :
    let v := splitScale r d w l
    let E := 2*splitContactBudget r d w
    let t := splitMarginDenominator d w
    let N := splitPatternBudget r d w
    let s := splitWittLength v
    let A := splitAuxiliaryDegree v s
    let m := 2*r
    let τ : ℝ := 1/2^v
    let γ : ℝ := 1/2^(v^2)
    let ε : ℝ := 1/t
    let C := (E+1)*(m+1)
    2 ≤ s ∧ 0 < A ∧ 0 < τ ∧ τ ≤ 1 ∧ 0 ≤ γ ∧ γ ≤ 1/2 ∧
    (m:ℝ)*τ ≤ ε ∧ (s:ℝ) ≤ τ*A/(8*m) ∧
    6*(m:ℝ) < γ*(τ*auxiliaryHarmonic s/(8*m))^2 ∧
    (1+2*(N:ℝ))*γ*((C:ℝ)+1)^m < (1/2:ℝ)*(τ/(2*m))^m ∧
    ((E:ℝ)+s)*(2*m*s+1) ≤ ε*A/2 ∧
    2*(τ/(8*m))*((m:ℝ)*E+1) ≤ ε/2 := by
  intro v E t N s A m τ γ ε C
  obtain ⟨hv,hmv,ht,htv,hE,hN⟩ := splitScale_input_bounds (l := l) hr hd hw
  change 32 ≤ v at hv
  change 10*m ≤ v at hmv
  change E+1 ≤ v at hE
  have hm : 0 < m := by dsimp only [m]; omega
  have hC : C+1 ≤ 2^v := by
    have H : C ≤ v^2 := by
      dsimp only [C]
      rw [pow_two]
      exact Nat.mul_le_mul hE (by omega)
    have hp : 2 ≤ v^2 := (show 2 ≤ v by omega).trans (Nat.le_pow (by decide))
    calc
      _ ≤ 2*v^2 := by omega
      _ ≤ v^2*v^2 := Nat.mul_le_mul_right _ hp
      _ = v^4 := by ring
      _ ≤ _ := split_pow_four_le hv
  obtain ⟨hs,hA,hε,hround,hspread,hmargin,hinc,hdev⟩ :=
    splitAuxiliary_margins (m := m) (s := s) (A := A) hv hm hmv ht htv hE hC hN rfl rfl
  refine ⟨hs,hA,by dsimp [τ]; positivity,?_,by dsimp [γ]; positivity,?_,
    hε,hround,hspread,hmargin,hinc,hdev⟩
  · dsimp only [τ]
    exact (div_le_iff₀ (by positivity)).mpr (by simpa only [one_mul] using
      (one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) : 1 ≤ (2:ℝ)^v))
  · dsimp only [γ]
    have he : 0 < v^2 := by positivity
    exact one_div_le_one_div_of_le (by norm_num) (by simpa only [pow_one] using
      (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) (show 1 ≤ v^2 from he)))

#print axioms splitScale_auxiliary_margins

end RadicalMultiplicity
