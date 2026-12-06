import OMAReductions.R_oeis_a062964_R3

/-!
# Bounds on the scaled BBP remainder and blocks of correct hexadecimal digits

The BBP integral through the moment identity and positivity is adapted from
Julian Ibarz's proof for A062964.R2.H1, PR 142055
(https://github.com/lefttosolve2/open-math-agents/pull/142055).
The weighted upper bound and the consequences for the digits are developed here.
Credit: @PythonProgrammer77.
-/

open MeasureTheory OMA.S_oeis_a062964

namespace OMA.HexPi

private noncomputable def numerator (t : ℝ) : ℝ := 4 - 2 * t^3 - t^4 - t^5

private noncomputable def denominator (t : ℝ) : ℝ := 1 - t^8 / 16

private noncomputable def weight (t : ℝ) : ℝ := numerator t / denominator t

private theorem denominator_lower {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    1 / 2 ≤ denominator t := by
  unfold denominator
  linarith [pow_le_one₀ (n := 8) ht.1 ht.2]

private theorem denominator_pos {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < denominator t :=
  lt_of_lt_of_le (by norm_num) (denominator_lower ht)

private theorem weight_continuous : ContinuousOn weight (Set.Icc (0 : ℝ) 1) := by
  unfold weight
  exact ContinuousOn.div (by unfold numerator; fun_prop) (by unfold denominator; fun_prop)
    (fun _ ht => (denominator_pos ht).ne')

-- The logarithm terms in the antiderivative cancel at both endpoints.
private theorem integral_weight : (∫ t in (0 : ℝ)..1, weight t) = Real.pi := by
  have order : (0 : ℝ) ≤ 1 := zero_le_one
  let primitive := fun t : ℝ =>
    2 * Real.log (2 - t^2) - 2 * Real.log (1 + (t - 1)^2) + 4 * Real.arctan (t - 1)
  have derivative (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
      HasDerivAt primitive (weight t) t := by
    rw [Set.uIcc_of_le order] at ht
    have hminus : 0 < 2 - t^2 := by linarith [pow_le_one₀ (n := 2) ht.1 ht.2]
    have hshift : 0 < 1 + (t - 1)^2 := by positivity
    have hid := hasDerivAt_id' t
    have hfirst := (Real.hasDerivAt_log hminus.ne').comp t
      ((hid.pow 2).const_sub 2)
    have hsecond := (Real.hasDerivAt_log hshift.ne').comp t
      (((hid.sub_const 1).pow 2).const_add 1)
    have hthird := (Real.hasDerivAt_arctan (t - 1)).comp t (hid.sub_const 1)
    convert (((hfirst.const_mul 2).sub (hsecond.const_mul 2)).add (hthird.const_mul 4))
      using 1 <;> try rfl
    unfold weight numerator denominator
    have hd : 16 - t^8 ≠ 0 := by linarith [pow_le_one₀ (n := 8) ht.1 ht.2]
    field_simp [hd, hminus.ne', hshift.ne']
    ring
  have hint : IntervalIntegrable weight volume 0 1 :=
    (Set.uIcc_of_le order ▸ weight_continuous).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt derivative hint]
  have hneg : Real.arctan (-1) = -(Real.pi / 4) := by
    rw [Real.arctan_neg, Real.arctan_one]
  dsimp [primitive]
  norm_num [hneg, Real.arctan_zero]
  ring

private noncomputable def coeff (n : ℕ) : ℝ :=
  4 / (8 * (n : ℝ) + 1) - 2 / (8 * (n : ℝ) + 4) - 1 / (8 * (n : ℝ) + 5) - 1 / (8 * (n : ℝ) + 6)

private theorem integral_power (k : ℕ) :
    (∫ t in (0 : ℝ)..1, t^k) = 1 / ((k : ℝ) + 1) := by
  simp [integral_pow]

private theorem integral_coeff (n : ℕ) :
    (∫ t in (0 : ℝ)..1, numerator t * t^(8 * n)) = coeff n := by
  have hp (k : ℕ) : IntervalIntegrable (fun t : ℝ => t^k) volume 0 1 :=
    (continuous_id.pow k).intervalIntegrable _ _
  have h4 := (hp (8 * n)).const_mul 4
  have h2 := (hp (8 * n + 3)).const_mul 2
  calc
    _ = ∫ t in (0 : ℝ)..1, 4 * t^(8 * n) - 2 * t^(8 * n + 3) - t^(8 * n + 4) - t^(8 * n + 5) := by
      congr 1
      funext t
      simp only [numerator, pow_add]
      ring
    _ = coeff n := by
      rw [intervalIntegral.integral_sub ((h4.sub h2).sub (hp _)) (hp _),
        intervalIntegral.integral_sub (h4.sub h2) (hp _),
        intervalIntegral.integral_sub h4 h2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      simp only [integral_power, coeff, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      ring

private theorem x_succ_real (n : ℕ) : (x (n + 1) : ℝ) = 16 * (x n : ℝ) + coeff n := by
  rw [x]
  push_cast
  congr 1
  unfold coeff
  have hz : 0 ≤ (n : ℝ) := by positivity
  generalize (n : ℝ) = z at *
  have ha : 0 < 8 * z + 1 := by positivity
  have hb : 0 < 8 * z + 4 := by positivity
  have hc : 0 < 8 * z + 5 := by positivity
  have hd : 0 < 8 * z + 6 := by positivity
  rw [show 512 * (z + 1)^4 - 1024 * (z + 1)^3 + 712 * (z + 1)^2 - 206 * (z + 1) + 21 =
    (8 * z + 1) * (8 * z + 4) * (8 * z + 5) * (8 * z + 6) / 8 by ring]
  field_simp [ha.ne', hb.ne', hc.ne', hd.ne']
  ring

private noncomputable def moment (n : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..1, weight t * t^(8 * n)

private theorem moment_continuous (n : ℕ) :
    ContinuousOn (fun t => weight t * t^(8 * n)) (Set.Icc (0 : ℝ) 1) :=
  weight_continuous.mul (continuous_id.pow _).continuousOn

private theorem moment_integrable (n : ℕ) :
    IntervalIntegrable (fun t => weight t * t^(8 * n)) volume 0 1 :=
  (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ moment_continuous n).intervalIntegrable

-- Subtracting the next scaled moment cancels the geometric denominator.
private theorem moment_step (n : ℕ) : moment n - moment (n + 1) / 16 = coeff n := by
  rw [moment, moment, ← intervalIntegral.integral_div,
    ← intervalIntegral.integral_sub (moment_integrable n) ((moment_integrable (n + 1)).div_const 16),
    ← integral_coeff]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
  change weight t * t^(8 * n) - weight t * t^(8 * (n + 1)) / 16 = numerator t * t^(8 * n)
  have hweight : weight t - weight t * t^8 / 16 = numerator t := by
    calc
      _ = weight t * denominator t := by unfold denominator; ring
      _ = numerator t := div_mul_cancel₀ _ (denominator_pos ht).ne'
  rw [show 8 * (n + 1) = 8 * n + 8 by omega, pow_add, ← hweight]
  ring

-- The moments satisfy the same recurrence as the scaled remainder.
private theorem moment_eq (n : ℕ) : moment n = Real.pi * 16^n - 16 * (x n : ℝ) := by
  induction n with
  | zero => simpa [moment, x] using integral_weight
  | succ n ih =>
    calc
      moment (n + 1) = 16 * (moment n - coeff n) := by linarith [moment_step n]
      _ = _ := by rw [ih, x_succ_real, pow_succ]; ring

private theorem weight_nonneg {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ weight t := by
  apply div_nonneg _ (denominator_pos ht).le
  have hp : numerator t = (1 - t) * (t^2 + 2) * (t^2 + 2 * t + 2) := by unfold numerator; ring
  rw [hp]
  have ht0 := ht.1
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  positivity

/-- The numerator vanishes at one. Keeping this factor gives quadratic tail decay. -/
private theorem weight_le_linear {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    weight t ≤ 16*(1-t) := by
  apply (div_le_iff₀ (denominator_pos ht)).2
  have factor : numerator t = (1-t)*(4+4*t+4*t^2+2*t^3+t^4) := by unfold numerator; ring
  rw [factor]
  have hp : 4+4*t+4*t^2+2*t^3+t^4 ≤ 15 := by
    linarith [ht.2,pow_le_one₀ (n:=2) ht.1 ht.2,pow_le_one₀ (n:=3) ht.1 ht.2,
      pow_le_one₀ (n:=4) ht.1 ht.2]
  have hd : 15 ≤ 16 * denominator t := by
    unfold denominator
    linarith [pow_le_one₀ (n:=8) ht.1 ht.2]
  calc
    _ ≤ (1-t)*(16*denominator t) :=
      mul_le_mul_of_nonneg_left (hp.trans hd) (sub_nonneg.mpr ht.2)
    _ = _ := by ring

private theorem integrate_linear (k : ℕ) :
    (∫ t in (0:ℝ)..1, 16*(1-t)*t^k) =
        16/(((k:ℝ)+1)*((k:ℝ)+2)) := by
  have h (j : ℕ) : IntervalIntegrable (fun t : ℝ => t^j) volume 0 1 :=
    (continuous_id.pow j).intervalIntegrable _ _
  calc
    _ = ∫ t in (0:ℝ)..1, 16*(t^k - t^(k+1)) := by
      apply intervalIntegral.integral_congr
      intro t _
      change 16*(1-t)*t^k = 16*(t^k-t^(k+1))
      rw [pow_succ]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub (h k) (h _),
        integral_power,integral_power]
      push_cast
      field_simp
      ring

/-- Bounds on the truncation in the same scale as the hexadecimal digit boundary. -/
theorem scaled_remainder (n : ℕ) :
    0 ≤ Real.pi*16^n-16*(x n : ℝ) ∧
    Real.pi*16^n-16*(x n : ℝ) ≤ 16/((8*(n:ℝ)+1)*(8*n+2)) := by
  rw [← moment_eq]
  have hnon : 0 ≤ moment n := intervalIntegral.integral_nonneg zero_le_one
    (fun t ht => mul_nonneg (weight_nonneg ht) (pow_nonneg ht.1 _))
  have hb : IntervalIntegrable (fun t : ℝ => 16*(1-t)*t^(8*n)) volume 0 1 :=
    (by fun_prop : Continuous (fun t : ℝ => 16*(1-t)*t^(8*n))).intervalIntegrable _ _
  have hi := intervalIntegral.integral_mono_on zero_le_one
    (moment_integrable n) hb (fun t ht =>
      mul_le_mul_of_nonneg_right (weight_le_linear ht) (pow_nonneg ht.1 _))
  exact ⟨hnon, by simpa only [moment,integrate_linear,Nat.cast_mul,Nat.cast_ofNat] using hi⟩

/-- The bound used in a finite certificate only involves the position and genuine digits of pi. -/
theorem quadratic_tail (n : ℕ) (hn : 0 < n) :
    Real.pi*16^n-16*(x n : ℝ) < 1/(4*(n:ℝ)^2) := by
  refine (scaled_remainder n).2.trans_lt ?_
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith

private noncomputable def suffix (n : ℕ) : ℝ := Int.fract (Real.pi*16^n)

/-- An exact criterion: the positive scaled tail must fit in the fractional part. -/
theorem digit_iff (n : ℕ) (hn : 0 < n) :
    ⌊16 * Int.fract (x n)⌋ = a (n+1) ↔
      Real.pi*16^n - 16*(x n : ℝ) ≤ Int.fract (Real.pi*16^n) := by
  let y := Real.pi*16^n
  let z := 16*(x n : ℝ)
  have hpos : 0 ≤ y-z := (scaled_remainder n).1
  have hut : y-z < 1 := by
    apply (quadratic_tail n hn).trans
    have h : (1:ℝ) ≤ n := by exact_mod_cast hn
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ)≤1) h]
  have castfloor : ⌊16*x n⌋ = ⌊z⌋ := by dsimp [z]; exact_mod_cast (rfl : ⌊16*x n⌋ = ⌊16*x n⌋)
  rw [OMA.R_oeis_a062964_R3.floor_digit,castfloor]
  change (⌊z⌋%16=⌊y⌋%16) ↔ y-z ≤ Int.fract y
  have hle : ⌊z⌋ ≤ ⌊y⌋ := Int.floor_mono (by linarith)
  have hgap : ⌊y⌋ ≤ ⌊z⌋+1 := by
    have hh : (⌊y⌋:ℝ) < ((⌊z⌋+2:ℤ):ℝ) := by
      push_cast
      linarith [Int.floor_le y,Int.lt_floor_add_one z]
    have : ⌊y⌋ < ⌊z⌋+2 := by exact_mod_cast hh
    omega
  constructor
  · intro he
    have eq : ⌊z⌋=⌊y⌋ := by omega
    have h := Int.floor_le z
    rw [eq] at h
    unfold Int.fract
    linarith
  · intro he
    unfold Int.fract at he
    have e : ⌊z⌋=⌊y⌋ := Int.floor_eq_iff.mpr ⟨by linarith,by linarith [Int.lt_floor_add_one y]⟩
    rw [e]

/-- A rational threshold on the genuine fractional part suffices for agreement. -/
theorem digit_of_separation (n : ℕ) (hn : 0<n)
    (h : 1/(4*(n:ℝ)^2) ≤ Int.fract (Real.pi*16^n)) :
    ⌊16 * Int.fract (x n)⌋ = a (n+1) :=
  (digit_iff n hn).mpr ((quadratic_tail n hn).le.trans h)

private theorem shift (n k : ℕ) :
    suffix (n+k) = Int.fract ((16:ℝ)^k*suffix n) := by
  unfold suffix
  apply Int.fract_eq_fract.mpr
  refine ⟨(16:ℤ)^k * ⌊Real.pi*16^n⌋,?_⟩
  unfold Int.fract
  push_cast
  rw [pow_add]
  ring

private theorem shift_le (n k : ℕ) : suffix (n+k) ≤ 16^k*suffix n := by
  rw [shift]
  unfold Int.fract
  have h : 0 ≤ (16:ℝ)^k*suffix n := mul_nonneg (by positivity) (Int.fract_nonneg _)
  have : (0:ℝ) ≤ ⌊(16:ℝ)^k*suffix n⌋ := by exact_mod_cast Int.floor_nonneg.mpr h
  linarith

private theorem suffix_positive (n : ℕ) : 0 < suffix n := by
  have irr : Irrational (Real.pi*16^n) := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using
      (irrational_pi.mul_natCast (m:=16^n) (by positivity))
  exact Int.fract_pos.mpr (irr.ne_int _)

/-- Irrationality supplies a nonzero next hexadecimal digit beyond any cutoff. -/
private theorem large_suffix_after (N : ℕ) : ∃ k ≥ N, 1/16 ≤ suffix k := by
  by_contra! hidden
  have grow (i : ℕ) : suffix (N+i)=(16:ℝ)^i*suffix N := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show N+i.succ=(N+i)+1 by omega,shift,pow_one]
      have hu := hidden (N+i) (by omega)
      have hl : 0 ≤ suffix (N+i) := Int.fract_nonneg _
      rw [Int.fract_eq_self.mpr ⟨by positivity,by linarith⟩,ih,pow_succ]
      ring
  obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt (1/suffix N) (by norm_num : (1:ℝ)<16)
  have hh := (div_lt_iff₀ (suffix_positive N)).mp hi
  have hu : suffix (N+i) < 1 := Int.fract_lt_one _
  rw [grow] at hu
  linarith

/-- A nonzero digit at the end guarantees a whole preceding block once the
precision lost to the intervening digits is smaller than the position squared. -/
theorem agreement_before (n k : ℕ) (hn : 0<n)
    (hscale : (16:ℝ)^(k+1) ≤ 4*(n:ℝ)^2)
    (hd : 1/16 ≤ Int.fract (Real.pi*16^(n+k))) :
    ⌊16*Int.fract (x n)⌋ = a (n+1) := by
  apply digit_of_separation n hn
  have lo : 1/16 ≤ (16:ℝ)^k*suffix n := hd.trans (shift_le n k)
  have hl : 1/(16:ℝ)^(k+1) ≤ suffix n := by
    apply (div_le_iff₀ (by positivity)).mpr
    rw [pow_succ]
    linarith
  exact (one_div_le_one_div_of_le (by positivity) hscale).trans hl

/-- Arbitrarily far out, the recurrence gives arbitrarily long blocks of
consecutive genuine digits. This conclusion is unconditional. -/
theorem arbitrarily_long_agreement (start length : ℕ) :
    ∃ n : ℕ, start ≤ n ∧ 1 ≤ n ∧
      ∀ j < length, ⌊16*Int.fract (x (n+j))⌋ = a (n+j+1) := by
  let B : ℕ := 16^(length+1)
  obtain ⟨K,hK,hlarge⟩ := large_suffix_after (start+B+1+length)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hK
  let n := start+B+1+m
  have hn : B ≤ n := by dsimp only [n]; omega
  have hnpos : 1 ≤ n := (Nat.succ_le_succ (Nat.zero_le (start+B))).trans (Nat.le_add_right _ m)
  have hstart : start ≤ n := (Nat.le_add_right start B).trans
    ((Nat.le_add_right _ 1).trans (Nat.le_add_right _ m))
  refine ⟨n,hstart,hnpos,?_⟩
  intro j hj
  let k := length-j
  have hkn : n+j+k=start+B+1+length+m := by dsimp only [n,k]; omega
  apply agreement_before (n+j) k (by omega)
  · have hmono : (16:ℝ)^(k+1) ≤ 16^(length+1) :=
      pow_le_pow_right₀ (by norm_num) (by dsimp only [k]; omega)
    have hw : (16:ℝ)^(length+1) ≤ (n+j : ℕ) := by
      have h : B ≤ n+j := by omega
      dsimp only [B] at h
      exact_mod_cast h
    have hpos : (1:ℝ) ≤ (n+j : ℕ) := by exact_mod_cast (show 1 ≤ n+j by omega)
    exact hmono.trans (hw.trans (by nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ)≤1) hpos]))
  · simpa only [hkn,suffix] using hlarge

end OMA.HexPi

theorem OMA.solution : OMA.R_oeis_a062964_R3.H1 := by
  intro n hn
  obtain ⟨h₀,hu⟩ := OMA.HexPi.scaled_remainder n
  rw [abs_of_nonneg h₀]
  refine hu.trans ((div_le_iff₀ (by positivity)).2 ?_)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [sq_nonneg (n:ℝ)]
