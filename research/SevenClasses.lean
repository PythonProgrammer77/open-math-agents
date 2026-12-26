import OMAStatements.S_mo_213033

/-!
# Two-descent by the dyadic valuation on the curve y² = x³ − 3

Credit: @PythonProgrammer77, Codex (GPT-6), for MathOverflow 213033.
The construction of normalized valuations at unramified primes is adapted
from @justinehler, proofs/mo-213033.R1.H3.lean. The choice of curve is
from @bigdegenenergy, reductions/mo-213033.R1.lean.

If x − θ is a square in K[θ] with θ³ = 3, its square root gives an
explicit half. The absolute value of the additive valuation of the first
coordinate strictly decreases under halving at a prime unramified over
2. A prime unramified over 3 excludes points with first coordinate zero.
Hence one affine point already implies one with a nonsquare obstruction.
-/

namespace MordellSeven
open OMA.S_mo_213033 WeierstrassCurve
variable {K : Type} [Field K]

/-- Recover the three elementary symmetric identities for a square root
of x − θ in the algebra with θ³ = 3. -/
lemma symmetric {x a b c : K}
    (h : a^2 + 6*b*c = x) (g : 2*a*b + 3*c^2 = -1) (j : b^2 + 2*a*c = 0) :
    ∃ s t w : K, s^2 = 3*x + 2*t ∧ t^2 = 3*x^2 + 2*s*w ∧ w^2 = x^3 - 3 := by
  let A := a^2 + 6*b*c
  let B := 2*a*b + 3*c^2
  let C := b^2 + 2*a*c
  let w := a^3 + 3*b^3 + 9*c^3 - 9*a*b*c
  have hA : A = x := h
  have hB : B = -1 := g
  have hC : C = 0 := j
  refine ⟨3*a,3*a^2 - 9*b*c,w,?_,?_,?_⟩
  · rw [← h]
    ring
  · have he : (3*a^2 - 9*b*c)^2 = 3*A^2 - 9*B*C + 2*(3*a)*w := by
      unfold A B C w
      ring
    rw [he, hC, hA]
    ring
  · have he : w^2 = A^3 + 3*B^3 + 9*C^3 - 9*A*B*C := by
      unfold A B C w
      ring
    rw [he, hA, hB, hC]
    ring

/-- Produce a half in coordinates, with the doubling identity cleared of denominators. -/
theorem halve {x a b c : K}
    (h : a^2 + 6*b*c = x) (g : 2*a*b + 3*c^2 = -1) (j : b^2 + 2*a*c = 0) :
    ∃ u v : K, v^2 = u^3 - 3 ∧ u*(u^3+24) = 4*x*(u^3 - 3) := by
  obtain ⟨s,t,w,hs,ht,hw⟩ := symmetric h g j
  have hv : (s*t-w)^2 = (x+t)^3 - 3 := by
    linear_combination t^2*hs + t*ht + hw
  have hm : 2*s*(s*t-w) = 3*(x+t)^2 := by
    linear_combination 2*t*hs + ht
  refine ⟨x+t,s*t-w,hv,?_⟩
  linear_combination 4*(s*t-w)^2*hs + 4*(3*x+2*t)*hv -
    (2*s*(s*t-w)+3*(x+t)^2)*hm

open WithZero

/-- Doubling strictly increases the absolute value of the additive 2-adic
valuation of x. The statement includes the case of a 2-adic unit. -/
theorem grow (v : Valuation K (WithZero (Multiplicative ℤ)))
    (h2 : v 2 = exp (-1 : ℤ)) (h3 : v 3 = 1)
    {x u : K} (hx : x ≠ 0) (hu : u ≠ 0)
    (h : u*(u^3+24) = 4*x*(u^3-3)) :
    (log (v u)).natAbs < (log (v x)).natAbs := by
  have nu := (Valuation.ne_zero_iff v).mpr hu
  have nx := (Valuation.ne_zero_iff v).mpr hx
  have h4 : v 4 = exp (-2 : ℤ) := by
    rw [show (4 : K) = 2^2 by norm_num, map_pow, h2, ← exp_nsmul]
    norm_num
  have h24 : v 24 = exp (-3 : ℤ) := by
    rw [show (24 : K) = 2^3*3 by norm_num, map_mul, map_pow, h2, h3, mul_one,
      ← exp_nsmul]
    norm_num
  have he := congrArg v h
  rw [map_mul, map_mul, map_mul, h4] at he
  have hpow : v (u^3) = exp (3 * log (v u)) := by
    rw [map_pow, ← exp_log nu, log_exp, ← exp_nsmul, nsmul_eq_mul]; norm_num
  by_cases hn : log (v u) < 0
  · have ha : v (u^3+24) ≤ exp (-3 : ℤ) :=
      v.map_add_le (by rw [hpow, exp_le_exp]; omega) h24.le
    have hb : v (u^3-3) = 1 :=
      (v.map_sub_eq_of_lt_right (by rw [hpow, h3, ← exp_zero, exp_lt_exp]; omega)).trans h3
    have hi : exp (-2 : ℤ) * v x ≤ v u * exp (-3 : ℤ) := by
      rw [hb, mul_one] at he
      rw [← he]
      exact mul_le_mul_right ha _
    rw [← exp_log nx, ← exp_log nu, ← exp_add, ← exp_add, exp_le_exp] at hi
    omega
  · have hlt : v 24 < v (u^3) := by rw [h24, hpow, exp_lt_exp]; omega
    have hb : v (u^3-3) ≤ v (u^3) :=
      v.map_sub_le le_rfl (by rw [h3, hpow, ← exp_zero, exp_le_exp]; omega)
    have hi : v u * v (u^3) ≤ exp (-2 : ℤ) * v x * v (u^3) := by
      rw [v.map_add_eq_of_lt_left hlt] at he
      rw [he]
      exact mul_le_mul_right hb _
    rw [hpow, ← exp_log nx, ← exp_log nu, log_exp, ← exp_add, ← exp_add, ← exp_add,
      exp_le_exp] at hi
    omega

open WithZero

/-- Unless there are no affine points, there is a point whose x − θ
is not a square. No finite generation of the group is required. -/
theorem obstruction (v : Valuation K (WithZero (Multiplicative ℤ)))
    (h2 : v 2 = exp (-1 : ℤ)) (h3 : v 3 = 1)
    (h0 : ∀ y : K, y^2 ≠ -3) {x y : K} (h : y^2 = x^3 - 3) :
    ∃ x y : K, y^2 = x^3 - 3 ∧
      ¬ ∃ a b c : K, a^2 + 6*b*c = x ∧ 2*a*b + 3*c^2 = -1 ∧ b^2 + 2*a*c = 0 := by
  have hn : ∀ {a b : K}, b^2 = a^3 - 3 → a ≠ 0 := by
    rintro a b he rfl
    exact h0 b (by simpa using he)
  generalize hm : (log (v x)).natAbs = n
  induction n using Nat.strong_induction_on generalizing x y with
  | h n ih =>
    by_cases hw : ∃ a b c : K, a^2 + 6*b*c = x ∧ 2*a*b + 3*c^2 = -1 ∧ b^2 + 2*a*c = 0
    · obtain ⟨a,b,c,ha,hb,hc⟩ := hw
      obtain ⟨u,w,hw,hd⟩ := halve ha hb hc
      exact ih _ ((grow v h2 h3 (hn h) (hn hw) hd).trans_eq hm) hw rfl
    exact ⟨x,y,h,hw⟩

-- Adapted from @justinehler, proofs/mo-213033.R1.H3.lean, for a variable prime.
lemma no_sq_eq_exp_neg_one (a : (WithZero (Multiplicative ℤ))) : a ^ 2 ≠ WithZero.exp (-1 : ℤ) := by
  by_cases ha : a = 0
  · subst ha; rw [zero_pow (by decide)]; exact (WithZero.exp_ne_zero).symm
  · intro h
    rw [← WithZero.exp_log ha, ← WithZero.exp_nsmul, WithZero.exp_inj] at h
    have h' : 2 * WithZero.log a = -1 := by simpa [nsmul_eq_mul] using h
    omega

lemma eq_exp_neg_one_of_bounds {a : (WithZero (Multiplicative ℤ))}
    (h1 : WithZero.exp (-2 : ℤ) < a) (h2 : a ≤ WithZero.exp (-1 : ℤ)) :
    a = WithZero.exp (-1 : ℤ) := by
  have ha : a ≠ 0 := by
    intro h0
    rw [h0] at h1
    exact not_lt_of_ge bot_le h1
  rw [← WithZero.exp_log ha, WithZero.exp_lt_exp] at h1
  rw [← WithZero.exp_log ha, WithZero.exp_le_exp] at h2
  rw [← WithZero.exp_log ha, WithZero.exp_inj]
  omega

lemma exists_valuation (K : Type) [Field K] [NumberField K]
    (q : ℕ) (hq : Nat.Prime q) (hd : ¬ (q : ℤ) ∣ NumberField.discr K) :
    ∃ v : Valuation K (WithZero (Multiplicative ℤ)),
      v (q : K) = WithZero.exp (-1 : ℤ) ∧
      (∀ n : ℕ, v (n : K) ≤ 1) ∧
      (∀ n : ℕ, ¬ (q : ℕ) ∣ n → v (n : K) = 1) := by
  classical
  let O := NumberField.RingOfIntegers K
  have hp : Prime (q : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hq)
  let p : Ideal ℤ := Ideal.span {(q : ℤ)}
  have : p.IsMaximal := (Ideal.irreducible_iff_isMaximal_span_singleton hp.ne_zero).mp
    hp.irreducible
  have hu : Algebra.IsUnramifiedIn O p :=
    (NumberField.not_dvd_discr_iff_isUnramifiedIn K O hp).mp hd
  obtain ⟨P, hP, hPo⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := O) p
  have : P.IsMaximal := hP
  have : P.LiesOver p := hPo
  have hmap : p.map (algebraMap ℤ O) = Ideal.span {(q : O)} := by
    simp [p, Ideal.map_span]
  have hle : p.map (algebraMap ℤ O) ≤ P := by
    rw [Ideal.map_le_iff_le_comap]
    change p ≤ P.under ℤ
    rw [← Ideal.over_def P p]
  have h3map : (q : O) ∈ p.map (algebraMap ℤ O) :=
    hmap ▸ Ideal.mem_span_singleton_self (q : O)
  have h3P : (q : O) ∈ P := hle h3map
  have h3ne : (q : O) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hPne : P ≠ ⊥ := by
    intro e
    rw [e, Ideal.mem_bot] at h3P
    exact h3ne h3P
  have h3notP2 : (q : O) ∉ P ^ 2 := by
    intro h3sq
    have hram : p.ramificationIdx' P ≠ 1 :=
      (Ideal.ramificationIdx'_ne_one_iff hle).mpr (by rwa [hmap, Ideal.span_singleton_le_iff_mem])
    apply hram
    have hne : p.map (algebraMap ℤ O) ≠ ⊥ := by
      intro e
      rw [e, Ideal.mem_bot] at h3map
      exact h3ne h3map
    rw [Ideal.ramificationIdx'_eq_ramificationIdx' p P hne]
    exact hu.ramificationIdx_eq_one hPo
  let w : IsDedekindDomain.HeightOneSpectrum O := ⟨P, hP.isPrime, hPne⟩
  refine ⟨w.valuation K, ?_, ?_, ?_⟩
  · have h3eq : (q : K) = algebraMap O K (q : O) := (map_natCast (algebraMap O K) q).symm
    rw [h3eq, w.valuation_of_algebraMap]
    have hle1 : w.intValuation (q : O) ≤ WithZero.exp (-1 : ℤ) := by
      have := (w.intValuation_le_pow_iff_mem (q : O) 1).mpr (by simpa [w] using h3P)
      simpa using this
    have hgt2 : WithZero.exp (-2 : ℤ) < w.intValuation (q : O) := by
      rw [lt_iff_not_ge]
      intro hle2
      have hmem2 := (w.intValuation_le_pow_iff_mem (q : O) 2).mp (by simpa using hle2)
      exact h3notP2 hmem2
    exact eq_exp_neg_one_of_bounds hgt2 hle1
  · intro n
    have hneq : (n : K) = algebraMap O K (n : O) := (map_natCast (algebraMap O K) n).symm
    rw [hneq, w.valuation_of_algebraMap]
    exact w.intValuation_le_one (n : O)
  · intro n hn
    have hneq : (n : K) = algebraMap O K (n : O) := (map_natCast (algebraMap O K) n).symm
    rw [hneq, w.valuation_of_algebraMap, w.intValuation_eq_one_iff]
    intro hmem
    have hunder : (n : ℤ) ∈ P.under ℤ := by
      change algebraMap ℤ O (n : ℤ) ∈ P
      simpa using hmem
    rw [← Ideal.over_def P p] at hunder
    have hdvd : (q : ℤ) ∣ (n : ℤ) := Ideal.mem_span_singleton.mp hunder
    exact hn (Int.ofNat_dvd.mp hdvd)

lemma not_dvd_discr [NumberField K] (hd : AbsDiscrIsPowSeven K)
    {q : ℕ} (hq : Nat.Prime q) (he : ¬ q ∣ 7) : ¬ (q : ℤ) ∣ NumberField.discr K := by
  obtain ⟨n, hn⟩ := hd
  intro h
  have ha : q ∣ 7^n := by simpa [hn] using Int.natAbs_dvd_natAbs.mpr h
  exact he (hq.dvd_of_dvd_pow ha)

lemma no_neg_three [NumberField K] (h : ¬ (3 : ℤ) ∣ NumberField.discr K)
    (y : K) : y^2 ≠ -3 := by
  obtain ⟨v,hv,_⟩ := exists_valuation K 3 (by decide) (by simpa using h)
  simp only [Nat.cast_ofNat] at hv
  intro e
  apply no_sq_eq_exp_neg_one (v y)
  rw [← map_pow, e, v.map_neg, hv]

/-- All number fields unramified at 2 and 3 admit this descent. -/
theorem two_descent [NumberField K]
    (h₂ : ¬ (2 : ℤ) ∣ NumberField.discr K) (h₃ : ¬ (3 : ℤ) ∣ NumberField.discr K)
    {x y : K} (h : y^2 = x^3 - 3) :
    ∃ x y : K, y^2 = x^3 - 3 ∧
      ¬ ∃ a b c : K, a^2 + 6*b*c = x ∧ 2*a*b + 3*c^2 = -1 ∧ b^2 + 2*a*c = 0 := by
  obtain ⟨v,hv,_,hv'⟩ := exists_valuation K 2 (by decide) (by simpa using h₂)
  exact obstruction v (by simpa using hv) (by simpa using hv' 3 (by decide)) (no_neg_three h₃) h

theorem seven_descent [NumberField K] (hd : AbsDiscrIsPowSeven K)
    {x y : K} (h : y^2 = x^3 - 3) :
    ∃ x y : K, y^2 = x^3 - 3 ∧
      ¬ ∃ a b c : K, a^2 + 6*b*c = x ∧ 2*a*b + 3*c^2 = -1 ∧ b^2 + 2*a*c = 0 := by
  apply two_descent _ _ h
  · simpa using not_dvd_discr hd (q := 2) (by decide) (by decide)
  · simpa using not_dvd_discr hd (q := 3) (by decide) (by decide)

end MordellSeven

/-!
# Rational square classes in extensions unramified away from seven

Credit: @PythonProgrammer77, Codex (GPT-6), for MathOverflow 213033.

Every rational number becoming a square in K is either a square or
minus seven times a square. Strip pairs of prime factors and use the
valuation of the square of z + 1 at 2 to rule out −1 and 7.
-/

namespace SevenClasses
open OMA.S_mo_213033 MordellSeven WithZero
variable {K : Type} [Field K] [NumberField K]

lemma even_prime (hd : AbsDiscrIsPowSeven K)
    {n : ℤ} (hs : IsSquare (n : K)) {p : ℕ} (hp : p.Prime)
    (h7 : p ≠ 7) (hdv : p ∣ n.natAbs) : p^2 ∣ n.natAbs := by
  obtain ⟨v,hv,_,hu⟩ := exists_valuation K p hp
    (not_dvd_discr hd hp (fun h => ((Nat.dvd_prime (by decide : Nat.Prime 7)).mp h).elim
      hp.ne_one h7))
  have he : v (n : K) = v (n.natAbs : K) := by
    rcases Int.natAbs_eq n with hn|hn
    · simpa using congrArg (fun z : ℤ => v (z : K)) hn
    · simpa [v.map_neg] using congrArg (fun z : ℤ => v (z : K)) hn
  have ht := hs.map v
  rw [he] at ht
  obtain ⟨m,hm⟩ := hdv
  rw [hm,Nat.cast_mul,map_mul,hv] at ht
  rw [hm,sq]
  by_contra hn
  have hpm : ¬ p ∣ m := fun h => hn (mul_dvd_mul_left p h)
  rw [hu m hpm,mul_one,isSquare_iff_exists_sq] at ht
  obtain ⟨z,hz⟩ := ht
  exact no_sq_eq_exp_neg_one z hz.symm

lemma bad_sign (hd : AbsDiscrIsPowSeven K) {a : K}
    (ha : a = -1 ∨ a = 7) : ¬ IsSquare a := by
  obtain ⟨v,hv,_,hu⟩ := exists_valuation K 2 (by decide)
    (not_dvd_discr hd (q := 2) (by decide) (by decide))
  simp only [Nat.cast_ofNat] at hv
  have h7 : v 7 = 1 := by simpa using hu 7 (by decide)
  rintro ⟨z,hz⟩
  have hsq : v z ^ 2 = 1 := by
    rw [sq,← map_mul,← hz]
    rcases ha with h|h
    · rw [h,v.map_neg,map_one]
    · rwa [h]
  have h1 : v z = 1 := by
    rcases lt_trichotomy (v z) 1 with h|h|h
    · exact ((pow_lt_one₀ bot_le h (by decide : 2 ≠ 0)).ne hsq).elim
    · exact h
    · exact ((one_lt_pow₀ h (by decide : 2 ≠ 0)).ne hsq.symm).elim
  apply no_sq_eq_exp_neg_one (v (z+1))
  rw [← map_pow]
  rcases ha with rfl|rfl
  · rw [show (z+1)^2 = 2*z by linear_combination -hz,map_mul,hv,h1,mul_one]
  · have h4 : v 4 < v z := by
      rw [show (4 : K) = 2^2 by norm_num,map_pow,hv,h1,← exp_nsmul,← exp_zero,exp_lt_exp]
      norm_num
    rw [show (z+1)^2 = 2*(z+4) by linear_combination -hz,map_mul,
      v.map_add_eq_of_lt_left h4,h1,hv,mul_one]

lemma square_factor (hd : AbsDiscrIsPowSeven K)
    {n : ℤ} (hs : IsSquare (n : K)) (h : n.natAbs ≠ 1) (h7 : n.natAbs ≠ 7) :
    ∃ p : ℕ, p.Prime ∧ p^2 ∣ n.natAbs := by
  obtain ⟨p,hp,hp'⟩ := Nat.exists_prime_and_dvd h
  by_cases hp7 : p = 7
  · subst p
    obtain ⟨m,hm⟩ := hp'
    obtain ⟨q,hq,hq'⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    refine ⟨q,hq,?_⟩
    by_cases hq7 : q = 7
    · subst q
      rw [hm,sq]
      exact mul_dvd_mul_left _ hq'
    exact even_prime hd hs hq hq7 (hm.symm ▸ dvd_mul_of_dvd_right hq' 7)
  exact ⟨p,hp,even_prime hd hs hp hp7 hp'⟩

theorem integral_class (hd : AbsDiscrIsPowSeven K)
    {n : ℤ} (hs : IsSquare (n : K)) :
    ∃ m : ℤ, n = m^2 ∨ n = -7*m^2 := by
  generalize he : n.natAbs = N
  induction N using Nat.strong_induction_on generalizing n with
  | h N ih =>
    by_cases hn : n = 0
    · exact ⟨0, .inl (by simp [hn])⟩
    by_cases h1 : n.natAbs = 1
    · rcases Int.natAbs_eq_iff.mp h1 with e|e
      · exact ⟨1,.inl (by simpa using e)⟩
      · exact (bad_sign hd (.inl (by simp [e])) hs).elim
    by_cases h7 : n.natAbs = 7
    · rcases Int.natAbs_eq_iff.mp h7 with e|e
      · exact (bad_sign hd (.inr (by simp [e])) hs).elim
      · exact ⟨1,.inr (by simpa using e)⟩
    obtain ⟨p,hp,hp'⟩ := square_factor hd hs h1 h7
    have hdv : (p : ℤ)^2 ∣ n := Int.natAbs_dvd_natAbs.mp (by simpa using hp')
    obtain ⟨k,rfl⟩ := hdv
    have hk : k ≠ 0 := by rintro rfl; simp at hn
    have hlt : k.natAbs < N := by
      rw [← he,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
      exact lt_mul_of_one_lt_left (Int.natAbs_pos.mpr hk) (one_lt_pow₀ hp.one_lt (by decide))
    have hs' : IsSquare (k : K) := by
      push_cast at hs
      have hpK : (p : K) ≠ 0 := by exact_mod_cast hp.ne_zero
      simpa [hpK] using hs.div (IsSquare.sq (p : K))
    obtain ⟨m,hm|hm⟩ := ih _ hlt hs' rfl
    · exact ⟨p*m,.inl (by rw [hm];ring)⟩
    · exact ⟨p*m,.inr (by rw [hm];ring)⟩

/-- A rational number becomes a square only in the trivial class or the
class of −7. This includes arbitrary nonnormal fields. -/
theorem rational_class (hd : AbsDiscrIsPowSeven K)
    {q : ℚ} (hs : IsSquare (q : K)) :
    ∃ m : ℚ, q = m^2 ∨ q = -7*m^2 := by
  have hn : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have he : ((q.num * q.den : ℤ) : ℚ) = q * (q.den : ℚ)^2 := by
    push_cast
    rw [← Rat.den_mul_eq_num];ring
  have hh : IsSquare ((q.num * q.den : ℤ) : K) := by
    have he' := congrArg (fun x : ℚ => (x : K)) he
    simp only [Rat.cast_intCast,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast] at he'
    rw [he']
    exact hs.mul (IsSquare.sq _)
  obtain ⟨m,hm|hm⟩ := integral_class hd hh
  · refine ⟨m/(q.den : ℚ), .inl ?_⟩
    rw [div_pow,eq_div_iff (pow_ne_zero _ hn),← he,hm,Int.cast_pow]
  · refine ⟨m/(q.den : ℚ), .inr ?_⟩
    rw [div_pow,← mul_div_assoc,eq_div_iff (pow_ne_zero _ hn),← he,hm]
    push_cast
    rfl

end SevenClasses
