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
# A nonsquare of square norm in a pure cubic extension

Credit: @PythonProgrammer77, Codex (GPT-6), for MathOverflow 213033.

At 3 the valuation excludes a cube root, so adjoining a cube root gives
a cubic number field. Compute its multiplication matrices, norm and trace,
and identify the three coordinate conditions in two-descent with a
genuine square condition in the cubic field.
-/

namespace PureThree
open OMA.S_mo_213033 MordellSeven Polynomial Module
variable {K L : Type} [Field K] [Field L] [Algebra K L]

/-- Build the cubic algebra as a number field with a specified basis. -/
theorem cubic (K : Type) [Field K] [NumberField K] (h : ¬ (3 : ℤ) ∣ NumberField.discr K) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (_ : NumberField L)
      (t : L) (B : Basis (Fin 3) K L), t^3 = 3 ∧ B 0 = 1 ∧ B 1 = t ∧ B 2 = t^2 := by
  obtain ⟨v,hv,_⟩ := exists_valuation K 3 (by decide) (by simpa using h)
  simp only [Nat.cast_ofNat] at hv
  let f := (X^3 - C 3 : K[X])
  have hf : Irreducible f := by
    refine X_pow_sub_C_irreducible_of_prime (by decide) ?_
    intro b hb
    have he : (v b)^3 = WithZero.exp (-1 : ℤ) := by rw [← map_pow, hb, hv]
    have ne : v b ≠ 0 := by
      intro e
      rw [e, zero_pow (by decide : 3 ≠ 0)] at he
      exact WithZero.exp_ne_zero he.symm
    rw [← WithZero.exp_log ne, ← WithZero.exp_nsmul, WithZero.exp_inj, nsmul_eq_mul] at he
    norm_num at he
    omega
  let : Fact (Irreducible f) := ⟨hf⟩
  let D := AdjoinRoot.powerBasis hf.ne_zero
  let := Module.Finite.of_basis D.basis
  let := NumberField.of_module_finite K (AdjoinRoot f)
  have hd : D.dim = 3 := by
    unfold D
    rw [AdjoinRoot.powerBasis_dim]
    exact natDegree_X_pow_sub_C ..
  let B := D.basis.reindex (finCongr hd)
  have hb (i : Fin 3) : B i = (AdjoinRoot.root f)^i.val := by
    unfold B
    rw [Basis.reindex_apply, PowerBasis.basis_eq_pow]
    rfl
  refine ⟨AdjoinRoot f, inferInstance, inferInstance, inferInstance, AdjoinRoot.root f,
    B, ?_, by simpa using hb 0, by simpa using hb 1, by simpa using hb 2⟩
  have he := AdjoinRoot.eval₂_root f
  simpa [f, sub_eq_zero, map_ofNat] using he

lemma coordinates {t : L} {B : Basis (Fin 3) K L}
    (h0 : B 0 = 1) (h1 : B 1 = t) (h2 : B 2 = t^2) (z : L) :
    ∃ a b c : K, z = algebraMap K L a + algebraMap K L b * t + algebraMap K L c * t^2 := by
  refine ⟨B.repr z 0, B.repr z 1, B.repr z 2, ?_⟩
  simpa [Fin.sum_univ_succ, h0, h1, h2, Algebra.smul_def, add_assoc] using (B.sum_repr z).symm

lemma repr {t : L} {B : Basis (Fin 3) K L}
    (h0 : B 0 = 1) (h1 : B 1 = t) (h2 : B 2 = t^2) (a b c : K) :
    ∀ i : Fin 3, B.repr (algebraMap K L a + algebraMap K L b * t +
      algebraMap K L c * t^2) i = ![a,b,c] i := by
  have he : algebraMap K L a + algebraMap K L b * t + algebraMap K L c * t^2 =
      a • B 0 + b • B 1 + c • B 2 := by simp [h0,h1,h2,Algebra.smul_def]
  rw [he]
  intro i
  fin_cases i <;> simp

variable {t : L} {B : Basis (Fin 3) K L}

lemma coefficients (h0 : B 0 = 1) (h1 : B 1 = t) (h2 : B 2 = t^2)
    {a b c d e f : K}
    (h : algebraMap K L a + algebraMap K L b * t + algebraMap K L c * t^2 =
      algebraMap K L d + algebraMap K L e * t + algebraMap K L f * t^2) :
    a = d ∧ b = e ∧ c = f := by
  have hh (i : Fin 3) : ![a,b,c] i = ![d,e,f] i := by
    rw [← repr h0 h1 h2, ← repr h0 h1 h2 d e f,h]
  exact ⟨hh 0, hh 1, hh 2⟩

lemma square_expansion (ht : t^3 = 3) (a b c : K) :
    (algebraMap K L a + algebraMap K L b * t + algebraMap K L c * t^2)^2 =
      algebraMap K L (a^2 + 6*b*c) + algebraMap K L (2*a*b + 3*c^2) * t +
      algebraMap K L (b^2 + 2*a*c) * t^2 := by
  simp only [map_add, map_pow, map_mul, map_ofNat]
  linear_combination (2*algebraMap K L b*algebraMap K L c+(algebraMap K L c)^2*t)*ht

theorem square_iff (ht : t^3 = 3) (h0 : B 0 = 1) (h1 : B 1 = t) (h2 : B 2 = t^2) (x : K) :
    IsSquare (algebraMap K L x - t) ↔
      ∃ a b c : K, a^2 + 6*b*c = x ∧ 2*a*b + 3*c^2 = -1 ∧ b^2 + 2*a*c = 0 := by
  rw [isSquare_iff_exists_sq]
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨a,b,c,rfl⟩ := coordinates h0 h1 h2 z
    refine ⟨a,b,c,coefficients h0 h1 h2 ?_⟩
    rw [← square_expansion ht, ← hz]
    simp [sub_eq_add_neg]
  · rintro ⟨a,b,c,ha,hb,hc⟩
    refine ⟨algebraMap K L a + algebraMap K L b * t + algebraMap K L c * t^2, ?_⟩
    rw [square_expansion ht,ha,hb,hc]
    simp [sub_eq_add_neg]

variable {t : L} {B : Basis (Fin 3) K L}

lemma matrix (ht : t^3 = 3) (h0 : B 0 = 1) (h1 : B 1 = t) (h2 : B 2 = t^2)
    (a b c : K) :
    Algebra.leftMulMatrix B (algebraMap K L a + algebraMap K L b*t + algebraMap K L c*t^2) =
      !![a,3*c,3*b; b,a,3*c; c,b,a] := by
  ext i j
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  fin_cases j
  · change B.repr (_ * B 0) i = _
    rw [h0, mul_one, repr h0 h1 h2]
    fin_cases i <;> rfl
  · change B.repr (_ * B 1) i = _
    rw [h1]
    have he : (algebraMap K L a + algebraMap K L b*t + algebraMap K L c*t^2)*t =
        algebraMap K L (3*c) + algebraMap K L a*t + algebraMap K L b*t^2 := by
      simp only [map_mul,map_ofNat]
      linear_combination algebraMap K L c * ht
    rw [he,repr h0 h1 h2]
    fin_cases i <;> rfl
  · change B.repr (_ * B 2) i = _
    rw [h2]
    have he : (algebraMap K L a + algebraMap K L b*t + algebraMap K L c*t^2)*t^2 =
        algebraMap K L (3*b) + algebraMap K L (3*c)*t + algebraMap K L a*t^2 := by
      simp only [map_mul,map_ofNat]
      linear_combination (algebraMap K L b + algebraMap K L c*t)*ht
    rw [he,repr h0 h1 h2]
    fin_cases i <;> rfl

lemma norm (ht : t^3 = 3) (h0 : B 0 = 1) (h1 : B 1 = t) (h2 : B 2 = t^2)
    (a b c : K) :
    Algebra.norm K (algebraMap K L a + algebraMap K L b*t + algebraMap K L c*t^2) =
      a^3 + 3*b^3 + 9*c^3 - 9*a*b*c := by
  rw [Algebra.norm_eq_matrix_det B, matrix ht h0 h1 h2, Matrix.det_fin_three]
  simp
  ring

lemma trace (ht : t^3 = 3) (h0 : B 0 = 1) (h1 : B 1 = t) (h2 : B 2 = t^2)
    (a b c : K) :
    Algebra.trace K L (algebraMap K L a + algebraMap K L b*t + algebraMap K L c*t^2) = 3*a := by
  rw [Algebra.trace_eq_matrix_trace B, matrix ht h0 h1 h2, Matrix.trace_fin_three]
  simp
  ring

variable {t : L} {B : Basis (Fin 3) K L}

/-- The Kummer obstruction must be a nonsquare of square norm. -/
theorem obstruct [NumberField K] (hd : AbsDiscrIsPowSeven K)
    (ht : t^3 = 3) (h0 : B 0 = 1) (h1 : B 1 = t) (h2 : B 2 = t^2)
    {x y : K} (h : y^2 = x^3 - 3) :
    ∃ x y : K, y^2 = x^3 - 3 ∧ ¬ IsSquare (algebraMap K L x - t) ∧
      Algebra.norm K (algebraMap K L x - t) = y^2 := by
  obtain ⟨u,v,he,hn⟩ := seven_descent hd h
  refine ⟨u,v,he,fun hs => hn ((square_iff ht h0 h1 h2 u).mp hs), ?_⟩
  have hm := norm ht h0 h1 h2 u (-1) 0
  rw [he]
  simpa [sub_eq_add_neg, pow_succ] using hm

end PureThree

/-!
# Local obstruction to a square class meeting the line K − t

Credit: @PythonProgrammer77, Codex (GPT-6), for MathOverflow 213033.

In a pure cubic extension t³ = 3, a class with representative
1 + 4A + 2Bt + 2Ct² cannot meet K − t when A, B and C are integral
at an unramified place above two and B is a unit there. Clear
denominators by a coordinate of largest value. Reducing two coefficient
equations modulo two and then modulo four gives an impossible common
factor. The residue field need not be finite.
-/

namespace DyadicClass
open WithZero PureThree
variable {K L : Type} [Field K] [Field L] [Algebra K L]

section residue
variable {R k : Type} [CommRing R] [IsDomain R] [Field k]

/-- Cancelling the leading 2 in the linear coefficient over an
unramified dyadic valuation ring. -/
lemma cancel_two (f : R →+* k) (h2 : (2 : R) ≠ 0) (hf : f 2 = 0)
    {X Y : R} (h : 2*X + 4*Y = 0) : f X = 0 := by
  have he : 2*(X + 2*Y) = 0 := by linear_combination h
  have hh := congrArg f ((mul_eq_zero.mp he).resolve_left h2)
  simpa only [map_zero,map_add,map_mul,hf,zero_mul,add_zero] using hh

lemma residue_test (f : R →+* k) (h2 : (2 : R) ≠ 0) (hf : f 2 = 0)
    (hu : ∀ z, f z = 0 → ∃ w, z = 2*w)
    {A B C a b c m : R} (hB : f B ≠ 0)
    (h : (1+4*A)*(2*a*b+3*c^2) + 2*B*(a^2+6*b*c) + 6*C*(b^2+2*a*c) = -m^2)
    (g : (1+4*A)*(b^2+2*a*c) + 2*B*(2*a*b+3*c^2) + 2*C*(a^2+6*b*c) = 0) :
    f a = 0 ∧ f b = 0 ∧ f c = 0 ∧ f m = 0 := by
  have h4 : f 4 = 0 := by rw [show (4:R) = 2*2 by ring,map_mul,hf,zero_mul]
  have h6 : f 6 = 0 := by rw [show (6:R) = 2*3 by ring,map_mul,hf,zero_mul]
  have h3 : f 3 = 1 := by rw [show (3:R) = 2+1 by ring,map_add,hf,map_one,zero_add]
  have hb : f b = 0 := by
    have hg := congrArg f g
    simp only [map_add,map_mul,map_pow,map_one,map_zero,h4,hf,zero_mul,one_mul,
      add_zero,zero_add] at hg
    exact eq_zero_of_pow_eq_zero hg
  have hm : f (m-c) = 0 := by
    have hh := congrArg f h
    simp only [map_add,map_mul,map_pow,map_one,map_neg,h4,h6,h3,hf,zero_mul,
      one_mul,add_zero,zero_add] at hh
    have hk : (2 : k) = 0 := by simpa [map_ofNat] using hf
    have ne : -(f m)^2 = (f m)^2 := by linear_combination -(f m)^2*hk
    rw [ne] at hh
    rw [map_sub]
    apply eq_zero_of_pow_eq_zero (n := 2)
    rw [sub_sq,hk,zero_mul,zero_mul,sub_zero,hh]
    linear_combination (f m)^2*hk
  obtain ⟨d,hd⟩ := hu b hb
  obtain ⟨e,he⟩ := hu (m-c) hm
  rw [hd,show m = c + 2*e by linear_combination he] at h
  have ha : f a = 0 := by
    have he' : f (B*a^2) = 0 := by
      apply cancel_two f h2 hf (Y := a*d + c^2 + c*e + e^2 +
        A*(4*a*d+3*c^2) + 6*B*d*c + 3*C*(2*d^2+a*c))
      linear_combination h
    rw [map_mul,map_pow] at he'
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp he').resolve_left hB)
  obtain ⟨q,hq⟩ := hu a ha
  rw [hd,hq] at g
  have hc : f (B*c^2) = 0 := by
    apply cancel_two f h2 hf (Y := d^2 + q*c + 4*A*(d^2+q*c) + 4*B*q*d +
      B*c^2 + 2*C*(q^2+3*d*c))
    linear_combination g
  rw [map_mul,map_pow] at hc
  have hc' := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hc).resolve_left hB)
  rw [map_sub,hc',sub_zero] at hm
  exact ⟨ha,hb,hc',hm⟩

end residue

variable (v : Valuation K (WithZero (Multiplicative ℤ)))

lemma lift (hv : v 2 = exp (-1 : ℤ)) (x : v.valuationSubring)
    (hx : IsLocalRing.residue v.valuationSubring x = 0) :
    ∃ y : v.valuationSubring, x = 2*y := by
  rw [IsLocalRing.residue_eq_zero_iff,v.mem_maximalIdeal_iff] at hx
  have hn : v 2 ≠ 0 := by rw [hv];exact exp_ne_zero
  have he : v (x : K) ≤ v 2 := by
    by_cases hz : v (x : K) = 0
    · rw [hz]; exact bot_le
    rw [← exp_log hz, ← exp_zero, exp_lt_exp] at hx
    rw [hv,← exp_log hz,exp_le_exp]
    omega
  refine ⟨⟨(x : K)/2,?_⟩,?_⟩
  · rw [v.mem_valuationSubring_iff,map_div₀,div_le_one₀ (lt_of_le_of_ne bot_le hn.symm)]
    exact he
  · apply Subtype.ext
    change (x : K) = v.valuationSubring.subtype (2 * _)
    rw [map_mul,map_ofNat]
    change (x : K) = 2 * ((x : K) / 2)
    exact (mul_div_cancel₀ _ ((Valuation.ne_zero_iff _).mp hn)).symm

theorem integral_test (hv : v 2 = exp (-1 : ℤ))
    {A B C a b c m : K} (hA : v A ≤ 1) (hB : v B = 1) (hC : v C ≤ 1)
    (ha : v a ≤ 1) (hb : v b ≤ 1) (hc : v c ≤ 1) (hm : v m ≤ 1)
    (h : (1+4*A)*(2*a*b+3*c^2) + 2*B*(a^2+6*b*c) + 6*C*(b^2+2*a*c) = -m^2)
    (g : (1+4*A)*(b^2+2*a*c) + 2*B*(2*a*b+3*c^2) + 2*C*(a^2+6*b*c) = 0) :
    v a < 1 ∧ v b < 1 ∧ v c < 1 ∧ v m < 1 := by
  let O := v.valuationSubring
  let f := IsLocalRing.residue O
  have h2 : (2 : O) ≠ 0 := by
    intro e
    have he := congrArg O.subtype e
    rw [map_ofNat,map_zero] at he
    rw [he,map_zero] at hv
    exact exp_ne_zero hv.symm
  have hf : f 2 = 0 := by
    rw [show f = IsLocalRing.residue O from rfl,IsLocalRing.residue_eq_zero_iff]
    apply (v.mem_maximalIdeal_iff).mpr
    change v (O.subtype 2) < 1
    rw [map_ofNat,hv,← exp_zero,exp_lt_exp];decide
  have hn : f ⟨B,hB.le⟩ ≠ 0 := by
    intro he
    exact hB.not_lt ((v.mem_maximalIdeal_iff).mp ((IsLocalRing.residue_eq_zero_iff _).mp he))
  have ht := residue_test f h2 hf (lift v hv) (A := ⟨A,hA⟩) (C := ⟨C,hC⟩)
    (a := ⟨a,ha⟩) (b := ⟨b,hb⟩) (c := ⟨c,hc⟩) (m := ⟨m,hm⟩) hn
  have hs (x y : O) (h : O.subtype x = O.subtype y) : x = y := Subtype.ext h
  have hi := ht (by apply hs; simp only [map_add,map_mul,map_one,map_pow,map_neg,map_ofNat];exact h)
    (by apply hs; simp only [map_add,map_mul,map_one,map_pow,map_zero,map_ofNat];exact g)
  have hu (z : O) (he : f z = 0) : v (z : K) < 1 :=
    (v.mem_maximalIdeal_iff).mp ((IsLocalRing.residue_eq_zero_iff _).mp he)
  exact ⟨hu _ hi.1,hu _ hi.2.1,hu _ hi.2.2.1,hu _ hi.2.2.2⟩

variable (v : Valuation K (WithZero (Multiplicative ℤ)))

theorem impossible (hv : v 2 = exp (-1 : ℤ))
    {A B C a b c : K} (hA : v A ≤ 1) (hB : v B = 1) (hC : v C ≤ 1)
    (h : (1+4*A)*(2*a*b+3*c^2) + 2*B*(a^2+6*b*c) + 6*C*(b^2+2*a*c) = -1)
    (g : (1+4*A)*(b^2+2*a*c) + 2*B*(2*a*b+3*c^2) + 2*C*(a^2+6*b*c) = 0) :
    False := by
  classical
  obtain ⟨r,hr,hr'⟩ := Finset.exists_max_image ({a,b,c,1} : Finset K) v (by simp)
  have ha := hr' a (by simp)
  have hb := hr' b (by simp)
  have hc := hr' c (by simp)
  have hm := hr' 1 (by simp)
  have hp : 0 < v r := lt_of_lt_of_le (by rw [map_one];exact zero_lt_one) hm
  have hn := (Valuation.ne_zero_iff v).mp hp.ne'
  have hu (x : K) (hx : v x ≤ v r) : v (x/r) ≤ 1 := by
    rwa [map_div₀,div_le_one₀ hp]
  have ht := integral_test v hv hA hB hC (hu a ha) (hu b hb) (hu c hc) (hu 1 hm)
    (by field_simp;linear_combination h) (by field_simp;linear_combination g)
  have hh : v (r/r) = 1 := by rw [div_self hn,map_one]
  simp only [Finset.mem_insert,Finset.mem_singleton] at hr
  rcases hr with rfl|rfl|rfl|rfl
  · exact ht.1.ne hh
  · exact ht.2.1.ne hh
  · exact ht.2.2.1.ne hh
  · exact ht.2.2.2.ne hh

lemma multiplication {t : L} (ht : t^3 = 3) (a b c p q r : K) :
    (algebraMap K L a + algebraMap K L b*t + algebraMap K L c*t^2) *
    (algebraMap K L p + algebraMap K L q*t + algebraMap K L r*t^2) =
    algebraMap K L (a*p+3*b*r+3*c*q) + algebraMap K L (a*q+b*p+3*c*r)*t +
      algebraMap K L (a*r+b*q+c*p)*t^2 := by
  simp only [map_add,map_mul,map_ofNat]
  linear_combination (algebraMap K L b*algebraMap K L r + algebraMap K L c*algebraMap K L q +
    algebraMap K L c*algebraMap K L r*t)*ht

/-- Local square-class obstruction. The coefficient of t in a representative
congruent to 1 + 2Bt + 2Ct² modulo 4 cannot have valuation exactly one. -/
theorem test (hv : v 2 = exp (-1 : ℤ))
    {t : L} {D : Module.Basis (Fin 3) K L}
    (ht : t^3 = 3) (h0 : D 0 = 1) (h1 : D 1 = t) (h2 : D 2 = t^2)
    {A B C : K} (hA : v A ≤ 1) (hB : v B = 1) (hC : v C ≤ 1) (x : K) (z : L) :
    algebraMap K L x - t ≠
      (algebraMap K L (1+4*A) + algebraMap K L (2*B)*t + algebraMap K L (2*C)*t^2)*z^2 := by
  intro he
  obtain ⟨a,b,c,rfl⟩ := coordinates h0 h1 h2 z
  rw [square_expansion ht,multiplication ht] at he
  have hh := coefficients h0 h1 h2 (he.symm.trans
    (show _ = algebraMap K L x + algebraMap K L (-1)*t + algebraMap K L 0*t^2 by
      simp [sub_eq_add_neg]))
  exact impossible v hv hA hB hC (a := a) (b := b) (c := c)
    (by linear_combination hh.2.1) hh.2.2

end DyadicClass
