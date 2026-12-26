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
# Ideal and unit obstructions to triviality

Credit: @PythonProgrammer77, Codex (GPT-6), for MathOverflow 213033.
The local calculation at three adapts @justinehler's R1.H3 argument.

If t³ = 3 then all finite valuations of x − t are even. At a pole
use the square norm equation. At a zero use the complementary factor
and exclude primes above 3 by passing to the smaller field.
Consequently, when the ideal class group has no 2-torsion, a nontrivial
point forces a nonsquare unit of square relative norm on the given line
up to multiplication by a square.
-/

namespace MordellParity
open OMA.S_mo_213033 MordellSeven PureThree NumberField IsDedekindDomain WithZero
open scoped NumberField
variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable [NumberField K] [NumberField L]

/-- Local integrality is preserved above a prime. -/
theorem lift_integrality (v : HeightOneSpectrum (𝓞 L))
    (w : HeightOneSpectrum (𝓞 K)) (hw : w.asIdeal = v.asIdeal.under (𝓞 K))
    {x : K} (h : w.valuation K x ≤ 1) :
    v.valuation L (algebraMap K L x) ≤ 1 := by
  change x ∈ (w.valuation K).valuationSubring at h
  rw [← w.valuationSubringAtPrime_eq_valuationSubring] at h
  obtain ⟨a,s,hs,rfl⟩ := h
  have hs' : algebraMap (𝓞 K) (𝓞 L) s ∉ v.asIdeal := by
    rw [← Ideal.mem_under, ← hw]
    exact hs
  have hm (b : 𝓞 K) : algebraMap K L (algebraMap (𝓞 K) K b) =
      algebraMap (𝓞 L) L (algebraMap (𝓞 K) (𝓞 L) b) := by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  change v.valuation L (algebraMap K L (algebraMap (𝓞 K) K a *
    (algebraMap (𝓞 K) K s)⁻¹)) ≤ 1
  rw [map_mul, map_inv₀, hm, hm, map_mul, map_inv₀, v.valuation_of_algebraMap,
    v.valuation_of_algebraMap, v.intValuation_eq_one_iff.mpr hs', inv_one, mul_one]
  exact v.intValuation_le_one _

-- Localized form of the valuation argument from @justinehler's R1.H3.
lemma at_three (hd : ¬ (3 : ℤ) ∣ NumberField.discr K)
    (w : HeightOneSpectrum (𝓞 K)) (h : (3 : 𝓞 K) ∈ w.asIdeal) :
    w.valuation K 3 = exp (-1 : ℤ) := by
  let p : Ideal ℤ := Ideal.span {3}
  have hp : Prime (3 : ℤ) := Int.prime_three
  have hmax : p.IsMaximal :=
    (Ideal.irreducible_iff_isMaximal_span_singleton hp.ne_zero).mp hp.irreducible
  have hu := (NumberField.not_dvd_discr_iff_isUnramifiedIn K (𝓞 K) hp).mp hd
  have hm : p.map (algebraMap ℤ (𝓞 K)) = Ideal.span {3} := by simp [p, Ideal.map_span]
  have hle : p.map (algebraMap ℤ (𝓞 K)) ≤ w.asIdeal := by
    rwa [hm, Ideal.span_singleton_le_iff_mem]
  have hl : w.asIdeal.LiesOver p := by
    apply (Ideal.liesOver_iff ..).mpr
    exact hmax.eq_of_le (Ideal.IsPrime.ne_top inferInstance) (Ideal.map_le_iff_le_comap.mp hle)
  have h3 : (3 : 𝓞 K) ∉ w.asIdeal^2 := by
    intro he
    apply (Ideal.ramificationIdx'_ne_one_iff hle).mpr
      (by rwa [hm, Ideal.span_singleton_le_iff_mem])
    rw [Ideal.ramificationIdx'_eq_ramificationIdx' p _ (by rw [hm]; simp)]
    exact hu.ramificationIdx_eq_one hl
  have he : (3 : K) = algebraMap (𝓞 K) K (3 : 𝓞 K) := (map_ofNat (algebraMap (𝓞 K) K) 3).symm
  rw [he,w.valuation_of_algebraMap]
  apply eq_exp_neg_one_of_bounds
  · rw [lt_iff_not_ge]
    intro hle'
    exact h3 ((w.intValuation_le_pow_iff_mem (3 : 𝓞 K) 2).mp (by simpa using hle'))
  · simpa using (w.intValuation_le_pow_iff_mem (3 : 𝓞 K) 1).mpr (by simpa using h)

lemma above_three (hd : ¬ (3 : ℤ) ∣ NumberField.discr K)
    (v : HeightOneSpectrum (𝓞 L)) (hv : v.valuation L 3 < 1)
    {x y : K} (h : y^2 = x^3 - 3) :
    1 ≤ v.valuation L (algebraMap K L x) := by
  let P := v.asIdeal.under (𝓞 K)
  have hm : (3 : 𝓞 K) ∈ P := by
    rw [show P = v.asIdeal.under (𝓞 K) from rfl, Ideal.mem_under,
      ← v.valuation_lt_one_iff_mem (K := L)]
    simpa [map_ofNat] using hv
  have hn : P ≠ ⊥ := by
    intro he
    rw [he, Ideal.mem_bot] at hm
    exact (by norm_num : (3 : 𝓞 K) ≠ 0) hm
  let w : HeightOneSpectrum (𝓞 K) := ⟨P, inferInstance, hn⟩
  have h3 := at_three hd w hm
  have hx : 1 ≤ w.valuation K x := by
    by_contra! hlt
    have hle : w.valuation K x ≤ exp (-1 : ℤ) := by
      by_cases he : w.valuation K x = 0
      · rw [he]; exact bot_le
      rw [← exp_log he, ← exp_zero, exp_lt_exp] at hlt
      rw [← exp_log he, exp_le_exp]
      omega
    have hx3 : w.valuation K (x^3) < w.valuation K 3 := by
      rw [map_pow,h3]
      refine (pow_le_pow_left' hle 3).trans_lt ?_
      rw [← exp_nsmul,exp_lt_exp]
      norm_num
    apply no_sq_eq_exp_neg_one (w.valuation K y)
    rw [← map_pow,h,Valuation.map_sub_eq_of_lt_right _ hx3,h3]
  have hi := lift_integrality v w rfl (x := x⁻¹) (by rw [map_inv₀];exact inv_le_one_of_one_le₀ hx)
  rw [map_inv₀,map_inv₀] at hi
  have he : x ≠ 0 := by
    rintro rfl
    simp at hx
  have ne : v.valuation L (algebraMap K L x) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr ((map_ne_zero_iff _ (algebraMap K L).injective).mpr he)
  exact (inv_le_one₀ (lt_of_le_of_ne bot_le ne.symm)).mp hi

omit [NumberField L] in
/-- The cubic factor complementary to x − t is a unit at its zeros away from 3.
At a pole the exponent of x is even. -/
theorem local_square (v : Valuation L (WithZero (Multiplicative ℤ)))
    {t x y : L} (ht : t^3 = 3) (h : y^2 = x^3 - 3)
    (h3 : v 3 ≤ 1) (hx : v 3 < 1 → 1 ≤ v x) :
    IsSquare (v (x - t)) := by
  have hvt : v t ^ 3 = v 3 := by rw [← map_pow,ht]
  by_cases hp : v t < v x
  · have hne : v x ≠ 0 := ne_of_gt (bot_le.trans_lt hp)
    have he : v 3 < v (x^3) := by
      rw [← hvt,map_pow]
      exact pow_lt_pow_left₀ hp bot_le (by decide)
    have hy : v y ^ 2 = v x ^ 3 := by
      rw [← map_pow,h,v.map_sub_eq_of_lt_left he,map_pow]
    rw [v.map_sub_eq_of_lt_left hp, isSquare_iff_exists_sq]
    refine ⟨v y / v x, ?_⟩
    rw [div_pow,hy,pow_succ, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ hne)]
  have ht1 : v t ≤ 1 := by
    by_contra! he
    exact (not_lt.mpr h3) (hvt ▸ one_lt_pow₀ he (by decide : 3 ≠ 0))
  have ht' : v t = 1 := by
    by_contra hn
    have hl := ht1.lt_of_ne hn
    have hl' : v 3 < 1 := by rw [← hvt]; exact pow_lt_one₀ bot_le hl (by decide)
    exact hp (hl.trans_le (hx hl'))
  have h3' : v 3 = 1 := by rw [← hvt,ht',one_pow]
  have hx' := (le_of_not_gt hp).trans ht1
  have hd := v.map_sub_le hx' ht1
  rcases hd.eq_or_lt with he | he
  · rw [he]; exact IsSquare.one
  have hb : v (x+t+t) ≤ 1 := v.map_add_le (v.map_add_le hx' ht1) ht1
  have hprod : v ((x-t)*(x+t+t)) < 1 := by
    rw [map_mul]
    simpa using (mul_le_mul_right hb (v (x-t))).trans_lt (show v (x-t) * 1 < 1 by simpa using he)
  have ht3 : v (3*t^2) = 1 := by rw [map_mul,map_pow,h3',ht',one_pow,mul_one]
  have hc : v ((x-t)*(x+t+t)+3*t^2) = 1 :=
    (v.map_add_eq_of_lt_right (hprod.trans_eq ht3.symm)).trans ht3
  have hi : (x-t)*((x-t)*(x+t+t)+3*t^2) = y^2 := by
    rw [h];linear_combination -ht
  have hj := congrArg v hi
  rw [map_mul,hc,mul_one,map_pow] at hj
  exact (isSquare_iff_exists_sq _).mpr ⟨v y,hj⟩

theorem all_squares (hd : ¬ (3 : ℤ) ∣ NumberField.discr K)
    {t : L} (ht : t^3 = 3) {x y : K} (h : y^2 = x^3 - 3)
    (v : HeightOneSpectrum (𝓞 L)) :
    IsSquare (v.valuation L (algebraMap K L x - t)) := by
  have he : (algebraMap K L y)^2 = (algebraMap K L x)^3 - 3 := by
    simpa only [map_pow,map_sub,map_ofNat] using congrArg (algebraMap K L) h
  apply local_square _ ht he _ (fun hv => above_three hd v hv h)
  simpa only [map_ofNat] using v.valuation_le_one (K := L) (3 : 𝓞 L)

/-- Even valuations force the principal ideal to be a square ideal. -/
theorem square_ideal {a : 𝓞 L} (ha : a ≠ 0)
    (h : ∀ v : HeightOneSpectrum (𝓞 L), IsSquare (v.valuation L (a : L))) :
    IsSquare (Ideal.span {a}) := by
  let I : Ideal (𝓞 L) := Ideal.span {a}
  have hI : I ≠ ⊥ := by simpa [I, Ideal.span_singleton_eq_bot] using ha
  change IsSquare I
  rw [← Ideal.finprod_heightOneSpectrum_pow_multiplicity hI]
  apply finprod_induction IsSquare IsSquare.one (fun _ _ => IsSquare.mul)
  intro v
  have hv := h v
  change IsSquare (v.valuation L (algebraMap (𝓞 L) L a)) at hv
  rw [v.valuation_of_algebraMap, v.intValuation_eq_exp_neg_multiplicity ha,
    isSquare_iff_exists_sq] at hv
  obtain ⟨b,hb⟩ := hv
  have hn : b ≠ 0 := by
    rintro rfl
    rw [zero_pow (by decide : 2 ≠ 0)] at hb
    exact exp_ne_zero hb
  rw [← exp_log hn, ← exp_nsmul, exp_inj, nsmul_eq_mul] at hb
  change -(multiplicity v.asIdeal I : ℤ) = _ at hb
  norm_num at hb
  have he : multiplicity v.asIdeal I = multiplicity v.asIdeal I / 2 * 2 := by omega
  exact (isSquare_iff_exists_sq _).mpr ⟨v.asIdeal ^ (multiplicity v.asIdeal I / 2),
    by rw [← pow_mul, ← he]⟩

/-- With no 2-torsion in the ideal class group, a square ideal gives a unit
representative of the square class. -/
lemma unit_class (hc : ∀ (I : Ideal (𝓞 L)), (I^2).IsPrincipal → I.IsPrincipal)
    {x : L} (hx : ∀ v : HeightOneSpectrum (𝓞 L), IsSquare (v.valuation L x)) :
    ∃ (u : (𝓞 L)ˣ) (z : L), x = (u.val : L) * z^2 := by
  by_cases hn : x = 0
  · exact ⟨1,0,by simp [hn]⟩
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective (𝓞 L) x
  have nb := nonZeroDivisors.ne_zero hb
  have nb' : algebraMap (𝓞 L) L b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).mpr nb
  have hh : algebraMap (𝓞 L) L (a*b) = x * (algebraMap (𝓞 L) L b)^2 := by
    rw [map_mul,← he]
    field_simp
  have nn : a*b ≠ 0 := by
    intro e
    rw [e,map_zero] at hh
    exact mul_ne_zero hn (pow_ne_zero _ nb') hh.symm
  have hi : IsSquare (Ideal.span {a*b}) := by
    apply square_ideal nn
    intro v
    change IsSquare (v.valuation L (algebraMap (𝓞 L) L (a*b)))
    rw [hh,map_mul,map_pow]
    exact (hx v).mul (IsSquare.sq _)
  obtain ⟨I,hI⟩ := (isSquare_iff_exists_sq _).mp hi
  have hp := hc I (by rw [← hI]; infer_instance)
  obtain ⟨c,hc'⟩ := Submodule.IsPrincipal.principal I
  change I = Ideal.span {c} at hc'
  rw [hc',Ideal.span_singleton_pow] at hI
  obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hI.symm
  refine ⟨u,algebraMap (𝓞 L) L c / algebraMap (𝓞 L) L b,?_⟩
  change x = algebraMap (𝓞 L) L u.val * _
  rw [div_pow,← mul_div_assoc,eq_div_iff (pow_ne_zero _ nb'),← hh,← hu,map_mul,map_pow,mul_comm]

/-- A nonzero point gives either 2-torsion in the class group or an
exceptional unit class represented by an element x − t of square norm. -/
theorem alternatives (hd : AbsDiscrIsPowSeven K) {t : L} {B : Module.Basis (Fin 3) K L}
    (ht : t^3 = 3) (h0 : B 0 = 1) (h1 : B 1 = t) (h2 : B 2 = t^2)
    {x y : K} (h : y^2 = x^3 - 3) :
    (∃ I : Ideal (𝓞 L), (I^2).IsPrincipal ∧ ¬ I.IsPrincipal) ∨
    ∃ (u : (𝓞 L)ˣ) (z : L) (x : K), ¬ IsSquare (u.val : L) ∧
      IsSquare (Algebra.norm K (u.val : L)) ∧ algebraMap K L x - t = (u.val : L)*z^2 := by
  by_cases hc : ∀ I : Ideal (𝓞 L), (I^2).IsPrincipal → I.IsPrincipal
  · right
    obtain ⟨a,b,he,hn,hm⟩ := obstruct hd ht h0 h1 h2 h
    have h₃ : ¬ (3 : ℤ) ∣ NumberField.discr K := by
      simpa using not_dvd_discr hd (q := 3) (by decide) (by decide)
    obtain ⟨u,z,hz⟩ := unit_class hc (all_squares h₃ ht he)
    refine ⟨u,z,a,?_,?_,hz⟩
    · intro hs
      exact hn (hz.symm ▸ hs.mul (IsSquare.sq z))
    · have nz : z ≠ 0 := by
        rintro rfl
        exact hn (by simp [hz])
      let := Module.Finite.of_basis B
      have hnorm : Algebra.norm K z ≠ 0 := Algebra.norm_ne_zero_iff.mpr nz
      rw [hz,map_mul,map_pow] at hm
      rw [eq_div_iff (pow_ne_zero _ hnorm) |>.mpr hm]
      exact (IsSquare.sq b).div (IsSquare.sq _)
  · push Not at hc
    exact .inl hc

end MordellParity

/-!
# Finite representatives for square classes with even valuations

Credit: @PythonProgrammer77, Codex (GPT-6), for MathOverflow 213033.

Over an arbitrary number field, use the ideal class of a square root
of the principal ideal after clearing denominators by a square. Within
a fixed class, the remaining freedom is at most the units modulo squares.
Use Dirichlet's unit theorem for the remaining finiteness.
-/

namespace MordellFinite
open OMA.S_mo_213033 NumberField IsDedekindDomain MordellParity
open scoped NumberField nonZeroDivisors
variable {L : Type} [Field L] [NumberField L]

open NumberField.Units in
lemma units (L : Type) [Field L] [NumberField L] :
    ∃ S : Set (𝓞 L)ˣ, S.Finite ∧ ∀ u : (𝓞 L)ˣ, ∃ v ∈ S, ∃ w : (𝓞 L)ˣ, u = v*w^2 := by
  let F (a : torsion L × (Fin (NumberField.Units.rank L) → Fin 2)) :=
    a.1.val * ∏ i, (fundSystem L i) ^ (a.2 i).val
  refine ⟨Set.range F, Set.finite_range F, ?_⟩
  intro u
  obtain ⟨⟨ζ,e⟩,he,_⟩ := exist_unique_eq_mul_prod L u
  let b (i : Fin (NumberField.Units.rank L)) : Fin 2 := ⟨(e i % 2).toNat,by omega⟩
  refine ⟨F (ζ,b), ⟨_,rfl⟩, ∏ i, (fundSystem L i) ^ (e i / 2),?_⟩
  rw [he]
  change ζ.val * ∏ i, fundSystem L i ^ (e i) =
    (ζ.val * ∏ i, fundSystem L i ^ (b i).val) * _
  rw [mul_assoc,← Finset.prod_pow,← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [← zpow_natCast (fundSystem L i) (b i).val,
    ← zpow_natCast (fundSystem L i ^ (e i/2)) 2,← zpow_mul,← zpow_add]
  congr 1
  unfold b
  simp only [Nat.cast_ofNat]
  omega

/-- Two integral elements whose ideals are squares of ideals in the same class
differ by a unit and a field square. -/
lemma same_class {a b : 𝓞 L} {I J : (Ideal (𝓞 L))⁰}
    (ha : Ideal.span {a} = (I.val)^2) (hb : Ideal.span {b} = (J.val)^2)
    (hij : ClassGroup.mk0 I = ClassGroup.mk0 J) :
    ∃ (u : (𝓞 L)ˣ) (w : L), (a : L) = (b : L) * (u.val : L) * w^2 := by
  obtain ⟨p,q,hp,_,he⟩ := ClassGroup.mk0_eq_mk0_iff.mp hij
  have hh := congrArg (fun D : Ideal (𝓞 L) => D^2) he
  simp only [mul_pow, ← ha, ← hb, Ideal.span_singleton_pow,
    Ideal.span_singleton_mul_span_singleton] at hh
  obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hh.symm
  refine ⟨u,(q : L) / (p : L),?_⟩
  have h : (q : L)^2 * b * u.val = (p : L)^2 * a := by
    have he' := congrArg (algebraMap (𝓞 L) L) hu
    simp only [map_mul,map_pow] at he'
    exact he'
  have hn : (p : L) ≠ 0 :=
    (map_ne_zero_iff (algebraMap (𝓞 L) L) (IsFractionRing.injective _ _)).mpr hp
  field_simp
  linear_combination -h

lemma class_representative (g : ClassGroup (𝓞 L)) :
    ∃ z : L, ∀ a : 𝓞 L, ∀ I : (Ideal (𝓞 L))⁰, Ideal.span {a} = (I.val)^2 →
      ClassGroup.mk0 I = g → ∃ (u : (𝓞 L)ˣ) (w : L), (a : L) = z * (u.val : L) * w^2 := by
  by_cases he : ∃ b : 𝓞 L, ∃ J : (Ideal (𝓞 L))⁰,
      Ideal.span {b} = (J.val)^2 ∧ ClassGroup.mk0 J = g
  · obtain ⟨b,J,hb,rfl⟩ := he
    exact ⟨b,fun a I ha hi => same_class ha hb hi⟩
  exact ⟨1,fun a I ha hi => (he ⟨a,I,ha,hi⟩).elim⟩

/-- Even at all primes cuts out finitely many square classes over any number
field. No assumption on the class number or the signature. -/
theorem finite (L : Type) [Field L] [NumberField L] :
    ∃ S : Set L, S.Finite ∧ ∀ x : L, x ≠ 0 →
      (∀ v : HeightOneSpectrum (𝓞 L), IsSquare (v.valuation L x)) →
        ∃ r ∈ S, ∃ z : L, z ≠ 0 ∧ x = r*z^2 := by
  choose F hF using (class_representative (L := L))
  obtain ⟨U,hU,hu⟩ := units L
  refine ⟨_, (Set.finite_range F).image2 (fun r u => r * ((u : (𝓞 L)ˣ).val : L)) hU, ?_⟩
  intro x hn hx
  obtain ⟨a,b,hb,he⟩ := IsFractionRing.div_surjective (𝓞 L) x
  have nb := nonZeroDivisors.ne_zero hb
  have nb' : algebraMap (𝓞 L) L b ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 L) L)).mpr nb
  have hh : algebraMap (𝓞 L) L (a*b) = x * (algebraMap (𝓞 L) L b)^2 := by
    rw [map_mul,← he]
    field_simp
  have nn : a*b ≠ 0 := by
    intro e
    rw [e,map_zero] at hh
    exact mul_ne_zero hn (pow_ne_zero _ nb') hh.symm
  have hi : IsSquare (Ideal.span {a*b}) := by
    apply square_ideal nn
    intro v
    change IsSquare (v.valuation L (algebraMap (𝓞 L) L (a*b)))
    rw [hh,map_mul,map_pow]
    exact (hx v).mul (IsSquare.sq _)
  obtain ⟨I,hI⟩ := (isSquare_iff_exists_sq _).mp hi
  have hI' : I ≠ 0 := by
    rintro rfl
    rw [zero_pow (by decide : 2 ≠ 0),Ideal.zero_eq_bot] at hI
    exact nn (Ideal.span_singleton_eq_bot.mp hI)
  let J : (Ideal (𝓞 L))⁰ := ⟨I,mem_nonZeroDivisors_of_ne_zero hI'⟩
  let g := ClassGroup.mk0 J
  obtain ⟨u,w,hw⟩ := hF g (a*b) J hI rfl
  obtain ⟨v,hv,t,ht⟩ := hu u
  let z : L := (t.val : L) * w / (b : L)
  have hz : x = F g * (v.val : L) * z^2 := by
    rw [ht] at hw
    change algebraMap (𝓞 L) L (a*b) =
      F g * algebraMap (𝓞 L) L (v*t^2).val * w^2 at hw
    rw [hh,sq t,Units.val_mul,Units.val_mul,← sq t.val,map_mul,map_pow] at hw
    change x * (b : L)^2 = F g * ((v.val : L)*(t.val : L)^2)*w^2 at hw
    change (b : L) ≠ 0 at nb'
    unfold z
    field_simp
    linear_combination hw
  have nz : z ≠ 0 := by
    intro h0
    rw [h0,zero_pow (by decide : 2 ≠ 0),mul_zero] at hz
    exact hn hz
  exact ⟨_, ⟨_,⟨g,rfl⟩,v,hv,rfl⟩,z,nz,hz⟩

end MordellFinite

/-!
# The height parallelogram identity up to bounded error on y² = x³ − 3

Credit: @PythonProgrammer77, Codex (GPT-6), for MathOverflow 213033.

The map from ordered to unordered pairs of x-coordinates costs bounded
height. For the reverse bound, the componentwise square of the tensor
is a linear projection of its tensor with the unordered pair. We then
identify the action of the homogeneous addition/subtraction polynomials
on every pair of points, including coincident points and opposites.
This gives the approximate parallelogram law and a descent theorem
using the height estimates for addSubMap and the descent machinery
in mathlib. The only arithmetic input needed by descent is finiteness
of the point group modulo doubling.
-/

namespace MordellWeilSeven
open OMA.S_mo_213033 WeierstrassCurve Height
open WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open MvPolynomial
noncomputable section
variable {K : Type} [Field K]

section
variable {W : Affine K} [AdmissibleAbsValues K]

def naive (P : W.Point) := logHeight P.xRep

/-- Projection from ordered to unordered pairs costs bounded height. -/
theorem upper (W : Affine K) :
    ∃ C : ℝ, ∀ P Q : W.Point, logHeight (P.sym2x Q) ≤ C + (naive P + naive Q) := by
  let f : Fin 3 → MvPolynomial (Fin 2 × Fin 2) K :=
    ![X (0,0), X (0,1) + X (1,0), X (1,1)]
  have hf : ∀ i, (f i).IsHomogeneous 1 := by
    intro i
    fin_cases i
    · exact isHomogeneous_X K _
    · exact (isHomogeneous_X K _).add (isHomogeneous_X K _)
    · exact isHomogeneous_X K _
  obtain ⟨C,hC⟩ := logHeight_eval_le' hf
  refine ⟨C,?_⟩
  intro P Q
  let u := fun a : Fin 2 × Fin 2 => P.xRep a.1 * Q.xRep a.2
  have hu : (fun j => eval u (f j)) = P.sym2x Q := by
    funext i
    fin_cases i <;> simp [f,u,sym2x]
  simpa only [hu, Nat.cast_one, one_mul, naive, show logHeight u =
      logHeight P.xRep + logHeight Q.xRep from logHeight_fun_mul_eq P.xRep_ne_zero Q.xRep_ne_zero]
    using hC u

/-- The ordered pair squared is a linear projection of its tensor with the
unordered pair. This gives the reverse height estimate. -/
theorem lower (W : Affine K) :
    ∃ C : ℝ, ∀ P Q : W.Point, naive P + naive Q ≤ C + logHeight (P.sym2x Q) := by
  let f : Fin 2 × Fin 2 → MvPolynomial ((Fin 2 × Fin 2) × Fin 3) K :=
    Function.uncurry ![![X ((0,0),0), X ((0,1),1) - X ((0,0),2)],
                        ![X ((1,0),1) - X ((0,0),2), X ((1,1),2)]]
  have hf : ∀ i, (f i).IsHomogeneous 1 := by
    rintro ⟨i,j⟩
    fin_cases i <;> fin_cases j
    · exact isHomogeneous_X K _
    · exact (isHomogeneous_X K _).sub (isHomogeneous_X K _)
    · exact (isHomogeneous_X K _).sub (isHomogeneous_X K _)
    · exact isHomogeneous_X K _
  obtain ⟨C,hC⟩ := logHeight_eval_le' hf
  refine ⟨C,?_⟩
  intro P Q
  let u := fun a : Fin 2 × Fin 2 => P.xRep a.1 * Q.xRep a.2
  let v := fun a : (Fin 2 × Fin 2) × Fin 3 => u a.1 * P.sym2x Q a.2
  have hu : (fun j => eval v (f j)) = u ^ 2 := by
    funext ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> simp [f,u,v,sym2x] <;> ring
  have hn : u ≠ 0 := by
    intro he
    obtain ⟨i,hi⟩ := Function.ne_iff.mp P.xRep_ne_zero
    obtain ⟨j,hj⟩ := Function.ne_iff.mp Q.xRep_ne_zero
    exact mul_ne_zero hi hj (congrFun he (i,j))
  have hv : logHeight v = logHeight u + logHeight (P.sym2x Q) :=
    logHeight_fun_mul_eq hn (sym2x_ne_zero P Q)
  have hh : logHeight u = naive P + naive Q :=
    logHeight_fun_mul_eq P.xRep_ne_zero Q.xRep_ne_zero
  have hb := hC v
  rw [hu,logHeight_pow,hv,hh] at hb
  push_cast at hb
  linarith

end

section
def curve (K : Type) [Field K] : Affine K := ⟨0,0,0,0,-3⟩

variable [CharZero K]

instance good : (curve K).IsElliptic := by
  constructor
  apply isUnit_iff_ne_zero.mpr
  norm_num [curve, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]

omit [CharZero K] in
lemma eqn {x y : K} (h : (curve K).Nonsingular x y) : y^2 = x^3 - 3 := by
  have e := (equation_iff _ _).mp ((nonsingular_iff _ _).mp h).1
  simp [curve] at e
  linear_combination e

lemma ns {x y : K} (h : y^2 = x^3 - 3) : (curve K).Nonsingular x y := by
  rw [nonsingular_iff, equation_iff]
  simp [curve]
  grind

omit [CharZero K] in
lemma opp (x y : K) : (curve K).negY x y = -y := by simp [curve,negY]

def transform (u : Fin 3 → K) := fun i => eval u ((curve K).addSubMap i)

omit [CharZero K] in
lemma transform_eq (s t u : K) :
    transform ![s,t,u] = ![s^2+12*t*u,2*t*s-12*u^2,t^2-4*s*u] := by
  funext i
  fin_cases i <;> simp [transform,addSubMap,curve,b₂,b₄,b₆,b₈] <;> ring_nf
  simp

omit [CharZero K] in
lemma chord {x y u v : K} (h : y^2 = x^3 - 3) (g : v^2 = u^3 - 3) (hx : x ≠ u) :
    (x-u)^2*((((y-v)/(x-u))^2 - x)-u) = x*u*(x+u)-6-2*y*v := by
  have hn := sub_ne_zero.mpr hx
  field_simp
  linear_combination h + g

omit [CharZero K] in
lemma chord_pair {x y u v : K} (h : y^2 = x^3 - 3) (g : v^2 = u^3 - 3) (hx : x ≠ u)
    {A B : K} (ha : (x-u)^2*A = x*u*(x+u)-6-2*y*v)
    (hb : (x-u)^2*B = x*u*(x+u)-6-2*y*(-v)) :
    (x-u)^2*(A*B) = (x*u)^2+12*(x+u) := by
  apply mul_left_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr hx))
  calc
    _ = ((x-u)^2*A)*((x-u)^2*B) := by ring
    _ = _ := by
      rw [ha,hb]
      linear_combination -4*v^2*h - 4*(x^3-3)*g

end

section
variable [DecidableEq K] [CharZero K]

lemma tangent {x y : K} (h : (curve K).Nonsingular x y) (hy : y ≠ 0) :
    (curve K).addX x x ((curve K).slope x x y y) = x*(x^3+24)/(4*y^2) := by
  have hn : y ≠ (curve K).negY x y := by rw [opp];grind
  rw [addX, slope_of_Y_ne rfl hn,opp]
  simp [curve,sub_neg_eq_add,← two_mul]
  field_simp
  linear_combination -32*x*(eqn h)

lemma doubled {x y : K} (h : (curve K).Nonsingular x y) :
    ∃ a : K, a ≠ 0 ∧ transform ![x*x,x+x,1] =
      a • ((Point.some x y h + Point.some x y h).sym2x 0) := by
  rw [transform_eq]
  have he := eqn h
  by_cases hy : y = 0
  · have h0 : x^3 = 3 := by rw [hy] at he;linear_combination -he
    have hn : x ≠ 0 := by intro h;rw [h] at h0;norm_num at h0
    refine ⟨27*x, mul_ne_zero (by norm_num) hn, ?_⟩
    rw [add_self_of_Y_eq (by rw [opp,hy,_root_.neg_zero]),sym2x_zero_zero]
    funext i
    fin_cases i <;> simp <;> grind
  · refine ⟨4*y^2,mul_ne_zero (by norm_num) (pow_ne_zero 2 hy),?_⟩
    have hn : y ≠ (curve K).negY x y := by rw [opp];grind
    rw [add_self_of_Y_ne hn, sym2x_some_zero, tangent h hy]
    funext i
    fin_cases i <;> simp
    · field_simp
      ring
    · linear_combination -4*he
    · ring

omit [CharZero K] in
lemma distinct {x y u v : K} (h : (curve K).Nonsingular x y)
    (g : (curve K).Nonsingular u v) (hx : x ≠ u) :
    transform ![x*u,x+u,1] = (x-u)^2 •
      ((Point.some x y h + Point.some u v g).sym2x (Point.some x y h - Point.some u v g)) := by
  rw [sub_eq_add_neg (Point.some x y h),transform_eq,neg_some,add_of_X_ne hx,add_of_X_ne hx,sym2x_some_some]
  have h1 := eqn h
  have h2 := eqn g
  have h3 : (-v)^2 = u^3-3 := (neg_sq _).trans h2
  have ha := chord h1 h2 hx
  have hb := chord h1 h3 hx
  have hc := chord_pair h1 h2 hx ha hb
  funext i
  fin_cases i <;> simp only [Pi.smul_apply,smul_eq_mul,
    addX,slope_of_X_ne hx,opp] <;>
    simp [curve]
  · simpa only [mul_one,sub_neg_eq_add] using hc.symm
  · linear_combination -ha - hb
  · ring

end

section
lemma same_x {x y v : K} (h : (curve K).Nonsingular x y) (g : (curve K).Nonsingular x v) :
    Point.some x v g = Point.some x y h ∨ Point.some x v g = -Point.some x y h := by
  rcases eq_or_eq_neg_of_sq_eq_sq v y ((eqn g).trans (eqn h).symm) with he|he
  · subst v
    exact .inl rfl
  · right
    rw [neg_some]
    have hv : v = (curve K).negY x y := he.trans (opp x y).symm
    clear he
    subst v
    rfl

theorem scale [DecidableEq K] [CharZero K] (P Q : (curve K).Point) :
    ∃ a : K, a ≠ 0 ∧ transform (P.sym2x Q) = a • ((P+Q).sym2x (P-Q)) := by
  cases P with
  | zero =>
    change ∃ a : K, a ≠ 0 ∧ transform ((0 : (curve K).Point).sym2x Q) =
      a • (((0 : (curve K).Point)+Q).sym2x (0-Q))
    refine ⟨1, one_ne_zero, ?_⟩
    rw [zero_add, zero_sub, sym2x_neg_right,one_smul]
    cases Q with
    | zero => rw [← zero_def, sym2x_zero_zero,transform_eq];simp
    | some x y h =>
      rw [sym2x_zero_some,transform_eq,sym2x_some_some]
      funext i
      fin_cases i <;> simp <;> ring
  | some x y h =>
    cases Q with
    | zero =>
      refine ⟨1, one_ne_zero, ?_⟩
      rw [← zero_def,add_zero,sub_zero,one_smul,sym2x_some_zero,transform_eq,sym2x_some_some]
      funext i
      fin_cases i <;> simp <;> ring
    | some u v g =>
      rw [sym2x_some_some]
      by_cases he : x = u
      · subst u
        rcases same_x h g with hq|hq
        · rw [hq,sub_self]
          exact doubled h
        · rw [hq,add_neg_cancel,sub_neg_eq_add,sym2x_comm]
          exact doubled h
      · exact ⟨_,pow_ne_zero 2 (sub_ne_zero.mpr he),distinct h g he⟩

theorem parallelogram (K : Type) [Field K] [DecidableEq K] [CharZero K] [AdmissibleAbsValues K] :
    ∃ C : ℝ, ∀ P Q : (curve K).Point,
      |naive (P+Q) + naive (P-Q) - 2*(naive P + naive Q)| ≤ C := by
  obtain ⟨A,ha⟩ := upper (curve K)
  obtain ⟨B,hb⟩ := lower (curve K)
  obtain ⟨C,hc⟩ := (curve K).abs_logHeight_addSubMap_sub_two_mul_logHeight_le
  refine ⟨C+max (2*A+B) (2*B+A),?_⟩
  intro P Q
  obtain ⟨a,hn,he⟩ := scale P Q
  have ht : |logHeight (transform (P.sym2x Q)) - 2 * logHeight (P.sym2x Q)| ≤ C := hc _
  rw [he,logHeight_smul_eq_logHeight _ hn,abs_le] at ht
  rw [abs_le]
  constructor
  · linarith [ha (P+Q) (P-Q), hb P Q, le_max_right (2*A+B) (2*B+A)]
  · linarith [hb (P+Q) (P-Q), ha P Q, le_max_left (2*A+B) (2*B+A)]

end

section
def fiber (x : K) : Set (curve K).Point :=
  {P | ∃ (y : K) (h : (curve K).Nonsingular x y), P = Point.some x y h}

lemma fiber_finite (x : K) : (fiber x).Finite := by
  by_cases he : ∃ y : K, (curve K).Nonsingular x y
  · obtain ⟨y,h⟩ := he
    apply ((Set.finite_singleton (-Point.some x y h)).insert (Point.some x y h)).subset
    rintro P ⟨v,g,rfl⟩
    exact same_x h g
  · apply (Set.finite_empty).subset
    rintro P ⟨v,g,rfl⟩
    exact (he ⟨v,g⟩).elim

theorem northcott (K : Type) [Field K] [NumberField K] :
    Northcott (naive (W := curve K)) := by
  constructor
  intro b
  have hf : {x : K | logHeight₁ x ≤ b}.Finite := Northcott.finite_le b
  apply ((hf.biUnion (t := fiber) fun i _ => fiber_finite i).insert 0).subset
  intro P hp
  cases P with
  | zero => exact .inl rfl
  | some x y h =>
    right
    refine Set.mem_iUnion₂.mpr ⟨x,?_,y,h,rfl⟩
    change logHeight₁ x ≤ b
    rw [logHeight₁_eq_logHeight]
    exact hp

theorem descent (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (h : (nsmulAddMonoidHom (α := (curve K).Point) 2).range.FiniteIndex) :
    AddGroup.FG (curve K).Point := by
  let := northcott K
  obtain ⟨C,hC⟩ := parallelogram K
  exact AddCommGroup.fg_of_descent' (h := naive) h (fun P => logHeight_nonneg P.xRep) hC

end

end
end MordellWeilSeven

/-!
# Mordell-Weil over number fields unramified at three for y² = x³ − 3

Credit: @PythonProgrammer77 and Codex (GPT-6), for MathOverflow 213033.

The Kummer class of an affine point is x − t with t³ = 3. The class
of a chord intersection is the product of the classes of the two endpoints.
If this is a square, the point is a double, by the explicit halving formula.
The even valuations and finite ideal-class and unit calculations thus give
finite index of the subgroup of doubles. Height descent proves finite
generation, leaving the rank to determine.
-/

namespace MordellWeilSeven
open OMA.S_mo_213033 WeierstrassCurve Height
open WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open MvPolynomial
noncomputable section
variable {K : Type} [Field K]

section
variable {L : Type} [Field L] [Algebra K L] {t : L} {B : Module.Basis (Fin 3) K L}

lemma outside (h0 : B 0 = 1) (h1 : B 1 = t) (h2 : B 2 = t^2) (x : K) :
    algebraMap K L x - t ≠ 0 := by
  intro he
  have hg := PureThree.coefficients h0 h1 h2 (a:=x) (b:=0) (c:=0) (d:=0) (e:=1) (f:=0)
    (by simpa using sub_eq_zero.mp he)
  exact zero_ne_one hg.2.1

lemma no_root (ht : t^3 = 3) (h0 : B 0 = 1) (h1 : B 1 = t) (h2 : B 2 = t^2) (x : K) :
    x^3 ≠ 3 := by
  intro he
  have hx : (algebraMap K L x)^3 = 3 := by rw [← map_pow,he,map_ofNat]
  have hg := PureThree.coefficients h0 h1 h2 (a:=x^2) (b:=x) (c:=1) (d:=0) (e:=0) (f:=0)
    (by
      simp
      apply mul_left_cancel₀ (outside h0 h1 h2 x)
      linear_combination hx - ht)
  exact one_ne_zero hg.2.2

variable [DecidableEq K] [CharZero K]

lemma double_value {x y u v : K} (h : (curve K).Nonsingular x y)
    (hv : v^2 = u^3 - 3) (hn : v ≠ 0)
    (he : u*(u^3+24) = 4*x*(u^3-3)) :
    ∃ P : (curve K).Point, 2 • P = Point.some x y h := by
  have g := ns hv
  have hz : v ≠ (curve K).negY u v := by rw [opp];grind
  have hu : (curve K).addX u u ((curve K).slope u u v v) = x := by
    rw [tangent g hn,div_eq_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hn))]
    rw [he,hv]
    ring
  have hh : Point.some x y h = (Point.some u v g + Point.some u v g) ∨
      Point.some x y h = -(Point.some u v g + Point.some u v g) := by
    rw [add_self_of_Y_ne hz]
    generalize_proofs h₁ h₂ h₃
    generalize (curve K).addX u u ((curve K).slope u u v v) = w at *
    subst w
    exact same_x _ _
  rcases hh with hh|hh
  · exact ⟨Point.some u v g,by rw [two_smul,hh]⟩
  · exact ⟨-Point.some u v g,by rw [two_smul,hh,neg_add]⟩

theorem square_double (ht : t^3 = 3) (h0 : B 0 = 1) (h1 : B 1 = t) (h2 : B 2 = t^2)
    {x y : K} (h : (curve K).Nonsingular x y) (hs : IsSquare (algebraMap K L x - t)) :
    ∃ P : (curve K).Point, 2 • P = Point.some x y h := by
  obtain ⟨a,b,c,ha,hb,hc⟩ := (PureThree.square_iff ht h0 h1 h2 x).mp hs
  obtain ⟨u,v,hv,he⟩ := MordellSeven.halve ha hb hc
  apply double_value h hv _ he
  intro hf
  apply no_root ht h0 h1 h2 u
  rw [hf] at hv
  linear_combination -hv

end

section
lemma line_square {x y u v s t : K} (h : y^2 = x^3-3) (g : v^2 = u^3-3)
    (ht : t^3 = 3) (hx : x ≠ u) (hs : s*(x-u) = y-v) :
    IsSquare ((x-t)*(u-t)*(s^2-x-u-t)) := by
  have hg : s*(y+v) = x^2+x*u+u^2 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hx)
    linear_combination (y+v)*hs + h - g
  refine (isSquare_iff_exists_sq _).mpr ⟨y+s*(t-x),?_⟩
  linear_combination (x-t)*hg - (x-t)*s*hs - h - ht

variable [DecidableEq K] {L : Type} [Field L] [Algebra K L]

lemma product {x y u v : K} (h : (curve K).Nonsingular x y)
    (g : (curve K).Nonsingular u v) (hx : x ≠ u) {t : L} (ht : t^3 = 3) :
    IsSquare ((algebraMap K L x-t)*(algebraMap K L u-t)*
      (algebraMap K L ((curve K).addX x u ((curve K).slope x u y v))-t)) := by
  rw [addX, slope_of_X_ne hx]
  simp only [curve,zero_mul,add_zero,sub_zero,map_sub,map_pow]
  refine line_square (y := algebraMap K L y) (v := algebraMap K L v) ?_ ?_ ht
    ((algebraMap K L).injective.ne hx) ?_
  · simpa only [map_pow,map_sub,map_ofNat] using congrArg (algebraMap K L) (eqn h)
  · simpa only [map_pow,map_sub,map_ofNat] using congrArg (algebraMap K L) (eqn g)
  · rw [← map_sub, ← map_sub, ← map_mul, div_mul_cancel₀ _ (sub_ne_zero.mpr hx)]

lemma transfer {a b c r z w : L} (hn : a ≠ 0) (hm : b ≠ 0) (ha : a = r*z^2)
    (hb : b = r*w^2) (hs : IsSquare (a*b*c)) : IsSquare c := by
  have ho : IsSquare (a*b) :=
    (isSquare_iff_exists_sq _).mpr ⟨r*z*w,by rw [ha,hb];ring⟩
  have he := hs.div ho
  rwa [mul_comm (a*b), mul_div_cancel_right₀ _ (mul_ne_zero hn hm)] at he

end

section
variable [DecidableEq K] {L : Type} [Field L] [Algebra K L] {t : L}
    {B : Module.Basis (Fin 3) K L}

abbrev halves (K : Type) [Field K] [DecidableEq K] :=
  (nsmulAddMonoidHom (α := (curve K).Point) 2).range

lemma coset [CharZero K] (ht : t^3 = 3) (h0 : B 0 = 1) (h1 : B 1 = t) (h2 : B 2 = t^2)
    {x y u v : K} (h : (curve K).Nonsingular x y) (g : (curve K).Nonsingular u v)
    {r z w : L} (ha : algebraMap K L x - t = r*z^2) (hb : algebraMap K L u - t = r*w^2) :
    (Point.some x y h : (curve K).Point ⧸ halves K) = (Point.some u v g : (curve K).Point ⧸ halves K) := by
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  by_cases hx : x = u
  · subst u
    rcases same_x h g with he|he
    · rw [he, sub_self]
      exact AddSubgroup.zero_mem _
    · rw [he,sub_neg_eq_add,← two_nsmul]
      exact ⟨Point.some x y h,rfl⟩
  · rw [sub_eq_add_neg, neg_some,add_of_X_ne hx]
    apply square_double ht h0 h1 h2
    exact transfer (outside h0 h1 h2 _) (outside h0 h1 h2 _) ha hb
      (product h ((nonsingular_neg _ _).mpr g) hx ht)

def classes (K : Type) [Field K] [DecidableEq K] {L : Type} [Field L] [Algebra K L]
    (t r : L) : Set ((curve K).Point ⧸ halves K) :=
  {P | ∃ (x y : K) (h : (curve K).Nonsingular x y) (z : L),
    algebraMap K L x - t = r*z^2 ∧ P = (Point.some x y h : (curve K).Point ⧸ halves K)}

theorem class_unique [CharZero K]
    (ht : t^3 = 3) (h0 : B 0 = 1) (h1 : B 1 = t) (h2 : B 2 = t^2) (r : L) :
    (classes K t r).Subsingleton := by
  rintro P ⟨x,y,h,z,ha,rfl⟩ Q ⟨u,v,g,w,hb,rfl⟩
  exact coset ht h0 h1 h2 h g ha hb

theorem weak (K : Type) [Field K] [DecidableEq K] [NumberField K]
    (hd : ¬ (3 : ℤ) ∣ NumberField.discr K) : (halves K).FiniteIndex := by
  obtain ⟨L,_,_,_,t,B,ht,h0,h1,h2⟩ := PureThree.cubic K hd
  obtain ⟨S,hS,hu⟩ := MordellFinite.finite L
  suffices Finite ((curve K).Point ⧸ halves K) from AddSubgroup.finiteIndex_of_finite_quotient
  rw [← Set.finite_univ_iff]
  apply ((hS.biUnion (t := classes K t) fun r _ =>
    (class_unique ht h0 h1 h2 r).finite).insert 0).subset
  intro P _
  obtain ⟨P,rfl⟩ := QuotientAddGroup.mk_surjective P
  cases P with
  | zero => exact .inl rfl
  | some x y h =>
    obtain ⟨r,hr,z,_,hz⟩ := hu _ (outside h0 h1 h2 x) (MordellParity.all_squares hd ht (eqn h))
    exact .inr (Set.mem_iUnion₂.mpr ⟨r,hr,x,y,h,z,hz,rfl⟩)

/-- Finite generation over every number field unramified above three. -/
theorem mordell_weil (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (hd : ¬ (3 : ℤ) ∣ NumberField.discr K) : AddGroup.FG (curve K).Point :=
  descent K (weak K hd)

theorem allowed (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (hd : AbsDiscrIsPowSeven K) : AddGroup.FG (curve K).Point :=
  mordell_weil K (by simpa using MordellSeven.not_dvd_discr hd (q := 3) (by decide) (by decide))

end

end
end MordellWeilSeven

/-!
# Mordell-Weil rank changes by a multiple of six in Galois 7-extensions

Credit: @PythonProgrammer77 and Codex (GPT-6), for MathOverflow 213033.

First, over fields unramified at 2 and 3, strict growth under doubling
gives torsion-freeness. We count the fixed classes of a finite 7-group
acting on a free abelian group modulo three. The trace lifts all fixed
classes, since the group has order one modulo three. Reduction of the
fixed subgroup injects by torsion-freeness. Counting orbits implies
congruence of the two ranks modulo six, the order of 3 modulo 7.

The fixed points over a finite Galois extension are exactly the points
over the base field. Any new point gives a strict increase of rank, hence
an increase by at least six in a Galois 7-extension.
-/

namespace MordellWeilSeven
open OMA.S_mo_213033 WeierstrassCurve Height
open WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open MvPolynomial
noncomputable section
variable {K : Type} [Field K]

section
open WithZero MordellSeven

def measure (v : Valuation K (WithZero (Multiplicative ℤ))) : (curve K).Point → ℕ
  | .zero => 0
  | .some x _ _ => (log (v x)).natAbs

variable [NumberField K] [DecidableEq K]

lemma increase (hd : ¬ (3 : ℤ) ∣ NumberField.discr K)
    (v : Valuation K (WithZero (Multiplicative ℤ))) (h2 : v 2 = exp (-1 : ℤ)) (h3 : v 3 = 1)
    (P : (curve K).Point) (hn : P ≠ 0) :
    P + P ≠ 0 ∧ measure v P < measure v (P + P) := by
  obtain ⟨L,_,_,_,t,B,ht,h0,h1,hb⟩ := PureThree.cubic K hd
  have hx {x y : K} (h : (curve K).Nonsingular x y) : x ≠ 0 := by
    intro he
    apply no_neg_three hd y
    simpa [he] using eqn h
  cases P with
  | zero => exact (hn rfl).elim
  | some x y h =>
    have hy : y ≠ 0 := by
      intro he
      have hg := eqn h
      rw [he] at hg
      apply no_root ht h0 h1 hb x
      linear_combination -hg
    have hv : y ≠ (curve K).negY x y := by rw [opp];grind
    rw [add_self_of_Y_ne hv]
    refine ⟨some_ne_zero _,grow v h2 h3 (hx (nonsingular_add h h (fun he => hv he.2))) (hx h) ?_⟩
    rw [tangent h hy, ← eqn h]
    field_simp

lemma regular_of_increase {G : Type} [AddCommGroup G] (m : G → ℕ)
    (h : ∀ x : G, x ≠ 0 → x+x ≠ 0 ∧ m x < m (x+x)) : IsAddTorsionFree G := by
  have free {n : ℕ} (hn : n ≠ 0) (P : G) (hk : n • P = 0) : P = 0 := by
    by_contra hp
    have grow' (i : ℕ) : 2^i • P ≠ 0 ∧ i ≤ m ((2^i : ℕ) • P) := by
      induction i with
      | zero => simpa using hp
      | succ i ih =>
        rw [pow_succ',mul_smul,two_nsmul]
        have ht := h _ ih.1
        exact ⟨ht.1,ih.2.trans_lt ht.2⟩
    obtain ⟨j,hj,hm⟩ := Finset.exists_max_image (Finset.range n) (fun i => m (i • P))
      (Finset.nonempty_range_iff.mpr hn)
    let d := m (j • P)+1
    have he : (2^d : ℕ) • P = (2^d % n) • P := by
      nth_rw 1 [← Nat.mod_add_div (2^d) n]
      rw [add_smul,mul_comm n, mul_smul,hk,smul_zero,add_zero]
    have ha := (grow' d).2
    rw [he] at ha
    have hb := hm _ (Finset.mem_range.mpr (Nat.mod_lt (2^d) (Nat.pos_of_ne_zero hn)))
    exact Nat.not_succ_le_self _ (ha.trans hb)
  constructor
  intro n hn P Q he
  exact sub_eq_zero.mp (free hn (P-Q) (by rw [smul_sub,show n • P = n • Q from he,sub_self]))

theorem torsion_free (h₂ : ¬ (2 : ℤ) ∣ NumberField.discr K)
    (h₃ : ¬ (3 : ℤ) ∣ NumberField.discr K) : IsAddTorsionFree (curve K).Point := by
  obtain ⟨v,hv,_,hv'⟩ := exists_valuation K 2 (by decide) (by simpa using h₂)
  exact regular_of_increase (measure v)
    (increase h₃ v (by simpa using hv) (by simpa using hv' 3 (by decide)))

end

section
variable {G A : Type} [Group G] [AddCommGroup A]

abbrev modGroup (A : Type) [AddCommGroup A] (n : ℕ) :=
  A ⧸ (nsmulAddMonoidHom (α := A) n).range

def induce (n : ℕ) (f : A →+ A) : modGroup A n →+ modGroup A n :=
  QuotientAddGroup.map _ _ f (by
    rintro x ⟨y,rfl⟩
    exact ⟨f y,(map_nsmul f n y).symm⟩)

@[instance_reducible] def modAction (n : ℕ) (f : G → A →+ A) (h1 : ∀ a, f 1 a = a)
    (hm : ∀ g h a, f (g*h) a = f g (f h a)) : MulAction G (modGroup A n) where
  smul g := induce n (f g)
  one_smul x := by
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective x
    change (↑(f 1 x) : modGroup A n) = ↑x
    rw [h1]
  mul_smul g h x := by
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective x
    change (↑(f (g*h) x) : modGroup A n) = ↑(f g (f h x))
    rw [hm]

lemma mod_exponent (n : ℕ) (x : modGroup A n) : n • x = 0 := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective x
  change n • QuotientAddGroup.mk' _ x = 0
  rw [← map_nsmul,QuotientAddGroup.mk'_apply,QuotientAddGroup.eq_zero_iff]
  exact ⟨x,rfl⟩

lemma trace_fixed [Fintype G] (f : G → A →+ A)
    (hm : ∀ g h a, f (g*h) a = f g (f h a)) (x : A) (g : G) :
    f g (∑ h, f h x) = ∑ h, f h x := by
  rw [map_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h => (hm g h x).symm

lemma fixed_class [Fintype G] (f : G → A →+ A)
    (hm : ∀ g h a, f (g*h) a = f g (f h a)) (n : ℕ) (hc : Fintype.card G % n = 1)
    (x : modGroup A n) (hx : ∀ g, induce n (f g) x = x) :
    ∃ y : A, (∀ g, f g y = y) ∧ (y : modGroup A n) = x := by
  obtain ⟨a,rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨∑ h, f h a,trace_fixed f hm a,?_⟩
  let q : A →+ modGroup A n := QuotientAddGroup.mk' _
  change q (∑ h, f h a) = q a
  have he (g : G) : q (f g a) = q a := hx g
  simp only [map_sum,he,Finset.sum_const,Finset.card_univ]
  nth_rw 1 [← Nat.mod_add_div (Fintype.card G) n]
  rw [hc,add_smul,one_smul,mul_comm n,mul_smul,mod_exponent,smul_zero,add_zero]

end

section
variable {G A B : Type} [Group G] [AddCommGroup A] [AddCommGroup B]

def reduceMap (i : B →+ A) (n : ℕ) : modGroup B n →+ modGroup A n :=
  QuotientAddGroup.map _ _ i (by
    rintro x ⟨y,rfl⟩
    exact ⟨i y,(map_nsmul i n y).symm⟩)

omit [Group G] in
lemma reduce_injective [IsAddTorsionFree A] (i : B →+ A) (hi : Function.Injective i)
    (f : G → A →+ A) (hf : ∀ a, (∀ g, f g a = a) ↔ ∃ b, i b = a)
    (n : ℕ) (hn : n ≠ 0) : Function.Injective (reduceMap i n) := by
  intro x y
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective y
  change (↑(i x) : modGroup A n) = ↑(i y) → _
  intro he
  obtain ⟨a,ha⟩ := QuotientAddGroup.eq_iff_sub_mem.mp he
  change n • a = i x - i y at ha
  rw [← map_sub] at ha
  have hg := (hf _).mpr ⟨x-y,ha.symm⟩
  have hu : ∀ g, f g a = a := by
    intro g
    apply IsAddTorsionFree.nsmul_right_injective hn
    exact (map_nsmul (f g) n a).symm.trans (hg g)
  obtain ⟨b,rfl⟩ := (hf _).mp hu
  exact QuotientAddGroup.eq_iff_sub_mem.mpr ⟨b,hi ((map_nsmul i n b).trans ha)⟩

lemma card_mod (A : Type) [AddCommGroup A] [IsAddTorsionFree A] [Module.Finite ℤ A] (n : ℕ) :
    Nat.card (modGroup A n) = n ^ Module.finrank ℤ A := by
  rw [← AddSubgroup.index_range_nsmul A n,AddSubgroup.index_eq_card]

lemma rank_congruence [Finite G] [IsAddTorsionFree A] [IsAddTorsionFree B]
    [Module.Finite ℤ A] [Module.Finite ℤ B]
    (i : B →+ A) (hi : Function.Injective i)
    (f : G → A →+ A) (h1 : ∀ a, f 1 a = a) (hm : ∀ g h a, f (g*h) a = f g (f h a))
    (hf : ∀ a, (∀ g, f g a = a) ↔ ∃ b, i b = a) {p : ℕ} [Fact p.Prime] (hp : IsPGroup p G)
    (n : ℕ) (hn : n ≠ 0) (hc : Nat.card G % n = 1) :
    n ^ Module.finrank ℤ A ≡ n ^ Module.finrank ℤ B [MOD p] := by
  let := Fintype.ofFinite G
  rw [Nat.card_eq_fintype_card] at hc
  let := modAction n f h1 hm
  let F := MulAction.fixedPoints G (modGroup A n)
  have ht (x : modGroup B n) : reduceMap i n x ∈ F := by
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective x
    apply MulAction.mem_fixedPoints.mpr
    intro g
    change (↑(f g (i x)) : modGroup A n) = ↑(i x)
    rw [(hf _).mpr ⟨x,rfl⟩ g]
  let j : modGroup B n → F := fun x => ⟨_,ht x⟩
  have hj : Function.Bijective j := by
    constructor
    · exact fun _ _ he => reduce_injective i hi f hf n hn (congrArg Subtype.val he)
    · rintro ⟨x,hx⟩
      obtain ⟨a,ha,he⟩ := fixed_class f hm n hc x (MulAction.mem_fixedPoints.mp hx)
      obtain ⟨b,rfl⟩ := (hf _).mp ha
      exact ⟨↑b,Subtype.ext he⟩
  have hs : Finite (modGroup A n) := Nat.finite_of_card_ne_zero
    ((card_mod A n).symm ▸ pow_ne_zero _ hn)
  rw [← card_mod A n,← card_mod B n,Nat.card_congr (Equiv.ofBijective j hj)]
  exact hp.card_modEq_card_fixedPoints _

end

section
lemma exponent_six {r s : ℕ} (he : 3 ^ r ≡ 3 ^ s [MOD 7]) : r ≡ s [MOD 6] := by
  have h : orderOf (3 : ZMod 7) = 6 := by
    rw [orderOf_eq_iff (by decide)]
    refine ⟨by decide,?_⟩
    intro m hm hm'
    interval_cases m <;> decide
  have ho : IsOfFinOrder (3 : ZMod 7) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨6,by decide,by decide⟩
  rw [← h,← ho.pow_eq_pow_iff_modEq]
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr he

theorem six {G A B : Type} [Group G] [AddCommGroup A] [AddCommGroup B]
    [Finite G] [IsAddTorsionFree A] [IsAddTorsionFree B]
    [Module.Finite ℤ A] [Module.Finite ℤ B]
    (i : B →+ A) (hi : Function.Injective i)
    (f : G → A →+ A) (h1 : ∀ a, f 1 a = a) (hm : ∀ g h a, f (g*h) a = f g (f h a))
    (hf : ∀ a, (∀ g, f g a = a) ↔ ∃ b, i b = a) (hp : IsPGroup 7 G) :
    Module.finrank ℤ A ≡ Module.finrank ℤ B [MOD 6] := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  apply exponent_six
  apply rank_congruence i hi f h1 hm hf hp 3 (by decide)
  obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp hp
  rw [hk]
  have he : 7 ≡ 1 [MOD 3] := by decide
  have hh := he.pow k
  rw [one_pow] at hh
  exact hh

variable [NumberField K] [DecidableEq K]

abbrev base (K : Type) [Field K] [NumberField K] : Affine K := (curve ℚ).baseChange K

lemma base_eq (K : Type) [Field K] [NumberField K] : base K = curve K := by
  simp [base,curve,WeierstrassCurve.baseChange,WeierstrassCurve.map]

theorem structure_group (hd : AbsDiscrIsPowSeven K) :
    IsAddTorsionFree (base K).Point ∧ Module.Finite ℤ (base K).Point := by
  rw [base_eq]
  exact ⟨torsion_free
    (by simpa using MordellSeven.not_dvd_discr hd (q := 2) (by decide) (by decide))
    (by simpa using MordellSeven.not_dvd_discr hd (q := 3) (by decide) (by decide)),
    Module.Finite.iff_addGroup_fg.mpr (allowed K hd)⟩

end

section
variable {L : Type} [Field L] [NumberField K] [NumberField L]
    [DecidableEq K] [DecidableEq L] [Algebra K L] [IsGalois K L]

def includePoint (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L]
    [DecidableEq K] [DecidableEq L] [Algebra K L] : (base K).Point →+ (base L).Point :=
  Point.map (W' := curve ℚ) (Algebra.ofId K L)

def act (g : L ≃ₐ[K] L) : (base L).Point →+ (base L).Point :=
  Point.map (W' := curve ℚ) g.toAlgHom

theorem fixed_point (P : (base L).Point) :
    (∀ g : L ≃ₐ[K] L, act g P = P) ↔ ∃ Q, includePoint K L Q = P := by
  constructor
  · intro hp
    cases P with
    | zero => exact ⟨0,rfl⟩
    | some x y h =>
      have hv (g : L ≃ₐ[K] L) : g x = x ∧ g y = y := Point.some.inj (hp g)
      obtain ⟨u,rfl⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) x).mpr (fun g => (hv g).1)
      obtain ⟨v,rfl⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) y).mpr (fun g => (hv g).2)
      exact ⟨Point.some u v (((curve ℚ).baseChange_nonsingular (Algebra.ofId K L).injective u v).mp h),rfl⟩
  · rintro ⟨Q,rfl⟩ g
    unfold includePoint act
    rw [Point.map_map]
    have hg : g.toAlgHom.comp (Algebra.ofId K L) = Algebra.ofId K L := by ext
    rw [hg]

def rank (K : Type) [Field K] [NumberField K] [DecidableEq K] :=
  Module.finrank ℤ (base K).Point

theorem change_rank (hk : AbsDiscrIsPowSeven K) (hl : AbsDiscrIsPowSeven L)
    (hg : IsPGroup 7 (L ≃ₐ[K] L)) : rank L ≡ rank K [MOD 6] := by
  obtain ⟨_,_⟩ := structure_group hk
  obtain ⟨_,_⟩ := structure_group hl
  apply six (includePoint K L) (Point.map_injective _) (act (K := K)) _ _ (fixed_point (K := K)) hg
  · intro P
    cases P <;> rfl
  · intro g h P
    cases P <;> rfl

end

section
lemma strict_rank {A B : Type} [AddCommGroup A] [AddCommGroup B]
    [IsAddTorsionFree A] [IsAddTorsionFree B] [Module.Finite ℤ A] [Module.Finite ℤ B]
    (i : B →+ A) (hi : Function.Injective i) (g : A →+ A) (hf : ∀ b, g (i b) = i b)
    (P : A) (hp : g P ≠ P) : Module.finrank ℤ B < Module.finrank ℤ A := by
  let f : B × ℤ →+ A := AddMonoidHom.mk' (fun x => i x.1 + x.2 • P) (by
    rintro ⟨a,b⟩ ⟨c,d⟩
    simp [add_smul]
    abel)
  have hinj : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ he
    change i a + b • P = i c + d • P at he
    have hg := congrArg g he
    rw [map_add,map_add,hf,hf,map_zsmul,map_zsmul] at hg
    have ht : b = d := by
      apply smul_left_injective ℤ (sub_ne_zero.mpr hp)
      simp only [smul_sub]

      rw [← add_sub_add_left_eq_sub _ _ (i a),hg,he,add_sub_add_left_eq_sub]
    subst d
    have hs : a = c := hi (add_right_cancel he)
    rw [hs]
  have hl := LinearMap.finrank_le_finrank_of_injective (f := f.toIntLinearMap) hinj
  rw [Module.finrank_prod,Module.finrank_self] at hl
  exact hl

variable {L : Type} [Field L] [NumberField K] [NumberField L]
    [DecidableEq K] [DecidableEq L] [Algebra K L] [IsGalois K L]

theorem jump (hk : AbsDiscrIsPowSeven K) (hl : AbsDiscrIsPowSeven L)
    (hg : IsPGroup 7 (L ≃ₐ[K] L)) {P : (base L).Point}
    (hp : ¬ ∃ Q, includePoint K L Q = P) : rank K + 6 ≤ rank L := by
  have hc := change_rank hk hl hg
  rw [← fixed_point P] at hp
  push Not at hp
  obtain ⟨g,hm⟩ := hp
  obtain ⟨_,_⟩ := structure_group hk
  obtain ⟨_,_⟩ := structure_group hl
  have hs : rank K < rank L := strict_rank (includePoint K L) (Point.map_injective _) (act g)
    (fun b => (fixed_point _).mpr ⟨b,rfl⟩ g) P hm
  unfold Nat.ModEq at hc
  omega

theorem card_halves (hl : AbsDiscrIsPowSeven L) :
    Nat.card ((curve L).Point ⧸ halves L) = 2 ^ rank L := by
  obtain ⟨ht,hf⟩ := structure_group hl
  unfold rank
  rw [base_eq] at ht hf ⊢
  exact card_mod (curve L).Point 2

end

end
end MordellWeilSeven
