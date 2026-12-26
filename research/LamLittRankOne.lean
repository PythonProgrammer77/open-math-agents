import Mathlib

/-!
# Algebraicity of rank-one integral convolution recurrences

For a finite integer matrix A of rank at most one, every integral solution
of the recurrence in the proposed Lam–Litt reduction
https://github.com/lefttosolve2/open-math-agents/pull/371823
has algebraic coordinate generating functions. See RankOne.algebraic_recurrence.

The logarithmic derivatives are integer multiples of one power series M.
The exponents admitting normalized units with finite prime support form a
subgroup of the integers. A generator gives a single unit t, with every
coordinate a Laurent monomial in t. Its derivative is then rational in t.
Zero initial velocity forces the constant solution. Otherwise arithmetic
integration applied to the compositional inverse of t - 1 gives algebraicity.

The rational primitive and reversion arguments are from
https://github.com/lefttosolve2/open-math-agents/pull/371921 .
This file is self-contained over Mathlib on Lean 4.33.1.
Credit: @PythonProgrammer77 (Codex, GPT-6)
-/

namespace ArithmeticIntegration

section
open PowerSeries


lemma fg_one_generator (r : ℚ) : (Algebra.adjoin ℤ ({r} : Set ℚ)).FG :=
  Subalgebra.fg_def.mpr ⟨_, Set.finite_singleton r, rfl⟩

lemma fg_add {f g : PowerSeries ℚ}
    (hf : ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ n, coeff n f ∈ A)
    (hg : ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ n, coeff n g ∈ A) :
    ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ n, coeff n (f + g) ∈ A := by
  obtain ⟨A,hA,fa⟩ := hf
  obtain ⟨B,hB,gb⟩ := hg
  refine ⟨A ⊔ B, hA.sup hB, fun n => ?_⟩
  rw [map_add]
  exact (A ⊔ B).add_mem ((le_sup_left : A ≤ A ⊔ B) (fa n))
    ((le_sup_right : B ≤ A ⊔ B) (gb n))

lemma fg_mul {f g : PowerSeries ℚ}
    (hf : ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ n, coeff n f ∈ A)
    (hg : ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ n, coeff n g ∈ A) :
    ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ n, coeff n (f * g) ∈ A := by
  obtain ⟨A,hA,fa⟩ := hf
  obtain ⟨B,hB,gb⟩ := hg
  refine ⟨A ⊔ B, hA.sup hB, fun n => ?_⟩
  rw [coeff_mul]
  exact (A ⊔ B).sum_mem fun p _ => (A ⊔ B).mul_mem
    ((le_sup_left : A ≤ A ⊔ B) (fa p.1)) ((le_sup_right : B ≤ A ⊔ B) (gb p.2))

lemma fg_const (r : ℚ) :
    ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ n, coeff n (algebraMap ℚ (PowerSeries ℚ) r) ∈ A := by
  refine ⟨_, fg_one_generator r, fun n => ?_⟩
  rw [PowerSeries.algebraMap_apply, Algebra.algebraMap_self_apply, coeff_C]
  split
  · exact Algebra.subset_adjoin (Set.mem_singleton _)
  · exact zero_mem _

lemma good_algebra : ∃ S : Subalgebra ℚ (PowerSeries ℚ), ∀ f : PowerSeries ℚ,
    f ∈ S ↔ ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ n, coeff n f ∈ A := by
  let S : Subalgebra ℚ (PowerSeries ℚ) := {
    carrier := {f | ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ n, coeff n f ∈ A}
    mul_mem' := fun hf hg => fg_mul hf hg
    add_mem' := fun hf hg => fg_add hf hg
    zero_mem' := by simpa only [Set.mem_ofPred_eq, map_zero] using fg_const 0
    one_mem' := by simpa only [Set.mem_ofPred_eq, map_one] using fg_const 1
    algebraMap_mem' := fg_const }
  exact ⟨S,fun f => Iff.rfl⟩

lemma fg_inv {f : PowerSeries ℚ}
    (hf : ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ n, coeff n f ∈ A) :
    ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ n, coeff n f⁻¹ ∈ A := by
  obtain ⟨A,hA,ha⟩ := hf
  let B := Algebra.adjoin ℤ ({(constantCoeff f)⁻¹} : Set ℚ)
  have h : (constantCoeff f)⁻¹ ∈ A ⊔ B :=
    (le_sup_right : B ≤ A ⊔ B) (Algebra.subset_adjoin (Set.mem_singleton _))
  refine ⟨A ⊔ B,hA.sup (fg_one_generator _),fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [coeff_inv]
    split
    · exact h
    · apply (A ⊔ B).mul_mem ((A ⊔ B).neg_mem h)
      apply (A ⊔ B).sum_mem
      intro x _
      split
      · exact (A ⊔ B).mul_mem ((le_sup_left : A ≤ A ⊔ B) (ha x.1)) (ih x.2 ‹_›)
      · exact zero_mem _

end

section
open Polynomial
lemma missing_inverse {K : Type} [Field K] [CharZero K] (A : Subalgebra ℤ K)
    (hA : A.FG) (h : ∀ n : ℕ, ((n : K) + 1)⁻¹ ∈ A) : False := by
  let φ := (Rat.castHom K).toIntAlgHom
  have hmem (q : ℚ) : φ q ∈ A := by
    change (q : K) ∈ A
    rw [Rat.cast_def, div_eq_mul_inv]
    apply A.mul_mem (A.intCast_mem _)
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero q.den_ne_zero
    rw [hn,Nat.cast_succ]
    exact h n
  have : IsJacobsonRing ℤ := by
    apply isJacobsonRing_iff_prime_eq.mpr
    intro P hp
    by_cases he : P = ⊥
    · subst P
      refine eq_bot_iff.mpr fun x hx => Ideal.mem_bot.mpr ?_
      have ht := Int.isUnit_iff.mp (Ideal.mem_jacobson_bot.mp hx 3)
      omega
    · have := hp.isMaximal he
      exact Ideal.jacobson_eq_self_of_isMaximal
  have := A.fg_iff_finiteType.mp hA
  have := finite_of_algHom_finiteType_of_isJacobsonRing (φ.codRestrict A hmem)
  exact Int.not_isField (isField_of_isIntegral_of_isField
    (FaithfulSMul.algebraMap_injective ℤ ℚ) (Field.toIsField ℚ))

lemma at_zero {K : Type} [Field K] [CharZero K] {B : ℚ[X]} {z : K}
    (hz : aeval z B = 0) (n : ℕ) (A : ℚ[X]) :
    aeval z (derivative^[n] (A * B^n)) =
      (n.factorial : K) * aeval z A * aeval z (derivative B) ^ n := by
  induction n generalizing A with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply,derivative_mul,derivative_pow,Nat.succ_sub_one]
    rw [show derivative A * B ^ (n+1) + A * (C (↑(n+1) : ℚ) * B ^ n * derivative B) =
       (derivative A * B + A * C (↑(n+1) : ℚ) * derivative B) * B ^ n by ring, ih]
    simp only [map_add,map_mul,hz,mul_zero,zero_add, map_natCast, Nat.factorial_succ,
      Nat.cast_mul,pow_succ]
    ring

open PowerSeries in
lemma mul_coeff {T : Subalgebra ℤ ℚ} {s t : PowerSeries ℚ}
    (hs : ∀ n, coeff n s ∈ T) (ht : ∀ n, coeff n t ∈ T) (n : ℕ) :
    coeff n (s * t) ∈ T := by
  rw [PowerSeries.coeff_mul]
  exact T.sum_mem fun i _ => T.mul_mem (hs _) (ht _)

open PowerSeries in
lemma divided {T : Subalgebra ℤ ℚ} {s : PowerSeries ℚ}
    (hs : ∀ n, coeff n s ∈ T) (n k : ℕ) :
    coeff k ((PowerSeries.derivative ℚ)^[n] s) / (n.factorial : ℚ) ∈ T := by
  rw [PowerSeries.coeff_iterate_derivative]
  obtain ⟨j,e⟩ := Nat.factorial_dvd_ascFactorial (k+1) n
  rw [e,Nat.cast_mul,mul_assoc,mul_div_cancel_left₀ _ (by positivity)]
  exact T.mul_mem (T.natCast_mem _) (hs _)
end

section
open Polynomial

lemma divided_poly (P Q : ℚ[X]) (s : PowerSeries ℚ) (T : Subalgebra ℤ ℚ)
    (hs : ∀ k, PowerSeries.coeff k s ∈ T)
    (hq : ∀ k, Q.coeff k ∈ T)
    (he : PowerSeries.derivative ℚ s * Q = P) (n k : ℕ) :
    (derivative^[n] (P * Q^n)).coeff k / ((n+1).factorial : ℚ) ∈ T := by
  let D := PowerSeries.derivative ℚ
  let q := (Q : PowerSeries ℚ)
  have hq' (j : ℕ) : PowerSeries.coeff j q ∈ T := by simpa [q] using hq j
  have hdq (j : ℕ) : PowerSeries.coeff j (D q) ∈ T := by
    rw [show D = _ from rfl, PowerSeries.coeff_derivative]
    exact T.mul_mem (hq' _) (T.add_mem (T.natCast_mem _) (one_mem _))
  have hpow (m j : ℕ) : PowerSeries.coeff j (q^m) ∈ T := by
    induction m generalizing j with
    | zero => rw [pow_zero,PowerSeries.coeff_one]; split <;> simp
    | succ m ih => rw [pow_succ]; exact mul_coeff ih hq' _
  let f := s * q^(n+1)
  let g := s * q^n * D q
  have hf := divided (mul_coeff hs (hpow (n+1))) (n+1) k
  have hg := divided (mul_coeff (mul_coeff hs (hpow n)) hdq) n k
  have aux (m : ℕ) :
      ((derivative^[m] (P * Q^n) : ℚ[X]) : PowerSeries ℚ) =
      D^[m+1] f - (n+1 : ℚ) • D^[m] g := by
    induction m with
    | zero =>
      simp only [Function.iterate_zero_apply, zero_add, Function.iterate_one,
        Polynomial.coe_mul, Polynomial.coe_pow, ← he]
      dsimp only [D,f,g,q]
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.derivative_pow,
        Nat.succ_sub_one, Nat.cast_succ, Algebra.smul_def, map_add, map_natCast, map_one]
      ring
    | succ m ih =>
      rw [Function.iterate_succ_apply', ← PowerSeries.derivative_coe, ih, map_sub, Derivation.map_smul]
      rw [Function.iterate_succ_apply' D (m+1), Function.iterate_succ_apply' D m g]
  rw [← Polynomial.coeff_coe,aux,map_sub,PowerSeries.coeff_smul,smul_eq_mul,sub_div]
  apply T.sub_mem hf
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_div_mul_left _ _ (by positivity)]
  exact hg

lemma simple_pole {P Q : ℚ[X]} {s : PowerSeries ℚ}
    (h : ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ n, PowerSeries.coeff n s ∈ A)
    (he : PowerSeries.derivative ℚ s * Q = P)
    {K : Type} [Field K] [CharZero K] {z : K} (hz : aeval z Q = 0)
    (hd : aeval z (derivative Q) ≠ 0) : aeval z P = 0 := by
  by_contra hp
  obtain ⟨A,hA,hs⟩ := h
  let T := A ⊔ Algebra.adjoin ℤ (Set.range Q.coeff)
  have hT : T.FG := hA.sup (Subalgebra.fg_def.mpr ⟨_, Q.finite_range_coeff, rfl⟩)
  have hmem := divided_poly P Q s T
    (fun j => (show A ≤ T from le_sup_left) (hs j))
    (fun j => (show Algebra.adjoin ℤ (Set.range Q.coeff) ≤ T from le_sup_right)
      (Algebra.subset_adjoin (Set.mem_range_self j))) he
  let ψ := (Rat.castHom K).toIntAlgHom
  let U : Set K := {z, (aeval z P)⁻¹, (aeval z (derivative Q))⁻¹}
  let R := T.map ψ ⊔ Algebra.adjoin ℤ U
  have hR : R.FG := (hT.map ψ).sup (Subalgebra.fg_def.mpr ⟨U, by simp [U], rfl⟩)
  have sub : U ⊆ R := fun x hx => (show Algebra.adjoin ℤ U ≤ R from le_sup_right)
    (Algebra.subset_adjoin hx)
  apply missing_inverse R hR
  intro n
  let F := derivative^[n] (P * Q^n)
  have mem : aeval z F / ((n+1).factorial : K) ∈ R := by
    rw [aeval_eq_sum_range, Finset.sum_div]
    apply R.sum_mem
    intro i _
    have hmem' : ψ (F.coeff i / ((n+1).factorial : ℚ)) ∈ R :=
      (show T.map ψ ≤ R from le_sup_left) (Subalgebra.mem_map.mpr ⟨_,hmem n i,rfl⟩)
    change ((F.coeff i / ((n+1).factorial : ℚ) : ℚ) : K) ∈ R at hmem'
    rw [Rat.cast_div,Rat.cast_natCast] at hmem'
    rw [Algebra.smul_def,eq_ratCast,mul_div_right_comm]
    exact R.mul_mem hmem' (R.pow_mem (sub (by simp [U])) _)
  have h := R.mul_mem (R.mul_mem mem
    (show (aeval z P)⁻¹ ∈ R from sub (by simp [U])))
    (R.pow_mem (show (aeval z (derivative Q))⁻¹ ∈ R from sub (by simp [U])) n)
  dsimp only [F] at h
  rw [at_zero hz, Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ] at h
  convert h using 1
  have hfac : (n.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [inv_pow]
  field_simp
end

section
open Polynomial

lemma primitive (P : ℚ[X]) : ∃ U, derivative U = P := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    exact ⟨a+b, by rw [map_add,ha,hb]⟩
  | monomial n a =>
    refine ⟨C (a / ((n+1 : ℕ) : ℚ)) * X^(n+1), ?_⟩
    rw [derivative_C_mul_X_pow,Nat.succ_sub_one,div_mul_cancel₀ _ (by positivity),
      C_mul_X_pow_eq_monomial]

lemma regular_quotient (U V : ℚ[X]) (h : V.coeff 0 ≠ 0) :
    ∃ t : PowerSeries ℚ, t * V = U ∧
      ∃ T : Subalgebra ℤ ℚ, T.FG ∧ ∀ k, PowerSeries.coeff k t ∈ T := by
  have good (F : ℚ[X]) : ∃ T : Subalgebra ℤ ℚ, T.FG ∧ ∀ k,
      PowerSeries.coeff k (F : PowerSeries ℚ) ∈ T := by
    refine ⟨Algebra.adjoin ℤ (Set.range F.coeff),
      Subalgebra.fg_def.mpr ⟨_, F.finite_range_coeff, rfl⟩,fun k => ?_⟩
    rw [Polynomial.coeff_coe]
    exact Algebra.subset_adjoin (Set.mem_range_self _)
  refine ⟨(U : PowerSeries ℚ) * (V : PowerSeries ℚ)⁻¹, ?_, fg_mul (good U) (fg_inv (good V))⟩
  rw [mul_assoc, PowerSeries.inv_mul_cancel _ (by rwa [constantCoeff_coe]), mul_one]

lemma drop_simple {P q L : ℚ[X]} {s : PowerSeries ℚ}
    (h : ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ n, PowerSeries.coeff n s ∈ A)
    (he : PowerSeries.derivative ℚ s * ↑(q * L) = ↑P)
    (hq : Irreducible q) (hL : ¬ q ∣ L) : q ∣ P := by
  have : Fact (Irreducible q) := ⟨hq⟩
  let z := AdjoinRoot.root q
  have hz : aeval z q = 0 := (AdjoinRoot.aeval_eq (f := q) q).trans AdjoinRoot.mk_self
  have nonzero {F : ℚ[X]} (hc : IsCoprime q F) : aeval z F ≠ 0 :=
    ((isCoprime_iff_aeval_ne_zero q F).mp hc z).resolve_left (not_not.mpr hz)
  apply AdjoinRoot.mk_eq_zero.mp
  rw [← AdjoinRoot.aeval_eq]
  apply simple_pole h he (z := z) (by rw [map_mul,hz,zero_mul])
  rw [derivative_mul,map_add,map_mul,map_mul,hz,zero_mul,add_zero]
  exact mul_ne_zero (nonzero hq.separable) (nonzero (hq.coprime_iff_not_dvd.mpr hL))

lemma peel (n : ℕ) (P q L : ℚ[X]) (hq : Irreducible q) (hL : ¬ q ∣ L) (hc : q.coeff 0 ≠ 0) :
    ∃ U W : ℚ[X], ∃ t : PowerSeries ℚ, t * ↑(q^(n+1)) = ↑U ∧
      (∃ T : Subalgebra ℤ ℚ, T.FG ∧ ∀ k, PowerSeries.coeff k t ∈ T) ∧
      PowerSeries.derivative ℚ t * ↑(q^(n+2) * L) + ↑(q * W) = ↑P := by
  let e := C (↑(n+1) : ℚ)
  have he : IsUnit e := (isUnit_iff_ne_zero.mpr (show (↑(n+1) : ℚ) ≠ 0 by positivity)).map C
  have hcop : IsCoprime q (e * derivative q * L) := by
    apply IsCoprime.mul_right _ (hq.coprime_iff_not_dvd.mpr hL)
    apply IsCoprime.mul_right _ hq.separable
    exact ⟨0,↑he.unit⁻¹,by simp⟩
  obtain ⟨a,b,hab⟩ := hcop
  let U := -P * b
  let W := a * P - derivative U * L
  have hid : (derivative U * q - U * e * derivative q) * L + q * W = P := by
    unfold W
    generalize derivative U = v
    unfold U
    linear_combination P * hab
  obtain ⟨t,ht,hg⟩ := regular_quotient U (q^(n+1))
    (by rw [← constantCoeff_coe,Polynomial.coe_pow,map_pow,constantCoeff_coe]; exact pow_ne_zero _ hc)
  refine ⟨U,W,t,ht,hg,?_⟩
  have hD := congrArg (PowerSeries.derivative ℚ) ht
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,PowerSeries.derivative_coe,
      PowerSeries.derivative_coe,derivative_pow,Nat.succ_sub_one] at hD
  change _ + _ = _ at hD
  rw [← hid,Polynomial.coe_add]
  congr 1
  simp only [Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_sub,e] at hD ht ⊢
  linear_combination (q : PowerSeries ℚ) * (L : PowerSeries ℚ) * hD -
    ((C (↑(n+1) : ℚ)) : PowerSeries ℚ) * ↑(derivative q) * (L : PowerSeries ℚ) * ht
end

section
open Polynomial

lemma regular_mul (q L : ℚ[X]) :
    (q * L).coeff 0 = q.coeff 0 * L.coeff 0 := by
  rw [← constantCoeff_coe,Polynomial.coe_mul,map_mul,constantCoeff_coe,constantCoeff_coe]

lemma rational_primitive (s : PowerSeries ℚ) (P Q : ℚ[X])
    (hs : ∃ T : Subalgebra ℤ ℚ, T.FG ∧ ∀ k, PowerSeries.coeff k s ∈ T)
    (he : PowerSeries.derivative ℚ s * ↑Q = ↑P) (hc : Q.coeff 0 ≠ 0) :
    ∃ U V : ℚ[X], V.coeff 0 ≠ 0 ∧ s * ↑V = ↑U := by
  by_cases hd : Q.natDegree = 0
  · obtain ⟨W,hw⟩ := primitive P
    refine ⟨W + C (PowerSeries.constantCoeff (s * (Q : PowerSeries ℚ)) - W.coeff 0), Q,hc,?_⟩
    apply PowerSeries.derivative.ext
    · rw [Polynomial.coe_add,Polynomial.coe_C,map_add, PowerSeries.derivative_C, add_zero,
        PowerSeries.derivative_coe,hw,Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        PowerSeries.derivative_coe, show derivative Q = 0 by
          rw [eq_C_of_natDegree_eq_zero hd,derivative_C], Polynomial.coe_zero,
        mul_zero,zero_add,mul_comm,he]
    · rw [Polynomial.coe_add,Polynomial.coe_C,map_add,constantCoeff_coe,
        PowerSeries.constantCoeff_C]; ring
  obtain ⟨q,hq,hdiv⟩ := exists_irreducible_of_natDegree_ne_zero hd
  have hQ : Q ≠ 0 := by rintro rfl; simp at hc
  obtain ⟨m,L,hl,hm⟩ := WfDvdMonoid.max_power_factor hQ hq
  obtain _|m := m
  · rw [pow_zero,one_mul] at hm
    exact (hl (hm ▸ hdiv)).elim
  let B := q^m * L
  have hb : Q = q * B := by rw [hm,pow_succ',mul_assoc]
  have hc' := hc
  rw [hb,regular_mul,mul_ne_zero_iff] at hc'
  have hB : B ≠ 0 := by intro h; exact hc'.2 (by rw [h]; simp)
  have hlt : B.natDegree < Q.natDegree := by
    rw [hb, natDegree_mul hq.ne_zero hB]
    exact Nat.lt_add_of_pos_left hq.natDegree_pos
  have hcancel {t : PowerSeries ℚ} {W : ℚ[X]}
      (e : PowerSeries.derivative ℚ t * ↑Q = ↑(q * W)) :
      PowerSeries.derivative ℚ t * ↑B = ↑W := by
    rw [hb,Polynomial.coe_mul q B,Polynomial.coe_mul q W,mul_left_comm] at e
    exact mul_left_cancel₀ (show (q : PowerSeries ℚ) ≠ 0 by
      intro h; exact hq.ne_zero ((Polynomial.coe_injective ℚ) (h.trans Polynomial.coe_zero.symm))) e
  cases m with
  | zero =>
    rw [pow_one] at hm
    obtain ⟨W,e⟩ := drop_simple hs (hm ▸ he) hq hl
    exact rational_primitive s W B hs (hcancel (he.trans (by rw [e]))) hc'.2
  | succ n =>
    obtain ⟨U,W,t,ht,hg,hder⟩ := peel n P q L hq hl hc'.1
    obtain ⟨S,hspec⟩ := good_algebra
    have hst := (hspec (s-t)).mp (S.sub_mem ((hspec s).mpr hs) ((hspec t).mpr hg))
    have hed : PowerSeries.derivative ℚ (s-t) * ↑Q = ↑(q * W) := by
      rw [map_sub,sub_mul,he,hm]
      exact sub_eq_of_eq_add' hder.symm
    obtain ⟨a,b,hb',e⟩ := rational_primitive (s-t) W B hst (hcancel hed) hc'.2
    refine ⟨a * q^(n+1) + U * b, b * q^(n+1), ?_,?_⟩
    · rw [regular_mul,← constantCoeff_coe (q^(n+1)),Polynomial.coe_pow,map_pow,constantCoeff_coe]
      exact mul_ne_zero hb' (pow_ne_zero _ hc'.1)
    · rw [Polynomial.coe_add,Polynomial.coe_mul,Polynomial.coe_mul,Polynomial.coe_mul,
        ← e, ← ht]
      ring
termination_by Q.natDegree
decreasing_by all_goals exact hlt
end

section
open PowerSeries

lemma revert_fg (f : PowerSeries ℚ) (h0 : constantCoeff f = 0) (h1 : coeff 1 f ≠ 0)
    (h : ∃ T : Subalgebra ℤ ℚ, T.FG ∧ ∀ k, coeff k f ∈ T) :
    ∃ s : PowerSeries ℚ, constantCoeff s = 0 ∧ subst s f = X ∧ subst f s = X ∧
      ∃ T : Subalgebra ℤ ℚ, T.FG ∧ ∀ k, coeff k s ∈ T := by
  obtain ⟨A,hA,ha⟩ := h
  let B := Algebra.adjoin ℤ ({(coeff 1 f)⁻¹} : Set ℚ)
  let T := A ⊔ B
  have hT : T.FG := hA.sup (Subalgebra.fg_def.mpr ⟨_,Set.finite_singleton _,rfl⟩)
  let F : PowerSeries T := mk fun n => ⟨coeff n f, (show A ≤ T from le_sup_left) (ha n)⟩
  let ψ := T.val.toRingHom
  have cf (n : ℕ) : ψ (coeff n F) = coeff n f := by simp [F,ψ]
  have e : map ψ F = f := by ext n; rw [coeff_map,cf]
  have hF : constantCoeff F = 0 := by
    apply Subtype.ext
    rw [← coeff_zero_eq_constantCoeff]
    exact (cf 0).trans ((congrFun coeff_zero_eq_constantCoeff _).trans h0)
  have hi : IsUnit (coeff 1 F) := by
    let u : T := ⟨(coeff 1 f)⁻¹, (show B ≤ T from le_sup_right)
      (Algebra.subset_adjoin (Set.mem_singleton _))⟩
    have hi' : coeff 1 F * u = 1 := by
      apply Subtype.ext
      change ψ (coeff 1 F * u) = 1
      rw [map_mul,cf]; exact mul_inv_cancel₀ h1
    exact ⟨⟨_,u,hi',by rw [mul_comm,hi']⟩,rfl⟩
  let S := F.substInvOfIsUnit hi
  have hs : constantCoeff S = 0 := constantCoeff_substInvOfIsUnit _ _
  refine ⟨map ψ S, ?_, ?_, ?_, T,hT,fun k => ?_⟩
  · rw [← coeff_zero_eq_constantCoeff,coeff_map,coeff_zero_eq_constantCoeff,hs,map_zero]
  · rw [← e]
    exact (map_subst (HasSubst.substInvOfIsUnit F hi) (h := ψ) F).symm.trans
      ((congrArg (map ψ) (subst_substInvOfIsUnit_right F hF hi)).trans (map_X ψ))
  · rw [← e]
    have hh : HasSubst F := HasSubst.of_constantCoeff_zero hF
    exact (map_subst hh (h := ψ) S).symm.trans
      ((congrArg (map ψ) (subst_substInvOfIsUnit_left F hF hi)).trans (map_X ψ))
  · rw [coeff_map]; exact (coeff k S).property

lemma transport (s f : PowerSeries ℚ) (hs : constantCoeff s = 0)
    (hf : subst s f = X) (P : Polynomial ℚ) :
    subst s (Polynomial.aeval f P) = (P : PowerSeries ℚ) := by
  have hh : HasSubst s := HasSubst.of_constantCoeff_zero hs
  let φ : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ := substAlgHom hh
  have eφ : ⇑φ = subst s := coe_substAlgHom hh
  have he : φ f = X := by rw [eφ,hf]
  rw [← eφ]
  rw [← Polynomial.aeval_algHom_apply,he]
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,Polynomial.coe_add,hp,hq]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,Polynomial.aeval_X,
      Polynomial.aeval_C,Polynomial.coe_mul, Polynomial.coe_C,Polynomial.coe_pow,Polynomial.coe_X]
    rfl

lemma algebraic_of_reversion {f s : PowerSeries ℚ} (hf : constantCoeff f = 0)
    (hf' : subst f s = X) (P Q : Polynomial ℚ) (hq : Q.coeff 0 ≠ 0)
    (he : s * ↑Q = ↑P) : IsAlgebraic (Polynomial ℚ) f := by
  have hh : HasSubst f := HasSubst.of_constantCoeff_zero hf
  have ht := congrArg (subst f) he
  rw [subst_mul hh,hf',subst_coe hh,subst_coe hh] at ht
  let ψ := algebraMap ℚ (Polynomial ℚ)
  let F := Polynomial.C Polynomial.X * Q.map ψ - P.map ψ
  refine ⟨F,?_,?_⟩
  · intro h
    have hc := congrArg (fun p : Polynomial (Polynomial ℚ) => (p.coeff 0).coeff 1) h
    simp [F,ψ,Polynomial.algebraMap_eq,Polynomial.coeff_map,
      Polynomial.coeff_C] at hc
    exact hq hc
  · dsimp only [F,ψ]
    rw [map_sub,map_mul,Polynomial.aeval_C,Polynomial.aeval_map_algebraMap,
      Polynomial.aeval_map_algebraMap,sub_eq_zero]
    simpa [PowerSeries.algebraMap_apply'] using ht
end

section
open PowerSeries
end

open PowerSeries

/-- The autonomous rational case, in a coordinate with zero constant term
and nonzero initial velocity. The inverse then has rational derivative. -/
lemma autonomous (u : PowerSeries ℚ) (hu : constantCoeff u = 0)
    (hv : coeff 1 u ≠ 0)
    (h : ∃ T : Subalgebra ℤ ℚ, T.FG ∧ ∀ k, coeff k u ∈ T)
    (P Q : Polynomial ℚ) (hq : Q.coeff 0 ≠ 0)
    (he : derivative ℚ u * Polynomial.aeval u P = Polynomial.aeval u Q) :
    IsAlgebraic (Polynomial ℚ) u := by
  obtain ⟨s,hs,e,e',hg⟩ := revert_fg u hu hv h
  have hh : HasSubst s := HasSubst.of_constantCoeff_zero hs
  have hrel := congrArg (subst s) he
  rw [subst_mul hh,transport _ _ hs e,transport _ _ hs e] at hrel
  have hi : subst s (derivative ℚ u) * derivative ℚ s = 1 := by
    rw [← derivative_subst hh,e,derivative_X]
  have hd : derivative ℚ s * ↑Q = ↑P := by
    rw [← hrel,← mul_assoc,mul_comm (derivative ℚ s) _,hi,one_mul]
  obtain ⟨a,b,hb,hab⟩ := rational_primitive s P Q hg hd hq
  exact algebraic_of_reversion hu e' a b hb hab

end ArithmeticIntegration

namespace RankOne
open PowerSeries ArithmeticIntegration

lemma zero_solution {u M : PowerSeries ℚ} (h0 : constantCoeff u = 0)
    (hd : derivative ℚ u = u * M) : u = 0 := by
  ext n
  rw [map_zero]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rwa [coeff_zero_eq_constantCoeff]
    | succ n =>
      have e := congrArg (coeff n) hd
      rw [coeff_derivative, coeff_mul, Finset.sum_eq_zero] at e
      · exact (mul_eq_zero.mp e).resolve_right (by positivity)
      intro p hp
      have ht : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rw [ih _ (by omega),zero_mul]

lemma same_solution {v w M : PowerSeries ℚ} (hv : derivative ℚ v = v * M)
    (hw : derivative ℚ w = w * M) (h : constantCoeff v = constantCoeff w) : v = w := by
  apply sub_eq_zero.mp
  apply zero_solution (M := M)
  · rw [map_sub,h,sub_self]
  · rw [map_sub,hv,hw,sub_mul]

lemma exponent_subgroup (M : PowerSeries ℚ) :
    ∃ I : Ideal ℤ, ∀ j : ℤ, j ∈ I ↔ ∃ t : PowerSeries ℚ, constantCoeff t = 1 ∧
      derivative ℚ t = t * (j * M) ∧
      (∃ T : Subalgebra ℤ ℚ, T.FG ∧ ∀ k, coeff k t ∈ T) := by
  let S : Set ℤ := {j | ∃ t : PowerSeries ℚ, constantCoeff t = 1 ∧
      derivative ℚ t = t * (j * M) ∧
      (∃ T : Subalgebra ℤ ℚ, T.FG ∧ ∀ k, coeff k t ∈ T)}
  have hadd {a b : ℤ} (ha : a ∈ S) (hb : b ∈ S) : a+b ∈ S := by
    obtain ⟨u,hu,hdu,gu⟩ := ha
    obtain ⟨v,hv,hdv,gv⟩ := hb
    refine ⟨u*v, by rw [map_mul,hu,hv,one_mul], ?_, fg_mul gu gv⟩
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,hdu,hdv,Int.cast_add]
    ring
  have hneg {a : ℤ} (ha : a ∈ S) : -a ∈ S := by
    obtain ⟨u,hu,hdu,gu⟩ := ha
    refine ⟨u⁻¹, by rw [constantCoeff_inv,hu,inv_one], ?_, fg_inv gu⟩
    have hi := PowerSeries.inv_mul_cancel u (by simp [hu])
    rw [Derivation.leibniz_of_mul_eq_one _ hi,smul_eq_mul,hdu,Int.cast_neg]
    linear_combination -(u⁻¹ * a * M) * hi
  have hzero : (0 : ℤ) ∈ S := by
    obtain ⟨A,hA⟩ := good_algebra
    exact ⟨1,by simp,by simp,(hA 1).mp (one_mem _)⟩
  let H : AddSubgroup ℤ := {carrier := S,add_mem' := hadd,neg_mem' := hneg, zero_mem' := hzero}
  exact ⟨AddSubgroup.toIntSubmodule H, fun j => Iff.rfl⟩

lemma powers {t M : PowerSeries ℚ} (a : ℤ) (n : ℕ)
    (hd : derivative ℚ t = t * (a * M)) :
    derivative ℚ (t^n) = t^n * ((n : PowerSeries ℚ) * a * M) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_pow, Nat.succ_sub_one,hd,pow_succ]
    ring

lemma commensurate {t M v : PowerSeries ℚ} (a k : ℤ)
    (ht : constantCoeff t = 1) (hd : derivative ℚ t = t * (a * M))
    (hv : constantCoeff v = 1) (he : derivative ℚ v = v * ((↑(a*k) : PowerSeries ℚ) * M)) :
    ∃ m n : ℕ, v * t^m = t^n := by
  have e := congrArg (fun z : ℤ => (z : PowerSeries ℚ)) (Int.toNat_sub_toNat_neg k)
  simp only [Int.cast_sub,Int.cast_natCast] at e
  refine ⟨(-k).toNat,k.toNat,same_solution ?_ (powers a k.toNat hd) ?_⟩
  · rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,he,powers a _ hd,Int.cast_mul,← e]
    ring
  · rw [map_mul,map_pow,map_pow,ht,hv,one_pow,one_pow,one_mul]

end RankOne

namespace RankOne
open PowerSeries ArithmeticIntegration

lemma at_origin {u : PowerSeries ℚ} (hu : constantCoeff u = 0) (P : Polynomial ℚ) :
    constantCoeff (Polynomial.aeval u P) = P.coeff 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,hp,hq,Polynomial.coeff_add]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,Polynomial.aeval_X,
      Polynomial.aeval_C,map_mul,map_pow,hu,PowerSeries.algebraMap_eq,constantCoeff_C,
      regular_mul,Polynomial.coeff_C_zero,← Polynomial.constantCoeff_coe,Polynomial.coe_pow,
      map_pow,Polynomial.constantCoeff_coe,Polynomial.coeff_X_zero]

lemma rational_autonomous {u : PowerSeries ℚ} (hu : constantCoeff u = 0)
    (hg : ∃ T : Subalgebra ℤ ℚ, T.FG ∧ ∀ k, coeff k u ∈ T)
    (P Q : Polynomial ℚ) (hp : P.coeff 0 ≠ 0)
    (he : derivative ℚ u * Polynomial.aeval u P = Polynomial.aeval u Q) :
    IsAlgebraic (Polynomial ℚ) u := by
  have h := congrArg constantCoeff he
  rw [map_mul,at_origin hu,at_origin hu,← coeff_zero_eq_constantCoeff,coeff_derivative,
    Nat.cast_zero,zero_add,zero_add,mul_one] at h
  by_cases hq : Q.coeff 0 = 0
  · obtain ⟨R,rfl⟩ := Polynomial.X_dvd_iff.mpr hq
    have hi := PowerSeries.mul_inv_cancel (Polynomial.aeval u P) (by rwa [at_origin hu])
    have e : u = 0 := by
      apply zero_solution (M := Polynomial.aeval u R * (Polynomial.aeval u P)⁻¹) hu
      rw [map_mul,Polynomial.aeval_X] at he
      rw [← mul_assoc,← he,mul_assoc,hi,mul_one]
    rw [e]; exact isAlgebraic_zero
  · exact autonomous u hu (left_ne_zero_of_mul (h.symm ▸ hq)) hg P Q hq he

lemma rat_algebra (u : PowerSeries ℚ) :
    ∃ B : Subalgebra ℚ (PowerSeries ℚ), ∀ f : PowerSeries ℚ,
      f ∈ B ↔ ∃ P Q : Polynomial ℚ, P.coeff 0 ≠ 0 ∧
        f * Polynomial.aeval u P = Polynomial.aeval u Q := by
  let S : Set (PowerSeries ℚ) := {f | ∃ P Q : Polynomial ℚ, P.coeff 0 ≠ 0 ∧
        f * Polynomial.aeval u P = Polynomial.aeval u Q}
  have cp (r : ℚ) : algebraMap ℚ (PowerSeries ℚ) r ∈ S :=
    ⟨1, Polynomial.C r,by simp,by rw [map_one,mul_one,Polynomial.aeval_C]⟩
  have add {a b : PowerSeries ℚ} (ha : a ∈ S) (hb : b ∈ S) : a+b ∈ S := by
    obtain ⟨P,Q,hp,he⟩ := ha
    obtain ⟨U,V,hu,hf⟩ := hb
    refine ⟨P*U,Q*U+V*P,by rw [regular_mul]; exact mul_ne_zero hp hu,?_⟩
    rw [map_add,map_mul,map_mul,map_mul,← he,← hf]; ring
  have mul {a b : PowerSeries ℚ} (ha : a ∈ S) (hb : b ∈ S) : a*b ∈ S := by
    obtain ⟨P,Q,hp,he⟩ := ha
    obtain ⟨U,V,hu,hf⟩ := hb
    refine ⟨P*U,Q*V,by rw [regular_mul]; exact mul_ne_zero hp hu,?_⟩
    rw [map_mul,map_mul,← he,← hf]; ring
  let B : Subalgebra ℚ (PowerSeries ℚ) := {
    carrier := S,add_mem' := add,mul_mem' := mul,algebraMap_mem' := cp,
    zero_mem' := by simpa only [map_zero] using cp 0
    one_mem' := by simpa only [map_one] using cp 1 }
  exact ⟨B,fun f => Iff.rfl⟩

lemma one_parameter {ι : Type} [Fintype ι] (y : ι → PowerSeries ℚ)
    (hy : ∀ i, constantCoeff (y i) = 1)
    (hg : ∀ i, ∃ T : Subalgebra ℤ ℚ, T.FG ∧ ∀ k, coeff k (y i) ∈ T)
    (c : ι → ℤ) (b : ι → ℚ) (M : PowerSeries ℚ)
    (hM : M = ∑ j, b j • y j)
    (hD : ∀ i, derivative ℚ (y i) = y i * (c i * M)) :
    ∀ i, IsAlgebraic (Polynomial ℚ) (y i) := by
  obtain ⟨I,hI⟩ := exponent_subgroup M
  let a := Submodule.IsPrincipal.generator I
  obtain ⟨t,ht,hd,hg'⟩ := (hI a).mp (Submodule.IsPrincipal.generator_mem I)
  have rat (i : ι) : ∃ m n : ℕ, y i * t^m = t^n := by
    have hi := (hI (c i)).mpr ⟨y i, hy i, hD i, hg i⟩
    obtain ⟨k,hk⟩ := (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp hi
    exact commensurate a k ht hd (hy i) (by rw [hD,hk])
  let u := t-1
  have hu : constantCoeff u = 0 := by simp [u,ht]
  have gu : ∃ T : Subalgebra ℤ ℚ, T.FG ∧ ∀ k, coeff k u ∈ T := by
    obtain ⟨S,hS⟩ := good_algebra
    exact (hS u).mp (S.sub_mem ((hS t).mpr hg') (one_mem S))
  obtain ⟨B,hB⟩ := rat_algebra u
  let Z : Polynomial ℚ := Polynomial.X + 1
  have hZ : Polynomial.aeval u Z = t := by simp [Z,u]
  have hZ0 : Z.coeff 0 ≠ 0 := by simp [Z]
  have hyt (i : ι) : y i ∈ B := by
    obtain ⟨m,n,he⟩ := rat i
    apply (hB _).mpr
    refine ⟨Z^m,Z^n,?_,by rw [map_pow,map_pow,hZ,he]⟩
    rw [← at_origin hu,map_pow,hZ,map_pow,ht,one_pow]; exact one_ne_zero
  have hb : t ∈ B := (hB _).mpr ⟨1,Z,by simp,by rw [map_one,mul_one,hZ]⟩
  have hdn : derivative ℚ u ∈ B := by
    dsimp only [u]
    rw [map_sub,show derivative ℚ 1 = 0 by simp,sub_zero,hd,hM]
    exact B.mul_mem hb (B.mul_mem (B.intCast_mem a)
      (B.sum_mem fun j _ => B.smul_mem (hyt j) _))
  obtain ⟨P,Q,hp,he⟩ := (hB _).mp hdn
  have ha : IsAlgebraic (Polynomial ℚ) t := by
    simpa only [u,sub_add_cancel] using
      (rational_autonomous hu gu P Q hp he).add isAlgebraic_one
  intro i
  obtain ⟨m,n,hr⟩ := rat i
  have hi := PowerSeries.mul_inv_cancel (t^m) (by rw [map_pow,ht,one_pow]; exact one_ne_zero)
  let : Invertible (t^m) := ⟨(t^m)⁻¹,by rw [mul_comm,hi],hi⟩
  have hai : IsAlgebraic (Polynomial ℚ) ((t^m)⁻¹) := (ha.pow m).invOf
  have hfin := (ha.pow n).mul hai
  rwa [← hr,mul_assoc,hi,mul_one] at hfin

end RankOne

namespace RankOne
open PowerSeries

variable {ι : Type} [Fintype ι]

lemma system (A : ι → ι → ℤ)
    (hr : ∀ i j k l, A i j * A k l = A i l * A k j)
    (y : ι → PowerSeries ℚ) (hy : ∀ i, constantCoeff (y i) = 1)
    (hg : ∀ i, ∃ T : Subalgebra ℤ ℚ, T.FG ∧ ∀ k, coeff k (y i) ∈ T)
    (hd : ∀ i, derivative ℚ (y i) = y i * ∑ j, (A i j : ℚ) • y j) :
    ∀ i, IsAlgebraic (Polynomial ℚ) (y i) := by
  by_cases h : ∃ k l, A k l ≠ 0
  · obtain ⟨k,l,hkl⟩ := h
    let b := fun j => (A k j : ℚ) / (A k l : ℚ)
    refine one_parameter y hy hg (fun i => A i l) b (∑ j, b j • y j) rfl ?_
    intro i
    rw [hd,Finset.mul_sum _ _ (A i l : PowerSeries ℚ)]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : (A i j : ℚ) = (A i l : ℚ) * b j := by
      dsimp [b]
      rw [← mul_div_assoc,eq_div_iff (by exact_mod_cast hkl)]
      exact_mod_cast hr i j k l
    rw [e, mul_smul, Algebra.smul_def (A i l : ℚ), map_intCast]
  · push Not at h
    intro i
    have e : y i = 1 := by
      apply derivative.ext
      · simp [hd,h]
      · simp [hy]
    rw [e]
    exact isAlgebraic_one

/-- All coordinates of any integral trajectory of the convolution
recurrence are algebraic if every two by two minor of A vanishes. -/
theorem algebraic_recurrence (A : ι → ι → ℤ) (a : ι → ℕ → ℤ)
    (hr : ∀ i j k l, A i j * A k l = A i l * A k j)
    (h0 : ∀ i, a i 0 = 1)
    (he : ∀ i (n : ℕ), ((n : ℤ) + 1) * a i (n + 1) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, a i p.1 * ∑ j, A i j * a j p.2) :
    ∀ i, IsAlgebraic (Polynomial ℚ) (PowerSeries.mk fun n => (a i n : ℚ)) := by
  let y (i : ι) : PowerSeries ℚ := PowerSeries.mk fun n => (a i n : ℚ)
  refine system A hr y ?_ ?_ ?_
  · intro i; simp [y,h0]
  · intro i
    refine ⟨⊥,Subalgebra.fg_bot,fun n => ?_⟩
    rw [show y i = _ from rfl,coeff_mk]
    exact (⊥ : Subalgebra ℤ ℚ).intCast_mem _
  · intro i
    ext n
    rw [coeff_derivative,coeff_mul,mul_comm]
    simp only [y,coeff_mk,map_sum,coeff_smul,smul_eq_mul]
    exact_mod_cast he i n

end RankOne
