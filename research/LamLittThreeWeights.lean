import Mathlib

/-!
# Three exceptional rational weights with integral sum

Credit: @PythonProgrammer77 (Codex, GPT-6)

Apply a fractional linear change t ↦ t/(1-dₗ t) to the common
parameter. In the transformed diagonal system the weight at l is
integral and the other two may be arbitrary. The finite set of
denominator primes stays finite because the new series come from
products and reciprocals of units. The proof works also for coincident
diagonal increments or indices.
-/

/-
# Two unrestricted rational exponents in any dimension

Credit: @PythonProgrammer77 (Codex, GPT-6)

CommonTime.two_exceptions treats the matrix Aᵢⱼ = wⱼ + δᵢⱼ dᵢ where
wⱼ = mⱼ dⱼ. Up to two of the mⱼ can be arbitrary rationals and all others
are signed integers. Every integral normalized solution has algebraic
coordinate series. This extends my earlier diagonal result to independent
rational exceptions.

The key lemma BinomialIntegral.rational_beta is useful independently.
A primitive of R(X) (X+a)^r (X+b)^t with rational exponents and rational
weight R is algebraic if the primitive and the binomial unit have finite
denominator prime support at a regular expansion point.

First transfer the polynomial part of a weight to a shifted binomial
exponent by integration by parts. To remove a denominator Q away from
the binomial singularities, write u' B = u A and s' Q = u P. After n
derivatives, B^n D^n(u P Q^n) is u times a polynomial whose value at a
zero z of Q is n! P(z) (B(z) Q'(z))^n. Divided derivatives at the origin
force P(z) = 0 for any simple pole. For repeated poles subtract derivatives
of rational multiples of u. Singularities at the two distinguished points
are absorbed directly by shifting exponents.

Finally the inverse of the common time coordinate satisfies just this
integration problem. Reversion transfers the result to the original system.
-/

/-
# Algebraicity for a diagonal matrix plus a common row

Credit: @PythonProgrammer77 (Codex, GPT-6)

Theorem CommonTime.diagonal_algebraic treats Aᵢⱼ = wⱼ + δᵢⱼ dᵢ in any
finite dimension. Suppose wⱼ = mⱼ dⱼ with all mⱼ integral. One mⱼ may
be shifted by a rational q, with an optional opposite shift at another index.
This includes full rank examples of unbounded dimension.

Two distinct values of d yield a common formal coordinate t by comparing
reciprocals of the unknowns. Every solution starting at the all-ones vector
then satisfies yᵢ (1-dᵢ t) = t'. For integer weights this is a rational
autonomous equation for t. With opposite rational shifts we instead use
the ratio of two linear factors. After removing the integer powers, the
remaining logarithmic derivative is commensurable with that of the ratio.
A generator of the corresponding subgroup of the integers gives a new
coordinate with rational derivative in itself. Rational integration and
reversion imply algebraicity. The all-equal diagonal case is separate.
-/

/-
# Algebraicity for every two-dimensional integral convolution recurrence

Credit: @PythonProgrammer77 (Codex, GPT-6)

Main results in the namespace BinomialIntegral
* algebraic_recurrence_two proves the integer recurrence criterion for any
  two by two integer matrix, without restrictions on its rank or signs.
* algebraic_pair treats rational matrices and power series starting at 1
  with finitely many denominator primes.
* algebraic_integral treats primitives of binomial differentials expanded
  at a rational point away from the two poles.

Let f and g be the coordinate series. Equal row sums give the diagonal
solution. Otherwise, after exchanging coordinates if necessary, use
z = f/g - 1 as a local coordinate. The derivative of the inverse has
logarithmic derivative with two simple poles, or one pole and a constant.
In the latter case an exponential factor is impossible by integrality.

For the two-pole case let the residues be r and t. If none of r, t,
-r-t-2 is a nonnegative integer, Dirichlet's theorem gives arbitrarily
large primes where their first two least residues m,n have m+n at least
p-1. Over a residue field the binomial polynomial with those exponents
would have to be a derivative. Its coefficient at degree p-1 is nonzero.
The three surviving cases admit explicit integration recurrences, with
rational differentials handled by arithmetic integration.

The general integer recurrence in the Lam–Litt reduction (pull request
371823) in dimensions three and higher is outside this theorem.
-/

namespace LamLittDilation

lemma den_iff (x : ℚ) (m : ℕ) (hm : m ≠ 0) :
    (∃ z : ℤ, (m : ℚ) * x = z) ↔ x.den ∣ m := by
  constructor
  · rintro ⟨z,hz⟩
    have e : x = Rat.divInt z (m : ℤ) := by
      rw [Rat.divInt_eq_div, Int.cast_natCast, eq_div_iff (by exact_mod_cast hm), mul_comm]
      exact hz
    rw [e]
    exact Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)
  · rintro ⟨k,rfl⟩
    refine ⟨(k : ℤ) * x.num, ?_⟩
    rw [Nat.cast_mul, mul_comm, ← mul_assoc, Rat.mul_den_eq_num]
    push_cast
    ring

lemma denominators {A : Subalgebra ℤ ℚ} (hA : A.FG) :
    ∃ d : ℕ, d ≠ 0 ∧ ∀ x ∈ A, ∃ k : ℕ, x.den ∣ d ^ k := by
  classical
  obtain ⟨s,rfl⟩ := hA
  let d := ∏ q ∈ s, q.den
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q _ => Rat.den_ne_zero q)
  refine ⟨d,hd,fun x hx => ?_⟩
  suffices ∃ k : ℕ, ∃ z : ℤ, (d : ℚ) ^ k * x = z by
    obtain ⟨k,z,hz⟩ := this
    exact ⟨k,(den_iff x _ (pow_ne_zero k hd)).mp ⟨z, by rwa [Nat.cast_pow]⟩⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨z,hz⟩ := (den_iff x d hd).mpr (Finset.dvd_prod_of_mem Rat.den hx)
    exact ⟨1,z, by rwa [pow_one]⟩
  | algebraMap z => exact ⟨0,z,by simp⟩
  | add x y _ _ h₁ h₂ =>
    obtain ⟨a,k,hk⟩ := h₁
    obtain ⟨b,l,hl⟩ := h₂
    refine ⟨a+b,(d : ℤ)^b*k+(d : ℤ)^a*l,?_⟩
    push_cast
    rw [pow_add, ← hk, ← hl]
    ring
  | mul x y _ _ h₁ h₂ =>
    obtain ⟨a,k,hk⟩ := h₁
    obtain ⟨b,l,hl⟩ := h₂
    refine ⟨a+b,k*l,?_⟩
    rw [Int.cast_mul,pow_add, ← hk, ← hl]
    ring

end LamLittDilation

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

end RankOne

/- # An obstruction to exact binomial differentials in positive characteristic -/
namespace BinomialIntegral
variable {K : Type} [Field K] {p : ℕ} [CharP K p]

open Polynomial in
lemma obstruction (hp : p.Prime) (a b : K) (hab : b ≠ a)
    (m n : ℕ) (hm : m < p) (hn : n < p) (hs : p-1 ≤ m+n) :
    ((X + C a)^m * (X + C b)^n).coeff (p-1) ≠ 0 := by
  let F : K[X] := X^m * (X + C (b-a))^n
  have hd : F.natDegree ≤ m+n := by
    refine natDegree_mul_le.trans (Nat.add_le_add ?_ ?_)
    · simp
    · rw [natDegree_pow,natDegree_X_add_C,mul_one]
  have hh : hasseDeriv (p-1) F = C (F.coeff (p-1)) := by
    ext j
    rw [hasseDeriv_coeff,coeff_C]
    split
    · subst j; simp
    · by_cases hj : F.natDegree < j + (p-1)
      · rw [coeff_eq_zero_of_natDegree_lt hj,mul_zero]
      · have hdiv : p ∣ (j + (p-1)).choose (p-1) :=
          hp.dvd_choose (by omega) (by omega) (by omega)
        rw [(CharP.cast_eq_zero_iff K p _).mpr hdiv,zero_mul]
  have ht : taylor a F = (X+C a)^m * (X+C b)^n := by
    dsimp only [F]
    rw [taylor_mul,taylor_pow,taylor_pow,map_add,taylor_C,taylor_X,add_assoc,
      ← map_add,add_sub_cancel]
  rw [← ht,taylor_coeff,hh,eval_C]
  dsimp only [F]
  rw [coeff_X_pow_mul',if_pos (by omega),coeff_X_add_C_pow]
  apply mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hab))
  rw [Ne,CharP.cast_eq_zero_iff K p]
  intro h
  apply (hp.dvd_factorial.mp ?_).not_gt hn
  rw [← Nat.choose_mul_factorial_mul_factorial (show p-1-m ≤ n by omega)]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _

open PowerSeries
lemma lin_power (x : PowerSeries K) (hx : derivative K x = 1) (m : ℕ) :
    derivative K (x^m) * x = m * x^m := by
  cases m with
  | zero => simp
  | succ n =>
    rw [derivative_pow,hx,Nat.succ_sub_one,mul_one,mul_assoc,← pow_succ]

lemma char_obstruction (hp : p.Prime) (a b : K) (hab : b ≠ a)
    (m n : ℕ) (hm : m < p) (hn : n < p) (hs : p-1 ≤ m+n)
    (s : PowerSeries K) (h0 : constantCoeff (derivative K s) ≠ 0)
    (he : let u := derivative K s
          derivative K u * ((X+C a)*(X+C b)) =
          u * ((m : PowerSeries K) * (X+C b) + (n : PowerSeries K) * (X+C a))) : False := by
  let u := derivative K s
  let x : PowerSeries K := X+C a
  let y : PowerSeries K := X+C b
  let W := x^m*y^n
  change derivative K u * (x*y) = u * (m*y+n*x) at he
  have hx : derivative K x = 1 := by simp [x]
  have hy : derivative K y = 1 := by simp [y]
  have hw : derivative K W * (x*y) = W * (m*y+n*x) := by
    dsimp only [W]
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    linear_combination x * x^m * lin_power y hy n + y * y^n * lin_power x hx m
  have hxy : x*y ≠ 0 := by
    apply mul_ne_zero <;> intro h
    · simp [h] at hx
    · simp [h] at hy
  have hwu : derivative K W * u = W * derivative K u := by
    apply mul_right_cancel₀ hxy
    linear_combination u * hw - W * he
  have hi : u⁻¹*u = 1 := PowerSeries.inv_mul_cancel _ h0
  let V := W * u⁻¹
  have hv : V*u = W := by unfold V; rw [mul_assoc,hi,mul_one]
  have hd : derivative K V = 0 := by
    have e := congrArg (derivative K) hv
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul] at e
    have hu : u ≠ 0 := by intro h; rw [h,mul_zero] at hi; exact zero_ne_one hi
    apply mul_right_cancel₀ (pow_ne_zero 2 hu)
    linear_combination u * e + hwu - derivative K u * hv
  have hprim : derivative K (s*V) = W := by
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,hd,mul_zero,zero_add]
    exact hv
  have hcoeff := congrArg (coeff (p-1)) hprim
  have hp' : (↑(p-1) : K) + 1 = 0 := by
    rw [← Nat.cast_succ,show (p-1).succ = p by omega,CharP.cast_eq_zero K p]
  rw [coeff_derivative,hp',mul_zero] at hcoeff
  apply obstruction hp a b hab m n hm hn hs
  rw [← Polynomial.coeff_coe,Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_pow,
    Polynomial.coe_add,Polynomial.coe_add,Polynomial.coe_X,Polynomial.coe_C,Polynomial.coe_C]
  exact hcoeff.symm

end BinomialIntegral

/- # Specialization at sufficiently large primes -/
namespace BinomialIntegral
open PowerSeries

lemma large_primes (T : Subalgebra ℤ ℚ) (hT : T.FG) :
    ∃ N : ℕ, ∀ p > N, p.Prime →
    ∃ (K : Type) (_ : Field K) (_ : CharP K p), Nonempty (T →+* K) := by
  obtain ⟨d,hd,h⟩ := LamLittDilation.denominators hT
  refine ⟨d,fun p hp hpr => ?_⟩
  have hneq : Ideal.span {(p : T)} ≠ ⊤ := by
    rw [Ne,Ideal.span_singleton_eq_top]
    intro hu
    let x : T := ↑hu.unit⁻¹
    have hx : (p : ℚ) * (x : ℚ) = 1 := by
      have hi : (p : T) * x = 1 := hu.mul_val_inv
      have e := congrArg T.val hi
      rw [map_mul,map_one,map_natCast] at e
      exact e
    obtain ⟨k,hk⟩ := h _ x.property
    have hx' : (x : ℚ) = 1 / p := by
      rw [eq_div_iff (by exact_mod_cast hpr.ne_zero),mul_comm,hx]
    rw [hx',one_div,Rat.inv_natCast_den_of_pos hpr.pos] at hk
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) (hpr.dvd_of_dvd_pow hk)).not_gt hp
  obtain ⟨m,hm,hle⟩ := Ideal.exists_le_maximal _ hneq
  let := Ideal.Quotient.field m
  have hc : CharP (T ⧸ m) p := by
    apply (CharP.charP_iff_prime_eq_zero hpr).mpr
    rw [← map_natCast (Ideal.Quotient.mk m) p,Ideal.Quotient.eq_zero_iff_mem]
    exact hle (Ideal.subset_span (Set.mem_singleton _))
  exact ⟨_,inferInstance,hc,⟨Ideal.Quotient.mk m⟩⟩

lemma map_deriv {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B)
    (f : PowerSeries A) :
    map φ (derivative A f) = derivative B (map φ f) := by
  ext k
  rw [coeff_map,coeff_derivative,coeff_derivative,coeff_map,map_mul,map_add,map_one,map_natCast]

lemma mod_exp {T : Subalgebra ℤ ℚ} {K : Type} [Field K] {p : ℕ} [CharP K p]
    (φ : T →+* K) (r : T) (D m : ℕ) (A : ℤ)
    (hr : (r : ℚ) * D = A) (hd : 0 < D) (hd' : D < p)
    (hm : (p : ℤ) ∣ (m : ℤ) * D - A) : φ r = (m : K) := by
  have hD : (D : K) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff K p]
    exact fun h => (Nat.le_of_dvd hd h).not_gt hd'
  have hrt : r * D = (A : T) := by apply Subtype.ext; exact_mod_cast hr
  have e := congrArg φ hrt
  rw [map_mul,map_intCast,map_natCast] at e
  apply mul_right_cancel₀ hD
  rw [e,eq_comm,← sub_eq_zero]
  obtain ⟨k,hk⟩ := hm
  have he := congrArg (fun x : ℤ => (x : K)) hk
  push_cast at he
  rwa [CharP.cast_eq_zero K p,zero_mul] at he

lemma nonzero_mod {T : Subalgebra ℤ ℚ} {K : Type} [Field K]
    (φ : T →+* K) (x : T) (hx : (x : ℚ) ≠ 0) (hi : (x : ℚ)⁻¹ ∈ T) : φ x ≠ 0 := by
  let y : T := ⟨_,hi⟩
  have he : x*y = 1 := Subtype.ext (mul_inv_cancel₀ hx)
  exact left_ne_zero_of_mul (show φ x * φ y ≠ 0 by rw [← map_mul,he,map_one]; exact one_ne_zero)

lemma specialize (s : PowerSeries ℚ) (a b r t : ℚ)
    (hg : ∃ T : Subalgebra ℤ ℚ, T.FG ∧ ∀ k, coeff k s ∈ T)
    (hab : b ≠ a) (h0 : constantCoeff (derivative ℚ s) ≠ 0)
    (he : let u := derivative ℚ s
          derivative ℚ u * ((X+C a)*(X+C b)) = u * (C r * (X+C b) + C t * (X+C a))) :
    ∃ N : ℕ, ∀ p > N, p.Prime →
      ∃ (K : Type) (_ : Field K) (_ : CharP K p) (v : PowerSeries K) (x y : K)
        (T : Subalgebra ℤ ℚ) (φ : T →+* K) (r' t' : T),
        (r' : ℚ) = r ∧ (t' : ℚ) = t ∧ y ≠ x ∧ constantCoeff (derivative K v) ≠ 0 ∧
        derivative K (derivative K v) * ((X+C x)*(X+C y)) =
          derivative K v * (C (φ r') * (X+C y) + C (φ t') * (X+C x)) := by
  obtain ⟨A,hA,ha⟩ := hg
  let U : Set ℚ := {a,b,r,t,(b-a)⁻¹,(constantCoeff (derivative ℚ s))⁻¹}
  let T := A ⊔ Algebra.adjoin ℤ U
  have hT : T.FG := hA.sup (Subalgebra.fg_def.mpr ⟨U,by simp [U],rfl⟩)
  have sub : U ⊆ T := fun x hx => (show Algebra.adjoin ℤ U ≤ T from le_sup_right)
    (Algebra.subset_adjoin hx)
  let x : T := ⟨a,sub (by simp [U])⟩
  let y : T := ⟨b,sub (by simp [U])⟩
  let r' : T := ⟨r,sub (by simp [U])⟩
  let t' : T := ⟨t,sub (by simp [U])⟩
  let S : PowerSeries T := mk fun n => ⟨coeff n s,(show A ≤ T from le_sup_left) (ha n)⟩
  let ψ := T.val.toRingHom
  have em : map ψ S = s := by ext k; simp [S,ψ]
  have eu : ψ (constantCoeff (derivative T S)) = constantCoeff (derivative ℚ s) := by
    rw [← coeff_zero_eq_constantCoeff,← coeff_map,map_deriv,em,coeff_zero_eq_constantCoeff]
  have ht : derivative T (derivative T S) * ((X+C x)*(X+C y)) =
      derivative T S * (C r' * (X+C y) + C t' * (X+C x)) := by
    apply map_injective ψ (fun _ _ h => Subtype.ext h)
    simp only [map_mul,map_deriv,map_add,map_X,map_C,em]
    exact he
  obtain ⟨N,hN⟩ := large_primes T hT
  refine ⟨N,fun p hp hpr => ?_⟩
  obtain ⟨K,hK,hc,⟨φ⟩⟩ := hN p hp hpr
  refine ⟨K,hK,hc,map φ S,φ x,φ y,T,φ,r',t',rfl,rfl,?_,?_,?_⟩
  · rw [← sub_ne_zero,← map_sub]
    exact nonzero_mod _ _ (sub_ne_zero.mpr hab) (sub (by change (b-a)⁻¹ ∈ U; simp [U]))
  · rw [← map_deriv,← coeff_zero_eq_constantCoeff,coeff_map,coeff_zero_eq_constantCoeff]
    apply nonzero_mod
    · change ψ (constantCoeff (derivative T S)) ≠ 0; rwa [eu]
    · change (ψ (constantCoeff (derivative T S)))⁻¹ ∈ T; rw [eu]; exact sub (by simp [U])
  · have e := congrArg (map φ) ht
    simp only [map_mul,map_deriv,map_add,map_X,map_C] at e
    exact e
end BinomialIntegral

/- # Prime classes detecting the two residues -/
namespace BinomialIntegral

lemma offsets (D A B : ℤ) (hD : 0 < D)
    (hA : D ∣ A → A < 0) (hB : D ∣ B → B < 0) :
    ∃ e u v : ℤ, (e = 1 ∨ e = -1) ∧
      0 < u ∧ u ≤ D ∧ (u = D → A < 0) ∧ D ∣ A+e*u ∧
      0 < v ∧ v ≤ D ∧ (v = D → B < 0) ∧ D ∣ B+e*v ∧ D ≤ u+v := by
  let u := A % D
  let v := B % D
  have ua : 0 ≤ u := Int.emod_nonneg _ (by omega)
  have vb : 0 ≤ v := Int.emod_nonneg _ (by omega)
  have ud : u < D := Int.emod_lt_of_pos _ hD
  have vd : v < D := Int.emod_lt_of_pos _ hD
  have hu : D ∣ A - u := ⟨A/D,by dsimp [u]; linarith [Int.emod_add_mul_ediv A D]⟩
  have hv : D ∣ B - v := ⟨B/D,by dsimp [v]; linarith [Int.emod_add_mul_ediv B D]⟩
  by_cases h : D ≤ u+v
  · refine ⟨-1,u,v,Or.inr rfl,by omega,by omega,by omega,?_,by omega,by omega,
      by omega,?_,h⟩
    · simpa [sub_eq_add_neg] using hu
    · simpa [sub_eq_add_neg] using hv
  refine ⟨1,D-u,D-v,Or.inl rfl,by omega,by omega,?_,?_,by omega,by omega,?_,?_,by omega⟩
  · intro he; apply hA; rwa [show u = 0 by omega,sub_zero] at hu
  · rw [one_mul,show A+(D-u) = A-u+D by ring]; exact dvd_add hu dvd_rfl
  · intro he; apply hB; rwa [show v = 0 by omega,sub_zero] at hv
  · rw [one_mul,show B+(D-v) = B-v+D by ring]; exact dvd_add hv dvd_rfl

lemma residue {D A e u p : ℤ} (hD : 0 < D) (hp : 0 < p) (ha : -p < A) (hb : A < p)
    (hu : 0 < u) (hud : u ≤ D) (heq : u = D → A < 0)
    (hc : D ∣ A + e*u) (hpe : D ∣ p-e) :
    ∃ m : ℕ, (m : ℤ) < p ∧ (m : ℤ)*D = A+p*u ∧ p ∣ (m : ℤ)*D-A := by
  have hdu : D ∣ A + p*u := by
    rw [show A+p*u = A+e*u + (p-e)*u by ring]
    exact dvd_add hc (dvd_mul_of_dvd_left hpe _)
  obtain ⟨m,hm⟩ := hdu
  have hpos : 0 ≤ m := by
    by_contra! h
    have h1 := mul_le_mul_of_nonneg_left (show 1 ≤ u by omega) hp.le
    nlinarith [mul_neg_of_pos_of_neg hD h]
  have hlt : m < p := by
    apply lt_of_mul_lt_mul_left _ hD.le
    rw [← hm]
    by_cases he : u = D
    · rw [he]; linarith [heq he]
    · have h1 := mul_le_mul_of_nonneg_left (show u+1 ≤ D by omega) hp.le
      linarith
  refine ⟨m.toNat,by omega,?_,?_⟩
  · rw [Int.toNat_of_nonneg hpos,mul_comm,← hm]
  · rw [Int.toNat_of_nonneg hpos,mul_comm,← hm,add_sub_cancel_left]; exact dvd_mul_right _ _

lemma choose_prime (D : ℕ) (A B : ℤ) (hD : 0 < D)
    (hA : (D : ℤ) ∣ A → A < 0) (hB : (D : ℤ) ∣ B → B < 0)
    (hS : (D : ℤ) ∣ A+B → -(D : ℤ) ≤ A+B) (N : ℕ) :
    ∃ p m n : ℕ, N < p ∧ D < p ∧ p.Prime ∧ m < p ∧ n < p ∧ p-1 ≤ m+n ∧
      (p : ℤ) ∣ (m : ℤ)*D-A ∧ (p : ℤ) ∣ (n : ℤ)*D-B := by
  have hd : (0 : ℤ) < D := by omega
  obtain ⟨e,u,v,he,hu,hud,hau,htu,hv,hvd,hbv,htv,hs⟩ := offsets D A B hd hA hB
  have : NeZero D := ⟨hD.ne'⟩
  have he' : IsUnit (e : ZMod D) := by rcases he with rfl|rfl <;> simp
  obtain ⟨p,hp,hpr,hpe⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod he' (N+D+A.natAbs+B.natAbs)
  have hp' : (D : ℤ) ∣ (p : ℤ)-e := by
    apply Int.modEq_iff_dvd.mp
    rw [← ZMod.intCast_eq_intCast_iff,Int.cast_natCast]; exact hpe.symm
  obtain ⟨m,hm,hm',hm''⟩ := residue hd (show (0 : ℤ) < p by omega)
    (by omega : -(p : ℤ) < A) (by omega) hu hud hau htu hp'
  obtain ⟨n,hn,hn',hn''⟩ := residue hd (show (0 : ℤ) < p by omega)
    (by omega : -(p : ℤ) < B) (by omega) hv hvd hbv htv hp'
  refine ⟨p,m,n,by omega,by omega,hpr,by omega,by omega,?_,hm'',hn''⟩
  suffices (p : ℤ)-1 ≤ (m : ℤ)+n by omega
  apply le_of_mul_le_mul_right _ hd
  by_cases h : (D : ℤ) = u+v
  · have ht := dvd_add htu htv
    rw [show A+e*u+(B+e*v) = A+B+e*D by rw [h];ring] at ht
    have := hS ((dvd_add_left (dvd_mul_left (D : ℤ) e)).mp ht)
    nlinarith [congrArg ((p : ℤ) * ·) h]
  · have hh := mul_le_mul_of_nonneg_left (show (D : ℤ)+1 ≤ u+v by omega)
      (show (0 : ℤ) ≤ p by omega)
    linarith [show -(p : ℤ) < A+B by omega]
end BinomialIntegral

/- # Necessary integer exponent at one of the three singular points -/
namespace BinomialIntegral
open PowerSeries

lemma classify (s : PowerSeries ℚ) (a b r t : ℚ)
    (hg : ∃ T : Subalgebra ℤ ℚ, T.FG ∧ ∀ k, coeff k s ∈ T)
    (hab : b ≠ a) (h0 : constantCoeff (derivative ℚ s) ≠ 0)
    (he : let u := derivative ℚ s
          derivative ℚ u * ((X+C a)*(X+C b)) = u * (C r * (X+C b) + C t * (X+C a))) :
    (∃ n : ℕ, r = n) ∨ (∃ n : ℕ, t = n) ∨ (∃ n : ℕ, r+t = -(n : ℚ)-2) := by
  obtain ⟨N,hN⟩ := specialize s a b r t hg hab h0 he
  let D := r.den*t.den
  let A := r.num*(t.den : ℤ)
  let B := t.num*(r.den : ℤ)
  have hd : 0 < D := Nat.mul_pos r.den_pos t.den_pos
  have hD : (D : ℚ) ≠ 0 := by positivity
  have hA : r * D = A := by
    dsimp only [D,A]; push_cast; rw [← mul_assoc,Rat.mul_den_eq_num]
  have hB : t * D = B := by
    dsimp only [D,B]; push_cast; rw [mul_comm (r.den : ℚ),← mul_assoc,Rat.mul_den_eq_num]
  have pos {x : ℚ} {y : ℤ} (hx : x*D = y) (h : ¬ ∃ n : ℕ, x = n)
      (hdv : (D : ℤ) ∣ y) : y < 0 := by
    obtain ⟨k,rfl⟩ := hdv
    by_contra! hh
    have hk : 0 ≤ k := nonneg_of_mul_nonneg_right hh (by omega)
    apply h
    refine ⟨k.toNat,mul_right_cancel₀ hD ?_⟩
    rw [hx,Int.cast_mul,Int.cast_natCast,mul_comm]
    have ek : (k : ℚ) = (k.toNat : ℚ) := by exact_mod_cast (Int.toNat_of_nonneg hk).symm
    rw [ek]
  by_contra hc
  rw [not_or,not_or] at hc
  have hs (h : (D : ℤ) ∣ A+B) : -(D : ℤ) ≤ A+B := by
    obtain ⟨k,hk⟩ := h
    by_contra! hi
    have hk' : k < -1 := by
      apply lt_of_mul_lt_mul_left _ (show (0 : ℤ) ≤ D by omega)
      rw [← hk,mul_neg_one]; exact hi
    apply hc.2.2
    refine ⟨(-k-2).toNat,mul_right_cancel₀ hD ?_⟩
    have e : (k : ℚ) = -↑(-k-2).toNat - 2 := by
      have : k = -(((-k-2).toNat : ℕ) : ℤ) - 2 := by omega
      exact_mod_cast this
    rw [add_mul,hA,hB,← Int.cast_add,hk,Int.cast_mul,Int.cast_natCast,e,mul_comm]
  obtain ⟨p,m,n,hp,hpd,hpr,hm,hn,hsm,hma,hnb⟩ :=
    choose_prime D A B hd (pos hA hc.1) (pos hB hc.2.1) hs N
  obtain ⟨K,hK,hp',v,x,y,T,φ,r',t',hr,ht,hxy,hv,heq⟩ := hN p hp hpr
  rw [mod_exp φ r' D m A (by rwa [hr]) hd hpd hma,
      mod_exp φ t' D n B (by rwa [ht]) hd hpd hnb,map_natCast,map_natCast] at heq
  exact char_obstruction hpr x y hxy m n hm hn hsm v hv heq
end BinomialIntegral

/- # Algebraic solutions of a logarithmic equation with two poles -/
namespace BinomialIntegral
open PowerSeries
abbrev Alg (x : PowerSeries ℚ) := IsAlgebraic (Polynomial ℚ) x
noncomputable abbrev lin (a : ℚ) : PowerSeries ℚ := X+C a
def Form (a b r t : ℚ) (u : PowerSeries ℚ) : Prop :=
  derivative ℚ u * (lin a*lin b) = u * (C r * lin b + C t * lin a)

lemma alg_coe (p : Polynomial ℚ) : Alg (p : PowerSeries ℚ) := by
  simpa [PowerSeries.algebraMap_apply'] using (isAlgebraic_algebraMap (A := PowerSeries ℚ) p)

lemma alg_lin (a : ℚ) : Alg (lin a) := by
  have h := alg_coe (Polynomial.X + Polynomial.C a)
  rw [Polynomial.coe_add,Polynomial.coe_X,Polynomial.coe_C] at h
  exact h

lemma alg_C (a : ℚ) : Alg (C a) := by
  simpa only [Polynomial.coe_C] using alg_coe (Polynomial.C a)

lemma alg_inv {u : PowerSeries ℚ} (h : Alg u) (h0 : constantCoeff u ≠ 0) : Alg u⁻¹ := by
  have e := PowerSeries.mul_inv_cancel u h0
  let : Invertible u := ⟨u⁻¹,by rw [mul_comm,e],e⟩
  exact h.invOf

lemma alg_frac {u : PowerSeries ℚ} {P Q : Polynomial ℚ} (hq : Q.coeff 0 ≠ 0)
    (he : u * ↑Q = ↑P) : Alg u := by
  have h : constantCoeff (Q : PowerSeries ℚ) ≠ 0 := by rwa [Polynomial.constantCoeff_coe]
  have hh := (alg_coe P).mul (alg_inv (alg_coe Q) h)
  rwa [← he,mul_assoc,PowerSeries.mul_inv_cancel _ h,mul_one] at hh

variable {a b r t : ℚ} {u : PowerSeries ℚ}

lemma Form.mul {r' t' : ℚ} {v : PowerSeries ℚ} (h : Form a b r t u) (g : Form a b r' t' v) :
    Form a b (r+r') (t+t') (u*v) := by
  unfold Form at *
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_add]
  linear_combination v*h + u*g

lemma Form.pow (h : Form a b r t u) (n : ℕ) : Form a b (n*r) (n*t) (u^n) := by
  induction n with
  | zero => simp [Form]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,add_mul,one_mul,one_mul,pow_succ]
    exact ih.mul h

lemma form_left (a b : ℚ) : Form a b 1 0 (lin a) := by simp [Form,lin]
lemma form_right (a b : ℚ) : Form a b 0 1 (lin b) := by simp [Form,lin,mul_comm]

lemma Form.scale (h : Form a b r t u) (k : ℚ) : Form a b r t (C k*u) := by
  unfold Form at *
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,derivative_C,mul_zero,add_zero,mul_assoc,
    h,mul_assoc]

lemma Form.unique {v : PowerSeries ℚ} (h : Form a b r t u) (g : Form a b r t v)
    (ha : a ≠ 0) (hb : b ≠ 0) (h0 : constantCoeff u = constantCoeff v) : u = v := by
  have hc : constantCoeff (lin a * lin b) ≠ 0 := by simp [lin,ha,hb]
  have eq {w} (e : Form a b r t w) :
      derivative ℚ w = w * ((C r*lin b+C t*lin a) * (lin a*lin b)⁻¹) := by
    unfold Form at e
    rw [← mul_assoc,← e,mul_assoc,PowerSeries.mul_inv_cancel _ hc,mul_one]
  exact RankOne.same_solution (eq h) (eq g) h0

lemma integer_form (h : Form a b r t u) (ha : a ≠ 0) (hb : b ≠ 0) (i j : ℤ)
    (hr : r = i) (ht : t = j) :
    ∃ P Q : Polynomial ℚ, Q.coeff 0 ≠ 0 ∧ u * ↑Q = ↑P := by
  let F (m n : ℕ) := (Polynomial.X+Polynomial.C a)^m * (Polynomial.X+Polynomial.C b)^n
  have e (m n : ℕ) : (F m n : PowerSeries ℚ) = lin a^m * lin b^n := by simp [F,lin]
  have hF (m n : ℕ) : Form a b m n (F m n) := by
    rw [e]
    simpa using ((form_left a b).pow m).mul ((form_right a b).pow n)
  let P := F i.toNat j.toNat
  let Q := F (-i).toNat (-j).toNat
  have hc (m n : ℕ) : constantCoeff (F m n : PowerSeries ℚ) ≠ 0 := by
    rw [e]; simp [lin,ha,hb]
  let k := constantCoeff (u * (Q : PowerSeries ℚ)) / constantCoeff (P : PowerSeries ℚ)
  refine ⟨Polynomial.C k * P,Q,by rw [← Polynomial.constantCoeff_coe];exact hc _ _,?_⟩
  rw [Polynomial.coe_mul (Polynomial.C k) P,Polynomial.coe_C]
  have add (z : ℤ) : (z : ℚ) + (-z).toNat = z.toNat := by
    exact_mod_cast (show z + (((-z).toNat : ℕ) : ℤ) = z.toNat by omega)
  have hv := h.mul (hF (-i).toNat (-j).toNat)
  rw [hr,ht,add,add] at hv
  apply hv.unique ((hF _ _).scale k) ha hb
  rw [map_mul constantCoeff (C k),constantCoeff_C]
  exact (div_mul_cancel₀ _ (hc _ _)).symm

lemma Form.alg (h : Form a b r t u) (ha : a ≠ 0) (hb : b ≠ 0) : Alg u := by
  let D := r.den*t.den
  have hd : 0 < D := Nat.mul_pos r.den_pos t.den_pos
  obtain ⟨P,Q,hq,he⟩ := integer_form (h.pow D) ha hb
    (r.num*t.den) (t.num*r.den) (by dsimp [D]; push_cast; rw [← Rat.mul_den_eq_num];ring)
    (by dsimp [D]; push_cast; rw [← Rat.mul_den_eq_num];ring)
  exact IsAlgebraic.of_pow hd (alg_frac hq he)
end BinomialIntegral

/- # Algebraic primitives by rational contiguous relations -/
namespace BinomialIntegral
open PowerSeries
variable {a b r t : ℚ} {u : PowerSeries ℚ}

def Exact (u : PowerSeries ℚ) : Prop := ∃ v, Alg v ∧ derivative ℚ v = u

lemma Exact.add {v : PowerSeries ℚ} (h : Exact u) (g : Exact v) : Exact (u+v) := by
  obtain ⟨w,hw,rfl⟩ := h
  obtain ⟨z,hz,rfl⟩ := g
  exact ⟨w+z,hw.add hz,map_add _ _ _⟩

lemma Exact.scale (c : ℚ) (h : Exact u) : Exact (C c*u) := by
  obtain ⟨w,hw,rfl⟩ := h
  refine ⟨C c*w,(alg_C c).mul hw,?_⟩
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,derivative_C,mul_zero,add_zero]

lemma Exact.unscale {c : ℚ} (hc : c ≠ 0) (h : Exact (C c*u)) : Exact u := by
  have h' := h.scale c⁻¹
  rwa [← mul_assoc,← map_mul,inv_mul_cancel₀ hc,map_one,one_mul] at h'

lemma Exact.sub {v : PowerSeries ℚ} (h : Exact u) (g : Exact v) : Exact (u-v) := by
  simpa [sub_eq_add_neg] using h.add (g.scale (-1))

lemma lin_ne (a : ℚ) : lin a ≠ 0 := by
  have h : derivative ℚ (lin a) = 1 := by simp [lin]
  intro e
  simp [e] at h

lemma Form.step (h : Form a b r t u) (ha : a ≠ 0) (hb : b ≠ 0) :
    Exact (C (r+t+2)*(lin a*u) + C ((r+1)*(b-a))*u) := by
  refine ⟨(lin a*lin b)*u,((alg_lin a).mul (alg_lin b)).mul (h.alg ha hb),?_⟩
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm _ (derivative ℚ u),
    show derivative ℚ u * _ = _ from h, Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  simp only [lin,map_add,map_mul,map_sub,map_ofNat,map_one,derivative_C,derivative_X]
  ring

lemma Form.up (h : Form a b r t u) : Form a b (r+1) t (lin a*u) := by
  simpa only [zero_add,add_comm 1 r] using (form_left a b).mul h

lemma Form.down (h : Form a b (r+1) t u) (ha : a ≠ 0) :
    ∃ v : PowerSeries ℚ, u = lin a * v ∧ Form a b r t v := by
  let v := (lin a)⁻¹*u
  have hv : u = lin a * v := by
    unfold v
    rw [← mul_assoc,PowerSeries.mul_inv_cancel _ (by simp [lin,ha]),one_mul]
  refine ⟨v,hv,?_⟩
  unfold Form at *
  rw [hv,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
      show derivative ℚ (lin a) = 1 by simp [lin],map_add,map_one] at h
  apply mul_left_cancel₀ (lin_ne a)
  linear_combination h

lemma form_nat (ha : a ≠ 0) (hb : b ≠ 0) (ht : ∀ j : ℤ, t ≠ j)
    (n : ℕ) (h : Form a b n t u) : Exact u := by
  induction n generalizing u with
  | zero =>
    simp only [Form,Nat.cast_zero,map_zero,zero_mul,zero_add] at h
    have e : derivative ℚ u * lin b = u * C t := by
      apply mul_left_cancel₀ (lin_ne a)
      linear_combination h
    have hc : t+1 ≠ 0 := by
      intro h0
      apply ht (-1)
      push_cast; linarith
    apply Exact.unscale hc
    have hf : Form a b 0 t u := by simpa only [Form,map_zero,zero_mul,zero_add] using h
    refine ⟨lin b*u,(alg_lin b).mul (hf.alg ha hb),?_⟩
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm _ (derivative ℚ u),e,
      show derivative ℚ (lin b) = 1 by simp [lin],map_add,map_one]
    ring
  | succ n ih =>
    rw [Nat.cast_succ] at h
    obtain ⟨v,hv,hf⟩ := h.down ha
    have he := (hf.step ha hb).sub ((ih hf).scale (((n:ℚ)+1)*(b-a)))
    rw [add_sub_cancel_right,← hv] at he
    refine Exact.unscale (fun h0 => ht (-(n:ℤ)-2) ?_) he
    push_cast
    linarith

lemma form_infty (ha : a ≠ 0) (hb : b ≠ 0) (hab : b ≠ a)
    (hr : ∀ j : ℤ, r ≠ j) (n : ℕ) (he : r+t = -(n : ℚ)-2)
    (h : Form a b r t u) : Exact u := by
  induction n generalizing u r with
  | zero =>
    have hv := h.step ha hb
    rw [show r+t+2 = 0 by push_cast at he;linarith,map_zero,zero_mul,zero_add] at hv
    refine Exact.unscale (mul_ne_zero ?_ (sub_ne_zero.mpr hab)) hv
    intro e; apply hr (-1); push_cast; linarith
  | succ n ih =>
    have hr' : ∀ j : ℤ, r+1 ≠ j := by
      intro j ej; apply hr (j-1); push_cast;linarith
    have hg := ih hr' (by push_cast at he;linarith) h.up
    have hv := (h.step ha hb).sub (hg.scale (r+t+2))
    rw [add_sub_cancel_left] at hv
    refine Exact.unscale (mul_ne_zero ?_ (sub_ne_zero.mpr hab)) hv
    intro e; apply hr (-1); push_cast; linarith
end BinomialIntegral

/- # The globally bounded case of the incomplete beta integral -/
namespace BinomialIntegral
open PowerSeries
variable {a b r t : ℚ} {s u : PowerSeries ℚ}

lemma Form.swap (h : Form a b r t u) : Form b a t r u := by
  unfold Form at *
  rwa [mul_comm (lin b),add_comm]

lemma exact_alg (h : Exact (derivative ℚ s)) : Alg s := by
  obtain ⟨w,hw,he⟩ := h
  have e : s = w + C (constantCoeff s-constantCoeff w) := by
    apply derivative.ext
    · rw [map_add,derivative_C,add_zero,he]
    · rw [map_add,constantCoeff_C];ring
  rw [e]
  exact hw.add (alg_C _)

theorem algebraic_integral (hg : ∃ T : Subalgebra ℤ ℚ, T.FG ∧ ∀ k, coeff k s ∈ T)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : b ≠ a)
    (h0 : constantCoeff (derivative ℚ s) ≠ 0)
    (he : Form a b r t (derivative ℚ s)) : Alg s := by
  by_cases hint : ∃ i j : ℤ, r = i ∧ t = j
  · obtain ⟨i,j,hi,hj⟩ := hint
    obtain ⟨P,Q,hq,hpq⟩ := integer_form he ha hb i j hi hj
    obtain ⟨U,V,hv,huv⟩ := ArithmeticIntegration.rational_primitive s P Q hg hpq hq
    exact alg_frac hv huv
  apply exact_alg
  rcases classify s a b r t hg hab h0 he with ⟨n,h⟩ | ⟨n,h⟩ | ⟨n,h⟩
  · subst r
    exact form_nat ha hb (fun j hj => hint ⟨n,j,by simp,hj⟩) n he
  · subst t
    exact form_nat hb ha (fun i hi => hint ⟨i,n,hi,by simp⟩) n he.swap
  · refine form_infty ha hb hab ?_ n h he
    intro j hj
    exact hint ⟨j,-(n:ℤ)-2-j,hj,by push_cast;linarith⟩

end BinomialIntegral

/- # Algebraic relations under reparametrization -/
namespace BinomialIntegral
open PowerSeries

lemma alg_eval {u : PowerSeries ℚ} (h : Alg u) (p : Polynomial ℚ) :
    Alg (Polynomial.aeval u p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add];exact hp.add hq
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,Polynomial.aeval_X,
      Polynomial.aeval_C]
    exact (alg_C c).mul (h.pow n)

lemma alg_comp {u s : PowerSeries ℚ} (hu : constantCoeff u = 0)
    (h : Alg u) (hs : constantCoeff s = 0) (e : subst s u = X)
    {v : PowerSeries ℚ} (hv : Alg v) : Alg (subst u v) := by
  have hh : HasSubst u := HasSubst.of_constantCoeff_zero hu
  let B := Subalgebra.algebraicClosure (Polynomial ℚ) (PowerSeries ℚ)
  let σ : Polynomial ℚ →+* B := (Polynomial.aeval u : Polynomial ℚ →ₐ[ℚ] PowerSeries ℚ).toRingHom.codRestrict
    B.toSubring (alg_eval h)
  have inj : Function.Injective σ := by
    intro p q h'
    have he : Polynomial.aeval u p = Polynomial.aeval u q :=
      congrArg (fun b : B => b.val) h'
    apply Polynomial.coe_injective ℚ
    rw [← ArithmeticIntegration.transport s u hs e,← ArithmeticIntegration.transport s u hs e,he]
  obtain ⟨P,hP,hz⟩ := hv
  refine IsAlgebraic.restrictScalars (Polynomial ℚ) (S := ↥B) ?_
  refine ⟨P.map σ, ?_,?_⟩
  · rw [← Polynomial.map_zero (f := σ)]
    exact (Polynomial.map_injective σ inj).ne hP
  let φ : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ := substAlgHom hh
  have eqφ : ⇑φ = subst u := coe_substAlgHom hh
  have hc (p : Polynomial ℚ) :
      algebraMap B (PowerSeries ℚ) (σ p) = φ (algebraMap (Polynomial ℚ) (PowerSeries ℚ) p) := by
    change Polynomial.aeval u p = substAlgHom hh _
    rw [show algebraMap (Polynomial ℚ) (PowerSeries ℚ) p = (p : PowerSeries ℚ) by
      simp [PowerSeries.algebraMap_apply'], substAlgHom_coe]
  have ev (F : Polynomial (Polynomial ℚ)) :
      Polynomial.aeval (φ v) (F.map σ) = φ (Polynomial.aeval v F) := by
    induction F using Polynomial.induction_on' with
    | add p q hp hq => rw [Polynomial.map_add,map_add,map_add,hp,hq,map_add]
    | monomial n c =>
      simp only [← Polynomial.C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_pow,
        Polynomial.map_X,Polynomial.map_C,map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X,hc]
  rw [← eqφ,ev,hz,map_zero]

lemma as_bivariate (y : PowerSeries ℚ) (P : Polynomial (Polynomial ℚ)) :
    Polynomial.aeval y P = Polynomial.aevalAeval X y P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,hp,hq]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_mul,map_pow,map_pow,
      Polynomial.aeval_X,Polynomial.aevalAeval_Y, Polynomial.aeval_C,Polynomial.aevalAeval_C]
    congr 1
    simp only [PowerSeries.algebraMap_apply',Algebra.algebraMap_self,PowerSeries.map_id,id_eq]
    induction c using Polynomial.induction_on' with
    | add a b ha hb => rw [Polynomial.coe_add,map_add,ha,hb]
    | monomial m a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial,Polynomial.coe_mul,Polynomial.coe_pow,
        Polynomial.coe_C,Polynomial.coe_X,map_mul,map_pow,Polynomial.aeval_X,Polynomial.aeval_C]
      rfl

lemma subst_bivariate (φ : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ) (x y : PowerSeries ℚ)
    (P : Polynomial (Polynomial ℚ)) :
    φ (Polynomial.aevalAeval x y P) = Polynomial.aevalAeval (φ x) (φ y) P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
  | monomial n c =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,
      Polynomial.aevalAeval_C,Polynomial.aevalAeval_Y,Polynomial.aeval_algHom_apply]

lemma reversion_algebraic {s u : PowerSeries ℚ} (hu : constantCoeff u = 0)
    (he : subst u s = X) (ha : IsAlgebraic (Polynomial ℚ) s) :
    IsAlgebraic (Polynomial ℚ) u := by
  obtain ⟨P,hp,hz⟩ := ha
  have hh : HasSubst u := HasSubst.of_constantCoeff_zero hu
  let φ : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ := substAlgHom hh
  have hφ : φ s = X := by rw [show ⇑φ = subst u from coe_substAlgHom hh,he]
  have hX : φ X = u := substAlgHom_X hh
  refine ⟨Polynomial.Bivariate.swap P, (map_ne_zero_iff _ (Polynomial.Bivariate.swap.injective)).mpr hp,?_⟩
  rw [as_bivariate,Polynomial.Bivariate.aevalAeval_swap,← hφ,← hX,
    subst_bivariate φ X s P |>.symm,← as_bivariate,hz,map_zero]

end BinomialIntegral

/- # Elimination of an exponential factor -/
namespace BinomialIntegral
open PowerSeries ArithmeticIntegration

def Good (u : PowerSeries ℚ) := ∃ T : Subalgebra ℤ ℚ, T.FG ∧ ∀ k, coeff k u ∈ T

lemma Good.deriv {u} (h : Good u) : Good (derivative ℚ u) := by
  obtain ⟨A,hA,ha⟩ := h
  refine ⟨A,hA,fun n => ?_⟩
  rw [coeff_derivative]
  exact A.mul_mem (ha _) (A.add_mem (A.natCast_mem _) (one_mem _))

lemma no_exp {v : PowerSeries ℚ} (hg : Good v) (h0 : constantCoeff v ≠ 0)
    (c : ℚ) (he : derivative ℚ v = C c*v) : c = 0 := by
  by_contra hc
  obtain ⟨A,hA,ha⟩ := hg
  let S : Set ℚ := {c⁻¹,(constantCoeff v)⁻¹}
  let T := A ⊔ Algebra.adjoin ℤ S
  have sub : S ⊆ T := fun x hx => (show Algebra.adjoin ℤ S ≤ T from le_sup_right)
    (Algebra.subset_adjoin hx)
  have eq (n : ℕ) : (n.factorial : ℚ) * coeff n v = c^n * constantCoeff v := by
    induction n with
    | zero => simp
    | succ n ih =>
      have e := congrArg (coeff n) he
      rw [coeff_derivative,coeff_C_mul] at e
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
      linear_combination (n.factorial : ℚ)*e+c*ih
  apply missing_inverse T (hA.sup (Subalgebra.fg_def.mpr ⟨S,by simp [S],rfl⟩))
  intro n
  have hfac : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have h := T.mul_mem (T.mul_mem (T.natCast_mem n.factorial)
    ((show A ≤ T from le_sup_left) (ha (n+1))))
    (T.mul_mem (T.pow_mem (show c⁻¹ ∈ T from sub (by simp [S])) (n+1))
      (show (constantCoeff v)⁻¹ ∈ T from sub (by simp [S])))
  convert h using 1
  have e := eq (n+1)
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ] at e
  rw [inv_pow]
  field_simp
  linear_combination -e

lemma no_extra {u : PowerSeries ℚ} (hg : Good u) (h0 : constantCoeff u ≠ 0)
    (r c : ℚ) (he : derivative ℚ u * lin 1 = u * (C r + C c * lin 1)) :
    c = 0 := by
  let x := lin 1
  have hx : constantCoeff x = 1 := by simp [x,lin]
  have dx : derivative ℚ x = 1 := by simp [x,lin]
  have hh := PowerSeries.mul_inv_cancel x (by simp [hx])
  let L := x⁻¹
  have hd : derivative ℚ u = u * (C r * L + C c) := by
    change derivative ℚ u * x = u * (C r + C c * x) at he
    rw [← mul_one (derivative ℚ u),← hh,← mul_assoc,he,mul_assoc,add_mul,
      mul_assoc (C c),hh,mul_one]
  have hl : derivative ℚ L = L * (-L) := by
    dsimp only [L]
    rw [Derivation.leibniz_of_mul_eq_one _ (PowerSeries.inv_mul_cancel x (by simp [hx])),
      smul_eq_mul,dx]
    ring
  have aux (v w : PowerSeries ℚ) (hv : derivative ℚ v = v*w) (n : ℕ) :
      derivative ℚ (v^n) = v^n * (n*w) := by
    cases n with
    | zero => simp
    | succ n =>
      rw [derivative_pow,Nat.succ_sub_one,hv,pow_succ]; ring
  let m := r.num.toNat
  let n := (-r.num).toNat
  let v := u^r.den * x^n * L^m
  have hv : Good v := by
    obtain ⟨S,hS⟩ := good_algebra
    have gx : Good x := by
      refine ⟨⊥,Subalgebra.fg_bot,fun k => ?_⟩
      simp only [x, lin,map_add,coeff_C,coeff_X]; apply Subalgebra.add_mem <;> split <;> simp
    exact (hS v).mp (S.mul_mem (S.mul_mem (S.pow_mem ((hS u).mpr hg) _)
      (S.pow_mem ((hS x).mpr gx) _)) (S.pow_mem ((hS L).mpr (fg_inv gx)) _))
  have hv0 : constantCoeff v ≠ 0 := by
    simp [v,L,hx,constantCoeff_inv,h0]
  have hx' : derivative ℚ x = x * L := dx.trans hh.symm
  have e : derivative ℚ v = C (r.den*c) * v := by
    have hr : (r.den : PowerSeries ℚ) * C r = (m : PowerSeries ℚ)-n := by
      rw [← map_natCast C,← map_mul,mul_comm,Rat.mul_den_eq_num,map_intCast]
      rw [← Int.cast_natCast,← Int.cast_natCast (R := PowerSeries ℚ) n,← Int.cast_sub,Int.toNat_sub_toNat_neg]
    dsimp only [v]
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
      aux u _ hd,aux x _ hx',aux L _ hl,map_mul,map_natCast]
    linear_combination u^r.den*x^n*L^m*L*hr
  exact (mul_eq_zero.mp (no_exp hv hv0 _ e)).resolve_left (by exact_mod_cast r.den_ne_zero)
end BinomialIntegral

/- # Differential of the inverse ratio -/
namespace BinomialIntegral
open PowerSeries

lemma inv_eq (s V : PowerSeries ℚ) (α β c d : ℚ)
    (hi : derivative ℚ s * (lin 1 * (C α * lin 1 + C β)) * V = 1)
    (hd : derivative ℚ V = V^2 * (C c * lin 1 + C d) * derivative ℚ s) :
    let u := derivative ℚ s
    derivative ℚ u * (lin 1 * (C α * lin 1 + C β)) =
      u * (-(C α * lin 1 + C β + C α * lin 1 + (C c * lin 1 + C d))) := by
  let u := derivative ℚ s
  let H := C α * lin 1 + C β
  let J := C c * lin 1 + C d
  have hx : derivative ℚ (lin 1) = 1 := by simp [lin]
  have dh : derivative ℚ H = C α := by
    unfold H
    rw [map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,hx,derivative_C,derivative_C]
    ring
  change u * (lin 1 * H) * V = 1 at hi
  change derivative ℚ V = V^2 * J * u at hd
  have he := congrArg (derivative ℚ) hi
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
    Derivation.leibniz,smul_eq_mul,smul_eq_mul,hx,dh,hd,
    show derivative ℚ 1 = 0 by simp] at he
  have hn : V ≠ 0 := by intro h;rw [h,mul_zero] at hi; exact zero_ne_one hi
  apply mul_right_cancel₀ hn
  change derivative ℚ u * (lin 1 * H) * V = u * (-(H+C α*lin 1+J)) * V
  linear_combination he - u*V*J*hi

lemma split_eq (s : PowerSeries ℚ) (α β c d : ℚ) (hb : β ≠ 0) (ha : α+β ≠ 0)
    (hg : Good s) (h0 : constantCoeff (derivative ℚ s) ≠ 0)
    (he : let u := derivative ℚ s
          derivative ℚ u * (lin 1 * (C α * lin 1 + C β)) =
          u * (-(C α * lin 1 + C β + C α * lin 1 + (C c * lin 1 + C d)))) :
    Alg s ∧ Alg (derivative ℚ s) := by
  let u := derivative ℚ s
  change derivative ℚ u * _ = u * _ at he
  by_cases hα : α = 0
  · subst α
    let r := -1-d/β
    let t := -c/β
    have er : β*r = -(β+d) := by unfold r;field_simp;ring
    have et : β*t = -c := by unfold t;field_simp
    have eq : derivative ℚ u * lin 1 = u * (C r + C t * lin 1) := by
      apply mul_left_cancel₀ (show C β ≠ (0 : PowerSeries ℚ) by simpa using hb)
      have er' := congrArg (C (R := ℚ)) er
      have et' := congrArg (C (R := ℚ)) et
      simp only [map_mul,map_neg,map_add] at er' et'
      rw [map_zero] at he
      linear_combination he - u * er' - u * lin 1 * et'
    have ez := no_extra hg.deriv h0 r t eq
    rw [ez,map_zero,zero_mul,add_zero] at eq
    have hf : Form 1 2 r 0 u := by
      unfold Form
      rw [map_zero,zero_mul,add_zero]
      linear_combination lin 2 * eq
    exact ⟨algebraic_integral hg one_ne_zero (by norm_num) (by norm_num) h0 hf,
      hf.alg one_ne_zero (by norm_num)⟩
  let b := 1 + β/α
  let r := -1-d/β
  let t := -1-c/α+d/β
  have hbn : b ≠ 0 := by
    unfold b; rw [← div_self hα,← add_div]; exact div_ne_zero ha hα
  have hba : b ≠ 1 := by
    unfold b; exact ne_of_apply_ne (fun x : ℚ => x-1) (by simpa using div_ne_zero hb hα)
  have hlin : C α * lin b = C α * lin 1 + C β := by
    have hq : α*b = α+β := by unfold b;field_simp
    simp only [lin,mul_add,← map_mul,hq,map_add,mul_one]
    ring
  have he1 : α*(r+t) = -(α+α+c) := by unfold r t;field_simp;ring
  have he2 : β*r = -(β+d) := by unfold r;field_simp;ring
  have hq : C α * (C r * lin b + C t * lin 1) =
      -(C α * lin 1 + C β + C α * lin 1 + (C c * lin 1 + C d)) := by
    have er := congrArg (C (R := ℚ)) he1
    have et := congrArg (C (R := ℚ)) he2
    simp only [map_mul,map_neg,map_add] at er et
    linear_combination C r * hlin + lin 1 * er + et
  have hf : Form 1 b r t u := by
    unfold Form
    apply mul_left_cancel₀ (show C α ≠ (0 : PowerSeries ℚ) by simpa using hα)
    linear_combination he + derivative ℚ u * lin 1 * hlin - u * hq
  exact ⟨algebraic_integral hg one_ne_zero hbn hba h0 hf,hf.alg one_ne_zero hbn⟩
end BinomialIntegral

/- # Inverting the ratio in two dimensions -/
namespace BinomialIntegral
open PowerSeries ArithmeticIntegration

lemma ratio (z g : PowerSeries ℚ) (α β c d : ℚ)
    (hz : constantCoeff z = 0) (hg : constantCoeff g = 1)
    (hα : α + β ≠ 0) (hβ : β ≠ 0) (h : Good z)
    (dz : derivative ℚ z = (z+1) * (C α * (z+1) + C β) * g)
    (dg : derivative ℚ g = g^2 * (C c * (z+1) + C d)) : Alg z ∧ Alg g := by
  have hv : coeff 1 z ≠ 0 := by
    have e := congrArg constantCoeff dz
    simp only [map_mul,map_add,hg,hz,map_one,constantCoeff_C,zero_add,mul_one,one_mul] at e
    rw [← coeff_zero_eq_constantCoeff,coeff_derivative] at e
    simpa using e.trans_ne hα
  obtain ⟨s,hs,he,he',hgs⟩ := revert_fg z hz hv h
  have hh : HasSubst s := HasSubst.of_constantCoeff_zero hs
  have hh' : HasSubst z := HasSubst.of_constantCoeff_zero hz
  let φ : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ := substAlgHom hh
  have ep : ⇑φ = subst s := coe_substAlgHom hh
  have hφ : φ (z+1) = lin 1 := by rw [map_add,map_one,ep,he]; simp [lin]
  have cc (r : ℚ) : φ (C r) = C r := φ.commutes r
  let V := φ g
  have hi : derivative ℚ s * (lin 1 * (C α * lin 1 + C β)) * V = 1 := by
    have e : φ (derivative ℚ z) * derivative ℚ s = 1 := by
      rw [ep,← derivative_subst hh,he,derivative_X]
    rw [dz,map_mul,map_mul,hφ,map_add,map_mul,cc,hφ,cc] at e
    unfold V;linear_combination e
  have hd : derivative ℚ V = V^2 * (C c * lin 1 + C d) * derivative ℚ s := by
    have e : derivative ℚ V = φ (derivative ℚ g) * derivative ℚ s := by
      unfold V; rw [ep,derivative_subst hh]
    rw [e,dg,map_mul,map_pow,map_add,map_mul,cc,hφ,cc]
  have h0 : constantCoeff (derivative ℚ s) ≠ 0 := by
    have e := congrArg constantCoeff hi
    rw [map_mul,map_mul,map_one] at e
    exact left_ne_zero_of_mul (left_ne_zero_of_mul (e.trans_ne one_ne_zero))
  obtain ⟨as',ad⟩ := split_eq s α β c d hβ hα hgs h0 (inv_eq s V α β c d hi hd)
  have az := reversion_algebraic hz he' as'
  have aw := alg_comp hz az hs he ad
  let W := subst z (derivative ℚ s) * ((z+1) * (C α * (z+1) + C β))
  have ai : Alg W :=
    aw.mul ((az.add isAlgebraic_one).mul (((alg_C α).mul (az.add isAlgebraic_one)).add (alg_C β)))
  have ew : W * g = 1 := by
    unfold W
    rw [mul_assoc,← dz,← derivative_subst hh',he',derivative_X]
  let : Invertible W := ⟨g,by rw [mul_comm,ew],ew⟩
  exact ⟨az, IsAlgebraic.invOf ai⟩

lemma distinct (f g : PowerSeries ℚ) (a b c d : ℚ) (hf : constantCoeff f = 1)
    (hg : constantCoeff g = 1) (gf : Good f) (gg : Good g)
    (df : derivative ℚ f = f * (C a * f + C b * g))
    (dg : derivative ℚ g = g * (C c * f + C d * g))
    (hne : a+b ≠ c+d) (hbd : b ≠ d) : Alg f ∧ Alg g := by
  let z := f*g⁻¹-1
  have hz : constantCoeff z = 0 := by simp [z,hf,hg,constantCoeff_inv]
  have eq : f = (z+1)*g := by
    unfold z
    rw [sub_add_cancel,mul_assoc,PowerSeries.inv_mul_cancel g (by simp [hg]),mul_one]
  have gz : Good z := by
    obtain ⟨S,hS⟩ := good_algebra
    exact (hS z).mp (S.sub_mem ((hS _).mpr (fg_mul gf (fg_inv gg))) (one_mem S))
  have dg' : derivative ℚ g = g^2 * (C c * (z+1) + C d) := by rw [dg,eq];ring
  have dz : derivative ℚ z = (z+1) * (C (a-c) * (z+1) + C (b-d)) * g := by
    have e := congrArg (derivative ℚ) eq
    rw [df,eq,Derivation.leibniz,smul_eq_mul,smul_eq_mul,dg',map_add,
      show derivative ℚ 1 = 0 by simp,add_zero] at e
    apply mul_right_cancel₀ (show g ≠ 0 from fun h => by simp [h] at hg)
    rw [map_sub C a c,map_sub C b d]
    linear_combination -e
  obtain ⟨az,ag⟩ := ratio z g (a-c) (b-d) c d hz hg (by intro h;apply hne;linarith)
    (sub_ne_zero.mpr hbd) gz dz dg'
  rw [eq]
  exact ⟨(az.add isAlgebraic_one).mul ag,ag⟩
end BinomialIntegral

/- # The two dimensional system -/
namespace BinomialIntegral
open PowerSeries ArithmeticIntegration

theorem algebraic_pair (f g : PowerSeries ℚ) (a b c d : ℚ) (hf : constantCoeff f = 1)
    (hg : constantCoeff g = 1) (gf : Good f) (gg : Good g)
    (df : derivative ℚ f = f * (C a * f + C b * g))
    (dg : derivative ℚ g = g * (C c * f + C d * g)) : Alg f ∧ Alg g := by
  by_cases h : a+b = c+d
  · have e : f = g := by
      apply sub_eq_zero.mp
      apply RankOne.zero_solution (M := C a * f + C d * g) (by rw [map_sub,hf,hg,sub_self])
      have hc := congrArg (C (R := ℚ)) h
      rw [map_add,map_add] at hc
      rw [map_sub,df,dg]
      linear_combination f*g*hc
    subst g
    have hu : Good (f-1) := by
      obtain ⟨S,hS⟩ := good_algebra
      exact (hS _).mp (S.sub_mem ((hS _).mpr gf) (one_mem S))
    have ha : Alg (f-1) := by
      apply RankOne.rational_autonomous (by rw [map_sub,hf,map_one,sub_self]) hu 1
        (Polynomial.C (a+b) * (Polynomial.X+1)^2) (by simp)
      rw [map_sub,show derivative ℚ 1 = 0 by simp,sub_zero,df,map_one,mul_one,
        map_mul,Polynomial.aeval_C, PowerSeries.algebraMap_eq,map_pow,map_add,map_add,
        Polynomial.aeval_X,map_one,sub_add_cancel]
      ring
    have h' : Alg f := by simpa using ha.add isAlgebraic_one
    exact ⟨h',h'⟩
  by_cases hb : b ≠ d
  · exact distinct f g a b c d hf hg gf gg df dg h hb
  have hca : c ≠ a := by intro he;apply h;rw [he,not_ne_iff.mp hb]
  exact (distinct g f d c b a hg hf gg gf
    (by rw [dg,add_comm]) (by rw [df,add_comm]) (by intro e;apply h;linarith) hca).symm

/-- Every integral solution of the integer convolution recurrence in
dimension two has algebraic coordinate generating functions. -/
theorem algebraic_recurrence_two (A : Fin 2 → Fin 2 → ℤ) (a : Fin 2 → ℕ → ℤ)
    (h0 : ∀ i, a i 0 = 1)
    (he : ∀ i (n : ℕ), ((n : ℤ) + 1) * a i (n + 1) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, a i p.1 * ∑ j, A i j * a j p.2) :
    ∀ i, IsAlgebraic (Polynomial ℚ) (PowerSeries.mk fun n => (a i n : ℚ)) := by
  let y (i : Fin 2) : PowerSeries ℚ := PowerSeries.mk fun n => (a i n : ℚ)
  have hc (i : Fin 2) : constantCoeff (y i) = 1 := by simp [y,h0]
  have hg (i : Fin 2) : Good (y i) := by
    refine ⟨⊥,Subalgebra.fg_bot,fun n => ?_⟩
    dsimp only [y]
    rw [coeff_mk]; exact (⊥ : Subalgebra ℤ ℚ).intCast_mem _
  have hd (i : Fin 2) :
      derivative ℚ (y i) = y i * (C (A i 0 : ℚ) * y 0 + C (A i 1 : ℚ) * y 1) := by
    ext n
    rw [coeff_derivative,coeff_mul,mul_comm]
    simp only [y,coeff_mk,map_add,coeff_C_mul]
    have e := he i n
    simp only [Fin.sum_univ_two] at e
    exact_mod_cast e
  obtain ⟨h,g⟩ := algebraic_pair (y 0) (y 1) _ _ _ _ (hc 0) (hc 1) (hg 0) (hg 1) (hd 0) (hd 1)
  intro i
  fin_cases i
  · exact h
  · exact g

end BinomialIntegral


/- # A common time coordinate for diagonal systems -/
namespace CommonTime
open PowerSeries BinomialIntegral RankOne ArithmeticIntegration
variable {ι : Type}

lemma same_log (u v B : PowerSeries ℚ) (du : derivative ℚ u = u*B)
    (dv : derivative ℚ v = v*B) (h : constantCoeff u = constantCoeff v) : u = v :=
  RankOne.same_solution du dv h

lemma reciprocal (u M : PowerSeries ℚ) (d : ℚ) (hu : constantCoeff u = 1)
    (du : derivative ℚ u = u * (M + C d*u)) :
    derivative ℚ u⁻¹ = -(u⁻¹*M + C d) := by
  have hi := PowerSeries.inv_mul_cancel u (by simp [hu])
  rw [Derivation.leibniz_of_mul_eq_one _ hi,smul_eq_mul,du]
  linear_combination -(u⁻¹*M + C d*(u⁻¹*u+1)) * hi

lemma linear_time (U V M : PowerSeries ℚ) (a b : ℚ) (hab : a ≠ b)
    (hU : constantCoeff U = 1) (hV : constantCoeff V = 1)
    (dU : derivative ℚ U = -(U*M+C a)) (dV : derivative ℚ V = -(V*M+C b))
    (gU : Good U) (gV : Good V) :
    ∃ W T : PowerSeries ℚ, constantCoeff W = 1 ∧ constantCoeff T = 0 ∧
      Good W ∧ Good T ∧ derivative ℚ W = -(W*M) ∧ derivative ℚ T = 1-T*M := by
  let D : PowerSeries ℚ := C ((a-b)⁻¹)
  have hD : D * (C a - C b) = 1 := by
    unfold D
    rw [← map_sub,← map_mul,inv_mul_cancel₀ (sub_ne_zero.mpr hab),map_one]
  let T := D*(V-U)
  let W := U + C a*T
  have ht : constantCoeff T = 0 := by simp [T,hU,hV]
  obtain ⟨S,hS⟩ := good_algebra
  have hC (q : ℚ) : C q ∈ S := by simpa [PowerSeries.algebraMap_eq] using S.algebraMap_mem q
  have gt : T ∈ S := S.mul_mem (hC _) (S.sub_mem ((hS V).mpr gV) ((hS U).mpr gU))
  have dt : derivative ℚ T = 1-T*M := by
    unfold T
    rw [Derivation.leibniz,show derivative ℚ D = 0 by simp [D],map_sub,dU,dV,
      smul_eq_mul,smul_eq_mul]
    linear_combination hD
  refine ⟨W,T,by simp [W,hU,ht],ht,
    (hS _).mp (S.add_mem ((hS _).mpr gU) (S.mul_mem (hC _) gt)),(hS _).mp gt,?_,dt⟩
  unfold W
  rw [map_add,Derivation.leibniz,dU,dt,smul_eq_mul,smul_eq_mul]
  simp;ring
end CommonTime

/- # Recover every component from the common coordinate -/
namespace CommonTime
open PowerSeries BinomialIntegral RankOne ArithmeticIntegration
variable {ι : Type}

lemma common_time (y : ι → PowerSeries ℚ) (M : PowerSeries ℚ) (d : ι → ℚ)
    (i j : ι) (hne : d i ≠ d j)
    (hy : ∀ l, constantCoeff (y l) = 1) (gy : ∀ l, Good (y l))
    (dy : ∀ l, derivative ℚ (y l) = y l * (M+C (d l)*y l)) :
    ∃ t V : PowerSeries ℚ, constantCoeff t = 0 ∧ Good t ∧ constantCoeff V = 1 ∧
      derivative ℚ t = V ∧ derivative ℚ V = V*M ∧
      ∀ l, y l * (1 - C (d l)*t) = V := by
  have hU (l : ι) : constantCoeff (y l)⁻¹ = 1 := by rw [constantCoeff_inv,hy,inv_one]
  have dU (l : ι) := reciprocal _ _ _ (hy l) (dy l)
  obtain ⟨W,T,hW,hT,gW,gT,dW,dT⟩ := linear_time _ _ _ _ _ hne (hU i) (hU j)
    (dU i) (dU j) (fg_inv (gy i)) (fg_inv (gy j))
  let V := W⁻¹
  let t := T*V
  have hi : V*W = 1 := PowerSeries.inv_mul_cancel _ (by simp [hW])
  have hV : constantCoeff V = 1 := by unfold V;rw [constantCoeff_inv,hW,inv_one]
  have dV : derivative ℚ V = V*M := by
    rw [Derivation.leibniz_of_mul_eq_one _ hi,smul_eq_mul,dW]
    linear_combination V*M*hi
  have dt : derivative ℚ t = V := by
    unfold t;rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,dT,dV];ring
  refine ⟨t,V,by simp [t,hT],fg_mul gT (fg_inv gW),hV,dt,dV,fun l => ?_⟩
  have hl : W-C (d l)*T = (y l)⁻¹ := by
    apply sub_eq_zero.mp
    refine same_log _ _ (-M) ?_ (by simp) (by simp [hW,hT,hU])
    rw [map_sub,map_sub,Derivation.leibniz,dW,dT,dU l,smul_eq_mul,smul_eq_mul,
      show derivative ℚ (C (d l)) = 0 by simp]
    ring
  have h : 1-C (d l)*t = V * (y l)⁻¹ := by
    unfold t;rw [← hl];linear_combination -hi
  rw [h,mul_left_comm,PowerSeries.mul_inv_cancel _ (by simp [hy]),mul_one]

lemma power_log (u M : PowerSeries ℚ) (n : ℕ) (du : derivative ℚ u = u*M) :
    derivative ℚ (u^n) = u^n * ((n : PowerSeries ℚ) * M) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_pow,Nat.succ_sub_one,du,pow_succ]
    push_cast;ring

lemma prod_log (u N : ι → PowerSeries ℚ) (du : ∀ i, derivative ℚ (u i) = u i*N i)
    (S : Finset ι) : derivative ℚ (∏ i ∈ S, u i) = (∏ i ∈ S, u i) * ∑ i ∈ S, N i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
      du,ih]
    ring
end CommonTime

/- # Clearing all logarithmic exponents at once -/
namespace CommonTime
open PowerSeries BinomialIntegral RankOne ArithmeticIntegration
variable {ι : Type} [Fintype ι]

lemma clear_exponents (V : PowerSeries ℚ) (L N : ι → PowerSeries ℚ) (m : ι → ℤ)
    (hv : constantCoeff V = 1) (hl : ∀ i, constantCoeff (L i) = 1)
    (dv : derivative ℚ V = V * (∑ i, (m i : PowerSeries ℚ)*N i))
    (dl : ∀ i, derivative ℚ (L i) = L i * (-N i)) :
    V * (∏ i, L i ^ (m i).toNat) = ∏ i, L i ^ (-(m i)).toNat := by
  have h (b : ι → ℕ) :=
    prod_log (fun i => L i ^ b i) (fun i => (b i : PowerSeries ℚ)*(-N i))
      (fun i => power_log _ _ _ (dl i)) Finset.univ
  have hs : (∑ i, (m i : PowerSeries ℚ)*N i) +
      (∑ i, ((m i).toNat : PowerSeries ℚ)*(-N i)) =
      ∑ i, ((-m i).toNat : PowerSeries ℚ)*(-N i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have e := congrArg (fun z : ℤ => (z : PowerSeries ℚ)) (Int.toNat_sub_toNat_neg (m i))
    simp only [Int.cast_sub,Int.cast_natCast] at e
    rw [← e];ring
  refine same_log _ _ _ ?_ (h (fun i => (-m i).toNat)) ?_
  · rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,dv,h (fun i => (m i).toNat),← hs]
    ring
  · simp [map_prod,hl,hv]

lemma product_eq (t V : PowerSeries ℚ) (y : ι → PowerSeries ℚ) (d : ι → ℚ)
    (m : ι → ℤ) (ht : constantCoeff t = 0) (hv : constantCoeff V = 1)
    (dt : derivative ℚ t = V)
    (dv : derivative ℚ V = V * (∑ i, (m i : PowerSeries ℚ)*(C (d i)*y i)))
    (he : ∀ i, y i * (1-C (d i)*t) = V) :
    ∃ P Q : Polynomial ℚ, P.coeff 0 ≠ 0 ∧
       V * Polynomial.aeval t P = Polynomial.aeval t Q := by
  let L := fun i => 1-C (d i)*t
  let Z := fun i => 1 - Polynomial.C (d i)*Polynomial.X
  have eh (i) : Polynomial.aeval t (Z i) = L i := by
    unfold Z L
    rw [map_sub,map_one,map_mul,Polynomial.aeval_X,Polynomial.aeval_C,PowerSeries.algebraMap_eq]
  have hl (i) : constantCoeff (L i) = 1 := by simp [L,ht]
  have dl (i) : derivative ℚ (L i) = L i * (-(C (d i)*y i)) := by
    unfold L
    rw [map_sub,Derivation.leibniz,smul_eq_mul,smul_eq_mul,dt,← he i,
      show derivative ℚ 1 = 0 by simp,show derivative ℚ (C (d i)) = 0 by simp]
    ring
  refine ⟨∏ i, Z i ^ (m i).toNat,∏ i, Z i ^ (-m i).toNat,?_,?_⟩
  · rw [← at_origin ht];simp [map_prod,eh,hl]
  · simp only [map_prod,map_pow,eh]
    exact clear_exponents V L _ m hv hl dv dl
end CommonTime

/- # An arbitrary diagonal and a common linear form -/
namespace CommonTime
open PowerSeries BinomialIntegral RankOne ArithmeticIntegration
variable {ι : Type} [Fintype ι]

lemma recover (u V t : PowerSeries ℚ) (d : ℚ) (ht : constantCoeff t = 0)
    (at' : Alg t) (av : Alg V) (he : u * (1-C d*t) = V) : Alg u := by
  have ah : Alg (1-C d*t) := isAlgebraic_one.sub ((alg_C d).mul at')
  have h0 : constantCoeff (1-C d*t) ≠ 0 := by simp [ht]
  have h := av.mul (alg_inv ah h0)
  rw [← he,mul_assoc,PowerSeries.mul_inv_cancel _ h0,mul_one] at h
  exact h

lemma rational_speed (t V : PowerSeries ℚ) (ht : constantCoeff t = 0) (gt : Good t)
    (dt : derivative ℚ t = V) (P Q : Polynomial ℚ) (hP : P.coeff 0 ≠ 0)
    (he : V * Polynomial.aeval t P = Polynomial.aeval t Q) : Alg t ∧ Alg V := by
  have at' : Alg t := rational_autonomous ht gt P Q hP (by rwa [dt])
  have hp : constantCoeff (Polynomial.aeval t P) ≠ 0 := by rwa [at_origin ht]
  have h := (alg_eval at' Q).mul (alg_inv (alg_eval at' P) hp)
  rw [← he,mul_assoc,PowerSeries.mul_inv_cancel _ hp,mul_one] at h
  exact ⟨at',h⟩

omit [Fintype ι] in
lemma same_diagonal (y : ι → PowerSeries ℚ) (M : PowerSeries ℚ) (d : ι → ℚ)
    (hy : ∀ l, constantCoeff (y l) = 1)
    (dy : ∀ l, derivative ℚ (y l) = y l * (M+C (d l)*y l))
    {i j : ι} (e : d i = d j) : y i = y j := by
  apply sub_eq_zero.mp
  apply zero_solution (M := M + C (d j)*(y i+y j))
  · simp [hy]
  · rw [map_sub,dy,dy,e];ring

theorem diagonal_system (y : ι → PowerSeries ℚ) (M : PowerSeries ℚ) (d : ι → ℚ)
    (hy : ∀ l, constantCoeff (y l) = 1) (gy : ∀ l, Good (y l))
    (dy : ∀ l, derivative ℚ (y l) = y l * (M+C (d l)*y l))
    (m : ι → ℤ) (hm : M = ∑ i, (m i : PowerSeries ℚ)*(C (d i)*y i)) :
    ∀ i, Alg (y i) := by
  by_cases h : ∃ i j, d i ≠ d j
  · obtain ⟨i,j,hij⟩ := h
    obtain ⟨t,V,ht,gt,hv,dt,dv,he⟩ := common_time y M d i j hij hy gy dy
    obtain ⟨P,Q,hp,h⟩ := product_eq t V y d m ht hv dt (by rw [dv,hm]) he
    obtain ⟨at',av⟩ := rational_speed t V ht gt dt P Q hp h
    exact fun l => recover _ _ _ _ ht at' av (he l)
  push Not at h
  intro i
  let c := ∑ j, (m j : ℚ)*d j
  have e : M = C c*y i := by
    unfold c;rw [hm,map_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [same_diagonal y M d hy dy (h j i),map_mul,map_intCast,mul_assoc]
  have hd := dy i
  rw [e] at hd
  exact (algebraic_pair _ _ _ _ _ _ (hy i) (hy i) (gy i) (gy i) hd hd).1

end CommonTime

namespace RankOne
open PowerSeries ArithmeticIntegration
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

end RankOne

/- # Rational coordinates from commensurable logarithms -/
namespace CommonTime
open PowerSeries BinomialIntegral RankOne ArithmeticIntegration

/-- A finite collection of commensurable logarithms can all be put into a
single algebra of rational functions. This algebra consists of algebraic
series as soon as the common logarithmic derivative belongs to it. -/
lemma log_parameter (M : PowerSeries ℚ) :
    ∃ B : Subalgebra ℚ (PowerSeries ℚ),
      (∀ (u : PowerSeries ℚ) (k : ℤ), constantCoeff u = 1 → Good u →
        derivative ℚ u = u * (k*M) → u ∈ B) ∧
      (∀ u ∈ B, constantCoeff u ≠ 0 → u⁻¹ ∈ B) ∧
      (M ∈ B → ∀ u ∈ B, Alg u) := by
  obtain ⟨I,hI⟩ := exponent_subgroup M
  let a := Submodule.IsPrincipal.generator I
  obtain ⟨t,ht,hd,gt⟩ := (hI a).mp (Submodule.IsPrincipal.generator_mem I)
  let z := t-1
  have hz : constantCoeff z = 0 := by simp [z,ht]
  have gz : Good z := by
    obtain ⟨S,hS⟩ := good_algebra
    exact (hS _).mp (S.sub_mem ((hS t).mpr gt) (one_mem S))
  obtain ⟨B,hB⟩ := rat_algebra z
  let T : Polynomial ℚ := Polynomial.X+1
  have ht' : Polynomial.aeval z T = t := by simp [T,z]
  refine ⟨B,?_,?_,?_⟩
  · intro u k hu gu du
    have hi := (hI k).mpr ⟨u,hu,du,gu⟩
    obtain ⟨l,hl⟩ := (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp hi
    obtain ⟨m,n,he⟩ := commensurate a l ht hd hu (by rw [du,hl])
    apply (hB _).mpr
    exact ⟨T^m,T^n,by rw [← at_origin hz,map_pow,ht',map_pow,ht,one_pow];exact one_ne_zero,
      by rw [map_pow,map_pow,ht',he]⟩
  · intro u hu hc
    obtain ⟨P,Q,hp,he⟩ := (hB _).mp hu
    apply (hB _).mpr
    refine ⟨Q,P,?_,?_⟩
    · rw [← at_origin hz,← he,map_mul,at_origin hz]; exact mul_ne_zero hc hp
    · rw [← he,← mul_assoc,PowerSeries.inv_mul_cancel _ hc,one_mul]
  · intro hm u hu
    have bt : t ∈ B := (hB _).mpr ⟨1,T,by simp,by rw [map_one,mul_one,ht']⟩
    have dz : derivative ℚ z ∈ B := by
      unfold z
      rw [map_sub,show derivative ℚ 1 = 0 by simp,sub_zero,hd]
      exact B.mul_mem bt (B.mul_mem (B.intCast_mem a) hm)
    obtain ⟨P,Q,hp,he⟩ := (hB _).mp dz
    have az : Alg z := rational_autonomous hz gz P Q hp he
    obtain ⟨F,G,hf,hg⟩ := (hB _).mp hu
    have hc : constantCoeff (Polynomial.aeval z F) ≠ 0 := by rwa [at_origin hz]
    have h := (alg_eval az G).mul (alg_inv (alg_eval az F) hc)
    rw [← hg,mul_assoc,PowerSeries.mul_inv_cancel _ hc,mul_one] at h
    exact h

lemma divide_mem (B : Subalgebra ℚ (PowerSeries ℚ))
    (h : ∀ u ∈ B, constantCoeff u ≠ 0 → u⁻¹ ∈ B)
    (u v : PowerSeries ℚ) (hv : v ∈ B) (h0 : constantCoeff v ≠ 0)
    (he : u*v ∈ B) : u ∈ B := by
  have e := B.mul_mem he (h v hv h0)
  rwa [mul_assoc,PowerSeries.mul_inv_cancel v h0,mul_one] at e
end CommonTime

/- # One rational residue modulo integral residues -/
namespace CommonTime
open PowerSeries BinomialIntegral RankOne ArithmeticIntegration
variable {ι : Type} [Fintype ι]

lemma ratio_log (f g F G : PowerSeries ℚ) (hg : constantCoeff g = 1)
    (df : derivative ℚ f = f*F) (dg : derivative ℚ g = g*G) :
    derivative ℚ (f*g⁻¹) = (f*g⁻¹)*(F-G) := by
  have hi := PowerSeries.inv_mul_cancel g (by simp [hg])
  rw [Derivation.leibniz,Derivation.leibniz_of_mul_eq_one _ hi,df,dg,smul_eq_mul,
    smul_eq_mul,smul_eq_mul]
  linear_combination -(f*g⁻¹*G)*hi

lemma fractional_speed (V H : PowerSeries ℚ) (L N : ι → PowerSeries ℚ) (m : ι → ℤ)
    (q : ℚ) (gv : Good V) (gl : ∀ i, Good (L i))
    (hv : constantCoeff V = 1) (hl : ∀ i, constantCoeff (L i) = 1)
    (dv : derivative ℚ V = V * (C q*H + ∑ i, (m i : PowerSeries ℚ)*N i))
    (dl : ∀ i, derivative ℚ (L i) = L i * (-N i)) :
    ∃ U : PowerSeries ℚ, constantCoeff U = 1 ∧ Good U ∧ derivative ℚ U = U*(C q*H) ∧
      ∀ B : Subalgebra ℚ (PowerSeries ℚ), (∀ u ∈ B, constantCoeff u ≠ 0 → u⁻¹ ∈ B) →
        (∀ i, L i ∈ B) → U ∈ B → V ∈ B := by
  let P := ∏ i, L i ^ (m i).toNat
  let Q := ∏ i, L i ^ (-(m i)).toNat
  have hp : constantCoeff P = 1 := by simp [P,map_prod,hl]
  have hq : constantCoeff Q = 1 := by simp [Q,map_prod,hl]
  have hs : (∑ i, (m i : PowerSeries ℚ)*N i) +
      (∑ i, ((m i).toNat : PowerSeries ℚ)*(-N i)) =
      ∑ i, ((-m i).toNat : PowerSeries ℚ)*(-N i) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have e := congrArg (fun z : ℤ => (z : PowerSeries ℚ)) (Int.toNat_sub_toNat_neg (m i))
    simp only [Int.cast_sub,Int.cast_natCast] at e
    rw [← e];ring
  let R := ∑ i, ((-m i).toNat : PowerSeries ℚ)*(-N i)
  have h (b : ι → ℕ) :=
    prod_log (fun i => L i ^ b i) (fun i => (b i : PowerSeries ℚ)*(-N i))
      (fun i => power_log _ _ _ (dl i)) Finset.univ
  have hdp : derivative ℚ (V*P) = V*P * (C q*H+R) := by
    unfold P R
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,dv,h (fun i => (m i).toNat),← hs]
    ring
  have hdq : derivative ℚ Q = Q*R := h (fun i => (-m i).toNat)
  refine ⟨V*P*Q⁻¹,by rw [map_mul,map_mul,constantCoeff_inv,hp,hq,hv];simp,?_,?_,?_⟩
  · obtain ⟨S,hS⟩ := good_algebra
    have ga (i) : L i ∈ S := (hS _).mpr (gl i)
    exact fg_mul (fg_mul gv ((hS _).mp (S.prod_mem (fun i _ => S.pow_mem (ga i) _))))
      (fg_inv ((hS _).mp (S.prod_mem (fun i _ => S.pow_mem (ga i) _))))
  · rw [ratio_log _ _ _ _ hq hdp hdq,add_sub_cancel_right]
  · intro B inv hL hu
    have bu := B.mul_mem hu (show Q ∈ B from B.prod_mem fun i _ => B.pow_mem (hL i) _)
    rw [mul_assoc,PowerSeries.inv_mul_cancel _ (by simp [hq]),mul_one] at bu
    exact divide_mem B inv _ P (B.prod_mem fun i _ => B.pow_mem (hL i) _) (by simp [hp]) bu
end CommonTime

/- # The projective ratio recovers the common time -/
namespace CommonTime
open PowerSeries BinomialIntegral ArithmeticIntegration

lemma pair_param (t V U : PowerSeries ℚ) (r s q : ℚ) (hrs : r ≠ s)
    (ht : constantCoeff t = 0) (gt : Good t) (dt : derivative ℚ t = V)
    (hu : constantCoeff U = 1) (gu : Good U)
    (du : derivative ℚ U = U*(C q*(C r*(V*(1-C r*t)⁻¹)-C s*(V*(1-C s*t)⁻¹)))) :
    ∃ B : Subalgebra ℚ (PowerSeries ℚ), t ∈ B ∧ U ∈ B ∧
      (∀ u ∈ B, constantCoeff u ≠ 0 → u⁻¹ ∈ B) ∧ (V ∈ B → ∀ u ∈ B, Alg u) := by
  let L (a : ℚ) := 1-C a*t
  let N (a : ℚ) := C a*(V*(L a)⁻¹)
  have hL (a) : constantCoeff (L a) = 1 := by simp [L,ht]
  have iL (a) := PowerSeries.mul_inv_cancel (L a) (by simp [hL])
  have dL (a) : derivative ℚ (L a) = L a*(-N a) := by
    have e : derivative ℚ (L a) = -C a*V := by
      simp [L,Derivation.leibniz,dt,smul_eq_mul]
    rw [e];unfold N
    linear_combination C a*V*(iL a)
  obtain ⟨S,hS⟩ := good_algebra
  have gL (a) : Good (L a) := (hS _).mp (S.sub_mem (one_mem S)
    (S.mul_mem ((hS _).mpr (fg_const a)) ((hS _).mpr gt)))
  let R := L s * (L r)⁻¹
  let H := N r - N s
  have hR : constantCoeff R = 1 := by rw [show R = _ from rfl,map_mul,constantCoeff_inv,hL,hL];simp
  have gR : Good R := fg_mul (gL s) (fg_inv (gL r))
  have dR : derivative ℚ R = R*H := by
    unfold R H
    rw [ratio_log _ _ _ _ (hL r) (dL s) (dL r),neg_sub_neg]
  let M := C ((q.den : ℚ)⁻¹) * H
  obtain ⟨B,hB,hinv,ha⟩ := log_parameter M
  have bC (a : ℚ) : C a ∈ B := by simpa [PowerSeries.algebraMap_eq] using B.algebraMap_mem a
  have fm (a : ℤ) : (a : PowerSeries ℚ)*M = C ((a : ℚ)/q.den)*H := by
    unfold M
    rw [div_eq_mul_inv,map_mul,map_intCast,mul_assoc]
  have bu : U ∈ B := hB _ q.num hu gu (by rw [fm,Rat.num_div_den];exact du)
  have br : R ∈ B := hB _ (q.den : ℤ) hR gR (by
    rw [fm,Int.cast_natCast,div_self (by exact_mod_cast q.den_ne_zero),map_one,one_mul,dR])
  have bt : t ∈ B := by
    apply divide_mem B hinv _ (C r*R-C s) (B.sub_mem (B.mul_mem (bC r) br) (bC s))
    · simp [hR,sub_ne_zero.mpr hrs]
    have ee : R * L r = L s := by
      unfold R;rw [mul_assoc,mul_comm (L r)⁻¹,iL,mul_one]
    have e : t*(C r*R-C s) = R-1 := by
      unfold L at ee;linear_combination -ee
    rw [e];exact B.sub_mem br (one_mem B)
  refine ⟨B,bt,bu,hinv,fun bv => ha ?_⟩
  have bN (a) : N a ∈ B := B.mul_mem (bC _) (B.mul_mem bv
    (hinv _ (B.sub_mem (one_mem B) (B.mul_mem (bC a) bt)) (by simp [hL])))
  exact B.mul_mem (bC _) (B.sub_mem (bN r) (bN s))
end CommonTime

/- # One pair of opposite rational exponents -/
namespace CommonTime
open PowerSeries BinomialIntegral ArithmeticIntegration
variable {ι : Type} [Fintype ι]

lemma solve_fraction (t V : PowerSeries ℚ) (y : ι → PowerSeries ℚ)
    (d : ι → ℚ) (m : ι → ℤ) (r s q : ℚ) (hrs : r ≠ s)
    (ht : constantCoeff t = 0) (gt : Good t) (hv : constantCoeff V = 1)
    (dt : derivative ℚ t = V)
    (dv : derivative ℚ V = V * (C q*(C r*(V*(1-C r*t)⁻¹) - C s*(V*(1-C s*t)⁻¹)) +
      ∑ i, (m i : PowerSeries ℚ)*(C (d i)*y i)))
    (he : ∀ i, y i * (1-C (d i)*t) = V) :
    ∀ i, Alg (y i) := by
  let L := fun i => 1-C (d i)*t
  have hl (i) : constantCoeff (L i) = 1 := by simp [L,ht]
  have dl (i) : derivative ℚ (L i) = L i * (-(C (d i)*y i)) := by
    unfold L
    rw [map_sub,Derivation.leibniz,smul_eq_mul,smul_eq_mul,dt,← he i,
      show derivative ℚ 1 = 0 by simp,show derivative ℚ (C (d i)) = 0 by simp]
    ring
  have gV : Good V := dt ▸ gt.deriv
  obtain ⟨S,hS⟩ := good_algebra
  have gl (i) : Good (L i) := (hS _).mp (S.sub_mem (one_mem S)
    (S.mul_mem ((hS _).mpr (fg_const (d i))) ((hS _).mpr gt)))
  obtain ⟨U,hu,gu,du,hU⟩ :=
    fractional_speed V _ L (fun i => C (d i)*y i) m q gV gl hv hl dv dl
  obtain ⟨B,bt,bu,inv,hB⟩ := pair_param t V U r s q hrs ht gt dt hu gu du
  have bL (i) : L i ∈ B := B.sub_mem (one_mem B)
    (B.mul_mem (B.algebraMap_mem (d i)) bt)
  have bv := hU B inv bL bu
  exact fun i => recover _ _ _ _ ht (hB bv _ bt) (hB bv _ bv) (he i)

theorem fractional_system (y : ι → PowerSeries ℚ) (M : PowerSeries ℚ) (d : ι → ℚ)
    (hy : ∀ l, constantCoeff (y l) = 1) (gy : ∀ l, Good (y l))
    (dy : ∀ l, derivative ℚ (y l) = y l * (M+C (d l)*y l))
    (m : ι → ℤ) (j k : ι) (q : ℚ)
    (hm : M = C q * (C (d j)*y j-C (d k)*y k) +
      ∑ i, (m i : PowerSeries ℚ)*(C (d i)*y i)) :
    ∀ i, Alg (y i) := by
  by_cases hd : d j = d k
  · rw [hd,same_diagonal y M d hy dy hd,sub_self,mul_zero,zero_add] at hm
    exact diagonal_system _ _ _ hy gy dy m hm
  obtain ⟨t,V,ht,gt,hv,dt,dv,he⟩ := common_time y M d j k hd hy gy dy
  apply solve_fraction t V y d m _ _ q hd ht gt hv dt _ he
  have e (l) : V*(1-C (d l)*t)⁻¹ = y l := by
    rw [← he l,mul_assoc,PowerSeries.mul_inv_cancel _ (by simp [ht]),mul_one]
  rw [dv,hm,e,e]
end CommonTime

/- # Matrix statement -/
namespace CommonTime
open PowerSeries BinomialIntegral ArithmeticIntegration

variable {ι : Type} [Fintype ι]

lemma one_fraction (y : ι → PowerSeries ℚ) (M : PowerSeries ℚ) (d : ι → ℚ)
    (hy : ∀ l, constantCoeff (y l) = 1) (gy : ∀ l, Good (y l))
    (dy : ∀ l, derivative ℚ (y l) = y l * (M+C (d l)*y l))
    (m : ι → ℤ) (j : ι) (q : ℚ)
    (hm : M = C q * (C (d j)*y j) + ∑ i, (m i : PowerSeries ℚ)*(C (d i)*y i)) :
    ∀ i, Alg (y i) := by
  by_cases hj : d j = 0
  · rw [hj,map_zero,zero_mul,mul_zero,zero_add] at hm
    exact diagonal_system _ _ _ hy gy dy m hm
  by_cases hd : ∃ k, d j ≠ d k
  · obtain ⟨k,hk⟩ := hd
    obtain ⟨t,V,ht,gt,hv,dt,dv,he⟩ := common_time y M d j k hk hy gy dy
    apply solve_fraction t V y d m _ _ q hj ht gt hv dt _ he
    have e : V*(1-C (d j)*t)⁻¹ = y j := by
      rw [← he j,mul_assoc,PowerSeries.mul_inv_cancel _ (by simp [ht]),mul_one]
    rw [dv,hm,e,map_zero,zero_mul,sub_zero]
  push Not at hd
  intro i
  let c := q*d j + ∑ l, (m l : ℚ)*d l
  have e : M = C c*y i := by
    unfold c;rw [hm,map_add,map_mul,map_sum,add_mul,Finset.sum_mul,mul_assoc,
      same_diagonal y M d hy dy (hd i)]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [same_diagonal y M d hy dy ((hd l).symm.trans (hd i)),map_mul,map_intCast,mul_assoc]
  have h := dy i
  rw [e] at h
  exact (algebraic_pair _ _ _ _ _ _ (hy i) (hy i) (gy i) (gy i) h h).1

variable [DecidableEq ι]
lemma matrix_form (A : ι → ι → ℤ) (d : ι → ℚ) (w : ι → ℚ)
    (hA : ∀ i j, (A i j : ℚ) = w j + if i = j then d i else 0)
    (z : ι → ℕ → ℤ) (h0 : ∀ i, z i 0 = 1)
    (he : ∀ i (n : ℕ), ((n : ℤ) + 1) * z i (n + 1) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, z i p.1 * ∑ j, A i j * z j p.2) :
    let y := fun i => mk fun n => (z i n : ℚ)
    (∀ i, constantCoeff (y i) = 1) ∧ (∀ i, Good (y i)) ∧
    (∀ i, derivative ℚ (y i) = y i * ((∑ j, C (w j)*y j) + C (d i)*y i)) := by
  let y := fun i => mk fun n => (z i n : ℚ)
  refine ⟨by simp [h0],?_,?_⟩
  · intro i
    refine ⟨⊥,Subalgebra.fg_bot,fun n => ?_⟩
    rw [coeff_mk]; exact (⊥ : Subalgebra ℤ ℚ).intCast_mem _
  intro i
  have h : derivative ℚ (y i) = y i * (∑ j, C (A i j : ℚ)*y j) := by
    ext n
    rw [coeff_derivative,coeff_mul,mul_comm]
    simp only [y,coeff_mk,map_sum,coeff_C_mul]
    exact_mod_cast he i n
  change derivative ℚ (y i) = _
  rw [h]
  simp [hA,map_add,add_mul,Finset.sum_add_distrib,apply_ite C,ite_mul,y]

/-- Add an arbitrary diagonal to a common row. Each common entry is an
integer multiple of its diagonal increment, with one allowed rational
shift and an optional opposite shift at another index. Use k=j for a
single shift and q=0 for the integral case. -/
theorem diagonal_algebraic (A : ι → ι → ℤ) (d : ι → ℚ) (m : ι → ℤ)
    (j k : ι) (q : ℚ)
    (hA : ∀ i l, (A i l : ℚ) =
      (q*((if j = l then d l else 0)-(if k = l ∧ j ≠ k then d l else 0)) + m l*d l) +
      if i = l then d i else 0)
    (z : ι → ℕ → ℤ) (h0 : ∀ i, z i 0 = 1)
    (he : ∀ i (n : ℕ), ((n : ℤ) + 1) * z i (n + 1) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, z i p.1 * ∑ l, A i l * z l p.2) :
    ∀ i, IsAlgebraic (Polynomial ℚ) (mk fun n => (z i n : ℚ)) := by
  let y i := mk fun n => (z i n : ℚ)
  obtain ⟨hy,gy,dy⟩ := matrix_form A d _ hA z h0 he
  by_cases hjk : j = k
  · apply one_fraction y _ d hy gy dy m j q
    simp [hjk,map_add,map_mul,add_mul,Finset.sum_add_distrib,apply_ite C,
      ite_mul,mul_ite,y,mul_assoc]
  · apply fractional_system y _ d hy gy dy m j k q
    simp [hjk,map_add,map_mul,map_sub,add_mul,mul_sub,sub_mul,Finset.sum_add_distrib,
      Finset.sum_sub_distrib,apply_ite C,ite_mul,mul_ite,y,mul_assoc]
end CommonTime

/- # Polynomial weights on binomial differentials -/
namespace BinomialIntegral
open PowerSeries ArithmeticIntegration

lemma good_lin (a : ℚ) : Good (lin a) := by
  obtain ⟨S,hS⟩ := good_algebra
  have hx : Good (X : PowerSeries ℚ) := by
    refine ⟨⊥,Subalgebra.fg_bot,fun n => ?_⟩
    rw [coeff_X]; split <;> simp
  exact (hS _).mp (S.add_mem ((hS _).mpr hx) ((hS _).mpr (fg_const a)))

lemma weight_step {a b r t : ℚ} {u : PowerSeries ℚ}
    (h : Form a b r t u) :
    derivative ℚ ((lin a*lin b)*u) =
      C (r+t+2)*(lin a*u) + C ((r+1)*(b-a))*u := by
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm _ (derivative ℚ u),
    show derivative ℚ u * _ = _ from h, Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  simp only [lin,map_add,map_mul,map_sub,map_ofNat,map_one,derivative_C,derivative_X]
  ring

lemma shifted_weight (a b t : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) (hab : b ≠ a)
    (n : ℕ) (P : Polynomial ℚ) (hn : P.natDegree ≤ n)
    (r : ℚ) (hr : ∀ j : ℤ, r ≠ j) (s u : PowerSeries ℚ)
    (gs : Good s) (gu : Good u) (hu : constantCoeff u ≠ 0)
    (he : Form a b r t u)
    (ds : derivative ℚ s = Polynomial.aeval (lin a) P * u) : Alg s := by
  induction n generalizing P r s u with
  | zero =>
    rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hn),
      Polynomial.aeval_C,PowerSeries.algebraMap_eq] at ds
    by_cases h0 : P.coeff 0 = 0
    · apply exact_alg
      rw [ds,h0,map_zero,zero_mul]; exact ⟨0,isAlgebraic_zero,map_zero _⟩
    · apply algebraic_integral (r := r) (t := t) gs ha hb hab
      · rw [ds,map_mul,constantCoeff_C];exact mul_ne_zero h0 hu
      · rw [ds];exact he.scale _
  | succ n ih =>
    let c := P.coeff 0 / ((r+1)*(b-a))
    let Q := P.divX - Polynomial.C (c*(r+t+2))
    let v := C c*((lin a*lin b)*u)
    have cr : c*((r+1)*(b-a)) = P.coeff 0 := by
      have h := hr (-1)
      push_cast at h
      exact div_mul_cancel₀ _ (mul_ne_zero (by intro h';apply h;linarith) (sub_ne_zero.mpr hab))
    have hq : Q.natDegree ≤ n := by
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      rw [Polynomial.natDegree_C,Polynomial.natDegree_divX_eq_natDegree_tsub_one];omega
    have hv : Alg v := (alg_C c).mul (((alg_lin a).mul (alg_lin b)).mul (he.alg ha hb))
    have gv : Good v := fg_mul (fg_const c) (fg_mul (fg_mul (good_lin a) (good_lin b)) gu)
    have gs' : Good (s-v) := by
      obtain ⟨S,hS⟩ := good_algebra
      exact (hS _).mp (S.sub_mem ((hS _).mpr gs) ((hS _).mpr gv))
    have ds' : derivative ℚ (s-v) = Polynomial.aeval (lin a) Q * (lin a*u) := by
      have hd : derivative ℚ v = C c * derivative ℚ ((lin a*lin b)*u) := by
        unfold v;rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,derivative_C,mul_zero,add_zero]
      rw [map_sub,ds,hd,weight_step he]
      have ep := congrArg (Polynomial.aeval (lin a)) (Polynomial.divX_mul_X_add P)
      rw [map_add,map_mul,Polynomial.aeval_X,Polynomial.aeval_C,PowerSeries.algebraMap_eq] at ep
      unfold Q
      rw [← ep,map_sub,Polynomial.aeval_C,PowerSeries.algebraMap_eq,← cr,map_mul C c,map_mul C c]
      ring
    have hr' (j : ℤ) : r+1 ≠ j := by
      intro h; apply hr (j-1);push_cast;linarith
    have hs := ih Q hq _ hr' _ _ gs' (fg_mul (good_lin a) gu)
      (by rw [map_mul];exact mul_ne_zero (by simp [lin,ha]) hu) he.up ds'
    simpa using hs.add hv
end BinomialIntegral

/- # Reduction to a polynomial weight in the shifted coordinate -/
namespace BinomialIntegral
open PowerSeries ArithmeticIntegration

lemma evalX (P : Polynomial ℚ) :
    Polynomial.aeval (X : PowerSeries ℚ) P = (P : PowerSeries ℚ) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,hp,hq,Polynomial.coe_add]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,Polynomial.aeval_X,
      Polynomial.aeval_C,PowerSeries.algebraMap_eq,Polynomial.coe_mul,Polynomial.coe_C,
      Polynomial.coe_pow,Polynomial.coe_X]

lemma weight_nonintegral {a b r t : ℚ} {s u : PowerSeries ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : b ≠ a)
    (gs : Good s) (gu : Good u) (hu : constantCoeff u ≠ 0)
    (he : Form a b r t u) (hr : ∀ j : ℤ, r ≠ j)
    (P : Polynomial ℚ) (ds : derivative ℚ s = (P : PowerSeries ℚ)*u) : Alg s := by
  let Q := P.comp (Polynomial.X-Polynomial.C a)
  apply shifted_weight a b t ha hb hab Q.natDegree Q le_rfl r hr s u gs gu hu he
  unfold Q
  rw [Polynomial.aeval_comp,map_sub,Polynomial.aeval_X,Polynomial.aeval_C,
    PowerSeries.algebraMap_eq]
  simpa only [lin,add_sub_cancel_right,evalX] using ds

theorem weighted_beta {a b r t : ℚ} {s u : PowerSeries ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : b ≠ a)
    (gs : Good s) (gu : Good u) (hu : constantCoeff u ≠ 0)
    (he : Form a b r t u) (P : Polynomial ℚ)
    (ds : derivative ℚ s = (P : PowerSeries ℚ)*u) : Alg s := by
  by_cases hr : ∀ j : ℤ, r ≠ j
  · exact weight_nonintegral ha hb hab gs gu hu he hr P ds
  by_cases ht : ∀ j : ℤ, t ≠ j
  · exact weight_nonintegral hb ha hab.symm gs gu hu he.swap ht P ds
  push Not at hr ht
  obtain ⟨i,hi⟩ := hr
  obtain ⟨j,hj⟩ := ht
  obtain ⟨U,V,hv,h⟩ := integer_form he ha hb i j hi hj
  have hd : derivative ℚ s * ↑V = ↑(P*U) := by
    rw [ds,mul_assoc,h,Polynomial.coe_mul]
  obtain ⟨F,G,hg,hfg⟩ := rational_primitive s (P*U) V gs hd hv
  exact alg_frac hg hfg

end BinomialIntegral

/- # A pole away from a logarithmic singularity -/
namespace Twisted
open Polynomial ArithmeticIntegration BinomialIntegral

lemma divided_series (Q : PowerSeries ℚ) (s : PowerSeries ℚ) (T : Subalgebra ℤ ℚ)
    (hs : ∀ k, PowerSeries.coeff k s ∈ T)
    (hq : ∀ k, PowerSeries.coeff k Q ∈ T) (n k : ℕ) :
    PowerSeries.coeff k ((PowerSeries.derivative ℚ)^[n] (PowerSeries.derivative ℚ s * Q^(n+1))) /
      ((n+1).factorial : ℚ) ∈ T := by
  let D := PowerSeries.derivative ℚ
  have hdq (j : ℕ) : PowerSeries.coeff j (D Q) ∈ T := by
    rw [show D = _ from rfl, PowerSeries.coeff_derivative]
    exact T.mul_mem (hq _) (T.add_mem (T.natCast_mem _) (one_mem _))
  have hpow (m j : ℕ) : PowerSeries.coeff j (Q^m) ∈ T := by
    induction m generalizing j with
    | zero => rw [pow_zero,PowerSeries.coeff_one]; split <;> simp
    | succ m ih => rw [pow_succ];exact mul_coeff ih hq _
  let f := s * Q^(n+1)
  let g := s * Q^n * D Q
  have hf := divided (mul_coeff hs (hpow (n+1))) (n+1) k
  have hg := divided (mul_coeff (mul_coeff hs (hpow n)) hdq) n k
  have aux (m : ℕ) :
      D^[m] (D s * Q^(n+1)) = D^[m+1] f - (n+1 : ℚ) • D^[m] g := by
    induction m with
    | zero =>
      simp only [Function.iterate_zero_apply, zero_add, Function.iterate_one]
      dsimp only [D,f,g]
      rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,PowerSeries.derivative_pow,
        Nat.succ_sub_one,Nat.cast_succ,Algebra.smul_def,map_add,map_natCast,map_one]
      ring
    | succ m ih =>
      rw [Function.iterate_succ_apply',ih,map_sub,Derivation.map_smul]
      rw [Function.iterate_succ_apply' D (m+1),Function.iterate_succ_apply' D m g]
  rw [aux,map_sub,PowerSeries.coeff_smul,smul_eq_mul,sub_div]
  apply T.sub_mem hf
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_div_mul_left _ _ (by positivity)]
  exact hg

lemma iter_form {K : Type} [Field K] [CharZero K] {z : K} (B Q : ℚ[X])
    (hb : B.coeff 0 ≠ 0) (hz : aeval z Q = 0)
    (n : ℕ) (u : PowerSeries ℚ) (A P : ℚ[X])
    (hu : PowerSeries.derivative ℚ u * B = u * A) :
    ∃ F : ℚ[X], ((PowerSeries.derivative ℚ)^[n]
      (u * P * (Q : PowerSeries ℚ)^n)) * (B : PowerSeries ℚ)^n = u * F ∧
      aeval z F = (n.factorial : K) * (aeval z B * aeval z (derivative Q))^n * aeval z P := by
  induction n generalizing A P u with
  | zero => exact ⟨P,by simp,by simp⟩
  | succ n ih =>
    let v := u * (B : PowerSeries ℚ)⁻¹
    have hB : (B : PowerSeries ℚ) ≠ 0 := by
      intro h;apply hb;rw [← constantCoeff_coe,h,map_zero]
    have ev : v*B = u := by
      unfold v;rw [mul_assoc,PowerSeries.inv_mul_cancel _ (by rwa [constantCoeff_coe]),mul_one]
    have dv : PowerSeries.derivative ℚ v * B = v * (↑(A - derivative B : ℚ[X])) := by
      have h := congrArg (PowerSeries.derivative ℚ) ev
      rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,PowerSeries.derivative_coe] at h
      rw [coe_sub]
      apply mul_right_cancel₀ hB
      linear_combination (B : PowerSeries ℚ)*h + hu - (A : PowerSeries ℚ)*ev
    let F := (A*P+B*derivative P)*Q + B*P*C ((n+1 : ℕ) : ℚ)*derivative Q
    have e : PowerSeries.derivative ℚ (u * P * (Q : PowerSeries ℚ)^(n+1)) =
        v * F * (Q : PowerSeries ℚ)^n := by
      rw [Derivation.leibniz,Derivation.leibniz,PowerSeries.derivative_pow,
        PowerSeries.derivative_coe,PowerSeries.derivative_coe,Nat.succ_sub_one,pow_succ]
      unfold F
      simp only [smul_eq_mul,coe_add,coe_mul,map_natCast]
      have hcast : (↑((↑(n+1 : ℕ)) : ℚ[X]) : PowerSeries ℚ) = ↑(n+1 : ℕ) := by
        rw [← map_natCast (Polynomial.C (R := ℚ)),Polynomial.coe_C,map_natCast]
      rw [hcast]
      apply mul_right_cancel₀ hB
      linear_combination (P : PowerSeries ℚ) * ↑Q ^ (n+1) * hu -
        ((↑A*↑P + ↑B*↑(derivative P))*↑Q + ↑B*↑P*(n+1 : ℕ)*↑(derivative Q)) *
          (Q : PowerSeries ℚ)^n * ev
    obtain ⟨G,hg,eg⟩ := ih v _ F dv
    refine ⟨G,?_,?_⟩
    · rw [Function.iterate_succ_apply,e,pow_succ,← mul_assoc,hg,← ev];ring
    · rw [eg];unfold F
      simp only [map_add,map_mul,hz,mul_zero,zero_add,map_natCast,
        Nat.factorial_succ,Nat.cast_mul,pow_succ]
      push_cast;ring
end Twisted

/- # A residue obstruction with a logarithmic factor -/
namespace Twisted
open Polynomial ArithmeticIntegration BinomialIntegral

lemma poly_good (F : ℚ[X]) : Good (F : PowerSeries ℚ) := by
  refine ⟨Algebra.adjoin ℤ (Set.range F.coeff),
    Subalgebra.fg_def.mpr ⟨_, F.finite_range_coeff, rfl⟩,fun k => ?_⟩
  rw [Polynomial.coeff_coe]
  exact Algebra.subset_adjoin (Set.mem_range_self _)

lemma residue_bound {K : Type} [Field K] [CharZero K] {z : K} (B Q : ℚ[X])
    (hb : B.coeff 0 ≠ 0) (hz : aeval z Q = 0)
    (s u : PowerSeries ℚ) (A P : ℚ[X])
    (gu : Good u) (gs : Good s) (hc : PowerSeries.constantCoeff u ≠ 0)
    (hu : PowerSeries.derivative ℚ u * B = u * A)
    (he : PowerSeries.derivative ℚ s * Q = u*P) :
    ∃ T : Subalgebra ℤ ℚ, T.FG ∧ ∀ n : ℕ, ∃ F : ℚ[X],
      aeval z F = (n.factorial : K) * (aeval z B * aeval z (derivative Q))^n * aeval z P ∧
      ∀ k, F.coeff k / ((n+1).factorial : ℚ) ∈ T := by
  obtain ⟨T₁,t₁,h₁⟩ := gs
  obtain ⟨T₂,t₂,h₂⟩ := fg_inv gu
  obtain ⟨T₃,t₃,h₃⟩ := poly_good Q
  obtain ⟨T₄,t₄,h₄⟩ := poly_good B
  let T := (T₁ ⊔ T₂) ⊔ (T₃ ⊔ T₄)
  have hs (k) : PowerSeries.coeff k s ∈ T :=
    (show T₁ ≤ T from le_sup_left.trans le_sup_left) (h₁ k)
  have hi (k) : PowerSeries.coeff k u⁻¹ ∈ T :=
    (show T₂ ≤ T from le_sup_right.trans le_sup_left) (h₂ k)
  have hQ (k) : PowerSeries.coeff k (Q : PowerSeries ℚ) ∈ T :=
    (show T₃ ≤ T from le_sup_left.trans le_sup_right) (h₃ k)
  have hB (k) : PowerSeries.coeff k (B : PowerSeries ℚ) ∈ T :=
    (show T₄ ≤ T from le_sup_right.trans le_sup_right) (h₄ k)
  have hpow (m k : ℕ) : PowerSeries.coeff k ((B : PowerSeries ℚ)^m) ∈ T := by
    induction m generalizing k with
    | zero => rw [pow_zero,PowerSeries.coeff_one]; split <;> simp
    | succ m ih => rw [pow_succ];exact mul_coeff ih hB _
  refine ⟨T,(t₁.sup t₂).sup (t₃.sup t₄),fun n => ?_⟩
  obtain ⟨F,hf,ez⟩ := iter_form B Q hb hz n u A P hu
  refine ⟨F,ez,fun k => ?_⟩
  let Z := (PowerSeries.derivative ℚ)^[n]
    (PowerSeries.derivative ℚ s * (Q : PowerSeries ℚ)^(n+1))
  let c := ((n+1).factorial : ℚ)⁻¹
  have hv (j) : PowerSeries.coeff j (c • Z) ∈ T := by
    rw [PowerSeries.coeff_smul,smul_eq_mul,mul_comm,← div_eq_mul_inv]
    exact divided_series Q s T hs hQ n j
  have e : c • (F : PowerSeries ℚ) = (c • Z) * (B : PowerSeries ℚ)^n * u⁻¹ := by
    rw [smul_mul_assoc,smul_mul_assoc]
    dsimp only [Z]
    rw [pow_succ' (Q : PowerSeries ℚ),← mul_assoc,he,hf,mul_comm u,mul_assoc,
      PowerSeries.mul_inv_cancel _ hc,mul_one]
  have h := mul_coeff (mul_coeff hv (hpow n)) hi k
  rw [← e,PowerSeries.coeff_smul,Polynomial.coeff_coe,smul_eq_mul,mul_comm] at h
  rwa [div_eq_mul_inv]

lemma simple {P Q A B : ℚ[X]} {s u : PowerSeries ℚ}
    (hb : B.coeff 0 ≠ 0) (gu : Good u) (gs : Good s) (hc : PowerSeries.constantCoeff u ≠ 0)
    (hu : PowerSeries.derivative ℚ u * B = u * A)
    (he : PowerSeries.derivative ℚ s * Q = u*P)
    {K : Type} [Field K] [CharZero K] {z : K} (hz : aeval z Q = 0)
    (hd : aeval z B * aeval z (derivative Q) ≠ 0) : aeval z P = 0 := by
  by_contra hp
  obtain ⟨T,hT,hf⟩ := residue_bound B Q hb hz s u A P gu gs hc hu he
  let ψ := (Rat.castHom K).toIntAlgHom
  let U : Set K := {z, (aeval z P)⁻¹, (aeval z B * aeval z (derivative Q))⁻¹}
  let R := T.map ψ ⊔ Algebra.adjoin ℤ U
  have hR : R.FG := (hT.map ψ).sup (Subalgebra.fg_def.mpr ⟨U, by simp [U], rfl⟩)
  have sub : U ⊆ R := fun x hx => (show Algebra.adjoin ℤ U ≤ R from le_sup_right)
    (Algebra.subset_adjoin hx)
  apply missing_inverse R hR
  intro n
  obtain ⟨F,ez,hmem⟩ := hf n
  have mem : aeval z F / ((n+1).factorial : K) ∈ R := by
    rw [aeval_eq_sum_range, Finset.sum_div]
    apply R.sum_mem
    intro i _
    have hmem' : ψ (F.coeff i / ((n+1).factorial : ℚ)) ∈ R :=
      (show T.map ψ ≤ R from le_sup_left) (Subalgebra.mem_map.mpr ⟨_,hmem i,rfl⟩)
    change ((F.coeff i / ((n+1).factorial : ℚ) : ℚ) : K) ∈ R at hmem'
    rw [Rat.cast_div,Rat.cast_natCast] at hmem'
    rw [Algebra.smul_def,eq_ratCast,mul_div_right_comm]
    exact R.mul_mem hmem' (R.pow_mem (sub (by simp [U])) _)
  have h := R.mul_mem (R.mul_mem mem
    (show (aeval z P)⁻¹ ∈ R from sub (by simp [U])))
    (R.pow_mem (show (aeval z B * aeval z (derivative Q))⁻¹ ∈ R from sub (by simp [U])) n)
  rw [ez, Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ] at h
  convert h using 1
  have hfac : (n.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [inv_pow]
  field_simp

end Twisted

/- # Hermite reduction of poles disjoint from the logarithmic singularities -/
namespace Twisted
open Polynomial ArithmeticIntegration BinomialIntegral

lemma drop {P q L A B : ℚ[X]} {s u : PowerSeries ℚ}
    (hb : B.coeff 0 ≠ 0) (gu : Good u) (gs : Good s) (hc : PowerSeries.constantCoeff u ≠ 0)
    (hu : PowerSeries.derivative ℚ u * B = u * A)
    (he : PowerSeries.derivative ℚ s * ↑(q*L) = u*P)
    (hq : Irreducible q) (hL : ¬ q ∣ L) (hB : IsCoprime q B) : q ∣ P := by
  have : Fact (Irreducible q) := ⟨hq⟩
  let z := AdjoinRoot.root q
  have hz : aeval z q = 0 := (AdjoinRoot.aeval_eq (f := q) q).trans AdjoinRoot.mk_self
  have nonzero {F : ℚ[X]} (h : IsCoprime q F) : aeval z F ≠ 0 :=
    ((isCoprime_iff_aeval_ne_zero q F).mp h z).resolve_left (not_not.mpr hz)
  apply AdjoinRoot.mk_eq_zero.mp
  rw [← AdjoinRoot.aeval_eq]
  apply simple hb gu gs hc hu he (z := z) (by rw [map_mul,hz,zero_mul])
  rw [derivative_mul,map_add,map_mul,map_mul,hz,zero_mul,add_zero]
  exact mul_ne_zero (nonzero hB) (mul_ne_zero (nonzero hq.separable)
    (nonzero (hq.coprime_iff_not_dvd.mpr hL)))

set_option maxHeartbeats 650000 in
lemma lower (n : ℕ) (P q L A B : ℚ[X]) (u : PowerSeries ℚ)
    (gu : Good u) (au : Alg u)
    (hu : PowerSeries.derivative ℚ u * B = u * A)
    (hq : Irreducible q) (hL : ¬ q ∣ L) (hc : q.coeff 0 ≠ 0)
    (hB : IsCoprime q B) :
    ∃ t : PowerSeries ℚ, ∃ W : ℚ[X], Good t ∧ Alg t ∧
      PowerSeries.derivative ℚ t * ↑(q^(n+2)*L) + u*↑(q*W) = u*P := by
  obtain ⟨a,b,h⟩ := hB
  obtain ⟨U,F,t,ht,gt,dt⟩ := ArithmeticIntegration.peel n (P*b) q L hq hL hc
  have hq' : (q^(n+1)).coeff 0 ≠ 0 := by
    rw [← constantCoeff_coe,coe_pow,map_pow,constantCoeff_coe];exact pow_ne_zero _ hc
  let W := P*a + B*F - (derivative B+A)*U*L
  refine ⟨t*(B : PowerSeries ℚ)*u,W,fg_mul (f := t*(B : PowerSeries ℚ)) (g := u) (fg_mul (f := t) (g := (B : PowerSeries ℚ)) gt (poly_good B)) gu,
    ((alg_frac hq' ht).mul (alg_coe B)).mul au,?_⟩
  have he := congrArg (fun R : ℚ[X] => (R : PowerSeries ℚ)) h
  rw [Derivation.leibniz,Derivation.leibniz,PowerSeries.derivative_coe]
  unfold W
  simp only [smul_eq_mul,coe_add,coe_mul,coe_sub,coe_one] at dt he ⊢
  rw [show q^(n+2) = q^(n+1)*q from pow_succ _ _,coe_mul] at dt ⊢
  linear_combination u*(B : PowerSeries ℚ)*dt +
    u*↑P*he + t*↑(q^(n+1))*↑q*↑L*hu + u*(↑(derivative B)+↑A)*↑q*↑L*ht

end Twisted

/- # Rational weights away from the singularities -/
namespace Twisted
open Polynomial ArithmeticIntegration BinomialIntegral

lemma rational_weight (u : PowerSeries ℚ) (A B : ℚ[X])
    (hb : B.coeff 0 ≠ 0) (gu : Good u) (au : Alg u) (hc : PowerSeries.constantCoeff u ≠ 0)
    (hu : PowerSeries.derivative ℚ u * B = u * A)
    (base : ∀ (s : PowerSeries ℚ) (P : ℚ[X]), Good s →
      PowerSeries.derivative ℚ s = (P : PowerSeries ℚ)*u → Alg s)
    (s : PowerSeries ℚ) (P Q : ℚ[X]) (gs : Good s)
    (he : PowerSeries.derivative ℚ s * ↑Q = u*P)
    (hq0 : Q.coeff 0 ≠ 0) (hcp : IsCoprime Q B) : Alg s := by
  by_cases hd : Q.natDegree = 0
  · apply base s (C (Q.coeff 0)⁻¹ * P) gs
    have h := Polynomial.eq_C_of_natDegree_eq_zero hd
    rw [h,coe_C] at he
    rw [coe_mul,coe_C,mul_assoc,mul_comm (P : PowerSeries ℚ) u,← he,mul_left_comm,
      ← map_mul,inv_mul_cancel₀ hq0,map_one,mul_one]
  obtain ⟨q,hq,hdiv⟩ := exists_irreducible_of_natDegree_ne_zero hd
  have hQ : Q ≠ 0 := by rintro rfl; simp at hq0
  obtain ⟨m,L,hl,hm⟩ := WfDvdMonoid.max_power_factor hQ hq
  obtain _|m := m
  · rw [pow_zero,one_mul] at hm
    exact (hl (hm ▸ hdiv)).elim
  let D := q^m * L
  have hd' : Q = q * D := by rw [hm,pow_succ',mul_assoc]
  have hc' := hq0
  rw [hd',regular_mul,mul_ne_zero_iff] at hc'
  have hD : D ≠ 0 := by intro h; exact hc'.2 (by rw [h]; simp)
  have hlt : D.natDegree < Q.natDegree := by
    rw [hd', natDegree_mul hq.ne_zero hD]
    exact Nat.lt_add_of_pos_left hq.natDegree_pos
  rw [hd',IsCoprime.mul_left_iff] at hcp
  have hcancel {t : PowerSeries ℚ} {W : ℚ[X]}
      (e : PowerSeries.derivative ℚ t * ↑Q = u*↑(q * W)) :
      PowerSeries.derivative ℚ t * ↑D = u*↑W := by
    rw [hd',Polynomial.coe_mul q D,Polynomial.coe_mul q W,mul_left_comm,
      mul_left_comm u] at e
    exact mul_left_cancel₀ (show (q : PowerSeries ℚ) ≠ 0 by
      intro h; exact hq.ne_zero ((Polynomial.coe_injective ℚ) (h.trans Polynomial.coe_zero.symm))) e
  cases m with
  | zero =>
    rw [pow_one] at hm
    obtain ⟨W,e⟩ := drop hb gu gs hc hu (hm ▸ he) hq hl hcp.1
    exact rational_weight u A B hb gu au hc hu base s W D gs
      (hcancel (he.trans (by rw [e]))) hc'.2 hcp.2
  | succ n =>
    obtain ⟨t,W,gt,at',hder⟩ := lower n P q L A B u gu au hu hq hl hc'.1 hcp.1
    obtain ⟨S,hspec⟩ := good_algebra
    have gst := (hspec (s-t)).mp (S.sub_mem ((hspec s).mpr gs) ((hspec t).mpr gt))
    have hed : PowerSeries.derivative ℚ (s-t) * ↑Q = u*↑(q * W) := by
      rw [map_sub,sub_mul,he,hm]
      exact sub_eq_of_eq_add' hder.symm
    have hst := rational_weight u A B hb gu au hc hu base (s-t) W D gst
      (hcancel hed) hc'.2 hcp.2
    simpa using hst.add at'
termination_by Q.natDegree
decreasing_by all_goals exact hlt
end Twisted

/- # Arbitrary rational weights for a two-pole binomial differential -/
namespace BinomialIntegral
open PowerSeries ArithmeticIntegration

lemma move_pole {a b r t : ℚ} {s u : PowerSeries ℚ} {P Q : Polynomial ℚ}
    (ha : a ≠ 0) (gu : Good u) (hu : constantCoeff u ≠ 0)
    (he : Form a b r t u) (hq : Q.coeff 0 ≠ 0)
    (ds : derivative ℚ s * Q = u * P)
    (h : Polynomial.X + Polynomial.C a ∣ Q) :
    ∃ (R : Polynomial ℚ) (v : PowerSeries ℚ), R.natDegree < Q.natDegree ∧
      Good v ∧ constantCoeff v ≠ 0 ∧ Form a b (r-1) t v ∧
      R.coeff 0 ≠ 0 ∧ derivative ℚ s * R = v * P := by
  obtain ⟨R,hr⟩ := h
  let L := Polynomial.X + Polynomial.C a
  obtain ⟨v,hv,hf⟩ := Form.down (r := r-1) (by simpa using he : Form a b (r-1+1) t u) ha
  have hR : R.coeff 0 ≠ 0 := by
    rw [hr,regular_mul] at hq
    exact right_ne_zero_of_mul hq
  have hc : constantCoeff v ≠ 0 := by
    rw [hv,map_mul] at hu;exact right_ne_zero_of_mul hu
  refine ⟨R,v,?_,?_,hc,hf,hR,?_⟩
  · have hR' : R ≠ 0 := fun e => hR (by simp [e])
    have hl : L.natDegree = 1 := Polynomial.natDegree_X_add_C _
    have hl' : L ≠ 0 := by intro e;simp [e] at hl
    rw [hr,Polynomial.natDegree_mul hl' hR',hl];omega
  · have hg := fg_mul (fg_inv (good_lin a)) gu
    rwa [hv,← mul_assoc,PowerSeries.inv_mul_cancel _ (by simp [lin,ha]),one_mul] at hg
  · rw [hr,Polynomial.coe_mul,Polynomial.coe_add,Polynomial.coe_X,Polynomial.coe_C,
      hv,mul_left_comm,mul_assoc (lin a)] at ds
    exact mul_left_cancel₀ (lin_ne a) ds

theorem rational_beta {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : b ≠ a)
    (s : PowerSeries ℚ) (gs : Good s) (P Q : Polynomial ℚ)
    (u : PowerSeries ℚ) (r t : ℚ) (gu : Good u) (hu : constantCoeff u ≠ 0)
    (he : Form a b r t u) (hq : Q.coeff 0 ≠ 0)
    (ds : derivative ℚ s * Q = u * P) : Alg s := by
  by_cases hl : Polynomial.X + Polynomial.C a ∣ Q
  · obtain ⟨R,v,hlt,gv,hv,hf,hr,hd⟩ := move_pole ha gu hu he hq ds hl
    exact rational_beta ha hb hab s gs P R v _ _ gv hv hf hr hd
  by_cases hr : Polynomial.X + Polynomial.C b ∣ Q
  · obtain ⟨R,v,hlt,gv,hv,hf,hq',hd⟩ := move_pole hb gu hu he.swap hq ds hr
    exact rational_beta ha hb hab s gs P R v _ _ gv hv hf.swap hq' hd
  let L (c : ℚ) := Polynomial.X + Polynomial.C c
  have irr (c : ℚ) : Irreducible (L c) := by
    simpa [L,sub_eq_add_neg] using Polynomial.irreducible_X_sub_C (-c)
  let A := Polynomial.C r*L b + Polynomial.C t*L a
  let B := L a*L b
  have hc : IsCoprime Q B := IsCoprime.mul_right
    ((irr a).coprime_iff_not_dvd.mpr hl).symm ((irr b).coprime_iff_not_dvd.mpr hr).symm
  have h0 : B.coeff 0 ≠ 0 := by
    unfold B;rw [regular_mul];simp [L,ha,hb]
  have du : derivative ℚ u * B = u*A := by
    simpa [B,A,L,Form,lin] using he
  refine Twisted.rational_weight u A B h0 gu (he.alg ha hb) hu du ?_ s P Q gs ds hq hc
  exact fun _ _ gz hz => weighted_beta ha hb hab gz gu hu he _ hz
termination_by Q.natDegree
decreasing_by all_goals exact hlt
end BinomialIntegral

/- # Conversion of the log derivative into a weighted beta integral -/
namespace CommonTime
open PowerSeries BinomialIntegral ArithmeticIntegration
variable {ι : Type} [Fintype ι]

lemma linear_factor_signed (d : ℚ) (hd : d ≠ 0) (N : PowerSeries ℚ)
    (h : (1-C d*X)*N = -C d) : lin (-(d⁻¹)) * N = 1 := by
  have h0 : C d ≠ (0 : PowerSeries ℚ) := by
    intro h; apply hd
    simpa using congrArg constantCoeff h
  have e : C d * lin (-(d⁻¹)) = -(1-C d*X) := by
    unfold lin
    rw [map_neg,mul_add,mul_neg,← map_mul,mul_inv_cancel₀ hd,map_one];ring
  apply mul_left_cancel₀ h0
  rw [← mul_assoc,e,neg_mul,h,neg_neg,mul_one]

lemma remove_signed (s : PowerSeries ℚ) (hs : Good s)
    (hs' : constantCoeff (derivative ℚ s) = 1)
    (d : ι → ℚ) (n : ι → ℤ) (N : ι → PowerSeries ℚ)
    (hn : ∀ i, (1-C (d i)*X)*N i = -C (d i))
    (j k : ι) (hj : d j ≠ 0) (hk : d k ≠ 0) (hne : d j ≠ d k)
    (a b : ℚ) (hd : derivative ℚ (derivative ℚ s) = derivative ℚ s *
      ((C a*N j+C b*N k) + ∑ i, (n i : PowerSeries ℚ)*N i)) :
    Alg s ∧ Alg (derivative ℚ s) := by
  let L (i : ι) : PowerSeries ℚ := 1-C (d i)*X
  let P (m : ι → ℕ) : Polynomial ℚ := ∏ i, (1-Polynomial.C (d i)*Polynomial.X) ^ m i
  let p (i) := (n i).toNat
  let q (i) := (-n i).toNat
  have hL (i) : derivative ℚ (L i) = L i*N i := by
    unfold L;rw [hn];simp
  have hP (m) : (P m : PowerSeries ℚ) = ∏ i, L i ^ m i := by
    unfold P L
    rw [← evalX,map_prod]
    simp only [map_pow,map_sub,map_mul,map_one,Polynomial.aeval_X,Polynomial.aeval_C,
      PowerSeries.algebraMap_eq]
  have hp (m) : constantCoeff (P m : PowerSeries ℚ) = 1 := by rw [hP];simp [L,map_prod]
  have dp (m) : derivative ℚ (P m : PowerSeries ℚ) =
      (P m : PowerSeries ℚ) * ∑ i, (m i : PowerSeries ℚ) * N i := by
    rw [hP];exact prod_log _ _ (fun i => power_log _ _ _ (hL i)) Finset.univ
  let R := (P p : PowerSeries ℚ) * (P q : PowerSeries ℚ)⁻¹
  have hR : constantCoeff R = 1 := by unfold R;rw [map_mul,constantCoeff_inv,hp,hp];simp
  have dR : derivative ℚ R = R * ∑ i, (n i : PowerSeries ℚ) * N i := by
    unfold R
    rw [ratio_log _ _ _ _ (hp q) (dp p) (dp q),← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have e := congrArg (fun z : ℤ => (z : PowerSeries ℚ)) (Int.toNat_sub_toNat_neg (n i))
    simp only [Int.cast_sub,Int.cast_natCast] at e
    rw [← sub_mul];exact congrArg (· * N i) e
  have gR : Good R := fg_mul (Twisted.poly_good _) (fg_inv (Twisted.poly_good _))
  have aR : Alg R := (alg_coe _).mul (alg_inv (alg_coe _) (by rw [hp];exact one_ne_zero))
  let u := derivative ℚ s * R⁻¹
  have hu : constantCoeff u ≠ 0 := by
    unfold u;rw [map_mul,constantCoeff_inv,hs',hR];simp
  have ds : derivative ℚ s = R * u := by
    unfold u;rw [mul_left_comm,PowerSeries.mul_inv_cancel _ (by simp [hR]),mul_one]
  have ds' : derivative ℚ s * (P q : PowerSeries ℚ) = u * ↑(P p) := by
    rw [ds,mul_comm R,mul_assoc]
    unfold R;rw [mul_assoc (P p : PowerSeries ℚ),
      PowerSeries.inv_mul_cancel _ (by simp [hp]),mul_one]
  have du : derivative ℚ u = u*(C a*N j+C b*N k) := by
    unfold u;rw [ratio_log _ _ _ _ hR hd dR,add_sub_cancel_right]
  have hf : Form (-(d j)⁻¹) (-(d k)⁻¹) a b u := by
    unfold Form;rw [du]
    linear_combination u*C a*lin (-(d k)⁻¹) * linear_factor_signed _ hj _ (hn j) +
      u*C b*lin (-(d j)⁻¹) * linear_factor_signed _ hk _ (hn k)
  have ha : -(d j)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hj)
  have hb : -(d k)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hk)
  have hab : -(d k)⁻¹ ≠ -(d j)⁻¹ := by simpa using hne.symm
  have gu : Good u := fg_mul hs.deriv (fg_inv gR)
  have hq : (P q).coeff 0 ≠ 0 := by rw [← Polynomial.constantCoeff_coe,hp];exact one_ne_zero
  exact ⟨rational_beta ha hb hab _ hs _ _ u _ _ gu hu hf hq ds',ds.symm ▸ aR.mul (hf.alg ha hb)⟩
end CommonTime

/- # Two unrestricted exponents -/
namespace CommonTime
open PowerSeries BinomialIntegral ArithmeticIntegration
variable {ι : Type} [Fintype ι]

lemma two_exponents (y : ι → PowerSeries ℚ) (M : PowerSeries ℚ) (d : ι → ℚ)
    (hy : ∀ l, constantCoeff (y l) = 1) (gy : ∀ l, Good (y l))
    (dy : ∀ l, derivative ℚ (y l) = y l * (M+C (d l)*y l))
    (n : ι → ℤ) (j k : ι) (hj : d j ≠ 0) (hk : d k ≠ 0) (hne : d j ≠ d k) (a b : ℚ)
    (hm : M = (C a*(C (d j)*y j)+C b*(C (d k)*y k)) +
      ∑ i, (n i : PowerSeries ℚ)*(C (d i)*y i)) :
    ∀ i, Alg (y i) := by
  obtain ⟨t,V,ht,gt,hv,dt,dv,he⟩ := common_time y M d j k hne hy gy dy
  have h1 : coeff 1 t ≠ 0 := by
    have h := congrArg constantCoeff dt
    rw [hv,← coeff_zero_eq_constantCoeff,coeff_derivative] at h
    simpa using h.trans_ne one_ne_zero
  obtain ⟨s,hs,e,e',gs⟩ := revert_fg t ht h1 gt
  have hh : HasSubst s := HasSubst.of_constantCoeff_zero hs
  let φ : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ := substAlgHom hh
  have ep : ⇑φ = subst s := coe_substAlgHom hh
  have cc (r : ℚ) : φ (C r) = C r := φ.commutes r
  have et : φ t = X := by rw [ep,e]
  let D := derivative ℚ s
  have hi : φ V * D = 1 := by unfold D;rw [← dt,ep,← derivative_subst hh,e,derivative_X]
  have hD : constantCoeff D = 1 := by
    have h := congrArg constantCoeff hi
    have h0 : constantCoeff (φ V) = 1 := by
      have e0 : constantCoeff (φ (V-1)) = 0 := by
        rw [ep]; exact constantCoeff_subst_eq_zero hs _ (by simp [hv])
      rwa [map_sub,map_one,map_sub,map_one,sub_eq_zero] at e0
    rwa [map_mul,h0,one_mul,map_one] at h
  let N := fun i => -(φ (C (d i)*y i)*D)
  have hN (i) : (1-C (d i)*X)*N i = -C (d i) := by
    have h := congrArg φ (he i)
    rw [map_mul,map_sub,map_one,map_mul,cc,et] at h
    unfold N
    rw [map_mul,cc]
    linear_combination -C (d i)*D*h - C (d i)*hi
  have dV : derivative ℚ (φ V) = φ M := by
    rw [ep,derivative_subst hh,dv,subst_mul hh]
    rw [ep] at hi
    unfold D at hi
    linear_combination subst s M * hi
  have dD : derivative ℚ D = D * (-(φ M * D)) := by
    have hc := congrArg (derivative ℚ) hi
    rw [Derivation.leibniz,dV,smul_eq_mul,smul_eq_mul,show derivative ℚ 1 = 0 by simp] at hc
    linear_combination D*hc - derivative ℚ D*hi
  have dm : -(φ M * D) = (C a*N j+C b*N k) + ∑ i, (n i : PowerSeries ℚ)*N i := by
    rw [hm,map_add,map_add,map_mul,map_mul,cc,cc,map_sum,add_mul,neg_add,Finset.sum_mul,
      ← Finset.sum_neg_distrib]
    congr 1
    · unfold N;simp only [map_mul,cc];ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      unfold N;rw [map_mul,map_intCast];ring
  rw [dm] at dD
  obtain ⟨as',ad⟩ := remove_signed s gs hD d n N hN j k hj hk hne a b dD
  have at' := reversion_algebraic ht e' as'
  have aw := alg_comp ht at' hs e ad
  have ew : subst t (derivative ℚ s)*V = 1 := by
    rw [← dt,← derivative_subst (HasSubst.of_constantCoeff_zero ht),e',derivative_X]
  let : Invertible (subst t (derivative ℚ s)) := ⟨V,by rw [mul_comm,ew],ew⟩
  exact fun i => recover _ _ _ _ ht at' (IsAlgebraic.invOf aw) (he i)
end CommonTime

/- # A diagonal matrix plus a common row, with two arbitrary exceptions -/
namespace CommonTime
open PowerSeries BinomialIntegral
variable {ι : Type} [Fintype ι]

lemma any_pair (y : ι → PowerSeries ℚ) (M : PowerSeries ℚ) (d : ι → ℚ)
    (hy : ∀ l, constantCoeff (y l) = 1) (gy : ∀ l, Good (y l))
    (dy : ∀ l, derivative ℚ (y l) = y l * (M+C (d l)*y l))
    (m : ι → ℤ) (j k : ι) (a b : ℚ)
    (hm : M = (C a*(C (d j)*y j)+C b*(C (d k)*y k)) +
      ∑ i, (m i : PowerSeries ℚ)*(C (d i)*y i)) :
    ∀ i, Alg (y i) := by
  by_cases hj : d j = 0
  · rw [hj,map_zero,zero_mul,mul_zero,zero_add] at hm
    exact one_fraction _ _ _ hy gy dy m k b hm
  by_cases hk : d k = 0
  · rw [hk,map_zero,zero_mul,mul_zero,add_zero] at hm
    exact one_fraction _ _ _ hy gy dy m j a hm
  by_cases h : d j = d k
  · rw [h,same_diagonal y M d hy dy h,← add_mul,← map_add] at hm
    exact one_fraction _ _ _ hy gy dy m k (a+b) hm
  exact two_exponents y M d hy gy dy m j k hj hk h a b hm

/-- When all rows agree up to diagonal entries, two ratios between common
entries and diagonal increments may be arbitrary rationals. This includes
both signs for all other integer ratios. -/
theorem two_exceptions [DecidableEq ι] (A : ι → ι → ℤ) (d : ι → ℚ) (m : ι → ℤ)
    (j k : ι) (a b : ℚ)
    (hA : ∀ i l, (A i l : ℚ) =
      ((if j = l then a*d l else 0) + (if k = l then b*d l else 0) + m l*d l) +
      if i = l then d i else 0)
    (z : ι → ℕ → ℤ) (h0 : ∀ i, z i 0 = 1)
    (he : ∀ i (n : ℕ), ((n : ℤ) + 1) * z i (n + 1) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, z i p.1 * ∑ l, A i l * z l p.2) :
    ∀ i, IsAlgebraic (Polynomial ℚ) (mk fun n => (z i n : ℚ)) := by
  obtain ⟨hy,gy,dy⟩ := matrix_form A d _ hA z h0 he
  apply any_pair _ _ d hy gy dy m j k a b
  simp [map_add,map_mul,add_mul,Finset.sum_add_distrib,apply_ite C,ite_mul,mul_assoc]
end CommonTime

namespace CommonTime
open PowerSeries BinomialIntegral ArithmeticIntegration
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma shift_weights (N W : ι → PowerSeries ℚ) (m : ι → ℤ)
    (j k l : ι) (hjl : j ≠ l) (hkl : k ≠ l)
    (a b c : ℚ) (h : ℤ) (hab : a+b+c = h)
    (eq : ∀ i, W i = N i - N l - (if l = i then N l else 0)) :
    ∃ n : ι → ℤ, (C a*N j+C b*N k+C c*N l) + ∑ i, (m i : PowerSeries ℚ)*N i + 2*N l =
      (C a*W j+C b*W k) + ∑ i, (n i : PowerSeries ℚ)*W i := by
  let r := -(h+(∑ i, m i)+m l+2)
  refine ⟨fun i => m i + if l = i then r else 0,?_⟩
  have e : ∑ i, (m i : PowerSeries ℚ)*W i =
      ∑ i, (m i : PowerSeries ℚ)*N i - ((∑ i, m i : ℤ) : PowerSeries ℚ)*N l -
        (m l : PowerSeries ℚ)*N l := by
    simp [eq,mul_sub,Finset.sum_sub_distrib,mul_ite,Finset.sum_mul]
  have eh : C a+C b+C c = (h : PowerSeries ℚ) := by rw [← map_add,← map_add,hab];simp
  simp only [Int.cast_add,add_mul,Finset.sum_add_distrib,e]
  simp [eq,apply_ite (Int.cast : ℤ → PowerSeries ℚ),ite_mul,hjl.symm,hkl.symm,r]
  linear_combination N l * eh

end CommonTime

namespace CommonTime
open PowerSeries BinomialIntegral ArithmeticIntegration
variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma three_system (y : ι → PowerSeries ℚ) (M : PowerSeries ℚ) (d : ι → ℚ)
    (hy : ∀ l, constantCoeff (y l) = 1) (gy : ∀ l, Good (y l))
    (dy : ∀ l, derivative ℚ (y l) = y l * (M+C (d l)*y l))
    (m : ι → ℤ) (j k l : ι) (a b c : ℚ) (h : ℤ) (hab : a+b+c = h)
    (hm : M = (C a*(C (d j)*y j)+C b*(C (d k)*y k)+C c*(C (d l)*y l)) +
      ∑ i, (m i : PowerSeries ℚ)*(C (d i)*y i)) :
    ∀ i, Alg (y i) := by
  by_cases hj : d j = 0
  · rw [hj,map_zero,zero_mul,mul_zero,zero_add] at hm
    exact any_pair _ _ _ hy gy dy m k l b c hm
  by_cases hkl : k = l
  · subst k
    rw [add_assoc (C a * _),← add_mul,← map_add] at hm
    exact any_pair _ _ _ hy gy dy m j l a (b+c) hm
  by_cases hne : d j = d l
  · rw [hne,same_diagonal y M d hy dy hne,add_comm (C a * _),
      add_assoc (C b * _),← add_mul,← map_add] at hm
    exact any_pair _ _ _ hy gy dy m k l b (a+c) hm
  have hjl : j ≠ l := fun e => hne (congrArg d e)
  obtain ⟨t,V,ht,gt,_,dt,_,he⟩ := common_time y M d j l hne hy gy dy
  let L := 1-C (d l)*t
  let N i := C (d i)*y i
  let U i := if l = i then y i else y i * L⁻¹
  let r i := if l = i then -d l else d i-d l
  let W i := C (r i)*U i
  have hL : constantCoeff L = 1 := by simp [L,ht]
  have hI := PowerSeries.inv_mul_cancel L (by simp [hL])
  have dL : derivative ℚ L = L*(-N l) := by
    have e : y l * L = V := he l
    unfold L N
    rw [map_sub,Derivation.leibniz,dt,← e]
    simp [smul_eq_mul,L]
    ring
  obtain ⟨S,hS⟩ := good_algebra
  have gL : Good L := (hS _).mp (S.sub_mem (one_mem S)
    (S.mul_mem ((hS _).mpr (fg_const _)) ((hS _).mpr gt)))
  have hU (i) : constantCoeff (U i) = 1 := by
    unfold U;split <;> simp [hy,constantCoeff_inv,hL]
  have gU (i) : Good (U i) := by
    unfold U;split
    · exact gy _
    · exact fg_mul (gy _) (fg_inv gL)
  have eq (i) : W i = N i - N l - (if l = i then N l else 0) := by
    by_cases hi : l = i
    · subst i;simp [W,N,r,U]
    have e : (N i-N l)*L = (C (d i)-C (d l))*y i := by
      unfold N L
      linear_combination C (d l) * (he i) - C (d l) * (he l)
    simp only [W,r,U,if_neg hi,map_sub,sub_zero,← mul_assoc,← e]
    rw [mul_assoc,PowerSeries.mul_inv_cancel _ (by simp [hL]),mul_one]
  have dU (i) : derivative ℚ (U i) = U i * (M+2*N l+C (r i)*U i) := by
    change _ = U i * (M+2*N l+W i)
    rw [eq]
    by_cases hi : l = i
    · subst i;simp only [U,if_true,dy,N];ring
    simp only [U,if_neg hi,ratio_log _ _ _ _ hL (dy i) dL,N]
    ring
  obtain ⟨n,hn⟩ := shift_weights N W m j k l hjl hkl a b c h hab eq
  have au := any_pair U (M+2*N l) r hU gU dU n j k a b (by rw [hm];exact hn)
  have hl : U l = y l := by simp [U]
  have hu (i) (hi : i ≠ l) : U i * L = y i := by
    simp only [U,if_neg hi.symm,mul_assoc,hI,mul_one]
  have e : (1-C (d j)*t)*U j = U l := by
    apply mul_right_cancel₀ (show L ≠ 0 by intro h; simp [h] at hL)
    rw [mul_assoc,hu j hjl,mul_comm,he,hl]
    exact (he l).symm
  have et : 1-C (d j)*t = U l*(U j)⁻¹ := by
    rw [← e,mul_assoc,PowerSeries.mul_inv_cancel _ (by simp [hU]),mul_one]
  have one : Alg 1 := by simpa using alg_C 1
  have at' : Alg t := by
    have p : t = C (d j)⁻¹ * (1-U l*(U j)⁻¹) := by
      rw [← et,sub_sub_cancel,← mul_assoc,← map_mul,inv_mul_cancel₀ hj,map_one,one_mul]
    rw [p]
    exact (alg_C _).mul (one.sub ((au l).mul (alg_inv (au j) (by simp [hU]))))
  have al : Alg L := one.sub ((alg_C _).mul at')
  intro i
  by_cases h : i = l
  · rw [h,← hl];exact au l
  rw [← hu i h]
  exact (au i).mul al

end CommonTime

namespace CommonTime
open PowerSeries
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Three unrestricted rational shifts whose sum is integral. -/
theorem three_exceptions (A : ι → ι → ℤ) (d : ι → ℚ) (m : ι → ℤ)
    (j k l : ι) (a b c : ℚ) (h : ℤ) (hab : a+b+c = h)
    (hA : ∀ i s, (A i s : ℚ) =
      ((if j = s then a*d s else 0) + (if k = s then b*d s else 0) +
        (if l = s then c*d s else 0) + m s*d s) + if i = s then d i else 0)
    (z : ι → ℕ → ℤ) (h0 : ∀ i, z i 0 = 1)
    (he : ∀ i (n : ℕ), ((n : ℤ) + 1) * z i (n + 1) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, z i p.1 * ∑ s, A i s * z s p.2) :
    ∀ i, IsAlgebraic (Polynomial ℚ) (mk fun n => (z i n : ℚ)) := by
  obtain ⟨hy,gy,dy⟩ := matrix_form A d _ hA z h0 he
  apply three_system _ _ d hy gy dy m j k l a b c h hab
  simp [map_add,map_mul,add_mul,Finset.sum_add_distrib,apply_ite C,ite_mul,mul_assoc]

end CommonTime
