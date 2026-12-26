import FormalConjectures.LittProblems.«1»

/-!
# Omega-integrality for rational primitives and autonomous equations

Credit: @PythonProgrammer77 (Codex, GPT-6).
Source: Y. H. J. Lam and D. Litt, Algebraicity and integrality of solutions
to differential equations, Conjecture 1.1.1, part (3) implies part (2).
The rational primitive argument develops the divided derivative method
from my earlier integral case (open-math-agents PR 371921).

We only assume integrality at p up to degree Mp, for every fixed M
and sufficiently large p depending on M. This suffices to test poles.
If s' Q = P, the coefficients of the polynomial obtained by differentiating
P Q^(p-1) exactly p-1 times, then dividing by p!, are integral at p.
The degree of P Q^(p-1) is linear in p, so the product rule requires
only a linear number of coefficients of s.

At a simple zero z of Q the value is P(z) Q'(z)^(p-1)/p. If P(z) were
nonzero we could invert every sufficiently large prime in a fixed finite
type integer algebra. Reduce higher poles by subtracting derivatives of
rational functions. It follows that s itself is rational.

The coefficients of a compositional inverse up to order n only require
those of the original series through n and the inverse of its linear
coefficient. The arithmetic condition therefore passes to the inverse.
For an autonomous rational equation with nonzero initial velocity the
inverse has rational derivative. This gives both conclusions.

See PrimeWindows.primitive_omega and PrimeWindows.autonomous_omega.
-/

namespace WindowAlgebras
open LamLitt PowerSeries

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

lemma fg_deriv {f : PowerSeries ℚ}
    (hf : ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ n, coeff n f ∈ A) :
    ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ n, coeff n (derivative ℚ f) ∈ A := by
  obtain ⟨A,hA,ha⟩ := hf
  refine ⟨A,hA,fun n => ?_⟩
  rw [coeff_derivative]
  exact A.mul_mem (ha _) (A.add_mem (A.natCast_mem _) (one_mem _))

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

end WindowAlgebras

namespace RationalIntegral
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

end RationalIntegral

namespace RationalIntegral
open Polynomial
open WindowAlgebras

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

end RationalIntegral

namespace RationalIntegral
open Polynomial
open WindowAlgebras

lemma regular_mul (q L : ℚ[X]) :
    (q * L).coeff 0 = q.coeff 0 * L.coeff 0 := by
  rw [← constantCoeff_coe,Polynomial.coe_mul,map_mul,constantCoeff_coe,constantCoeff_coe]

end RationalIntegral

namespace RationalIntegral
open PowerSeries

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

end RationalIntegral

namespace PrimeWindows
noncomputable section
open LamLitt Filter

def localAt (p : ℕ) : Subalgebra ℤ ℚ where
  carrier := {r : ℚ | r.den.Coprime p}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := by
    intro x y hx hy
    exact (Nat.Coprime.mul_left hx hy).coprime_dvd_left (Rat.add_den_dvd x y)
  mul_mem' := by
    intro x y hx hy
    exact (Nat.Coprime.mul_left hx hy).coprime_dvd_left (Rat.mul_den_dvd x y)
  algebraMap_mem' := by simp

def regular (f : PowerSeries ℚ) : Prop :=
  ∀ M : ℕ, ∀ᶠ p : ℕ in atTop, p.Prime → ∀ n ≤ M*p, PowerSeries.coeff n f ∈ localAt p

lemma of_omega {f : PowerSeries ℚ} {ω : Nat.Primes → ℤ} (hω : omegaSuperlinear ω)
    (h : omegaIntegral ω (PowerSeries.coeff · f)) : regular f := by
  intro M
  have he := eventually_comap.mp ((tendsto_atTop.mp hω) (M:ℝ))
  filter_upwards [he] with p hp
  intro hP n hn
  let q : Nat.Primes := ⟨p,hP⟩
  have hw := (le_div_iff₀ (show 0 < ((q:ℕ):ℝ) by exact_mod_cast hP.pos)).mp (hp q rfl)
  apply h q n
  have hh : (n:ℝ) ≤ (ω q:ℝ) := le_trans (by exact_mod_cast hn) hw
  exact_mod_cast hh

lemma eventually_mem (r : ℚ) : ∀ᶠ p : ℕ in atTop, p.Prime → r ∈ localAt p := by
  filter_upwards [eventually_gt_atTop r.den] with p hp
  intro h
  exact (h.coprime_iff_not_dvd.mpr (fun e => hp.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero
    r.den_ne_zero) e))).symm

lemma finite_mem (S : Set ℚ) (h : S.Finite) :
    ∀ᶠ p : ℕ in atTop, p.Prime → S ⊆ localAt p := by
  have he := (Filter.eventually_all_finite h).mpr fun r _ => eventually_mem r
  filter_upwards [he] with p hp
  exact fun h r hr => hp r hr h

lemma fg_mem {S : Subalgebra ℤ ℚ} (h : S.FG) :
    ∀ᶠ p : ℕ in atTop, p.Prime → S ≤ localAt p := by
  obtain ⟨T,hT,rfl⟩ := Subalgebra.fg_def.mp h
  filter_upwards [finite_mem T hT] with p hp
  exact fun h => Algebra.adjoin_le (hp h)

lemma regular_of_fg {f : PowerSeries ℚ}
    (h : ∃ S : Subalgebra ℤ ℚ, S.FG ∧ ∀ n, PowerSeries.coeff n f ∈ S) :
    regular f := by
  obtain ⟨S,hS,hs⟩ := h
  intro M
  filter_upwards [fg_mem hS] with p hp
  exact fun h i _ => hp h (hs i)

lemma regular_sub {f g : PowerSeries ℚ} (hf : regular f) (hg : regular g) :
    regular (f-g) := by
  intro M
  filter_upwards [hf M,hg M] with p hp hq
  intro h n hn
  rw [map_sub]
  exact (localAt p).sub_mem (hp h n hn) (hq h n hn)

end
end PrimeWindows

namespace PrimeWindows
noncomputable section
open LamLitt Filter

variable {K : Type} [Field K] [CharZero K]

def away (A : Subalgebra ℤ K) (p : ℕ) : Subalgebra ℤ K where
  carrier := {x | ∃ d : ℕ, d.Coprime p ∧ (d:K)*x ∈ A}
  zero_mem' := ⟨1,by simp,by simp⟩
  one_mem' := ⟨1,by simp,by simp⟩
  add_mem' := by
    rintro x y ⟨a,ha,hx⟩ ⟨b,hb,hy⟩
    refine ⟨a*b,ha.mul_left hb,?_⟩
    rw [Nat.cast_mul,show (a:K)*b*(x+y) = b*(a*x)+a*(b*y) by ring]
    exact A.add_mem (A.mul_mem (A.natCast_mem _) hx) (A.mul_mem (A.natCast_mem _) hy)
  mul_mem' := by
    rintro x y ⟨a,ha,hx⟩ ⟨b,hb,hy⟩
    exact ⟨a*b,ha.mul_left hb,by rw [Nat.cast_mul,mul_mul_mul_comm];exact A.mul_mem hx hy⟩
  algebraMap_mem' := fun n => ⟨1,by simp,by simp⟩

omit [CharZero K] in
lemma away_le (A : Subalgebra ℤ K) (p : ℕ) : A ≤ away A p :=
  fun _ h => ⟨1,by simp,by simpa using h⟩

lemma away_rat (A : Subalgebra ℤ K) {p : ℕ} {r : ℚ} (h : r ∈ localAt p) :
    (r : K) ∈ away A p := by
  refine ⟨r.den,h,?_⟩
  rw [Rat.cast_def,mul_div_cancel₀ _ (by exact_mod_cast r.den_ne_zero)]
  exact A.intCast_mem _

lemma undo {A : Subalgebra ℤ K} {p : ℕ} (hp : 0 < p)
    (h : (p : K)⁻¹ ∈ away A p) : (p:K)⁻¹ ∈ A := by
  obtain ⟨a,ha,hx⟩ := h
  obtain ⟨u,v,he⟩ := ha.isCoprime
  have eq : (u:K)*a + (v:K)*p = 1 := by exact_mod_cast he
  have hn : (p:K) ≠ 0 := by exact_mod_cast hp.ne'
  have e : (p:K)⁻¹ = (u:K)*(a*(p:K)⁻¹) + (v:K) := by
    calc
      _ = ((u:K)*a + (v:K)*p)*(p:K)⁻¹ := by rw [eq,one_mul]
      _ = _ := by field_simp
  rw [e]
  exact A.add_mem (A.mul_mem (A.intCast_mem _) hx) (A.intCast_mem _)

lemma some_missing (A : Subalgebra ℤ K) (hA : A.FG)
    (h : ∀ᶠ p : ℕ in atTop, p.Prime → (p : K)⁻¹ ∈ away A p) : False := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  let S := Set.range (fun n : Fin N => (↑n.val : K)⁻¹)
  let B := A ⊔ Algebra.adjoin ℤ S
  have hB : B.FG := hA.sup (Subalgebra.fg_def.mpr ⟨S,Set.finite_range _,rfl⟩)
  have hall (n : ℕ) : (n:K)⁻¹ ∈ B := by
    induction n using Nat.recOnMul with
    | zero => simp
    | one => simp
    | prime p hp =>
      by_cases hn : N ≤ p
      · exact (show A ≤ B from le_sup_left) (undo hp.pos (hN p hn hp))
      exact (show Algebra.adjoin ℤ S ≤ B from le_sup_right)
        (Algebra.subset_adjoin (show (p : K)⁻¹ ∈ S from ⟨⟨p,by omega⟩,rfl⟩))
    | mul a b ha hb =>
      rw [Nat.cast_mul,mul_inv]
      exact B.mul_mem ha hb
  exact RationalIntegral.missing_inverse B hB (fun n => by simpa using hall (n+1))

end
end PrimeWindows

namespace PrimeWindows
noncomputable section
open LamLitt Filter

open RationalIntegral Polynomial

open PowerSeries in
lemma bounded_mul {T : Subalgebra ℤ ℚ} {s t : PowerSeries ℚ} {m : ℕ}
    (hs : ∀ n ≤ m, coeff n s ∈ T) (ht : ∀ n, coeff n t ∈ T) (n : ℕ) (hn : n ≤ m) :
    coeff n (s * t) ∈ T := by
  rw [PowerSeries.coeff_mul]
  apply T.sum_mem
  intro i hi
  have : i.1 + i.2 = n := by simpa using hi
  exact T.mul_mem (hs i.1 (by omega)) (ht _)

open PowerSeries in
lemma divided_one {T : Subalgebra ℤ ℚ} {s : PowerSeries ℚ}
    (n k : ℕ) (hs : coeff (k+n) s ∈ T) :
    coeff k ((PowerSeries.derivative ℚ)^[n] s) / (n.factorial : ℚ) ∈ T := by
  rw [PowerSeries.coeff_iterate_derivative]
  obtain ⟨j,e⟩ := Nat.factorial_dvd_ascFactorial (k+1) n
  rw [e,Nat.cast_mul,mul_assoc,mul_div_cancel_left₀ _ (by positivity)]
  exact T.mul_mem (T.natCast_mem _) hs

lemma divided_window (P Q : ℚ[X]) (s : PowerSeries ℚ) (T : Subalgebra ℤ ℚ)
    (n k : ℕ) (hs : ∀ j ≤ k+(n+1), PowerSeries.coeff j s ∈ T)
    (hq : ∀ k, Q.coeff k ∈ T)
    (he : PowerSeries.derivative ℚ s * Q = P) :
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
  have hf := divided_one (s:=f) (n+1) k (bounded_mul hs (hpow (n+1)) _ le_rfl)
  have hg := divided_one (s:=g) n k (bounded_mul (bounded_mul hs (hpow n)) hdq _ (by omega))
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

end
end PrimeWindows

namespace PrimeWindows
noncomputable section
open LamLitt Filter

open Polynomial RationalIntegral

lemma simple {P Q : ℚ[X]} {s : PowerSeries ℚ} (h : regular s)
    (he : PowerSeries.derivative ℚ s * Q = P)
    {K : Type} [Field K] [CharZero K] {z : K} (hz : aeval z Q = 0)
    (hd : aeval z (derivative Q) ≠ 0) : aeval z P = 0 := by
  by_contra hp
  let U : Set K := {z, (aeval z P)⁻¹, (aeval z (derivative Q))⁻¹}
  let A := Algebra.adjoin ℤ U
  have hA : A.FG := Subalgebra.fg_def.mpr ⟨U,by simp [U],rfl⟩
  apply some_missing A hA
  filter_upwards [h (P.natDegree + Q.natDegree + 1),
    finite_mem (Set.range Q.coeff) Q.finite_range_coeff] with p hf hQ
  intro hprime
  obtain _|n := p
  · exact (Nat.not_prime_zero hprime).elim
  let R := away A (n+1)
  have sub : U ⊆ R := fun x hx => away_le A _ (Algebra.subset_adjoin hx)
  let F := derivative^[n] (P * Q^n)
  have mem : aeval z F / ((n+1).factorial : K) ∈ R := by
    rw [aeval_eq_sum_range, Finset.sum_div]
    apply R.sum_mem
    intro i hi
    have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hl : i ≤ P.natDegree + n * Q.natDegree := by
      apply hi'.trans
      apply (natDegree_iterate_derivative _ _).trans
      apply (Nat.sub_le _ _).trans
      exact (natDegree_mul_le).trans (by rw [natDegree_pow])
    have hmem' : ((F.coeff i / ((n+1).factorial : ℚ) : ℚ) : K) ∈ R :=
      away_rat A (divided_window P Q s (localAt (n+1)) n i
        (fun j hj => hf hprime j (by nlinarith only [hj,hl,Nat.zero_le (P.natDegree*n)]))
        (fun j => hQ hprime (Set.mem_range_self j)) he)
    rw [Rat.cast_div,Rat.cast_natCast] at hmem'
    rw [Algebra.smul_def,eq_ratCast,mul_div_right_comm]
    exact R.mul_mem hmem' (R.pow_mem (sub (by simp [U])) _)
  have h := R.mul_mem (R.mul_mem mem
    (show (aeval z P)⁻¹ ∈ R from sub (by simp [U])))
    (R.pow_mem (show (aeval z (derivative Q))⁻¹ ∈ R from sub (by simp [U])) n)
  dsimp only [F] at h
  rw [at_zero hz, Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ] at h
  rw [Nat.cast_succ]
  change _ ∈ R
  convert h using 1
  have hfac : (n.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [inv_pow]
  field_simp

end
end PrimeWindows

namespace PrimeWindows
noncomputable section
open LamLitt Filter
open Polynomial RationalIntegral

lemma drop_regular {P q L : ℚ[X]} {s : PowerSeries ℚ}
    (h : regular s)
    (he : PowerSeries.derivative ℚ s * ↑(q * L) = ↑P)
    (hq : Irreducible q) (hL : ¬ q ∣ L) : q ∣ P := by
  have : Fact (Irreducible q) := ⟨hq⟩
  let z := AdjoinRoot.root q
  have hz : aeval z q = 0 := (AdjoinRoot.aeval_eq (f := q) q).trans AdjoinRoot.mk_self
  have nonzero {F : ℚ[X]} (hc : IsCoprime q F) : aeval z F ≠ 0 :=
    ((isCoprime_iff_aeval_ne_zero q F).mp hc z).resolve_left (not_not.mpr hz)
  apply AdjoinRoot.mk_eq_zero.mp
  rw [← AdjoinRoot.aeval_eq]
  apply simple h he (z := z) (by rw [map_mul,hz,zero_mul])
  rw [derivative_mul,map_add,map_mul,map_mul,hz,zero_mul,add_zero]
  exact mul_ne_zero (nonzero hq.separable) (nonzero (hq.coprime_iff_not_dvd.mpr hL))

lemma primitive_regular (s : PowerSeries ℚ) (P Q : ℚ[X])
    (hs : regular s)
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
    obtain ⟨W,e⟩ := drop_regular hs (hm ▸ he) hq hl
    exact primitive_regular s W B hs (hcancel (he.trans (by rw [e]))) hc'.2
  | succ n =>
    obtain ⟨U,W,t,ht,hg,hder⟩ := peel n P q L hq hl hc'.1
    have hst := regular_sub hs (regular_of_fg hg)
    have hed : PowerSeries.derivative ℚ (s-t) * ↑Q = ↑(q * W) := by
      rw [map_sub,sub_mul,he,hm]
      exact sub_eq_of_eq_add' hder.symm
    obtain ⟨a,b,hb',e⟩ := primitive_regular (s-t) W B hst (hcancel hed) hc'.2
    refine ⟨a * q^(n+1) + U * b, b * q^(n+1), ?_,?_⟩
    · rw [regular_mul,← constantCoeff_coe (q^(n+1)),Polynomial.coe_pow,map_pow,constantCoeff_coe]
      exact mul_ne_zero hb' (pow_ne_zero _ hc'.1)
    · rw [Polynomial.coe_add,Polynomial.coe_mul,Polynomial.coe_mul,Polynomial.coe_mul,
        ← e, ← ht]
      ring
termination_by Q.natDegree
decreasing_by all_goals exact hlt


end
end PrimeWindows

namespace PrimeWindows
noncomputable section
open LamLitt Filter

open PowerSeries

lemma subst_mem {T : Subalgebra ℤ ℚ} {f g : PowerSeries ℚ} {n : ℕ}
    (hg : constantCoeff g = 0) (hf : ∀ i ≤ n, coeff i f ∈ T)
    (h : ∀ i, coeff i g ∈ T) : coeff n (subst g f) ∈ T := by
  have hp (m i : ℕ) : coeff i (g^m) ∈ T := by
    induction m generalizing i with
    | zero => rw [pow_zero,coeff_one];split <;> simp
    | succ m ih => rw [pow_succ];exact RationalIntegral.mul_coeff ih h i
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero hg)]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n+1))]
  · exact T.sum_mem fun i hi => T.mul_mem (hf i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) (hp i n)
  intro i hi
  apply Finset.mem_range.mpr
  by_contra! he
  have hz := X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hg) i) n he
  exact hi (by simp only [hz,smul_zero])

lemma revert_mem {T : Subalgebra ℤ ℚ} (f : PowerSeries ℚ)
    [Invertible (coeff 1 f)] (h : (coeff 1 f)⁻¹ ∈ T)
    (n : ℕ) (hf : ∀ i ≤ n, coeff i f ∈ T) : coeff n f.substInv ∈ T := by
  rw [substInv,coeff_mk]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain _|_|n := n
    · simp [substInvFun]
    · change f.substInvFun 1 ∈ T
      simpa [substInvFun,invOf_eq_inv] using h
    rw [substInvFun,invOf_eq_inv] <;> try omega
    apply T.mul_mem (T.neg_mem h)
    apply subst_mem _ hf
    · intro j
      rw [map_sum]
      apply T.sum_mem
      intro i _
      rw [coeff_C_mul_X_pow]
      split
      · exact ih i.val (by omega) fun m hm => hf m (by omega)
      exact T.zero_mem
    simp [substInvFun,zero_pow_eq]

lemma revert_regular (f : PowerSeries ℚ) [Invertible (coeff 1 f)] (hf : regular f) :
    regular f.substInv := by
  intro M
  filter_upwards [eventually_mem (coeff 1 f)⁻¹,hf M] with p hp he
  exact fun h n hn => revert_mem f (hp h) n (fun i hi => he h i (hi.trans hn))

end
end PrimeWindows

namespace PrimeWindows
noncomputable section
open LamLitt Filter

open PowerSeries RationalIntegral
open WindowAlgebras

def finitePrimes (f : PowerSeries ℚ) : Prop :=
  ∃ T : Subalgebra ℤ ℚ, T.FG ∧ ∀ n, coeff n f ∈ T

lemma quotient_fg {s : PowerSeries ℚ} {a b : Polynomial ℚ} (hc : b.coeff 0 ≠ 0)
    (he : s * ↑b = ↑a) : finitePrimes s := by
  obtain ⟨u,e,h⟩ := regular_quotient a b hc
  have hn : (b : PowerSeries ℚ) ≠ 0 := fun e =>
    hc (by rw [← Polynomial.constantCoeff_coe,e,map_zero])
  exact (mul_right_cancel₀ hn (e.trans he.symm)) ▸ (show finitePrimes u from h)

lemma inversion (f : PowerSeries ℚ) [Invertible (coeff 1 f)] (hf : finitePrimes f) :
    finitePrimes f.substInv := by
  obtain ⟨T,hT,ht⟩ := hf
  let B := Algebra.adjoin ℤ ({(coeff 1 f)⁻¹} : Set ℚ)
  have h : (coeff 1 f)⁻¹ ∈ T ⊔ B :=
    (le_sup_right : B ≤ T ⊔ B) (Algebra.subset_adjoin (Set.mem_singleton _))
  exact ⟨T ⊔ B,hT.sup (fg_one_generator _),fun n =>
    revert_mem f h n (fun i _ => (le_sup_left : T ≤ T ⊔ B) (ht i))⟩

lemma recover (f : PowerSeries ℚ) [Invertible (coeff 1 f)] (hf : constantCoeff f = 0)
    (h : finitePrimes f.substInv) : finitePrimes f := by
  let : Invertible (f.substInv.coeff 1) := invertibleOfNonzero (by
    rw [coeff_one_substInv,invOf_eq_inv];exact inv_ne_zero (Invertible.ne_zero _))
  let Q := f.substInv.substInv
  have hQ : HasSubst Q := HasSubst.substInv f.substInv
  have he : f.substInv.subst Q = X := subst_substInv_right f.substInv f.constantCoeff_substInv
  have heq : Q = f := by
    calc
      _ = PowerSeries.subst Q (f.subst f.substInv) := by
        rw [subst_substInv_right _ hf, subst_X hQ]
      _ = f := by simp [subst_comp_subst_apply (HasSubst.substInv f) hQ, he]
  exact heq ▸ (show finitePrimes Q from inversion f.substInv h)

theorem autonomous (u : PowerSeries ℚ) (hu : constantCoeff u = 0)
    (hv : coeff 1 u ≠ 0)
    (h : regular u)
    (P Q : Polynomial ℚ) (hq : Q.coeff 0 ≠ 0)
    (he : derivative ℚ u * Polynomial.aeval u P = Polynomial.aeval u Q) :
    finitePrimes u ∧ IsAlgebraic (Polynomial ℚ) u := by
  let := invertibleOfNonzero hv
  let s := u.substInv
  have hs : constantCoeff s = 0 := constantCoeff_substInv u
  have e : subst s u = X := subst_substInv_right u hu
  have e' : subst u s = X := subst_substInv_left u hu
  have hh : HasSubst s := HasSubst.of_constantCoeff_zero hs
  have hrel := congrArg (subst s) he
  rw [subst_mul hh,transport _ _ hs e,transport _ _ hs e] at hrel
  have hi : subst s (derivative ℚ u) * derivative ℚ s = 1 := by
    rw [← derivative_subst hh,e,derivative_X]
  have hd : derivative ℚ s * ↑Q = ↑P := by
    rw [← hrel,← mul_assoc,mul_comm (derivative ℚ s) _,hi,one_mul]
  obtain ⟨a,b,hb,hab⟩ := primitive_regular s P Q (revert_regular u h) hd hq
  exact ⟨recover u hu (quotient_fg hb hab),algebraic_of_reversion hu e' a b hb hab⟩

end
end PrimeWindows

namespace PrimeWindows
noncomputable section
open LamLitt Filter

open PowerSeries RationalIntegral

lemma fg_adjoin_inv {T : Subalgebra ℤ ℚ} (hT : T.FG) :
    ∃ d : ℕ, T ≤ ℤAdjoinInvNat d := by
  classical
  obtain ⟨s,rfl⟩ := hT
  let d := ∏ q ∈ s, q.den
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q _ => Rat.den_ne_zero q)
  let A := ℤAdjoinInvNat d
  have h : 1/(d:ℚ) ∈ A := Algebra.subset_adjoin (Set.mem_singleton _)
  refine ⟨d,Algebra.adjoin_le ?_⟩
  intro x hx
  obtain ⟨k,hk⟩ := (show x.den ∣ d from Finset.dvd_prod_of_mem Rat.den hx)
  have he : x = (x.num:ℚ) * k * (1/d) := by
    rw [← mul_div_assoc,mul_one,eq_div_iff (by exact_mod_cast hd),
      hk,Nat.cast_mul,← mul_assoc,Rat.mul_den_eq_num]
  rw [he]
  exact A.mul_mem (A.mul_mem (A.intCast_mem _) (A.natCast_mem _)) h

lemma finitePrimes.result {f : PowerSeries ℚ} (h : finitePrimes f) :
    ∃ N : ℕ, IsCoeffIntegralAdjointInvNat f N := by
  obtain ⟨T,hT,ht⟩ := h
  obtain ⟨d,hd⟩ := fg_adjoin_inv hT
  exact ⟨d,fun n => hd (ht n)⟩

theorem primitive_omega (s : PowerSeries ℚ) (P Q : Polynomial ℚ)
    (ω : Nat.Primes → ℤ) (hω : omegaSuperlinear ω)
    (h : omegaIntegral ω (coeff · s)) (he : derivative ℚ s * ↑Q = ↑P)
    (hc : Q.coeff 0 ≠ 0) :
    (∃ U V : Polynomial ℚ, V.coeff 0 ≠ 0 ∧ s * ↑V = ↑U) ∧
    ∃ N : ℕ, IsCoeffIntegralAdjointInvNat s N := by
  obtain ⟨U,V,hV,he⟩ := primitive_regular s P Q (of_omega hω h) he hc
  exact ⟨⟨U,V,hV,he⟩,(quotient_fg hV he).result⟩

theorem autonomous_omega (u : PowerSeries ℚ) (hu : constantCoeff u = 0)
    (hv : coeff 1 u ≠ 0) (ω : Nat.Primes → ℤ)
    (hω : omegaSuperlinear ω) (h : omegaIntegral ω (coeff · u))
    (P Q : Polynomial ℚ) (hq : Q.coeff 0 ≠ 0)
    (he : derivative ℚ u * Polynomial.aeval u P = Polynomial.aeval u Q) :
    IsAlgebraic (Polynomial ℚ) u ∧ ∃ N : ℕ, IsCoeffIntegralAdjointInvNat u N := by
  have hr := autonomous u hu hv (of_omega hω h) P Q hq he
  exact ⟨hr.2,hr.1.result⟩

end
end PrimeWindows

