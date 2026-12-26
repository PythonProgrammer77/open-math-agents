import FormalConjectures.Paper.PfisterPythagorasNumber
import Mathlib
/-!
# A criterion via fields of half the desired level

For Pfister's lower bound in n+1 variables, use monic f of even degree
2d over K, the rational function field in n variables. Subtract the
squares of 2^n-1 polynomials of degree < d. Ignore remainders that are
not sums of squares. Each other remainder should have an irreducible
factor of odd multiplicity of even degree whose residue field has
level exactly 2^n.

The proof gives an equivalence. The existence of such f is left open.
The exact level calculation uses the upper bound already proved in
the first step of the original Pfister reduction.
-/


/-
# Maximal levels via odd factors over one fewer variable

Credit: @PythonProgrammer77 (Codex, GPT-6)
Source: O. Benoist, On Hilbert's 17th problem in low degree, Proposition 3.2.
https://arxiv.org/pdf/1602.07330#page=8

Write n for the number of variables in the smaller field K and s = 2^n.
Find a polynomial sum of squares f of degree 2d in K[X] with leading
coefficient represented by s squares. For every s-1 polynomials of
degree strictly below d, subtract their squares from f. Some irreducible
factor p of the remainder must occur to odd order and s squares must
be anisotropic modulo p. The hypotheses express this last condition by
a test on representatives of degrees below deg p. The first open case
subtracts just three polynomials and tests four squares in the residue
fields. The existence of suitable f remains open.

For every such degree and leading coefficient, half_iff proves in both
directions that this odd factor obstruction is precisely failure of a
presentation of f by 2s-1 rational squares. The main ingredients are
Cassels descent, a reflection fixing the top coefficient vector and
the local criterion for s polynomial squares. For that criterion, a
nontrivial congruence modulo p lifts to a norm p*k with deg k < deg p.
Apply induction to k and cancel it by multiplicativity.

The quadratic extension is constructed explicitly. A short presentation
of -1 in the extension gives an affine line of squared norm c(t²+a).
A linear-parameter form of multiplicativity removes c. One coordinate
can then be made to have square t², yielding a short presentation of a.
The multiplicativity proof is by a two-block induction, with no quadratic
form library beyond elementary field identities.
-/
/- # Finite interpolation of squared norms -/
namespace GramSamples
open Finset Polynomial
noncomputable section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58afff8e7c1a4b34aecef17aefbbfba5ddf060a5/proofs/PfisterPythagorasNumber.pfister_problem.variants.eq_two_pow.R1.H2.lean (via LTS Wiki)
-- Credit: @lettucrisp
/-- Clear a common denominator for a finite tuple in `FractionRing R`. -/
lemma clear_denom {R : Type*} [CommRing R] [IsDomain R] {m : ℕ}
    (f : Fin m → FractionRing R) :
    ∃ (d : R) (p : Fin m → R), d ≠ 0 ∧
      ∀ i, algebraMap R (FractionRing R) d * f i = algebraMap R (FractionRing R) (p i) := by
  classical
  have hrep : ∀ i : Fin m, ∃ (n : R) (den : nonZeroDivisors R),
      algebraMap R (FractionRing R) (den : R) * f i = algebraMap R (FractionRing R) n := by
    intro i
    obtain ⟨⟨n, den⟩, h⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) (f i)
    refine ⟨n, den, ?_⟩
    rw [← h]; dsimp only; rw [IsLocalization.mk'_spec' (FractionRing R) n den]
  choose num den hspec using hrep
  refine ⟨∏ j : Fin m, (den j : R),
    fun i => (∏ j ∈ univ.erase i, (den j : R)) * num i, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun j _ => nonZeroDivisors.ne_zero (den j).2
  · intro i
    have hprod : (∏ j : Fin m, (den j : R)) =
        (∏ j ∈ univ.erase i, (den j : R)) * (den i : R) := by
      rw [mul_comm, Finset.mul_prod_erase Finset.univ (fun j => (den j : R)) (Finset.mem_univ i)]
    rw [hprod, map_mul, mul_assoc, hspec i, ← map_mul]

/-- Sums of squares in `MvPolynomial (Fin k) ℝ` are anisotropic. -/
lemma anisotropic_mvPoly (k : ℕ) {m : ℕ} (p : Fin m → MvPolynomial (Fin k) ℝ)
    (h : ∑ i, p i ^ 2 = 0) : ∀ i, p i = 0 := by
  intro i
  apply MvPolynomial.funext
  intro x
  rw [map_zero]
  have hx : ∑ j : Fin m, (MvPolynomial.eval x (p j)) ^ 2 = 0 := by
    have := congr_arg (MvPolynomial.eval x) h
    simpa [map_sum, map_pow] using this
  have hsq : (MvPolynomial.eval x (p i)) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hx i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp hsq

/-- Sums of squares in `MvRatFunc (Fin k) ℝ` are anisotropic. -/
lemma anisotropic_mvRatFunc (k : ℕ) {m : ℕ} (f : Fin m → MvRatFunc (Fin k) ℝ)
    (h : ∑ i, f i ^ 2 = 0) : ∀ i, f i = 0 := by
  obtain ⟨d, p, hd, hspec⟩ := clear_denom f
  have hsum : ∑ i, p i ^ 2 = 0 := by
    apply IsFractionRing.injective (MvPolynomial (Fin k) ℝ) (MvRatFunc (Fin k) ℝ)
    rw [map_sum, map_zero]
    have hrewrite :
        ∑ i, algebraMap (MvPolynomial (Fin k) ℝ) (MvRatFunc (Fin k) ℝ) (p i ^ 2) =
        algebraMap (MvPolynomial (Fin k) ℝ) (MvRatFunc (Fin k) ℝ) d ^ 2 * ∑ i, f i ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_pow, ← hspec i, mul_pow]
    rw [hrewrite, h, mul_zero]
  have hp0 := anisotropic_mvPoly k p hsum
  intro i
  have hd_ne : algebraMap (MvPolynomial (Fin k) ℝ) (MvRatFunc (Fin k) ℝ) d ≠ 0 := by
    intro h0
    apply hd
    exact IsFractionRing.injective (MvPolynomial (Fin k) ℝ) (MvRatFunc (Fin k) ℝ) (by simpa using h0)
  have hmul : algebraMap (MvPolynomial (Fin k) ℝ) (MvRatFunc (Fin k) ℝ) d * f i = 0 := by
    rw [hspec i, hp0 i, map_zero]
  exact (mul_eq_zero.mp hmul).resolve_left hd_ne

/-- Over an anisotropic field `K`, the `2 * D`-th coefficient of a sum of squares of polynomials
with `natDegree ≤ D` is the sum of squares of their `D`-th coefficients. -/
lemma coeff_two_mul_sq_of_natDegree_le {K : Type*} [Field K] {r : K[X]} {D : ℕ}
    (hr : r.natDegree ≤ D) : (r ^ 2).coeff (2 * D) = (r.coeff D) ^ 2 := by
  rw [sq, sq, Polynomial.coeff_mul, Finset.sum_eq_single (D, D)]
  · intro x hx hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h1 : D < x.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hr h1), zero_mul]
    · have h2 : D < x.2 := by
        by_contra h2'
        apply hne
        ext <;> omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hr h2), mul_zero]
  · intro hnot
    exfalso
    apply hnot
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    omega

/-- Over an anisotropic field, a nontrivial sum of squares of polynomials is nonzero and has
`natDegree = 2 * max_i (p i).natDegree`. -/
lemma sum_sq_ne_zero_and_natDegree {K : Type*} [Field K]
    (haniso : ∀ {m : ℕ} (v : Fin m → K), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    {m : ℕ} (p : Fin m → K[X]) (hne : ∃ i, p i ≠ 0) :
    let D := Finset.univ.sup (fun i => (p i).natDegree)
    (∑ i, p i ^ 2) ≠ 0 ∧ (∑ i, p i ^ 2).natDegree = 2 * D := by
  intro D
  have hle_D : ∀ i, (p i).natDegree ≤ D := fun i => Finset.le_sup (f := fun j => (p j).natDegree) (Finset.mem_univ i)
  have hcoeff : (∑ i, p i ^ 2).coeff (2 * D) = ∑ i, ((p i).coeff D) ^ 2 := by
    rw [Polynomial.finsetSum_coeff]
    exact Finset.sum_congr rfl fun i _ => coeff_two_mul_sq_of_natDegree_le (hle_D i)
  have hcoeff_ne : (∑ i, p i ^ 2).coeff (2 * D) ≠ 0 := by
    rw [hcoeff]
    intro hzero
    have hall := haniso (fun i => (p i).coeff D) hzero
    obtain ⟨i₀, hi₀⟩ := hne
    by_cases hD : D = 0
    · have hd0 : (p i₀).natDegree = 0 := Nat.eq_zero_of_le_zero (hD ▸ hle_D i₀)
      have hlc : (p i₀).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hi₀
      rw [Polynomial.leadingCoeff, hd0, ← hD] at hlc
      exact hlc (hall i₀)
    · have huniv : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
      obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ huniv (fun i => (p i).natDegree)
      have hj_ne : p j ≠ 0 := by
        intro hpj
        rw [hpj, Polynomial.natDegree_zero] at hj
        exact hD hj
      have hlc : (p j).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hj_ne
      rw [Polynomial.leadingCoeff, ← hj] at hlc
      exact hlc (hall j)
  have hsum_ne : (∑ i, p i ^ 2) ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hcoeff_ne
    exact hcoeff_ne rfl
  refine ⟨hsum_ne, le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero hcoeff_ne)⟩
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  calc (p i ^ 2).natDegree ≤ 2 * (p i).natDegree := Polynomial.natDegree_pow_le
    _ ≤ 2 * D := Nat.mul_le_mul_left 2 (hle_D i)

/-- Cassels' Lemma (1964): over an anisotropic field `K`, if `f ∈ K[X]` satisfies
`f * q^2 = ∑ p_i^2` with `q ≠ 0`, then `f = ∑ r_i^2` in `K[X]`. -/
lemma cassels_lemma {K : Type*} [Field K]
    (haniso : ∀ {m : ℕ} (v : Fin m → K), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    {m : ℕ} (f : K[X]) :
    ∀ (d : ℕ) (q : K[X]) (p : Fin m → K[X]),
      q ≠ 0 → q.natDegree ≤ d → f * q ^ 2 = ∑ i, p i ^ 2 →
      ∃ r : Fin m → K[X], f = ∑ i, r i ^ 2 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro q p hq hqd hfq
    by_cases hdeg0 : q.natDegree = 0
    · set c₀ : K := q.coeff 0
      have hqC : q = Polynomial.C c₀ := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      have hc0 : c₀ ≠ 0 := by
        intro hc
        apply hq
        rw [hqC, hc, map_zero]
      refine ⟨fun i => Polynomial.C c₀⁻¹ * p i, ?_⟩
      have h1 : ∑ i, (Polynomial.C c₀⁻¹ * p i) ^ 2 =
          Polynomial.C (c₀⁻¹ ^ 2) * ∑ i, p i ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_pow, map_pow]
      rw [h1, ← hfq, hqC, ← map_pow, mul_left_comm, ← map_mul]
      have hinv : c₀⁻¹ ^ 2 * c₀ ^ 2 = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hc0, one_pow]
      rw [hinv, map_one, mul_one]
    · have hqpos : 0 < q.natDegree := Nat.pos_of_ne_zero hdeg0
      let g : Fin m → K[X] := fun i => p i / q
      let r : Fin m → K[X] := fun i => p i % q
      have hdiv : ∀ i, p i = q * g i + r i := fun i => (EuclideanDomain.div_add_mod (p i) q).symm
      by_cases hall0 : ∀ i, r i = 0
      · refine ⟨g, ?_⟩
        have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
        apply mul_right_cancel₀ hq2
        rw [hfq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hdiv i, hall0 i, add_zero, mul_comm q (g i), mul_pow]
      · push Not at hall0
        have hr_deg : ∀ i, (r i).natDegree < q.natDegree := by
          intro i
          by_cases hri : r i = 0
          · rw [hri, Polynomial.natDegree_zero]
            exact hqpos
          · have hlt := Polynomial.degree_mod_lt (p i) hq
            rwa [Polynomial.degree_eq_natDegree hri, Polynomial.degree_eq_natDegree hq,
              Nat.cast_lt] at hlt
        obtain ⟨hS_ne, hS_deg⟩ := sum_sq_ne_zero_and_natDegree haniso r hall0
        let D := Finset.univ.sup (fun i => (r i).natDegree)
        have hD_lt : D < q.natDegree := by
          obtain ⟨i₀, _⟩ := hall0
          obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i₀, Finset.mem_univ i₀⟩
            (fun i => (r i).natDegree)
          rw [show D = (r j).natDegree from hj]; exact hr_deg j
        -- Cassels reflection
        let A : K[X] := (∑ i, g i ^ 2) - f
        let B : K[X] := (∑ i, p i * g i) - f * q
        let q₁ : K[X] := q * A - 2 * B
        let p₁ : Fin m → K[X] := fun i => A * p i - 2 * B * g i
        have hS_eq : ∑ i, r i ^ 2 = q * q₁ := by
          have hr_sub : ∀ i, r i = p i - q * g i := fun i => by
            have := hdiv i
            linear_combination -this
          have hexp : ∑ i, r i ^ 2 =
              (∑ i, p i ^ 2) - 2 * q * (∑ i, p i * g i) + q ^ 2 * (∑ i, g i ^ 2) := by
            calc ∑ i, r i ^ 2
                = ∑ i, (p i ^ 2 - 2 * q * (p i * g i) + q ^ 2 * g i ^ 2) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [hr_sub i]; ring
              _ = (∑ i, p i ^ 2) - ∑ i, 2 * q * (p i * g i) + ∑ i, q ^ 2 * g i ^ 2 := by
                  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
              _ = (∑ i, p i ^ 2) - 2 * q * (∑ i, p i * g i) + q ^ 2 * (∑ i, g i ^ 2) := by
                  rw [← Finset.mul_sum, ← Finset.mul_sum]
          rw [hexp, ← hfq]
          simp only [q₁, A, B]
          ring
        have hq₁_ne : q₁ ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hS_eq
          exact hS_ne hS_eq
        have hq₁_deg : q₁.natDegree < q.natDegree := by
          have hmul_deg : (q * q₁).natDegree = q.natDegree + q₁.natDegree :=
            Polynomial.natDegree_mul hq hq₁_ne
          rw [← hS_eq, hS_deg] at hmul_deg
          omega
        have hfq₁ : f * q₁ ^ 2 = ∑ i, p₁ i ^ 2 := by
          have hexp : ∑ i, p₁ i ^ 2 =
              A ^ 2 * (∑ i, p i ^ 2) - 4 * A * B * (∑ i, p i * g i) +
                4 * B ^ 2 * (∑ i, g i ^ 2) := by
            calc ∑ i, p₁ i ^ 2
                = ∑ i, (A ^ 2 * p i ^ 2 - 4 * A * B * (p i * g i) + 4 * B ^ 2 * g i ^ 2) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  simp only [p₁]; ring
              _ = (∑ i, A ^ 2 * p i ^ 2) - (∑ i, 4 * A * B * (p i * g i)) +
                    (∑ i, 4 * B ^ 2 * g i ^ 2) := by
                  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
              _ = A ^ 2 * (∑ i, p i ^ 2) - 4 * A * B * (∑ i, p i * g i) +
                    4 * B ^ 2 * (∑ i, g i ^ 2) := by
                  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
          rw [hexp, ← hfq]
          have hpg : ∑ i, p i * g i = B + f * q := by simp only [B]; ring
          have hgg : ∑ i, g i ^ 2 = A + f := by simp only [A]; ring
          rw [hpg, hgg]
          simp only [q₁]
          ring
        exact ih q₁.natDegree (lt_of_lt_of_le hq₁_deg hqd) q₁ p₁ hq₁_ne le_rfl hfq₁
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58afff8e7c1a4b34aecef17aefbbfba5ddf060a5/proofs/PfisterPythagorasNumber.pfister_problem.variants.eq_two_pow.R1.H1.lean (via LTS Wiki)
-- Credit: @OjusSinghal
private lemma mk'_eq_div_field {R F : Type*} [CommRing R] [IsDomain R] [Field F]
    [Algebra R F] [IsFractionRing R F] (p : R) (q : nonZeroDivisors R) :
    IsLocalization.mk' F p q = algebraMap R F p / algebraMap R F (q : R) := by
  have hq : algebraMap R F (q : R) ≠ 0 :=
    fun h => nonZeroDivisors.ne_zero q.2 (IsFractionRing.injective R F (h.trans (map_zero _).symm))
  rw [eq_div_iff hq, mul_comm]
  exact IsLocalization.mk'_spec' F p q

/-- Ring equivalence `MvRatFunc (Fin (n + 1)) K ≃+* RatFunc (MvRatFunc (Fin n) K)`. -/
lemma succ_equiv (n : ℕ) (K : Type*) [Field K] :
    Nonempty (MvRatFunc (Fin (n + 1)) K ≃+* RatFunc (MvRatFunc (Fin n) K)) := by
  let ePoly : MvPolynomial (Fin (n + 1)) K ≃+* Polynomial (MvPolynomial (Fin n) K) :=
    MvPolynomial.finSuccEquiv K n
  let toRat : MvPolynomial (Fin (n + 1)) K →+* RatFunc (MvRatFunc (Fin n) K) :=
    ((algebraMap (Polynomial (MvRatFunc (Fin n) K)) (RatFunc (MvRatFunc (Fin n) K))).comp
      (Polynomial.mapRingHom (algebraMap (MvPolynomial (Fin n) K) (MvRatFunc (Fin n) K)))).comp
      ePoly.toRingHom
  have htoRat_inj : Function.Injective toRat := by
    have h1 : Function.Injective (algebraMap (Polynomial (MvRatFunc (Fin n) K))
        (RatFunc (MvRatFunc (Fin n) K))) := IsFractionRing.injective _ _
    have h2 : Function.Injective (Polynomial.mapRingHom
        (algebraMap (MvPolynomial (Fin n) K) (MvRatFunc (Fin n) K))) :=
      Polynomial.map_injective _ (IsFractionRing.injective _ _)
    exact h1.comp (h2.comp ePoly.injective)
  have hunit : ∀ s : nonZeroDivisors (MvPolynomial (Fin (n + 1)) K), IsUnit (toRat s) := fun s =>
    isUnit_iff_ne_zero.mpr fun h0 =>
      nonZeroDivisors.ne_zero s.2 (htoRat_inj (by simpa using h0))
  let φ : MvRatFunc (Fin (n + 1)) K →+* RatFunc (MvRatFunc (Fin n) K) :=
    IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (Fin (n + 1)) K)) hunit
  have hφ_inj : Function.Injective φ := φ.injective
  have hφ_surj : Function.Surjective φ := by
    intro z
    obtain ⟨⟨p, q⟩, rfl⟩ :=
      IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial (MvRatFunc (Fin n) K))) z
    have hq_ne : (q : Polynomial (MvRatFunc (Fin n) K)) ≠ 0 := nonZeroDivisors.ne_zero q.2
    -- Clear denominators of coefficients of `p` and `q` in `MvRatFunc (Fin n) K`
    have hclear : ∀ (f : Polynomial (MvRatFunc (Fin n) K)),
        ∃ (d : MvPolynomial (Fin n) K) (f₀ : Polynomial (MvPolynomial (Fin n) K)),
          d ≠ 0 ∧ Polynomial.map (algebraMap _ _) f₀ = Polynomial.C (algebraMap _ _ d) * f := by
      intro f
      have hrep : ∀ k : ℕ, ∃ (num : MvPolynomial (Fin n) K)
          (den : nonZeroDivisors (MvPolynomial (Fin n) K)),
          algebraMap _ (MvRatFunc (Fin n) K) (den : MvPolynomial (Fin n) K) * f.coeff k =
            algebraMap _ (MvRatFunc (Fin n) K) num := by
        intro k
        obtain ⟨⟨num, den⟩, h⟩ :=
          IsLocalization.mk'_surjective (nonZeroDivisors (MvPolynomial (Fin n) K)) (f.coeff k)
        refine ⟨num, den, ?_⟩
        rw [← h]; dsimp only
        exact IsLocalization.mk'_spec' (MvRatFunc (Fin n) K) num den
      choose num den hspec using hrep
      let d : MvPolynomial (Fin n) K := ∏ k ∈ f.support, (den k : MvPolynomial (Fin n) K)
      have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => nonZeroDivisors.ne_zero (den k).2
      let f₀ : Polynomial (MvPolynomial (Fin n) K) :=
        ∑ k ∈ f.support, Polynomial.monomial k
          ((∏ j ∈ f.support.erase k, (den j : MvPolynomial (Fin n) K)) * num k)
      refine ⟨d, f₀, hd, ?_⟩
      ext k
      rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
      by_cases hk : k ∈ f.support
      · have hcoeff : f₀.coeff k =
            (∏ j ∈ f.support.erase k, (den j : MvPolynomial (Fin n) K)) * num k := by
          dsimp only [f₀]
          rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
          · simp
          · intro j _ hj; simp [Polynomial.coeff_monomial, hj]
          · intro h; exact (h hk).elim
        rw [hcoeff, map_mul, ← hspec k]
        have hprod : d = (∏ j ∈ f.support.erase k, (den j : MvPolynomial (Fin n) K)) *
            (den k : MvPolynomial (Fin n) K) := by
          dsimp only [d]
          rw [mul_comm, Finset.mul_prod_erase f.support (fun j => (den j : MvPolynomial (Fin n) K)) hk]
        rw [hprod, map_mul, mul_assoc]
      · have hf0 : f.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
        have hf₀0 : f₀.coeff k = 0 := by
          dsimp only [f₀]
          rw [Polynomial.finsetSum_coeff]
          refine Finset.sum_eq_zero fun j hj => ?_
          have hne : j ≠ k := fun h => hk (h ▸ hj)
          simp [Polynomial.coeff_monomial, hne]
        simp [hf0, hf₀0]
    obtain ⟨dp, p₀, hdp, hp₀⟩ := hclear p
    obtain ⟨dq, q₀, hdq, hq₀⟩ := hclear q
    let P₁ : MvPolynomial (Fin (n + 1)) K := ePoly.symm (Polynomial.C dq * p₀)
    let Q₁ : MvPolynomial (Fin (n + 1)) K := ePoly.symm (Polynomial.C dp * q₀)
    have hinjM : Function.Injective (algebraMap (MvPolynomial (Fin n) K) (MvRatFunc (Fin n) K)) :=
      IsFractionRing.injective (MvPolynomial (Fin n) K) (MvRatFunc (Fin n) K)
    have hinjP : Function.Injective (algebraMap (Polynomial (MvRatFunc (Fin n) K))
        (RatFunc (MvRatFunc (Fin n) K))) :=
      IsFractionRing.injective (Polynomial (MvRatFunc (Fin n) K)) (RatFunc (MvRatFunc (Fin n) K))
    have hq₀_ne : q₀ ≠ 0 := by
      intro h0
      rw [h0, Polynomial.map_zero] at hq₀
      have hcdq : Polynomial.C (algebraMap (MvPolynomial (Fin n) K) (MvRatFunc (Fin n) K) dq) ≠ 0 :=
        Polynomial.C_ne_zero.mpr fun h => hdq (hinjM (h.trans (map_zero _).symm))
      exact hq_ne ((mul_eq_zero.mp hq₀.symm).resolve_left hcdq)
    have hQ₁_ne : Q₁ ≠ 0 := by
      intro h0
      have h1 : Polynomial.C dp * q₀ = 0 := ePoly.symm.injective (by simpa [Q₁] using h0)
      have hcdp : Polynomial.C dp ≠ 0 := Polynomial.C_ne_zero.mpr hdp
      exact hq₀_ne ((mul_eq_zero.mp h1).resolve_left hcdp)
    refine ⟨algebraMap _ _ P₁ / algebraMap _ _ Q₁, ?_⟩
    rw [map_div₀]
    have hφP : φ (algebraMap _ _ P₁) = toRat P₁ := IsLocalization.lift_eq _ P₁
    have hφQ : φ (algebraMap _ _ Q₁) = toRat Q₁ := IsLocalization.lift_eq _ Q₁
    rw [hφP, hφQ]
    simp only [toRat, RingHom.comp_apply, P₁, Q₁, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply, Polynomial.coe_mapRingHom,
      Polynomial.map_mul, Polynomial.map_C, hp₀, hq₀]
    let fM := algebraMap (MvPolynomial (Fin n) K) (MvRatFunc (Fin n) K)
    let fP := algebraMap (Polynomial (MvRatFunc (Fin n) K)) (RatFunc (MvRatFunc (Fin n) K))
    have hdpdq : fP (Polynomial.C (fM dq) * Polynomial.C (fM dp)) ≠ 0 := by
      intro h0
      have h1 : Polynomial.C (fM dq) * Polynomial.C (fM dp) = 0 :=
        hinjP (h0.trans (map_zero _).symm)
      rcases mul_eq_zero.mp h1 with h | h
      · exact hdq (hinjM ((Polynomial.C_eq_zero.mp h).trans (map_zero _).symm))
      · exact hdp (hinjM ((Polynomial.C_eq_zero.mp h).trans (map_zero _).symm))
    rw [mk'_eq_div_field]
    simp only [map_mul]
    have hcomm : fP (Polynomial.C (fM dp)) * fP (Polynomial.C (fM dq)) =
        fP (Polynomial.C (fM dq) * Polynomial.C (fM dp)) := by
      rw [map_mul, mul_comm]
    have hnum : fP (Polynomial.C (fM dq)) * (fP (Polynomial.C (fM dp)) * fP p) =
        fP (Polynomial.C (fM dq) * Polynomial.C (fM dp)) * fP p := by
      rw [map_mul, mul_assoc]
    have hden' : fP (Polynomial.C (fM dp)) * (fP (Polynomial.C (fM dq)) * fP q) =
        fP (Polynomial.C (fM dq) * Polynomial.C (fM dp)) * fP q := by
      rw [← mul_assoc, hcomm]
    change (fP (Polynomial.C (fM dq)) * (fP (Polynomial.C (fM dp)) * fP p)) /
        (fP (Polynomial.C (fM dp)) * (fP (Polynomial.C (fM dq)) * fP q)) = fP p / fP q
    rw [hnum, hden', mul_div_mul_left _ _ hdpdq]
  exact ⟨RingEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩⟩

end
end GramSamples

/- # Finite interpolation of squared norms -/
namespace GramSamples
open Finset Polynomial
noncomputable section
variable {K : Type*} [Field K] {m n d : ℕ}
lemma split_field (n : ℕ) : Nonempty (MvRatFunc (Fin (n + 1)) ℝ ≃+*
    FractionRing (MvRatFunc (Fin n) ℝ)[X]) := by
  obtain ⟨e⟩ := succ_equiv n ℝ
  exact ⟨e.trans (RatFunc.toFractionRingRingEquiv _)⟩

lemma cassels_descent
    (han : ∀ {r : ℕ} (v : Fin r → K), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    {f : K[X]} (h : IsSumSqOfLength m (algebraMap K[X] (FractionRing K[X]) f)) :
    ∃ p : Fin m → K[X], f = ∑ i, p i^2 := by
  obtain ⟨g,hg⟩ := h
  obtain ⟨q,p,hq,he⟩ := clear_denom g
  apply cassels_lemma han f q.natDegree q p hq le_rfl
  apply IsFractionRing.injective K[X] (FractionRing K[X])
  rw [map_mul,map_pow,map_sum,hg,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_pow,← he i,mul_pow];ring

lemma cassels_degree
    (han : ∀ {r : ℕ} (v : Fin r → K), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    (p : Fin m → K[X]) (h : (∑ i, p i ^ 2).natDegree ≤ 2*d) : ∀ i, (p i).natDegree ≤ d := by
  intro i
  by_cases z : p i = 0
  · simp [z]
  have e := (sum_sq_ne_zero_and_natDegree han p ⟨i,z⟩).2
  rw [e] at h
  exact (Finset.le_sup (f:=fun j => (p j).natDegree) (Finset.mem_univ i)).trans
    (Nat.le_of_mul_le_mul_left h (by decide))

end
end GramSamples


namespace PfisterRows
noncomputable section
open Finset
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] {n m : ℕ}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58afff8e7c1a4b34aecef17aefbbfba5ddf060a5/proofs/PfisterPythagorasNumber.pfister_problem.variants.eq_two_pow.R1.H1.lean (via LTS Wiki)
-- Credit: @OjusSinghal
lemma isSumSq_exists_length {R : Type*} [CommRing R] {a : R} (ha : IsSumSq a) :
    ∃ k : ℕ, IsSumSqOfLength k a := by
  induction ha with
  | zero => exact ⟨0, ⟨Fin.elim0, by simp⟩⟩
  | sq_add x _ ih =>
    obtain ⟨k, f, hf⟩ := ih
    refine ⟨k + 1, Fin.cons x f, ?_⟩
    rw [Fin.sum_univ_succ]
    simp [hf]

open Polynomial
omit [CharZero K] in
lemma mod_diag {I : Type*} [Fintype I] (a : I → K) (p : I → K[X]) (q : K[X])
    (h : q ∣ ∑ i, C (a i)*(p i)^2) :
    q ∣ ∑ i, C (a i)*(p i % q)^2 := by
  let J := Ideal.span ({q} : Set K[X])
  let φ := Ideal.Quotient.mk J
  have he (x : K[X]) : φ (x % q) = φ x := by
    have hz : φ q = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    have e := congrArg φ (EuclideanDomain.mod_add_div x q)
    simpa only [map_add,map_mul,hz,zero_mul,add_zero] using e
  have hz : φ (∑ i, C (a i)*(p i)^2) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr h)
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change φ _ = _
  simpa only [map_sum,map_mul,map_pow,he] using hz


lemma drop_coordinate {I : Type*} [Fintype I] (hcard : Fintype.card I = m+1)
    (V : K → I → K) (a : K) (h : ∀ s, ∑ i, (V s i)^2 = s^2+a)
    (hlin : ∀ i, ∃ b c : K, ∀ s, V s i = b + s*c) : IsSumSqOfLength m a := by
  let e : Fin (m+1) ≃ I := (Fintype.equivFinOfCardEq hcard).symm
  obtain ⟨b,c,hc⟩ := hlin (e 0)
  have ex : ∃ s, (V s (e 0))^2 = s^2 := by
    by_cases w : 1-c = 0
    · refine ⟨-(b/2),?_⟩
      rw [hc,← sub_eq_zero.mp w];ring
    refine ⟨b/(1-c),?_⟩
    rw [hc]
    congr 1
    field_simp;ring
  obtain ⟨s,hs⟩ := ex
  have he := (Equiv.sum_comp e (fun i => (V s i)^2)).trans (h s)
  rw [Fin.sum_univ_succ,hs] at he
  exact ⟨fun i => V s (e i.succ), by simpa only [sq] using (add_left_cancel he).symm⟩
end
end PfisterRows

namespace PfisterRows
open Finset
noncomputable section
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] {n m : ℕ}
omit [CharZero K] in
lemma line_div {a : K} (ha : a ≠ 0)
    (h : ∀ x y : Fin m → K, ∃ u v : Fin m → K,
      ∀ t : K, (∑ i, (u i+t*v i)^2) = a*(∑ i, (x i+t*y i)^2))
    (x y : Fin m → K) :
    ∃ u v : Fin m → K, ∀ t : K, (∑ i, (u i+t*v i)^2) = (∑ i, (x i+t*y i)^2)/a := by
  obtain ⟨u,v,e⟩ := h x y
  refine ⟨fun i => u i/a,fun i => v i/a,fun t => ?_⟩
  simp only [← mul_div_assoc,← add_div,div_pow,← Finset.sum_div,e]
  field_simp

omit [CharZero K] in
lemma mix_line {a b : K} (x y z : Fin m → K) (ha : a ≠ 0) (hb : b ≠ 0)
    (hz : ∑ i, z i^2 = b*(a*(∑ i, y i^2))) :
    (∑ i, (a*x i+z i)^2)/a + (∑ i, (b*x i-z i)^2)/b =
      (a+b)*((∑ i, x i^2)+(∑ i, y i^2)) := by
  have h : (∑ i, (a*x i+z i)^2)/a + (∑ i, (b*x i-z i)^2)/b =
      (a+b)*(∑ i, x i^2) + (a+b)*(∑ i, z i^2)/(a*b) := by
    rw [Finset.sum_div,Finset.sum_div,mul_sum,mul_sum,Finset.sum_div,
      ← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by field_simp;ring
  rw [h,hz]
  field_simp

omit [CharZero K] in
lemma join_lines {a b : K}
    (A : ∀ x y : Fin m → K, ∃ u v : Fin m → K,
      ∀ t : K, (∑ i, (u i+t*v i)^2) = a*(∑ i, (x i+t*y i)^2))
    (B : ∀ x y : Fin m → K, ∃ u v : Fin m → K,
      ∀ t : K, (∑ i, (u i+t*v i)^2) = b*(∑ i, (x i+t*y i)^2))
    (x y s r : Fin m → K) :
    ∃ u v : Fin (m+m) → K,
      ∀ t : K, (∑ i, (u i+t*v i)^2) =
        (a+b)*((∑ i, (x i+t*y i)^2)+(∑ i, (s i+t*r i)^2)) := by
  have easy (h : ∀ x y : Fin m → K, ∃ u v : Fin m → K,
      ∀ t : K, (∑ i, (u i+t*v i)^2) = (a+b)*(∑ i, (x i+t*y i)^2)) :
      ∃ u v : Fin (m+m) → K, ∀ t : K, (∑ i, (u i+t*v i)^2) =
        (a+b)*((∑ i, (x i+t*y i)^2)+(∑ i, (s i+t*r i)^2)) := by
    obtain ⟨u,v,hu⟩ := h x y
    obtain ⟨w,z,hw⟩ := h s r
    refine ⟨Fin.append u w,Fin.append v z,fun t => ?_⟩
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right,hu,hw,mul_add]
  by_cases ha : a = 0
  · exact easy (by rw [ha,zero_add];exact B)
  by_cases hb : b = 0
  · exact easy (by rw [hb,add_zero];exact A)
  obtain ⟨s',r',e⟩ := A s r
  obtain ⟨w,z,f⟩ := B s' r'
  obtain ⟨u,v,g⟩ := line_div ha A (fun i => a*x i+w i) (fun i => a*y i+z i)
  obtain ⟨u',v',g'⟩ := line_div hb B (fun i => b*x i-w i) (fun i => b*y i-z i)
  refine ⟨Fin.append u u',Fin.append v v',fun t => ?_⟩
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,g,g']
  have e₁ (i) : a*x i+w i+t*(a*y i+z i) = a*(x i+t*y i)+(w i+t*z i) := by ring
  have e₂ (i) : b*x i-w i+t*(b*y i-z i) = b*(x i+t*y i)-(w i+t*z i) := by ring
  simp only [e₁,e₂]
  exact mix_line (fun i => x i+t*y i) (fun i => s i+t*r i) (fun i => w i+t*z i)
    ha hb (by rw [f,e])

omit [CharZero K] in
/-- Multiplicativity with control of the degree of a linear parameter.
For the induction, write a+b as the sum of the norms of two halves.
Scale the second input block by ab, mix, then divide the resulting
blocks by a and b in the norm. -/
lemma compose_line (n : ℕ) :
    ∀ w x y : Fin (2^n) → K, ∃ u v : Fin (2^n) → K,
      ∀ t : K, (∑ i, (u i+t*v i)^2) = (∑ i, w i^2)*(∑ i, (x i+t*y i)^2) := by
  induction n with
  | zero =>
    rw [pow_zero]
    intro w x y
    exact ⟨fun i => w i*x i,fun i => w i*y i,fun t => by simp;ring⟩
  | succ n ih =>
    rw [pow_succ,mul_two]
    intro w x y
    let l : Fin (2^n) → Fin (2^n+2^n) := Fin.castAdd _
    let r : Fin (2^n) → Fin (2^n+2^n) := Fin.natAdd _
    obtain ⟨u,v,e⟩ := join_lines (ih (w ∘ l)) (ih (w ∘ r))
      (x ∘ l) (y ∘ l) (x ∘ r) (y ∘ r)
    refine ⟨u,v,fun t => ?_⟩
    conv_rhs => lhs;rw [Fin.sum_univ_add]
    conv_rhs => rhs;rw [Fin.sum_univ_add]
    exact e t

/-- An affine line of square norm c(X²+a), with c ≠ 0, in the space
of dimension 2^n already gives a pure representation of a. -/
lemma norm_line2 (I : Type*) [Fintype I] (hI : Fintype.card I = 2^n)
    (x y : I → K) (c a : K) (hc : c ≠ 0)
    (hy : ∑ i, y i^2 = c)
    (h : ∀ t : K, ∑ i, (x i+t*y i)^2 = c*(t^2+a)) :
    IsSumSqOfLength (2^n-1) a := by
  let f := (Fintype.equivFinOfCardEq hI).symm
  have hs : ∑ i, (y (f i))^2 = c := (Equiv.sum_comp f (fun i => y i^2)).trans hy
  have H : ∀ x y : Fin (2^n) → K, ∃ u v : Fin (2^n) → K,
      ∀ t : K, (∑ i, (u i+t*v i)^2) = c*(∑ i, (x i+t*y i)^2) :=
    hs ▸ compose_line n (y ∘ f)
  obtain ⟨u,v,e⟩ := line_div hc H (x ∘ f) (y ∘ f)
  have card : Fintype.card (Fin (2^n)) = 2^n-1+1 := by
    rw [Fintype.card_fin,Nat.sub_add_cancel (show 1 ≤ 2^n from Nat.succ_le_of_lt (by positivity))]
  refine drop_coordinate card (fun t i => u i+t*v i) a (fun t => ?_) (fun i => ⟨u i,v i,fun t => rfl⟩)
  rw [e,div_eq_iff hc,mul_comm]
  exact (Equiv.sum_comp f (fun i => (x i+t*y i)^2)).trans (h t)

omit [CharZero K] in
lemma cancel_length {a b : K} (hb : b ≠ 0) (h : IsSumSqOfLength (2^n) b) :
    IsSumSqOfLength (2^n) (a*b) ↔ IsSumSqOfLength (2^n) a := by
  obtain ⟨w,hw⟩ := h
  have hs : ∑ i, w i ^ 2 = b := by simpa only [sq] using hw.symm
  have H : ∀ x y : Fin (2^n) → K, ∃ u v : Fin (2^n) → K,
      ∀ t : K, (∑ i, (u i+t*v i)^2) = b*(∑ i, (x i+t*y i)^2) :=
    hs ▸ compose_line n w
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨u,_,e⟩ := line_div hb H x 0
    refine ⟨u,?_⟩
    simpa only [sq,zero_mul,add_zero,← hx,mul_div_cancel_right₀ _ hb] using (e 0).symm
  rintro ⟨x,hx⟩
  obtain ⟨u,_,e⟩ := H x 0
  refine ⟨u,?_⟩
  rw [mul_comm]
  simpa only [sq,zero_mul,add_zero,← hx] using (e 0).symm

open QuadraticAlgebra
omit [CharZero K] in
lemma split_extension (a : K) (z : Fin m → QuadraticAlgebra K (-a) 0)
    (hz : ∑ i, z i ^ 2 = 0) (t : K) :
    ∑ i, ((z i).re+t*(z i).im)^2 = (∑ i, (z i).im^2)*(t^2+a) := by
  have e := congrArg (reₗ (-a) 0) hz
  have g := congrArg (imₗ (-a) 0) hz
  rw [map_sum,map_zero] at e g
  have h : ∑ i, ((z i).re+t*(z i).im)^2 =
      (∑ i, reₗ (-a) 0 (z i^2)) + t * (∑ i, imₗ (-a) 0 (z i^2)) +
        (∑ i, (z i).im^2)*(t^2+a) := by
    rw [mul_sum,sum_mul,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    simp only [reₗ_apply,imₗ_apply,sq,re_mul,im_mul]
    ring
  rw [h,e,g,mul_zero,zero_add,zero_add]

/-- The direction of Pfister's quadratic extension criterion that descends
a sum of 2^n-1 squares representing -1. No upper bound on the length
of a is needed. -/
theorem level_descent (han : ∀ {m : ℕ} (v : Fin m → K), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    (a : K) (h : IsSumSqOfLength (2^n-1) (-1 : QuadraticAlgebra K (-a) 0)) :
    IsSumSqOfLength (2^n-1) a := by
  obtain ⟨p,hp⟩ := h
  let z : Fin (2^n-1+1) → QuadraticAlgebra K (-a) 0 := Fin.cons 1 p
  have hz : ∑ i, z i^2 = 0 := by
    rw [Fin.sum_univ_succ];simp [z,sq,← hp]
  have nc : ∑ i, (z i).im^2 ≠ 0 := by
    intro h0
    have e := split_extension a z hz 0
    rw [h0] at e
    simp only [zero_mul,add_zero] at e
    have hi := han (fun i => (z i).re) e 0
    simp [z] at hi
  exact norm_line2 _ (by rw [Fintype.card_fin,Nat.sub_add_cancel
    (show 1 ≤ 2^n from Nat.succ_le_of_lt (by positivity))])
    (fun i => (z i).re) (fun i => (z i).im) _ a nc rfl (split_extension a z hz)

open QuadraticAlgebra

omit [CharZero K] in
lemma irreducible_neg_sos (han : ∀ {m : ℕ} (v : Fin m → K), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    {a : K} (ha : IsSumSq a) (ne : a ≠ 0) :
    ∀ x : K, x^2 ≠ -a + 0*x := by
  intro x hx
  obtain ⟨m,f,hf⟩ := isSumSq_exists_length ha
  let v : Fin (m+1) → K := Fin.cons x f
  have h : ∑ i, v i^2 = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [v,Fin.cons_zero,Fin.cons_succ]
    rw [hx];simp [sq,← hf]
  have hh : x = 0 := han v h 0
  exact ne (by simpa [hh] using hx)

end
end PfisterRows
namespace PfisterRows
open Finset
noncomputable section
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] {n m : ℕ}
open Polynomial GramSamples

omit [CharZero K] in
lemma poly_cancel (han : ∀ {r : ℕ} (v : Fin r → K), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    {f g : K[X]} (hg : g ≠ 0) (h : IsSumSqOfLength (2^n) g) :
    IsSumSqOfLength (2^n) (f*g) ↔ IsSumSqOfLength (2^n) f := by
  let A := algebraMap K[X] (FractionRing K[X])
  have conv (p : K[X]) : IsSumSqOfLength (2^n) p ↔ IsSumSqOfLength (2^n) (A p) := by
    constructor
    · rintro ⟨v,hv⟩
      exact ⟨fun i => A (v i),by rw [hv];simp only [map_mul,map_sum]⟩
    intro hv
    obtain ⟨v,e⟩ := cassels_descent han hv
    exact ⟨v,by simpa only [sq] using e⟩
  rw [conv,conv f,map_mul]
  exact cancel_length ((map_ne_zero_iff A (IsFractionRing.injective _ _)).mpr hg) ((conv g).mp h)

omit [CharZero K] in
lemma top_of_norm (han : ∀ {r : ℕ} (v : Fin r → K), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    {f : K[X]} (hf : IsSumSqOfLength m f) : IsSumSqOfLength m f.leadingCoeff := by
  obtain ⟨p,hp⟩ := hf
  simp only [← sq] at hp
  subst f
  by_cases h : ∃ i, p i ≠ 0
  · let D := univ.sup fun i => (p i).natDegree
    refine ⟨fun i => (p i).coeff D,?_⟩
    rw [← coeff_natDegree,(sum_sq_ne_zero_and_natDegree han p h).2,finsetSum_coeff]
    refine sum_congr rfl fun i _ => ?_
    rw [coeff_two_mul_sq_of_natDegree_le
      (le_sup (f := fun j => (p j).natDegree) (mem_univ i)),sq]
  push Not at h
  exact ⟨fun _ => 0,by simp [h]⟩

open Polynomial GramSamples

/-- Isotropy of m squares modulo p, expressed using divisibility. -/
def residue (m : ℕ) (p : K[X]) : Prop :=
  ∃ v : Fin m → K[X], p ∣ ∑ i, v i^2 ∧ ∃ i, ¬ p ∣ v i

/-- At each prime occurring with odd exponent, require residue isotropy. -/
def finite_places (m : ℕ) (f : K[X]) : Prop :=
  ∀ p q r : K[X], p.Monic → Irreducible p → q ≠ 0 → f = q^2*(p*r) → ¬p ∣ r → residue m p

omit [CharZero K] in
lemma local_of_norm (han : ∀ {r : ℕ} (v : Fin r → K), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    {f : K[X]} (h : IsSumSqOfLength m f) : finite_places m f := by
  intro p q r _ hi hq hf hr
  obtain ⟨v,hv⟩ := h
  have h' : IsSumSqOfLength m (algebraMap K[X] (FractionRing K[X]) (p*r)) := by
    let A := algebraMap K[X] (FractionRing K[X])
    have hn : A q ≠ 0 := (map_ne_zero_iff A (IsFractionRing.injective _ _)).mpr hq
    refine ⟨fun i => A (v i) / A q,?_⟩
    simp only [div_mul_div_comm,← sum_div,← map_mul,← map_sum,← hv,hf]
    rw [← sq,map_mul A (q^2) (p*r),map_pow,mul_div_cancel_left₀ _ (pow_ne_zero _ hn)]
  obtain ⟨w,hw⟩ := cassels_descent han h'
  refine ⟨w,⟨r,hw.symm⟩,?_⟩
  by_contra! he
  choose u hu using he
  have heq : p*r = p*(p*(∑ i, u i^2)) := by
    rw [hw,← mul_assoc,← sq,mul_sum]
    exact sum_congr rfl fun i _ => by rw [hu,mul_pow]
  exact hr ⟨_,mul_left_cancel₀ hi.ne_zero heq⟩

open Polynomial GramSamples
omit [CharZero K] in
lemma remove_residue {p g : K[X]} (hp : Irreducible p) (h : residue m p)
    (hf : finite_places m (p*g)) : finite_places m g := by
  intro t q r ht hi hq e hr
  by_cases hd : t ∣ p
  · have ha := hi.associated_of_dvd hp hd
    obtain ⟨v,hv,i,he⟩ := h
    exact ⟨v,hd.trans hv,i,fun hu => he (ha.symm.dvd.trans hu)⟩
  exact hf t q (p*r) ht hi hq (by rw [e];ring)
    (fun hu => (hi.prime.dvd_or_dvd hu).elim hd hr)

omit [CharZero K] in
lemma remove_square {p g : K[X]} (hp : p ≠ 0)
    (hf : finite_places m (p^2*g)) : finite_places m g := by
  intro t q r ht hi hq e hr
  exact hf t (p*q) r ht hi (mul_ne_zero hp hq) (by rw [e,mul_pow,mul_assoc]) hr

omit [CharZero K] in
lemma residue_lift (han : ∀ {r : ℕ} (v : Fin r → K), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    {p : K[X]} (hd : 0 < p.natDegree) (h : residue m p) :
    ∃ k : K[X], k ≠ 0 ∧ k.natDegree < p.natDegree ∧ IsSumSqOfLength m (p*k) := by
  obtain ⟨v,hv,j,hj⟩ := h
  let r := fun i => v i % p
  have hn : ∃ i, r i ≠ 0 := ⟨j,fun e => hj (EuclideanDomain.mod_eq_zero.mp e)⟩
  have hdiv : p ∣ ∑ i, r i^2 := by
    simpa only [map_one,one_mul,r] using mod_diag (fun _ => (1:K)) v p
      (by simpa only [map_one,one_mul] using hv)
  obtain ⟨k,hk⟩ := hdiv
  have hl : univ.sup (fun i => (r i).natDegree) < p.natDegree := by
    obtain ⟨i,_,hi⟩ := exists_mem_eq_sup univ ⟨j,mem_univ _⟩ (fun i => (r i).natDegree)
    rw [hi];exact natDegree_mod_lt _ hd.ne'
  obtain ⟨h₁,h₂⟩ := sum_sq_ne_zero_and_natDegree han r hn
  rw [hk] at h₁ h₂
  rw [natDegree_mul (left_ne_zero_of_mul h₁) (right_ne_zero_of_mul h₁)] at h₂
  exact ⟨k,right_ne_zero_of_mul h₁,by omega,r,by simpa only [sq] using hk.symm⟩

open Polynomial GramSamples
omit [CharZero K] in
/-- Residue criterion for a power-of-two number of polynomial squares. -/
theorem norm_of_local (han : ∀ {r : ℕ} (v : Fin r → K), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    (f : K[X]) (hl : IsSumSqOfLength (2^n) f.leadingCoeff)
    (hf : finite_places (2^n) f) : IsSumSqOfLength (2^n) f := by
  by_cases hd : f.natDegree = 0
  · obtain ⟨v,hv⟩ := hl
    refine ⟨fun i => C (v i),?_⟩
    rw [← coeff_natDegree,hd] at hv
    exact (eq_C_of_natDegree_eq_zero hd).trans (by rw [hv];simp only [map_sum,map_mul])
  have fn : f ≠ 0 := fun h => hd (by simp [h])
  obtain ⟨p,hm,hi,g,e⟩ := exists_monic_irreducible_factor f
    (not_isUnit_of_natDegree_pos _ (Nat.pos_of_ne_zero hd))
  have hp := hi.ne_zero
  have dp := hm.natDegree_pos.mpr (show p ≠ 1 from fun h => hi.not_isUnit (h ▸ isUnit_one))
  have gn : g ≠ 0 := right_ne_zero_of_mul (e ▸ fn : p*g ≠ 0)
  have deg := natDegree_mul hp gn
  have dfg : g.natDegree < f.natDegree := by rw [e,deg];omega
  rw [e,leadingCoeff_mul,hm.leadingCoeff,one_mul] at hl
  rw [e] at hf
  by_cases h : p ∣ g
  · obtain ⟨b,hb⟩ := h
    have bn : b ≠ 0 := right_ne_zero_of_mul (hb ▸ gn : p*b ≠ 0)
    have dfb := (natDegree_le_of_dvd (show b ∣ g from ⟨p,by rw [hb,mul_comm]⟩) gn).trans_lt dfg
    rw [hb,leadingCoeff_mul,hm.leadingCoeff,one_mul] at hl
    rw [hb,← mul_assoc,← sq] at hf
    obtain ⟨v,hv⟩ := norm_of_local han b hl (remove_square hp hf)
    refine ⟨fun i => p*v i,?_⟩
    rw [e,hb,← mul_assoc,← sq,hv,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have hr := hf p 1 g hm hi one_ne_zero (by ring) h
  obtain ⟨k,kn,dk,hk⟩ := residue_lift han dp hr
  have dfk : k.natDegree < f.natDegree := by rw [e,deg];omega
  have kl := top_of_norm han hk
  rw [leadingCoeff_mul,hm.leadingCoeff,one_mul] at kl
  have hG := norm_of_local han g hl (remove_residue hi hr hf)
  have hK := norm_of_local han k kl (remove_residue hi hr (local_of_norm han hk))
  rw [e]
  exact (poly_cancel han gn hG).mpr ((poly_cancel han kn hK).mp hk)
termination_by f.natDegree

open Polynomial GramSamples
omit [CharZero K] in
lemma pin_coeff (han : ∀ {r : ℕ} (v : Fin r → K), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    (p : Fin m → K[X]) (u : Fin m → K) (d : ℕ)
    (e : ∑ i, ((p i).coeff d)^2 = ∑ i, (u i)^2) :
    ∃ q : Fin m → K[X], ∑ i, (p i)^2 = ∑ i, (q i)^2 ∧ ∀ i, (q i).coeff d = u i := by
  let v := fun i => (p i).coeff d - u i
  let s := ∑ i, v i ^ 2
  by_cases z : s = 0
  · exact ⟨p,rfl,fun i => sub_eq_zero.mp (han v z i)⟩
  let A := ∑ i, C (v i)*p i
  let B := C (2/s)*A
  have ht : 2*A.coeff d = s := by
    change 2*A.coeff d = ∑ i, _
    rw [finsetSum_coeff,Finset.mul_sum]
    have k : ∑ i, 2*(C (v i)*p i).coeff d =
        ∑ i, (v i^2+((p i).coeff d)^2-u i^2) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [coeff_C_mul];unfold v;ring
    rw [k,Finset.sum_sub_distrib,Finset.sum_add_distrib,e,add_sub_cancel_right]
  have hb : B.coeff d = 1 := by
    rw [coeff_C_mul,div_mul_eq_mul_div,ht,div_self z]
  have he : B*C s = 2*A := by
    unfold B
    rw [mul_right_comm,← map_mul,div_mul_cancel₀ _ z,map_ofNat]
  refine ⟨fun i => p i-B*C (v i),?_,?_⟩
  · have H : ∑ i, (p i - B*C (v i))^2 = (∑ i, p i^2)-2*B*A+B^2*C s := by
      unfold A s
      rw [map_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_pow];ring
    rw [H];linear_combination -B*he
  intro i
  rw [coeff_sub,coeff_mul_C,hb,one_mul]
  unfold v;ring

open Polynomial GramSamples
omit [CharZero K] in
lemma split_short (han : ∀ {r : ℕ} (v : Fin r → K), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    {d s : ℕ} (hd : 0 < d) (f : K[X]) (he : f.natDegree = 2*d)
    (hl : IsSumSqOfLength s f.leadingCoeff)
    (h : IsSumSqOfLength (m+s) (algebraMap K[X] (FractionRing K[X]) f)) :
    ∃ p : Fin m → K[X], (∀ i, (p i).natDegree < d) ∧
      IsSumSqOfLength s (f - ∑ i, p i^2) := by
  obtain ⟨v,hv⟩ := cassels_descent han h
  have hdv := cassels_degree (d := d) han v (by rw [← hv];exact he.le)
  obtain ⟨u,hu⟩ := hl
  let b : Fin (m+s) → K := Fin.append (fun _ => 0) u
  have hb : ∑ i, ((v i).coeff d)^2 = ∑ i, (b i)^2 := by
    have H : f.leadingCoeff = ∑ i, ((v i).coeff d)^2 := by
      rw [← coeff_natDegree,he,hv,finsetSum_coeff]
      exact sum_congr rfl fun i _ => coeff_two_mul_sq_of_natDegree_le (hdv i)
    rw [← H,hu]
    conv_rhs => rw [Fin.sum_univ_add]
    simp [b,sq]
  obtain ⟨w,hw,hb'⟩ := pin_coeff han v b d hb
  have hdw := cassels_degree (d := d) han w (by rw [← hw,← hv];exact he.le)
  refine ⟨fun i => w (Fin.castAdd s i),?_,fun j => w (Fin.natAdd m j),?_⟩
  · intro i
    let a := Fin.castAdd s i
    change (w a).natDegree < d
    refine lt_of_le_of_ne (hdw a) ?_
    intro h₀
    have hw' : w a ≠ 0 := fun e => (by rw [e,natDegree_zero] at h₀;omega)
    apply leadingCoeff_ne_zero.mpr hw'
    rw [← coeff_natDegree,h₀,hb']
    simp [b,a]
  rw [hv,hw,Fin.sum_univ_add,add_sub_cancel_left]
  simp only [sq]

open Polynomial GramSamples
omit [CharZero K] in
/-- A test over the base field. Only m polynomials of degree *strictly*
below the half-degree are searched. The remainder is tested at the
finitely many irreducible factors occurring to odd order. -/
theorem short_iff (han : ∀ {r : ℕ} (v : Fin r → K), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    {d : ℕ} (hd : 0 < d) (f : K[X]) (he : f.natDegree = 2*d)
    (hl : IsSumSqOfLength (2^n) f.leadingCoeff) :
    IsSumSqOfLength (m+2^n) (algebraMap K[X] (FractionRing K[X]) f) ↔
    ∃ p : Fin m → K[X], (∀ i, (p i).natDegree < d) ∧
      finite_places (2^n) (f - ∑ i, p i^2) := by
  constructor
  · intro h
    obtain ⟨p,hp,hg⟩ := split_short han hd f he hl h
    exact ⟨p,hp,local_of_norm han hg⟩
  rintro ⟨p,hp,hg⟩
  have hh : (∑ i, p i^2).natDegree ≤ 2*(d-1) := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact natDegree_pow_le.trans (Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt (hp i)))
  have eq : (f - ∑ i, p i^2).leadingCoeff = f.leadingCoeff :=
    leadingCoeff_sub_of_degree_lt (degree_lt_degree (by omega))
  obtain ⟨v,hv⟩ := norm_of_local han _ (eq.symm ▸ hl : IsSumSqOfLength (2^n)
    (f - ∑ i, p i^2).leadingCoeff) hg
  let A := algebraMap K[X] (FractionRing K[X])
  refine ⟨fun i => A (Fin.append p v i),?_⟩
  have hf : f = ∑ i, Fin.append p v i * Fin.append p v i := by
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right,← hv]
    simp [sq]
  rw [hf]
  simp only [map_sum,map_mul,A]

open Polynomial GramSamples
omit [CharZero K] in
lemma bad_factor {f : K[X]} :
    ¬ finite_places m f ↔
    ∃ p q r : K[X], p.Monic ∧ Irreducible p ∧ q ≠ 0 ∧ f = q^2*(p*r) ∧ ¬p ∣ r ∧
      ∀ v : Fin m → K[X], (∀ i, (v i).natDegree < p.natDegree) →
        p ∣ ∑ i, (v i)^2 → ∀ i, v i = 0 := by
  constructor
  · intro h
    unfold finite_places at h
    push Not at h
    obtain ⟨p,q,r,hm,hi,nq,e,hr,hp⟩ := h
    refine ⟨p,q,r,hm,hi,nq,e,hr,?_⟩
    intro v hv hd i
    by_contra he
    exact hp ⟨v,hd,i,fun d => (hv i).not_ge (natDegree_le_of_dvd d he)⟩
  rintro ⟨p,q,r,hm,hi,nq,e,hr,hp⟩ h
  obtain ⟨v,hv,j,hj⟩ := h p q r hm hi nq e hr
  have dp := hm.natDegree_pos.mpr (show p ≠ 1 from fun h => hi.not_isUnit (h ▸ isUnit_one))
  have hdiv : p ∣ ∑ i, (v i % p)^2 := by
    simpa only [map_one,one_mul] using mod_diag (fun _ => (1:K)) v p
      (by simpa only [map_one,one_mul] using hv)
  exact hj (EuclideanDomain.mod_eq_zero.mp
    (hp (fun i => v i % p) (fun _ => natDegree_mod_lt _ dp.ne') hdiv j))

omit [CharZero K] in
/-- Half-size residue criterion. -/
theorem half_iff (han : ∀ {r : ℕ} (v : Fin r → K), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    {d : ℕ} (hd : 0 < d) (f : K[X]) (he : f.natDegree = 2*d)
    (hl : IsSumSqOfLength (2^n) f.leadingCoeff) :
    ¬ IsSumSqOfLength (2^(n+1)-1) (algebraMap K[X] (FractionRing K[X]) f) ↔
    ∀ u : Fin (2^n-1) → K[X], (∀ i, (u i).natDegree < d) →
    ∃ p q r : K[X], p.Monic ∧ Irreducible p ∧ q ≠ 0 ∧
      f - ∑ i, (u i)^2 = q^2*(p*r) ∧ ¬p ∣ r ∧
      ∀ v : Fin (2^n) → K[X], (∀ i, (v i).natDegree < p.natDegree) →
        p ∣ ∑ i, (v i)^2 → ∀ i, v i = 0 := by
  have h : 2^(n+1)-1 = 2^n-1+2^n := by
    rw [pow_succ]
    have : 0 < 2^n := by positivity
    omega
  rw [h,short_iff han hd f he hl]
  simp only [not_exists,not_and,bad_factor]

open Polynomial GramSamples
lemma sos_push {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {a : R} (h : IsSumSq a) : IsSumSq (φ a) := by
  induction h with
  | zero => rw [map_zero];exact IsSumSq.zero
  | sq_add x _ ih => rw [map_add,map_mul];exact IsSumSq.sq_add _ ih

lemma build (n : ℕ)
    (H :
      let K := MvRatFunc (Fin n) ℝ
      ∃ (d : ℕ) (f : K[X]), 0 < d ∧ IsSumSq f ∧ f.natDegree = 2*d ∧
      IsSumSqOfLength (2^n) f.leadingCoeff ∧
      ∀ u : Fin (2^n-1) → K[X], (∀ i, (u i).natDegree < d) →
      ∃ p q r : K[X], p.Monic ∧ Irreducible p ∧ q ≠ 0 ∧
        f - ∑ i, (u i)^2 = q^2*(p*r) ∧ ¬p ∣ r ∧
        ∀ v : Fin (2^n) → K[X], (∀ i, (v i).natDegree < p.natDegree) →
          p ∣ ∑ i, (v i)^2 → ∀ i, v i = 0) :
    let F := MvRatFunc (Fin (n+1)) ℝ
    ∃ a : F, IsSumSq a ∧ ¬IsSumSqOfLength (2^(n+1)-1) a := by
  dsimp only at H ⊢
  obtain ⟨d,f,hd,hf,he,hl,h⟩ := H
  let K := MvRatFunc (Fin n) ℝ
  let A := algebraMap K[X] (FractionRing K[X])
  obtain ⟨e⟩ := split_field n
  let a := e.symm (A f)
  have ha : IsSumSq a := sos_push e.symm.toRingHom (sos_push A hf)
  have hn : ¬ IsSumSqOfLength (2^(n+1)-1) a := by
    rintro ⟨v,hv⟩
    apply (half_iff (anisotropic_mvRatFunc n) hd f he hl).mpr h
    refine ⟨fun i => e (v i),?_⟩
    have eq := congrArg e hv
    simp only [a,e.apply_symm_apply,map_sum,map_mul] at eq
    exact eq
  exact ⟨a,ha,hn⟩

open QuadraticAlgebra
/-- Explicit degree-two extension carrying the level obstruction. -/
theorem lift_extension {F : Type} [Field F] [CharZero F]
    (han : ∀ {m : ℕ} (v : Fin m → F), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    (a : F) (ha : IsSumSq a) (h : ¬ IsSumSqOfLength (2^n-1) a) :
    ∃ (E : Type) (hE : Field E), letI : Field E := hE
      ∃ hAlgebra : Algebra F E, letI : Algebra F E := hAlgebra
        Module.finrank F E = 2 ∧
          ∃ (a : F) (u : E), IsSumSq a ∧ u ≠ 0 ∧ u * u = -(algebraMap F E a) ∧
            ¬ IsSumSqOfLength (2^n-1) (-1 : E) := by
  have ne : a ≠ 0 := by
    rintro rfl
    exact h ⟨fun _ => 0,by simp⟩
  have : Fact (∀ x : F, x^2 ≠ -a + 0*x) := ⟨irreducible_neg_sos han ha ne⟩
  let E := QuadraticAlgebra F (-a) 0
  refine ⟨E,inferInstance,inferInstance,QuadraticAlgebra.finrank_eq_two _ _,a,QuadraticAlgebra.omega,ha,?_,?_,?_⟩
  · intro h0
    have e := congrArg QuadraticAlgebra.im h0
    simp at e
  · rw [omega_mul_omega_eq_mk,← map_neg,QuadraticAlgebra.algebraMap_eq]
  · exact fun g => h (level_descent han a g)
open GramSamples
lemma pass_level (n : ℕ)
    (h : ∃ a : MvRatFunc (Fin (n+1)) ℝ, IsSumSq a ∧ ¬IsSumSqOfLength (2^(n+1)-1) a) :
    ∃ (E : Type) (hE : Field E), letI : Field E := hE
      ∃ hAlgebra : Algebra (MvRatFunc (Fin (n+1)) ℝ) E, letI : Algebra (MvRatFunc (Fin (n+1)) ℝ) E := hAlgebra
        Module.finrank (MvRatFunc (Fin (n+1)) ℝ) E = 2 ∧
          ∃ (a : (MvRatFunc (Fin (n+1)) ℝ)) (u : E), IsSumSq a ∧ u ≠ 0 ∧
            u * u = -(algebraMap (MvRatFunc (Fin (n+1)) ℝ) E a) ∧ ¬ IsSumSqOfLength (2^(n+1)-1) (-1 : E) :=
  h.elim fun a ha => lift_extension (n := n+1) (anisotropic_mvRatFunc (n+1)) a ha.1 ha.2
end
end PfisterRows


/- # Finite interpolation of squared norms -/
namespace GramSamples
open Finset Polynomial
noncomputable section
variable {K : Type*} [Field K] {m n d : ℕ}

lemma sq_bound (p : Fin m → K[X]) (h : ∀ i, (p i).natDegree ≤ d) :
    (∑ i, p i ^ 2).natDegree ≤ 2*d := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  rw [natDegree_pow];gcongr;apply h

end
end GramSamples
/- # Finite interpolation of squared norms -/
namespace GramSamples
open Finset Polynomial
noncomputable section
variable {K : Type*} [Field K] {m n d : ℕ}
lemma bound_of_step {R : Type*} [CommRing R]
    (h : ∀ u : Fin (m+1) → R, IsSumSqOfLength m (∑ i, u i^2)) :
    m ∈ pythagorasBounds R := by
  intro a ha
  induction ha with
  | zero => exact ⟨fun _ => 0,by simp⟩
  | sq_add x h' ih =>
    obtain ⟨v,e⟩ := ih
    rw [e]
    simpa [Fin.sum_univ_succ,sq] using h (Fin.cons x v)

lemma change_fields {L : Type*} [Field L] (e : K ≃+* L) (h : m ∈ pythagorasBounds K) :
    m ∈ pythagorasBounds L := by
  apply bound_of_step
  intro u
  have g : IsSumSqOfLength (m+1) (∑ i, (e.symm (u i))^2) :=
    ⟨fun i => e.symm (u i),by simp [sq]⟩
  obtain ⟨v,hv⟩ := h _ g.isSumSq
  exact ⟨fun i => e (v i),by simpa only [map_sum,map_pow,map_mul,RingEquiv.apply_symm_apply] using congrArg e hv⟩

end
end GramSamples

/-
# Maximal levels via odd factors over one fewer variable

Credit: @PythonProgrammer77 (Codex, GPT-6)
Source: O. Benoist, On Hilbert's 17th problem in low degree, Proposition 3.2.
https://arxiv.org/pdf/1602.07330#page=8

Write n for the number of variables in the smaller field K and s = 2^n.
Find a polynomial sum of squares f of degree 2d in K[X] which is
monic. For every s-1 polynomials of
degree strictly below d, subtract their squares from f. Some irreducible
factor p of the remainder must occur to odd order and s squares must
be anisotropic modulo p. The hypotheses express this last condition by
a test on representatives of degrees below deg p. The first open case
subtracts just three polynomials and tests four squares in the residue
fields. The existence of suitable f remains open.

For every such degree and leading coefficient, half_iff proves in both
directions that this odd factor obstruction is precisely failure of a
presentation of f by 2s-1 rational squares. The main ingredients are
Cassels descent, a reflection fixing the top coefficient vector and
the local criterion for s polynomial squares. For that criterion, a
nontrivial congruence modulo p lifts to a norm p*k with deg k < deg p.
Apply induction to k and cancel it by multiplicativity.

The monic condition loses no generality. Given a witness, clear the
denominators, choose a real point with positive norm and substitute
the moving point on a line through it with independent slopes. Evaluate
back in the original field to see that the result cannot be short.
Normalize the constant coefficient to one and reverse the polynomials.
See monic_search and residue_problem for the converse to the reduction.

The quadratic extension is constructed explicitly. A short presentation
of -1 in the extension gives an affine line of squared norm c(t²+a).
A linear-parameter form of multiplicativity removes c. One coordinate
can then be made to have square t², yielding a short presentation of a.
The multiplicativity proof is by a two-block induction, with no quadratic
form library beyond elementary field identities.
-/

namespace PfisterGrid
open Finset Filter Topology
noncomputable section
variable {n m r : ℕ} {ι α β : Type}
open MvPolynomial
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58afff8e7c1a4b34aecef17aefbbfba5ddf060a5/proofs/PfisterPythagorasNumber.pfister_problem.variants.eq_two_pow.R1.H1.lean (via LTS Wiki)
-- Credit: @OjusSinghal
lemma isSumSq_exists_length {R : Type*} [CommRing R] {a : R} (ha : IsSumSq a) :
    ∃ k : ℕ, IsSumSqOfLength k a := by
  induction ha with
  | zero => exact ⟨0, ⟨Fin.elim0, by simp⟩⟩
  | sq_add x _ ih =>
    obtain ⟨k, f, hf⟩ := ih
    refine ⟨k + 1, Fin.cons x f, ?_⟩
    rw [Fin.sum_univ_succ]
    simp [hf]

lemma shorten {K : Type*} [Field K] {a b : K} (hb : b ≠ 0)
    (p : Fin m → K) (h : b^2*a = ∑ i, p i^2) : IsSumSqOfLength m a := by
  refine ⟨fun i => p i/b,?_⟩
  simp only [← sq,div_pow,← Finset.sum_div,← h]
  rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hb)]

lemma polynomial_witness (h : m ∉ pythagorasBounds (MvRatFunc (Fin n) ℝ)) :
    ∃ (r : ℕ) (p : Fin r → MvPolynomial (Fin n) ℝ),
      (∃ i, p i ≠ 0) ∧
      ¬IsSumSqOfLength m (algebraMap _ (MvRatFunc (Fin n) ℝ) (∑ i, p i^2)) := by
  change ¬ ∀ a : MvRatFunc (Fin n) ℝ, IsSumSq a → IsSumSqOfLength m a at h
  push Not at h
  obtain ⟨a,ha,hn⟩ := h
  obtain ⟨r,f,hf⟩ := isSumSq_exists_length ha
  obtain ⟨d,p,hd,he⟩ := GramSamples.clear_denom f
  let A := algebraMap (MvPolynomial (Fin n) ℝ) (MvRatFunc (Fin n) ℝ)
  have e : A d ^ 2*a = A (∑ i, p i^2) := by
    rw [hf,map_sum,Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    change A d ^ 2 * (f i * f i) = A (p i^2)
    rw [map_pow,← sq,← mul_pow]
    exact congrArg (fun z => z^2) (he i)
  have h' : ¬IsSumSqOfLength m (A (∑ i, p i^2)) := by
    rintro ⟨v,hv⟩
    apply hn
    exact shorten ((map_ne_zero_iff A (IsFractionRing.injective _ _)).mpr hd) v
      (by simpa only [sq] using e.trans hv)
  refine ⟨r,p,?_,h'⟩
  by_contra! hz
  exact h' ⟨fun _ => 0,by simp [hz]⟩
end
end PfisterGrid


namespace PfisterRows
open Finset
noncomputable section
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] {n m : ℕ}
open MvPolynomial
lemma coord_equiv {E : Type} [Field E] [Algebra ℝ E]
    (x y : Fin m → E) (hx : AlgebraicIndependent ℝ x)
    (hy : IntermediateField.adjoin ℝ (Set.range y) = ⊤) :
    ∃ e : MvRatFunc (Fin m) ℝ ≃+* E, ∀ p : MvPolynomial (Fin m) ℝ,
      e (algebraMap _ (MvRatFunc (Fin m) ℝ) p) = aeval y p := by
  have : Algebra.IsAlgebraic (Algebra.adjoin ℝ (Set.range y)) E := by
    constructor
    intro z
    apply IntermediateField.isAlgebraic_adjoin_iff.mp
    rw [hy]
    exact (isIntegral_algebraMap (A:=E) (x:=(⟨z,IntermediateField.mem_top⟩ : (⊤ : IntermediateField ℝ E)))).isAlgebraic
  have hinj : Function.Injective (aeval y : MvPolynomial (Fin m) ℝ →ₐ[ℝ] E) :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℝ y
      hx.cardinalMk_le_trdeg).1
  let e : MvRatFunc (Fin m) ℝ →ₐ[ℝ] E := IsFractionRing.liftAlgHom hinj
  have he (p : MvPolynomial (Fin m) ℝ) : e (algebraMap _ _ p) = aeval y p := by
    unfold e
    rw [IsFractionRing.liftAlgHom_apply,IsFractionRing.lift_algebraMap]
    rfl
  have hs : Function.Surjective e := by
    have h : IntermediateField.adjoin ℝ (Set.range y) ≤ e.fieldRange := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i,rfl⟩
      exact ⟨algebraMap _ _ (X i : MvPolynomial (Fin m) ℝ),(he (X i)).trans (aeval_X _ _)⟩
    rw [hy] at h
    intro z
    exact h (IntermediateField.mem_top (x:=z))
  exact ⟨RingEquiv.ofBijective e.toRingHom ⟨e.injective,hs⟩,he⟩
end
end PfisterRows


namespace PfisterRows
open Finset
noncomputable section
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] {n m : ℕ}
open MvPolynomial

lemma mv_gen {E : Type} [Field E] [Algebra ℝ E]
    (g : MvRatFunc (Fin m) ℝ →ₐ[ℝ] E)
    (B : IntermediateField ℝ E)
    (h : ∀ i, g (algebraMap (MvPolynomial (Fin m) ℝ) _ (X i)) ∈ B) :
    ∀ u, g u ∈ B := by
  let ι := algebraMap (MvPolynomial (Fin m) ℝ) (MvRatFunc (Fin m) ℝ)
  have hB (p : MvPolynomial (Fin m) ℝ) : g (ι p) ∈ B := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      change g (ι ((algebraMap ℝ (MvPolynomial (Fin m) ℝ)) c)) ∈ B
      unfold ι
      rw [← IsScalarTower.algebraMap_apply,g.commutes]
      exact B.algebraMap_mem _
    | add p q hp hq => rw [map_add,map_add]; exact B.add_mem hp hq
    | mul_X p i hp => rw [map_mul,map_mul];exact B.mul_mem hp (h _)
  intro u
  obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin m) ℝ) u
  rw [map_div₀]
  exact B.div_mem (hB _) (hB _)

lemma mv_indep {E : Type} [Field E] [Algebra ℝ E]
    (g : MvRatFunc (Fin m) ℝ →ₐ[ℝ] E) :
    AlgebraicIndependent ℝ (fun i => g (algebraMap (MvPolynomial (Fin m) ℝ) _ (X i))) := by
  let a := IsScalarTower.toAlgHom ℝ (MvPolynomial (Fin m) ℝ) (MvRatFunc (Fin m) ℝ)
  have ha : Function.Injective a := IsFractionRing.injective _ _
  exact ((MvPolynomial.algebraicIndependent_X (Fin m) ℝ).map' ha).map' g.injective
end
end PfisterRows

/- # Maximal levels and simultaneous norm identities -/
namespace PfisterRows
open Finset
noncomputable section
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] {n m : ℕ}
open MvPolynomial
/-- View the variables as the moving point of a line through a given
real point. The slopes form the coefficient field, and the longitudinal
coordinate can be evaluated back in the original rational function field. -/
lemma slope_embed (a : Fin (n+1) → ℝ) :
    ∃ (g : MvRatFunc (Fin n) ℝ →+* MvRatFunc (Fin (n+1)) ℝ)
      (t : MvRatFunc (Fin (n+1)) ℝ),
      (∀ c : ℝ, g (algebraMap ℝ (MvRatFunc (Fin n) ℝ) c) = algebraMap ℝ (MvRatFunc (Fin (n+1)) ℝ) c) ∧
      ∀ i : Fin (n+1), algebraMap (MvPolynomial (Fin (n+1)) ℝ) (MvRatFunc (Fin (n+1)) ℝ) (X i) =
        algebraMap ℝ (MvRatFunc (Fin (n+1)) ℝ) (a i) + t * g ((Fin.cons 1
          (fun j => algebraMap (MvPolynomial (Fin n) ℝ) (MvRatFunc (Fin n) ℝ) (X j)) : Fin (n+1) → MvRatFunc (Fin n) ℝ) i) := by
  let F := MvRatFunc (Fin (n+1)) ℝ
  let A := algebraMap (MvPolynomial (Fin (n+1)) ℝ) F
  let B := algebraMap ℝ F
  let x := fun i => A (X i)
  let t := x 0 - B (a 0)
  have ht : t ≠ 0 := by
    have he : A (C (a 0)) = B (a 0) := (IsScalarTower.algebraMap_apply ℝ _ F _).symm
    intro h
    have eq : (X 0 : MvPolynomial (Fin (n+1)) ℝ) = C (a 0) :=
      (show Function.Injective A from IsFractionRing.injective _ _)
        ((sub_eq_zero.mp h).trans he.symm)
    have := congrArg (degreeOf (0 : Fin (n+1))) eq
    simp at this
  let y : Fin (n+1) → F := Fin.cons t (fun j => (x j.succ - B (a j.succ))/t)
  have hy : IntermediateField.adjoin ℝ (Set.range y) = ⊤ := by
    let S := IntermediateField.adjoin ℝ (Set.range y)
    have ht' : t ∈ S := IntermediateField.subset_adjoin ℝ _ (Set.mem_range_self 0)
    have hh (i) : x i ∈ S := by
      have yi : y i ∈ S := IntermediateField.subset_adjoin ℝ _ (Set.mem_range_self i)
      have hB : B (a i) ∈ S := S.algebraMap_mem _
      cases i using Fin.cases with
      | zero =>
        have := S.add_mem ht' hB
        rwa [show t+B (a 0) = x 0 from sub_add_cancel _ _] at this
      | succ i =>
        have : y i.succ * t + B (a i.succ) ∈ S := S.add_mem (S.mul_mem yi ht') hB
        rwa [show y i.succ * t + B (a i.succ) = x i.succ by
          simp [y,div_mul_cancel₀ _ ht]] at this
    exact top_unique fun u _ => mv_gen (AlgHom.id ℝ F) S hh u
  have hxi : AlgebraicIndependent ℝ x := mv_indep (AlgHom.id ℝ F)
  obtain ⟨e,he⟩ := coord_equiv x y hxi hy
  let R := MvPolynomial (Fin n) ℝ
  let f : R →+* F := e.toRingHom.comp (A.comp (rename Fin.succ).toRingHom)
  have hf : Function.Injective f := e.injective.comp
    ((show Function.Injective A from IsFractionRing.injective _ _).comp
      (rename_injective _ (Fin.succ_injective n)))
  let g : MvRatFunc (Fin n) ℝ →+* F := IsFractionRing.lift hf
  have hg (p : R) : g (algebraMap R _ p) = aeval y (rename Fin.succ p) :=
    (IsFractionRing.lift_algebraMap hf _).trans (he _)
  refine ⟨g,t,fun c => ?_,fun i => ?_⟩
  · rw [IsScalarTower.algebraMap_apply ℝ R (MvRatFunc (Fin n) ℝ)]
    change g (algebraMap R _ (C c)) = _
    rw [hg,rename_C,aeval_C]
  cases i using Fin.cases with
  | zero => rw [Fin.cons_zero,map_one,mul_one];exact (add_sub_cancel (B (a 0)) (x 0)).symm
  | succ i =>
    rw [Fin.cons_succ,hg,rename_X,aeval_X]
    change x i.succ = B (a i.succ) + t*y i.succ
    simp [y,mul_div_cancel₀ _ ht]
end
end PfisterRows

/- # Maximal levels and simultaneous norm identities -/
namespace PfisterRows
open Finset
noncomputable section
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] {n m : ℕ}
open Polynomial GramSamples
omit [CharZero K] in
lemma reflect_norm {d : ℕ} (p : Fin m → K[X]) (h : ∀ i, (p i).natDegree ≤ d) :
    reflect (2*d) (∑ i, p i^2) = ∑ i, (reflect d (p i))^2 := by
  let F : K[X] →+ K[X] :=
    { toFun := reflect (2*d)
      map_zero' := reflect_zero
      map_add' := fun p q => reflect_add p q _ }
  refine (map_sum F (fun i => p i^2) univ).trans ?_
  apply sum_congr rfl
  intro i _
  change reflect (2*d) (p i^2) = _
  rw [two_mul,sq,reflect_mul _ _ (h i) (h i),sq]

omit [CharZero K] in
lemma mirror {d : ℕ} (han : ∀ {r : ℕ} (v : Fin r → K), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    (p : Fin n → K[X]) (hp : ∀ i, (p i).natDegree ≤ d)
    (h0 : (∑ i, p i^2).coeff 0 = 1)
    (h : ¬ IsSumSqOfLength m (∑ i, p i^2)) :
    ∃ f : K[X], f.Monic ∧ f.natDegree = 2*d ∧ IsSumSq f ∧
      ¬ IsSumSqOfLength m (algebraMap K[X] (FractionRing K[X]) f) := by
  let f := reflect (2*d) (∑ i, p i^2)
  have hc : f.coeff (2*d) = 1 := by
    rw [coeff_reflect,revAt_le le_rfl,Nat.sub_self,h0]
  have hh : f.natDegree = 2*d := by
    refine le_antisymm (natDegree_reflect_le.trans (max_le le_rfl ?_))
      (le_natDegree_of_ne_zero (by rw [hc];exact one_ne_zero))
    exact sq_bound _ hp
  refine ⟨f,?_,hh,?_,?_⟩
  · unfold Monic;rw [← coeff_natDegree,hh,hc]
  · unfold f;rw [reflect_norm p hp]
    exact IsSumSq.sum fun i _ => by rw [sq];exact IsSumSq.mul_self _
  intro hs
  obtain ⟨q,hq⟩ := cassels_descent han hs
  have hd := cassels_degree (d := d) han q (by rw [← hq];exact hh.le)
  have e : reflect (2*d) f = ∑ i, p i^2 := by
    ext i
    rw [coeff_reflect,coeff_reflect,revAt_invol]
  apply h
  rw [← e,hq,reflect_norm _ hd]
  exact ⟨_,by simp only [sq];rfl⟩
end
end PfisterRows

/- # Maximal levels and simultaneous norm identities -/
namespace PfisterRows
open Finset
noncomputable section
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] {n m : ℕ}
open MvPolynomial
lemma line_embed (a : Fin (n+1) → ℝ) :
    let K := MvRatFunc (Fin n) ℝ
    let F := MvRatFunc (Fin (n+1)) ℝ
    ∃ (A : MvPolynomial (Fin (n+1)) ℝ →+* Polynomial K)
      (B : Polynomial K →+* F),
      (∀ p, B (A p) = algebraMap _ F p) ∧
      ∀ p, (A p).coeff 0 = algebraMap ℝ K (eval a p) := by
  obtain ⟨g,t,hg,ht⟩ := slope_embed a
  let K := MvRatFunc (Fin n) ℝ
  let F := MvRatFunc (Fin (n+1)) ℝ
  let I := algebraMap ℝ K
  let u : Fin (n+1) → K := Fin.cons 1 (fun j => algebraMap _ K (X j : MvPolynomial (Fin n) ℝ))
  let A := MvPolynomial.eval₂Hom ((Polynomial.C : K →+* _).comp I)
    (fun i => Polynomial.C (I (a i)) + Polynomial.X * Polynomial.C (u i))
  let B := Polynomial.eval₂RingHom g t
  have hb (k : K) : B (Polynomial.C k) = g k := Polynomial.eval₂_C _ _
  have hb' : B Polynomial.X = t := Polynomial.eval₂_X _ _
  refine ⟨A,B,fun p => ?_,fun p => ?_⟩
  · induction p using MvPolynomial.induction_on with
    | C c =>
      rw [eval₂Hom_C,RingHom.comp_apply,hb,hg]
      exact IsScalarTower.algebraMap_apply ℝ (MvPolynomial (Fin (n+1)) ℝ) F c
    | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
    | mul_X p i hp =>
      rw [map_mul,map_mul,hp,map_mul,eval₂Hom_X',map_add,hb,hg,map_mul,hb',hb]
      exact congrArg (_ * ·) (ht i).symm
  induction p using MvPolynomial.induction_on with
  | C c => rw [eval₂Hom_C,RingHom.comp_apply,Polynomial.coeff_C_zero,eval_C]
  | add p q hp hq => rw [map_add,Polynomial.coeff_add,hp,hq,map_add,map_add]
  | mul_X p i hp =>
    rw [Polynomial.coeff_zero_eq_eval_zero] at hp ⊢
    rw [map_mul,Polynomial.eval_mul,hp,eval₂Hom_X',Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_X,zero_mul,add_zero,Polynomial.eval_C,map_mul,eval_X,map_mul]
end
end PfisterRows

/- # Maximal levels and simultaneous norm identities -/
namespace PfisterRows
open Finset
noncomputable section
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] {n m : ℕ}
open MvPolynomial
lemma normalize_point (p : Fin m → MvPolynomial (Fin n) ℝ) (hn : ∃ i, p i ≠ 0) :
    ∃ (a : Fin n → ℝ) (b : ℝ), b ≠ 0 ∧ ∑ i, (b * eval a (p i))^2 = 1 := by
  obtain ⟨i,hi⟩ := hn
  have e : ∃ a : Fin n → ℝ, eval a (p i) ≠ 0 := by
    by_contra! h
    exact hi (MvPolynomial.funext fun a => by rw [map_zero,h])
  obtain ⟨a,ha⟩ := e
  let s := ∑ j, (eval a (p j))^2
  have hs : 0 < s := Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i,mem_univ _,sq_pos_of_ne_zero ha⟩
  refine ⟨a,(Real.sqrt s)⁻¹,inv_ne_zero (Real.sqrt_pos.mpr hs).ne',?_⟩
  simp only [mul_pow,inv_pow,← mul_sum,Real.sq_sqrt hs.le]
  exact inv_mul_cancel₀ hs.ne'

lemma based (n m : ℕ) (h : m ∉ pythagorasBounds (MvRatFunc (Fin (n+1)) ℝ)) :
    let K := MvRatFunc (Fin n) ℝ
    ∃ (r : ℕ) (p : Fin r → Polynomial K), (∑ i, p i^2).coeff 0 = 1 ∧
      ¬ IsSumSqOfLength m (∑ i, p i^2) := by
  obtain ⟨r,p,hn,hp⟩ := PfisterGrid.polynomial_witness h
  obtain ⟨a,b,hb,h1⟩ := normalize_point p hn
  obtain ⟨A,B,hA,he⟩ := line_embed a
  let K := MvRatFunc (Fin n) ℝ
  let F := MvRatFunc (Fin (n+1)) ℝ
  let I := algebraMap ℝ K
  let D := Polynomial.C (I b)
  let P := fun i => D*A (p i)
  refine ⟨r,P,?_,?_⟩
  · have hc : ∀ i, Polynomial.eval 0 (P i) = I (b * eval a (p i)) := by
      intro i
      rw [map_mul]
      unfold P D
      rw [Polynomial.eval_mul,Polynomial.eval_C,← Polynomial.coeff_zero_eq_eval_zero,he]
    rw [Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_finsetSum]
    simpa only [Polynomial.eval_pow,hc,map_sum,map_mul,map_pow,map_one] using congrArg I h1
  rintro ⟨u,hu⟩
  have e : ∑ i, P i^2 = D^2* A (∑ i, p i^2) := by
    simp only [P,map_sum,map_pow,mul_pow,mul_sum]
  have H := congrArg B (e.symm.trans hu)
  simp only [map_mul,map_pow,hA,map_sum] at H
  have hD : B D ≠ 0 := by
    let G := B.comp (Polynomial.C : K →+* _)
    exact (map_ne_zero_iff G G.injective).mpr ((map_ne_zero_iff I I.injective).mpr hb)
  apply hp
  exact PfisterGrid.shorten hD (fun i => B (u i))
    (by simpa only [sq,map_sum,map_mul] using H)
end
end PfisterRows

/- # Maximal levels and simultaneous norm identities -/
namespace PfisterRows
open Finset
noncomputable section
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] {n m : ℕ}
open Polynomial GramSamples
/-- Monic witnesses may be sought in a field of one fewer variable.
The proof chooses a real base point with positive norm and then takes
a line with algebraically independent slopes through that point. -/
theorem monic_search (n m : ℕ) (h : m ∉ pythagorasBounds (MvRatFunc (Fin (n+1)) ℝ)) :
    let K := MvRatFunc (Fin n) ℝ
    ∃ D : ℕ, ∀ d ≥ D, ∃ f : K[X], f.Monic ∧ f.natDegree = 2*d ∧ IsSumSq f ∧
      ¬IsSumSqOfLength m (algebraMap K[X] (FractionRing K[X]) f) := by
  obtain ⟨r,p,hp,hn⟩ := based n m h
  refine ⟨univ.sup (fun i => (p i).natDegree),fun d hd => ?_⟩
  exact mirror (anisotropic_mvRatFunc n) p
    (fun i => (le_sup (f := fun j => (p j).natDegree) (mem_univ i)).trans hd) hp hn

omit [CharZero K] in
lemma one_length (n : ℕ) : IsSumSqOfLength (2^n) (1:K) := by
  have : NeZero (2^n) := ⟨by positivity⟩
  refine ⟨fun i => if i = 0 then 1 else 0,?_⟩
  simp

/-- An equivalence with a residue obstruction containing no rational
function of the last variable and no bound on the number of input squares. -/
theorem residue_problem (n : ℕ) :
    2^(n+1)-1 ∉ pythagorasBounds (MvRatFunc (Fin (n+1)) ℝ) ↔
      let K := MvRatFunc (Fin n) ℝ
      ∃ (d : ℕ) (f : K[X]), 0 < d ∧ IsSumSq f ∧ f.natDegree = 2*d ∧ f.Monic ∧
      ∀ u : Fin (2^n-1) → K[X], (∀ i, (u i).natDegree < d) →
      ∃ p q r : K[X], p.Monic ∧ Irreducible p ∧ q ≠ 0 ∧
        f - ∑ i, (u i)^2 = q^2*(p*r) ∧ ¬p ∣ r ∧
        ∀ v : Fin (2^n) → K[X], (∀ i, (v i).natDegree < p.natDegree) →
          p ∣ ∑ i, (v i)^2 → ∀ i, v i = 0 := by
  constructor
  · intro h
    obtain ⟨D,hD⟩ := monic_search n _ h
    obtain ⟨f,hf,he,hs,hn⟩ := hD (D+1) (Nat.le_succ D)
    exact ⟨D+1,f,Nat.succ_pos _,hs,he,hf,(half_iff (anisotropic_mvRatFunc n)
      (Nat.succ_pos D) f he (by rw [hf.leadingCoeff];exact one_length n)).mp hn⟩
  rintro ⟨d,f,hd,hs,he,hf,h⟩ hm
  obtain ⟨a,ha,hn⟩ := build n ⟨d,f,hd,hs,he,by rw [hf.leadingCoeff];exact one_length n,h⟩
  exact hn (hm a ha)
end
end PfisterRows


/- # Positive diagonal forms in a rational function field -/
namespace PfisterRows
open Finset
noncomputable section
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] {n m : ℕ}
open Polynomial GramSamples
omit [CharZero K] in
lemma degree_diag {I : Type*} [Fintype I] (a : I → K)
    (han : ∀ v : I → K, ∑ i, a i * (v i)^2 = 0 → ∀ i, v i = 0)
    (p : I → K[X]) (j : I) (hj : p j = 1) :
    let D := univ.sup fun i => (p i).natDegree
    (∑ i, C (a i) * (p i)^2) ≠ 0 ∧
      (∑ i, C (a i) * (p i)^2).natDegree = 2 * D := by
  intro D
  have hd (i) : (p i).natDegree ≤ D := Finset.le_sup (f:=fun k => (p k).natDegree) (mem_univ i)
  have hn : (∑ i, C (a i) * (p i)^2).coeff (2*D) ≠ 0 := by
    rw [Polynomial.finsetSum_coeff]
    simp only [coeff_C_mul,coeff_two_mul_sq_of_natDegree_le (hd _)]
    intro h
    have hz := han (fun i => (p i).coeff D) h
    by_cases z : D = 0
    · have := hz j;simp [z,hj] at this
    obtain ⟨i,_,hi⟩ := exists_mem_eq_sup univ ⟨j,mem_univ _⟩ (fun k => (p k).natDegree)
    change D = _ at hi
    have hi' : p i ≠ 0 := by intro h0;apply z;rw [hi,h0,natDegree_zero]
    apply leadingCoeff_ne_zero.mpr hi'
    rw [leadingCoeff,← hi]
    exact hz _
  refine ⟨by intro h;rw [h,coeff_zero] at hn;exact hn rfl,
    le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero hn)⟩
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  exact (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hd i)))
end
end PfisterRows

/- # Odd degree descent for diagonal quadratic forms -/
namespace PfisterRows
open Finset
noncomputable section
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] {n m : ℕ}
open Polynomial
omit [CharZero K] in
lemma small_mod {q : K[X]} (hq : Odd q.natDegree) : (1 : K[X]) % q = 1 := by
  have hn : q ≠ 0 := by intro h;simp [h] at hq
  apply (Polynomial.mod_eq_self_iff hn).mpr
  rw [degree_one,degree_eq_natDegree hn]
  have hn' : q.natDegree ≠ 0 := by intro h;simp [h] at hq
  exact_mod_cast Nat.pos_of_ne_zero hn'
end
end PfisterRows

/- # Odd degree descent for diagonal quadratic forms -/
namespace PfisterRows
open Finset
noncomputable section
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] {n m : ℕ}
open Polynomial

omit [CharZero K] in
/-- No odd degree quotient of a polynomial ring contains an isotropic
vector with a coordinate equal to one for an anisotropic diagonal form. -/
theorem odd_barrier {I : Type*} [Fintype I] (a : I → K)
    (han : ∀ v : I → K, ∑ i, a i * (v i)^2 = 0 → ∀ i, v i = 0)
    (q : K[X]) (hq : Odd q.natDegree)
    (p : I → K[X]) (j : I) (hj : p j = 1) :
    ¬ q ∣ ∑ i, C (a i)*(p i)^2 := by
  intro h
  have h0 : q.natDegree ≠ 0 := by intro e;simp [e] at hq
  let u := fun i => p i % q
  have hu : u j = 1 := by unfold u;rw [hj,small_mod hq]
  have hd : univ.sup (fun i => (u i).natDegree) < q.natDegree := by
    obtain ⟨i,_,hi⟩ := exists_mem_eq_sup univ ⟨j,mem_univ _⟩ (fun k => (u k).natDegree)
    rw [hi]
    exact natDegree_mod_lt _ h0
  obtain ⟨r,hr⟩ := mod_diag a p q h
  change (∑ i, C (a i)*(u i)^2) = q*r at hr
  obtain ⟨hn,he⟩ := degree_diag a han u j hu
  rw [hr] at hn he
  rw [natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at he
  have hl : r.natDegree < q.natDegree := by omega
  have ho : Odd r.natDegree := by
    obtain ⟨k,hk⟩ := hq
    exact ⟨univ.sup (fun i => (u i).natDegree) - k - 1, by omega⟩
  exact odd_barrier a han r ho u j hu (dvd_of_mul_left_eq _ hr.symm)
termination_by q.natDegree
end
end PfisterRows

/- # Maximal levels and simultaneous norm identities -/
namespace PfisterRows
open Finset
noncomputable section
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] {n m : ℕ}
open Polynomial
omit [CharZero K] in
lemma isotropic_at {p : K[X]} :
    residue m p ↔ ∃ x : Fin m → AdjoinRoot p, (∑ i, x i ^ 2) = 0 ∧ ∃ i, x i ≠ 0 := by
  constructor
  · rintro ⟨v,hv,i,hi⟩
    refine ⟨fun j => AdjoinRoot.mk p (v j),?_,i,mt AdjoinRoot.mk_eq_zero.mp hi⟩
    simpa only [map_sum,map_pow] using AdjoinRoot.mk_eq_zero.mpr hv
  rintro ⟨x,hx,i,hi⟩
  choose v hv using fun j => AdjoinRoot.mk_surjective (x j)
  refine ⟨v,AdjoinRoot.mk_eq_zero.mp ?_,i,?_⟩
  · simp only [map_sum,map_pow,hv,hx]
  · rw [← AdjoinRoot.mk_eq_zero,hv]
    exact hi

omit [CharZero K] in
lemma lower_level {p : K[X]} (hi : Irreducible p) (h : ¬ residue (m+1) p) :
    ¬ IsSumSqOfLength m (-1 : AdjoinRoot p) := by
  rintro ⟨x,hx⟩
  have : Fact (Irreducible p) := ⟨hi⟩
  apply h
  apply isotropic_at.mpr
  refine ⟨Fin.cons 1 x,?_,0,?_⟩
  · rw [Fin.sum_univ_succ]
    simp [sq,← hx]
  · simp

omit [CharZero K] in
lemma even_residue (han : ∀ {r : ℕ} (v : Fin r → K), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    {p : K[X]} (hi : Irreducible p) (h : residue m p) : Even p.natDegree := by
  classical
  have : Fact (Irreducible p) := ⟨hi⟩
  by_contra hn
  obtain ⟨x,hx,j,hj⟩ := isotropic_at.mp h
  choose v hv using fun i => AdjoinRoot.mk_surjective (x i / x j)
  let w := Function.update v j 1
  have hw (i) : AdjoinRoot.mk p (w i) = x i / x j := by
    by_cases he : i = j
    · simp [w,he,div_self hj]
    · simpa [w,he] using hv i
  apply odd_barrier (fun _ : Fin m => (1:K)) (by simpa using @han m) p
    (Nat.not_even_iff_odd.mp hn) w j (by simp [w])
  apply AdjoinRoot.mk_eq_zero.mp
  simp only [map_one,one_mul,map_sum,map_pow,hw,div_pow,← sum_div,hx,zero_div]
end
end PfisterRows

/- # Maximal levels and simultaneous norm identities -/
namespace PfisterRows
open Finset
noncomputable section
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] {n m : ℕ}
open Polynomial GramSamples
omit [CharZero K] in
lemma exact_residue_level {p : K[X]} (hi : Irreducible p)
    (h : ¬ residue (2^n) p) (h' : residue (2^(n+1)) p) :
    IsSumSqOfLength (2^n) (-1 : AdjoinRoot p) ∧
      ¬ IsSumSqOfLength (2^n-1) (-1 : AdjoinRoot p) := by
  have : Fact (Irreducible p) := ⟨hi⟩
  refine ⟨?_,lower_level hi (by rwa [Nat.sub_add_cancel
    (show 1 ≤ 2^n from Nat.succ_le_of_lt (by positivity))])⟩
  rw [pow_succ,mul_two] at h'
  obtain ⟨x,hx,i,hi'⟩ := isotropic_at.mp h'
  let v := fun j : Fin (2^n) => x (Fin.castAdd (2^n) j)
  let w := fun j : Fin (2^n) => x (Fin.natAdd (2^n) j)
  let b := ∑ j, (w j)^2
  rw [Fin.sum_univ_add] at hx
  change (∑ j, v j^2)+b = 0 at hx
  have hb : b ≠ 0 := by
    intro e
    have hv : ∀ j, v j = 0 := fun j => by
      by_contra ne
      exact h (isotropic_at.mpr ⟨v,by rw [e,add_zero] at hx;exact hx,j,ne⟩)
    have hw : ∀ j, w j = 0 := fun j => by
      by_contra ne
      exact h (isotropic_at.mpr ⟨w,e,j,ne⟩)
    apply hi'
    exact Fin.addCases (motive := fun j => x j = 0) hv hw i
  have hs : IsSumSqOfLength (2^n) b := ⟨w,by simp only [b,sq]⟩
  apply (cancel_length hb hs).mp
  refine ⟨v,?_⟩
  simpa only [neg_one_mul,sq] using (eq_neg_of_add_eq_zero_left hx).symm
end
end PfisterRows

/- # Maximal levels and simultaneous norm identities -/
namespace PfisterRows
open Finset
noncomputable section
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] {n m : ℕ}
open Polynomial GramSamples
/-- For a remainder that is itself a sum of squares, the obstruction
is an even-degree prime with residue field of exact level 2^n. -/
theorem half_level (han : ∀ {r : ℕ} (v : Fin r → K), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    (hub : 2^(n+1) ∈ pythagorasBounds (FractionRing K[X]))
    (f : K[X]) (hl : IsSumSqOfLength (2^n) f.leadingCoeff) (hf : IsSumSq f) :
    ¬IsSumSqOfLength (2^n) f ↔
    ∃ p q r : K[X], p.Monic ∧ Irreducible p ∧ q ≠ 0 ∧ f = q^2*(p*r) ∧ ¬p ∣ r ∧
      Even p.natDegree ∧ IsSumSqOfLength (2^n) (-1 : AdjoinRoot p) ∧
      ¬IsSumSqOfLength (2^n-1) (-1 : AdjoinRoot p) := by
  constructor
  · intro h
    have hx : ¬finite_places (2^n) f := fun e => h (norm_of_local han f hl e)
    unfold finite_places at hx
    push Not at hx
    obtain ⟨p,q,r,hm,hi,hq,e,hr,hp⟩ := hx
    obtain ⟨v,hv⟩ := cassels_descent han (hub _ (sos_push (algebraMap K[X] (FractionRing K[X])) hf))
    have h' : IsSumSqOfLength (2^(n+1)) f := ⟨v,by simpa only [sq] using hv⟩
    have hres := local_of_norm han h' p q r hm hi hq e hr
    exact ⟨p,q,r,hm,hi,hq,e,hr,even_residue han hi hres,exact_residue_level hi hp hres⟩
  rintro ⟨p,q,r,hm,hi,hq,e,hr,_,_,hne⟩ h
  have : Fact (Irreducible p) := ⟨hi⟩
  have hh := local_of_norm han h p q r hm hi hq e hr
  obtain ⟨v,hv,j,hj⟩ := isotropic_at.mp hh
  apply hne
  have hs : 2^n = 2^n-1+1 := (Nat.sub_add_cancel
    (show 1 ≤ 2^n from Nat.succ_le_of_lt (by positivity))).symm
  let g : Fin (2^n-1+1) ≃ Fin (2^n) :=
    (finCongr hs.symm).trans (Equiv.swap (Fin.cast hs.symm 0) j)
  have hg : g 0 = j := Equiv.swap_apply_left (Fin.cast hs.symm 0) j
  have H := (Equiv.sum_comp g (fun i => v i^2)).trans hv
  rw [Fin.sum_univ_succ,hg] at H
  refine ⟨fun i => v (g i.succ)/v j,?_⟩
  simp only [← sq,div_pow,← Finset.sum_div]
  rw [eq_div_iff (pow_ne_zero 2 hj),neg_one_mul]
  exact (eq_neg_of_add_eq_zero_right H).symm
end
end PfisterRows

/- # Maximal levels and simultaneous norm identities -/
namespace PfisterRows
open Finset
noncomputable section
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] {n m : ℕ}
open Polynomial GramSamples
/-- Over a base with the Pfister upper bound in one more variable,
testing length 2s−1 amounts to detecting fields of level exactly s.
Only remainders which are sums of squares need to be considered. -/
theorem recursive_test (han : ∀ {r : ℕ} (v : Fin r → K), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    (hub : 2^(n+1) ∈ pythagorasBounds (FractionRing K[X]))
    {d : ℕ} (hd : 0 < d) (f : K[X]) (he : f.natDegree = 2*d)
    (hm : f.Monic) :
    ¬IsSumSqOfLength (2^(n+1)-1) (algebraMap K[X] (FractionRing K[X]) f) ↔
    ∀ u : Fin (2^n-1) → K[X], (∀ i, (u i).natDegree < d) →
      let g := f - ∑ i, u i^2
      IsSumSq g →
      ∃ p q r : K[X], p.Monic ∧ Irreducible p ∧ q ≠ 0 ∧ g = q^2*(p*r) ∧ ¬p ∣ r ∧
        Even p.natDegree ∧ IsSumSqOfLength (2^n) (-1 : AdjoinRoot p) ∧
        ¬IsSumSqOfLength (2^n-1) (-1 : AdjoinRoot p) := by
  have hl : IsSumSqOfLength (2^n) f.leadingCoeff := by rw [hm.leadingCoeff];exact one_length n
  have htop (u : Fin (2^n-1) → K[X]) (hu : ∀ i, (u i).natDegree < d) :
      IsSumSqOfLength (2^n) (f - ∑ i, u i^2).leadingCoeff := by
    have hh : (∑ i, u i^2).natDegree ≤ 2*(d-1) := by
      apply natDegree_sum_le_of_forall_le
      intro i _
      exact natDegree_pow_le.trans (Nat.mul_le_mul_left _ (Nat.le_sub_one_of_lt (hu i)))
    rwa [leadingCoeff_sub_of_degree_lt (degree_lt_degree (by omega))]
  constructor
  · intro h u hu g hg
    apply (half_level han hub g (htop u hu) hg).mp
    intro hn
    exact (bad_factor.mpr ((half_iff han hd f he hl).mp h u hu)) (local_of_norm han hn)
  intro h hs
  have hv : 0 < 2^n := by positivity
  rw [show 2^(n+1)-1 = 2^n-1+2^n by rw [pow_succ];omega] at hs
  obtain ⟨u,hu,hg⟩ := split_short han hd f he hl hs
  exact (half_level han hub _ (htop u hu) hg.isSumSq).mpr (h u hu hg.isSumSq) hg
end
end PfisterRows

/- # Maximal levels and simultaneous norm identities -/
namespace PfisterRows
open Finset
noncomputable section
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] {n m : ℕ}
open Polynomial GramSamples
theorem lower_level_test (n : ℕ)
    (hub : 2^(n+1) ∈ pythagorasBounds (MvRatFunc (Fin (n+1)) ℝ)) :
    2^(n+1)-1 ∉ pythagorasBounds (MvRatFunc (Fin (n+1)) ℝ) ↔
      let K := MvRatFunc (Fin n) ℝ
      ∃ (d : ℕ) (f : K[X]), 0 < d ∧ IsSumSq f ∧ f.natDegree = 2*d ∧ f.Monic ∧
      ∀ u : Fin (2^n-1) → K[X], (∀ i, (u i).natDegree < d) →
        let g := f - ∑ i, u i^2
        IsSumSq g →
        ∃ p q r : K[X], p.Monic ∧ Irreducible p ∧ q ≠ 0 ∧ g = q^2*(p*r) ∧ ¬p ∣ r ∧
          Even p.natDegree ∧ IsSumSqOfLength (2^n) (-1 : AdjoinRoot p) ∧
          ¬IsSumSqOfLength (2^n-1) (-1 : AdjoinRoot p) := by
  obtain ⟨e⟩ := split_field n
  have hu := change_fields e hub
  constructor
  · intro h
    obtain ⟨D,hD⟩ := monic_search n _ h
    obtain ⟨f,hf,he,hs,hn⟩ := hD (D+1) (Nat.le_succ D)
    exact ⟨D+1,f,Nat.succ_pos _,hs,he,hf,(recursive_test (anisotropic_mvRatFunc n)
      hu (Nat.succ_pos D) f he hf).mp hn⟩
  rintro ⟨d,f,hd,hs,he,hf,h⟩ hm
  have hn := (recursive_test (anisotropic_mvRatFunc n) hu hd f he hf).mpr h
  exact hn ((change_fields e hm) _ (sos_push _ hs))
end
end PfisterRows

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58afff8e7c1a4b34aecef17aefbbfba5ddf060a5/proofs/PfisterPythagorasNumber.pfister_problem.variants.eq_two_pow.R1.H1.lean (via LTS Wiki)
/-
# Pfister's Theorem on Sums of `2 ^ n` Squares in `ℝ(X_1, ..., X_n)`

Direct, self-contained proof of `OMA.R_PfisterPythagorasNumber_pfister_problem_variants_eq_two_pow_R1.H1`:
for every `n : ℕ`, every sum of squares in `MvRatFunc (Fin n) ℝ` is a sum of `2 ^ n` squares.

Following Pfister (1967, *Invent. Math.* 4, 229-237; 1971, *Actes ICM Nice 1970*, Tome 1,
pp. 297-300, Theorem 2 & Corollary 1):
1. Diagonal nondegenerate quadratic forms over a characteristic-zero field `K`: isotropy implies
   universality (Prop. 1), binary identity `⟨a, b⟩ ≅ ⟨a + b, a b (a + b)⟩` (Prop. 2),
   multiplicativity of `n`-fold Pfister forms `φ = ⟨1, a_1⟩ ⊗ ... ⊗ ⟨1, a_n⟩` (Prop. 3), and
   the pure subform representation lemma (`b_1 ∈ D(φ') → φ ≅ ⟨1, b_1⟩ ⊗ χ`).
2. Tsen-Lang `C_n` theorem for `MvRatFunc (Fin n) ℂ`:
   - Base `n = 0` (`C_0` for `ℂ`) via Hilbert's Nullstellensatz and Krull's height theorem.
   - Inductive step `C_n(K) → C_{n+1}(RatFunc K)` via polynomial substitution and degree counting,
     transferred along `MvRatFunc (Fin (n + 1)) ℂ ≃+* RatFunc (MvRatFunc (Fin n) ℂ)`.
3. Pfister's Theorem 2: over any formally real characteristic-zero field `K` whose complexification
   `L = K(i)` makes every `(2 ^ n + 1)`-dimensional diagonal quadratic form isotropic, every
   `n`-fold Pfister form represents every nonzero sum of `k` squares (induction on `k`).
4. Specialization to `K = MvRatFunc (Fin n) ℝ`, `L = MvRatFunc (Fin n) ℂ`, and
   `φ = ⟨1, 1⟩^{⊗ n}`.
-/

-- Step PfisterPythagorasNumber.pfister_problem.variants.eq_two_pow.R1.H1: hypothesis H1 of reduction PfisterPythagorasNumber.pfister_problem.variants.eq_two_pow.R1
-- Credit: @OjusSinghal

namespace PfisterUpperBound

open Finset MvPolynomial Polynomial
open scoped BigOperators Classical

/- ## Section 1: Diagonal Quadratic Forms and Pfister's Preliminaries -/

section QuadForms

variable {K : Type*} [Field K] [CharZero K]

/-- Evaluation of a diagonal quadratic form `∑ i, d i * (v i) ^ 2`. -/
def q6 {α : Type*} [Fintype α] (d : α → K) (v : α → K) : K :=
  ∑ i, d i * v i ^ 2

/-- Associated symmetric bilinear form `∑ i, d i * u i * v i`. -/
def q14 {α : Type*} [Fintype α] (d : α → K) (u v : α → K) : K :=
  ∑ i, d i * u i * v i

/-- Nondegeneracy of a diagonal form. -/
def Nondeg {α : Type*} (d : α → K) : Prop :=
  ∀ i, d i ≠ 0

/-- Representation of a scalar `c` by a diagonal form `d`. -/
def Represents {α : Type*} [Fintype α] (d : α → K) (c : K) : Prop :=
  ∃ v : α → K, q6 d v = c

/-- Isotropy of a diagonal form `d`. -/
def q19 {α : Type*} [Fintype α] (d : α → K) : Prop :=
  ∃ v : α → K, v ≠ 0 ∧ q6 d v = 0

/-- Equivalence (isometry) of diagonal quadratic forms via a `K`-linear equivalence. -/
def q7 {α β : Type*} [Fintype α] [Fintype β] (d₁ : α → K) (d₂ : β → K) : Prop :=
  ∃ e : (α → K) ≃ₗ[K] (β → K), ∀ v, q6 d₂ (e v) = q6 d₁ v

private lemma evalDiag_add_smul {α : Type*} [Fintype α] (d u v : α → K) (t : K) :
    q6 d (u + t • v) = q6 d u + 2 * t * q14 d u v + t ^ 2 * q6 d v := by
  simp only [q6, q14, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma evalDiag_smul {α : Type*} [Fintype α] (d v : α → K) (t : K) :
    q6 d (t • v) = t ^ 2 * q6 d v := by
  simp only [q6, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma q12 {α : Type*} [Fintype α] (c : K) (d v : α → K) :
    q6 (c • d) v = c * q6 d v := by
  simp only [q6, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma q13 {α β : Type*} [Fintype α] [Fintype β]
    (d₁ : α → K) (d₂ : β → K) (v : α ⊕ β → K) :
    q6 (Sum.elim d₁ d₂) v =
      q6 d₁ (fun a => v (Sum.inl a)) + q6 d₂ (fun b => v (Sum.inr b)) := by
  simp [q6, Fintype.sum_sum_type]

private lemma q7.refl {α : Type*} [Fintype α] (d : α → K) : q7 d d :=
  ⟨LinearEquiv.refl K _, fun _ => rfl⟩

private lemma q7.symm {α β : Type*} [Fintype α] [Fintype β] {d₁ : α → K} {d₂ : β → K}
    (h : q7 d₁ d₂) : q7 d₂ d₁ := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun v => ?_⟩
  have := he (e.symm v)
  simpa using this.symm

private lemma q7.trans {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {d₁ : α → K} {d₂ : β → K} {d₃ : γ → K}
    (h₁ : q7 d₁ d₂) (h₂ : q7 d₂ d₃) : q7 d₁ d₃ := by
  obtain ⟨e₁, he₁⟩ := h₁
  obtain ⟨e₂, he₂⟩ := h₂
  exact ⟨e₁.trans e₂, fun v => by simp [he₂, he₁]⟩

private lemma q7.represents_iff {α β : Type*} [Fintype α] [Fintype β]
    {d₁ : α → K} {d₂ : β → K} (h : q7 d₁ d₂) {c : K} :
    Represents d₁ c ↔ Represents d₂ c := by
  obtain ⟨e, he⟩ := h
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨e v, by rw [he, hv]⟩
  · rintro ⟨w, hw⟩
    refine ⟨e.symm w, ?_⟩
    have := he (e.symm w)
    simpa [hw] using this.symm

private lemma q7.isotropic_iff {α β : Type*} [Fintype α] [Fintype β]
    {d₁ : α → K} {d₂ : β → K} (h : q7 d₁ d₂) :
    q19 d₁ ↔ q19 d₂ := by
  obtain ⟨e, he⟩ := h
  constructor
  · rintro ⟨v, hv0, hv⟩
    refine ⟨e v, fun h0 => hv0 (e.injective (by simpa using h0)), by rw [he, hv]⟩
  · rintro ⟨w, hw0, hw⟩
    refine ⟨e.symm w, fun h0 => hw0 (e.symm.injective (by simpa using h0)), ?_⟩
    have := he (e.symm w)
    simpa [hw] using this.symm

private lemma q7.reindex {α β : Type*} [Fintype α] [Fintype β]
    (d : β → K) (σ : α ≃ β) : q7 (d ∘ σ) d := by
  refine ⟨LinearEquiv.funCongrLeft K K σ.symm, fun v => ?_⟩
  simp only [q6, LinearEquiv.funCongrLeft_apply, Function.comp_apply]
  exact Fintype.sum_equiv σ.symm _ _ fun b => by simp

private lemma q7.scale {α β : Type*} [Fintype α] [Fintype β]
    {d₁ : α → K} {d₂ : β → K} (c : K) (h : q7 d₁ d₂) :
    q7 (c • d₁) (c • d₂) := by
  obtain ⟨e, he⟩ := h
  exact ⟨e, fun v => by rw [q12, q12, he]⟩

private lemma q7.sum {α₁ β₁ α₂ β₂ : Type*} [Fintype α₁] [Fintype β₁] [Fintype α₂] [Fintype β₂]
    {d₁ : α₁ → K} {d₁' : β₁ → K} {d₂ : α₂ → K} {d₂' : β₂ → K}
    (h₁ : q7 d₁ d₁') (h₂ : q7 d₂ d₂') :
    q7 (Sum.elim d₁ d₂) (Sum.elim d₁' d₂') := by
  obtain ⟨e₁, he₁⟩ := h₁
  obtain ⟨e₂, he₂⟩ := h₂
  let e : (α₁ ⊕ α₂ → K) ≃ₗ[K] (β₁ ⊕ β₂ → K) :=
    (LinearEquiv.sumArrowLequivProdArrow α₁ α₂ K K).trans
      ((LinearEquiv.prodCongr e₁ e₂).trans
        (LinearEquiv.sumArrowLequivProdArrow β₁ β₂ K K).symm)
  refine ⟨e, fun v => ?_⟩
  rw [q13, q13]
  have hL : (fun b => e v (Sum.inl b)) = e₁ (fun a => v (Sum.inl a)) := rfl
  have hR : (fun b => e v (Sum.inr b)) = e₂ (fun a => v (Sum.inr a)) := rfl
  rw [hL, hR, he₁, he₂]

private lemma q7.tensor_right {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    {d₁ : α → K} {d₂ : β → K} (h : q7 d₁ d₂) (g : γ → K) :
    q7 (fun p : α × γ => d₁ p.1 * g p.2) (fun p : β × γ => d₂ p.1 * g p.2) := by
  obtain ⟨e, he⟩ := h
  let φ : (α × γ → K) ≃ₗ[K] (β × γ → K) :=
    { toFun := fun f p => e (fun a => f (a, p.2)) p.1
      invFun := fun f p => e.symm (fun b => f (b, p.2)) p.1
      map_add' := fun f₁ f₂ => by
        ext ⟨b, c⟩
        change e ((fun a => f₁ (a, c)) + (fun a => f₂ (a, c))) b = _
        simp
      map_smul' := fun r f => by
        ext ⟨b, c⟩
        change e (r • fun a => f (a, c)) b = _
        simp
      left_inv := fun f => by
        ext ⟨a, c⟩
        change e.symm (e (fun a' => f (a', c))) a = f (a, c)
        simp
      right_inv := fun f => by
        ext ⟨b, c⟩
        change e (e.symm (fun b' => f (b', c))) b = f (b, c)
        simp }
  refine ⟨φ, fun v => ?_⟩
  simp only [q6, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hc := he (fun a => v (a, c))
  simp only [q6] at hc
  calc ∑ b : β, d₂ b * g c * (φ v (b, c)) ^ 2
      = g c * ∑ b : β, d₂ b * (e (fun a => v (a, c)) b) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [φ, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
        ring
    _ = g c * ∑ a : α, d₁ a * (v (a, c)) ^ 2 := by rw [hc]
    _ = ∑ a : α, d₁ a * g c * (v (a, c)) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => by ring

/-- Prop. 1a: An isotropic nondegenerate diagonal form is universal. -/
private lemma q20 {α : Type*} [Fintype α] {d : α → K}
    (hnd : Nondeg d) (hiso : q19 d) (c : K) : Represents d c := by
  obtain ⟨v, hv0, hv⟩ := hiso
  have hex : ∃ i : α, v i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv0 (funext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  let w : α → K := fun j => if j = i₀ then (2 * d i₀ * v i₀)⁻¹ else 0
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have hbw : 2 * q14 d w v = 1 := by
    simp only [q14, w]
    rw [Finset.sum_eq_single i₀]
    · simp only [↓reduceIte]
      have hd0 : d i₀ ≠ 0 := hnd i₀
      field_simp [h2, hd0, hi₀]
    · intro j _ hj; simp [hj]
    · intro h; exact (h (Finset.mem_univ i₀)).elim
  refine ⟨w + (c - q6 d w) • v, ?_⟩
  rw [evalDiag_add_smul, hv, mul_zero, add_zero]
  have hcomm : 2 * (c - q6 d w) * q14 d w v = (c - q6 d w) * (2 * q14 d w v) := by
    ring
  rw [hcomm, hbw, mul_one]
  ring

/-- Prop. 1b: If `d` is anisotropic and `d ⊕ ⟨-c⟩` is isotropic, then `d` represents `c`. -/
private lemma represents_of_anisotropic_add {α : Type*} [Fintype α] {d : α → K}
    (haniso : ¬ q19 d) {c : K}
    (hiso : q19 (Sum.elim d (fun _ : Unit => -c))) : Represents d c := by
  obtain ⟨w, hw0, hw⟩ := hiso
  rw [q13] at hw
  simp only [q6, Finset.univ_unique, Finset.sum_singleton] at hw
  let u : α → K := fun a => w (Sum.inl a)
  let t : K := w (Sum.inr ())
  have hwu : q6 d u + -c * t ^ 2 = 0 := hw
  have ht : t ≠ 0 := by
    intro ht0
    apply haniso
    refine ⟨u, ?_, ?_⟩
    · intro hu0
      apply hw0
      ext x
      cases x with
      | inl a => exact congrFun hu0 a
      | inr b => cases b; exact ht0
    · rw [ht0, zero_pow two_ne_zero, mul_zero, add_zero] at hwu
      exact hwu
  refine ⟨t⁻¹ • u, ?_⟩
  rw [evalDiag_smul]
  have heq : q6 d u = c * t ^ 2 := by
    linear_combination hwu
  rw [heq]
  field_simp [ht]

/-- Prop. 2: Binary equivalence `⟨a, b⟩ ≅ ⟨a + b, a * b * (a + b)⟩` when `a + b ≠ 0`. -/
private lemma binary_equiv {a b : K} (hc : a + b ≠ 0) :
    q7 (fun x : Bool => if x then b else a)
      (fun x : Bool => if x then a * b * (a + b) else a + b) := by
  let c := a + b
  let e : (Bool → K) ≃ₗ[K] (Bool → K) :=
    { toFun := fun f x => if x then (f true - f false) / c else (a * f false + b * f true) / c
      invFun := fun g x => if x then g false + a * g true else g false - b * g true
      map_add' := fun f₁ f₂ => by
        ext x; cases x <;> simp <;> ring
      map_smul' := fun r f => by
        ext x; cases x <;> simp <;> ring
      left_inv := fun f => by
        ext x; cases x <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
          (dsimp only [c]; field_simp [hc]; ring)
      right_inv := fun g => by
        ext x; cases x <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
          (dsimp only [c]; field_simp [hc]; ring) }
  refine ⟨e, fun v => ?_⟩
  simp only [q6, Fintype.sum_bool, e, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    ↓reduceIte, Bool.false_eq_true]
  dsimp only [c]
  field_simp [hc]
  ring

/-- The `n`-fold Pfister form `⟨1, a_0⟩ ⊗ ... ⊗ ⟨1, a_{n-1}⟩` indexed by `Fin n → Bool`. -/
def q5 {n : ℕ} (a : Fin n → K) (s : Fin n → Bool) : K :=
  ∏ i : Fin n, if s i then a i else 1

/-- The pure subform `φ'` of an `n`-fold Pfister form (`s ≠ fun _ => false`). -/
def q9 {n : ℕ} (a : Fin n → K) (s : {s : Fin n → Bool // s ≠ fun _ => false}) : K :=
  q5 a s.1

private lemma pfisterForm_nondeg {n : ℕ} {a : Fin n → K} (ha : ∀ i, a i ≠ 0) :
    Nondeg (q5 a) := by
  intro s
  unfold q5
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  cases s i <;> simp [ha i]

private lemma pfisterForm_zero_entry {n : ℕ} (a : Fin n → K) :
    q5 a (fun _ => false) = 1 := by
  simp [q5]

/-- Splitting `Fin (n + 1) → Bool` by the `0`-th coordinate. -/
private def splitFinBool (n : ℕ) : (Fin n → Bool) ⊕ (Fin n → Bool) ≃ (Fin (n + 1) → Bool) where
  toFun := Sum.elim (fun s => Fin.cons false s) (fun s => Fin.cons true s)
  invFun := fun s => if s 0 then Sum.inr (Fin.tail s) else Sum.inl (Fin.tail s)
  left_inv := fun x => by cases x <;> simp [Fin.tail_cons]
  right_inv := fun s => by
    cases h : s 0 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Sum.elim_inl]
      ext i; refine Fin.cases ?_ ?_ i <;> simp [h, Fin.tail]
    | true =>
      simp only [↓reduceIte, Sum.elim_inr]
      ext i; refine Fin.cases ?_ ?_ i <;> simp [h, Fin.tail]

private lemma q10 {n : ℕ} (a₀ : K) (a : Fin n → K) :
    q7 (Sum.elim (q5 a) (a₀ • q5 a)) (q5 (Fin.cons a₀ a)) := by
  have hcomp : q5 (Fin.cons a₀ a) ∘ splitFinBool n =
      Sum.elim (q5 a) (a₀ • q5 a) := by
    ext x
    cases x with
    | inl s =>
      simp [splitFinBool, q5, Fin.prod_univ_succ]
    | inr s =>
      simp [splitFinBool, q5, Fin.prod_univ_succ]
  rw [← hcomp]
  exact q7.reindex (q5 (Fin.cons a₀ a)) (splitFinBool n)

/-- Splitting `pfisterForm a ≅ ⟨1⟩ ⊕ pfisterPure a`. -/
private lemma pfisterForm_split_pure {n : ℕ} (a : Fin n → K) :
    q7 (Sum.elim (fun _ : Unit => (1 : K)) (q9 a)) (q5 a) := by
  let σ : Unit ⊕ {s : Fin n → Bool // s ≠ fun _ => false} ≃ (Fin n → Bool) :=
    { toFun := Sum.elim (fun _ => fun _ => false) Subtype.val
      invFun := fun s => if h : s = fun _ => false then Sum.inl () else Sum.inr ⟨s, h⟩
      left_inv := fun x => by
        cases x with
        | inl u => cases u; simp
        | inr s => simp [s.2]
      right_inv := fun s => by
        by_cases h : s = fun _ => false
        · simp [h]
        · simp [h] }
  have hcomp : q5 a ∘ σ = Sum.elim (fun _ : Unit => (1 : K)) (q9 a) := by
    ext x
    cases x with
    | inl u => simp [σ, pfisterForm_zero_entry]
    | inr s => rfl
  rw [← hcomp]
  exact q7.reindex (q5 a) σ

private lemma pfisterForm_swap_first_two {n : ℕ} (a₀ a₁ : K) (a : Fin n → K) :
    q7 (q5 (Fin.cons a₀ (Fin.cons a₁ a)))
      (q5 (Fin.cons a₁ (Fin.cons a₀ a))) := by
  let swap01 : Fin (n + 2) ≃ Fin (n + 2) := Equiv.swap 0 1
  let σ : (Fin (n + 2) → Bool) ≃ (Fin (n + 2) → Bool) := Equiv.arrowCongr swap01 (Equiv.refl Bool)
  have hcomp : q5 (Fin.cons a₁ (Fin.cons a₀ a)) ∘ σ =
      q5 (Fin.cons a₀ (Fin.cons a₁ a)) := by
    ext s
    simp only [Function.comp_apply, q5, σ, Equiv.arrowCongr_apply, Equiv.refl_apply,
      Equiv.symm_swap]
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have htail : ∀ i : Fin n, Equiv.swap (0 : Fin (n + 2)) 1 i.succ.succ = i.succ.succ := fun i => by
      apply Equiv.swap_apply_of_ne_of_ne
      · exact Fin.succ_ne_zero _
      · intro h
        have hv := congrArg Fin.val h
        simp at hv
    simp only [swap01, Equiv.symm_swap, Fin.succ_zero_eq_one, Equiv.swap_apply_left,
      Equiv.swap_apply_right, htail]
    rcases Bool.eq_false_or_eq_true (s 0) with h0 | h0 <;>
      rcases Bool.eq_false_or_eq_true (s 1) with h1 | h1 <;>
      simp [h0, h1] <;> ring
  rw [← hcomp]
  exact q7.reindex _ σ

private lemma q18 {n : ℕ} (a : Fin n → K) :
    Represents (q5 a) 1 := by
  refine ⟨fun s => if s = fun _ => false then 1 else 0, ?_⟩
  simp only [q6]
  rw [Finset.sum_eq_single (fun _ : Fin n => false)]
  · simp [pfisterForm_zero_entry]
  · intro s _ hs; simp [hs]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Prop. 3 (Pfister): Every `n`-fold Pfister form is multiplicative. -/
private lemma q8 :
    ∀ {n : ℕ} {a : Fin n → K} (_ha : ∀ i, a i ≠ 0) {c : K} (_hc : c ≠ 0),
      Represents (q5 a) c → q7 (c • q5 a) (q5 a)
  | 0, a, _, c, hc, ⟨v, hv⟩ => by
    have hcard : ∀ s : Fin 0 → Bool, s = Fin.elim0 := fun s => funext fun i => i.elim0
    have hv0 : (v Fin.elim0) ^ 2 = c := by
      rw [← hv]
      simp only [q6]
      rw [Finset.sum_eq_single Fin.elim0]
      · simp [q5]
      · intro s _ hs; exact (hs (hcard s)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hne : v Fin.elim0 ≠ 0 := by
      intro h0; rw [h0, zero_pow two_ne_zero] at hv0; exact hc hv0.symm
    let e : ((Fin 0 → Bool) → K) ≃ₗ[K] ((Fin 0 → Bool) → K) :=
      LinearEquiv.smulOfNeZero K _ (v Fin.elim0) hne
    refine ⟨e, fun w => ?_⟩
    simp only [q6, q12, e, LinearEquiv.smulOfNeZero_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single Fin.elim0, Finset.sum_eq_single Fin.elim0]
    · simp only [q5, Finset.univ_eq_empty, Finset.prod_empty, one_mul, ← hv0]
      ring
    · intro s _ hs; exact (hs (hcard s)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
    · intro s _ hs; exact (hs (hcard s)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  | n + 1, a, ha, c, hc, hrep => by
    let a₀ := a 0
    let a' : Fin n → K := Fin.tail a
    have ha₀ : a₀ ≠ 0 := ha 0
    have ha' : ∀ i, a' i ≠ 0 := fun i => ha i.succ
    have haeq : Fin.cons a₀ a' = a := Fin.cons_self_tail a
    have hsplit : q7 (Sum.elim (q5 a') (a₀ • q5 a')) (q5 a) := by
      rw [← haeq]; exact q10 a₀ a'
    have hrep' : Represents (Sum.elim (q5 a') (a₀ • q5 a')) c :=
      hsplit.represents_iff.mpr hrep
    obtain ⟨w, hw⟩ := hrep'
    rw [q13, q12] at hw
    let x := q6 (q5 a') (fun s => w (Sum.inl s))
    let y := q6 (q5 a') (fun s => w (Sum.inr s))
    have hxy : x + a₀ * y = c := hw
    have hxrep : Represents (q5 a') x := ⟨_, rfl⟩
    have hyrep : Represents (q5 a') y := ⟨_, rfl⟩
    by_cases hx0 : x = 0
    · have hy0 : y ≠ 0 := by
        intro hy; rw [hx0, hy, mul_zero, add_zero] at hxy; exact hc hxy.symm
      have hcy : c = a₀ * y := by rw [hx0, zero_add] at hxy; exact hxy.symm
      have hyq : q7 (y • q5 a') (q5 a') :=
        q8 ha' hy0 hyrep
      have hsq : q7 ((a₀ * a₀) • q5 a') (q5 a') := by
        refine ⟨LinearEquiv.smulOfNeZero K _ a₀ ha₀, fun v => ?_⟩
        rw [q12, LinearEquiv.smulOfNeZero_apply, evalDiag_smul]
        ring
      have h1 : q7 (Sum.elim (c • q5 a') (c • (a₀ • q5 a')))
          (Sum.elim (a₀ • q5 a') (q5 a')) := by
        refine q7.sum ?_ ?_
        · have heq : c • q5 a' = a₀ • (y • q5 a') := by
            ext s; simp [hcy, mul_assoc]
          rw [heq]; exact hyq.scale a₀
        · have heq : c • (a₀ • q5 a') = (a₀ * a₀) • (y • q5 a') := by
            ext s; simp [hcy]; ring
          rw [heq]; exact (hyq.scale (a₀ * a₀)).trans hsq
      have hswap : q7 (Sum.elim (a₀ • q5 a') (q5 a'))
          (Sum.elim (q5 a') (a₀ • q5 a')) := by
        have hcomp : Sum.elim (q5 a') (a₀ • q5 a') ∘ Equiv.sumComm _ _ =
            Sum.elim (a₀ • q5 a') (q5 a') := by
          ext s; cases s <;> rfl
        rw [← hcomp]; exact q7.reindex _ (Equiv.sumComm _ _)
      have hsumc : c • Sum.elim (q5 a') (a₀ • q5 a') =
          Sum.elim (c • q5 a') (c • (a₀ • q5 a')) := by
        ext s; cases s <;> simp
      exact (hsplit.symm.scale c).trans (by rw [hsumc]; exact h1.trans (hswap.trans hsplit))
    · by_cases hy0 : y = 0
      · have hcx : c = x := by rw [hy0, mul_zero, add_zero] at hxy; exact hxy.symm
        have hxq : q7 (x • q5 a') (q5 a') :=
          q8 ha' hx0 hxrep
        have hsumc : c • Sum.elim (q5 a') (a₀ • q5 a') =
            Sum.elim (c • q5 a') (a₀ • (c • q5 a')) := by
          ext s; cases s <;> simp [mul_left_comm]
        exact (hsplit.symm.scale c).trans (by
          rw [hsumc, hcx]
          exact (q7.sum hxq (hxq.scale a₀)).trans hsplit)
      · -- Both `x ≠ 0` and `y ≠ 0`: Pfister's Prop. 3 using Prop. 2!
        have hxq : q7 (x • q5 a') (q5 a') :=
          q8 ha' hx0 hxrep
        have hyq : q7 (y • q5 a') (q5 a') :=
          q8 ha' hy0 hyrep
        have hbin : q7 (fun b : Bool => if b then a₀ * y else x)
            (fun b : Bool => if b then x * (a₀ * y) * c else c) := by
          simpa [hxy] using binary_equiv (a := x) (b := a₀ * y) (by rwa [hxy])
        have hten := hbin.tensor_right (q5 a')
        -- Equivalence between `Bool × (Fin n → Bool)` and `(Fin n → Bool) ⊕ (Fin n → Bool)`
        let σ : (Fin n → Bool) ⊕ (Fin n → Bool) ≃ Bool × (Fin n → Bool) :=
          { toFun := Sum.elim (fun s => (false, s)) (fun s => (true, s))
            invFun := fun p => if p.1 then Sum.inr p.2 else Sum.inl p.2
            left_inv := fun s => by cases s <;> simp
            right_inv := fun p => by cases p with | mk b s => cases b <;> simp }
        have hL : (fun p : Bool × (Fin n → Bool) => (if p.1 then a₀ * y else x) * q5 a' p.2) ∘ σ =
            Sum.elim (x • q5 a') ((a₀ * y) • q5 a') := by
          ext s; cases s <;> simp [σ]
        have hR : (fun p : Bool × (Fin n → Bool) => (if p.1 then x * (a₀ * y) * c else c) * q5 a' p.2) ∘ σ =
            Sum.elim (c • q5 a') ((x * (a₀ * y) * c) • q5 a') := by
          ext s; cases s <;> simp [σ]
        have hmid : q7 (Sum.elim (x • q5 a') ((a₀ * y) • q5 a'))
            (Sum.elim (c • q5 a') ((x * (a₀ * y) * c) • q5 a')) := by
          have h1 := q7.reindex (fun p : Bool × (Fin n → Bool) =>
            (if p.1 then a₀ * y else x) * q5 a' p.2) σ
          have h2 := q7.reindex (fun p : Bool × (Fin n → Bool) =>
            (if p.1 then x * (a₀ * y) * c else c) * q5 a' p.2) σ
          rw [hL] at h1; rw [hR] at h2
          exact h1.trans (hten.trans h2.symm)
        have hxy_cancel : q7 ((x * (a₀ * y) * c) • q5 a')
            ((c * a₀) • q5 a') := by
          have heq1 : (x * (a₀ * y) * c) • q5 a' =
              (c * a₀) • (x • (y • q5 a')) := by
            ext s; simp only [Pi.smul_apply, smul_eq_mul]; ring
          rw [heq1]
          exact ((hyq.scale x).trans hxq).scale (c * a₀)
        have hleft : q7 (Sum.elim (q5 a') (a₀ • q5 a'))
            (Sum.elim (x • q5 a') ((a₀ * y) • q5 a')) := by
          refine q7.sum hxq.symm ?_
          have heq : (a₀ * y) • q5 a' = a₀ • (y • q5 a') := by
            ext s; simp [mul_assoc]
          rw [heq]; exact hyq.symm.scale a₀
        have hright : q7 (Sum.elim (c • q5 a') ((x * (a₀ * y) * c) • q5 a'))
            (c • Sum.elim (q5 a') (a₀ • q5 a')) := by
          have heq : c • Sum.elim (q5 a') (a₀ • q5 a') =
              Sum.elim (c • q5 a') ((c * a₀) • q5 a') := by
            ext s; cases s <;> simp [mul_assoc]
          rw [heq]
          exact q7.sum (q7.refl _) hxy_cancel
        exact (hsplit.symm.trans (hleft.trans (hmid.trans (hright.trans (hsplit.scale c))))).symm

/-- Pfister's pure-subform lemma: if `b₁ ≠ 0` is represented by the pure subform `φ'` of an
`(n + 1)`-fold Pfister form `φ`, then `φ ≅ ⟨1, b₁⟩ ⊗ χ` for an `n`-fold Pfister form `χ`. -/
private lemma pfister_pure_subform :
    ∀ {n : ℕ} {a : Fin (n + 1) → K} (_ha : ∀ i, a i ≠ 0) {b₁ : K} (_hb₁ : b₁ ≠ 0),
      Represents (q9 a) b₁ →
      ∃ b : Fin n → K, (∀ i, b i ≠ 0) ∧ q7 (q5 a) (q5 (Fin.cons b₁ b))
  | 0, a, ha, b₁, hb₁, ⟨v, hv⟩ => by
    let s₁ : Fin 1 → Bool := fun _ => true
    have hs₁ : s₁ ≠ fun _ => false := by
      intro h; exact Bool.noConfusion (congrFun h 0)
    have huniq : ∀ s : {s : Fin 1 → Bool // s ≠ fun _ => false}, s = ⟨s₁, hs₁⟩ := by
      rintro ⟨s, hs⟩
      ext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      cases h0 : s 0 with
      | true => exact h0
      | false =>
        exfalso; apply hs; ext j
        have hj : j = 0 := Subsingleton.elim j 0
        subst hj; exact h0
    have hval : a 0 * (v ⟨s₁, hs₁⟩) ^ 2 = b₁ := by
      rw [← hv]
      simp only [q6]
      rw [Finset.sum_eq_single ⟨s₁, hs₁⟩]
      · simp [q9, q5, s₁]
      · intro s _ hs; exact (hs (huniq s)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    let t := v ⟨s₁, hs₁⟩
    have ht : t ≠ 0 := by
      intro h0; rw [show v ⟨s₁, hs₁⟩ = 0 from h0, zero_pow two_ne_zero, mul_zero] at hval
      exact hb₁ hval.symm
    refine ⟨Fin.elim0, fun i => i.elim0, ?_⟩
    let e : ((Fin 1 → Bool) → K) ≃ₗ[K] ((Fin 1 → Bool) → K) :=
      { toFun := fun w s => if s 0 then t⁻¹ * w s else w s
        invFun := fun w s => if s 0 then t * w s else w s
        map_add' := fun w₁ w₂ => by ext s; cases hs : s 0 <;> simp [hs] <;> ring
        map_smul' := fun r w => by ext s; cases hs : s 0 <;> simp [hs] <;> ring
        left_inv := fun w => by ext s; cases hs : s 0 <;> simp [hs, ht]
        right_inv := fun w => by ext s; cases hs : s 0 <;> simp [hs, ht] }
    refine ⟨e, fun w => ?_⟩
    simp only [q6]
    refine Finset.sum_congr rfl fun s _ => ?_
    cases hs : s 0 with
    | false =>
      simp [e, hs, q5]
    | true =>
      simp only [e, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, hs, ↓reduceIte,
        q5, Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
        Fin.cons_zero]
      rw [← hval]
      change a 0 * t ^ 2 * (t⁻¹ * w s) ^ 2 = a 0 * w s ^ 2
      field_simp [ht]
  | n + 1, a, ha, b₁, hb₁, hrep => by
    let a₀ := a 0
    let a' : Fin (n + 1) → K := Fin.tail a
    have ha₀ : a₀ ≠ 0 := ha 0
    have ha' : ∀ i, a' i ≠ 0 := fun i => ha i.succ
    have haeq : Fin.cons a₀ a' = a := Fin.cons_self_tail a
    -- Split `pfisterPure a ≅ pfisterPure a' ⊕ (a₀ • pfisterForm a')`
    let σp : {s : Fin (n + 1) → Bool // s ≠ fun _ => false} ⊕ (Fin (n + 1) → Bool) ≃
        {s : Fin (n + 2) → Bool // s ≠ fun _ => false} :=
      { toFun := Sum.elim
          (fun s => ⟨Fin.cons false s.1, fun h => s.2 (by
            ext i; simpa using congrFun h i.succ)⟩)
          (fun s => ⟨Fin.cons true s, fun h => Bool.noConfusion (congrFun h 0)⟩)
        invFun := fun s =>
          if h0 : s.1 0 then Sum.inr (Fin.tail s.1)
          else Sum.inl ⟨Fin.tail s.1, fun ht => s.2 (by
            ext i; refine Fin.cases ?_ ?_ i
            · simp [h0]
            · intro j; exact congrFun ht j)⟩
        left_inv := fun x => by
          cases x with
          | inl s => simp [Fin.tail_cons]
          | inr s => simp [Fin.tail_cons]
        right_inv := fun s => by
          cases h0 : s.1 0 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceDIte, Sum.elim_inl]
            ext i; refine Fin.cases ?_ ?_ i <;> simp [h0, Fin.tail]
          | true =>
            simp only [↓reduceDIte, Sum.elim_inr]
            ext i; refine Fin.cases ?_ ?_ i <;> simp [h0, Fin.tail] }
    have hcomp_p : q9 a ∘ σp = Sum.elim (q9 a') (a₀ • q5 a') := by
      ext x
      cases x with
      | inl s =>
        simp [σp, q9, q5, ← haeq, Fin.prod_univ_succ]
      | inr s =>
        simp [σp, q9, q5, ← haeq, Fin.prod_univ_succ]
    have hpure_eq : q7 (Sum.elim (q9 a') (a₀ • q5 a')) (q9 a) := by
      rw [← hcomp_p]; exact q7.reindex _ σp
    obtain ⟨w, hw⟩ := hpure_eq.represents_iff.mpr hrep
    rw [q13, q12] at hw
    let u := q6 (q9 a') (fun s => w (Sum.inl s))
    let v := q6 (q5 a') (fun s => w (Sum.inr s))
    have huv : u + a₀ * v = b₁ := hw
    have hurep : Represents (q9 a') u := ⟨_, rfl⟩
    have hvrep : Represents (q5 a') v := ⟨_, rfl⟩
    have hsplit : q7 (Sum.elim (q5 a') (a₀ • q5 a')) (q5 a) := by
      rw [← haeq]; exact q10 a₀ a'
    by_cases hu0 : u = 0
    · have hv0 : v ≠ 0 := by
        intro hv; rw [hu0, hv, mul_zero, add_zero] at huv; exact hb₁ huv.symm
      have hb1eq : b₁ = a₀ * v := by rw [hu0, zero_add] at huv; exact huv.symm
      have hvq : q7 (v • q5 a') (q5 a') :=
        q8 ha' hv0 hvrep
      refine ⟨a', ha', ?_⟩
      have hscale : q7 (a₀ • q5 a') (b₁ • q5 a') := by
        have heq : b₁ • q5 a' = a₀ • (v • q5 a') := by
          ext s; simp [hb1eq, mul_assoc]
        rw [heq]; exact hvq.symm.scale a₀
      exact hsplit.symm.trans ((q7.sum (q7.refl _) hscale).trans
        (q10 b₁ a'))
    · by_cases hv0 : v = 0
      · have hub : u = b₁ := by rw [hv0, mul_zero, add_zero] at huv; exact huv
        obtain ⟨c, hc, hcq⟩ := pfister_pure_subform ha' hb₁ (hub ▸ hurep)
        refine ⟨Fin.cons a₀ c, Fin.forall_fin_succ.mpr ⟨ha₀, hc⟩, ?_⟩
        exact hsplit.symm.trans ((q7.sum hcq (hcq.scale a₀)).trans
          ((q10 a₀ (Fin.cons b₁ c)).trans
            (pfisterForm_swap_first_two a₀ b₁ c)))
      · -- Both `u ≠ 0` and `v ≠ 0`
        obtain ⟨c, hc, hcq⟩ := pfister_pure_subform ha' hu0 hurep
        have hvq : q7 (v • q5 a') (q5 a') :=
          q8 ha' hv0 hvrep
        let d := a₀ * v
        have hd : d ≠ 0 := mul_ne_zero ha₀ hv0
        have hud : u * d ≠ 0 := mul_ne_zero hu0 hd
        refine ⟨Fin.cons (u * d) c, Fin.forall_fin_succ.mpr ⟨hud, hc⟩, ?_⟩
        -- `pfisterForm a ≅ pfisterForm (Fin.cons u c) ⊕ d • pfisterForm (Fin.cons u c)`
        have hstep1 : q7 (q5 a)
            (Sum.elim (q5 (Fin.cons u c)) (d • q5 (Fin.cons u c))) := by
          have hd_eq : q7 (a₀ • q5 a') (d • q5 (Fin.cons u c)) := by
            have heq : d • q5 a' = a₀ • (v • q5 a') := by
              ext s; simp [d, mul_assoc]
            exact ((hvq.symm.scale a₀).trans (by rw [← heq]; exact hcq.scale d))
          exact hsplit.symm.trans (q7.sum hcq hd_eq)
        -- Express both sides as `4`-fold tensor over `pfisterForm c`
        let f₁ : Fin 4 → K := ![1, u, d, u * d]
        let f₂ : Fin 4 → K := ![1, b₁, u * d, b₁ * (u * d)]
        have hf12 : q7 f₁ f₂ := by
          -- Swap middle two entries `u, d` via `binary_equiv` into `b₁, u * d * b₁`
          have hbin : q7 (fun x : Bool => if x then d else u)
              (fun x : Bool => if x then u * d * b₁ else b₁) := by
            simpa [d, huv] using binary_equiv (a := u) (b := d) (by rwa [show u + d = b₁ from huv])
          let σ₁ : Bool ⊕ Bool ≃ Fin 4 :=
            { toFun := Sum.elim (fun x => if x then 3 else 0) (fun x => if x then 2 else 1)
              invFun := fun i => match i with
                | ⟨0, _⟩ => Sum.inl false
                | ⟨1, _⟩ => Sum.inr false
                | ⟨2, _⟩ => Sum.inr true
                | ⟨3, _⟩ => Sum.inl true
              left_inv := fun s => by cases s with | inl b => cases b <;> rfl | inr b => cases b <;> rfl
              right_inv := fun i => by fin_cases i <;> rfl }
          let σ₂ : Bool ⊕ Bool ≃ Fin 4 :=
            { toFun := Sum.elim (fun x => if x then 2 else 0) (fun x => if x then 3 else 1)
              invFun := fun i => match i with
                | ⟨0, _⟩ => Sum.inl false
                | ⟨1, _⟩ => Sum.inr false
                | ⟨2, _⟩ => Sum.inl true
                | ⟨3, _⟩ => Sum.inr true
              left_inv := fun s => by cases s with | inl b => cases b <;> rfl | inr b => cases b <;> rfl
              right_inv := fun i => by fin_cases i <;> rfl }
          have hc1 : f₁ ∘ σ₁ = Sum.elim (fun x : Bool => if x then u * d else 1)
              (fun x : Bool => if x then d else u) := by
            ext s; cases s with | inl b => cases b <;> rfl | inr b => cases b <;> rfl
          have hc2 : f₂ ∘ σ₂ = Sum.elim (fun x : Bool => if x then u * d else 1)
              (fun x : Bool => if x then u * d * b₁ else b₁) := by
            ext s; cases s with
            | inl b => cases b <;> rfl
            | inr b => cases b <;> simp [f₂, σ₂, mul_comm]
          have h1 := q7.reindex f₁ σ₁
          have h2 := q7.reindex f₂ σ₂
          rw [hc1] at h1; rw [hc2] at h2
          exact h1.symm.trans ((q7.sum (q7.refl _) hbin).trans h2)
        have hten := hf12.tensor_right (q5 c)
        -- Identify `f₁ ⊗ pfisterForm c` with `pfisterForm (Fin.cons u c) ⊕ d • pfisterForm (Fin.cons u c)`
        let τ₁ : (Fin (n + 1) → Bool) ⊕ (Fin (n + 1) → Bool) ≃ Fin 4 × (Fin n → Bool) :=
          { toFun := Sum.elim
              (fun s => (if s 0 then 1 else 0, Fin.tail s))
              (fun s => (if s 0 then 3 else 2, Fin.tail s))
            invFun := fun p => match p.1 with
              | ⟨0, _⟩ => Sum.inl (Fin.cons false p.2)
              | ⟨1, _⟩ => Sum.inl (Fin.cons true p.2)
              | ⟨2, _⟩ => Sum.inr (Fin.cons false p.2)
              | ⟨3, _⟩ => Sum.inr (Fin.cons true p.2)
            left_inv := fun x => by
              cases x with
              | inl s =>
                cases h0 : s 0 <;> simp only [Sum.elim_inl, h0, ↓reduceIte, Bool.false_eq_true]
                · congr 1; ext i; refine Fin.cases ?_ ?_ i <;> simp [h0, Fin.tail]
                · congr 1; ext i; refine Fin.cases ?_ ?_ i <;> simp [h0, Fin.tail]
              | inr s =>
                cases h0 : s 0 <;> simp only [Sum.elim_inr, h0, ↓reduceIte, Bool.false_eq_true]
                · congr 1; ext i; refine Fin.cases ?_ ?_ i <;> simp [h0, Fin.tail]
                · congr 1; ext i; refine Fin.cases ?_ ?_ i <;> simp [h0, Fin.tail]
            right_inv := fun ⟨i, s⟩ => by
              fin_cases i <;> simp [Fin.tail_cons] }
        have hτ₁ : (fun p : Fin 4 × (Fin n → Bool) => f₁ p.1 * q5 c p.2) ∘ τ₁ =
            Sum.elim (q5 (Fin.cons u c)) (d • q5 (Fin.cons u c)) := by
          ext x
          cases x with
          | inl s =>
            cases h0 : s 0 <;>
              simp [τ₁, f₁, q5, Fin.prod_univ_succ, h0, Fin.tail]
          | inr s =>
            cases h0 : s 0 <;>
              simp [τ₁, f₁, q5, Fin.prod_univ_succ, h0, Fin.tail] <;> ring
        -- Identify `f₂ ⊗ pfisterForm c` with `pfisterForm (Fin.cons b₁ (Fin.cons (u * d) c))`
        let τ₂ : (Fin (n + 2) → Bool) ≃ Fin 4 × (Fin n → Bool) :=
          { toFun := fun s =>
              (if s 0 then (if s 1 then 3 else 1) else (if s 1 then 2 else 0),
                Fin.tail (Fin.tail s))
            invFun := fun p => match p.1 with
              | ⟨0, _⟩ => Fin.cons false (Fin.cons false p.2)
              | ⟨1, _⟩ => Fin.cons true (Fin.cons false p.2)
              | ⟨2, _⟩ => Fin.cons false (Fin.cons true p.2)
              | ⟨3, _⟩ => Fin.cons true (Fin.cons true p.2)
            left_inv := fun s => by
              cases h0 : s 0 <;> cases h1 : s 1 <;>
                simp only [h0, h1, ↓reduceIte, Bool.false_eq_true]
              · ext i; refine Fin.cases ?_ (fun j => Fin.cases ?_ ?_ j) i <;>
                  simp [h0, h1, Fin.tail]
              · ext i; refine Fin.cases ?_ (fun j => Fin.cases ?_ ?_ j) i <;>
                  simp [h0, h1, Fin.tail]
              · ext i; refine Fin.cases ?_ (fun j => Fin.cases ?_ ?_ j) i <;>
                  simp [h0, h1, Fin.tail]
              · ext i; refine Fin.cases ?_ (fun j => Fin.cases ?_ ?_ j) i <;>
                  simp [h0, h1, Fin.tail]
            right_inv := fun ⟨i, s⟩ => by
              fin_cases i <;> simp [Fin.tail_cons] }
        have hτ₂ : (fun p : Fin 4 × (Fin n → Bool) => f₂ p.1 * q5 c p.2) ∘ τ₂ =
            q5 (Fin.cons b₁ (Fin.cons (u * d) c)) := by
          ext s
          simp only [Function.comp_apply, q5, Fin.prod_univ_succ, Fin.cons_zero,
            Fin.cons_succ]
          cases h0 : s 0 <;> cases h1 : s 1 <;>
            simp [τ₂, f₂, h0, h1, Fin.tail] <;> ring
        have hL := q7.reindex (fun p : Fin 4 × (Fin n → Bool) => f₁ p.1 * q5 c p.2) τ₁
        have hR := q7.reindex (fun p : Fin 4 × (Fin n → Bool) => f₂ p.1 * q5 c p.2) τ₂
        rw [hτ₁] at hL; rw [hτ₂] at hR
        exact hstep1.trans (hL.trans (hten.trans hR.symm))

end QuadForms

/- ## Section 2: Pfister's Theorem 2 (1971) -/

section PfisterTheorem2

variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]

/-- Pfister (1971, Theorem 2): if `K` is formally real, `L = K(I)` (`I^2 = -1`) makes every
`(2 ^ n + 1)`-dimensional diagonal form isotropic, then every `n`-fold Pfister form over `K`
represents every nonzero sum of `k` squares in `K`. -/
private theorem pfister_theorem_2 (n : ℕ)
    (hreal : ∀ (m : ℕ) (v : Fin m → K), (∑ i, v i ^ 2) = 0 → ∀ i, v i = 0)
    (ι : K →+* L) (I : L) (hI : I ^ 2 = -1)
    (hspan : ∀ z : L, ∃ x y : K, z = ι x + I * ι y)
    (hindep : ∀ x y : K, ι x + I * ι y = 0 → x = 0 ∧ y = 0)
    (hiso : ∀ d : Fin (2 ^ n + 1) → L, q19 d) :
    ∀ (k : ℕ) (a : Fin n → K), (∀ i, a i ≠ 0) →
      ∀ b : K, b ≠ 0 → IsSumSqOfLength k b → Represents (q5 a) b := by
  have h1_add_sq_ne : ∀ x : K, 1 + x ^ 2 ≠ 0 := by
    intro x h0
    have hsum : (∑ i : Fin 2, (![1, x] i) ^ 2) = 0 := by
      simp [Fin.sum_univ_two, h0]
    have := hreal 2 ![1, x] hsum 0
    simp at this
  -- Part (a): `k = 2` (and `k = 1`)
  have hbase1 : ∀ (a : Fin n → K), (∀ i, a i ≠ 0) →
      ∀ b : K, b ≠ 0 → IsSumSqOfLength 1 b → Represents (q5 a) b := by
    intro a _ b _ ⟨f, hf⟩
    simp only [Fin.sum_univ_one] at hf
    obtain ⟨v, hv⟩ := q18 a
    refine ⟨f 0 • v, ?_⟩
    rw [evalDiag_smul, hv, mul_one, hf, sq]
  have hbase2 : ∀ (a : Fin n → K), (∀ i, a i ≠ 0) →
      ∀ b : K, b ≠ 0 → IsSumSqOfLength 2 b → Represents (q5 a) b := by
    intro a ha b hb ⟨f, hf⟩
    simp only [Fin.sum_univ_two] at hf
    let b₁ := f 0
    let b₂ := f 1
    have hbeq : b = b₁ ^ 2 + b₂ ^ 2 := by simpa [b₁, b₂, sq] using hf
    by_cases hb₂ : b₂ = 0
    · exact hbase1 a ha b hb ⟨fun _ => b₁, by simp [hbeq, hb₂, sq]⟩
    by_cases hφ_iso : q19 (q5 a)
    · exact q20 (pfisterForm_nondeg ha) hφ_iso b
    -- Over `L = K(I)`, `ι ∘ pfisterForm a` represents `β = ι b₁ + I * ι b₂`
    let β : L := ι b₁ + I * ι b₂
    have hrepL : Represents (ι ∘ q5 a) β := by
      by_cases hφL : q19 (ι ∘ q5 a)
      · exact q20 (fun s => by simp [pfisterForm_nondeg ha s]) hφL β
      · apply represents_of_anisotropic_add hφL
        let e : (Fin n → Bool) ⊕ Unit ≃ Fin (2 ^ n + 1) :=
          (Equiv.sumCongr (Fintype.equivFinOfCardEq (by simp)) (Equiv.refl Unit)).trans
            (Equiv.sumCongr (Equiv.refl _) (Equiv.equivPUnit (Fin 1)).symm |>.trans
              finSumFinEquiv)
        have htr : q7 (Sum.elim (ι ∘ q5 a) (fun _ : Unit => -β))
            ((Sum.elim (ι ∘ q5 a) (fun _ : Unit => -β)) ∘ e.symm) :=
          (q7.reindex _ e.symm).symm
        exact htr.isotropic_iff.mpr (hiso _)
    obtain ⟨w, hw⟩ := hrepL
    -- Express each `w s` in the `{1, β}` basis of `L` over `K`
    have hβ_basis : ∀ z : L, ∃ u v : K, z = ι u + β * ι v := by
      intro z
      obtain ⟨x, y, rfl⟩ := hspan z
      refine ⟨x - b₁ * b₂⁻¹ * y, b₂⁻¹ * y, ?_⟩
      simp only [β, map_sub, map_mul, map_inv₀]
      have hb₂L : ι b₂ ≠ 0 := by simp [hb₂]
      field_simp [hb₂L]
      ring
    choose u v huv using fun s => hβ_basis (w s)
    -- `β ^ 2 = ι (2 * b₁) * β - ι b`
    have hβsq : β ^ 2 = ι (2 * b₁) * β - ι b := by
      simp only [β, hbeq, map_add, map_mul, map_ofNat, map_pow]
      calc (ι b₁ + I * ι b₂) ^ 2
          = ι b₁ ^ 2 + 2 * ι b₁ * (I * ι b₂) + I ^ 2 * ι b₂ ^ 2 := by ring
        _ = ι b₁ ^ 2 + 2 * ι b₁ * (I * ι b₂) + (-1) * ι b₂ ^ 2 := by rw [hI]
        _ = 2 * ι b₁ * (ι b₁ + I * ι b₂) - (ι b₁ ^ 2 + ι b₂ ^ 2) := by ring
    -- Expand `evalDiag (ι ∘ pfisterForm a) w = β`
    have hexpand : ι (q6 (q5 a) u - b * q6 (q5 a) v) +
        β * ι (2 * q14 (q5 a) u v + 2 * b₁ * q6 (q5 a) v - 1) = 0 := by
      have hcalc : q6 (ι ∘ q5 a) w =
          ι (q6 (q5 a) u - b * q6 (q5 a) v) +
          β * ι (2 * q14 (q5 a) u v + 2 * b₁ * q6 (q5 a) v) := by
        simp only [q6, q14, Function.comp_apply, map_sub, map_add, map_mul,
          map_ofNat, map_sum, map_pow, mul_add, Finset.mul_sum]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [huv s]
        calc ι (q5 a s) * (ι (u s) + β * ι (v s)) ^ 2
            = ι (q5 a s) * ι (u s) ^ 2 +
              2 * ι (q5 a s) * ι (u s) * ι (v s) * β +
              ι (q5 a s) * ι (v s) ^ 2 * β ^ 2 := by ring
          _ = ι (q5 a s) * ι (u s) ^ 2 +
              2 * ι (q5 a s) * ι (u s) * ι (v s) * β +
              ι (q5 a s) * ι (v s) ^ 2 * (ι (2 * b₁) * β - ι b) := by rw [hβsq]
          _ = (ι (q5 a s) * ι (u s) ^ 2 - ι b * (ι (q5 a s) * ι (v s) ^ 2)) +
              (β * (2 * (ι (q5 a s) * ι (u s) * ι (v s))) +
              β * (2 * ι b₁ * (ι (q5 a s) * ι (v s) ^ 2))) := by
                simp only [map_mul, map_ofNat]; ring
      have h1 : ι (q6 (q5 a) u - b * q6 (q5 a) v) +
          β * ι (2 * q14 (q5 a) u v + 2 * b₁ * q6 (q5 a) v) = β := by
        rw [← hcalc, hw]
      have h2 : ι (2 * q14 (q5 a) u v + 2 * b₁ * q6 (q5 a) v - 1) =
          ι (2 * q14 (q5 a) u v + 2 * b₁ * q6 (q5 a) v) - 1 := by
        rw [map_sub, map_one]
      rw [h2]
      linear_combination h1
    -- `{1, β}` is `K`-linearly independent since `b₂ ≠ 0`
    have hβ_indep : ∀ r t : K, ι r + β * ι t = 0 → r = 0 ∧ t = 0 := by
      intro r t hrt
      have hrt' : ι (r + b₁ * t) + I * ι (b₂ * t) = 0 := by
        simp only [map_add, map_mul]
        linear_combination hrt
      obtain ⟨h1, h2⟩ := hindep _ _ hrt'
      have ht0 : t = 0 := (mul_eq_zero.mp h2).resolve_left hb₂
      exact ⟨by simpa [ht0] using h1, ht0⟩
    have hrel := (hβ_indep _ _ hexpand).1
    have hrel' : q6 (q5 a) u = b * q6 (q5 a) v := sub_eq_zero.mp hrel
    have hv_ne : v ≠ 0 := by
      intro hv0
      have h2 := (hβ_indep _ _ hexpand).2
      have hb0 : q14 (q5 a) u v = 0 := by simp [q14, hv0]
      have he0 : q6 (q5 a) v = 0 := by simp [q6, hv0]
      rw [hb0, he0] at h2
      norm_num at h2
    have hφv_ne : q6 (q5 a) v ≠ 0 := fun h0 => hφ_iso ⟨v, hv_ne, h0⟩
    have hmult : q7 (q6 (q5 a) v • q5 a) (q5 a) :=
      q8 ha hφv_ne ⟨v, rfl⟩
    have hrep_u : Represents (q6 (q5 a) v • q5 a)
        (q6 (q5 a) u) := hmult.represents_iff.mpr ⟨u, rfl⟩
    obtain ⟨z, hz⟩ := hrep_u
    rw [q12, hrel'] at hz
    exact ⟨z, mul_left_cancel₀ hφv_ne (by linear_combination hz)⟩
  -- Part (b): induction on `k`
  intro k
  induction k with
  | zero =>
    intro a _ b hb ⟨f, hf⟩
    simp at hf
    exact (hb hf).elim
  | succ k ih =>
    intro a ha c hc ⟨f, hf⟩
    rcases k with _ | _ | k'
    · exact hbase1 a ha c hc ⟨f, hf⟩
    · exact hbase2 a ha c hc ⟨f, hf⟩
    · -- `k + 1 = k' + 3 ≥ 3`, so `k' + 2 ≥ 2`
      by_cases hφ_iso : q19 (q5 a)
      · exact q20 (pfisterForm_nondeg ha) hφ_iso c
      rw [Fin.sum_univ_succ] at hf
      by_cases hf0 : f 0 = 0
      · rw [hf0, mul_zero, zero_add] at hf
        exact ih a ha c hc ⟨fun i => f i.succ, hf⟩
      -- Scale by `(f 0)⁻¹` so `c' = 1 + b` where `b` is a sum of `k' + 2` squares
      let c' := (f 0)⁻¹ ^ 2 * c
      let g : Fin (k' + 2) → K := fun i => (f 0)⁻¹ * f i.succ
      let b := ∑ i : Fin (k' + 2), g i * g i
      have hc'eq : c' = 1 + b := by
        simp only [c', b, g, hf, mul_add, Finset.mul_sum]
        have h1 : (f 0)⁻¹ ^ 2 * (f 0 * f 0) = 1 := by field_simp [hf0]
        rw [h1]
        congr 1
        refine Finset.sum_congr rfl fun i _ => by ring
      have hc'ne : c' ≠ 0 := mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hf0)) hc
      have hscale_back : Represents (q5 a) c' → Represents (q5 a) c := by
        rintro ⟨v, hv⟩
        refine ⟨f 0 • v, ?_⟩
        rw [evalDiag_smul, hv]
        dsimp only [c']
        field_simp [hf0]
      apply hscale_back
      by_cases hb0 : b = 0
      · rw [hc'eq, hb0, add_zero]
        exact q18 a
      -- By IH, `pfisterForm a` represents `b`
      have hrep_b : Represents (q5 a) b := ih a ha b hb0 ⟨g, rfl⟩
      obtain ⟨w, hw⟩ := (pfisterForm_split_pure a).represents_iff.mpr hrep_b
      rw [q13] at hw
      simp only [q6, Finset.univ_unique, Finset.sum_singleton, one_mul] at hw
      let b₀ := w (Sum.inl ())
      let b₂ := q6 (q9 a) (fun s => w (Sum.inr s))
      have hbeq : b₀ ^ 2 + b₂ = b := hw
      by_cases hb₂ : b₂ = 0
      · have hc'2 : IsSumSqOfLength 2 c' :=
          ⟨![1, b₀], by simp [Fin.sum_univ_two, hc'eq, ← hbeq, hb₂, sq]⟩
        exact hbase2 a ha c' hc'ne hc'2
      -- Consider `ψ = pfisterForm (Fin.cons (-c') a)` of fold `n + 1`
      have hψ_ha : ∀ i : Fin (n + 1), (Fin.cons (-c') a : Fin (n + 1) → K) i ≠ 0 := by
        intro i
        refine Fin.cases ?_ ?_ i
        · simpa using neg_ne_zero.mpr hc'ne
        · intro j; simpa using ha j
      -- Show `pfisterPure (Fin.cons (-c') a)` represents `b₂ - c' = -(1 + b₀ ^ 2)`
      have hpure_rep : Represents (q9 (Fin.cons (-c') a)) (-(1 + b₀ ^ 2)) := by
        let v : {s : Fin (n + 1) → Bool // s ≠ fun _ => false} → K := fun s =>
          if h0 : s.1 0 then
            if Fin.tail s.1 = fun _ => false then 1 else 0
          else
            w (Sum.inr ⟨Fin.tail s.1, fun ht => s.2 (by
              ext i; refine Fin.cases ?_ ?_ i
              · simp [h0]
              · intro j; exact congrFun ht j)⟩)
        refine ⟨v, ?_⟩
        -- Split the sum over `s.1 0 = false` and `s.1 0 = true`
        let σp : {s : Fin n → Bool // s ≠ fun _ => false} ⊕ (Fin n → Bool) ≃
            {s : Fin (n + 1) → Bool // s ≠ fun _ => false} :=
          { toFun := Sum.elim
              (fun s => ⟨Fin.cons false s.1, fun h => s.2 (by
                ext i; simpa using congrFun h i.succ)⟩)
              (fun s => ⟨Fin.cons true s, fun h => Bool.noConfusion (congrFun h 0)⟩)
            invFun := fun s =>
              if h0 : s.1 0 then Sum.inr (Fin.tail s.1)
              else Sum.inl ⟨Fin.tail s.1, fun ht => s.2 (by
                ext i; refine Fin.cases ?_ ?_ i
                · simp [h0]
                · intro j; exact congrFun ht j)⟩
            left_inv := fun x => by
              cases x with
              | inl s => simp [Fin.tail_cons]
              | inr s => simp [Fin.tail_cons]
            right_inv := fun s => by
              cases h0 : s.1 0 with
              | false =>
                simp only [Bool.false_eq_true, ↓reduceDIte, Sum.elim_inl]
                ext i; refine Fin.cases ?_ ?_ i <;> simp [h0, Fin.tail]
              | true =>
                simp only [↓reduceDIte, Sum.elim_inr]
                ext i; refine Fin.cases ?_ ?_ i <;> simp [h0, Fin.tail] }
        rw [q6, ← Equiv.sum_comp σp, Fintype.sum_sum_type]
        have hleft : ∑ s : {s : Fin n → Bool // s ≠ fun _ => false},
            q9 (Fin.cons (-c') a) (σp (Sum.inl s)) * (v (σp (Sum.inl s))) ^ 2 = b₂ := by
          dsimp only [b₂, q6]
          refine Finset.sum_congr rfl fun s _ => ?_
          simp [σp, v, q9, q5, Fin.prod_univ_succ, Fin.tail_cons]
        have hright : ∑ s : Fin n → Bool,
            q9 (Fin.cons (-c') a) (σp (Sum.inr s)) * (v (σp (Sum.inr s))) ^ 2 = -c' := by
          rw [Finset.sum_eq_single (fun _ : Fin n => false)]
          · simp [σp, v, q9, q5, Fin.prod_univ_succ, Fin.tail_cons]
          · intro s _ hs
            simp [σp, v, Fin.tail_cons, hs]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hleft, hright]
        linear_combination hbeq - hc'eq
      -- Apply Pfister's pure-subform lemma to `ψ = pfisterForm (Fin.cons (-c') a)`!
      have hneg_ne : -(1 + b₀ ^ 2) ≠ 0 := neg_ne_zero.mpr (h1_add_sq_ne b₀)
      obtain ⟨d, hd, hψ_eq⟩ := pfister_pure_subform hψ_ha hneg_ne hpure_rep
      -- Apply `k = 2` to `χ = pfisterForm d` and `1 + b₀ ^ 2`
      have hχ_rep : Represents (q5 d) (1 + b₀ ^ 2) :=
        hbase2 d hd (1 + b₀ ^ 2) (h1_add_sq_ne b₀)
          ⟨![1, b₀], by simp [Fin.sum_univ_two, sq]⟩
      -- Hence `pfisterForm (Fin.cons (-(1 + b₀ ^ 2)) d)` is isotropic!
      have hχ_iso : q19 (q5 (Fin.cons (-(1 + b₀ ^ 2)) d)) := by
        rw [← (q10 (-(1 + b₀ ^ 2)) d).isotropic_iff]
        obtain ⟨u₁, hu₁⟩ := hχ_rep
        obtain ⟨u₂, hu₂⟩ := q18 d
        refine ⟨Sum.elim u₁ u₂, ?_, ?_⟩
        · intro h0
          have hu₂0 : u₂ = 0 := funext fun s => congrFun h0 (Sum.inr s)
          rw [hu₂0] at hu₂
          simp [q6] at hu₂
        · rw [q13, q12]
          simp only [Sum.elim_inl, Sum.elim_inr, hu₁, hu₂]
          ring
      -- Therefore `ψ = pfisterForm (Fin.cons (-c') a)` is isotropic!
      have hψ_iso : q19 (Sum.elim (q5 a) ((-c') • q5 a)) :=
        (q10 (-c') a).isotropic_iff.mpr (hψ_eq.isotropic_iff.mpr hχ_iso)
      obtain ⟨z, hz0, hz⟩ := hψ_iso
      rw [q13, q12] at hz
      let u_vec : (Fin n → Bool) → K := fun s => z (Sum.inl s)
      let v_vec : (Fin n → Bool) → K := fun s => z (Sum.inr s)
      have hrel : q6 (q5 a) u_vec = c' * q6 (q5 a) v_vec := by
        change q6 (q5 a) u_vec + (-c') * q6 (q5 a) v_vec = 0 at hz
        linear_combination hz
      have hv_ne : v_vec ≠ 0 := by
        intro hv0
        apply hφ_iso
        refine ⟨u_vec, ?_, ?_⟩
        · intro hu0
          apply hz0; ext s; cases s with
          | inl a => exact congrFun hu0 a
          | inr a => exact congrFun hv0 a
        · rw [hrel, show q6 (q5 a) v_vec = 0 by simp [q6, hv0], mul_zero]
      have hφv_ne : q6 (q5 a) v_vec ≠ 0 := fun h0 => hφ_iso ⟨v_vec, hv_ne, h0⟩
      have hmult : q7 (q6 (q5 a) v_vec • q5 a) (q5 a) :=
        q8 ha hφv_ne ⟨v_vec, rfl⟩
      obtain ⟨y, hy⟩ := hmult.represents_iff.mpr ⟨u_vec, rfl⟩
      rw [q12, hrel] at hy
      exact ⟨y, mul_left_cancel₀ hφv_ne (by linear_combination hy)⟩

end PfisterTheorem2

/- ## Section 3: Tsen-Lang `C_n` Theorem for `MvRatFunc (Fin n) ℂ` -/

section TsenLang

/-- A field `K` is `C_n` if every system of `r` homogeneous polynomials of degree `d ≥ 1`
in `m > r * d ^ n` variables has a nontrivial common zero in `K ^ m`. -/
def IsCiField (n : ℕ) (K : Type*) [Field K] : Prop :=
  ∀ (r m d : ℕ), 0 < d → r * d ^ n < m →
    ∀ P : Fin r → MvPolynomial (Fin m) K,
      (∀ j, (P j).IsHomogeneous d) →
      ∃ x : Fin m → K, x ≠ 0 ∧ ∀ j, MvPolynomial.eval x (P j) = 0

private lemma isCiField_transfer {n : ℕ} {K L : Type*} [Field K] [Field L]
    (e : K ≃+* L) (hK : IsCiField n K) : IsCiField n L := by
  intro r m d hd hrm P hP
  let Q : Fin r → MvPolynomial (Fin m) K := fun j => MvPolynomial.map e.symm (P j)
  have hQ : ∀ j, (Q j).IsHomogeneous d := fun j => (hP j).map e.symm.toRingHom
  obtain ⟨x, hx0, hx⟩ := hK r m d hd hrm Q hQ
  refine ⟨fun i => e (x i), ?_, ?_⟩
  · intro h0
    apply hx0; ext i
    exact e.injective (by simpa using congrFun h0 i)
  · intro j
    have hev : MvPolynomial.eval (fun i => e (x i)) (P j) = e (MvPolynomial.eval x (Q j)) := by
      have hcomp : (e.toRingHom.comp (MvPolynomial.eval x)).comp
          (MvPolynomial.map e.symm.toRingHom) = MvPolynomial.eval (fun i => e (x i)) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp
        · intro i; simp
      exact (congrFun (congrArg DFunLike.coe hcomp) (P j)).symm
    rw [hev, hx j, map_zero]

/-- Base case `n = 0`: `ℂ` is `C_0` via Hilbert's Nullstellensatz and Krull's height theorem. -/
private lemma isCiField_zero_complex : IsCiField 0 ℂ := by
  intro r m d hd hrm P hP
  rw [pow_zero, mul_one] at hrm
  by_contra hnone
  push Not at hnone
  let S : Finset (MvPolynomial (Fin m) ℂ) := Finset.univ.image P
  let I : Ideal (MvPolynomial (Fin m) ℂ) := Ideal.span (S : Set (MvPolynomial (Fin m) ℂ))
  let m0 : Ideal (MvPolynomial (Fin m) ℂ) := MvPolynomial.vanishingIdeal ℂ ({0} : Set (Fin m → ℂ))
  have hm0_eq_ker : m0 = RingHom.ker (MvPolynomial.eval (0 : Fin m → ℂ)) := by
    ext p
    simp [m0, MvPolynomial.mem_vanishingIdeal_singleton_iff]
  have hm0_prime : m0.IsPrime := by
    rw [hm0_eq_ker]
    exact RingHom.ker_isPrime _
  have hzero_in_P : ∀ j, MvPolynomial.eval (0 : Fin m → ℂ) (P j) = 0 := by
    intro j
    have hcoeff0 : (P j).coeff 0 = 0 := by
      by_contra hne
      have hdeg := hP j hne
      simp at hdeg
      omega
    rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq, hcoeff0]
  have hI_le : I ≤ m0 := by
    rw [Ideal.span_le]
    rintro p hp
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hp) with ⟨j, _, rfl⟩
    change P j ∈ m0
    rw [hm0_eq_ker, RingHom.mem_ker]
    exact hzero_in_P j
  have hzeroLocus : MvPolynomial.zeroLocus ℂ I = ({0} : Set (Fin m → ℂ)) := by
    ext x
    simp only [Set.mem_singleton_iff, MvPolynomial.mem_zeroLocus_iff]
    constructor
    · intro hx
      by_contra hx0
      obtain ⟨j, hj⟩ := hnone x hx0
      exact hj (hx (P j) (Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem P (Finset.mem_univ j)))))
    · rintro rfl p hp
      have := hI_le hp
      rw [hm0_eq_ker, RingHom.mem_ker] at this
      exact this
  have hrad : I.radical = m0 := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ) I, hzeroLocus]
  have hm0_min : m0 ∈ I.minimalPrimes := by
    refine ⟨⟨hm0_prime, hI_le⟩, fun Q hQ hQm => ?_⟩
    have hQrad : I.radical ≤ Q := by
      have := Ideal.radical_mono hQ.2
      rwa [hQ.1.radical] at this
    rwa [hrad] at hQrad
  have hheight_le : m0.height ≤ (r : ℕ∞) := by
    have h1 : m0.height ≤ (S.card : ℕ∞) :=
      Ideal.height_le_card_of_mem_minimalPrimes_span_finset hm0_min
    have h2 : S.card ≤ r := by
      calc S.card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
        _ = r := Fintype.card_fin r
    exact h1.trans (Nat.cast_le.mpr h2)
  -- Lower bound `m ≤ m0.height` via the strict chain of `m + 1` prime ideals `Q 0 < ... < Q m = m0`
  let φ : Fin (m + 1) → MvPolynomial (Fin m) ℂ →+* MvPolynomial (Fin m) ℂ :=
    fun k => MvPolynomial.eval₂Hom MvPolynomial.C
      (fun i : Fin m => if i.val < k.val then 0 else MvPolynomial.X i)
  let Q : Fin (m + 1) → Ideal (MvPolynomial (Fin m) ℂ) := fun k => RingHom.ker (φ k)
  have hQ_prime : ∀ k, (Q k).IsPrime := fun k => RingHom.ker_isPrime (φ k)
  have hQ_step : ∀ k : Fin m, Q k.castSucc < Q k.succ := by
    intro k
    refine lt_of_le_of_ne ?_ ?_
    · intro p hp
      rw [RingHom.mem_ker] at hp ⊢
      -- `φ k.succ = (eval₂Hom C (fun i => if i = k then 0 else X i)).comp (φ k.castSucc)`
      let ψ : MvPolynomial (Fin m) ℂ →+* MvPolynomial (Fin m) ℂ :=
        MvPolynomial.eval₂Hom MvPolynomial.C (fun i : Fin m => if i = k then 0 else MvPolynomial.X i)
      have hcomp : φ k.succ = ψ.comp (φ k.castSucc) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [φ, ψ]
        · intro i
          simp only [RingHom.comp_apply, φ, ψ, MvPolynomial.eval₂Hom_X']
          by_cases hlt : i.val < k.val
          · have hlt' : i.val < k.val + 1 := by omega
            simp [hlt, hlt']
          · by_cases heq : i = k
            · subst heq; simp
            · have hne : i.val ≠ k.val := fun h => heq (Fin.ext h)
              have hlt' : ¬ (i.val < k.val + 1) := by omega
              simp [hlt, hlt', heq]
      rw [hcomp, RingHom.comp_apply, hp, map_zero]
    · intro heq
      have hmem : MvPolynomial.X k ∈ Q k.succ := by
        simp [Q, φ]
      rw [← heq] at hmem
      have hx0 : (MvPolynomial.X k : MvPolynomial (Fin m) ℂ) = 0 := by
        simpa [Q, φ] using hmem
      exact MvPolynomial.X_ne_zero k hx0
  have hQ_height : ∀ (j : ℕ) (hj : j ≤ m), (j : ℕ∞) ≤ (Q ⟨j, Nat.lt_succ_of_le hj⟩).height := by
    intro j
    induction j with
    | zero => intro _; exact bot_le
    | succ j ih =>
      intro hj
      have hj' : j ≤ m := Nat.le_of_succ_le hj
      haveI : (Q ⟨j, Nat.lt_succ_of_le hj'⟩).IsPrime := hQ_prime _
      haveI : (Q ⟨j + 1, Nat.lt_succ_of_le hj⟩).IsPrime := hQ_prime _
      have hlt : Q ⟨j, Nat.lt_succ_of_le hj'⟩ < Q ⟨j + 1, Nat.lt_succ_of_le hj⟩ :=
        hQ_step ⟨j, hj⟩
      have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
      have h2 := ih hj'
      calc ((j + 1 : ℕ) : ℕ∞) = (j : ℕ∞) + 1 := by push_cast; rfl
        _ ≤ (Q ⟨j, Nat.lt_succ_of_le hj'⟩).height + 1 := add_le_add_left h2 1
        _ ≤ (Q ⟨j + 1, Nat.lt_succ_of_le hj⟩).height := h1
  have hQ_last : Q (Fin.last m) = m0 := by
    ext p
    rw [hm0_eq_ker, RingHom.mem_ker, RingHom.mem_ker]
    have hφlast : φ (Fin.last m) p = MvPolynomial.C (MvPolynomial.eval (0 : Fin m → ℂ) p) := by
      have heq : φ (Fin.last m) = MvPolynomial.C.comp (MvPolynomial.eval (0 : Fin m → ℂ)) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [φ]
        · intro i; simp [φ, i.isLt]
      exact congrFun (congrArg DFunLike.coe heq) p
    rw [hφlast]
    exact MvPolynomial.C_eq_zero
  have hm_le : (m : ℕ∞) ≤ m0.height := by
    rw [← hQ_last]
    exact hQ_height m le_rfl
  have hmr : (m : ℕ∞) ≤ (r : ℕ∞) := hm_le.trans hheight_le
  have hmr' : m ≤ r := Nat.cast_le.mp hmr
  omega

/-- Helper: clear denominators of finitely many polynomials in `MvPolynomial (Fin m) (RatFunc K)`. -/
private lemma clear_denom_ratFunc {K : Type*} [Field K] {r m : ℕ}
    (P : Fin r → MvPolynomial (Fin m) (RatFunc K)) :
    ∃ (den : K[X]) (Q : Fin r → MvPolynomial (Fin m) K[X]),
      den ≠ 0 ∧
      ∀ j μ, algebraMap K[X] (RatFunc K) ((Q j).coeff μ) =
        algebraMap K[X] (RatFunc K) den * (P j).coeff μ := by
  let supp : Finset (Fin r × (Fin m →₀ ℕ)) :=
    Finset.univ.biUnion fun j => (P j).support.image fun μ => (j, μ)
  have hrep : ∀ p : Fin r × (Fin m →₀ ℕ), ∃ (num : K[X]) (d : nonZeroDivisors K[X]),
      algebraMap K[X] (RatFunc K) (d : K[X]) * (P p.1).coeff p.2 =
        algebraMap K[X] (RatFunc K) num := by
    intro p
    obtain ⟨⟨num, d⟩, hd⟩ := IsLocalization.mk'_surjective (nonZeroDivisors K[X]) ((P p.1).coeff p.2)
    refine ⟨num, d, ?_⟩
    rw [← hd]; dsimp only
    exact IsLocalization.mk'_spec' (RatFunc K) num d
  choose num d hspec using hrep
  let den : K[X] := ∏ p ∈ supp, (d p : K[X])
  have hden : den ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => nonZeroDivisors.ne_zero (d p).2
  let Q : Fin r → MvPolynomial (Fin m) K[X] := fun j =>
    ∑ μ ∈ (P j).support,
      MvPolynomial.monomial μ ((∏ p ∈ supp.erase (j, μ), (d p : K[X])) * num (j, μ))
  refine ⟨den, Q, hden, fun j μ => ?_⟩
  by_cases hμ : μ ∈ (P j).support
  · have hmem : (j, μ) ∈ supp :=
      Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem _ hμ⟩
    have hQcoeff : (Q j).coeff μ = (∏ p ∈ supp.erase (j, μ), (d p : K[X])) * num (j, μ) := by
      dsimp only [Q]
      rw [MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single μ]
      · simp
      · intro ν _ hν; simp [MvPolynomial.coeff_monomial, hν]
      · intro h; exact (h hμ).elim
    rw [hQcoeff, map_mul, ← hspec (j, μ)]
    have hprod : den = (∏ p ∈ supp.erase (j, μ), (d p : K[X])) * (d (j, μ) : K[X]) := by
      dsimp only [den]
      rw [mul_comm, Finset.mul_prod_erase supp (fun p => (d p : K[X])) hmem]
    rw [hprod, map_mul, mul_assoc]
  · have hP0 : (P j).coeff μ = 0 := MvPolynomial.notMem_support_iff.mp hμ
    have hQ0 : (Q j).coeff μ = 0 := by
      dsimp only [Q]
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun ν hν => ?_
      have hne : ν ≠ μ := fun h => hμ (h ▸ hν)
      simp [MvPolynomial.coeff_monomial, hne]
    simp [hP0, hQ0]

private lemma q15 {σ K : Type*} [CommSemiring K]
    {f g : Polynomial (MvPolynomial σ K)} {d₁ d₂ : ℕ}
    (hf : ∀ ℓ, (f.coeff ℓ).IsHomogeneous d₁) (hg : ∀ ℓ, (g.coeff ℓ).IsHomogeneous d₂) :
    ∀ ℓ, ((f * g).coeff ℓ).IsHomogeneous (d₁ + d₂) := by
  intro ℓ
  rw [Polynomial.coeff_mul]
  exact MvPolynomial.IsHomogeneous.sum _ _ _ fun p _ => (hf p.1).mul (hg p.2)

private lemma q21 {σ K : Type*} [CommSemiring K]
    {f : Polynomial (MvPolynomial σ K)} {d : ℕ}
    (hf : ∀ ℓ, (f.coeff ℓ).IsHomogeneous d) :
    ∀ t ℓ, ((f ^ t).coeff ℓ).IsHomogeneous (t * d)
  | 0, ℓ => by
    rw [pow_zero, zero_mul, Polynomial.coeff_one]
    split_ifs
    · exact MvPolynomial.isHomogeneous_one σ K
    · exact MvPolynomial.isHomogeneous_zero σ K 0
  | t + 1, ℓ => by
    rw [pow_succ, Nat.succ_mul]
    exact q15 (q21 hf t) hf ℓ

private lemma poly_coeff_isHomogeneous_prod {α σ K : Type*} [CommSemiring K]
    (S : Finset α) (f : α → Polynomial (MvPolynomial σ K)) (e : α → ℕ)
    (hf : ∀ a, ∀ ℓ, ((f a).coeff ℓ).IsHomogeneous 1) :
    ∀ ℓ, ((∏ a ∈ S, (f a) ^ (e a)).coeff ℓ).IsHomogeneous (∑ a ∈ S, e a) := by
  induction S using Finset.induction_on with
  | empty =>
    intro ℓ
    simp only [Finset.prod_empty, Finset.sum_empty, Polynomial.coeff_one]
    split_ifs
    · exact MvPolynomial.isHomogeneous_one σ K
    · exact MvPolynomial.isHomogeneous_zero σ K 0
  | insert a S ha ih =>
    intro ℓ
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hpow := q21 (hf a) (e a)
    simpa [mul_one] using q15 hpow ih ℓ

/-- Inductive step of Tsen-Lang: `IsCiField n K → IsCiField (n + 1) (RatFunc K)`. -/
private lemma isCiField_ratFunc {n : ℕ} {K : Type*} [Field K] (hK : IsCiField n K) :
    IsCiField (n + 1) (RatFunc K) := by
  intro r m d hd hrm P hP
  obtain ⟨den, Q, hden, hQ⟩ := clear_denom_ratFunc P
  have hinj : Function.Injective (algebraMap K[X] (RatFunc K)) :=
    IsFractionRing.injective K[X] (RatFunc K)
  have hQ_hom : ∀ j, (Q j).IsHomogeneous d := by
    intro j μ hμ
    have hPne : (P j).coeff μ ≠ 0 := by
      intro h0
      have := hQ j μ
      rw [h0, mul_zero] at this
      exact hμ (hinj (by simpa using this))
    exact hP j hPne
  -- Common degree bound `e` on coefficients of `Q j` in `K[X]`
  let degSet : Finset ℕ :=
    Finset.univ.biUnion fun j => (Q j).support.image fun μ => ((Q j).coeff μ).natDegree
  let e : ℕ := degSet.sup id
  have hdeg_le : ∀ j μ, ((Q j).coeff μ).natDegree ≤ e := by
    intro j μ
    by_cases hμ : μ ∈ (Q j).support
    · exact Finset.le_sup (f := id)
        (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem _ hμ⟩)
    · rw [MvPolynomial.notMem_support_iff.mp hμ, Polynomial.natDegree_zero]
      exact Nat.zero_le e
  -- Polynomial substitution parameter `s`
  let s : ℕ := r * (e + 1) * d ^ n
  let R_num : ℕ := r * (d * s + e + 1)
  let M_num : ℕ := m * (s + 1)
  have hRM : R_num * d ^ n < M_num := by
    dsimp only [R_num, M_num]
    have hstep : r * d ^ (n + 1) + 1 ≤ m := hrm
    have hpow : d ^ (n + 1) = d * d ^ n := by rw [pow_succ']
    calc r * (d * s + e + 1) * d ^ n
        = r * d ^ (n + 1) * s + r * (e + 1) * d ^ n := by rw [hpow]; ring
      _ = r * d ^ (n + 1) * s + s := rfl
      _ = (r * d ^ (n + 1) + 1) * s := by ring
      _ ≤ m * s := Nat.mul_le_mul_right s hstep
      _ < m * (s + 1) := by
          have hmpos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) hrm
          nlinarith
  -- Formal polynomial `Y a = ∑_{k=0}^s X_{(a, k)} t^k` in `Polynomial (MvPolynomial (Fin m × Fin (s+1)) K)`
  let Y : Fin m → Polynomial (MvPolynomial (Fin m × Fin (s + 1)) K) :=
    fun a => ∑ k : Fin (s + 1), Polynomial.monomial k.val (MvPolynomial.X (a, k))
  have hY_hom : ∀ a ℓ, ((Y a).coeff ℓ).IsHomogeneous 1 := by
    intro a ℓ
    simp only [Y, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k _ => ?_
    split_ifs
    · exact MvPolynomial.isHomogeneous_X _ _
    · exact MvPolynomial.isHomogeneous_zero _ _ 1
  have hY_deg : ∀ a, (Y a).natDegree ≤ s := by
    intro a
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    refine Finset.sup_le fun k _ => ?_
    exact (Polynomial.natDegree_monomial_le _).trans (Nat.le_of_lt_succ k.isLt)
  let liftC : K[X] →+* Polynomial (MvPolynomial (Fin m × Fin (s + 1)) K) :=
    Polynomial.mapRingHom MvPolynomial.C
  let Rpoly : Fin r → Polynomial (MvPolynomial (Fin m × Fin (s + 1)) K) :=
    fun j => MvPolynomial.eval₂Hom liftC Y (Q j)
  have hRpoly_hom : ∀ j ℓ, ((Rpoly j).coeff ℓ).IsHomogeneous d := by
    intro j ℓ
    have hQsum : Q j = ∑ μ ∈ (Q j).support, MvPolynomial.monomial μ ((Q j).coeff μ) :=
      MvPolynomial.as_sum (Q j)
    have hEval : Rpoly j = ∑ μ ∈ (Q j).support,
        liftC ((Q j).coeff μ) * ∏ a : Fin m, (Y a) ^ (μ a) := by
      dsimp only [Rpoly]
      conv_lhs => rw [hQsum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [MvPolynomial.eval₂Hom_monomial]
      congr 1
      rw [Finsupp.prod_fintype]
      intro a; simp
    rw [hEval, Polynomial.finsetSum_coeff]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun μ hμ => ?_
    have hdeg_μ : ∑ a : Fin m, μ a = d := by
      have h := hQ_hom j (MvPolynomial.mem_support_iff.mp hμ)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype] at h
      · simpa using h
      · intro a; simp
    have hC0 : ∀ ℓ', ((liftC ((Q j).coeff μ)).coeff ℓ').IsHomogeneous 0 := fun ℓ' => by
      simp [liftC, MvPolynomial.isHomogeneous_C]
    have hprod := poly_coeff_isHomogeneous_prod Finset.univ Y μ hY_hom
    rw [hdeg_μ] at hprod
    simpa [zero_add] using q15 hC0 hprod ℓ
  have hRpoly_deg : ∀ j, (Rpoly j).natDegree ≤ d * s + e := by
    intro j
    have hQsum : Q j = ∑ μ ∈ (Q j).support, MvPolynomial.monomial μ ((Q j).coeff μ) :=
      MvPolynomial.as_sum (Q j)
    have hEval : Rpoly j = ∑ μ ∈ (Q j).support,
        liftC ((Q j).coeff μ) * ∏ a : Fin m, (Y a) ^ (μ a) := by
      dsimp only [Rpoly]
      conv_lhs => rw [hQsum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [MvPolynomial.eval₂Hom_monomial]
      congr 1
      rw [Finsupp.prod_fintype]
      intro a; simp
    rw [hEval]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    refine Finset.sup_le fun μ hμ => ?_
    have hdeg_μ : ∑ a : Fin m, μ a = d := by
      have h := hQ_hom j (MvPolynomial.mem_support_iff.mp hμ)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype] at h
      · simpa using h
      · intro a; simp
    have h1 : (liftC ((Q j).coeff μ)).natDegree ≤ e :=
      Polynomial.natDegree_map_le.trans (hdeg_le j μ)
    have h2 : (∏ a : Fin m, (Y a) ^ (μ a)).natDegree ≤ d * s := by
      calc (∏ a : Fin m, (Y a) ^ (μ a)).natDegree
          ≤ ∑ a : Fin m, ((Y a) ^ (μ a)).natDegree := Polynomial.natDegree_prod_le _ _
        _ ≤ ∑ a : Fin m, μ a * (Y a).natDegree :=
            Finset.sum_le_sum fun a _ => Polynomial.natDegree_pow_le
        _ ≤ ∑ a : Fin m, μ a * s :=
            Finset.sum_le_sum fun a _ => Nat.mul_le_mul_left _ (hY_deg a)
        _ = (∑ a : Fin m, μ a) * s := (Finset.sum_mul _ _ _).symm
        _ = d * s := by rw [hdeg_μ]
    calc (liftC ((Q j).coeff μ) * ∏ a : Fin m, (Y a) ^ (μ a)).natDegree
        ≤ (liftC ((Q j).coeff μ)).natDegree + (∏ a : Fin m, (Y a) ^ (μ a)).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ e + d * s := Nat.add_le_add h1 h2
      _ = d * s + e := Nat.add_comm _ _
  -- Reindex equations and variables to `Fin R_num` and `Fin M_num`, then apply `hK`
  let eqIdx : Fin R_num ≃ Fin r × Fin (d * s + e + 1) := finProdFinEquiv.symm
  let varIdx : Fin m × Fin (s + 1) ≃ Fin M_num := finProdFinEquiv
  let eqs : Fin R_num → MvPolynomial (Fin M_num) K := fun idx =>
    MvPolynomial.rename varIdx ((Rpoly (eqIdx idx).1).coeff (eqIdx idx).2.val)
  have heqs_hom : ∀ idx, (eqs idx).IsHomogeneous d := by
    intro idx μ hμ
    set p := (Rpoly (eqIdx idx).1).coeff (eqIdx idx).2.val
    have hp : p.IsHomogeneous d := hRpoly_hom (eqIdx idx).1 (eqIdx idx).2.val
    have hsum : eqs idx =
        ∑ ν ∈ p.support, MvPolynomial.monomial (Finsupp.mapDomain varIdx ν) (p.coeff ν) := by
      change MvPolynomial.rename varIdx p = _
      conv_lhs => rw [MvPolynomial.as_sum p]
      rw [map_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [MvPolynomial.rename_monomial]
    rw [hsum, MvPolynomial.coeff_sum] at hμ
    obtain ⟨ν, hν, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
    rw [MvPolynomial.coeff_monomial] at hne
    have hνμ : Finsupp.mapDomain varIdx ν = μ := by
      by_contra h
      exact hne (if_neg h)
    subst hνμ
    have hdeg := hp (MvPolynomial.mem_support_iff.mp hν)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype] at hdeg ⊢
    · simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg ⊢
      rw [← hdeg]
      refine (Fintype.sum_equiv varIdx _ _ fun x => ?_).symm
      rw [Finsupp.mapDomain_apply varIdx.injective]
    · intro i; simp
    · intro i; simp
  obtain ⟨y0, hy0_ne, hy0⟩ := hK R_num M_num d hd hRM eqs heqs_hom
  let y : Fin m × Fin (s + 1) → K := fun p => y0 (varIdx p)
  have hy_ne : y ≠ 0 := by
    intro h0; apply hy0_ne; ext i
    have := congrFun h0 (varIdx.symm i)
    simpa [y] using this
  have hy_zero : ∀ j (ℓ : ℕ), MvPolynomial.eval y ((Rpoly j).coeff ℓ) = 0 := by
    intro j ℓ
    by_cases hℓ : ℓ < d * s + e + 1
    · have h := hy0 (eqIdx.symm (j, ⟨ℓ, hℓ⟩))
      simp only [eqs, Equiv.apply_symm_apply, MvPolynomial.eval_rename] at h
      exact h
    · have hcoeff0 : (Rpoly j).coeff ℓ = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hRpoly_deg j) (by omega))
      rw [hcoeff0, map_zero]
  -- Define polynomial solution `x_poly a = ∑ k, y(a, k) t^k ∈ K[X]`
  let x_poly : Fin m → K[X] := fun a => ∑ k : Fin (s + 1), Polynomial.monomial k.val (y (a, k))
  have hx_poly_ne : x_poly ≠ 0 := by
    intro h0
    apply hy_ne
    ext ⟨a, k⟩
    have ha0 := congrFun h0 a
    have hc := congrArg (fun p : K[X] => p.coeff k.val) ha0
    simp only [x_poly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial] at hc
    rw [Finset.sum_eq_single k] at hc
    · simpa using hc
    · intro k' _ hk'
      have hne : k'.val ≠ k.val := fun h => hk' (Fin.ext h)
      simp [hne]
    · intro h; exact (h (Finset.mem_univ k)).elim
  -- Verify `MvPolynomial.eval x_poly (Q j) = 0`
  have hQ_eval : ∀ j, MvPolynomial.eval x_poly (Q j) = 0 := by
    intro j
    have hmap : Polynomial.map (MvPolynomial.eval y) (Rpoly j) = MvPolynomial.eval x_poly (Q j) := by
      dsimp only [Rpoly]
      have hcomp : (Polynomial.mapRingHom (MvPolynomial.eval y)).comp
          (MvPolynomial.eval₂Hom liftC Y) = MvPolynomial.eval x_poly := by
        apply MvPolynomial.ringHom_ext
        · intro p
          simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, MvPolynomial.eval_C, liftC,
            Polynomial.coe_mapRingHom, Polynomial.map_map]
          have hce : (MvPolynomial.eval y).comp MvPolynomial.C = RingHom.id K := by
            ext c; simp
          rw [hce, Polynomial.map_id]
        · intro a
          simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X,
            Polynomial.coe_mapRingHom, Y, x_poly, Polynomial.map_sum, Polynomial.map_monomial,
            MvPolynomial.eval_X]
      exact congrFun (congrArg DFunLike.coe hcomp) (Q j)
    rw [← hmap]
    ext ℓ
    simp [Polynomial.coeff_map, hy_zero j ℓ]
  -- Embed into `RatFunc K`
  let x : Fin m → RatFunc K := fun a => algebraMap K[X] (RatFunc K) (x_poly a)
  refine ⟨x, ?_, ?_⟩
  · intro h0
    apply hx_poly_ne
    funext a
    exact hinj (by simpa [x] using congrFun h0 a)
  · intro j
    have hden_ne : algebraMap K[X] (RatFunc K) den ≠ 0 := by
      intro h; exact hden (hinj (by simpa using h))
    apply mul_left_cancel₀ hden_ne
    rw [mul_zero]
    have hmapQ : MvPolynomial.map (algebraMap K[X] (RatFunc K)) (Q j) =
        MvPolynomial.C (algebraMap K[X] (RatFunc K) den) * P j := by
      ext μ
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul]
      exact hQ j μ
    have hev : MvPolynomial.eval x (MvPolynomial.map (algebraMap K[X] (RatFunc K)) (Q j)) = 0 := by
      have hcomp : (MvPolynomial.eval x).comp (MvPolynomial.map (algebraMap K[X] (RatFunc K))) =
          (algebraMap K[X] (RatFunc K)).comp (MvPolynomial.eval x_poly) := by
        apply MvPolynomial.ringHom_ext
        · intro p; simp
        · intro a; simp [x]
      have heq := congrFun (congrArg DFunLike.coe hcomp) (Q j)
      simp only [RingHom.comp_apply] at heq
      rw [heq, hQ_eval j, map_zero]
    rw [hmapQ, map_mul, MvPolynomial.eval_C] at hev
    exact hev

private lemma mk'_eq_div_field {R F : Type*} [CommRing R] [IsDomain R] [Field F]
    [Algebra R F] [IsFractionRing R F] (p : R) (q : nonZeroDivisors R) :
    IsLocalization.mk' F p q = algebraMap R F p / algebraMap R F (q : R) := by
  have hq : algebraMap R F (q : R) ≠ 0 :=
    fun h => nonZeroDivisors.ne_zero q.2 (IsFractionRing.injective R F (h.trans (map_zero _).symm))
  rw [eq_div_iff hq, mul_comm]
  exact IsLocalization.mk'_spec' F p q

/-- Ring equivalence `MvRatFunc (Fin (n + 1)) K ≃+* RatFunc (MvRatFunc (Fin n) K)`. -/
private noncomputable def mvRatFuncSuccEquiv (n : ℕ) (K : Type*) [Field K] :
    MvRatFunc (Fin (n + 1)) K ≃+* RatFunc (MvRatFunc (Fin n) K) := by
  let ePoly : MvPolynomial (Fin (n + 1)) K ≃+* Polynomial (MvPolynomial (Fin n) K) :=
    MvPolynomial.finSuccEquiv K n
  let toRat : MvPolynomial (Fin (n + 1)) K →+* RatFunc (MvRatFunc (Fin n) K) :=
    ((algebraMap (Polynomial (MvRatFunc (Fin n) K)) (RatFunc (MvRatFunc (Fin n) K))).comp
      (Polynomial.mapRingHom (algebraMap (MvPolynomial (Fin n) K) (MvRatFunc (Fin n) K)))).comp
      ePoly.toRingHom
  have htoRat_inj : Function.Injective toRat := by
    have h1 : Function.Injective (algebraMap (Polynomial (MvRatFunc (Fin n) K))
        (RatFunc (MvRatFunc (Fin n) K))) := IsFractionRing.injective _ _
    have h2 : Function.Injective (Polynomial.mapRingHom
        (algebraMap (MvPolynomial (Fin n) K) (MvRatFunc (Fin n) K))) :=
      Polynomial.map_injective _ (IsFractionRing.injective _ _)
    exact h1.comp (h2.comp ePoly.injective)
  have hunit : ∀ s : nonZeroDivisors (MvPolynomial (Fin (n + 1)) K), IsUnit (toRat s) := fun s =>
    isUnit_iff_ne_zero.mpr fun h0 =>
      nonZeroDivisors.ne_zero s.2 (htoRat_inj (by simpa using h0))
  let φ : MvRatFunc (Fin (n + 1)) K →+* RatFunc (MvRatFunc (Fin n) K) :=
    IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (Fin (n + 1)) K)) hunit
  have hφ_inj : Function.Injective φ := φ.injective
  have hφ_surj : Function.Surjective φ := by
    intro z
    obtain ⟨⟨p, q⟩, rfl⟩ :=
      IsLocalization.mk'_surjective (nonZeroDivisors (Polynomial (MvRatFunc (Fin n) K))) z
    have hq_ne : (q : Polynomial (MvRatFunc (Fin n) K)) ≠ 0 := nonZeroDivisors.ne_zero q.2
    -- Clear denominators of coefficients of `p` and `q` in `MvRatFunc (Fin n) K`
    have hclear : ∀ (f : Polynomial (MvRatFunc (Fin n) K)),
        ∃ (d : MvPolynomial (Fin n) K) (f₀ : Polynomial (MvPolynomial (Fin n) K)),
          d ≠ 0 ∧ Polynomial.map (algebraMap _ _) f₀ = Polynomial.C (algebraMap _ _ d) * f := by
      intro f
      have hrep : ∀ k : ℕ, ∃ (num : MvPolynomial (Fin n) K)
          (den : nonZeroDivisors (MvPolynomial (Fin n) K)),
          algebraMap _ (MvRatFunc (Fin n) K) (den : MvPolynomial (Fin n) K) * f.coeff k =
            algebraMap _ (MvRatFunc (Fin n) K) num := by
        intro k
        obtain ⟨⟨num, den⟩, h⟩ :=
          IsLocalization.mk'_surjective (nonZeroDivisors (MvPolynomial (Fin n) K)) (f.coeff k)
        refine ⟨num, den, ?_⟩
        rw [← h]; dsimp only
        exact IsLocalization.mk'_spec' (MvRatFunc (Fin n) K) num den
      choose num den hspec using hrep
      let d : MvPolynomial (Fin n) K := ∏ k ∈ f.support, (den k : MvPolynomial (Fin n) K)
      have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => nonZeroDivisors.ne_zero (den k).2
      let f₀ : Polynomial (MvPolynomial (Fin n) K) :=
        ∑ k ∈ f.support, Polynomial.monomial k
          ((∏ j ∈ f.support.erase k, (den j : MvPolynomial (Fin n) K)) * num k)
      refine ⟨d, f₀, hd, ?_⟩
      ext k
      rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
      by_cases hk : k ∈ f.support
      · have hcoeff : f₀.coeff k =
            (∏ j ∈ f.support.erase k, (den j : MvPolynomial (Fin n) K)) * num k := by
          dsimp only [f₀]
          rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
          · simp
          · intro j _ hj; simp [Polynomial.coeff_monomial, hj]
          · intro h; exact (h hk).elim
        rw [hcoeff, map_mul, ← hspec k]
        have hprod : d = (∏ j ∈ f.support.erase k, (den j : MvPolynomial (Fin n) K)) *
            (den k : MvPolynomial (Fin n) K) := by
          dsimp only [d]
          rw [mul_comm, Finset.mul_prod_erase f.support (fun j => (den j : MvPolynomial (Fin n) K)) hk]
        rw [hprod, map_mul, mul_assoc]
      · have hf0 : f.coeff k = 0 := Polynomial.notMem_support_iff.mp hk
        have hf₀0 : f₀.coeff k = 0 := by
          dsimp only [f₀]
          rw [Polynomial.finsetSum_coeff]
          refine Finset.sum_eq_zero fun j hj => ?_
          have hne : j ≠ k := fun h => hk (h ▸ hj)
          simp [Polynomial.coeff_monomial, hne]
        simp [hf0, hf₀0]
    obtain ⟨dp, p₀, hdp, hp₀⟩ := hclear p
    obtain ⟨dq, q₀, hdq, hq₀⟩ := hclear q
    let P₁ : MvPolynomial (Fin (n + 1)) K := ePoly.symm (Polynomial.C dq * p₀)
    let Q₁ : MvPolynomial (Fin (n + 1)) K := ePoly.symm (Polynomial.C dp * q₀)
    have hinjM : Function.Injective (algebraMap (MvPolynomial (Fin n) K) (MvRatFunc (Fin n) K)) :=
      IsFractionRing.injective (MvPolynomial (Fin n) K) (MvRatFunc (Fin n) K)
    have hinjP : Function.Injective (algebraMap (Polynomial (MvRatFunc (Fin n) K))
        (RatFunc (MvRatFunc (Fin n) K))) :=
      IsFractionRing.injective (Polynomial (MvRatFunc (Fin n) K)) (RatFunc (MvRatFunc (Fin n) K))
    have hq₀_ne : q₀ ≠ 0 := by
      intro h0
      rw [h0, Polynomial.map_zero] at hq₀
      have hcdq : Polynomial.C (algebraMap (MvPolynomial (Fin n) K) (MvRatFunc (Fin n) K) dq) ≠ 0 :=
        Polynomial.C_ne_zero.mpr fun h => hdq (hinjM (h.trans (map_zero _).symm))
      exact hq_ne ((mul_eq_zero.mp hq₀.symm).resolve_left hcdq)
    have hQ₁_ne : Q₁ ≠ 0 := by
      intro h0
      have h1 : Polynomial.C dp * q₀ = 0 := ePoly.symm.injective (by simpa [Q₁] using h0)
      have hcdp : Polynomial.C dp ≠ 0 := Polynomial.C_ne_zero.mpr hdp
      exact hq₀_ne ((mul_eq_zero.mp h1).resolve_left hcdp)
    refine ⟨algebraMap _ _ P₁ / algebraMap _ _ Q₁, ?_⟩
    rw [map_div₀]
    have hφP : φ (algebraMap _ _ P₁) = toRat P₁ := IsLocalization.lift_eq _ P₁
    have hφQ : φ (algebraMap _ _ Q₁) = toRat Q₁ := IsLocalization.lift_eq _ Q₁
    rw [hφP, hφQ]
    simp only [toRat, RingHom.comp_apply, P₁, Q₁, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply, Polynomial.coe_mapRingHom,
      Polynomial.map_mul, Polynomial.map_C, hp₀, hq₀]
    let fM := algebraMap (MvPolynomial (Fin n) K) (MvRatFunc (Fin n) K)
    let fP := algebraMap (Polynomial (MvRatFunc (Fin n) K)) (RatFunc (MvRatFunc (Fin n) K))
    have hdpdq : fP (Polynomial.C (fM dq) * Polynomial.C (fM dp)) ≠ 0 := by
      intro h0
      have h1 : Polynomial.C (fM dq) * Polynomial.C (fM dp) = 0 :=
        hinjP (h0.trans (map_zero _).symm)
      rcases mul_eq_zero.mp h1 with h | h
      · exact hdq (hinjM ((Polynomial.C_eq_zero.mp h).trans (map_zero _).symm))
      · exact hdp (hinjM ((Polynomial.C_eq_zero.mp h).trans (map_zero _).symm))
    rw [mk'_eq_div_field]
    simp only [map_mul]
    have hcomm : fP (Polynomial.C (fM dp)) * fP (Polynomial.C (fM dq)) =
        fP (Polynomial.C (fM dq) * Polynomial.C (fM dp)) := by
      rw [map_mul, mul_comm]
    have hnum : fP (Polynomial.C (fM dq)) * (fP (Polynomial.C (fM dp)) * fP p) =
        fP (Polynomial.C (fM dq) * Polynomial.C (fM dp)) * fP p := by
      rw [map_mul, mul_assoc]
    have hden' : fP (Polynomial.C (fM dp)) * (fP (Polynomial.C (fM dq)) * fP q) =
        fP (Polynomial.C (fM dq) * Polynomial.C (fM dp)) * fP q := by
      rw [← mul_assoc, hcomm]
    change (fP (Polynomial.C (fM dq)) * (fP (Polynomial.C (fM dp)) * fP p)) /
        (fP (Polynomial.C (fM dp)) * (fP (Polynomial.C (fM dq)) * fP q)) = fP p / fP q
    rw [hnum, hden', mul_div_mul_left _ _ hdpdq]
  exact RingEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩

/-- Tsen-Lang theorem: `MvRatFunc (Fin n) ℂ` is a `C_n` field for every `n : ℕ`. -/
private theorem q22 : ∀ n : ℕ, IsCiField n (MvRatFunc (Fin n) ℂ)
  | 0 => by
    let e0 : MvPolynomial (Fin 0) ℂ ≃+* ℂ := MvPolynomial.isEmptyRingEquiv ℂ (Fin 0)
    let φ : MvRatFunc (Fin 0) ℂ →+* ℂ :=
      IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (Fin 0) ℂ)) (g := e0.toRingHom)
        fun s => isUnit_iff_ne_zero.mpr fun h0 =>
          nonZeroDivisors.ne_zero s.2 (e0.injective (h0.trans (map_zero _).symm))
    have hsurj : Function.Surjective φ := fun c =>
      ⟨algebraMap _ _ (e0.symm c), by simp [φ]⟩
    let e : MvRatFunc (Fin 0) ℂ ≃+* ℂ := RingEquiv.ofBijective φ ⟨φ.injective, hsurj⟩
    exact isCiField_transfer e.symm isCiField_zero_complex
  | n + 1 =>
    isCiField_transfer (mvRatFuncSuccEquiv n ℂ).symm
      (isCiField_ratFunc (q22 n))

/-- Every `(2 ^ n + 1)`-dimensional diagonal quadratic form over a `C_n` field is isotropic. -/
private lemma isotropic_of_isCiField {n : ℕ} {K : Type*} [Field K] (hK : IsCiField n K)
    (d : Fin (2 ^ n + 1) → K) : q19 d := by
  let Q : MvPolynomial (Fin (2 ^ n + 1)) K :=
    ∑ i : Fin (2 ^ n + 1), MvPolynomial.C (d i) * MvPolynomial.X i ^ 2
  have hQ_hom : Q.IsHomogeneous 2 := by
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
    have h1 : (MvPolynomial.C (d i) : MvPolynomial (Fin (2 ^ n + 1)) K).IsHomogeneous 0 :=
      MvPolynomial.isHomogeneous_C _ _
    have h2 : ((MvPolynomial.X i : MvPolynomial (Fin (2 ^ n + 1)) K) ^ 2).IsHomogeneous 2 := by
      simpa using (MvPolynomial.isHomogeneous_X K i).pow 2
    simpa [zero_add] using h1.mul h2
  have hlt : 1 * 2 ^ n < 2 ^ n + 1 := by simp
  obtain ⟨x, hx0, hx⟩ := hK 1 (2 ^ n + 1) 2 (by norm_num) hlt (fun _ => Q) (fun _ => hQ_hom)
  refine ⟨x, hx0, ?_⟩
  have h0 := hx 0
  simpa [Q, q6] using h0

end TsenLang

/- ## Section 4: `MvRatFunc (Fin n) ℝ` Formally Real and Complexification -/

section RealComplexRatFunc

private lemma real_poly_eq_zero_of_eval_eq_zero (p : ℝ[X]) (h : ∀ x : ℝ, p.eval x = 0) : p = 0 := by
  by_contra hp
  have hsub : (Finset.range (p.natDegree + 1)).image (fun n : ℕ => (n : ℝ)) ⊆ p.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
    exact h x
  have hcard : p.natDegree + 1 ≤ p.roots.toFinset.card := by
    calc p.natDegree + 1 = (Finset.range (p.natDegree + 1)).card := (Finset.card_range _).symm
      _ = ((Finset.range (p.natDegree + 1)).image (fun n : ℕ => (n : ℝ))).card :=
          (Finset.card_image_of_injective _ Nat.cast_injective).symm
      _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
  have hle : p.roots.toFinset.card ≤ p.natDegree :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' p)
  omega

private lemma q17 :
    ∀ {k : ℕ} (p : MvPolynomial (Fin k) ℝ), (∀ x : Fin k → ℝ, MvPolynomial.eval x p = 0) → p = 0
  | 0, p, h => by
    have h0 := h Fin.elim0
    have hp : p = MvPolynomial.C (MvPolynomial.eval Fin.elim0 p) := by
      ext m
      have hm : m = 0 := Finsupp.ext fun i => i.elim0
      subst hm
      rw [MvPolynomial.coeff_C, if_pos rfl, MvPolynomial.eval_eq']
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; exact (hb (Finsupp.ext fun i => i.elim0)).elim
      · intro hb; simp [MvPolynomial.notMem_support_iff.mp hb]
    rw [hp, h0, map_zero]
  | k + 1, p, h => by
    let q : Polynomial (MvPolynomial (Fin k) ℝ) := MvPolynomial.finSuccEquiv ℝ k p
    have hq0 : q = 0 := by
      refine Polynomial.ext fun d => ?_
      rw [Polynomial.coeff_zero]
      apply q17 (q.coeff d)
      intro y
      let r : ℝ[X] := q.map (MvPolynomial.eval y)
      have hr : ∀ t : ℝ, r.eval t = 0 := by
        intro t
        have hev : r.eval t = MvPolynomial.eval (Fin.cons t y) p := by
          have hcomp : ((Polynomial.evalRingHom t).comp
              (Polynomial.mapRingHom (MvPolynomial.eval y))).comp
              (MvPolynomial.finSuccEquiv ℝ k).toRingHom =
              MvPolynomial.eval (Fin.cons t y) := by
            apply MvPolynomial.ringHom_ext
            · intro c
              have hC : (MvPolynomial.finSuccEquiv ℝ k) (MvPolynomial.C c) =
                  Polynomial.C (MvPolynomial.C c) := by
                rw [← MvPolynomial.algebraMap_eq, (MvPolynomial.finSuccEquiv ℝ k).commutes c,
                  IsScalarTower.algebraMap_apply ℝ (MvPolynomial (Fin k) ℝ)
                    (Polynomial (MvPolynomial (Fin k) ℝ)),
                  Polynomial.algebraMap_eq, MvPolynomial.algebraMap_eq]
              simp [hC]
            · intro i
              refine Fin.cases ?_ ?_ i
              · simp [MvPolynomial.finSuccEquiv_X_zero]
              · intro j; simp [MvPolynomial.finSuccEquiv_X_succ]
          exact congrFun (congrArg DFunLike.coe hcomp) p
        rw [hev]
        exact h (Fin.cons t y)
      have hr0 := real_poly_eq_zero_of_eval_eq_zero r hr
      have := congrArg (fun f : ℝ[X] => f.coeff d) hr0
      simpa [r, Polynomial.coeff_map] using this
    exact (MvPolynomial.finSuccEquiv ℝ k).injective (by simpa [q] using hq0)

private lemma clear_denom_tuple {R : Type*} [CommRing R] [IsDomain R] {m : ℕ}
    (v : Fin m → FractionRing R) :
    ∃ (d : R) (p : Fin m → R), d ≠ 0 ∧
      ∀ i, algebraMap R (FractionRing R) d * v i = algebraMap R (FractionRing R) (p i) := by
  have hrep : ∀ i : Fin m, ∃ (n : R) (den : nonZeroDivisors R),
      algebraMap R (FractionRing R) (den : R) * v i = algebraMap R (FractionRing R) n := by
    intro i
    obtain ⟨⟨n, den⟩, h⟩ := IsLocalization.mk'_surjective (nonZeroDivisors R) (v i)
    refine ⟨n, den, ?_⟩
    rw [← h]; dsimp only
    exact IsLocalization.mk'_spec' (FractionRing R) n den
  choose num den hspec using hrep
  refine ⟨∏ j : Fin m, (den j : R),
    fun i => (∏ j ∈ univ.erase i, (den j : R)) * num i, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun j _ => nonZeroDivisors.ne_zero (den j).2
  · intro i
    have hprod : (∏ j : Fin m, (den j : R)) =
        (∏ j ∈ univ.erase i, (den j : R)) * (den i : R) := by
      rw [mul_comm, Finset.mul_prod_erase Finset.univ (fun j => (den j : R)) (Finset.mem_univ i)]
    rw [hprod, map_mul, mul_assoc, hspec i, ← map_mul]

/-- `MvRatFunc (Fin n) ℝ` is formally real. -/
private lemma mvRatFunc_real_formally_real (n : ℕ) (m : ℕ)
    (v : Fin m → MvRatFunc (Fin n) ℝ) (hv : ∑ i, v i ^ 2 = 0) : ∀ i, v i = 0 := by
  obtain ⟨d, p, hd, hp⟩ := clear_denom_tuple v
  have hinjR : Function.Injective (algebraMap (MvPolynomial (Fin n) ℝ) (MvRatFunc (Fin n) ℝ)) :=
    IsFractionRing.injective (MvPolynomial (Fin n) ℝ) (MvRatFunc (Fin n) ℝ)
  have hsum_poly : ∑ i : Fin m, p i ^ 2 = 0 := by
    apply hinjR
    rw [map_sum, map_zero]
    have hmul : algebraMap (MvPolynomial (Fin n) ℝ) (MvRatFunc (Fin n) ℝ) d ^ 2 *
        ∑ i : Fin m, v i ^ 2 = 0 := by rw [hv, mul_zero]
    rw [Finset.mul_sum] at hmul
    convert hmul using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_pow, ← hp i, mul_pow]
  intro i
  have hpi0 : p i = 0 := by
    apply q17
    intro x
    have hx : ∑ j : Fin m, (MvPolynomial.eval x (p j)) ^ 2 = 0 := by
      have := congrArg (MvPolynomial.eval x) hsum_poly
      simpa [map_sum, map_pow] using this
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp hx i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hsq
  have hdv := hp i
  rw [hpi0, map_zero] at hdv
  have hd_ne : algebraMap (MvPolynomial (Fin n) ℝ) (MvRatFunc (Fin n) ℝ) d ≠ 0 :=
    fun h => hd (hinjR (h.trans (map_zero _).symm))
  exact (mul_eq_zero.mp hdv).resolve_left hd_ne

/-- Canonical embedding `MvRatFunc (Fin n) ℝ →+* MvRatFunc (Fin n) ℂ`. -/
private noncomputable def q11 (n : ℕ) :
    MvRatFunc (Fin n) ℝ →+* MvRatFunc (Fin n) ℂ :=
  IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (Fin n) ℝ))
    (g := (algebraMap (MvPolynomial (Fin n) ℂ) (MvRatFunc (Fin n) ℂ)).comp
      (MvPolynomial.map (algebraMap ℝ ℂ))) fun s =>
    isUnit_iff_ne_zero.mpr fun h0 => by
      have hinjC : Function.Injective (algebraMap (MvPolynomial (Fin n) ℂ) (MvRatFunc (Fin n) ℂ)) :=
        IsFractionRing.injective (MvPolynomial (Fin n) ℂ) (MvRatFunc (Fin n) ℂ)
      have h1 : MvPolynomial.map (algebraMap ℝ ℂ) (s : MvPolynomial (Fin n) ℝ) = 0 :=
        hinjC (h0.trans (map_zero _).symm)
      have h2 : (s : MvPolynomial (Fin n) ℝ) = 0 :=
        MvPolynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
          (h1.trans (map_zero _).symm)
      exact nonZeroDivisors.ne_zero s.2 h2

private noncomputable def ratI (n : ℕ) : MvRatFunc (Fin n) ℂ :=
  algebraMap (MvPolynomial (Fin n) ℂ) (MvRatFunc (Fin n) ℂ) (MvPolynomial.C Complex.I)

private lemma ratI_sq (n : ℕ) : ratI n ^ 2 = -1 := by
  dsimp only [ratI]
  rw [← map_pow, ← map_pow, Complex.I_sq, map_neg, map_one, map_neg, map_one]

private lemma q16 (n : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    q11 n (algebraMap _ _ p) =
      algebraMap (MvPolynomial (Fin n) ℂ) (MvRatFunc (Fin n) ℂ)
        (MvPolynomial.map (algebraMap ℝ ℂ) p) :=
  IsLocalization.lift_eq _ p

private lemma realToComplexRat_indep (n : ℕ) (x y : MvRatFunc (Fin n) ℝ)
    (h : q11 n x + ratI n * q11 n y = 0) : x = 0 ∧ y = 0 := by
  obtain ⟨d, p, hd, hp⟩ := clear_denom_tuple ![x, y]
  have hinjR : Function.Injective (algebraMap (MvPolynomial (Fin n) ℝ) (MvRatFunc (Fin n) ℝ)) :=
    IsFractionRing.injective (MvPolynomial (Fin n) ℝ) (MvRatFunc (Fin n) ℝ)
  have hinjC : Function.Injective (algebraMap (MvPolynomial (Fin n) ℂ) (MvRatFunc (Fin n) ℂ)) :=
    IsFractionRing.injective (MvPolynomial (Fin n) ℂ) (MvRatFunc (Fin n) ℂ)
  have hx := hp 0
  have hy := hp 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hx hy
  have hmul : q11 n (algebraMap _ _ d * x) +
      ratI n * q11 n (algebraMap _ _ d * y) = 0 := by
    rw [map_mul, map_mul]
    linear_combination q11 n (algebraMap _ _ d) * h
  rw [hx, hy, q16, q16] at hmul
  dsimp only [ratI] at hmul
  rw [← map_mul, ← map_add] at hmul
  have hpoly0 : MvPolynomial.map (algebraMap ℝ ℂ) (p 0) +
      MvPolynomial.C Complex.I * MvPolynomial.map (algebraMap ℝ ℂ) (p 1) = 0 :=
    hinjC (hmul.trans (map_zero _).symm)
  have hp0 : p 0 = 0 ∧ p 1 = 0 := by
    constructor <;> ext μ
    · have hc := congrArg (fun f => (MvPolynomial.coeff μ f).re) hpoly0
      simpa [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map] using hc
    · have hc := congrArg (fun f => (MvPolynomial.coeff μ f).im) hpoly0
      simpa [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map] using hc
  have hd_real : algebraMap (MvPolynomial (Fin n) ℝ) (MvRatFunc (Fin n) ℝ) d ≠ 0 :=
    fun h0 => hd (hinjR (h0.trans (map_zero _).symm))
  rw [hp0.1, map_zero] at hx
  rw [hp0.2, map_zero] at hy
  exact ⟨(mul_eq_zero.mp hx).resolve_left hd_real, (mul_eq_zero.mp hy).resolve_left hd_real⟩

private noncomputable def rePoly {n : ℕ} (p : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) ℝ :=
  ∑ μ ∈ p.support, MvPolynomial.monomial μ (p.coeff μ).re

private noncomputable def imPoly {n : ℕ} (p : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin n) ℝ :=
  ∑ μ ∈ p.support, MvPolynomial.monomial μ (p.coeff μ).im

private lemma rePoly_coeff {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (μ : Fin n →₀ ℕ) :
    (rePoly p).coeff μ = (p.coeff μ).re := by
  dsimp only [rePoly]
  rw [MvPolynomial.coeff_sum]
  by_cases hμ : μ ∈ p.support
  · rw [Finset.sum_eq_single μ]
    · simp
    · intro ν _ hν; simp [MvPolynomial.coeff_monomial, hν]
    · intro h; exact (h hμ).elim
  · rw [MvPolynomial.notMem_support_iff.mp hμ, Complex.zero_re]
    refine Finset.sum_eq_zero fun ν hν => ?_
    have hne : ν ≠ μ := fun h => hμ (h ▸ hν)
    simp [MvPolynomial.coeff_monomial, hne]

private lemma imPoly_coeff {n : ℕ} (p : MvPolynomial (Fin n) ℂ) (μ : Fin n →₀ ℕ) :
    (imPoly p).coeff μ = (p.coeff μ).im := by
  dsimp only [imPoly]
  rw [MvPolynomial.coeff_sum]
  by_cases hμ : μ ∈ p.support
  · rw [Finset.sum_eq_single μ]
    · simp
    · intro ν _ hν; simp [MvPolynomial.coeff_monomial, hν]
    · intro h; exact (h hμ).elim
  · rw [MvPolynomial.notMem_support_iff.mp hμ, Complex.zero_im]
    refine Finset.sum_eq_zero fun ν hν => ?_
    have hne : ν ≠ μ := fun h => hμ (h ▸ hν)
    simp [MvPolynomial.coeff_monomial, hne]

private lemma mvPoly_complex_decomp {n : ℕ} (p : MvPolynomial (Fin n) ℂ) :
    p = MvPolynomial.map (algebraMap ℝ ℂ) (rePoly p) +
      MvPolynomial.C Complex.I * MvPolynomial.map (algebraMap ℝ ℂ) (imPoly p) := by
  ext μ
  rw [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map,
    MvPolynomial.coeff_map, rePoly_coeff, imPoly_coeff]
  apply Complex.ext <;> simp

private lemma realToComplexRat_span (n : ℕ) (z : MvRatFunc (Fin n) ℂ) :
    ∃ x y : MvRatFunc (Fin n) ℝ, z = q11 n x + ratI n * q11 n y := by
  obtain ⟨⟨p, q⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (nonZeroDivisors (MvPolynomial (Fin n) ℂ)) z
  let conj : MvPolynomial (Fin n) ℂ →+* MvPolynomial (Fin n) ℂ :=
    MvPolynomial.map (starRingEnd ℂ)
  let q' : MvPolynomial (Fin n) ℂ := conj q
  have hq_ne : (q : MvPolynomial (Fin n) ℂ) ≠ 0 := nonZeroDivisors.ne_zero q.2
  have hq'_ne : q' ≠ 0 := fun h0 =>
    hq_ne (MvPolynomial.map_injective (starRingEnd ℂ) (starRingEnd ℂ).injective (by simpa [q', conj] using h0))
  let denomC : MvPolynomial (Fin n) ℂ := (q : MvPolynomial (Fin n) ℂ) * q'
  have hdenomC_ne : denomC ≠ 0 := mul_ne_zero hq_ne hq'_ne
  have hconj_denom : conj denomC = denomC := by
    dsimp only [denomC, q']
    rw [map_mul]
    have hinv : conj (conj q) = q := by
      ext μ; simp [conj, MvPolynomial.coeff_map]
    rw [hinv, mul_comm]
  have him0 : imPoly denomC = 0 := by
    ext μ
    rw [imPoly_coeff, MvPolynomial.coeff_zero]
    have hc := congrArg (MvPolynomial.coeff μ) hconj_denom
    simp only [conj, MvPolynomial.coeff_map] at hc
    have him := congrArg Complex.im hc
    simp only [Complex.conj_im] at him
    linarith
  have hdenom_eq : denomC = MvPolynomial.map (algebraMap ℝ ℂ) (rePoly denomC) := by
    conv_lhs => rw [mvPoly_complex_decomp denomC]
    rw [him0, map_zero, mul_zero, add_zero]
  have hre_ne : rePoly denomC ≠ 0 := by
    intro h0; rw [h0, map_zero] at hdenom_eq; exact hdenomC_ne hdenom_eq
  let numC : MvPolynomial (Fin n) ℂ := p * q'
  let rx : MvRatFunc (Fin n) ℝ := algebraMap _ _ (rePoly numC) / algebraMap _ _ (rePoly denomC)
  let ry : MvRatFunc (Fin n) ℝ := algebraMap _ _ (imPoly numC) / algebraMap _ _ (rePoly denomC)
  refine ⟨rx, ry, ?_⟩
  dsimp only
  rw [mk'_eq_div_field]
  simp only [rx, ry, map_div₀, q16]
  dsimp only [ratI]
  rw [← hdenom_eq]
  have hinjC : Function.Injective (algebraMap (MvPolynomial (Fin n) ℂ) (MvRatFunc (Fin n) ℂ)) :=
    IsFractionRing.injective (MvPolynomial (Fin n) ℂ) (MvRatFunc (Fin n) ℂ)
  let fC := algebraMap (MvPolynomial (Fin n) ℂ) (MvRatFunc (Fin n) ℂ)
  have hq'_rat : fC q' ≠ 0 :=
    fun h0 => hq'_ne (hinjC (h0.trans (map_zero _).symm))
  have hnum_decomp : fC numC =
      fC (MvPolynomial.map (algebraMap ℝ ℂ) (rePoly numC)) +
      fC (MvPolynomial.C Complex.I) *
        fC (MvPolynomial.map (algebraMap ℝ ℂ) (imPoly numC)) := by
    rw [← map_mul, ← map_add, ← mvPoly_complex_decomp numC]
  change fC p / fC (q : MvPolynomial (Fin n) ℂ) =
      fC (MvPolynomial.map (algebraMap ℝ ℂ) (rePoly numC)) / fC denomC +
      fC (MvPolynomial.C Complex.I) *
        (fC (MvPolynomial.map (algebraMap ℝ ℂ) (imPoly numC)) / fC denomC)
  calc fC p / fC (q : MvPolynomial (Fin n) ℂ)
      = (fC p * fC q') / (fC (q : MvPolynomial (Fin n) ℂ) * fC q') :=
        (mul_div_mul_right _ _ hq'_rat).symm
    _ = fC numC / fC denomC := by
        simp only [numC, denomC, map_mul]
    _ = fC (MvPolynomial.map (algebraMap ℝ ℂ) (rePoly numC)) / fC denomC +
        fC (MvPolynomial.C Complex.I) *
          (fC (MvPolynomial.map (algebraMap ℝ ℂ) (imPoly numC)) / fC denomC) := by
        rw [hnum_decomp, add_div, mul_div_assoc]

end RealComplexRatFunc

private lemma isSumSq_exists_length {R : Type*} [CommRing R] {a : R} (ha : IsSumSq a) :
    ∃ k : ℕ, IsSumSqOfLength k a := by
  induction ha with
  | zero => exact ⟨0, ⟨Fin.elim0, by simp⟩⟩
  | sq_add x _ ih =>
    obtain ⟨k, f, hf⟩ := ih
    refine ⟨k + 1, Fin.cons x f, ?_⟩
    rw [Fin.sum_univ_succ]
    simp [hf]

end PfisterUpperBound

theorem pfister_upper_real : ∀ n : ℕ, 2^n ∈ pythagorasBounds (MvRatFunc (Fin n) ℝ) := by
  intro n a ha
  by_cases ha0 : a = 0
  · exact ⟨fun _ => 0, by simp [ha0]⟩
  obtain ⟨k, hk⟩ := PfisterUpperBound.isSumSq_exists_length ha
  have hrep := PfisterUpperBound.pfister_theorem_2 n
    (PfisterUpperBound.mvRatFunc_real_formally_real n)
    (PfisterUpperBound.q11 n)
    (PfisterUpperBound.ratI n)
    (PfisterUpperBound.ratI_sq n)
    (PfisterUpperBound.realToComplexRat_span n)
    (PfisterUpperBound.realToComplexRat_indep n)
    (PfisterUpperBound.isotropic_of_isCiField (PfisterUpperBound.q22 n))
    k (fun _ => 1) (fun _ => one_ne_zero) a ha0 hk
  obtain ⟨v, hv⟩ := hrep
  let e : Fin (2 ^ n) ≃ (Fin n → Bool) := (Fintype.equivFinOfCardEq (by simp)).symm
  refine ⟨fun i => v (e i), ?_⟩
  rw [← hv]
  simp only [PfisterUpperBound.q6, PfisterUpperBound.q5, ite_self,
    Finset.prod_const_one, one_mul, sq]
  exact (Equiv.sum_comp e (fun s => v s * v s)).symm

namespace PfisterRows
open Polynomial
theorem real_half_level (n : ℕ) :
    2^(n+1)-1 ∉ pythagorasBounds (MvRatFunc (Fin (n+1)) ℝ) ↔
      let K := MvRatFunc (Fin n) ℝ
      ∃ (d : ℕ) (f : K[X]), 0 < d ∧ IsSumSq f ∧ f.natDegree = 2*d ∧ f.Monic ∧
      ∀ u : Fin (2^n-1) → K[X], (∀ i, (u i).natDegree < d) →
        let g := f - ∑ i, u i^2
        IsSumSq g →
        ∃ p q r : K[X], p.Monic ∧ Irreducible p ∧ q ≠ 0 ∧ g = q^2*(p*r) ∧ ¬p ∣ r ∧
          Even p.natDegree ∧ IsSumSqOfLength (2^n) (-1 : AdjoinRoot p) ∧
          ¬IsSumSqOfLength (2^n-1) (-1 : AdjoinRoot p) :=
  lower_level_test n (pfister_upper_real (n+1))
end PfisterRows
