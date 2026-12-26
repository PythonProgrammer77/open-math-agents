import FormalConjectures.Paper.PfisterPythagorasNumber
import Mathlib
/-!
# Quadratic relations and minimum length

If k summands are necessary over a field extending ℝ, then their
pairwise products (including squares) are linearly independent over ℝ.
Indeed, diagonalize a hypothetical real quadratic relation and move
the weights to the boundary of the nonnegative orthant.

For univariate polynomials of degree at most n+1 over a formally real
extension of ℝ, suppose the first polynomial vanishes at zero. The norm
needs all k squares over the fraction field iff every nonzero polynomial
reflection of degree ≤ n has image contained in no real homogeneous
quadric. The test uses 6n+3 samples per reflection and real quadratic
form, with infinitely many reflections and forms allowed. The converse
pins a Cassels descent at zero and divides the reflection vector by X.
See products_independent, quadric_iff and sampled_quadric_iff.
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

/-- A univariate real polynomial vanishing everywhere is zero. -/
lemma real_poly_eq_zero_of_eval_eq_zero (p : ℝ[X]) (h : ∀ x : ℝ, p.eval x = 0) : p = 0 := by
  by_contra hp
  have hcard : (Finset.range (p.natDegree + 1)).card ≤ p.roots.toFinset.card := by
    have hinj : Function.Injective (fun n : ℕ => (n : ℝ)) := Nat.cast_injective
    have hsub : (Finset.range (p.natDegree + 1)).image (fun n : ℕ => (n : ℝ)) ⊆ p.roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
      exact h x
    calc (Finset.range (p.natDegree + 1)).card
        = ((Finset.range (p.natDegree + 1)).image (fun n : ℕ => (n : ℝ))).card :=
          (Finset.card_image_of_injective _ hinj).symm
      _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
  have hle : p.roots.toFinset.card ≤ p.natDegree :=
    le_trans (Multiset.toFinset_card_le _) (Polynomial.card_roots' p)
  simp only [Finset.card_range] at hcard
  omega

/-- A multivariate real polynomial vanishing everywhere is zero. -/
lemma mvPoly_eq_zero_of_eval_eq_zero :
    ∀ {k : ℕ} (p : MvPolynomial (Fin k) ℝ), (∀ x : Fin k → ℝ, MvPolynomial.eval x p = 0) → p = 0
  | 0, p, h => by
    have h0 : MvPolynomial.eval (fun i : Fin 0 => i.elim0) p = 0 := h _
    have hp : p = MvPolynomial.C (MvPolynomial.eval (fun i : Fin 0 => i.elim0) p) := by
      ext m
      have hm : m = 0 := Finsupp.ext fun i => i.elim0
      subst hm
      rw [MvPolynomial.coeff_C, if_pos rfl, MvPolynomial.eval_eq']
      rw [Finset.sum_eq_single (0 : Fin 0 →₀ ℕ)]
      · simp
      · intro b _ hb
        exact (hb (Finsupp.ext fun i => i.elim0)).elim
      · intro hnot
        simp [MvPolynomial.notMem_support_iff.mp hnot]
    rw [hp, h0, map_zero]
  | k + 1, p, h => by
    let q : Polynomial (MvPolynomial (Fin k) ℝ) := MvPolynomial.finSuccEquiv ℝ k p
    have hq : q = 0 := by
      apply Polynomial.ext
      intro d
      simp only [Polynomial.coeff_zero]
      apply mvPoly_eq_zero_of_eval_eq_zero (q.coeff d)
      intro x
      have hmap : q.map (MvPolynomial.eval x) = 0 := by
        apply real_poly_eq_zero_of_eval_eq_zero
        intro t
        have hev : (q.map (MvPolynomial.eval x)).eval t = MvPolynomial.eval (Fin.cons t x) p := by
          exact (MvPolynomial.eval_eq_eval_mv_eval' x t p).symm
        rw [hev]
        exact h (Fin.cons t x)
      have hc := congr_arg (fun r : ℝ[X] => r.coeff d) hmap
      simpa [Polynomial.coeff_map] using hc
    exact (MvPolynomial.finSuccEquiv ℝ k).injective (by simpa [q] using hq)

/-- Sums of squares in `MvPolynomial (Fin k) ℝ` are anisotropic. -/
lemma anisotropic_mvPoly (k : ℕ) {m : ℕ} (p : Fin m → MvPolynomial (Fin k) ℝ)
    (h : ∑ i, p i ^ 2 = 0) : ∀ i, p i = 0 := by
  intro i
  apply mvPoly_eq_zero_of_eval_eq_zero
  intro x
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

lemma poly_bound (v : Fin (d+1) → K) :
    (∑ j, C (v j)*X^j.val : K[X]).natDegree ≤ d := by
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow];omega)

lemma pack (p : K[X]) (hp : p.natDegree ≤ d) :
    (∑ j : Fin (d+1), C (p.coeff j.val)*X^j.val : K[X]) = p := by
  rw [Fin.sum_univ_eq_sum_range (fun j => C (p.coeff j)*X^j)]
  exact (as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)).symm

lemma sample (v : Fin (d+1) → K) (t : K) :
    eval t (∑ j, C (v j)*X^j.val : K[X]) = ∑ j, v j*t^j.val := by
  simp [eval_finsetSum]

lemma sq_bound (p : Fin m → K[X]) (h : ∀ i, (p i).natDegree ≤ d) :
    (∑ i, p i ^ 2).natDegree ≤ 2*d := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  rw [natDegree_pow];gcongr;apply h

lemma samples_equal [CharZero K] {p : Fin m → K[X]} {q : Fin n → K[X]}
    (hp : ∀ i, (p i).natDegree ≤ d) (hq : ∀ i, (q i).natDegree ≤ d)
    (e : ∀ l : Fin (2*d+1), ∑ i, (eval (l.val:K) (p i))^2 = ∑ i, (eval (l.val:K) (q i))^2) :
    ∑ i, p i^2 = ∑ i, q i^2 := by
  have hi : Function.Injective (fun l : Fin (2*d+1) => (l.val:K)) :=
    fun _ _ g => Fin.ext (Nat.cast_injective (R:=K) g)
  apply eq_of_natDegree_lt_card_of_eval_eq _ _ hi
  · simpa only [eval_finsetSum,eval_pow] using e
  rw [Fintype.card_fin]
  exact Nat.lt_succ_of_le (max_le (sq_bound p hp) (sq_bound q hq))
end
end GramSamples

/- # Finite interpolation of squared norms -/
namespace GramSamples
open Finset Polynomial
noncomputable section
variable {K : Type*} [Field K] {m n d : ℕ}

lemma pin_value (han : ∀ {r : ℕ} (v : Fin r → K), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    (p : Fin m → K[X]) (u : Fin m → K) (t : K)
    (e : ∑ i, (eval t (p i))^2 = ∑ i, (u i)^2) :
    ∃ q : Fin m → K[X], ∑ i, (p i)^2 = ∑ i, (q i)^2 ∧ ∀ i, eval t (q i) = u i := by
  let v := fun i => eval t (p i) - u i
  let s := ∑ i, v i ^ 2
  by_cases z : s = 0
  · exact ⟨p,rfl,fun i => sub_eq_zero.mp (han v z i)⟩
  let A := ∑ i, C (v i)*p i
  let B := C (2/s)*A
  have ht : 2*eval t A = s := by
    change 2*eval t _ = ∑ i, _
    rw [eval_finsetSum,Finset.mul_sum]
    have k : ∑ i, 2*eval t (C (v i)*p i) =
        ∑ i, (v i^2+(eval t (p i))^2-u i^2) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [eval_mul,eval_C];unfold v;ring
    rw [k,Finset.sum_sub_distrib,Finset.sum_add_distrib,e,add_sub_cancel_right]
  have hb : eval t B = 1 := by
    rw [eval_mul,eval_C,div_mul_eq_mul_div,ht,div_self z]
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
  rw [eval_sub,eval_mul,hb,eval_C,one_mul]
  unfold v;ring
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

lemma compress_fraction
    (hc : ∀ p : Fin (m+1) → K[X], ∃ q : Fin m → K[X], ∑ i, p i^2 = ∑ i, q i^2)
    (u : Fin (m+1) → FractionRing K[X]) :
    IsSumSqOfLength m (∑ i, u i^2) := by
  obtain ⟨f,p,hf,e⟩ := clear_denom u
  obtain ⟨q,hq⟩ := hc p
  let ι := algebraMap K[X] (FractionRing K[X])
  have ne : ι f ≠ 0 := (map_ne_zero_iff ι (IsFractionRing.injective _ _)).mpr hf
  refine ⟨fun i => ι (q i)/ι f,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 ne)
  have eq := congrArg ι hq
  rw [map_sum,map_sum] at eq
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Eq.trans ?_ (eq.trans ?_)
  · exact Finset.sum_congr rfl (fun i _ => by rw [map_pow,← mul_pow,← e i])
  apply Finset.sum_congr rfl
  intro i _
  rw [map_pow];field_simp
end
end GramSamples

namespace PfisterRows
open Finset
variable {K : Type*} [Field K] {m : ℕ}
lemma div_sq {x a : K} (ha : a ≠ 0) (h : IsSumSqOfLength m (x*a^2)) :
    IsSumSqOfLength m x := by
  obtain ⟨v,hv⟩ := h
  refine ⟨fun i => v i/a,?_⟩
  simp only [div_mul_div_comm,← Finset.sum_div,← hv]
  rw [← sq,mul_div_cancel_right₀ _ (pow_ne_zero _ ha)]

end PfisterRows

/- # Quadratic relations among reflected coordinates -/
namespace PfisterRows
open Finset
noncomputable section
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] {n m : ℕ}
omit [CharZero K] in
lemma weighted_zero (f : ℝ →+* K) (a : Fin (m+1) → ℝ) (ha : a ≠ 0)
    (u : Fin (m+1) → K) (h : ∑ i, f (a i)*(u i)^2 = 0) :
    IsSumSqOfLength m (∑ i, (u i)^2) := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => |a i|) univ_nonempty
  have ni : a i ≠ 0 := by
    intro e;apply ha;funext j
    have h' := hi j (mem_univ _)
    simpa [e] using h'
  let b := fun j => 1-a j/a i
  have hb (j) : 0 ≤ b j := by
    apply sub_nonneg.mpr
    exact (le_abs_self _).trans (by rw [abs_div];exact (div_le_one (abs_pos.mpr ni)).mpr (hi _ (mem_univ _)))
  have e : ∑ j, f (b j)*(u j)^2 = ∑ j, (u j)^2 := by
    simp only [b,map_sub,map_one,map_div₀,sub_mul,one_mul,div_mul_eq_mul_div,
      Finset.sum_sub_distrib,← Finset.sum_div,h,zero_div,sub_zero]
  rw [← e,Fin.sum_univ_succAbove _ i,show b i = 0 by simp [b,ni],map_zero,zero_mul,zero_add]
  refine ⟨fun j => f (Real.sqrt (b (i.succAbove j)))*u (i.succAbove j),?_⟩
  refine sum_congr rfl fun j _ => ?_
  rw [← sq,mul_pow,← map_pow,Real.sq_sqrt (hb _)]
end
end PfisterRows

/- # Quadratic relations among reflected coordinates -/
namespace PfisterRows
open Finset
noncomputable section
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] {n m : ℕ}
open Matrix
omit [CharZero K] in
lemma real_spectral (f : ℝ →+* K)
    (A : Matrix (Fin m) (Fin m) ℝ) (hs : A.IsSymm) (ha : A ≠ 0) :
    ∃ (U : Matrix (Fin m) (Fin m) K) (a : Fin m → ℝ), a ≠ 0 ∧
      U * Uᵀ = 1 ∧ f.mapMatrix A = U * Matrix.diagonal (f ∘ a) * Uᵀ := by
  have h : A.IsHermitian := by rw [Matrix.IsHermitian,conjTranspose_eq_transpose_of_trivial];exact hs
  let V : Matrix (Fin m) (Fin m) ℝ := h.eigenvectorUnitary
  have hV : V * Vᵀ = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial,← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_mul_star_self h.eigenvectorUnitary
  have he : A = V * Matrix.diagonal h.eigenvalues * Vᵀ := by
    have hh := h.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at hh
    exact hh
  refine ⟨f.mapMatrix V,h.eigenvalues,mt h.eigenvalues_eq_zero_iff.mp ha,?_,?_⟩
  · exact (map_mul f.mapMatrix V Vᵀ).symm.trans ((congrArg f.mapMatrix hV).trans (map_one _))
  have d (a : Fin m → ℝ) : f.mapMatrix (Matrix.diagonal a) = Matrix.diagonal (f ∘ a) := by
    ext i j
    by_cases e : i = j
    · subst i;simp
    simp [e]
  calc
    _ = f.mapMatrix (V * Matrix.diagonal h.eigenvalues * Vᵀ) := congrArg _ he
    _ = _ := by rw [map_mul,map_mul,d];rfl
end
end PfisterRows

/- # Quadratic relations among reflected coordinates -/
namespace PfisterRows
open Finset
noncomputable section
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] {n m : ℕ}
open Matrix

omit [CharZero K] in
lemma spectral_short (f : ℝ →+* K) (u : Fin (m+1) → K)
    (A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) (hs : A.IsSymm) (ha : A ≠ 0)
    (hz : u ⬝ᵥ ((f.mapMatrix A) *ᵥ u) = 0) :
    IsSumSqOfLength m (∑ i, u i ^ 2) := by
  obtain ⟨U,a,na,hU,hA⟩ := real_spectral f A hs ha
  let v := Uᵀ *ᵥ u
  have he : v ⬝ᵥ v = u ⬝ᵥ u := by
    unfold v
    conv_lhs => lhs;rw [Matrix.mulVec_transpose]
    rw [← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,hU,Matrix.one_mulVec]
  have h' : ∑ i, v i^2 = ∑ i, u i^2 := by simpa only [dotProduct,sq] using he
  rw [← h']
  apply weighted_zero f a na
  rw [hA,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose] at hz
  change v ⬝ᵥ Matrix.diagonal (f ∘ a) *ᵥ v = 0 at hz
  rw [← hz]
  unfold dotProduct
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_diagonal,Function.comp_apply];ring

omit [CharZero K] in
theorem products_independent (f : ℝ →+* K) (u : Fin (m+1) → K)
    (h : ¬ IsSumSqOfLength m (∑ i, u i ^ 2))
    (A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) (hs : A.IsSymm)
    (hz : ∑ i, ∑ j, f (A i j)*u i*u j = 0) : A = 0 := by
  by_contra ha
  apply h
  refine spectral_short f u A hs ha ?_
  change ∑ i, u i*(∑ j, f (A i j)*u j) = 0
  rw [← hz]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact sum_congr rfl fun j _ => by ring
end
end PfisterRows

/- # Quadratic relations among reflected coordinates -/
namespace PfisterRows
open Finset
noncomputable section
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] {n m : ℕ}
variable {R : Type*} [CommRing R]

lemma reflection_norm (p v : Fin m → R) :
    ∑ i, ((∑ j, (v j)^2)*p i - 2*(∑ j, p j*v j)*v i)^2 =
      (∑ i, p i^2)*(∑ j, v j^2)^2 := by
  let A := ∑ j, v j^2
  let B := ∑ j, p j*v j
  have h : ∑ i, (A*p i-2*B*v i)^2 =
      A^2 * (∑ i, p i^2) - 4*A*B * B + 4*B^2*A := by
    conv_rhs => arg 1;arg 2;arg 2;unfold B
    conv_rhs => arg 2;arg 2;unfold A
    conv_rhs =>
      lhs; lhs; rw [Finset.mul_sum]
    conv_rhs =>
      lhs; rhs; rw [Finset.mul_sum]
    conv_rhs => rhs;rw [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  change ∑ i, (A*p i-2*B*v i)^2 = _*A^2
  rw [h];ring

lemma reflection_exchange (p q : Fin m → R) (h : ∑ i, p i^2 = ∑ i, q i^2) (i : Fin m) :
    (∑ j, (p j-q j)^2)*p i - 2*(∑ j, p j*(p j-q j))*(p i-q i) =
      (∑ j, (p j-q j)^2)*q i := by
  have e : 2*(∑ j, p j*(p j-q j)) = ∑ j, (p j-q j)^2 := by
    calc
      _ = (∑ j, (p j-q j)^2) + ∑ i, p i^2 - ∑ i, q i^2 := by
        rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
        exact sum_congr rfl fun j _ => by ring
      _ = _ := by rw [h,add_sub_cancel_right]
  rw [e];ring
end
end PfisterRows

/- # Quadratic relations among reflected coordinates -/
namespace PfisterRows
open Finset
noncomputable section
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] {n m : ℕ}
open Polynomial GramSamples

omit [CharZero K] in
lemma reflection_independent (f : ℝ →+* K)
    (han : ∀ {r : ℕ} (v : Fin r → K), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    (p : Fin (m+1) → K[X])
    (h : ¬ IsSumSqOfLength m (algebraMap K[X] (FractionRing K[X]) (∑ i, p i^2)))
    (v : Fin (m+1) → K[X]) (hv : v ≠ 0)
    (A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) (hs : A.IsSymm)
    (hz : let r := fun i => (∑ j, (v j)^2)*p i - 2*(∑ j, p j*v j)*v i
          ∑ i, ∑ j, C (f (A i j))*r i*r j = 0) : A = 0 := by
  let r := fun i => (∑ j, (v j)^2)*p i - 2*(∑ j, p j*v j)*v i
  let ι := algebraMap K[X] (FractionRing K[X])
  apply products_independent (ι.comp (C.comp f)) (fun i => ι (r i))
  · intro h'
    have hn : ι (∑ j, (v j)^2) ≠ 0 :=
      (map_ne_zero_iff ι (IsFractionRing.injective _ _)).mpr
        (sum_sq_ne_zero_and_natDegree han v (Function.ne_iff.mp hv)).1
    apply h
    apply div_sq hn
    change IsSumSqOfLength _ (ι _ * _)
    rw [← map_pow,← map_mul,← reflection_norm,map_sum]
    simpa only [map_pow] using h'
  · exact hs
  simpa only [map_sum,map_mul,map_zero,RingHom.comp_apply] using congrArg ι hz
end
end PfisterRows

/- # Quadratic relations among reflected coordinates -/
namespace PfisterRows
open Finset
noncomputable section
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] {n m : ℕ}
open Polynomial GramSamples
omit [CharZero K] in
lemma pinned_short (han : ∀ {r : ℕ} (v : Fin r → K), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    (p : Fin (m+1) → K[X]) (hp : ∀ i, (p i).natDegree ≤ n)
    (h0 : (p 0).coeff 0 = 0)
    (h : IsSumSqOfLength m (algebraMap K[X] (FractionRing K[X]) (∑ i, p i^2))) :
    ∃ q : Fin (m+1) → K[X], q 0 = 0 ∧
      (∑ i, p i^2) = ∑ i, q i^2 ∧
      (∀ i, (p i-q i).coeff 0 = 0) ∧ ∀ i, (q i).natDegree ≤ n := by
  obtain ⟨r,hr⟩ := cassels_descent han h
  let u := fun i : Fin m => eval 0 (p i.succ)
  have hu : ∑ i, (eval 0 (r i))^2 = ∑ i, u i^2 := by
    have e := congrArg (eval 0) hr.symm
    rw [coeff_zero_eq_eval_zero] at h0
    conv_rhs at e => arg 2;rw [Fin.sum_univ_succ]
    simpa only [u,eval_finsetSum,eval_add,eval_pow,h0,zero_pow (by decide : 2 ≠ 0),zero_add] using e
  obtain ⟨q,eq,hq⟩ := pin_value han r u 0 hu
  let b : Fin (m+1) → K[X] := Fin.cons 0 q
  have hb : ∑ i, p i^2 = ∑ i, b i^2 := by
    rw [hr,eq]
    conv_rhs => rw [Fin.sum_univ_succ]
    simp [b]
  refine ⟨b,rfl,hb,?_,cassels_degree han b (by rw [← hb];exact sq_bound p hp)⟩
  intro i
  cases i using Fin.cases with
  | zero => simp [b,h0]
  | succ i => simp [b,coeff_zero_eq_eval_zero,hq,u]
end
end PfisterRows

/- # Quadratic relations among reflected coordinates -/
namespace PfisterRows
open Finset
noncomputable section
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] {n m : ℕ}
open Polynomial
omit [CharZero K] in
lemma short_exchange (han : ∀ {r : ℕ} (v : Fin r → K), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    (p : Fin (m+1) → K[X]) (hp : ∀ i, (p i).natDegree ≤ n+1)
    (h0 : (p 0).coeff 0 = 0)
    (h : IsSumSqOfLength m (algebraMap K[X] (FractionRing K[X]) (∑ i, p i^2))) :
    ∃ v : Fin (m+1) → K[X], v ≠ 0 ∧ (∀ i, (v i).natDegree ≤ n) ∧
      (∑ j, (v j)^2)*p 0 - 2*(∑ j, p j*v j)*v 0 = 0 := by
  by_cases z : p 0 = 0
  · let v := fun i : Fin (m+1) => if i = 0 then (1:K[X]) else 0
    refine ⟨v,fun e => by have := congrFun e 0;simp [v] at this,?_,?_⟩
    · intro i;unfold v;split <;> simp
    simp [v,z]
  obtain ⟨q,hq,eq,hc,hd⟩ := pinned_short han p hp h0 h
  let v := fun j => (p j-q j).divX
  have hv (i) : p i - q i = X * v i := by
    simpa [v,hc i] using (X_mul_divX_add (p i-q i)).symm
  refine ⟨v,?_,?_,?_⟩
  · intro e
    apply z
    simpa [e,hq] using hv 0
  · intro j
    unfold v
    rw [natDegree_divX_eq_natDegree_tsub_one]
    have le := (natDegree_sub_le (p j) (q j)).trans (max_le (hp j) (hd j))
    omega
  have he := reflection_exchange p q eq 0
  simp only [hv,mul_pow,← Finset.mul_sum] at he
  have e : (∑ j, p j * (X * v j)) = X * (∑ j, p j * v j) := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [e,hq,mul_zero] at he
  apply mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero (R:=K)))
  linear_combination he
end
end PfisterRows

/- # Quadratic relations among reflected coordinates -/
namespace PfisterRows
open Finset
noncomputable section
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] {n m : ℕ}
open Polynomial
omit [CharZero K] in
theorem quadric_iff (f : ℝ →+* K)
    (han : ∀ {r : ℕ} (v : Fin r → K), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    (p : Fin (m+1) → K[X]) (hp : ∀ i, (p i).natDegree ≤ n+1)
    (h0 : (p 0).coeff 0 = 0) :
    (¬IsSumSqOfLength m (algebraMap K[X] (FractionRing K[X]) (∑ i, p i^2))) ↔
      ∀ v : Fin (m+1) → K[X], v ≠ 0 → (∀ i, (v i).natDegree ≤ n) →
        let r := fun i => (∑ j, (v j)^2)*p i - 2*(∑ j, p j*v j)*v i
        ∀ A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ, A.IsSymm →
          ∑ i, ∑ j, C (f (A i j))*r i*r j = 0 → A = 0 := by
  constructor
  · intro h v hv _ _ A hs hz
    exact reflection_independent f han p h v hv A hs hz
  intro hh h
  obtain ⟨v,hv,hd,he⟩ := short_exchange han p hp h0 h
  let A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ := Matrix.of (fun i j => if i = 0 ∧ j = 0 then 1 else 0)
  have hs : A.IsSymm := by
    unfold Matrix.IsSymm
    ext i j;simp [A,and_comm]
  have hn : A ≠ 0 := by intro hA;have := congrFun (congrFun hA 0) 0;simp [A] at this
  apply hn
  apply hh v hv hd A hs
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  by_cases hi : i = 0
  · subst i;dsimp only;rw [he,mul_zero,zero_mul]
  simp [A,hi]
end
end PfisterRows

/- # Quadratic relations among reflected coordinates -/
namespace PfisterRows
open Finset
noncomputable section
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] {n m : ℕ}
open Polynomial GramSamples
omit [CharZero K] in
lemma profile_bound (p v : Fin (m+1) → K[X]) (hp : ∀ i, (p i).natDegree ≤ n+1)
    (hv : ∀ i, (v i).natDegree ≤ n) (i : Fin (m+1)) :
    ((∑ j, (v j)^2)*p i - 2*(∑ j, p j*v j)*v i).natDegree ≤ 3*n+1 := by
  have h : (∑ j, p j*v j).natDegree ≤ n+1+n := by
    apply natDegree_sum_le_of_forall_le
    exact fun j _ => natDegree_mul_le.trans (Nat.add_le_add (hp j) (hv j))
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · exact natDegree_mul_le.trans ((Nat.add_le_add (sq_bound v hv) (hp i)).trans (by omega))
  have ht : (2*(∑ j, p j*v j)).natDegree ≤ n+1+n := by
    rw [← map_ofNat C 2]
    exact (natDegree_C_mul_le _ _).trans h
  exact natDegree_mul_le.trans ((Nat.add_le_add ht (hv i)).trans (by omega))

lemma profile_samples (f : ℝ →+* K)
    (r : Fin (m+1) → K[X]) (hr : ∀ i, (r i).natDegree ≤ 3*n+1)
    (A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ)
    (h : ∀ t : Fin (6*n+3),
        ∑ i, ∑ j, f (A i j)*eval (t.val:K) (r i)*eval (t.val:K) (r j) = 0) :
    ∑ i, ∑ j, C (f (A i j))*r i*r j = 0 := by
  have hi : Function.Injective (fun l : Fin (6*n+3) => (l.val:K)) :=
    fun _ _ g => Fin.ext (Nat.cast_injective (R:=K) g)
  apply eq_of_natDegree_lt_card_of_eval_eq _ _ hi
  · intro t;simpa only [eval_finsetSum,eval_mul,eval_C,eval_zero] using h t
  rw [Fintype.card_fin,natDegree_zero,max_eq_left (Nat.zero_le _)]
  apply Nat.lt_succ_of_le
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply natDegree_sum_le_of_forall_le
  intro j _
  apply natDegree_mul_le.trans
  exact (Nat.add_le_add ((natDegree_C_mul_le _ _).trans (hr i)) (hr j)).trans (by omega)
end
end PfisterRows

/- # Quadratic relations among reflected coordinates -/
namespace PfisterRows
open Finset
noncomputable section
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] {n m : ℕ}
open Polynomial

/-- The test uses 6n+3 integer samples per reflection. The family of
reflections is parametrized by polynomials of degree at most n. -/
theorem sampled_quadric_iff (f : ℝ →+* K)
    (han : ∀ {r : ℕ} (v : Fin r → K), ∑ i, v i ^ 2 = 0 → ∀ i, v i = 0)
    (p : Fin (m+1) → K[X]) (hp : ∀ i, (p i).natDegree ≤ n+1)
    (h0 : (p 0).coeff 0 = 0) :
    (¬IsSumSqOfLength m (algebraMap K[X] (FractionRing K[X]) (∑ i, p i^2))) ↔
      ∀ v : Fin (m+1) → K[X], v ≠ 0 → (∀ i, (v i).natDegree ≤ n) →
        ∀ A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ, A.IsSymm → A ≠ 0 →
          ∃ t : Fin (6*n+3),
            let r := fun i => (∑ j, (eval (t.val:K) (v j))^2)*eval (t.val:K) (p i) -
              2*(∑ j, eval (t.val:K) (p j)*eval (t.val:K) (v j))*eval (t.val:K) (v i)
            ∑ i, ∑ j, f (A i j)*r i*r j ≠ 0 := by
  rw [quadric_iff f han p hp h0]
  constructor
  · intro h v nv dv A hA na
    by_contra! ht
    apply na
    apply h v nv dv A hA
    apply profile_samples f _ (profile_bound p v hp dv)
    intro t
    simpa only [not_ne_iff,eval_sub,eval_mul,eval_finsetSum,eval_pow,eval_ofNat] using ht t
  intro h v nv dv r A hA he
  by_contra na
  obtain ⟨t,ht⟩ := h v nv dv A hA na
  apply ht
  have e := congrArg (eval (t.val:K)) he
  simpa only [r,eval_finsetSum,eval_mul,eval_C,eval_zero,eval_pow,eval_sub,eval_ofNat] using e
end
end PfisterRows

