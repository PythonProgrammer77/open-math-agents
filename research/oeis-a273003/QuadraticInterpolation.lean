import Mathlib

/-!
# A denominator bound for the Fibonacci interpolation problem

Raising the unnormalized block approximation to the sixth power leaves a
quadratic unit, an integer base, and a rational base with fixed denominator.
The conjugate of the unit lies in the unit interval. This gives a field-norm
lower bound for every nonzero rationally interpolated sum.
-/

namespace FibonacciInterpolation
open Real

abbrev R := Zsqrtd 5
noncomputable abbrev evaluate : R →+* ℝ := Zsqrtd.toReal (by decide)
def unitSix : R := ⟨9, 4⟩

private theorem nonsquare : ∀ a : ℤ, (5 : ℤ) ≠ a*a := by
  intro a ha
  by_cases h : a ≤ -3
  · nlinarith [mul_nonneg_of_nonpos_of_nonpos (show a + 3 ≤ 0 by omega) (show a - 3 ≤ 0 by omega)]
  by_cases h' : 3 ≤ a
  · nlinarith [mul_nonneg (show 0 ≤ a + 3 by omega) (show 0 ≤ a - 3 by omega)]
  interval_cases a <;> norm_num at ha

theorem evaluate_six : evaluate unitSix = goldenRatio ^ 6 := by
  change (9:ℝ) + 4 * √5 = goldenRatio^6
  have G := goldenRatio_sq
  have G3 : goldenRatio^3 = 2*goldenRatio+1 := by
    calc goldenRatio^3 = goldenRatio * goldenRatio^2 := by ring
      _ = 2*goldenRatio+1 := by rw [G]; nlinarith [G]
  calc (9:ℝ) + 4 * √5 = (2*goldenRatio+1)^2 := by
         unfold goldenRatio
         nlinarith [sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]
       _ = _ := by rw [← G3]; ring

theorem conjugate_interval : 0 ≤ evaluate (star unitSix) ∧ evaluate (star unitSix) ≤ 1 := by
  simp only [Zsqrtd.toReal_apply, Zsqrtd.re_star, Zsqrtd.im_star, unitSix, Int.cast_ofNat, Int.cast_neg]
  have h := sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have h' := sqrt_nonneg (5:ℝ)
  constructor <;> nlinarith

/-- The exponent on the prefix is one. Its denominator is independent of the
number of preceding digits. -/
theorem sixth_power_form (n t m : ℕ) :
    (goldenRatio^n / (√5 * (m:ℝ) * 10^t / 9))^6 =
    (evaluate unitSix)^n / ((10:ℝ)^(6*t) * (125*(m:ℝ)^6/9^6)) := by
  have hs : (√5 : ℝ)^6 = 125 := by
    rw [show 6 = 2*3 by rfl, pow_mul, sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
    norm_num
  have num : (goldenRatio^n)^6 = (evaluate unitSix)^n := by
    rw [evaluate_six, ← pow_mul, ← pow_mul, Nat.mul_comm]
  have den : (√5 * (m:ℝ) * 10^t / 9)^6 =
      (10:ℝ)^(6*t) * (125*(m:ℝ)^6/9^6) := by
    conv_lhs => rw [div_pow, mul_pow, mul_pow, hs, ← pow_mul, Nat.mul_comm t 6]
    ring
  exact (div_pow _ _ _).trans (congrArg₂ (· / ·) num den)

/-- A nonzero integral interpolation value cannot be small in both
real embeddings simultaneously. -/
theorem norm_lower (z : R) (h : evaluate z ≠ 0) :
    1 ≤ |evaluate z| * |evaluate (star z)| := by
  have hz : z ≠ 0 := fun h0 => h (h0 ▸ map_zero _)
  have hn : z.norm ≠ 0 := fun h0 => hz ((Zsqrtd.norm_eq_zero nonsquare z).mp h0)
  have Eq : (z.norm : ℝ) = evaluate z * evaluate (star z) := by
    simpa only [map_intCast, map_mul] using congrArg evaluate (Zsqrtd.norm_eq_mul_conj z)
  rw [← abs_mul, ← Eq]
  exact_mod_cast Int.one_le_abs hn

/-- Clearing a common positive denominator costs a copy in each real
embedding. The conjugate estimate may be supplied term by term. -/
theorem interpolant_lower {D B T : ℝ} (hD : 0 < D) (z : R)
    (eq : evaluate z = D*T) (hT : T ≠ 0) (bound : |evaluate (star z)| ≤ B) :
    1 ≤ (D * |T|) * B := by
  have hn : evaluate z ≠ 0 := eq.trans_ne (mul_ne_zero hD.ne' hT)
  have h := (norm_lower z hn).trans (mul_le_mul_of_nonneg_left bound (abs_nonneg _))
  rwa [eq, abs_mul, abs_of_pos hD] at h

/-- Integer combinations of arbitrary powers of the quadratic unit. The sum
of the coefficient magnitudes bounds the conjugate, irrespective of the
exponents. -/
theorem integral_grid_separation {ι : Type*} (I : Finset ι) (c : ι → ℤ) (a : ι → ℕ)
    (hne : (∑ i ∈ I, (c i : ℝ) * evaluate unitSix ^ a i) ≠ 0) :
    1 ≤ |∑ i ∈ I, (c i : ℝ) * evaluate unitSix ^ a i| * ∑ i ∈ I, |(c i : ℝ)| := by
  let z : R := ∑ i ∈ I, (c i : R) * unitSix ^ a i
  have direct : evaluate z = ∑ i ∈ I, (c i : ℝ) * evaluate unitSix ^ a i := by
    simp only [z, map_sum, map_mul, map_intCast, map_pow]
  have conjugate : evaluate (star z) =
      ∑ i ∈ I, (c i : ℝ) * evaluate (star unitSix) ^ a i := by
    simp only [z, star_sum, star_mul, star_pow, star_intCast, map_sum, map_mul, map_pow, map_intCast]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have small : |evaluate (star z)| ≤ ∑ i ∈ I, |(c i : ℝ)| := by
    rw [conjugate]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (pow_nonneg conjugate_interval.1 _)]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ conjugate_interval.1 conjugate_interval.2)
  have result := (norm_lower z (direct.trans_ne hne)).trans
    (mul_le_mul_of_nonneg_left small (abs_nonneg _))
  rwa [direct] at result

/-- An integer coefficient for the common-denominator form of the
three-base interpolation grid. -/
def gridCoefficient (L m b j k : ℕ) (c : ℤ) : ℤ :=
  c * ((b^j * (125*m^6)^k * 9^(6*(L-k)) : ℕ) : ℤ)

theorem grid_coefficient_cast {L k : ℕ} (hk : k ≤ L) (m b j : ℕ) (c : ℤ) :
    (gridCoefficient L m b j k c : ℝ) = ((9:ℝ)^(6*L)) *
      ((c:ℝ) * (b:ℝ)^j * (125*(m:ℝ)^6 / 9^6)^k) := by
  have hp : (9:ℝ)^(6*L) = (9^(6*(L-k)):ℝ) * (9^6:ℝ)^k := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  rw [hp, div_pow]
  push_cast [gridCoefficient]
  field_simp

end FibonacciInterpolation

#print axioms FibonacciInterpolation.sixth_power_form
#print axioms FibonacciInterpolation.integral_grid_separation
#print axioms FibonacciInterpolation.grid_coefficient_cast
