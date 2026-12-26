import Mathlib
open Filter Topology MeasureTheory
namespace TailIntegral
noncomputable section

/-- An integrable majorant, uniform in sample size. -/
lemma majorant {b : ℝ} (hb : 0 < b) (h1 : b ≤ 1) (φ : ℝ → ℂ)
    (hφ : ∀ t, ‖φ t‖^2 * (1+b*t^2) ≤ 1) (v : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    ‖φ (v / Real.sqrt n) ^ n‖ ≤ 3/b * (1+v^2)⁻¹ := by
  let k := n/2
  let y := ‖φ (v/Real.sqrt n)‖
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hy : 0 ≤ y := norm_nonneg _
  have h : y^2 * (1+b*v^2/n) ≤ 1 := by
    have a := hφ (v/Real.sqrt n)
    rwa [div_pow, Real.sq_sqrt hn'.le, ← mul_div_assoc] at a
  have hy1 : y ≤ 1 := by
    have hh : 0 ≤ y^2 * (b*v^2/n) := by positivity
    nlinarith
  have p : (y^2)^k * (1+b*v^2/n)^k ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by positivity) h
  have u : (b/3)*(1+v^2) ≤ (1+b*v^2/n)^k := by
    apply le_trans _ (one_add_mul_le_pow (by
      linarith [show 0 ≤ b*v^2/(n:ℝ) by positivity]) k)
    have hk : (n:ℝ) ≤ 3*k := by exact_mod_cast (show n ≤ 3*k by unfold k; omega)
    have q : b*v^2/3 ≤ (k:ℝ)*(b*v^2/n) := by
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ (by norm_num) hn').mpr
      nlinarith [mul_le_mul_of_nonneg_right hk (show 0 ≤ b*v^2 by positivity)]
    linarith
  rw [norm_pow]
  have a : y^n ≤ (y^2)^k := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hy hy1 (by unfold k; omega)
  have g := (mul_le_mul a u (by positivity) (by positivity)).trans p
  change y^n ≤ _
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), le_div_iff₀ hb]
  linarith

def kernel (φ : ℝ → ℂ) (l : ℝ) (n : ℕ) (v : ℝ) :=
  (φ (v/Real.sqrt n)^n / ((l:ℂ) - Complex.I * (↑(v/Real.sqrt n) : ℂ))).re

lemma den {l : ℝ} (hl : 0 < l) (t : ℝ) : l ≤ ‖(l:ℂ) - Complex.I*t‖ := by
  simpa [abs_of_pos hl] using Complex.abs_re_le_norm ((l:ℂ) - Complex.I*t)

theorem limit {l b d : ℝ} (hl : 0 < l) (hb : 0 < b) (h1 : b ≤ 1)
    (φ : ℝ → ℂ) (hc : Continuous φ) (hφ : ∀ t, ‖φ t‖^2 * (1+b*t^2) ≤ 1)
    (hlocal : ∀ v : ℝ, Tendsto (fun n : ℕ => φ (v/Real.sqrt n)^n) atTop
      (𝓝 (↑(Real.exp (-d*v^2)) : ℂ))) :
    Tendsto (fun n : ℕ => ∫ v : ℝ, kernel φ l n v) atTop
      (𝓝 (Real.sqrt (Real.pi/d)/l)) := by
  let B := fun v : ℝ => (3/b/l) * (1+v^2)⁻¹
  have hn (t : ℝ) : (l:ℂ)-Complex.I*t ≠ 0 :=
    norm_pos_iff.mp (hl.trans_le (den hl t))
  have meas : ∀ᶠ n : ℕ in atTop, AEStronglyMeasurable (kernel φ l n) volume := by
    filter_upwards with n
    apply Continuous.aestronglyMeasurable
    unfold kernel
    apply Complex.continuous_re.comp
    exact Continuous.div (by fun_prop) (by fun_prop) (fun _ => hn _)
  have hbnd : ∀ᶠ n : ℕ in atTop, ∀ᵐ v : ℝ, ‖kernel φ l n v‖ ≤ B v := by
    filter_upwards [eventually_ge_atTop 2] with n h
    filter_upwards with v
    rw [Real.norm_eq_abs]
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_div]
    exact (div_le_div₀ (by positivity) (majorant hb h1 φ hφ v h) hl
      (den hl (v/Real.sqrt n))).trans_eq (by unfold B; ring)
  have integ : Integrable B := integrable_inv_one_add_sq.const_mul _
  have point : ∀ᵐ v : ℝ, Tendsto (fun n => kernel φ l n v) atTop
      (𝓝 (Real.exp (-d*v^2)/l)) := by
    filter_upwards with v
    have z : Tendsto (fun n : ℕ => v/Real.sqrt n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have w := Complex.continuous_ofReal.continuousAt.tendsto.comp z
    have q := (hlocal v).div (tendsto_const_nhds.sub (tendsto_const_nhds.mul w)) (hn 0)
    simpa only [kernel, Pi.div_apply, Function.comp_def, Complex.ofReal_zero, mul_zero, sub_zero, ← Complex.ofReal_div, Complex.ofReal_re] using
      (Complex.continuous_re.continuousAt.tendsto.comp q)
  have h := tendsto_integral_filter_of_dominated_convergence B meas hbnd integ point
  simpa only [integral_div, integral_gaussian] using h
end
end TailIntegral
