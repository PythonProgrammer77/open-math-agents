import OMAStatements.S_oeis_a165686
import Mathlib

-- Credit: @PythonProgrammer77
open PowerSeries OMA.S_oeis_a165686

private def weight (d : ℕ) : ℤ⟦X⟧ := mk fun n => if d ∣ n then 1 else 0
private def series (ds : List ℕ) : ℤ⟦X⟧ := mk (monomials ds)

private theorem nil_series : series [] = 1 := by
  ext n
  simp [series, monomials, coeff_one]

private theorem cons_series (d : ℕ) (ds : List ℕ) : series (d :: ds) = weight d * series ds := by
  ext n
  simp only [series, weight, coeff_mk, monomials, coeff_mul]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs <;> simp

private theorem cancel_weight {d : ℕ} (hd : 0 < d) : weight d * (1 - X ^ d) = 1 := by
  ext n
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_one]
  simp only [weight, coeff_mk]
  by_cases hn : d ≤ n
  · have hn0 : n ≠ 0 := by omega
    have hdiv : d ∣ n - d ↔ d ∣ n := Nat.dvd_sub_iff_left hn (dvd_refl _)
    simp [hn, hn0, hdiv]
  · by_cases hzero : n = 0
    · simp [hzero, Nat.not_le.mpr hd]
    · have hdiv : ¬ d ∣ n := fun h => hn (Nat.le_of_dvd (Nat.pos_of_ne_zero hzero) h)
      simp [hn, hzero, hdiv]

theorem OMA.solution : type_of% @OMA.S_oeis_a165686.main := by
  have hseries : mk a = series [2, 3, 5, 6] - series [2, 3] - X ^ 5 * series [1, 3] := by
    ext n
    simp [a, series, coeff_X_pow_mul']
  have h1 : weight 1 * (1 - X ^ 2) = 1 + X := calc
    _ = (weight 1 * (1 - X ^ 1)) * (1 + X) := by ring
    _ = _ := by rw [cancel_weight (by decide : 0 < 1), one_mul]
  rw [hseries]
  simp only [cons_series, nil_series, mul_one]
  calc
    _ = (weight 2 * (1 - X ^ 2)) * (weight 3 * (1 - X ^ 3)) *
          (weight 5 * (1 - X ^ 5)) * (weight 6 * (1 - X ^ 6)) -
        (weight 2 * (1 - X ^ 2)) * (weight 3 * (1 - X ^ 3)) *
          (1 - X ^ 5) * (1 - X ^ 6) -
        X ^ 5 * (weight 1 * (1 - X ^ 2)) * (weight 3 * (1 - X ^ 3)) *
          (1 - X ^ 5) * (1 - X ^ 6) := by ring
    _ = _ := by rw [h1]; simp only [cancel_weight (by decide : 0 < 2),
        cancel_weight (by decide : 0 < 3), cancel_weight (by decide : 0 < 5),
        cancel_weight (by decide : 0 < 6)]; ring

