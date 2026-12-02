import OMAReductions.R_Erdos87_erdos_87_parts_i_R1_H2_R1

open SimpleGraph Filter

/-! Choose an integer m with m ε ≥ 1. Scaling by the positive factor m^k
allows both comparisons to use the same integer threshold. -/
theorem OMA.solution : OMA.R_Erdos87_erdos_87_parts_i_R1_H2_R1.H1 := by
  intro h ε hε hε1
  obtain ⟨m, hm⟩ := exists_nat_gt (max (1 / ε) 2)
  have hm2r : (2 : ℝ) < m := (le_max_right _ _).trans_lt hm
  have hm2 : 2 ≤ m := by exact_mod_cast hm2r.le
  have hm0 : (0 : ℝ) < m := by linarith
  have hfrac : 1 / ε < (m : ℝ) := (le_max_left _ _).trans_lt hm
  have hone := (div_lt_iff₀ hε).mp hfrac
  have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hbase : (m : ℝ) * (1 - ε) ≤ ((m - 1 : ℕ) : ℝ) := by
    rw [hcast]; linarith
  obtain ⟨K, hK⟩ := h m hm2
  filter_upwards [eventually_ge_atTop K] with k hk
  intro V _ G hchrom hclique hsize
  have scale : (m : ℝ) ^ k * ((1 - ε) ^ k * (diagonalRamsey k : ℝ))
      ≤ ((m - 1 : ℕ) : ℝ) ^ k * (diagonalRamsey k : ℝ) := calc
    _ = ((m : ℝ) * (1 - ε)) ^ k * (diagonalRamsey k : ℝ) := by rw [mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase k) (by positivity)
  have scaledSize := (mul_le_mul_of_nonneg_left hsize (pow_nonneg hm0.le k)).trans scale
  have hnat : m ^ k * Fintype.card V ≤ (m - 1) ^ k * diagonalRamsey k := by exact_mod_cast scaledSize
  have hres := hK k hk V G hchrom hclique hnat
  have hreal : ((m - 1 : ℕ) : ℝ) ^ k * (diagonalRamsey k : ℝ) <
      (m : ℝ) ^ k * (diagonalGraphRamsey G : ℝ) := by exact_mod_cast hres
  exact (mul_lt_mul_iff_right₀ (pow_pos hm0 k)).mp (scale.trans_lt hreal)
