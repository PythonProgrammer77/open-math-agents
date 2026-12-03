import OMAReductions.R_Erdos950_erdos_950_variants_sum_primes_R2_H2_R1

-- Step Erdos950.erdos_950.variants.sum_primes.R2.H2.R1.H1: hypothesis H1 of reduction Erdos950.erdos_950.variants.sum_primes.R2.H2.R1
-- Credit: @PythonProgrammer77
open Filter Finset Erdos950
open scoped Nat.Prime

theorem OMA.solution : OMA.R_Erdos950_erdos_950_variants_sum_primes_R2_H2_R1.H1 := by
  intro bounds ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  let k := n + 1
  have hk : 0 < (k : ℝ) := by dsimp [k]; positivity
  have precision : 1 ≤ ε * (k : ℝ) := by
    apply le_of_lt
    apply (div_lt_iff₀ hk).mp
    simpa [k] using hn
  obtain ⟨M₀, hM⟩ := bounds k (by dsimp [k]; omega)
  filter_upwards [Nat.tendsto_primeCounting'.eventually_ge_atTop M₀] with x hx
  rw [OMA.R_Erdos950_erdos_950_variants_sum_primes_R2.sum_primes_by_rank]
  apply le_of_mul_le_mul_left _ hk
  refine (hM (π' x) hx).trans ?_
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_right precision (Nat.cast_nonneg (α := ℝ) (π' x))]
