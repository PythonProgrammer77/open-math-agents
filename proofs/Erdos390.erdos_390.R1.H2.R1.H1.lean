import OMAReductions.R_Erdos390_erdos_390_R1_H2_R1
import Mathlib

/-! The cleared product inequality is the Cauchy criterion for the normalized
factorial extremal function. The reduction is due to @Oceanswave. -/

open Filter
open scoped Topology

theorem OMA.solution : OMA.R_Erdos390_erdos_390_R1_H2_R1.H1 := by
  intro bound
  let v := fun n : ℕ => ((Erdos390.f n : ℝ) - 2 * n) * Real.log n
  let u := fun n : ℕ => ((Erdos390.f n : ℝ) - 2 * n) / ((n : ℝ) / Real.log n)
  have form (n : ℕ) : u n = v n / n := by
    simp [u, v, div_eq_mul_inv, mul_comm, mul_left_comm]
  change ∃ L, Tendsto u atTop (𝓝 L)
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff'.mpr ?_
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have mp : (0 : ℝ) < m := (one_div_pos.mpr hε).trans hm
  have fine : 1 / (m : ℝ) < ε := by
    apply (div_lt_iff₀ mp).mpr
    simpa [mul_comm] using (div_lt_iff₀ hε).mp hm
  obtain ⟨N,hN,close⟩ := bound m (show 0 < m by exact_mod_cast mp)
  refine ⟨N,?_⟩
  intro n hn
  have Np : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have prodpos := mul_pos Np np
  have diff : u N - u n = (v N*n - v n*N) / ((N:ℝ)*n) := by
    rw [form, form]
    field_simp
  have h := close N n le_rfl hn
  change (m : ℝ) * |v N*n-v n*N| ≤ (N:ℝ)*n at h
  rw [Real.dist_eq, abs_sub_comm, diff, abs_div, abs_of_pos prodpos]
  apply lt_of_le_of_lt _ fine
  apply (div_le_div_iff₀ prodpos mp).mpr
  simpa [mul_comm] using h
