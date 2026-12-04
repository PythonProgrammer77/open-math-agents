import OMAReductions.R_Erdos340_erdos_340_variants_co_density_zero_sub_R1

/-!
The exceptional set consists of the positive integers missing as forward
differences. Its partial density is the given interval count divided by the
endpoint. Zero itself is the difference of any term with itself.

Credit: @PythonProgrammer77
-/
open Filter Set
open scoped Pointwise Topology

theorem OMA.solution : OMA.R_Erdos340_erdos_340_variants_co_density_zero_sub_R1.H1 := by
  classical
  let a := Finset.greedySidon
  let missing (n : ℕ) := ∀ i d : ℕ, 1 ≤ d → a (i+d) ≠ a i + n
  let S : Set ℕ := {n | 0 < n ∧ missing n}
  let count (N : ℕ) := ((Finset.Ico 1 N).filter missing).card
  intro h
  refine ⟨S, ?_, ?_⟩
  · have partialEq (N : ℕ) : S.partialDensity univ N = (count N : ℝ) / N := by
      have he : S ∩ Iio N = (((Finset.Ico 1 N).filter missing : Finset ℕ) : Set ℕ) := by
        ext n
        simp only [S, mem_inter_iff, mem_ofPred_eq, mem_Iio, Finset.mem_coe, Finset.mem_filter,
          Finset.mem_Ico]
        exact ⟨fun ⟨⟨hp,hm⟩,hl⟩ => ⟨⟨hp,hl⟩,hm⟩, fun ⟨⟨hp,hl⟩,hm⟩ => ⟨⟨hp,hm⟩,hl⟩⟩
      simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter, he,
        Set.ncard_coe_finset, Set.ncard_Iio_nat, count]
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨N₀,hbound⟩ := h (k+1) (by omega)
    refine ⟨max 1 N₀, ?_⟩
    intro N hN
    have posN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have b : ((k : ℝ)+1) * (count N : ℝ) ≤ N := by
      exact_mod_cast hbound N (by omega)
    rw [partialEq, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    apply lt_of_le_of_lt _ hk
    apply (div_le_div_iff₀ posN (by positivity)).2
    simpa only [one_mul, mul_one, mul_comm] using b
  · intro n hn
    by_cases hz : n = 0
    · subst n
      exact Set.mem_sub.mpr ⟨a 0, ⟨0,rfl⟩, a 0, ⟨0,rfl⟩, Nat.sub_self _⟩
    · have hm : ¬ missing n := fun h => hn ⟨Nat.pos_of_ne_zero hz, h⟩
      change ¬ ∀ i d : ℕ, 1 ≤ d → a (i+d) ≠ a i + n at hm
      push Not at hm
      obtain ⟨i,d,_,he⟩ := hm
      exact Set.mem_sub.mpr ⟨a (i+d), ⟨i+d,rfl⟩, a i, ⟨i,rfl⟩, by omega⟩
