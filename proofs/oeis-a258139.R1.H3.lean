import OMAReductions.R_oeis_a258139_R1

/-!
Zhi-Wei Sun lists these eight exceptional indices in OEIS A258139 (May 2015).
The largest value of `6 * k + 2` to check is 24476. Every possible prime square
in a representation has base below 157, so the complementary summand can be
tested directly for each prime below that bound.
https://oeis.org/A258139
-/

private def exceptionalIndices : List ℕ := [0, 1, 12, 28, 102, 117, 168, 4079]

private def passesTrial (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range (n.sqrt + 1)).all (fun d => d < 2 || n % d != 0)

private theorem passesTrial_of_prime {n : ℕ} (hn : n.Prime) : passesTrial n = true := by
  simp only [passesTrial, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨hn.two_le, fun d hd => ?_⟩
  by_cases h : d < 2
  · simp [h]
  · have hds := Nat.le_of_lt_succ (List.mem_range.mp hd)
    have hnot := (Nat.prime_def_le_sqrt.mp hn).2 d (by omega) hds
    simpa [h] using (show n % d ≠ 0 from fun e => hnot (Nat.dvd_of_mod_eq_zero e))

set_option maxRecDepth 12000 in
private theorem checkComplements :
    exceptionalIndices.all (fun k => (List.range 157).all (fun p =>
      !(passesTrial p && passesTrial (6 * k + 2 - p ^ 2)))) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a258139_R1.H3 := by
  intro k hk
  rintro ⟨p, q, hp, hq, heq⟩
  have hmem : k ∈ exceptionalIndices := by simpa [exceptionalIndices] using hk
  have hkBound : k ≤ 4079 := by
    simp [exceptionalIndices] at hmem
    omega
  have hpBound : p < 157 := by
    by_contra! h
    have hs := Nat.mul_self_le_mul_self h
    rw [pow_two] at heq
    omega
  have row := List.all_eq_true.mp checkComplements k hmem
  have cell := List.all_eq_true.mp row p (List.mem_range.mpr hpBound)
  have hq' : 6 * k + 2 - p ^ 2 = q := by omega
  simp [passesTrial_of_prime hp, hq', passesTrial_of_prime hq] at cell
