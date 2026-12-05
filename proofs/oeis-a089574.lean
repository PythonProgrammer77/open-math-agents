import OMAStatements.S_oeis_a089574

-- Credit: @PythonProgrammer77
-- Count by the first largest part. The polynomial on the right is A006468.
open OMA.S_oeis_a089574

namespace A089574Proof

private def c3 (z : ℚ) := z * (z - 1) * (z - 2) / 6
private def c4 (z : ℚ) := c3 z * (z - 3) / 4
private def c5 (z : ℚ) := c4 z * (z - 4) / 5

private theorem sum_j (r : ℕ) :
    (∑ j ∈ Finset.range r, (j : ℚ)) = (r : ℚ) * (r - 1) / 2 := by
  induction r with
  | zero => norm_num
  | succ r ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private theorem sum_c3 (r : ℕ) :
    (∑ j ∈ Finset.range r, c3 j) = c4 r := by
  induction r with
  | zero => norm_num [c3, c4]
  | succ r ih => rw [Finset.sum_range_succ, ih]; unfold c4 c3; push_cast; ring

private theorem by_two (r : ℕ) : byLength 2 r = c4 r := by
  unfold byLength
  convert sum_c3 r using 1
  apply Finset.sum_congr rfl
  intro j _
  simp [allocations, slots, c3]

private theorem by_three (r : ℕ) : byLength 3 r = 3 * c3 r + 4 * c4 r := by
  unfold byLength
  calc
    _ = ∑ j ∈ Finset.range r, ((j : ℚ) * ((r : ℚ) - 2) + c3 ((r : ℚ) - 1)) := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [allocations, slots, c3, if_pos (show 1 + 1 < 3 by decide),
        if_pos (show 1 + 1 ≤ 3 by decide), if_neg (show ¬ 2 + 1 < 3 by decide),
        if_pos (show 2 + 1 ≤ 3 by decide), if_neg (show ¬ 3 + 1 < 3 by decide),
        if_neg (show ¬ 3 + 1 ≤ 3 by decide)]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_j]
      simp [c3, c4]
      <;> ring

private theorem by_four (r : ℕ) :
    byLength 4 r = (r : ℚ) * (r - 1) / 2 + 6 * c3 r + 4 * c4 r := by
  unfold byLength
  calc
    _ = ∑ j ∈ Finset.range r, ((j : ℚ) +
        (((r : ℚ) - 1) * (r - 2) + c3 ((r : ℚ) - 1))) := by
      apply Finset.sum_congr rfl
      intro j _
      simp [allocations, slots, c3]
      <;> ring
    _ = _ := by
      rw [Finset.sum_add_distrib, sum_j]
      simp [c3, c4]
      <;> ring

private def unrestricted (r : ℕ) : ℚ :=
  (r : ℚ) * ((r - 1) + (r - 1) * (r - 2) + c3 (r - 1))

private theorem by_large {M r : ℕ} (hm : 5 ≤ M) : byLength M r = unrestricted r := by
  have h₁ : 2 < M := by omega
  have h₂ : 3 < M := by omega
  have h₃ : 4 < M := by omega
  simp [byLength, allocations, slots, unrestricted, c3, h₁, h₂, h₃,
    h₁.le, h₂.le, h₃.le]
  ring

private theorem large_sum (n : ℕ) :
    (∑ r ∈ Finset.range (n + 1), unrestricted r) =
      2 * c3 (n + 1) + 6 * c4 (n + 1) + 4 * c5 (n + 1) := by
  induction n with
  | zero => norm_num [unrestricted, c3, c4, c5]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp [unrestricted, c3, c4, c5]
    <;> ring

theorem exact_count (n : ℕ) :
    a n = 2 * c3 (n + 1) + 6 * c4 (n + 1) + 4 * c5 (n + 1) +
      byLength 4 (n + 1) + byLength 3 (n + 2) + byLength 2 (n + 3) := by
  unfold a
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
  have hsum : (∑ r ∈ Finset.range (n + 1), byLength (n + 5 - r) r) =
      ∑ r ∈ Finset.range (n + 1), unrestricted r := by
    apply Finset.sum_congr rfl
    intro r hr
    exact by_large (by simp at hr; omega)
  rw [hsum, large_sum]
  simp

theorem main (n : ℕ) : a (n + 1) = maps (n + 1) - maps n := by
  rw [exact_count, by_four, by_three, by_two]
  simp [maps, c3, c4, c5]
  <;> ring

end A089574Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a089574.main := by
  exact A089574Proof.main
