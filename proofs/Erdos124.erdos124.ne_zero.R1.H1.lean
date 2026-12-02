import OMAReductions.R_Erdos124_erdos124_ne_zero_R1

-- Step Erdos124.erdos124.ne_zero.R1.H1
-- Credit: @xor2k

open Filter
open scoped Pointwise

open Finset

theorem OMA.solution : OMA.R_Erdos124_erdos124_ne_zero_R1.H1 := by
  intro h k hk D hD hsum hgcd
  have hcard : 2 ≤ D.card := by
    by_contra! hlt
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : D.card ≤ 1) with h0 | h1
    · simp [card_eq_zero.mp h0] at hgcd
    · obtain ⟨d, rfl⟩ := card_eq_one.mp h1
      simp at hgcd
      have := hD d (mem_singleton_self d)
      omega
  let f (d : ℕ) : ℚ := (d - 1 : ℕ)
  have hc (d) (hd : d ∈ D) : f d = d - 1 := by
    have := hD d hd
    simp [f, Nat.cast_sub (by omega : 1 ≤ d)]
  have hp := mul_le_mul_of_nonneg_left hsum
    (prod_nonneg (s := D) (f := f) fun _ _ => Nat.cast_nonneg _)
  rw [mul_one, mul_sum] at hp
  have cancel (d) (hd : d ∈ D) : (∏ e ∈ D, f e) * (d - 1 : ℚ)⁻¹ = ∏ e ∈ D.erase d, f e := by
    have := hD d hd
    have hn : f d ≠ 0 := by unfold f; exact_mod_cast (by omega : d - 1 ≠ 0)
    rw [← hc d hd, ← prod_erase_mul D f hd, mul_assoc, mul_inv_cancel₀ hn, mul_one]
  rw [sum_congr rfl cancel] at hp
  unfold f at hp
  obtain ⟨N, hN⟩ := h k (by omega) D hcard hD (by exact_mod_cast hp) hgcd
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨g, hg⟩ := hN n hn
  rw [Set.mem_finsetSum]
  refine ⟨_, ?_, hg⟩
  intro d _
  refine ⟨(g d).image (k + ·), ?_, ?_⟩
  · simp
  · rw [sum_image (fun _ _ _ _ he => Nat.add_left_cancel he), mul_sum]
    simp [pow_add]
