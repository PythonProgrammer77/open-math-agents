import Sync
import Trace

namespace A397755Transfer
open OMA.S_oeis_a397755

private theorem used_right (k : ℕ) (hp : (210*k+89).Prime) :
    used (terms (105*k+50) 10) = [7, 3, 11, 13, 5] := by
  rw [prefix_right k hp]
  norm_num [used, List.range_succ, List.filter_cons, List.getD] <;> omega

private theorem used_left (k : ℕ) (hp : (210*k+89).Prime) :
    used (terms (105*k+49) 10) = [7, 3, 5, 11, 13] := by
  rw [prefix_left k hp]
  norm_num [used, List.range_succ, List.filter_cons, List.getD] <;> omega


set_option maxHeartbeats 1200000 in
theorem adjacent_sync (k : ℕ) (hp : (210*k+89).Prime) :
    Sync (terms (105*k+50) 11) (terms (105*k+49) 11) := by
  have len : (terms (105*k+50) 10).length = (terms (105*k+49) 10).length := by
    rw [terms_length, terms_length]
  have hu : ∀ p, p ∈ used (terms (105*k+50) 10) ↔ p ∈ used (terms (105*k+49) 10) := by
    intro p
    rw [used_right k hp, used_left k hp]
    simp only [List.mem_cons, List.not_mem_nil]
    simp only [or_comm, or_left_comm, or_assoc]
  have ht : tailEq 2 (terms (105*k+50) 10) (terms (105*k+49) 10) := by
    intro i hi
    rw [terms_length] at hi
    by_cases big : 12 ≤ i
    · trans 0
      · apply List.getD_eq_default
        rw [terms_length]
        exact big
      · symm
        apply List.getD_eq_default
        rw [terms_length]
        exact big
    · rw [prefix_right k hp, prefix_left k hp]
      have : i = 10 ∨ i = 11 := by omega
      rcases this with rfl | rfl <;> norm_num [List.getD]
  have step := same_odd_step len hu ht (by rw [terms_length])
  change Sync (terms (105*k+50) 10 ++ [next _]) (terms (105*k+49) 10 ++ [next _])
  rw [step]
  exact sync_snoc len hu ht _

theorem adjacent_tail (k : ℕ) (hp : (210*k+89).Prime) (m : ℕ) (hm : 11 ≤ m) :
    b (105*k+50) m = b (105*k+49) m := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  exact equal_row_tail (adjacent_sync k hp) j

theorem infinitely_many_adjacent_tails (bound : ℕ) :
    ∃ n > bound, ∀ m ≥ 11, b n m = b (n-1) m := by
  obtain ⟨p, hbound, hp, heq⟩ := Nat.forall_exists_prime_gt_and_modEq (2*bound+210)
    (q := 210) (a := 89) (by decide) (by decide)
  have hr : p%210 = 89 := heq
  let k := p/210
  have hpk : 210*k+89 = p := by dsimp [k]; omega
  refine ⟨105*k+50, by omega, ?_⟩
  intro m hm
  have hrow : 105*k+50-1=105*k+49 := by omega
  rw [hrow]
  exact adjacent_tail k (hpk ▸ hp) m hm

end A397755Transfer
#print axioms A397755Transfer.adjacent_tail
#print axioms A397755Transfer.infinitely_many_adjacent_tails
