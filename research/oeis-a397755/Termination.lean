import Family
namespace A397755Transfer
open OMA.S_oeis_a397755

private theorem prefix_getD {a m i : ℕ} (hi : i < (terms a m).length) (j : ℕ) :
    (terms a (m+j)).getD i 0 = (terms a m).getD i 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.add_succ, terms, List.getD_append, ih]
    rw [terms_length] at hi ⊢
    omega

private theorem earlier_positive (k : ℕ) (hp : (210*k+89).Prime) (n : ℕ)
    (hn : n=105*k+50 ∨ n=105*k+49) (m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ 10) :
    0 < b n m := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le h2
  have h := prefix_getD (a := n) (m := m) (i := m-1) (by rw [terms_length]; omega) j
  rw [← hj] at h
  unfold b
  rw [← h]
  rcases hn with rfl | rfl
  · rw [prefix_right k hp]
    interval_cases m <;> norm_num [List.getD] <;> omega
  · rw [prefix_left k hp]
    interval_cases m <;> norm_num [List.getD] <;> omega

theorem adjacent_zero_iff (k : ℕ) (hp : (210*k+89).Prime) (m : ℕ) (hm : 1 ≤ m) :
    b (105*k+50) m = 0 ↔ b (105*k+49) m = 0 := by
  by_cases h : 11 ≤ m
  · rw [adjacent_tail k hp m h]
  · have hr := earlier_positive k hp _ (Or.inl rfl) m hm (by omega)
    have hl := earlier_positive k hp _ (Or.inr rfl) m hm (by omega)
    omega

theorem infinitely_many_equivalent_rows (bound : ℕ) :
    ∃ n > bound, ∀ m ≥ 1, b n m = 0 ↔ b (n-1) m = 0 := by
  obtain ⟨p, hbound, hp, heq⟩ := Nat.forall_exists_prime_gt_and_modEq (2*bound+210)
    (q := 210) (a := 89) (by decide) (by decide)
  have hr : p%210 = 89 := heq
  let k := p/210
  have hpk : 210*k+89 = p := by dsimp [k]; omega
  refine ⟨105*k+50, by omega, ?_⟩
  intro m hm
  have hrow : 105*k+50-1=105*k+49 := by omega
  rw [hrow]
  exact adjacent_zero_iff k (hpk ▸ hp) m hm

end A397755Transfer
#print axioms A397755Transfer.adjacent_zero_iff
#print axioms A397755Transfer.infinitely_many_equivalent_rows
