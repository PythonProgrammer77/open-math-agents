import Returns

namespace DivReflect
open OMA.S_oeis_a345877

theorem jump_size (i n : ℕ) (hi : 0 < i) (hn : 0<n) :
    (i+1)*a i (jump i n) ≤ jump i n := by
  have hb := (bounds i n hi hn).2
  by_cases win : leftWins i n
  · rw [left_value i n hi hn win,Nat.mul_div_cancel' (lag_dvd _ _ (by omega)),jump,if_pos win]
    omega
  · rw [right_value i n hi hn win,Nat.mul_div_cancel' (lag_dvd _ _ (by omega)),jump,if_neg win]
    omega

/-- Arbitrarily late, a division output is at most n/q² up to a constant
depending only on the divisor q. -/
theorem repeated_dip (i B : ℕ) (hi : 0 < i) :
    ∃ n>B, (i+1)^2*a i n ≤ n+(i-1)*i := by
  let q := i+1
  let T := jump i (B+1)
  have tmin : B<T := by have := jump_gt i (B+1); omega
  have walk : ∀ k, T≤(jump i)^[k] T ∧ q*a i ((jump i)^[k] T)≤(jump i)^[k] T := by
    intro k
    induction k with
    | zero => exact ⟨le_rfl,jump_size i _ hi (by omega)⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have strict := jump_gt i ((jump i)^[k] T)
      exact ⟨by omega,jump_size i _ hi (by omega)⟩
  obtain ⟨k,good⟩ := eventual_left i T hi (by omega)
  let s := (jump i)^[k] T
  have hs : q*a i s ≤ s := (walk k).2
  have pos : 0<s := by have := (walk k).1; dsimp [s]; omega
  have ts : T ≤ s := (walk k).1
  have high : B<jump i s := lt_trans (lt_of_lt_of_le tmin ts) (jump_gt i s)
  refine ⟨jump i s,high,?_⟩
  change leftWins i s at good
  let l := lag q (a i s)
  have h1 : q*a i (jump i s)=a i s+l := by
    rw [left_value i s hi pos good]
    exact Nat.mul_div_cancel' (lag_dvd _ _ (by omega))
  have h2 : jump i s=s+2*l+1 := by rw [jump,if_pos good]
  have hl : l ≤ i := by have := lag_lt (show 0<q by dsimp [q]; omega) (a i s); dsimp [q,l] at *; omega
  have prod := Nat.mul_le_mul_left (i-1) hl
  change q^2*a i (jump i s)≤_
  rw [pow_two,Nat.mul_assoc,h1,Nat.mul_add,h2]
  have qi : q=(i-1)+2 := by dsimp [q]; omega
  have sp : q*l=(i-1)*l+2*l := by conv_lhs => rw [qi,Nat.add_mul]
  omega

#print axioms repeated_dip
end DivReflect
