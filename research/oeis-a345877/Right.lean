import Race

namespace DivReflect
open OMA.S_oeis_a345877

theorem left_decreases (i n : ℕ) (hi : 0 < i) (hn : 0<n) (w : leftWins i n)
    (hx : 1<a i n) : a i (jump i n) < a i n := by
  rw [left_value i n hi hn w,Nat.div_lt_iff_lt_mul (by omega)]
  have small := lag_lt (show 0 < i+1 by omega) (a i n)
  have prod := Nat.mul_le_mul_left i (show 2≤a i n by omega)
  nlinarith

theorem left_one (i n : ℕ) (hi : 0 < i) (hn : 0<n) (w : leftWins i n)
    (hx : a i n=1) : ¬ leftWins i (jump i n) := by
  have l1 : lag (i+1) 1=i := by
    unfold lag
    rw [Nat.mod_eq_of_lt (show 1 < i+1 by omega)]
    simp [Nat.mod_eq_of_lt (show i < i+1 by omega)]
  have h := w
  unfold leftWins at h
  rw [hx,l1] at h
  have cut : n+1-1=n := by omega
  rw [cut] at h
  have eq : lag (i+1) n=i := by have := lag_lt (show 0 < i+1 by omega) n; omega
  have hd := lag_dvd (i+1) n (by omega)
  rw [eq] at hd
  have jn : jump i n=n+2*i+1 := by rw [jump,if_pos w,hx,l1]
  have hj : i+1 ∣ jump i n := by
    rw [jn,show n+2*i+1=(n+i)+(i+1) by omega]
    exact dvd_add hd (dvd_refl _)
  have hx' : a i (jump i n)=1 := by
    rw [left_value i n hi hn w,hx,l1,Nat.add_comm 1 i,Nat.div_self (by omega)]
  unfold leftWins
  rw [hx',l1,show jump i n+1-1=jump i n by omega]
  simp [lag,Nat.mod_eq_zero_of_dvd hj,ne_of_gt hi,hi]

theorem eventual_right (i n : ℕ) (hi : 0 < i) (hn : 0<n) :
    ∃ k : ℕ, ¬leftWins i ((jump i)^[k] n) := by
  suffices aux : ∀ W t, 0<t → a i t=W → ∃ k, ¬leftWins i ((jump i)^[k] t) by
    exact aux _ n hn rfl
  intro W
  induction W using Nat.strong_induction_on with
  | h W ih =>
    intro t ht hw
    by_cases w : leftWins i t
    · by_cases hx : a i t=1
      · exact ⟨1,by simpa using left_one i t hi ht w hx⟩
      · have bnd := (bounds i t hi ht).1
        have dec := left_decreases i t hi ht w (by omega)
        obtain ⟨k,hk⟩ := ih _ (by simpa [←hw] using dec) _ (lt_trans ht (jump_gt i t)) rfl
        exact ⟨k+1,by simpa [Function.iterate_succ_apply] using hk⟩
    · exact ⟨0,w⟩

#print axioms eventual_right
end DivReflect
