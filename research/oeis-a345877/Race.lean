import Affine

namespace DivReflect
open OMA.S_oeis_a345877

/-- Distance from x to the next multiple of q, including x itself. -/
def lag (q x : ℕ) := (q-x%q)%q

theorem lag_lt {q : ℕ} (hq : 0<q) (x : ℕ) : lag q x < q := Nat.mod_lt _ hq

theorem lag_dvd (q x : ℕ) (hq : 0<q) : q ∣ x+lag q x := by
  have lt := Nat.mod_lt x hq
  have split := Nat.div_add_mod x q
  by_cases h : x%q=0
  · simpa [lag,h] using Nat.dvd_of_mod_eq_zero h
  · have small : q-x%q<q := by omega
    simp only [lag,Nat.mod_eq_of_lt small]
    exact ⟨x/q+1,by rw [Nat.mul_add,Nat.mul_one]; omega⟩

theorem before_lag {q x j : ℕ} (hq : 0<q) (hj : j<lag q x) : ¬ q ∣ x+j := by
  by_cases hr : x%q=0
  · simp [lag,hr] at hj
  · have lt := Nat.mod_lt x hq
    have hc : q-x%q<q := by omega
    simp only [lag,Nat.mod_eq_of_lt hc] at hj
    intro hd
    have z := Nat.mod_eq_zero_of_dvd hd
    rw [Nat.add_mod,Nat.mod_eq_of_lt (show j<q by omega),
      Nat.mod_eq_of_lt (show x%q+j<q by omega)] at z
    omega

theorem lag_succ {q x : ℕ} (hq : 0<q) (pos : 0<lag q x) : lag q (x+1)+1=lag q x := by
  by_cases hr : x%q=0
  · simp [lag,hr] at pos
  · have hlt := Nat.mod_lt x hq
    have eq : q-x%q<q := by omega
    simp only [lag,Nat.mod_eq_of_lt eq]
    rw [Nat.add_mod]
    by_cases hq1 : q=1
    · exact False.elim (hr (hq1 ▸ Nat.mod_one x))
    have ho : 1%q=1 := Nat.mod_eq_of_lt (by omega)
    rw [ho]
    by_cases he : x%q+1=q
    · simp [he]; omega
    · have hl : x%q+1<q := by omega
      rw [Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt (show q-(x%q+1)<q by omega)]
      omega

theorem bounds (i n : ℕ) (hi : 0 < i) (hn : 0<n) : 1≤a i n ∧ a i n≤n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hz : n=0
    · subst n; simp [a]
    obtain ⟨p,u⟩ := ih (by omega)
    rw [step_eq _ _ (by omega),step]
    split_ifs with h
    · exact ⟨Nat.div_pos (Nat.le_of_dvd p h) (by omega),by have := Nat.div_le_self (a i n) (i+1); omega⟩
    · omega

theorem race_prefix (i n j : ℕ) (hi : 0 < i) (hn : 0<n)
    (hl : j≤lag (i+1) (a i n)) (hr : j≤lag (i+1) (n+1-a i n)) :
    a i (n+2*j)=a i n+j := by
  have hb := (bounds i n hi hn).2
  induction j with
  | zero => simp
  | succ j ih =>
    have e := ih (by omega) (by omega)
    have h0 := before_lag (x:=a i n) (j:=j) (by omega : 0 < i+1) (by omega)
    have h1 := before_lag (x:=n+1-a i n) (j:=j) (by omega : 0 < i+1) (by omega)
    have er : a i ((n+2*j)+1)=(n+1-a i n)+j := by
      rw [step_eq _ _ (by omega),step,e,if_neg h0]; omega
    rw [show n+2*(j+1)=((n+2*j)+1)+1 by omega,step_eq _ _ (by omega),step,er,if_neg h1]
    omega

def leftWins (i n : ℕ) : Prop := lag (i+1) (a i n) ≤ lag (i+1) (n+1-a i n)
instance (i n : ℕ) : Decidable (leftWins i n) := inferInstanceAs (Decidable (_≤_))

def jump (i n : ℕ) : ℕ := if leftWins i n then n+2*lag (i+1) (a i n)+1 else n+2*lag (i+1) (n+1-a i n)+2

theorem jump_gt (i n : ℕ) : n<jump i n := by unfold jump; split <;> omega

theorem left_value (i n : ℕ) (hi : 0 < i) (hn : 0<n) (win : leftWins i n) :
    a i (jump i n) = (a i n+lag (i+1) (a i n))/(i+1) := by
  rw [jump,if_pos win,step_eq _ _ (by omega),step,race_prefix i n _ hi hn le_rfl win,
    if_pos (lag_dvd _ _ (by omega))]

theorem right_value (i n : ℕ) (hi : 0 < i) (hn : 0<n) (loss : ¬leftWins i n) :
    a i (jump i n) = (n+1-a i n+lag (i+1) (n+1-a i n))/(i+1) := by
  let r := lag (i+1) (n+1-a i n)
  have less : r<lag (i+1) (a i n) := Nat.lt_of_not_ge loss
  have hb := (bounds i n hi hn).2
  have e := race_prefix i n r hi hn less.le le_rfl
  have er : a i ((n+2*r)+1) = n+1-a i n+r := by
    rw [step_eq _ _ (by omega),step,e,if_neg (before_lag (by omega) less)]
    omega
  rw [jump,if_neg loss,show n+2*lag (i+1) (n+1-a i n)+2=(n+2*r+1)+1 by rfl,
    step_eq _ _ (by omega),step,er,if_pos (lag_dvd _ _ (by omega))]

#print axioms left_value
#print axioms right_value
end DivReflect
