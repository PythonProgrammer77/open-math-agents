import Race
import Energy

namespace DivReflect
open OMA.S_oeis_a345877

private def centered (i n : ℕ) : ℤ := ((i:ℤ)+2)*(a i n)-(n+1:ℕ)
private def energy (i n : ℕ) : ℕ := (2*centered i n+((i:ℤ)+1)+1).natAbs
private def weight (i n : ℕ) : ℕ := (i+1)*energy i n+lag (i+1) (a i n)

theorem right_descent (i n : ℕ) (hi : 0 < i) (hn : 0<n) (loss : ¬leftWins i n) :
    weight i (jump i n) < weight i n := by
  let q : ℤ := (i:ℤ)+1
  let x := a i n
  let y := n+1-x
  let r := lag (i+1) y
  let v := a i (jump i n)
  let b : ℤ := (x:ℤ)-v
  have hbnd := (bounds i n hi hn).2
  have hy : (y:ℤ)=(n:ℤ)+1-x := by dsimp [y,x]; omega
  have hv : v=(y+r)/(i+1) := right_value i n hi hn loss
  have hd : (i+1) ∣ y+r := lag_dvd _ _ (by omega)
  have mult : (i+1)*v = y+r := by rw [hv]; exact Nat.mul_div_cancel' hd
  have mulz : q*(v:ℤ)=(y:ℤ)+r := by dsimp [q]; exact_mod_cast mult
  have jn : jump i n=n+2*r+2 := by rw [jump,if_neg loss]
  have zz : centered i n=q*b+r := by
    dsimp [centered,b,q,x,v] at *
    nlinarith [hy,mulz]
  have znew : centered i (jump i n) = -b-r-2 := by
    change (((i:ℤ)+2)*(v:ℤ)-((jump i n+1:ℕ):ℤ))=_
    rw [jn]
    push_cast
    dsimp [b,q] at *
    nlinarith [hy,mulz]
  have small := lag_lt (show 0 < i+1 by omega) y
  have newBound := lag_lt (show 0 < i+1 by omega) v
  by_cases h : b= -1
  · have eq : v=x+1 := by dsimp [b] at h; omega
    have ze : 2*centered i (jump i n)+q+1 = -(2*centered i n+q+1) := by
      rw [zz,znew,h]; ring
    have ee : energy i (jump i n)=energy i n := by
      change (2*centered i (jump i n)+q+1).natAbs = (2*centered i n+q+1).natAbs
      rw [ze,Int.natAbs_neg]
    have less : r<lag (i+1) x := Nat.lt_of_not_ge loss
    have dec := lag_succ (show 0 < i+1 by omega) (show 0<lag (i+1) x by omega)
    simp only [weight,ee]
    change _+lag (i+1) v < _+lag (i+1) x
    rw [eq]; omega
  · have sq : 2≤q := by dsimp [q]; omega
    have ri : (r:ℤ)<q := by dsimp [q]; exact_mod_cast small
    have hlt := energy_outside sq (show 0≤(r:ℤ) by positivity) ri h
    rw [←znew,←zz] at hlt
    have ee : energy i (jump i n)<energy i n := by
      rw [Int.abs_eq_natAbs,Int.abs_eq_natAbs] at hlt
      exact_mod_cast hlt
    have zm := Nat.mul_le_mul_left (i+1) (show energy i (jump i n)+1≤energy i n by omega)
    rw [Nat.mul_add,Nat.mul_one] at zm
    change (i+1)*energy i (jump i n)+lag (i+1) v < (i+1)*energy i n+lag (i+1) x
    omega

theorem eventual_left (i n : ℕ) (hi : 0 < i) (hn : 0<n) :
    ∃ k : ℕ, leftWins i ((jump i)^[k] n) := by
  suffices aux : ∀ W t, 0<t → weight i t=W → ∃ k, leftWins i ((jump i)^[k] t) by
    exact aux _ n hn rfl
  intro W
  induction W using Nat.strong_induction_on with
  | h W ih =>
    intro t pos hw
    by_cases win : leftWins i t
    · exact ⟨0,win⟩
    · have dec := right_descent i t hi pos win
      obtain ⟨k,hk⟩ := ih (weight i (jump i t)) (by omega) _ (lt_trans pos (jump_gt i t)) rfl
      exact ⟨k+1,by simpa [Function.iterate_succ_apply] using hk⟩

#print axioms right_descent
#print axioms eventual_left
end DivReflect
