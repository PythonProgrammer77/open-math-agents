import Mathlib
namespace FibOffset
/-- Approximate r by a multiple of d≤n, with d exceeding the positive
remainder by nearly half of n throughout the triangular index range. -/
theorem grid {n r : ℕ} (hn : 16 ≤ n) (hr : n < r) (tri : 2*r ≤ n*(n+1)) :
    ∃ l d j : ℕ, 2 ≤ l ∧ d ≤ n ∧ 0 < j ∧ r=l*d+j ∧ n/2-4+j ≤ d := by
  let l := (r-1)/n+1
  let d := (r-1)/l
  let j := (r-1)%l+1
  have nr : n ≠ 0 := by omega
  have low : 2 ≤ l := by
    dsimp [l]
    have : 1 ≤ (r-1)/n := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using (show n ≤ r-1 by omega))
    omega
  have lp : 0 < l := by omega
  have ej : 0 < j := by dsimp [j]; omega
  have jl : j ≤ l := by dsimp [j]; have := Nat.mod_lt (r-1) lp; omega
  have nd : (r-1)%n + n*((r-1)/n)=r-1 := Nat.mod_add_div _ _
  have ll : n*l < r+n := by dsimp [l]; rw [Nat.mul_add]; omega
  have rr : r ≤ n*l := by
    have v := Nat.mod_lt (r-1) (by omega : 0<n)
    dsimp [l]; rw [Nat.mul_add]; omega
  have de : r=l*d+j := by
    have := Nat.mod_add_div (r-1) l
    dsimp [d,j]; omega
  have dn : d≤n := by
    by_contra! hh
    have := Nat.mul_le_mul_left l hh
    rw [Nat.mul_comm n l] at rr
    nlinarith
  have ln : 2*l ≤ n+2 := by
    by_contra! z
    have y := Nat.mul_le_mul_left n z
    nlinarith
  have ar : n+2*j ≤ 2*d+8 := by
    zify at low ll de jl ln ⊢
    have ab := mul_nonneg (by linarith : 0 ≤ (l:ℤ)-2) (by linarith : 0 ≤ (n:ℤ)+2-2*l)
    have bc := mul_le_mul_of_nonneg_left jl (by linarith : (0:ℤ)≤l)
    by_contra! fail
    have extra := mul_le_mul_of_nonneg_left (show 2*(d:ℤ)+9 ≤ n+2*j by omega) (by linarith : (0:ℤ)≤l)
    nlinarith
  refine ⟨l,d,j,low,dn,ej,de,?_⟩
  omega
#print axioms grid
end FibOffset
