import Mathlib

/-!
# A228803, denominators of finite continued fractions on the digits 1 and 2

Source: https://oeis.org/A228803 and https://oeis.org/A228803/b228803.txt
Credit: @PythonProgrammer77

The sequence lists the distinct reduced denominators in increasing order,
with offset 1. A final digit 1 is allowed. The membership test below works
backwards on a pair of successive continuants by undoing the final recurrence.
-/

namespace OMA.S_oeis_a228803

def digit (b : Bool) : ℕ := if b then 2 else 1

/-- The fractional tail [0; b₁,...,bₖ]. -/
def tail : List Bool → ℚ
  | [] => 0
  | b :: w => ((digit b : ℚ) + tail w)⁻¹

/-- The continued fraction with integer part represented by b and tail w. -/
def value (b : Bool) (w : List Bool) : ℚ := digit b + tail w

/-- The continuant of a word and the continuant of its suffix. -/
def continuants : List Bool → ℕ × ℕ
  | [] => (1, 0)
  | b :: w => let (p,q) := continuants w; (digit b * p + q, p)

/-- Actual reduced denominators of the allowed rational numbers. -/
def IsDenominator (d : ℕ) : Prop := ∃ b w, (value b w).den = d

/-- Undo one continuant step. An empty word has pair (1,0). -/
def accepts (p q : ℕ) : Bool :=
  if q = 0 then p == 1
  else if q ≤ p then
    accepts q (p - q) || (if 2*q ≤ p then accepts q (p - 2*q) else false)
  else false
termination_by p + q
decreasing_by all_goals omega

/-- A finite decision procedure for membership of a given positive denominator. -/
def hasDenominator (d : ℕ) : Bool :=
  (List.range (d + 1)).any (accepts d)

/-- The first sequence term is indexed by 1. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth IsDenominator (n - 1)

theorem main :
    a 1 = 1 ∧ StrictMono (fun i : ℕ => a (i+1)) ∧
    Set.range (fun i : ℕ => a (i+1)) = {d | IsDenominator d} ∧
    (∀ d, hasDenominator d = true ↔ IsDenominator d) ∧
    IsDenominator 720 := by
  sorry

end OMA.S_oeis_a228803
