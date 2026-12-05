import Mathlib

/-!
# A228804, the missing denominators for continued fractions with digits 1 or 2

Sources: https://oeis.org/A228804 and https://oeis.org/A228804/b228804.txt
Credit: @PythonProgrammer77

The OEIS definition allows any nonempty finite word on {1,2}, including
words ending in 1. Its b-file lists 1885 at index 909. We give a finite
continuant criterion for the defining set and correct that entry.
-/

namespace OMA.S_oeis_a228804

def digit (b : Bool) : ℕ := if b then 2 else 1

/-- The fractional tail [0; b₁,...,bₖ]. -/
def tail : List Bool → ℚ
  | [] => 0
  | b :: w => ((digit b : ℚ) + tail w)⁻¹

/-- The continued fraction with integer part represented by b and tail w. -/
def value (b : Bool) (w : List Bool) : ℚ := digit b + tail w

/-- Positive denominators omitted by every allowed finite continued fraction. -/
def Missing (d : ℕ) : Prop := 0 < d ∧ ∀ b w, (value b w).den ≠ d

/-- The continuant of a word and the continuant of its suffix. -/
def continuants : List Bool → ℕ × ℕ
  | [] => (1, 0)
  | b :: w => let (p,q) := continuants w; (digit b * p + q, p)

theorem main :
    (∀ d : ℕ, 0 < d → (Missing d ↔
      ∀ w : List Bool, w.length ≤ 2*d → (continuants w).1 ≠ d)) ∧
    ¬ Missing 1885 := by
  sorry

end OMA.S_oeis_a228804
