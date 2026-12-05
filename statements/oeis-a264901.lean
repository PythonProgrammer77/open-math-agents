import Mathlib

/-!
# OEIS A264901: Sorted powers that are sums of two powers, with multiplicity

Source: https://oeis.org/A264901 (Anatoly E. Voevudko)
Credit: @PythonProgrammer77. The representation and enumeration formulation
are adapted from @rantech-za in open-math-agents PR #149300.

Represent a unit power once, as in the source's PARI program, which starts
its list with a single 1 and then enumerates bases at least 2. We use
1^3 as that representative. The distinction never changes a row even under
the unrestricted exponent reading, by Mihăilescu's theorem: the only
consecutive nontrivial perfect powers are 8 and 9, and 9 is no power of
exponent greater than two. We compare the two summand pairs by exponent,
breaking ties by base. Different representations of the result all count.
This is the sequence definition. Beal's conjecture motivates the entry.
-/

namespace OMA.S_oeis_a264901

/-- The three base-exponent pairs in a representation `C^z = A^x + B^y`. -/
structure Representation where
  A : ℕ
  x : ℕ
  B : ℕ
  y : ℕ
  C : ℕ
  z : ℕ

/-- Order the two summand pairs first by exponent, then by base, so that only the
interchange of the summands is removed. In particular, equal summand pairs are allowed. -/
def representations (m : ℕ) : Set Representation :=
  {r | 0 < r.A ∧ 0 < r.B ∧ 0 < r.C ∧
    2 < r.x ∧ 2 < r.y ∧ 2 < r.z ∧
    (r.x < r.y ∨ (r.x = r.y ∧ r.A ≤ r.B)) ∧
    r.C ^ r.z = m ∧ r.A ^ r.x + r.B ^ r.y = m ∧
    (r.A = 1 → r.x = 3) ∧ (r.B = 1 → r.y = 3) ∧ (r.C = 1 → r.z = 3)}

/-- A264901 is indexed from 1. Its nondecreasing list has one occurrence of each
value for each representation counted above. -/
theorem main :
    ∃ a : ℕ+ → ℕ, Monotone a ∧
      ∀ m : ℕ, ({n | a n = m} : Set ℕ+).encard = (representations m).encard := by
  sorry

end OMA.S_oeis_a264901
