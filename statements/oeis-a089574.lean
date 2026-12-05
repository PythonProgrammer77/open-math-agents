import Mathlib

/-!
# A089574 and the ordered compositions on the fourth subdiagonal of A105552

Sources: https://oeis.org/A089574, https://oeis.org/A105552, https://oeis.org/A006468
Credit: @PythonProgrammer77

At index n ≥ 1 the row sum of the parts is N = n + 7 and the column is N − 3.
Thus a composition of length r and largest part M satisfies M + r = N − 2.
Mark its first part of size M. The other r−1 parts contain just three units
above a baseline of ones. Before the mark each such part is strictly less
than M. After it a part may equal M. This counts every ordered composition
in the cell exactly once, including those with a repeated maximum.
-/

namespace OMA.S_oeis_a089574

/-- Possible positions for a part that receives h excess units.
There are j positions after the mark and b − j before it. -/
def slots (M h : ℕ) (b j : ℚ) : ℚ :=
  (if h + 1 < M then b - j else 0) + (if h + 1 ≤ M then j else 0)

/-- Distribute three units as 3, 2+1, or 1+1+1. The second slot in 2+1
must differ from the first, and the three equal units have unordered slots. -/
def allocations (M : ℕ) (b j : ℚ) : ℚ :=
  let t := slots M 1 b j
  slots M 3 b j + slots M 2 b j * (t - 1) + t * (t - 1) * (t - 2) / 6

/-- Count all positions of the first largest part in a composition of length r. -/
def byLength (M r : ℕ) : ℚ :=
  ∑ j ∈ Finset.range r, allocations M ((r : ℚ) - 1) (j : ℚ)

/-- Fourth subdiagonal of A105552, starting at row 8. The largest part is
at least 2, hence r ≤ n + 3, and the summand at length zero vanishes. -/
def a (n : ℕ) : ℚ :=
  ∑ r ∈ Finset.range (n + 4), byLength (n + 5 - r) r

/-- The polynomial in the OEIS entry for rooted maps with four faces. -/
def maps (n : ℕ) : ℚ :=
  (n : ℚ) * (n + 1) * (n + 2) * (2 * (n : ℚ)^3 + 33 * (n : ℚ)^2 + 142 * n + 123) / 360

theorem main : ∀ n : ℕ, a (n + 1) = maps (n + 1) - maps n := by
  sorry

end OMA.S_oeis_a089574
