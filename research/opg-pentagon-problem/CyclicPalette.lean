import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.Ring

namespace PentagonCover

open SimpleGraph

/-- Read a block number as a pentagon colour. Block differences 2 and 3
give adjacent colours. -/
private def blockColour (z : ℤ) : Fin 5 := ⟨((2*z) % 5).toNat, by omega⟩

private theorem block_period (x t : ℤ) : blockColour (x + 5 * t) = blockColour x := by
  apply Fin.ext
  change ((2*(x + 5*t)) % 5).toNat = ((2*x) % 5).toNat
  omega

private theorem block_step (x : ℤ) :
    (cycleGraph 5).Adj (blockColour x) (blockColour (x + 2)) ∧
    (cycleGraph 5).Adj (blockColour x) (blockColour (x + 3)) := by
  have table : ∀ i : Fin 5,
      (cycleGraph 5).Adj i (i + 4) ∧ (cycleGraph 5).Adj i (i + 1) := by decide
  have two : blockColour (x+2) = blockColour x + 4 := by
    apply Fin.ext
    change ((2*(x+2)) % 5).toNat = (((2*x) % 5).toNat + 4) % 5
    omega
  have three : blockColour (x+3) = blockColour x + 1 := by
    apply Fin.ext
    change ((2*(x+3)) % 5).toNat = (((2*x) % 5).toNat + 1) % 5
    omega
  rw [two, three]
  exact table (blockColour x)

private theorem floor_step {p a d : ℤ} (hp : 0 < p) (low : 2*p ≤ d) (high : d ≤ 3*p) :
    (a+d)/p = a/p + 2 ∨ (a+d)/p = a/p + 3 := by
  have l := Int.ediv_le_ediv hp (show a + 2*p ≤ a+d by omega)
  have h := Int.ediv_le_ediv hp (show a+d ≤ a + 3*p by omega)
  rw [Int.add_mul_ediv_right _ _ hp.ne'] at l h
  omega

/-- For p = 2s+1 the integer variable i denotes a sheet modulo p. -/
def sheetColour (s p i : ℤ) : Fin 5 := blockColour (5*s*i / p)

theorem sheet_period {s p : ℤ} (hp : 0 < p) (i t : ℤ) :
    sheetColour s p (i + t*p) = sheetColour s p i := by
  unfold sheetColour
  rw [show 5*s*(i+t*p) = 5*s*i + (5*(s*t))*p by ring,
    Int.add_mul_ediv_right _ _ hp.ne', block_period]

/-- An odd step of absolute size at most p/5 always gives a pentagon edge. -/
theorem odd_step {s p b : ℤ} (hp : 0 < p) (odd_p : p = 2*s + 1)
    (lower : -p ≤ 5*(2*b + 1)) (upper : 5*(2*b + 1) ≤ p) (i : ℤ) :
    (cycleGraph 5).Adj (sheetColour s p i) (sheetColour s p (i + (2*b + 1))) := by
  have low : 2*p ≤ 5*(s-b) := by omega
  have high : 5*(s-b) ≤ 3*p := by omega
  have split : 5*s*(i+(2*b+1)) = (5*s*i + 5*(s-b)) + (5*b)*p := by
    rw [odd_p]
    ring
  unfold sheetColour
  rw [split, Int.add_mul_ediv_right _ _ hp.ne', block_period]
  obtain h | h := floor_step (a := 5*s*i) hp low high
  · rw [h]
    exact (block_step _).1
  · rw [h]
    exact (block_step _).2

#print axioms sheet_period
#print axioms odd_step

end PentagonCover
