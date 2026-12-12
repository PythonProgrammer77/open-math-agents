import Hall
namespace RocheWalk.RelaxedExample

/-- This is a static assignment of successors, not an A088643 row. The
component beginning at 80 ends at 7 and other visited vertices lie in cycles. -/
def successorTable : List ℕ := [0, 0, 0, 4, 9, 12, 7, 0, 3, 14, 13, 8, 19, 6, 5, 16, 15, 20, 23, 10, 11, 32, 21, 24, 35, 22, 17, 26, 25, 18, 31, 28, 29, 34, 27, 44, 47, 36, 33, 40, 49, 42, 37, 30, 45, 38, 43, 50, 41, 58, 39, 62, 57, 60, 59, 48, 53, 56, 55, 54, 71, 52, 51, 64, 67, 72, 61, 46, 63, 70, 69, 68, 79, 66, 65, 76, 75, 74, 73, 78, 77]

def successor (x : ℕ) := successorTable.getD x 0
def vertices := (List.range 78).map (3 + ·)
def outputs := vertices.map successor

def adjacencyOK (x : ℕ) := decide (successor x=0 ↔ x=7) &&
  decide (successor x=0 ∨ ((x+successor x).Prime ∧ successor x≠x))

def missingOK (x : ℕ) := [1,2].all fun u => decide ((u+x).Prime → u<successor x)

def comparisonsOK (x : ℕ) := vertices.all fun z => decide (x≠z → (x+z).Prime → z ≤ successor x ∨ x ≤ successor z)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem two_sided_comparisons_allow_cycles :
    vertices.all adjacencyOK = true ∧ vertices.all missingOK = true ∧
    vertices.all comparisonsOK = true ∧ outputs.Nodup ∧
    outputs.toFinset=insert 0 (Finset.Icc 3 79) ∧
    successor^[55] 80=7 ∧ successor 7=0 ∧ successor 15=16 ∧ successor 16=15 := by
  decide +kernel

#print axioms two_sided_comparisons_allow_cycles
end RocheWalk.RelaxedExample
