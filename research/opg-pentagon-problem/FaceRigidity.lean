import Mathlib.Combinatorics.SimpleGraph.CycleGraph

namespace PentagonFace
open SimpleGraph

/-- Once an edge of a pentagon receives oriented colours 0 and 1, all
remaining colours are fixed. Rotating and reflecting covers every boundary edge. -/
theorem orientedFace : ∀ x y z : Fin 5,
    (cycleGraph 5).Adj 1 x → (cycleGraph 5).Adj x y →
    (cycleGraph 5).Adj y z → (cycleGraph 5).Adj z 0 →
    x = 2 ∧ y = 3 ∧ z = 4 := by decide

#print axioms orientedFace
end PentagonFace
