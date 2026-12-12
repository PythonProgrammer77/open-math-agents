import Mathlib.Combinatorics.SimpleGraph.CycleGraph
open SimpleGraph
example : ¬ ∃ c : Fin 5, (∃ x, (cycleGraph 5).Adj c x ∧ (cycleGraph 5).Adj x 0) ∧
 (∃ x, (cycleGraph 5).Adj c x ∧ (cycleGraph 5).Adj x 1) ∧
 (∃ x, (cycleGraph 5).Adj c x ∧ (cycleGraph 5).Adj x 2) := by decide
