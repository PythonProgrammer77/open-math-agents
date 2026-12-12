import Mathlib.Combinatorics.SimpleGraph.CycleGraph

namespace PentagonSpectrum
open SimpleGraph
private abbrev C₅ := cycleGraph 5

/-- Normalise the first external colour to zero by rotation. The two possible
signs of the interior colour difference are the two dihedral orientations. -/
def Realises (d z : Fin 5) : Prop := ∃ t : Fin 5,
  C₅.Adj 0 t ∧ (C₅.Adj z (t + d) ∨ C₅.Adj z (t - d))
private instance (d z : Fin 5) : Decidable (Realises d z) := by unfold Realises; infer_instance

theorem classify : ∀ d z : Fin 5, Realises d z ↔
    if d = 0 then ¬ C₅.Adj 0 z else if C₅.Adj 0 d then z ≠ 0 else True := by decide

#print axioms classify
end PentagonSpectrum
