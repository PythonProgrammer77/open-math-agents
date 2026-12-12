import Mathlib.Combinatorics.SimpleGraph.CycleGraph

namespace PentagonExtension

open SimpleGraph

/-- The two binary colourings describe the outside and the inside, respectively.
The layer increases from 0 on the inside to 3 on the outside. -/
private def colour (layer : Fin 4) (outside inside : Bool) : Fin 5 :=
  match layer, outside, inside with
  | 0, _, false => 3
  | 0, _, true  => 2
  | 1, false, false => 3
  | 1, true, true   => 4
  | 1, false, true  => 2
  | 1, true, false  => 1
  | 2, false, _     => 0
  | 2, true, true   => 4
  | 2, true, false  => 1
  | 3, false, _     => 0
  | 3, true, _      => 1

private theorem edge_table : ∀ (a b : Fin 4) (p q u v : Bool),
    a.val ≤ b.val + 1 → b.val ≤ a.val + 1 →
    (p ≠ q ∨ (a = 0 ∧ b = 0)) →
    (u ≠ v ∨ (a = 3 ∧ b = 3)) →
    (cycleGraph 5).Adj (colour a p u) (colour b q v) := by decide

/-- Glue two bipartite colourings across a band of four layers. The outside colouring may
fail on edges wholly in layer 0, and the inside colouring may fail wholly in layer 3. -/
theorem hom_of_layered_cuts {V : Type*} (G : SimpleGraph V) (layer : V → Fin 4)
    (outside inside : V → Bool)
    (step : ∀ ⦃x y⦄, G.Adj x y → (layer x).val ≤ (layer y).val + 1)
    (outer : ∀ ⦃x y⦄, G.Adj x y →
      outside x ≠ outside y ∨ (layer x = 0 ∧ layer y = 0))
    (inner : ∀ ⦃x y⦄, G.Adj x y →
      inside x ≠ inside y ∨ (layer x = 3 ∧ layer y = 3)) :
    Nonempty (G →g cycleGraph 5) :=
  ⟨⟨fun x => colour (layer x) (outside x) (inside x), fun h =>
    edge_table _ _ _ _ _ _ (step h) (step h.symm) (outer h) (inner h)⟩⟩

#print axioms hom_of_layered_cuts

end PentagonExtension
