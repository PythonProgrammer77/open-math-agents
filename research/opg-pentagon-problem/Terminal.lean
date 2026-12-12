import Mathlib.Combinatorics.SimpleGraph.CycleGraph

namespace PentagonTerminal

open SimpleGraph

private abbrev C₅ := SimpleGraph.cycleGraph 5

/-- The two input colours can be independently assigned to leaves adjacent to
an interior pair whose C5 colours are fixed up to a common dihedral symmetry. -/
def LeafPair (a b x y : Fin 5) : Prop :=
  ∃ (k : Fin 5) (reverse : Bool),
    C₅.Adj x ((if reverse then -a else a) + k) ∧
    C₅.Adj y ((if reverse then -b else b) + k)

private instance (a b x y : Fin 5) : Decidable (LeafPair a b x y) := by
  unfold LeafPair
  infer_instance

/-- With two nonadjacent external leaves, either a constant assignment works
or every pair of unequal external colours works. -/
theorem leafPairDichotomy : ∀ a b : Fin 5,
    (∀ x : Fin 5, LeafPair a b x x) ∨ (∀ x y : Fin 5, x ≠ y → LeafPair a b x y) := by decide

private theorem dihedralAdj : ∀ (a b k : Fin 5) (r : Bool), C₅.Adj a b →
    C₅.Adj ((if r then -a else a) + k) ((if r then -b else b) + k) := by decide

/-- Exact projection onto the colours at the original vertices after placing
identical copies of a colourable interior graph and two leaf-attachment edges.
Each edge-index i has selected endpoints src i and dst i. -/
theorem uniformReplacementColourable {V I W : Type*} (B : SimpleGraph W)
    (hB : Nonempty (B →g C₅)) (a b : W) (src dst : I → V)
    (proper : V → Fin 5) (hproper : ∀ i, proper (src i) ≠ proper (dst i)) :
    ∃ (rootColour : V → Fin 5) (copies : I → (B →g C₅)),
      ∀ i, C₅.Adj (rootColour (src i)) (copies i a) ∧
           C₅.Adj (rootColour (dst i)) (copies i b) := by
  classical
  obtain ⟨f⟩ := hB
  have build (v : V → Fin 5) (ok : ∀ i, LeafPair (f a) (f b) (v (src i)) (v (dst i))) :
      ∃ copies : I → (B →g C₅), ∀ i, C₅.Adj (v (src i)) (copies i a) ∧
                                  C₅.Adj (v (dst i)) (copies i b) := by
    choose k r good using ok
    let copies (i : I) : B →g C₅ :=
      ⟨fun w => (if r i then -(f w) else f w) + k i,
       fun {_ _} h => dihedralAdj _ _ _ _ (f.map_adj h)⟩
    exact ⟨copies, good⟩
  rcases leafPairDichotomy (f a) (f b) with constant | unequal
  · exact ⟨fun _ => 0, build (fun _ : V => (0 : Fin 5)) (fun _ => constant 0)⟩
  · exact ⟨proper, build proper (fun i => unequal _ _ (hproper i))⟩

#print axioms leafPairDichotomy
#print axioms uniformReplacementColourable

end PentagonTerminal
