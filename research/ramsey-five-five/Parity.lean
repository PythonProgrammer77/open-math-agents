import Mathlib.Combinatorics.SimpleGraph.Clique

namespace RamseySwitching

open Finset SimpleGraph

private theorem at_most_four {V : Type*} (G : SimpleGraph V) (s : Finset V)
    (free : G.CliqueFree 5) (cl : G.IsClique (s : Set V)) : s.card ≤ 4 := by
  by_contra! h
  exact (free.mono (show 5 ≤ s.card by omega)) s ⟨cl, rfl⟩

/-- An eight-set split into two cliques of one colour has to be split four
and four. Relative to any previous four-and-four split, an even number
of vertices must have changed sides. G can be either colour graph. -/
theorem even_changes {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (block original finalSide : Finset V) (eight : block.card = 8)
    (start : original.card = 4) (inside : finalSide ⊆ block)
    (free : G.CliqueFree 5) (left : G.IsClique (finalSide : Set V))
    (right : G.IsClique ((block \ finalSide : Finset V) : Set V)) :
    Even (((original \ finalSide) ∪ (finalSide \ original)).card) := by
  have l := at_most_four G finalSide free left
  have r := at_most_four G (block \ finalSide) free right
  rw [Finset.card_sdiff_of_subset inside] at r
  have finalFour : finalSide.card = 4 := by omega
  have a := Finset.card_sdiff_add_card_inter original finalSide
  have b := Finset.card_sdiff_add_card_inter finalSide original
  rw [Finset.inter_comm finalSide original] at b
  have disj : Disjoint (original \ finalSide) (finalSide \ original) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1
  rw [Finset.card_union_of_disjoint disj]
  exact ⟨(original \ finalSide).card, by omega⟩

#print axioms even_changes

end RamseySwitching
