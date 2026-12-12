import Mathlib.Combinatorics.SimpleGraph.Clique

namespace RamseyLinks
open SimpleGraph

/-- Every clique of order 3 in a graph avoiding both five-cliques and
independent five-sets has at most four common neighbors. -/
theorem common_triangle {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (red : G.CliqueFree 5) (blue : Gᶜ.CliqueFree 5)
    (Q C : Finset V) (tri : G.IsNClique 3 Q)
    (common : ∀ c ∈ C, ∀ q ∈ Q, G.Adj c q) : C.card ≤ 4 := by
  have separate {c : V} (hc : c ∈ C) : c ∉ Q := fun hq => (common c hc c hq).ne rfl
  have independent : Gᶜ.IsClique C := by
    intro a ha b hb ne
    refine ⟨ne, ?_⟩
    intro edge
    have cl₁ : G.IsClique (insert b (Q : Set V)) :=
      tri.isClique.insert (fun q hq _ => common b hb q hq)
    have cl₂ : G.IsClique (insert a (insert b (Q : Set V))) := by
      apply cl₁.insert
      intro q hq _
      rcases hq with rfl | hq
      · exact edge
      · exact common a ha q hq
    apply red (insert a (insert b Q))
    refine ⟨by simpa using cl₂, ?_⟩
    rw [Finset.card_insert_of_notMem (by simp [ne, separate ha]),
      Finset.card_insert_of_notMem (separate hb), tri.card_eq]
  by_contra! large
  exact (blue.mono (by omega : 5 ≤ C.card)) C ⟨independent, rfl⟩

/-- A vertex already common to a triangle consumes one of the four slots. -/
theorem external_triangle {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (red : G.CliqueFree 5) (blue : Gᶜ.CliqueFree 5)
    (Q C : Finset V) (v : V) (hv : v ∉ C) (tri : G.IsNClique 3 Q)
    (inside : ∀ q ∈ Q, G.Adj v q) (outside : ∀ c ∈ C, ∀ q ∈ Q, G.Adj c q) :
    C.card ≤ 3 := by
  have h := common_triangle G red blue Q (insert v C) tri (by
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl | h
    · exact inside
    · exact outside c h)
  rw [Finset.card_insert_of_notMem hv] at h
  omega

#print axioms common_triangle
#print axioms external_triangle
end RamseyLinks
