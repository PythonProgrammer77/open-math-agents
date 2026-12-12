import Capacity

open SimpleGraph
namespace RamseySignedCells

variable {V : Type*} [DecidableEq V]

/-- A cell red to a red clique and blue to a blue clique is itself a
smaller asymmetric Ramsey graph. The roots can have arbitrary crossing
colors, so the statement applies to simultaneous neighborhoods. -/
theorem cell_cliques (G : SimpleGraph V) (A B C : Finset V) (p q : ℕ)
    (red : G.CliqueFree 5) (blue : Gᶜ.CliqueFree 5)
    (rsize : A.card + p = 5) (bsize : B.card + q = 5)
    (ar : G.IsClique A) (bb : Gᶜ.IsClique B)
    (da : Disjoint A C) (db : Disjoint B C)
    (inred : ∀ a ∈ A, ∀ c ∈ C, G.Adj a c)
    (inblue : ∀ b ∈ B, ∀ c ∈ C, Gᶜ.Adj b c) :
    (∀ X ⊆ C, ¬ G.IsNClique p X) ∧ (∀ Y ⊆ C, ¬ Gᶜ.IsNClique q Y) := by
  constructor
  · intro X sub cl
    have avoid : G.CliqueFree (A.card + X.card) := by rw [cl.card_eq, rsize]; exact red
    exact (RamseyCapacity.cross_forbidden G (Finset.disjoint_of_subset_right sub da)
      ar cl.isClique avoid) (fun a ha c hc => inred a ha c (sub hc))
  · intro Y sub cl
    have avoid : Gᶜ.CliqueFree (B.card + Y.card) := by rw [cl.card_eq, bsize]; exact blue
    exact (RamseyCapacity.cross_forbidden Gᶜ (Finset.disjoint_of_subset_right sub db)
      bb cl.isClique avoid) (fun b hb c hc => inblue b hb c (sub hc))

/-- Turn an independently established smaller Ramsey bound into a numerical
bound on a simultaneous cell. -/
theorem capacity {G : SimpleGraph V} (C : Finset V) (p q R : ℕ)
    (clear : (∀ X ⊆ C, ¬ G.IsNClique p X) ∧ (∀ Y ⊆ C, ¬ Gᶜ.IsNClique q Y))
    (smaller : ∀ T : Finset V, T.card = R →
      (∃ X ⊆ T, G.IsNClique p X) ∨ (∃ Y ⊆ T, Gᶜ.IsNClique q Y)) :
    C.card < R := by
  by_contra! h
  obtain ⟨T,subset,card⟩ := Finset.exists_subset_card_eq h
  rcases smaller T card with ⟨X,hx,cl⟩ | ⟨Y,hy,cl⟩
  · exact clear.1 X (hx.trans subset) cl
  · exact clear.2 Y (hy.trans subset) cl

#print axioms cell_cliques
#print axioms capacity
end RamseySignedCells
