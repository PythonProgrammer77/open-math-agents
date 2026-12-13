module
public import Mathlib.Combinatorics.SimpleGraph.Clique

public section
namespace RamseyTransversal

/-- Labels assigned to a cell of each allowed size. -/
def labels (i s : Fin 4) : Finset (Fin 4) :=
  if s = 0 then ∅ else if s = 1 then {i} else if s = 2 then {0, 1}
  else Finset.univ.erase i

/-- The two exceptional matching capacities for the small-link catalogs. -/
def required (a b : Fin 4) : Nat :=
  if a = 1 ∧ b = 1 then 0 else if a = 3 ∧ b = 3 then 2 else min a.val b.val

theorem correct_size : ∀ i s : Fin 4, (labels i s).card = s.val := by decide

theorem fits_every_pair : ∀ i j a b : Fin 4, i ≠ j →
    ((labels i a) ∩ (labels j b)).card ≤ required a b := by decide

/-- A graph whose cliques receive distinct labels from a four-element set has no five-clique. -/
theorem clique_free_of_labels {V : Type*} (G : SimpleGraph V) (label : V → Fin 4)
    (different : ∀ {x y : V}, G.Adj x y → label x ≠ label y) : G.CliqueFree 5 := by
  classical
  intro s hs
  have inj : Set.InjOn label (s : Set V) := by
    intro x hx y hy he
    by_contra h
    exact different (hs.isClique hx hy h) he
  have h := Finset.card_le_card (Finset.subset_univ (s.image label))
  rw [Finset.card_image_of_injOn inj, hs.card_eq] at h
  simpa using h

/-- Four independent rows and four red label-cliques exclude monochromatic fives
on the synchronized exterior parts. -/
theorem projected_graph {V : Type*} (G : SimpleGraph V) (row col : V → Fin 4)
    (red : ∀ {x y : V}, G.Adj x y → row x ≠ row y)
    (aligned : ∀ {x y : V}, x ≠ y → col x = col y → G.Adj x y) :
    G.CliqueFree 5 ∧ Gᶜ.CliqueFree 5 := by
  refine ⟨clique_free_of_labels G row red, clique_free_of_labels Gᶜ col ?_⟩
  intro x y h he
  have h' := (G.compl_adj x y).mp h
  exact h'.2 (aligned h'.1 he)

#print axioms correct_size
#print axioms fits_every_pair
#print axioms projected_graph
end RamseyTransversal
