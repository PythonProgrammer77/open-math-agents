import Mathlib.Combinatorics.SimpleGraph.CycleGraph

namespace PentagonClauses

open SimpleGraph

/-- For fixed `side`, these are clauses with at most two literals in the unknowns `marked x`.
The first family covers monochromatic edges. The next two forbid a pair of marks at
the ends of a walk of length one or three. The two marks may be the same vertex. -/
structure Clauses {V : Type*} (G : SimpleGraph V) (side : V → Bool) (marked : V → Prop) : Prop where
  cover : ∀ ⦃x y⦄, G.Adj x y → side x = side y → marked x ∨ marked y
  one : ∀ ⦃x y⦄, G.Adj x y → marked x → ¬ marked y
  three : ∀ ⦃w x y z⦄, G.Adj w x → G.Adj x y → G.Adj y z → marked w → ¬ marked z

private def label (marked near side : Bool) : Fin 5 :=
  if marked then 0 else if side then (if near then 4 else 2) else (if near then 1 else 3)

private theorem edge_table : ∀ (a b n m s t : Bool),
    (a = true → b = false ∧ m = true) → (b = true → n = true) →
    (a = false → b = false → s ≠ t) → (n = true → m = false) →
    (cycleGraph 5).Adj (label a n s) (label b m t) := by decide

/-- Construct a pentagon homomorphism from any satisfying choice of marks. -/
theorem hom_of_clauses {V : Type*} (G : SimpleGraph V) (side : V → Bool)
    (marked : V → Prop) (h : Clauses G side marked) : Nonempty (G →g cycleGraph 5) := by
  classical
  let near (x : V) : Prop := ∃ y, marked y ∧ G.Adj y x
  refine ⟨⟨fun x => label (decide (marked x)) (decide (near x)) (side x), ?_⟩⟩
  intro x y e
  apply edge_table
  · simpa [near] using fun (hx : marked x) =>
      And.intro (h.one e hx) (show near y from ⟨x, hx, e⟩)
  · simpa [near] using fun (hy : marked y) => (show near x from ⟨y, hy, e.symm⟩)
  · simpa using fun (hx : ¬ marked x) (hy : ¬ marked y) eq =>
      (h.cover e eq).elim hx hy
  · simp only [decide_eq_true_eq, decide_eq_false_iff_not, near]
    rintro ⟨w, hw, ewx⟩ ⟨z, hz, ezy⟩
    exact h.three ewx e ezy.symm hw hz

private def targetSide (i : Fin 5) : Bool := decide (i = 2 ∨ i = 4)

private theorem target_cover : ∀ (x y : Fin 5), (cycleGraph 5).Adj x y →
    targetSide x = targetSide y → x = 0 ∨ y = 0 := by decide

private theorem target_one : ∀ (x y : Fin 5), (cycleGraph 5).Adj x y → x = 0 → y ≠ 0 := by decide

private theorem target_three : ∀ (w x y z : Fin 5),
    (cycleGraph 5).Adj w x → (cycleGraph 5).Adj x y → (cycleGraph 5).Adj y z →
    w = 0 → z ≠ 0 := by decide

/-- Exact characterization. If the binary colouring is supplied, testing the remaining
conditions on a finite graph is a 2-SAT problem. -/
theorem hom_iff_clauses {V : Type*} (G : SimpleGraph V) :
    Nonempty (G →g cycleGraph 5) ↔ ∃ (side : V → Bool) (marked : V → Prop),
      Clauses G side marked := by
  constructor
  · rintro ⟨f⟩
    refine ⟨fun x => targetSide (f x), fun x => f x = 0, ?_⟩
    exact ⟨fun {_ _} e => target_cover _ _ (f.map_rel e),
      fun {_ _} e => target_one _ _ (f.map_rel e),
      fun {_ _ _ _} a b c => target_three _ _ _ _ (f.map_rel a) (f.map_rel b) (f.map_rel c)⟩
  · rintro ⟨side, marked, h⟩
    exact hom_of_clauses G side marked h

#print axioms hom_iff_clauses

end PentagonClauses
