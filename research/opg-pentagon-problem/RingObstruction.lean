import Mathlib.Combinatorics.SimpleGraph.CycleGraph

namespace PentagonExperiment

open SimpleGraph

private abbrev C₅ := SimpleGraph.cycleGraph 5

private theorem noTriangle : ∀ a b c : Fin 5,
    C₅.Adj a b → C₅.Adj b c → ¬ C₅.Adj c a := by decide

private theorem twoStepEq {α : Type*} {p q r s t : α}
    (hr : r = p ∨ r = q) (hs : s = p ∨ s = q) (ht : t = p ∨ t = q)
    (hrs : r ≠ s) (hst : s ≠ t) : t = r := by
  grind

/-- On an odd ring of three-edge paths, every homomorphism to the pentagon
uses at least three colours on the junctions. The sequences can be taken
periodic on a finite ring. -/
theorem junctionsNeedThreeColours {V : Type*} {G : SimpleGraph V}
    (f : G →g C₅) (junction first second : ℕ → V)
    (h₁ : ∀ i, G.Adj (junction i) (first i))
    (h₂ : ∀ i, G.Adj (first i) (second i))
    (h₃ : ∀ i, G.Adj (second i) (junction (i + 1)))
    (k : ℕ) (closes : junction (2 * k + 1) = junction 0)
    (a b : Fin 5) : ¬ ∀ i, f (junction i) = a ∨ f (junction i) = b := by
  intro palette
  have different (i : ℕ) : f (junction i) ≠ f (junction (i + 1)) := by
    intro heq
    apply noTriangle (f (junction i)) (f (first i)) (f (second i))
      (f.map_adj (h₁ i)) (f.map_adj (h₂ i))
    simpa only [heq] using f.map_adj (h₃ i)
  have repeatTwo (i : ℕ) : f (junction (i + 2)) = f (junction i) :=
    twoStepEq (palette i) (palette (i + 1)) (palette (i + 2))
      (different i) (different (i + 1))
  have evenColour (n : ℕ) : f (junction (2 * n)) = f (junction 0) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.mul_succ, repeatTwo, ih]
  exact different (2 * k) ((evenColour k).trans (congrArg f closes).symm)

private theorem fourEdges : ∀ a b : Fin 5, ∃ u v w : Fin 5,
    C₅.Adj a u ∧ C₅.Adj u v ∧ C₅.Adj v w ∧ C₅.Adj w b := by decide

private theorem hasNeighbour : ∀ a : Fin 5, ∃ b : Fin 5, C₅.Adj a b := by decide

/-- A two-pole bipartite gadget of large pole distance can interpolate arbitrary
pentagon colours by mapping distance layers into this walk. -/
theorem walkLengthFourPlus (k : ℕ) (a b : Fin 5) :
    ∃ w : C₅.Walk a b, w.length = 4 + k := by
  induction k generalizing a with
  | zero =>
    obtain ⟨u, v, w, h₁, h₂, h₃, h₄⟩ := fourEdges a b
    exact ⟨.cons h₁ (.cons h₂ (.cons h₃ (.cons h₄ .nil))), rfl⟩
  | succ k ih =>
    obtain ⟨u, hu⟩ := hasNeighbour a
    obtain ⟨w, hw⟩ := ih u
    exact ⟨.cons hu w, by simp [hw, Nat.add_assoc]⟩

#print axioms walkLengthFourPlus

#print axioms junctionsNeedThreeColours

end PentagonExperiment
