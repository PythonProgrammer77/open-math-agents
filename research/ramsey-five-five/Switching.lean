import Mathlib.Data.Bool.Basic

namespace RamseySwitching

/-- The edge changes colour exactly when its endpoints lie on opposite sides. -/
def switch (edge left right : Bool) : Bool := (edge ^^ left) ^^ right

private theorem solveAtRoot : ∀ a r s t : Bool,
    switch a r s = t ↔ s = switch a r t := by decide

private theorem solveTriangle : ∀ a b c r t : Bool,
    switch c (switch a r t) (switch b r t) = t ↔ ((a ^^ b) ^^ c) = t := by decide

/-- All edges on a root and a set of other vertices have colour t after
switching exactly when the root determines the other sides and the
triangles through it have the required parity. -/
theorem monochromatic_iff {V : Type*} (edge : V → V → Bool) (side : V → Bool)
    (root : V) (members : V → Prop) (t : Bool) :
    ((∀ x, members x → switch (edge root x) (side root) (side x) = t) ∧
     (∀ x y, members x → members y → x ≠ y → switch (edge x y) (side x) (side y) = t)) ↔
    ((∀ x, members x → side x = switch (edge root x) (side root) t) ∧
     (∀ x y, members x → members y → x ≠ y → ((edge root x ^^ edge root y) ^^ edge x y) = t)) := by
  constructor
  · rintro ⟨rootEdges, edges⟩
    have h (x : V) (hx : members x) := (solveAtRoot _ _ _ _).mp (rootEdges x hx)
    refine ⟨h, ?_⟩
    intro x y hx hy ne
    apply (solveTriangle _ _ _ (side root) t).mp
    rw [← h x hx, ← h y hy]
    exact edges x y hx hy ne
  · rintro ⟨h, triangles⟩
    refine ⟨fun x hx => (solveAtRoot _ _ _ _).mpr (h x hx), ?_⟩
    intro x y hx hy ne
    rw [h x hx, h y hy]
    exact (solveTriangle _ _ _ _ _).mpr (triangles x y hx hy ne)

#print axioms monochromatic_iff

end RamseySwitching
