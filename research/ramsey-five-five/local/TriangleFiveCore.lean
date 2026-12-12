import Init

universe u

namespace RamseyFive

/-- Five named vertices form an ordered clique if all ten indicated edges exist. -/
def Five {V : Type u} (edge : V → V → Prop) (a b c d e : V) : Prop :=
  edge a b ∧ edge a c ∧ edge a d ∧ edge a e ∧ edge b c ∧ edge b d ∧
  edge b e ∧ edge c d ∧ edge c e ∧ edge d e

/-- In a two-coloring with no monochromatic five-clique, four distinct outside
vertices cannot all complete the same triangle when v is already a common neighbor.
Apply this with the two adjacency relations of a simple graph and its complement. -/
theorem no_four_external {V : Type u} (red blue : V → V → Prop)
    (redFree : ∀ a b c d e, ¬ Five red a b c d e)
    (blueFree : ∀ a b c d e, ¬ Five blue a b c d e)
    (total : ∀ a b, a ≠ b → red a b ∨ blue a b)
    (q r s v a b c d : V) (qr : red q r) (qs : red q s) (rs : red r s)
    (distinct : Five (fun x y : V => x ≠ y) v a b c d)
    (common : ∀ x, x = v ∨ x = a ∨ x = b ∨ x = c ∨ x = d →
      red q x ∧ red r x ∧ red s x) : False := by
  let S := fun x => x = v ∨ x = a ∨ x = b ∨ x = c ∨ x = d
  have forced (x y : V) (hx : S x) (hy : S y) (ne : x ≠ y) : blue x y := by
    obtain ⟨qx, rx, sx⟩ := common x hx
    obtain ⟨qy, ry, sy⟩ := common y hy
    cases total x y ne with
    | inr h => exact h
    | inl h => exact False.elim (redFree q r s x y ⟨qr,qs,qx,qy,rs,rx,ry,sx,sy,h⟩)
  have hv : S v := Or.inl rfl
  have ha : S a := Or.inr (Or.inl rfl)
  have hb : S b := Or.inr (Or.inr (Or.inl rfl))
  have hc : S c := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  have hd : S d := Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  obtain ⟨va,vb,vc,vd,ab,ac,ad,bc,bd,cd⟩ := distinct
  exact blueFree v a b c d ⟨forced _ _ hv ha va, forced _ _ hv hb vb,
    forced _ _ hv hc vc, forced _ _ hv hd vd, forced _ _ ha hb ab,
    forced _ _ ha hc ac, forced _ _ ha hd ad, forced _ _ hb hc bc,
    forced _ _ hb hd bd, forced _ _ hc hd cd⟩

#print axioms no_four_external
end RamseyFive
