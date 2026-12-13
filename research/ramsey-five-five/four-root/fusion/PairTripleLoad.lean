prelude
import Init.Core
universe u
namespace RamseyMarkedLoad

def Five {V : Type u} (edge : V → V → Prop) (a b c d e : V) : Prop :=
  edge a b ∧ edge a c ∧ edge a d ∧ edge a e ∧ edge b c ∧ edge b d ∧
  edge b e ∧ edge c d ∧ edge c e ∧ edge d e

/-- Four vertices with a common red root cannot all be blue to the same blue triangle. -/
theorem common_blue_load_three {V : Type u} (red blue : V → V → Prop)
    (redFree : ∀ a b c d e, ¬ Five red a b c d e)
    (blueFree : ∀ a b c d e, ¬ Five blue a b c d e)
    (total : ∀ a b, a ≠ b → red a b ∨ blue a b)
    (s t u root a b c d : V) (st : blue s t) (su : blue s u) (tu : blue t u)
    (ra : red root a) (rb : red root b) (rc : red root c) (rd : red root d)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (miss : ∀ x, x = a ∨ x = b ∨ x = c ∨ x = d → blue s x ∧ blue t x ∧ blue u x) : False := by
  let inside := fun x : V => x = a ∨ x = b ∨ x = c ∨ x = d
  have forced (x y : V) (hx : inside x) (hy : inside y) (ne : x ≠ y) : red x y := by
    have hxBlue := miss x hx
    have hyBlue := miss y hy
    exact (total x y ne).elim (fun hr => hr) (fun hblue =>
      False.elim (blueFree s t u x y
        ⟨st,su,hxBlue.1,hyBlue.1,tu,hxBlue.2.1,hyBlue.2.1,hxBlue.2.2,hyBlue.2.2,hblue⟩))
  have ha : inside a := Or.inl rfl
  have hb : inside b := Or.inr (Or.inl rfl)
  have hc : inside c := Or.inr (Or.inr (Or.inl rfl))
  have hd : inside d := Or.inr (Or.inr (Or.inr rfl))
  exact redFree root a b c d ⟨ra,rb,rc,rd,forced _ _ ha hb ab,forced _ _ ha hc ac,
    forced _ _ ha hd ad,forced _ _ hb hc bc,forced _ _ hb hd bd,forced _ _ hc hd cd⟩

/-- Strict reciprocal separation in census case 8059, after clearing positive denominators. -/
theorem case8059_separates : 121 * 67 < 3 * 2856 := by decide

#print axioms common_blue_load_three
#print axioms case8059_separates
end RamseyMarkedLoad
