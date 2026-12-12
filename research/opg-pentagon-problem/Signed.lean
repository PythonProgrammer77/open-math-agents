import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Finset.Card

namespace PentagonSigned
open SimpleGraph
private abbrev C₅ := cycleGraph 5

def Allows (strict : Bool) (x y : Fin 5) : Prop :=
  if strict then x ≠ y else ¬ C₅.Adj x y

private instance (t : Bool) (x y : Fin 5) : Decidable (Allows t x y) := by unfold Allows; infer_instance
private theorem symmetric : ∀ t x y, Allows t x y → Allows t y x := by decide
private theorem spare : ∀ (x y z : Fin 5) (t : Bool), ∃ d : Fin 5,
    d ≠ x ∧ d ≠ y ∧ Allows t d z := by decide
private theorem independent : ∀ x y : Bool,
    ¬ C₅.Adj (if x then 0 else 2) (if y then 0 else 2) := by decide

/-- The subcubic condition in neighbour form, avoiding a choice of finite indexing. -/
def AtMostThree {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ v a b, a ≠ b → G.Adj v a → G.Adj v b → ∃ c, ∀ x, G.Adj v x → x = a ∨ x = b ∨ x = c

theorem ofDegreeBound {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ∀ v, G.degree v ≤ 3) : AtMostThree G := by
  classical
  intro v a b hab ha hb
  let s := (G.neighborFinset v).erase a
  have aMem : a ∈ G.neighborFinset v := by simpa using ha
  have bMem : b ∈ s := by simp [s,hab.symm,hb]
  have hs : s.card = (G.neighborFinset v).card - 1 := Finset.card_erase_of_mem aMem
  have ht := Finset.card_erase_of_mem bMem
  have bound := d v
  change (G.neighborFinset v).card ≤ 3 at bound
  have few : (s.erase b).card ≤ 1 := by omega
  by_cases existsC : ∃ c, c ∈ s.erase b
  · obtain ⟨c,hc⟩ := existsC
    refine ⟨c, fun x hx => ?_⟩
    by_cases he : x=a
    · exact Or.inl he
    by_cases he' : x=b
    · exact Or.inr (Or.inl he')
    exact Or.inr (Or.inr ((Finset.card_le_one.mp few) x (by simp [s,he,he',hx]) c hc))
  · exact ⟨a, by intro x hx; by_contra! hn; apply existsC; exact ⟨x, by simp_all [s]⟩⟩

/-- Select colours for arbitrary mixtures of strict (inequality) and weak
(pentagon nonadjacency) edge constraints on a finite subcubic graph. -/
theorem signedColour {V : Type*} [LinearOrder V] (G : SimpleGraph V) (tag : V → V → Bool)
    (sym : ∀ x y, tag x y = tag y x) (subcubic : AtMostThree G) (S : Finset V) :
    ∃ f : V → Fin 5, ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → Allows (tag x y) (f x) (f y) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hasTwo : ∃ v ∈ S, ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ G.Adj v a ∧
        tag v a = true ∧ G.Adj v b ∧ tag v b = true
    · obtain ⟨v,hv,a,_,b,_,hab,hva,hta,hvb,htb⟩ := hasTwo
      obtain ⟨w,all⟩ := subcubic v a b hab hva hvb
      obtain ⟨f,hf⟩ := ih (S.erase v) (Finset.erase_ssubset hv)
      obtain ⟨d,da,db,dw⟩ := spare (f a) (f b) (f w) (tag v w)
      have ext (x : V) (hx : G.Adj v x) : Allows (tag v x) d (f x) := by
        rcases all x hx with rfl|rfl|rfl
        · simpa [Allows,hta] using da
        · simpa [Allows,htb] using db
        · exact dw
      refine ⟨fun x => if x=v then d else f x, ?_⟩
      intro x hx y hy hxy
      by_cases ex : x=v
      · subst x; simpa [hxy.ne.symm] using ext y hxy
      by_cases ey : y=v
      · subst y
        simpa [ex,sym v x] using symmetric _ _ _ (ext x hxy.symm)
      simpa [ex,ey] using hf x (by simp [hx,ex]) y (by simp [hy,ey]) hxy
    · let chosen (x : V) : Prop := ∃ y ∈ S, G.Adj x y ∧ tag x y=true ∧ x<y
      let f (x : V) : Fin 5 := if chosen x then 0 else 2
      have split (x y : V) (hx : x∈S) (hy : y∈S) (adj : G.Adj x y) (st : tag x y=true)
          (lt : x<y) : f x ≠ f y := by
        have hx' : chosen x := ⟨y,hy,adj,st,lt⟩
        have hy' : ¬ chosen y := by
          rintro ⟨z,hz,hyz,st',lt'⟩
          exact hasTwo ⟨y,hy,x,hx,z,hz,(lt_trans lt lt').ne,adj.symm,(sym y x).trans st,hyz,st'⟩
        simp [f,hx',hy']
      refine ⟨f, fun x hx y hy hxy => ?_⟩
      cases st : tag x y with
      | false =>
        by_cases px : chosen x <;> by_cases py : chosen y <;> simp [Allows,f,px,py] <;> decide
      | true =>
        change f x ≠ f y
        rcases lt_or_gt_of_ne hxy.ne with h|h
        · exact split x y hx hy hxy st h
        · exact (split y x hy hx hxy.symm ((sym y x).trans st) h).symm

#print axioms ofDegreeBound
#print axioms signedColour
end PentagonSigned
