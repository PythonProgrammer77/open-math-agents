import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.NormNum

namespace RamseyHeavyQuartetHost

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every two-element vertex set is an edge of the ambient complete graph. -/
abbrev Edge (V : Type*) [DecidableEq V] := {e : Finset V // e.card = 2}

/-- Identification of the edges in a given vertex set with its two-subsets. -/
def insideEquiv (s : Finset V) :
    {e : Edge V // e.val ⊆ s} ≃ ↥(s.powersetCard 2) where
  toFun e := ⟨e.val.val, Finset.mem_powersetCard.mpr ⟨e.property,e.val.property⟩⟩
  invFun u := ⟨⟨u.val,(Finset.mem_powersetCard.mp u.property).2⟩,
      (Finset.mem_powersetCard.mp u.property).1⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem inside_card (s : Finset V) :
    Fintype.card {e : Edge V // e.val ⊆ s} = s.card.choose 2 := by
  exact (Fintype.card_congr (insideEquiv s)).trans
    ((Fintype.card_coe _).trans (Finset.card_powersetCard 2 s))

theorem triangle_edges (s : Finset V) (hs : s.card = 3) :
    (∑ e : Edge V, if e.val ⊆ s then (1 : ℚ) else 0) = 3 := by
  classical
  have h := inside_card s
  rw [Fintype.card_subtype] at h
  have hr : ((Finset.univ.filter (fun (e : Edge V) => e.val ⊆ s)).card : ℚ) = 3 := by
    rw [h,hs]; norm_num
  simpa only [← Finset.sum_filter,Finset.sum_const, nsmul_eq_mul,mul_one] using hr

theorem edge_count_43 : Fintype.card (Edge (Fin 43)) = 903 := by
  change Fintype.card {e : Finset (Fin 43) // e.card=2} = 903
  rw [Fintype.card_finset_len,Fintype.card_fin]
  decide +kernel

/-- The edges of the selected color inside the common-neighbor set of a
fixed edge. Each gives one same-color quartet through the original edge. -/
def internalEdges (s : Finset V) (r : V → V → Prop) [DecidableRel r] :
    Finset (Finset V) :=
  (s.powersetCard 2).filter fun p => ∀ x ∈ p, ∀ y ∈ p, x ≠ y → r x y

theorem empty_common_link (s : Finset V) (r : V → V → Prop) [DecidableRel r]
    (symm : ∀ x y, r x y → r y x)
    (alpha : ∀ p : Finset V, (∀ x ∈ p, ∀ y ∈ p, x ≠ y → ¬r x y) → p.card ≤ 4)
    (empty : (internalEdges s r).card = 0) : s.card ≤ 4 := by
  classical
  apply alpha s
  intro x hx y hy ne edge
  have mem : ({x,y} : Finset V) ∈ internalEdges s r := by
    rw [internalEdges,Finset.mem_filter,Finset.mem_powersetCard]
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hx
      · exact hy
    · simp [ne]
    · intro a ha b hb different
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | exact edge | exact symm _ _ edge | exact (different rfl).elim
  exact (Finset.card_ne_zero_of_mem mem) empty

#print axioms triangle_edges
#print axioms edge_count_43
#print axioms empty_common_link

end RamseyHeavyQuartetHost
