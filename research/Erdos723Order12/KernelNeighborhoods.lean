import Mathlib

/-! Set-theoretic portion of the weight-18 neighborhood bound. -/
open Finset
namespace SignedTwelve.Neighborhoods

theorem exterior_disjoint {P : Type} [DecidableEq P] (S U V : Finset P)
    (s : S.card=18) (u : U.card=24) (v : V.card=24)
    (su : S⊆U) (sv : S⊆V) (joint : 30 ≤ (U∪V).card) :
    Disjoint (U \ S) (V \ S) := by
  have h : S⊆U∩V := fun p hp => mem_inter.mpr ⟨su hp,sv hp⟩
  have eqn := card_union_add_card_inter U V
  have same : S=U∩V := eq_of_subset_of_card_le h (by omega)
  rw [Finset.disjoint_left]
  intro p hp hq
  exact (mem_sdiff.mp hp).2 (same ▸ mem_inter.mpr ⟨(mem_sdiff.mp hp).1,(mem_sdiff.mp hq).1⟩)

theorem at_most_five {I P : Type} [DecidableEq P] (family : Finset I)
    (S outside : Finset P) (U : I → Finset P)
    (s : S.card=18) (cap : outside.card≤31)
    (u : ∀ i∈family, (U i).card=24) (sub : ∀ i∈family, S⊆U i)
    (where_ : ∀ i∈family, U i \ S ⊆ outside)
    (joint : ∀ i∈family, ∀ j∈family, i≠j → 30 ≤ (U i ∪ U j).card) :
    family.card ≤ 5 := by
  classical
  have separate : (↑family : Set I).PairwiseDisjoint (fun i => U i \ S) := by
    intro i hi j hj ne
    exact exterior_disjoint S _ _ s (u i hi) (u j hj) (sub i hi) (sub j hj) (joint i hi j hj ne)
  have bound := card_le_card (show family.biUnion (fun i => U i \ S) ⊆ outside from
    fun p hp => by
      obtain ⟨i,hi,hp⟩ := mem_biUnion.mp hp
      exact where_ i hi hp)
  have six (i : I) (hi : i∈family) : (U i \ S).card=6 := by
    rw [card_sdiff_of_subset (sub i hi),u i hi,s]
  rw [card_biUnion separate] at bound
  have cnt : ∑ i∈family, (U i \ S).card = family.card*6 := by
    simpa using (sum_congr rfl six)
  omega

#print axioms exterior_disjoint
#print axioms at_most_five
end SignedTwelve.Neighborhoods
