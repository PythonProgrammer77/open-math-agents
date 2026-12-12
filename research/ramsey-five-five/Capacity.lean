import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Basic

namespace RamseyCapacity
open SimpleGraph
open scoped BigOperators

/-- Two disjoint monochromatic cliques whose cross edges all have the same colour
would make a larger monochromatic clique. Apply to either the graph or its complement. -/
theorem cross_forbidden {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {Q T : Finset V} (disjoint : Disjoint Q T) (hq : G.IsClique Q) (ht : G.IsClique T)
    (avoid : G.CliqueFree (Q.card + T.card)) :
    ¬ ∀ q ∈ Q, ∀ t ∈ T, G.Adj q t := by
  intro cross
  apply avoid (Q ∪ T)
  refine ⟨?_, Finset.card_union_of_disjoint disjoint⟩
  intro x hx y hy ne
  change x ∈ Q ∪ T at hx
  change y ∈ Q ∪ T at hy
  rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
  · exact hq hx hy ne
  · exact cross x hx y hy
  · exact (cross y hy x hx).symm
  · exact ht hx hy ne

/-- Weighted incidence certificate. The row weight of each possible common
miss set is bounded by `capacity`, allowing arbitrary graph-specific weights. -/
theorem weighted_capacity {V K : Type*} (vertices : Finset V) (keys : Finset K)
    (miss : V → K → Prop) [DecidableRel miss] (weight demand : V → ℕ) (capacity : ℕ)
    (col : ∀ b ∈ vertices, demand b ≤ ∑ q ∈ keys, (if miss b q then 1 else 0))
    (row : ∀ q ∈ keys, (∑ b ∈ vertices, (if miss b q then weight b else 0)) ≤ capacity) :
    (∑ b ∈ vertices, demand b * weight b) ≤ keys.card * capacity := by
  calc
    _ ≤ ∑ b ∈ vertices, (∑ q ∈ keys, (if miss b q then 1 else 0)) * weight b :=
      Finset.sum_le_sum fun b hb => Nat.mul_le_mul_right _ (col b hb)
    _ = ∑ b ∈ vertices, ∑ q ∈ keys, (if miss b q then weight b else 0) := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro q hq
      by_cases h : miss b q <;> simp [h]
    _ = ∑ q ∈ keys, ∑ b ∈ vertices, (if miss b q then weight b else 0) := Finset.sum_comm
    _ ≤ ∑ _q ∈ keys, capacity := Finset.sum_le_sum row
    _ = _ := by simp

/-- Adding an integral price for each occurrence of a specified row gives a
sound stronger lower bound for the total missed-triple count. -/
theorem row_price {V : Type*} (s : Finset V) (used : V → Bool)
    (miss low₀ low₁ : V → ℤ) (price k budget : ℤ)
    (bounds : ∀ v ∈ s, (if used v then low₁ v else low₀ v) ≤ miss v)
    (count : (∑ v ∈ s, (if used v then (1 : ℤ) else 0)) = k)
    (limit : (∑ v ∈ s, miss v) ≤ budget) :
    (∑ v ∈ s, min (low₀ v) (low₁ v + price)) ≤ budget + k * price := by
  calc
    _ ≤ ∑ v ∈ s, (miss v + (if used v then (1 : ℤ) else 0) * price) := by
      apply Finset.sum_le_sum
      intro v hv
      have hb := bounds v hv
      cases h : used v with
      | false =>
        simpa [h] using (min_le_left (low₀ v) (low₁ v + price)).trans (by simpa [h] using hb : low₀ v ≤ miss v)
      | true =>
        have hi : low₁ v ≤ miss v := by simpa [h] using hb
        simpa [h] using (min_le_right (low₀ v) (low₁ v + price)).trans (add_le_add hi (le_refl price))
    _ = (∑ v ∈ s, miss v) + k * price := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, count]
    _ ≤ _ := add_le_add limit (le_refl _)

/-- Every integer dual vector is sound. Exact row frequencies permit prices of
either sign. Features with only an upper bound, such as missed independent
triples, permit every nonnegative price. -/
theorem joint_price {B F : Type*} (columns : Finset B) (features : Finset F)
    (occurs : B → F → ℤ) (price bound : F → ℤ) (minimum : B → ℤ)
    (column_cost : ∀ b ∈ columns, minimum b ≤ ∑ j ∈ features, occurs b j * price j)
    (capacity : ∀ j ∈ features,
      (∑ b ∈ columns, occurs b j) = bound j ∨
      ((∑ b ∈ columns, occurs b j) ≤ bound j ∧ 0 ≤ price j)) :
    (∑ b ∈ columns, minimum b) ≤ ∑ j ∈ features, bound j * price j := by
  calc
    _ ≤ ∑ b ∈ columns, ∑ j ∈ features, occurs b j * price j :=
      Finset.sum_le_sum column_cost
    _ = ∑ j ∈ features, ∑ b ∈ columns, occurs b j * price j := Finset.sum_comm
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j hj
      rw [← Finset.sum_mul]
      rcases capacity j hj with he | ⟨hl, hp⟩
      · rw [he]
      · exact Int.mul_le_mul_of_nonneg_right hl hp

#print axioms joint_price

#print axioms row_price
#print axioms cross_forbidden
#print axioms weighted_capacity
end RamseyCapacity
