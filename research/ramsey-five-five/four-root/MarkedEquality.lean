import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic

namespace RamseyMarkedEquality

open scoped BigOperators

/-- Summing edge and quartet charge margins leaves the negative of the
    signed global base. Equality forces every individual row to be tight. -/
theorem charge_accounting {E K : Type*} (edges : Finset E) (roots : Finset K)
    (base : E → ℤ) (charge : E → K → ℤ)
    (edge_ok : ∀ e ∈ edges, base e ≤ ∑ k ∈ roots, charge e k)
    (root_ok : ∀ k ∈ roots, (∑ e ∈ edges, charge e k) ≤ 0) :
    (∑ e ∈ edges, base e) ≤ 0 ∧
      ((∑ e ∈ edges, base e) = 0 →
       (∀ e ∈ edges, base e = ∑ k ∈ roots, charge e k) ∧
       (∀ k ∈ roots, (∑ e ∈ edges, charge e k) = 0)) := by
  have edge_total := Finset.sum_le_sum edge_ok
  rw [Finset.sum_comm] at edge_total
  have root_total : (∑ k ∈ roots, ∑ e ∈ edges, charge e k) ≤ 0 := by
    simpa using Finset.sum_le_sum root_ok
  refine ⟨edge_total.trans root_total, fun eq => ?_⟩
  have zero : (∑ k ∈ roots, ∑ e ∈ edges, charge e k) = 0 := by omega
  constructor
  · have ez : (∑ e ∈ edges, ((∑ k ∈ roots, charge e k) - base e)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_comm, zero, eq, sub_self]
    have each := (Finset.sum_eq_zero_iff_of_nonneg
      (fun e he => sub_nonneg.mpr (edge_ok e he))).mp ez
    intro e he
    exact (sub_eq_zero.mp (each e he)).symm
  · have rz : (∑ k ∈ roots, -(∑ e ∈ edges, charge e k)) = 0 := by
      rw [Finset.sum_neg_distrib, zero, neg_zero]
    have each := (Finset.sum_eq_zero_iff_of_nonneg
      (fun k hk => neg_nonneg.mpr (root_ok k hk))).mp rz
    intro k hk
    exact neg_eq_zero.mp (each k hk)

/-- Integer arithmetic in the equality case. Here `parity` is the parity
    of the 903 edge codegrees, whose sum equals three triangle counts. -/
theorem exact_parameters (S T even heavy : ℤ)
    (positive : 0 < S) (goodman : 2*T = 5719+S)
    (parity : (903-even)%2 = (3*T)%2)
    (coverage : 43 ≤ S+even) (high_cap : heavy ≤ 172)
    (dual : 43*(3*S)+7*903-48*heavy+42*even ≤ 0) :
    S=1 ∧ T=2860 ∧ even=43 ∧ heavy=172 ∧
      43*(3*S)+7*903-48*heavy+42*even=0 := by
  have s1 : S=1 := by omega
  have t1 : T=2860 := by omega
  have ep : even%2=1 := by omega
  have ef : even=43 := by omega
  have hf : heavy=172 := by omega
  omega

/-- Counting the four surviving heavy codegrees gives 76 large edges. -/
theorem large_count (a b c d : ℕ) (even : a+c=43) (odd : b+d=129)
    (excess : a+2*b+3*c+4*d=453) : c+d=76 := by omega

/-- The two marked small/large common neighborhoods in a root of degree
    at most 21 would have to overlap on five vertices. -/
theorem mixing_intersection {V : Type*} [DecidableEq V] (a b low : Finset V)
    (small : 10 ≤ a.card) (large : 12 ≤ b.card) (bound : low.card ≤ 17)
    (ss : a ⊆ low) (sl : b ⊆ low) : 5 ≤ (a ∩ b).card := by
  have union_bound := Finset.card_le_card (Finset.union_subset ss sl)
  have card := Finset.card_union_add_card_inter a b
  omega

/-- If the two high groups are homogeneous, having only small edges
    would bound the sum of all eight incident edge excesses by sixteen. -/
theorem ordinary_large (redLarge blueLarge excess : ℕ)
    (redGroup : redLarge=0 ∨ redLarge=4) (blueGroup : blueLarge=0 ∨ blueLarge=4)
    (allSmall : redLarge=0 → blueLarge=0 → excess≤16) (local_excess : 20≤excess) :
    4 ≤ redLarge+blueLarge := by omega

/-- The 42 ordinary roots by themselves exceed the entire available budget. -/
theorem impossible_budget {V : Type*} (ordinary : Finset V) (largeAt : V → ℕ)
    (size : ordinary.card=42) (lower : ∀ v ∈ ordinary, 4 ≤ largeAt v)
    (budget : (∑ v ∈ ordinary, largeAt v) ≤ 2*76) : False := by
  have incidence := Finset.sum_le_sum lower
  simp [size] at incidence
  omega

#print axioms charge_accounting
#print axioms exact_parameters
#print axioms large_count
#print axioms mixing_intersection
#print axioms ordinary_large
#print axioms impossible_budget

end RamseyMarkedEquality
