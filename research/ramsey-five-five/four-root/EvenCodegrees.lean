import Capacity

namespace RamseyEvenCodegrees
open scoped BigOperators

/-- Summing an odd codegree at every edge would give the parity of the degree. -/
theorem odd_terms {E : Type*} (s : Finset E) (c : E → ℕ)
    (odds : ∀ e ∈ s, c e % 2 = 1) :
    (∑ e ∈ s, c e) % 2 = s.card % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih =>
    have a := odds x (Finset.mem_insert_self x t)
    have b := ih (fun e he => odds e (Finset.mem_insert_of_mem he))
    rw [Finset.sum_insert hx, Finset.card_insert_of_notMem hx]
    omega

/-- Apply to the edges at a vertex in one color. Their codegree sum is twice
    the number of monochromatic triangles at that vertex. -/
theorem even_incident {E : Type*} (s : Finset E) (codegree : E → ℕ)
    (sum_even : (∑ e ∈ s, codegree e) % 2 = 0) (degree_odd : s.card % 2 = 1) :
    ∃ e ∈ s, codegree e % 2 = 0 := by
  by_contra! h
  have all_odd : ∀ e ∈ s, codegree e % 2 = 1 := by
    intro e he
    have ne := h e he
    omega
  have equal := odd_terms s codegree all_odd
  omega

/-- Bound the number of odd-degree vertices covered by even-codegree edges
    in one color. A simple edge has at most two endpoints in the selected set. -/
theorem coverage {V E : Type*} (odd : Finset V) (evenEdges : Finset E)
    (incident : V → E → Prop) [DecidableRel incident]
    (covers : ∀ v ∈ odd, ∃ e ∈ evenEdges, incident v e)
    (ends : ∀ e ∈ evenEdges, (odd.filter (fun v => incident v e)).card ≤ 2) :
    odd.card ≤ 2 * evenEdges.card := by
  have h := RamseyCapacity.weighted_capacity odd evenEdges incident (fun _ => 1) (fun _ => 1) 2
  have a : ∀ v ∈ odd, (1 : ℕ) ≤ ∑ e ∈ evenEdges, if incident v e then 1 else 0 := by
    intro v hv
    obtain ⟨e,he,yes⟩ := covers v hv
    have b : (evenEdges.filter (incident v)).Nonempty := ⟨e,Finset.mem_filter.mpr ⟨he,yes⟩⟩
    simpa [← Finset.sum_filter] using Finset.card_pos.mpr b
  have b : ∀ e ∈ evenEdges, (∑ v ∈ odd, if incident v e then (1 : ℕ) else 0) ≤ 2 := by
    intro e he
    simpa [← Finset.sum_filter] using ends e he
  simpa [Nat.mul_comm] using h a b

theorem even_degree_cost (d : Fin 43) :
    (if d.val % 2 = 0 then (1 : ℤ) else 0) ≤ ((d.val : ℤ)-21)^2 := by
  exact (by decide +kernel : ∀ e : Fin 43,
    (if e.val % 2 = 0 then (1 : ℤ) else 0) ≤ ((e.val : ℤ)-21)^2) d

/-- The two color classes cover all odd vertices and each even degree
    contributes at least one unit to Goodman's square deviation. -/
theorem both_colors (odd redEven blueEven dev : ℕ)
    (red : odd ≤ 2*redEven) (blue : odd ≤ 2*blueEven) (degrees : 43 ≤ odd+dev) :
    43 ≤ redEven + blueEven + dev := by omega

#print axioms odd_terms
#print axioms even_incident
#print axioms coverage
#print axioms even_degree_cost
#print axioms both_colors
end RamseyEvenCodegrees
