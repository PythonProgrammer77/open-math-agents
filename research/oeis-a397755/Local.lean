import Transfer
namespace A397755Transfer
open OMA.S_oeis_a397755
theorem step_odd {L : List ℕ} (h : (L.length+1)%2=1) :
    next L = L.getLastD 0 + sInf (candidates (L.getLastD 0) (used L)) := by
  rw [next, if_pos h]
  rfl
theorem step_even {L : List ℕ} (h : (L.length+1)%2≠1) :
    next L = ((L.getD (L.length-1) 0 : ℤ) - L.getD (L.length-3) 0).natAbs := by
  rw [next, if_neg h]
theorem used_snoc (L : List ℕ) (y : ℕ) : used (L ++ [y]) = used L ++
    (if 2 ≤ L.length ∧ L.length%2=0 then [y - L.getD (L.length-1) 0] else []) := by
  unfold used
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add, List.range_succ,
    List.filter_append, List.map_append]
  apply congrArg₂ List.append
  · apply List.map_congr_left
    intro i hi
    have il := List.mem_range.mp (List.mem_filter.mp hi).1
    rw [List.getD_append L [y] 0 i il, List.getD_append L [y] 0 (i-1) (by omega)]
  · by_cases h : 2 ≤ L.length ∧ L.length%2=0
    · have hi : L.length-1 < L.length := by omega
      simp [h, List.getElem_append_left hi, List.getElem?_eq_getElem hi]
    · simp [h]
end A397755Transfer
#print axioms A397755Transfer.used_snoc
