import Physical

namespace DecimalBoundary
open OMA.S_oeis_a249280
def exposed (s : List ℕ) (q : ℕ) := right s ++ left s q
def advance (s : List ℕ) (q : ℕ) := sig (right s) (left s q)

theorem split_mirror (w : List ℕ) (r : ℕ) (hw : w.reverse = w) (hr : 2*r ≤ w.length) :
    ∃ t, w = w.take r ++ t ++ (w.take r).reverse := by
  refine ⟨(w.drop r).take (w.length-2*r), ?_⟩
  rw [List.reverse_take, hw, ← List.take_add, show r+(w.length-2*r) = w.length-r by omega,
    List.take_append_drop]

theorem normalized_low (s m : List ℕ) :
    (normalized (s ++ m ++ s.reverse)).take s.length = right s := by
  unfold normalized right
  rw [List.append_assoc, narrow_append, List.append_assoc, ← narrow_length 0 s,
    List.take_append_length]

theorem normalized_high (s m : List ℕ) :
    (normalized (s ++ m ++ s.reverse)).reverse.take s.length =
    left s (carry 0 (s ++ m)) := by
  simp only [normalized, narrow_append 0 (s ++ m), carry_append 0 (s ++ m), left,
    List.reverse_append]
  have h : ∀ v : ℕ, (finalCarry v).reverse = (if v=0 then ([] : List ℕ) else [v]) := by
    intro v; by_cases e:v=0 <;> simp [finalCarry,e]
  rw [h, ← List.append_assoc, List.take_append_of_le_length]
  simp

theorem actual_boundary {n r : ℕ} (hn : 0 < n) (hr : 2*r ≤ (Nat.digits 10 n).length) :
    ∃ q ≤ 1, (Nat.digits 10 (revAdd n)).take r = right ((sums n).take r) ∧
      (Nat.digits 10 (revAdd n)).reverse.take r = left ((sums n).take r) q := by
  have hl : (sums n).length = (Nat.digits 10 n).length := by simp [sums]
  have hl' : ((sums n).take r).length = r := by rw [List.length_take,hl,Nat.min_eq_left (by omega)]
  obtain ⟨m,hm⟩ := split_mirror (sums n) r (symm_sums n) (by omega)
  let s := (sums n).take r
  have hs : ∀ x ∈ sums n, x ≤ 18 :=
    sig_bound (fun _ hv => Nat.digits_lt_base (by decide) hv)
      (fun _ hv => Nat.digits_lt_base (by decide) (List.mem_reverse.mp hv))
  refine ⟨carry 0 (s++m),carry_small _ (by decide) (fun v hv => hs v ?_), ?_, ?_⟩
  · rw [hm]
    exact List.mem_append_left _ hv
  · rw [actual_digits hn]
    conv_lhs => rw [hm]
    simpa only [hl'] using normalized_low ((sums n).take r) m
  · rw [actual_digits hn]
    conv_lhs => rw [hm]
    simpa only [hl'] using normalized_high ((sums n).take r) m

theorem actual_edge {n r : ℕ} (hn : 0 < n) (hr : 2*r ≤ (Nat.digits 10 n).length) :
    ∃ q ≤ 1, (sums (revAdd n)).take r = advance ((sums n).take r) q ∧
      ∀ d ∈ exposed ((sums n).take r) q, d ∈ Nat.digits 10 (revAdd n) := by
  obtain ⟨q,hq,lo,hi⟩ := actual_boundary hn hr
  refine ⟨q,hq,?_,?_⟩
  · change (List.zipWith (·+·) _ _).take r = _
    rw [List.take_zipWith,lo,hi]
    rfl
  · intro d hd
    rw [exposed, ← lo, ← hi, List.mem_append] at hd
    rcases hd with h|h
    · exact List.mem_of_mem_take h
    · exact List.mem_reverse.mp (List.mem_of_mem_take h)

#print axioms actual_edge
end DecimalBoundary
