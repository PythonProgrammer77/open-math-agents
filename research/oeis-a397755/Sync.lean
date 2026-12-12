import Local
namespace A397755Transfer
open OMA.S_oeis_a397755

def tailEq (width : ℕ) (L K : List ℕ) : Prop :=
  ∀ i : ℕ, L.length ≤ i + width → L.getD i 0 = K.getD i 0

structure Sync (L K : List ℕ) : Prop where
  len : L.length = K.length
  usedEq : ∀ p, p ∈ used L ↔ p ∈ used K
  tail : tailEq 3 L K

private theorem last_eq {L K : List ℕ} (hlen : L.length = K.length)
    (h : L.getD (L.length-1) 0 = K.getD (L.length-1) 0) :
    L.getLastD 0 = K.getLastD 0 := by
  simpa only [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?,
    List.getD_eq_getElem?_getD, ← hlen] using h

theorem same_odd_step {L K : List ℕ} (hlen : L.length = K.length)
    (hu : ∀ p, p ∈ used L ↔ p ∈ used K) (ht : tailEq 2 L K)
    (ho : (L.length+1)%2=1) : next L = next K := by
  have hd := last_eq hlen (ht (L.length-1) (by omega))
  have hs : candidates (L.getLastD 0) (used L) = candidates (K.getLastD 0) (used K) := by
    ext p
    simp only [candidate_iff, hd, hu]
  rw [step_odd ho, step_odd (L := K) (by simpa only [← hlen] using ho), hs, hd]

theorem Sync.same_next {L K : List ℕ} (h : Sync L K) : next L = next K := by
  by_cases ho : (L.length+1)%2=1
  · exact same_odd_step h.len h.usedEq (fun i hi => h.tail i (by omega)) ho
  · have hk : (K.length+1)%2≠1 := by simpa only [← h.len] using ho
    rw [step_even ho, step_even hk, ← h.len, h.tail (L.length-1) (by omega),
      h.tail (L.length-3) (by omega)]

theorem sync_snoc {L K : List ℕ} (hlen : L.length = K.length)
    (hu : ∀ p, p ∈ used L ↔ p ∈ used K) (ht : tailEq 2 L K) (z : ℕ) :
    Sync (L ++ [z]) (K ++ [z]) := by
  constructor
  · simp only [List.length_append, hlen]
  · intro p
    rw [used_snoc, used_snoc, ← hlen, ht (L.length-1) (by omega)]
    simp only [List.mem_append, hu]
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    by_cases h : i < L.length
    · rw [List.getD_append L [z] 0 i h, List.getD_append K [z] 0 i (by omega)]
      exact ht i (by omega)
    · rw [List.getD_append_right L [z] 0 i (by omega),
        List.getD_append_right K [z] 0 i (by omega), hlen]

theorem sync_next {L K : List ℕ} (h : Sync L K) :
    Sync (L ++ [next L]) (K ++ [next K]) := by
  rw [h.same_next]
  exact sync_snoc h.len h.usedEq (fun i hi => h.tail i (by omega)) _

theorem sync_terms {a b k : ℕ} (h : Sync (terms a k) (terms b k)) (j : ℕ) :
    Sync (terms a (k+j)) (terms b (k+j)) := by
  induction j with
  | zero => exact h
  | succ j ih => exact sync_next ih

theorem terms_length (a m : ℕ) : (terms a m).length = m+2 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [terms, ih, Nat.add_assoc]

theorem equal_row_tail {a c k : ℕ} (h : Sync (terms a k) (terms c k)) (j : ℕ) :
    b a (k+j) = b c (k+j) := by
  exact (sync_terms h j).tail _ (by rw [terms_length]; omega)

end A397755Transfer
#print axioms A397755Transfer.sync_terms
#print axioms A397755Transfer.equal_row_tail
