import Edges
namespace DecimalBoundary
open OMA.S_oeis_a249280

theorem actual_overlap {n r : ℕ} (hn : 0 < n) (hr : r ≤ (Nat.digits 10 n).length) :
    ∃ q ≤ 1, (sums (revAdd n)).take r = advance ((sums n).take r) q ∧
      ∀ d ∈ exposed ((sums n).take r) q, d ∈ Nat.digits 10 (revAdd n) := by
  let w := sums n
  let s := w.take r
  have hl : w.length = (Nat.digits 10 n).length := by simp [w,sums]
  have sl : s.length = r := by simp only [s,List.length_take,hl,Nat.min_eq_left hr]
  let p := w.take (w.length-r)
  have splitHi : w = p ++ s.reverse := by simp [p,s,List.reverse_take,show w.reverse=w from symm_sums n]
  have splitLo : w = s ++ w.drop r := (List.take_append_drop r w).symm
  let q := carry 0 p
  have small : ∀ x ∈ w, x ≤ 18 :=
    sig_bound (fun _ hv => Nat.digits_lt_base (by decide) hv)
      (fun _ hv => Nat.digits_lt_base (by decide) (List.mem_reverse.mp hv))
  have bound : q ≤ 1 := carry_small p (by decide) (fun _ hv => small _ (List.mem_of_mem_take hv))
  have digits : Nat.digits 10 (revAdd n) = normalized w := actual_digits hn
  have lo : (Nat.digits 10 (revAdd n)).take r = right s := by
    rw [digits];conv_lhs => rw [splitLo]
    unfold normalized right
    rw [narrow_append,List.append_assoc,List.take_append_of_le_length (by simp [sl])]
    simp [sl]
  have hi : (Nat.digits 10 (revAdd n)).reverse.take r = left s q := by
    rw [digits];conv_lhs => rw [splitHi]
    simp only [normalized,narrow_append,carry_append,List.reverse_append]
    have h : ∀ v : ℕ, (finalCarry v).reverse = (if v=0 then ([] : List ℕ) else [v]) := by
      intro v; by_cases e:v=0 <;> simp [finalCarry,e]
    rw [h,← List.append_assoc,List.take_append_of_le_length (by simp [sl])]
    simp [left,q,sl]
  refine ⟨q,bound,?_,?_⟩
  · change (List.zipWith (·+·) _ _).take r = _
    rw [List.take_zipWith,lo,hi];rfl
  · intro d hd
    change d ∈ right s ++ left s q at hd
    rw [←lo,←hi,List.mem_append] at hd
    rcases hd with h|h
    · exact List.mem_of_mem_take h
    · exact List.mem_reverse.mp (List.mem_of_mem_take h)

def contains01 (n : ℕ) := (Nat.digits 10 n).contains 0 && (Nat.digits 10 n).contains 1
def scan : ℕ → ℕ → Bool
  | 0,n => contains01 n
  | k+1,n => contains01 n || scan k (revAdd n)

theorem scan_spec {n k : ℕ} (h : scan k n = true) :
    ∃ j ≤ k, contains01 (revAdd^[j] n) = true := by
  induction k generalizing n with
  | zero => exact ⟨0,le_rfl,h⟩
  | succ k ih =>
    rcases Bool.or_eq_true_iff.mp h with h|h
    · exact ⟨0,by omega,h⟩
    · obtain ⟨j,hj,h⟩ := ih h
      exact ⟨j+1,by omega,by simpa [Function.iterate_succ_apply] using h⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem short_scan : ∀ n : Fin 999, scan 20 (n.val+1) = true := by decide +kernel

#print axioms actual_overlap
#print axioms short_scan
end DecimalBoundary
