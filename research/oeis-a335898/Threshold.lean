import OMAReductions.R_oeis_a335898_R1
namespace QuotientWindow
open OMA.S_oeis_a335898 OMA.R_oeis_a335898_R1

def child (n : ℕ) := a (n / a n)
lemma recur {n : ℕ} (hn : 0 < n) : a (n+2)=child n+child (n+1) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simpa [child, Nat.add_comm, Nat.add_left_comm,Nat.add_assoc] using BookerAlkan.recurrence j

def two (k x : ℕ) := x=k ∨ x=k+1

/-- If possible child values are adjacent, opposite feedback at the two
extreme denominators forces their mixed sum, without an exact alignment. -/
theorem threshold {n k : ℕ} (hn : 0<n) (x : two k (child n)) (y : two k (child (n+1)))
    (low : a ((n+2)/(2*k))=k+1) (high : a ((n+2)/(2*k+2))=k) :
    a (n+2)=2*k+1 ∨ a (n+3)=2*k+1 := by
  have A := recur hn
  have B := recur (by omega : 0<n+1)
  change a (n+3)=child (n+1)+child (n+2) at B
  rcases x with x|x <;> rcases y with y|y
  · have e : a (n+2)=2*k := by omega
    have b : child (n+2)=k+1 := by unfold child;rw [e,low]
    right;omega
  · left;omega
  · left;omega
  · have e : a (n+2)=2*k+2 := by omega
    have b : child (n+2)=k := by unfold child;rw [e,high]
    right;omega

#print axioms threshold
end QuotientWindow
