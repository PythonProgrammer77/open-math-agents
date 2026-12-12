import Threshold
namespace QuotientWindow
open OMA.S_oeis_a335898

def pairAt (k n : ℕ) (s : Bool × Bool) := child n=k+s.1.toNat ∧ child (n+1)=k+s.2.toNat
def gates (k n : ℕ) (p q r : Bool) := a (n/(2*k))=k+p.toNat ∧
  a (n/(2*k+1))=k+q.toNat ∧ a (n/(2*k+2))=k+r.toNat
def tick (p q r : Bool) (s : Bool × Bool) : Bool × Bool :=
  (s.2, if s.1 ∧ s.2 then r else if s.1 ∨ s.2 then q else p)
def out (s : Bool × Bool) := s.1.toNat+s.2.toNat

theorem gate_step {k n : ℕ} (hn : 0<n) {x y p q r : Bool}
    (s : pairAt k n (x,y)) (g : gates k (n+2) p q r) :
    pairAt k (n+1) (tick p q r (x,y)) ∧ a (n+2)=2*k+out (x,y) := by
  obtain ⟨X,Y⟩:=s
  obtain ⟨P,Q,R⟩:=g
  have recurrenceEq := recur hn
  change child n=k+x.toNat at X
  change child (n+1)=k+y.toNat at Y
  cases x <;> cases y <;> simp [pairAt,tick,out] at X Y ⊢
  all_goals
    constructor
    · refine ⟨Y,?_⟩
      change a ((n+2)/a (n+2))=_
      first | rw [show a (n+2)=2*k by omega];exact P
            | rw [show a (n+2)=2*k+1 by omega];exact Q
            | rw [show a (n+2)=2*k+2 by omega];exact R
    · omega

/-- Two active sources produce synchronized rises somewhere in three positions,
regardless of the two incoming phases. -/
theorem sync_table (s t : Bool×Bool) :
    ∃ j : Fin 3, out ((tick true false false)^[j.val+1] s)=1 ∧
      out ((tick true false false)^[j.val+1] t)=1 := by
  revert s t
  decide

theorem top_table (s : Bool×Bool) :
    ∃ j : Fin 4, out ((tick true true false)^[j.val] s)=1 ∧
      out ((tick true true false)^[j.val+1] s)=2 := by
  revert s
  decide

#print axioms gate_step
#print axioms sync_table
#print axioms top_table
end QuotientWindow
