import Corridor
namespace QuotientWindow
open OMA.S_oeis_a335898

def trace (source : ℕ → Bool) : ℕ → Bool×Bool
  | 0 => (false,false)
  | j+1 => tick (source j) false false (trace source j)

lemma trace_legal (source : ℕ → Bool) (j : ℕ) : trace source j ≠ (true,true) := by
  cases j with
  | zero => simp [trace]
  | succ j =>
    rw [trace]
    rcases (trace source j) with ⟨x,y⟩
    cases x <;> cases y <;> cases source j <;> decide

def excess : ℕ → ℕ → Bool
  | 0, s => decide (a (28+s) = 5)
  | i+1, s => decide (out (trace (fun j => excess i (1+j/(2*v i))) s)=1)

theorem exact_profile (i : ℕ) : ∀ s≤width i,
    a (right i+s)=v i+(excess i s).toNat := by
  induction i with
  | zero =>
    intro s hs
    change s≤6 at hs
    interval_cases s <;> decide +kernel
  | succ i ih =>
    let source := fun j => excess i (1+j/(2*v i))
    have T:=(right_large (i+1)).2
    have V:=v0 i
    have g (j : ℕ) (hj : j ≤ right i) :
        gates (v i) (right (i+1)+j) (source j) false false := by
      have lim := parent_width i
      have mono := Nat.div_le_div_right (c := 2*v i) hj
      have src:=ih (1+j/(2*v i)) (by omega)
      have divEq : (right (i+1)+j)/(2*v i)=right i+(1+j/(2*v i)) := by
        rw [right,Nat.add_comm,Nat.add_mul_div_left _ _ (by omega)];omega
      have high : right (i+1)+j < (2*v i+1)*(right i+1) := by rw [right,add_mul,one_mul];omega
      have flat:=flat_gate i (right (i+1)+j)
      exact ⟨by rw [divEq];exact src,flat _ (by omega) high le_rfl (by omega),
        flat _ (by omega) high (by omega) (by omega)⟩
    have states (j : ℕ) (hj : j≤right i+1) : pairAt (v i) (right (i+1)-2+j) (trace source j) := by
      induction j with
      | zero => exact start_pair i
      | succ j ih' =>
        have st:=ih' (by omega)
        have G:=g j (by omega)
        rw [show right (i+1)+j=right (i+1)-2+j+2 by omega] at G
        exact (gate_step (by omega) st G).1
    intro s hs
    change s ≤ right i at hs
    have st:=states s (by omega)
    have G:=g s hs
    rw [show right (i+1)+s=right (i+1)-2+s+2 by omega] at G
    have value:=(gate_step (by omega) st G).2
    rw [show right (i+1)-2+s+2=right (i+1)+s by omega] at value
    rw [value,v_succ,excess]
    change 2*v i+out (trace source s) = 2*v i+(decide (out (trace source s)=1)).toNat
    have legal := trace_legal source s
    rcases h : trace source s with ⟨x,y⟩
    rw [h] at legal
    cases x <;> cases y <;> simp [out] at *

lemma no_three_table (p q : Bool) (s : Bool×Bool) :
    out s ≠ 1 ∨ out (tick p false false s) ≠ 1 ∨
    out (tick q false false (tick p false false s)) ≠ 1 := by
  revert p q s
  decide

theorem three_terms (i s : ℕ) (h : s+2≤width i) :
    a (right i+s)=v i ∨ a (right i+(s+1))=v i ∨ a (right i+(s+2))=v i := by
  cases i with
  | zero =>
    change s+2≤6 at h
    have : s ≤ 4 := by omega
    interval_cases s <;> decide +kernel
  | succ i =>
    let source:=fun j => excess i (1+j/(2*v i))
    have A:=exact_profile (i+1) s (by omega)
    have B:=exact_profile (i+1) (s+1) (by omega)
    have C:=exact_profile (i+1) (s+2) h
    rw [A,B,C]
    change _+(decide (out (trace source s)=1)).toNat=_ ∨
      _+(decide (out (trace source (s+1))=1)).toNat=_ ∨ _+(decide (out (trace source (s+2))=1)).toNat=_
    rcases no_three_table (source s) (source (s+1)) (trace source s) with h|h|h
    · left;simp [h]
    · right;left;simp [trace,h]
    · right;right;simp [trace,h]

#print axioms exact_profile
#print axioms three_terms
end QuotientWindow
