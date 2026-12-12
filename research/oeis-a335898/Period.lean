import Corridor
namespace QuotientWindow
open OMA.S_oeis_a335898

lemma huge (i : ℕ) : 2*v i ≤ right i := by
  cases i with
  | zero => decide
  | succ i =>
    rw [right,v_succ]
    have h:=(right_large i).2
    have w:=v0 i
    nlinarith [Nat.mul_le_mul_left (2*v i) h]

lemma first_high (i : ℕ) : a (right i+1) = v i+1 := by
  induction i with
  | zero => decide +kernel
  | succ i ih =>
    have V:=v0 i
    have T:=(right_large (i+1)).2
    have B:=bands_explicit (i+1)
    have base:=B.flat (right (i+1)) (by have :=B.wide;omega) le_rfl
    have cT : child (right (i+1)) = v i+1 := by
      unfold child
      rw [base,v_succ,right,Nat.mul_div_cancel_left _ (by omega),ih]
    have old:=(start_pair i).2
    change child (right (i+1)-2+1) = v i+0 at old
    have recn:=recur (by omega : 0<right (i+1)-1)
    rw [show right (i+1)-1+1=right (i+1) by omega,cT] at recn
    rw [show right (i+1)-2+1=right (i+1)-1 by omega] at old
    rw [show right (i+1)-1+2=right (i+1)+1 by omega] at recn
    rw [v_succ];omega

lemma constant_gates (i s : ℕ) (hs : s < 2*v i) :
    gates (v i) (right (i+1)+s) true false false := by
  have bound:=huge i
  have V:=v0 i
  have eqn : (right (i+1)+s)/(2*v i)=right i+1 := by
    rw [right,Nat.add_comm,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hs,Nat.zero_add]
  have hi : right (i+1)+s < (2*v i+1)*(right i+1) := by rw [right,add_mul,one_mul];omega
  have flat:=flat_gate i (right (i+1)+s)
  exact ⟨by simp [eqn,first_high],flat _ (by omega) hi le_rfl (by omega),
    flat _ (by omega) hi (by omega) (by omega)⟩

def phase (s : ℕ) : Bool×Bool :=
  if s%3=0 then (false,false) else if s%3=1 then (false,true) else (true,false)

lemma phase_step (s : ℕ) : phase (s+1)=tick true false false (phase s) := by
  unfold phase
  rcases (show s%3=0 ∨ s%3=1 ∨ s%3=2 by omega) with h|h|h
  · simp [h,show (s+1)%3=1 by omega,tick]
  · simp [h,show (s+1)%3=2 by omega,tick]
  · simp [h,show (s+1)%3=0 by omega,tick]

theorem initial_period (i s : ℕ) (hs : s ≤ 2*v i) :
    a (right (i+1)+s) = 2*v i + if s%3=0 then 0 else 1 := by
  have T:=(right_large (i+1)).2
  have states (j : ℕ) (hj : j ≤ 2*v i) : pairAt (v i) (right (i+1)-2+j) (phase j) := by
    induction j with
    | zero => exact start_pair i
    | succ j ih =>
      have st:=ih (by omega)
      have g:=constant_gates i j (by omega)
      rw [show right (i+1)+j=right (i+1)-2+j+2 by omega] at g
      rw [phase_step]
      have m := gate_step (by omega) (s := (by exact st)) g
      exact m.1
  have st:=states s hs
  have recn:=recur (by omega : 0<right (i+1)-2+s)
  rw [show right (i+1)-2+s+2=right (i+1)+s by omega,st.1,st.2] at recn
  unfold phase at recn
  split at recn <;> simp_all only [Bool.toNat_false]
  all_goals (try split at recn) <;> simp_all <;> omega

#print axioms initial_period
#print axioms constant_gates
end QuotientWindow
