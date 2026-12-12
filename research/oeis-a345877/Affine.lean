import Mathlib
import OMAStatements.S_oeis_a345877

namespace DivReflect
open OMA.S_oeis_a345877

def step (q n x : ℕ) : ℕ := if q ∣ x then x / q else n+1-x

theorem step_eq (i n : ℕ) (hn : 0<n) : a i (n+1) = step (i+1) n (a i n) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rfl

/-- Guards and coefficients for lifting one edge along a translation. -/
def Edge (q P n x d y e : ℕ) : Prop :=
  (q ∣ x ∧ q ∣ d ∧ y = x/q ∧ e = d/q) ∨
  (¬ q.gcd d ∣ x) ∧ x ≤ n+1 ∧ d ≤ P ∧ y = n+1-x ∧ e = P-d

theorem lift_edge {q P n x d y e : ℕ} (hq : 0<q) (h : Edge q P n x d y e) (t : ℕ) :
    step q (n+t*P) (x+t*d) = y+t*e := by
  rcases h with ⟨⟨b,rfl⟩,⟨c,rfl⟩,rfl,rfl⟩ | ⟨hbad,hx,hd,rfl,rfl⟩
  · have eq : q*b+t*(q*c)=q*(b+t*c) := by ring
    simp [step,eq,hq]
  · have hnd : ¬q ∣ x+t*d := by
      intro hv
      have hs := dvd_trans (Nat.gcd_dvd_left q d) hv
      have hp : q.gcd d ∣ t*d := dvd_mul_of_dvd_right (Nat.gcd_dvd_right q d) _
      exact hbad ((Nat.dvd_add_iff_left hp).2 hs)
    rw [step,if_neg hnd,Nat.mul_sub]
    have := Nat.mul_le_mul_left t hd
    omega

theorem affine_tail (i N P : ℕ) (X D : ℕ → ℕ) (hn : 0<N)
    (start : a i N = X 0) (ex : X P = X 0 + D 0) (ed : D P = D 0)
    (edges : ∀ r<P, Edge (i+1) P (N+r) (X r) (D r) (X (r+1)) (D (r+1))) :
    ∀ t r : ℕ, r ≤ P → a i (N+t*P+r) = X r+t*D r := by
  have block (t : ℕ) (base : a i (N+t*P)=X 0+t*D 0) :
      ∀ r : ℕ, r≤P → a i (N+t*P+r)=X r+t*D r := by
    intro r
    induction r with
    | zero => intro _; simpa using base
    | succ r ih =>
      intro hr
      rw [show N+t*P+(r+1)=(N+t*P+r)+1 by omega,step_eq i _ (by omega),ih (by omega)]
      simpa [show N+r+t*P=N+t*P+r by omega] using lift_edge (by omega) (edges r (by omega)) t
  have starts (t : ℕ) : a i (N+t*P)=X 0+t*D 0 := by
    induction t with
    | zero => simpa using start
    | succ t ih =>
      have last := block t ih P le_rfl
      rw [ex,ed] at last
      simpa [Nat.succ_mul,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using last
  exact fun t => block t (starts t)

#print axioms lift_edge
#print axioms affine_tail
end DivReflect
