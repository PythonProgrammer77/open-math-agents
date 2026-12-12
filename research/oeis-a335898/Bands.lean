import Gate
import Sibling
namespace QuotientWindow
open OMA.S_oeis_a335898 OMA.R_oeis_a335898_R1_H1_R1

/-- Level zero of this file is the first checked plateau at height four. -/
def v (i : ℕ) := 2^(i+2)
def right : ℕ → ℕ | 0 => 28 | i+1 => 2*v i*(right i+1)
def left : ℕ → ℕ | 0 => 14 | i+1 => 2*v i*left i+2
def prev : ℕ → ℕ | 0 => 3 | i+1 => left i

lemma v0 (i : ℕ) : 4≤v i := by
  change 2^2 ≤ 2^(i+2)
  exact Nat.pow_le_pow_right (by decide) (by omega)
lemma v_succ (i : ℕ) : v (i+1)=2*v i := by unfold v;rw [pow_succ];ring

structure Band (w P L R : ℕ) : Prop where
  pos : 1≤P
  ordered : P≤L
  wide : 2*L≤R
  bounded : R≤2*w*L
  gap : 2*w*P<R
  past : ∀ n, P≤n → n≤R → w≤2*a n ∧ a n≤w
  flat : ∀ n, L≤n → n≤R → a n=w

lemma bands_explicit (i : ℕ) : Band (v i) (prev i) (left i) (right i) := by
  induction i with
  | zero =>
    refine ⟨by decide,by decide,by decide,by decide,by decide,?_,?_⟩
    · change ∀ n : ℕ, 3≤n → n≤28 → 4≤2*a n ∧ a n≤4
      intro n l r;interval_cases n <;> decide +kernel
    · change ∀ n : ℕ, 14≤n → n≤28 → a n=4
      intro n l r;interval_cases n <;> decide +kernel
  | succ i ih =>
    obtain ⟨P,L,R,B,G,past,flat⟩:=ih
    have V:=v0 i
    have ext := extend V P L R B G past flat
    rw [v_succ,prev,left,right]
    refine ⟨by omega,by nlinarith,?_,?_,?_,?_,?_⟩
    · nlinarith [Nat.mul_le_mul_left (v i) R]
    · nlinarith [Nat.mul_le_mul_left (2*v i) (show right i+1 ≤ 2*(2*v i*left i+2) by omega)]
    · nlinarith [Nat.mul_le_mul_left (v i) R]
    · intro n hl hr
      obtain ⟨l,r,_⟩ := ext n hl hr
      omega
    · intro n hl hr
      exact (ext n (by nlinarith) hr).2.2 hl

lemma start_pair (i : ℕ) : pairAt (v i) (right (i+1)-2) (false,false) := by
  have b:=bands_explicit i
  have B:=bands_explicit (i+1)
  have w:=v0 i
  have n (z : ℕ) (hz : z=1 ∨ z=2) :
      child (right (i+1)-z)=v i := by
    have large : 2≤left (i+1) := by rw [left];omega
    have far := B.wide
    have f:=B.flat (right (i+1)-z) (by omega) (by omega)
    unfold child;rw [f,v_succ,right]
    have D : 2*v i≠0 := by omega
    have div : (2*v i*(right i+1)-z)/(2*v i)=right i := by
      apply Nat.div_eq_of_lt_le
      · rw [Nat.mul_comm (right i),Nat.mul_add];omega
      · rw [Nat.mul_comm (right i+1)]
        exact Nat.sub_lt (Nat.mul_pos (by omega) (by omega)) (by omega)
    rw [div]
    exact b.flat _ (by have :=b.wide;omega) le_rfl
  have far : 2≤right (i+1) := by
    have := B.wide
    have : 2 ≤ left (i+1) := by rw [left]; omega
    omega
  simp [pairAt,n 2 (Or.inr rfl),show right (i+1)-2+1=right (i+1)-1 by omega,n 1 (Or.inl rfl)]
#print axioms bands_explicit
#print axioms start_pair
end QuotientWindow
