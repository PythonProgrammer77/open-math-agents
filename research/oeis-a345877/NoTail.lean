import Dip
import Right
import Cone

namespace DivReflect
open OMA.S_oeis_a345877

theorem straddles (i B : ℕ) (hi : 0 < i) :
    ∃ n>B, B<a i n ∧ B<n-a i n := by
  let q := i+1
  let T := jump i (2*(B+1)*q+1)
  have tq : 2*(B+1)*q<T := by have := jump_gt i (2*(B+1)*q+1); omega
  have walk : ∀ k, T≤(jump i)^[k] T ∧ q*a i ((jump i)^[k] T)≤(jump i)^[k] T := by
    intro k
    induction k with
    | zero => exact ⟨le_rfl,jump_size i _ hi (by omega)⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have inc := jump_gt i ((jump i)^[k] T)
      exact ⟨by omega,jump_size i _ hi (by omega)⟩
  obtain ⟨k,w⟩ := eventual_right i T hi (by omega)
  let s := (jump i)^[k] T
  have hs : q*a i s ≤ s := (walk k).2
  have ts : T ≤ s := (walk k).1
  have qb : 2≤q := by dsimp [q]; omega
  have h2 := Nat.mul_le_mul_right (a i s) qb
  have hp : 0<s := by omega
  let n := jump i s
  let y := s+1-a i s
  change ¬leftWins i s at w
  have he : q*a i n=y+lag q y := by
    dsimp [n]; rw [right_value i s hi hp w]
    exact Nat.mul_div_cancel' (lag_dvd _ _ (by omega))
  have big : B<a i n := by
    by_contra! small
    have prod := Nat.mul_le_mul_left q small
    dsimp [y] at he
    nlinarith only [tq,ts,hs,h2,he,prod,
      (show s+1-a i s+a i s=s+1 by omega),Nat.zero_le (lag q (s+1-a i s))]
  have hn := jump_size i s hi hp
  have mul := Nat.mul_le_mul_right (a i n) qb
  change q*a i n≤n at hn
  exact ⟨n,by omega,big,by omega⟩

/-- No positive trajectory can have a finite table of affine phases
whose division and reflection guards work for all translated periods. -/
theorem no_affine_certificate (i N P : ℕ) (X D : ℕ → ℕ) (hi : 0 < i) (hn : 0<N)
    (hp : 0<P) (start : a i N=X 0) (ex : X P=X 0+D 0) (ed : D P=D 0)
    (edges : ∀ r<P, Edge (i+1) P (N+r) (X r) (D r) (X (r+1)) (D (r+1))) : False := by
  let B := N+P+(Finset.range P).sup X
  obtain ⟨n,nb,xb,yb⟩ := straddles i B hi
  let t := (n-N)/P
  let r := (n-N)%P
  have hr : r<P := Nat.mod_lt _ hp
  have nr : N+t*P+r=n := by
    have sum := Nat.div_add_mod (n-N) P
    rw [Nat.mul_comm] at sum
    dsimp [r,t,B] at *; omega
  have val := affine_tail i N P X D hn start ex ed edges t r hr.le
  rw [nr] at val
  have dl : D r≤P := by
    rcases edges r hr with ⟨_,hd,_,_⟩ | ⟨_,_,h,_,_⟩
    · by_contra! large
      have t0 := affine_tail i N P X D hn start ex ed edges (N+r+1) r hr.le
      have lim := (bounds i (N+(N+r+1)*P+r) hi (by omega)).2
      rw [t0] at lim
      have mul := Nat.mul_le_mul_left (N+r+1) (show P+1≤D r by omega)
      rw [Nat.mul_add,Nat.mul_one] at mul; omega
    · exact h
  have pos := (bounds i N hi hn).1
  rw [start] at pos
  have ni := no_interior (i+1) N P X D (by omega) pos ex ed edges r hr
  have xbound : X r ≤ (Finset.range P).sup X :=
    Finset.le_sup (f:=X) (Finset.mem_range.mpr hr)
  by_cases zer : D r=0
  · rw [zer,Nat.mul_zero,Nat.add_zero] at val
    dsimp [B] at xb; omega
  · have top : D r=P := by omega
    rw [top] at val
    dsimp [B] at yb; omega

#print axioms straddles
#print axioms no_affine_certificate
end DivReflect
