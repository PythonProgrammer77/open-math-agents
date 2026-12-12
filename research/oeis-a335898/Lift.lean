import Profile
import Period
namespace QuotientWindow
open OMA.S_oeis_a335898

/-- Any denominator in the possible range reads either the constant plateau
or its immediately following two-valued band. -/
lemma child_range (i n d : ℕ) (hlo : right (i+1) ≤ n)
    (hhi : n < (2*v i)*(right i+width i+1))
    (dl : 2*v i ≤ d) (du : d ≤ 2*(2*v i)) : two (v i) (a (n/d)) := by
  have V := v0 i
  have B := bands_explicit i
  have w := B.wide
  have hd : 0<d := by omega
  have lo : left i ≤ n/d := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    rw [right] at hlo
    calc
      left i*d ≤ left i*(2*(2*v i)) := Nat.mul_le_mul_left _ du
      _ ≤ 2*v i*(right i+1) := by nlinarith [Nat.mul_le_mul_left (2*v i) w]
      _ ≤ n := hlo
  have hi : n/d ≤ right i+width i := by
    apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul hd).mpr
    exact lt_of_lt_of_le hhi (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left (right i+width i+1) dl)
  rcases le_or_gt (n/d) (right i) with h|h
  · exact Or.inl (B.flat _ lo h)
  · simpa [Nat.add_sub_of_le (by omega : right i ≤ n/d)] using
      first_band i (n/d-right i) (by omega)

lemma second_children (i n : ℕ) (hlo : right (i+1) ≤ n)
    (hhi : n < (2*v i)*(right i+width i+1)) : two (v i) (child n) := by
  have V:=v0 i
  have B:=bands_explicit (i+2)
  have first:=bands_explicit (i+1)
  have R:=(right_large i).2
  have rwid : width i ≤ right i := by
    cases i with
    | zero => decide
    | succ i => rw [width,right];have :=v0 i;nlinarith
  have wp := first.wide
  have lo : prev (i+2) ≤ n := by change left (i+1) ≤ n;omega
  have hi : n ≤ right (i+2) := by
    change n ≤ 2*v (i+1)*(right (i+1)+1)
    rw [v_succ,right]
    have := Nat.mul_le_mul_left (2*v i) rwid
    nlinarith [Nat.mul_le_mul_left (2*v i) (show right i+1 ≤ 2*v i*(right i+1) by nlinarith)]
  obtain ⟨p,q⟩ := B.past n lo hi
  change v ((i+1)+1) ≤ 2*a n at p
  change a n ≤ v ((i+1)+1) at q
  rw [v_succ,v_succ] at p q
  exact child_range i n (a n) hlo hhi (by omega) (by omega)

theorem forced_rise {k n : ℕ} (hn : 0<n)
    (x : two k (child n)) (y : two k (child (n+1)))
    (g : ∀ j<4, gates k (n+j+2) true true false) :
    ∃ j<4, a (n+j+2)=2*k+1 ∧ a (n+j+3)=2*k+2 := by
  have pick {u : ℕ} (h : two k u) : ∃ p : Bool, u=k+p.toNat := by
    rcases h with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  obtain ⟨p,A⟩:=pick x
  obtain ⟨q,B⟩:=pick y
  let st := (p,q)
  let f := tick true true false
  have states (j : ℕ) (hj : j≤4) : pairAt k (n+j) (f^[j] st) := by
    induction j with
    | zero => exact ⟨A,B⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact (gate_step (by omega) (ih (by omega)) (g j (by omega))).1
  have readout (j : ℕ) (hj : j≤4) : a (n+j+2)=2*k+out (f^[j] st) := by
    have s:=states j hj
    have re:=recur (by omega : 0<n+j)
    rw [s.1,s.2] at re
    unfold out;omega
  obtain ⟨j,A,B⟩:=top_table st
  have r:=readout j (by omega)
  have t:=readout (j.val+1) (by omega)
  change out (f^[j.val] st)=1 at A
  change out (f^[j.val+1] st)=2 at B
  rw [A] at r
  rw [B] at t
  exact ⟨j.val,j.isLt,r,by simpa only [Nat.add_assoc] using t⟩

lemma plateau_for_third (i n : ℕ) (hlo : right (i+1) ≤ n)
    (hhi : n < (2*v i+2)*(right i+1)) : a (n/(2*v i+2))=v i := by
  have V:=v0 i
  have B:=bands_explicit i
  have w:=B.wide
  apply B.flat
  · apply (Nat.le_div_iff_mul_le (by omega)).mpr
    rw [right] at hlo
    have : left i*(2*v i+2) ≤ left i*(2*(2*v i)) := Nat.mul_le_mul_left _ (by omega)
    nlinarith [Nat.mul_le_mul_left (2*v i) w]
  · apply Nat.lt_succ_iff.mp
    exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [Nat.mul_comm] using hhi)

theorem simultaneous_window (i n : ℕ) (lo : right (i+1) ≤ n)
    (hi : n+5 < (2*v i)*(right i+width i+1))
    (flat : n+5 < (2*v i+2)*(right i+1))
    (both : ∀ j<4, a ((n+j+2)/(2*v i))=v i+1 ∧
                   a ((n+j+2)/(2*v i+1))=v i+1) :
    ∃ j<4, a (n+j+2)=2*v i+1 ∧ a (n+j+3)=2*v i+2 := by
  have T := (right_large (i+1)).2
  apply forced_rise (by omega) (second_children i n lo (by omega))
    (second_children i (n+1) (by omega) (by omega))
  intro j hj
  exact ⟨(both j hj).1,(both j hj).2,plateau_for_third i _ (by omega) (by omega)⟩

#print axioms forced_rise
#print axioms simultaneous_window
end QuotientWindow
