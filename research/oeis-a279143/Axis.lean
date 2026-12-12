import Phase
namespace Rule137
open OMA.S_oeis_a279143
/- Reflection in the first coordinate is from the merged R1 reduction. -/
theorem mirrorX (t : ℕ) (x y : ℤ) : cell 137 t (-x) y = cell 137 t x y := by
  induction t generalizing x y with
  | zero => simp only [cell,neg_eq_zero]
  | succ t ih =>
    simp only [cell,show -x+1 = -(x-1) by omega, show -x-1 = -(x+1) by omega,ih]
    ac_rfl


def sample (T : ℕ) (Y : ℤ) (h x : ℕ) (j : ℤ) := cell 137 (T+h) (x : ℤ) (Y+j)

private theorem law (t : ℕ) (x j : ℤ) :
    cell 137 (t+1) x j = rule (cell 137 t x j) (cell 137 t (x+1) j)
      (cell 137 t (x-1) j) (cell 137 t x (j+1)) (cell 137 t x (j-1)) := by
  simp only [cell,lookup]

private theorem sample_law (T : ℕ) (Y : ℤ) (h x : ℕ) (j : ℤ) :
    sample T Y (h+1) x j = rule (sample T Y h x j) (sample T Y h (x+1) j)
      (sample T Y h (if x=0 then 1 else x-1) j) (sample T Y h x (j+1)) (sample T Y h x (j-1)) := by
  unfold sample
  rw [← Nat.add_assoc,law]
  cases x with
  | zero => simp [mirrorX,← Int.add_assoc,Int.sub_eq_add_neg]
  | succ x => simp [← Int.add_assoc,Int.sub_eq_add_neg]

private theorem sample_adj (T : ℕ) (Y : ℤ) (h x : ℕ) (j : ℤ) (par : ((x:ℤ)+(Y+j))%2=1)
    (on : sample T Y h x j=true) :
    sample T Y h (x+1) j=true ∧ sample T Y h (if x=0 then 1 else x-1) j=true ∧
    sample T Y h x (j+1)=true ∧ sample T Y h x (j-1)=true := by
  have near := odd_dominates (T+h) (x:ℤ) (Y+j) par on
  cases x with
  | zero => simpa [sample,mirrorX,← Int.add_assoc,Int.sub_eq_add_neg] using near
  | succ x => simpa [sample,← Int.add_assoc,Int.sub_eq_add_neg] using near

theorem actual_window_0 (T : ℕ) (Y : ℤ) (par : Y % 2 = 0)
    (window : (((((((((((sample T Y 1 0 6) && !(sample T Y 2 0 5)) && !(sample T Y 2 0 6)) && !(sample T Y 2 0 7)) && (sample T Y 3 0 6)) && !(sample T Y 4 0 5)) && !(sample T Y 4 0 7)) && !(sample T Y 6 0 5)) && !(sample T Y 6 0 7)) && !(!(sample T Y 2 0 4) && !(sample T Y 3 0 5))) && !(!(sample T Y 2 0 8) && !(sample T Y 3 0 7))) = false) :
    (((((guarded true (sample T Y 1 2 6) (sample T Y 1 1 6) (sample T Y 1 2 7) (sample T Y 1 2 5)) || (guarded false (sample T Y 2 1 6) (sample T Y 2 0 6) (sample T Y 2 1 7) (sample T Y 2 1 5))) || (guarded true (sample T Y 3 0 6) (sample T Y 3 1 6) (sample T Y 3 0 7) (sample T Y 3 0 5))) || (guarded false (sample T Y 4 1 6) (sample T Y 4 2 6) (sample T Y 4 1 7) (sample T Y 4 1 5))) || (guarded true (sample T Y 5 2 6) (sample T Y 5 3 6) (sample T Y 5 2 7) (sample T Y 5 2 5))) = true := by
  apply axis_guard_0 (sample T Y 1 0 5) (sample T Y 1 0 6) (sample T Y 1 0 7) (sample T Y 1 1 6) (sample T Y 1 2 5) (sample T Y 1 2 6) (sample T Y 1 2 7) (sample T Y 2 0 4) (sample T Y 2 0 5) (sample T Y 2 0 6) (sample T Y 2 0 7) (sample T Y 2 0 8) (sample T Y 2 1 5) (sample T Y 2 1 6) (sample T Y 2 1 7) (sample T Y 3 0 5) (sample T Y 3 0 6) (sample T Y 3 0 7) (sample T Y 3 1 6) (sample T Y 4 0 5) (sample T Y 4 0 7) (sample T Y 4 1 4) (sample T Y 4 1 5) (sample T Y 4 1 6) (sample T Y 4 1 7) (sample T Y 4 1 8) (sample T Y 4 2 5) (sample T Y 4 2 6) (sample T Y 4 2 7) (sample T Y 4 3 6) (sample T Y 5 0 4) (sample T Y 5 0 5) (sample T Y 5 0 6) (sample T Y 5 0 7) (sample T Y 5 0 8) (sample T Y 5 1 5) (sample T Y 5 1 7) (sample T Y 5 2 5) (sample T Y 5 2 6) (sample T Y 5 2 7) (sample T Y 5 3 6) (sample T Y 6 0 5) (sample T Y 6 0 7)
  · intro hv; exact (sample_adj T Y 1 0 5 (by omega) hv).2.2.1
  · exact sample_law T Y 1 0 6
  · intro hv; exact (sample_adj T Y 1 0 7 (by omega) hv).2.2.2
  · intro hv; exact (sample_adj T Y 1 1 6 (by omega) hv).2.1
  · exact sample_law T Y 2 0 5
  · exact sample_law T Y 2 0 6
  · exact sample_law T Y 2 0 7
  · intro hv; exact (sample_adj T Y 4 0 5 (by omega) hv).1
  · intro hv; exact (sample_adj T Y 4 0 7 (by omega) hv).1
  · intro hv; exact (sample_adj T Y 4 1 4 (by omega) hv).2.2.1
  · exact sample_law T Y 4 1 5
  · exact sample_law T Y 4 1 7
  · intro hv; exact (sample_adj T Y 4 1 8 (by omega) hv).2.2.2
  · exact sample_law T Y 4 2 6
  · intro hv; exact (sample_adj T Y 5 0 5 (by omega) hv).2.2.1
  · intro hv; exact (sample_adj T Y 5 0 5 (by omega) hv).2.2.2
  · exact sample_law T Y 5 0 5
  · intro hv; exact (sample_adj T Y 5 0 7 (by omega) hv).2.2.1
  · intro hv; exact (sample_adj T Y 5 0 7 (by omega) hv).2.2.2
  · exact sample_law T Y 5 0 7
  · exact window
theorem actual_window_1 (T : ℕ) (Y : ℤ) (par : Y % 2 = 1)
    (window : (((((((((((((!(sample T Y 1 0 6) && (sample T Y 2 0 5)) && (sample T Y 2 0 7)) && !(sample T Y 3 0 4)) && !(sample T Y 3 0 5)) && !(sample T Y 3 0 6)) && !(sample T Y 3 0 7)) && !(sample T Y 3 0 8)) && (sample T Y 4 0 5)) && (sample T Y 4 0 6)) && (sample T Y 4 0 7)) && !(sample T Y 5 0 4)) && !(sample T Y 5 0 6)) && !(sample T Y 5 0 8)) = false) :
    (((((guarded false (sample T Y 1 2 6) (sample T Y 1 1 6) (sample T Y 1 2 7) (sample T Y 1 2 5)) || (guarded true (sample T Y 2 1 6) (sample T Y 2 0 6) (sample T Y 2 1 7) (sample T Y 2 1 5))) || (guarded false (sample T Y 3 0 6) (sample T Y 3 1 6) (sample T Y 3 0 7) (sample T Y 3 0 5))) || (guarded true (sample T Y 4 1 6) (sample T Y 4 2 6) (sample T Y 4 1 7) (sample T Y 4 1 5))) || (guarded false (sample T Y 5 2 6) (sample T Y 5 3 6) (sample T Y 5 2 7) (sample T Y 5 2 5))) = true := by
  apply axis_guard_1 (sample T Y 1 0 6) (sample T Y 1 1 6) (sample T Y 1 2 5) (sample T Y 1 2 6) (sample T Y 1 2 7) (sample T Y 2 0 4) (sample T Y 2 0 5) (sample T Y 2 0 6) (sample T Y 2 0 7) (sample T Y 2 0 8) (sample T Y 2 1 5) (sample T Y 2 1 6) (sample T Y 2 1 7) (sample T Y 3 0 4) (sample T Y 3 0 5) (sample T Y 3 0 6) (sample T Y 3 0 7) (sample T Y 3 0 8) (sample T Y 3 1 6) (sample T Y 4 0 3) (sample T Y 4 0 4) (sample T Y 4 0 5) (sample T Y 4 0 6) (sample T Y 4 0 7) (sample T Y 4 0 8) (sample T Y 4 0 9) (sample T Y 4 1 4) (sample T Y 4 1 5) (sample T Y 4 1 6) (sample T Y 4 1 7) (sample T Y 4 1 8) (sample T Y 4 2 6) (sample T Y 5 0 4) (sample T Y 5 0 6) (sample T Y 5 0 8) (sample T Y 5 2 5) (sample T Y 5 2 6) (sample T Y 5 2 7) (sample T Y 5 3 6)
  · exact sample_law T Y 4 0 6
  · intro hv; exact (sample_adj T Y 3 0 8 (by omega) hv).2.2.2
  · exact sample_law T Y 3 0 6
  · intro hv; exact (sample_adj T Y 3 0 4 (by omega) hv).2.2.1
  · intro hv; exact (sample_adj T Y 1 0 6 (by omega) hv).1
  · exact sample_law T Y 4 0 8
  · intro hv; exact (sample_adj T Y 4 0 8 (by omega) hv).2.2.1
  · intro hv; exact (sample_adj T Y 4 0 6 (by omega) hv).2.2.1
  · intro hv; exact (sample_adj T Y 4 0 6 (by omega) hv).2.2.2
  · exact sample_law T Y 4 0 4
  · intro hv; exact (sample_adj T Y 4 0 4 (by omega) hv).2.2.2
  · intro hv; exact (sample_adj T Y 2 1 7 (by omega) hv).2.1
  · intro hv; exact (sample_adj T Y 2 1 5 (by omega) hv).2.1
  · intro hv; exact (sample_adj T Y 2 0 8 (by omega) hv).2.2.2
  · exact sample_law T Y 2 0 7
  · intro hv; exact (sample_adj T Y 2 0 6 (by omega) hv).2.2.2
  · intro hv; exact (sample_adj T Y 2 0 6 (by omega) hv).2.2.1
  · exact sample_law T Y 2 0 5
  · intro hv; exact (sample_adj T Y 2 0 4 (by omega) hv).2.2.1
  · exact window
#print axioms actual_window_0
#print axioms actual_window_1
end Rule137
