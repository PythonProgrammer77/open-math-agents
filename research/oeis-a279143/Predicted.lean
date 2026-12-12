import Axis
namespace Rule137

/- Six interior axis masks from the upstream A279141/A279143 R1 reduction.
   Bits 3 through 26 form the 24-cell repeating word. -/
def predicted (t x : ℕ) : Bool :=
  let mask : ℕ := match t%6 with
    | 0 => 68507093 | 1 => 29360448 | 2 => 89510933
    | 3 => 82368 | 4 => 97785173 | _ => 21086208
  mask.testBit (3+(x+21)%24)

private theorem phase_table_0 : ∀ pt : Fin 6, ∀ py : Fin 24, py.val%2=0 →
    (((((((((((predicted (pt.val+1) (py.val+6)) && !(predicted (pt.val+2) (py.val+5))) && !(predicted (pt.val+2) (py.val+6))) && !(predicted (pt.val+2) (py.val+7))) && (predicted (pt.val+3) (py.val+6))) && !(predicted (pt.val+4) (py.val+5))) && !(predicted (pt.val+4) (py.val+7))) && !(predicted (pt.val+6) (py.val+5))) && !(predicted (pt.val+6) (py.val+7))) && !(!(predicted (pt.val+2) (py.val+4)) && !(predicted (pt.val+3) (py.val+5)))) && !(!(predicted (pt.val+2) (py.val+8)) && !(predicted (pt.val+3) (py.val+7)))) = false := by decide +kernel

theorem predicted_window_0 (T : ℕ) (Y : ℤ) (par : Y%2=0) (pt : Fin 6) (py : Fin 24)
    (phase : py.val%2=0)
    (axis : ∀ (h : ℕ) (j : ℤ), h ≤ 6 → 0 ≤ j → j ≤ 12 → sample T Y h 0 j = predicted (pt.val+h) (py.val+j.toNat)) :
    (((((guarded true (sample T Y 1 2 6) (sample T Y 1 1 6) (sample T Y 1 2 7) (sample T Y 1 2 5)) || (guarded false (sample T Y 2 1 6) (sample T Y 2 0 6) (sample T Y 2 1 7) (sample T Y 2 1 5))) || (guarded true (sample T Y 3 0 6) (sample T Y 3 1 6) (sample T Y 3 0 7) (sample T Y 3 0 5))) || (guarded false (sample T Y 4 1 6) (sample T Y 4 2 6) (sample T Y 4 1 7) (sample T Y 4 1 5))) || (guarded true (sample T Y 5 2 6) (sample T Y 5 3 6) (sample T Y 5 2 7) (sample T Y 5 2 5))) = true := by
  apply actual_window_0 T Y par
  rw [axis 1 6 (by decide) (by decide) (by decide), axis 2 4 (by decide) (by decide) (by decide), axis 2 5 (by decide) (by decide) (by decide), axis 2 6 (by decide) (by decide) (by decide), axis 2 7 (by decide) (by decide) (by decide), axis 2 8 (by decide) (by decide) (by decide), axis 3 5 (by decide) (by decide) (by decide), axis 3 6 (by decide) (by decide) (by decide), axis 3 7 (by decide) (by decide) (by decide), axis 4 5 (by decide) (by decide) (by decide), axis 4 7 (by decide) (by decide) (by decide), axis 6 5 (by decide) (by decide) (by decide), axis 6 7 (by decide) (by decide) (by decide)]
  exact phase_table_0 pt py phase

private theorem phase_table_1 : ∀ pt : Fin 6, ∀ py : Fin 24, py.val%2=1 →
    (((((((((((((!(predicted (pt.val+1) (py.val+6)) && (predicted (pt.val+2) (py.val+5))) && (predicted (pt.val+2) (py.val+7))) && !(predicted (pt.val+3) (py.val+4))) && !(predicted (pt.val+3) (py.val+5))) && !(predicted (pt.val+3) (py.val+6))) && !(predicted (pt.val+3) (py.val+7))) && !(predicted (pt.val+3) (py.val+8))) && (predicted (pt.val+4) (py.val+5))) && (predicted (pt.val+4) (py.val+6))) && (predicted (pt.val+4) (py.val+7))) && !(predicted (pt.val+5) (py.val+4))) && !(predicted (pt.val+5) (py.val+6))) && !(predicted (pt.val+5) (py.val+8))) = false := by decide +kernel

theorem predicted_window_1 (T : ℕ) (Y : ℤ) (par : Y%2=1) (pt : Fin 6) (py : Fin 24)
    (phase : py.val%2=1)
    (axis : ∀ (h : ℕ) (j : ℤ), h ≤ 6 → 0 ≤ j → j ≤ 12 → sample T Y h 0 j = predicted (pt.val+h) (py.val+j.toNat)) :
    (((((guarded false (sample T Y 1 2 6) (sample T Y 1 1 6) (sample T Y 1 2 7) (sample T Y 1 2 5)) || (guarded true (sample T Y 2 1 6) (sample T Y 2 0 6) (sample T Y 2 1 7) (sample T Y 2 1 5))) || (guarded false (sample T Y 3 0 6) (sample T Y 3 1 6) (sample T Y 3 0 7) (sample T Y 3 0 5))) || (guarded true (sample T Y 4 1 6) (sample T Y 4 2 6) (sample T Y 4 1 7) (sample T Y 4 1 5))) || (guarded false (sample T Y 5 2 6) (sample T Y 5 3 6) (sample T Y 5 2 7) (sample T Y 5 2 5))) = true := by
  apply actual_window_1 T Y par
  rw [axis 1 6 (by decide) (by decide) (by decide), axis 2 5 (by decide) (by decide) (by decide), axis 2 7 (by decide) (by decide) (by decide), axis 3 4 (by decide) (by decide) (by decide), axis 3 5 (by decide) (by decide) (by decide), axis 3 6 (by decide) (by decide) (by decide), axis 3 7 (by decide) (by decide) (by decide), axis 3 8 (by decide) (by decide) (by decide), axis 4 5 (by decide) (by decide) (by decide), axis 4 6 (by decide) (by decide) (by decide), axis 4 7 (by decide) (by decide) (by decide), axis 5 4 (by decide) (by decide) (by decide), axis 5 6 (by decide) (by decide) (by decide), axis 5 8 (by decide) (by decide) (by decide)]
  exact phase_table_1 pt py phase

#print axioms predicted_window_0
#print axioms predicted_window_1
end Rule137
