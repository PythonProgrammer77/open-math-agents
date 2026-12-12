import Mathlib
namespace DivReflect

/-- One turn on the reflected side strictly improves the centered deviation,
except on the invariant strip where the other clock decreases instead. -/
theorem energy_outside {q b r : ℤ} (hq : 2≤q) (lo : 0≤r) (hi : r<q) (hb : b ≠ -1) :
    |2*(-b-r-2)+q+1| < |2*(q*b+r)+q+1| := by
  by_cases pos : 0≤b
  · have prod := mul_nonneg (show 0≤q-1 by omega) pos
    rw [abs_of_nonneg (a:=2*(q*b+r)+q+1) (by nlinarith)]
    rw [abs_lt]
    constructor <;> nlinarith
  · have bh : b≤ -2 := by omega
    have prod := mul_nonneg (show 0≤q-1 by omega) (show 0≤ -b-2 by omega)
    rw [abs_of_nonpos (a:=2*(q*b+r)+q+1) (by nlinarith)]
    rw [abs_lt]
    constructor <;> nlinarith

#print axioms energy_outside
end DivReflect
