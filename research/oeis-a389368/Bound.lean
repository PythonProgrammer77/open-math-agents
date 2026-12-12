import Cycle

namespace FiveMinusThree
open OMA.S_oeis_a389368

theorem defect_pos (t x : ℕ) (ht : 0<t) : 0 < defect t x := by
  cases t with
  | zero => omega
  | succ t => simp only [defect]; positivity

theorem power_cap (t m : ℕ) (ht : 0<t) (hr : regular m) (ret : a^[t] m=m) :
    total t m ≤ (5^t-1).log2 := by
  have h := affine t m hr
  rw [ret] at h
  have p := defect_pos t m ht
  have lt : 2^(total t m) < 5^t := by
    apply Nat.lt_of_mul_lt_mul_right (a := m)
    omega
  have nz : 5^t-1 ≠ 0 := by have := Nat.two_pow_pos (total t m); omega
  exact (Nat.le_log2 nz).2 (by omega)

theorem computable_ceiling (t m : ℕ) (ht : 0<t) (hr : regular m)
    (above : ∀ i ≤ t, m ≤ a^[i] m) (ret : a^[t] m=m) :
    m ≤ (3*t*5^(t-1)) / (5^t-2^(5^t-1).log2) := by
  have cap := power_cap t m ht hr ret
  have bound := ceiling t m ht hr above ret
  have p : 1<5^t := one_lt_pow₀ (by decide) (by omega)
  have d := (Nat.le_log2 (n := 5^t-1) (by omega)).1 (Nat.le_refl _)
  have c : 2 ^ (total t m) ≤ 2 ^ (5^t-1).log2 := Nat.pow_le_pow_right (by decide) cap
  exact (Nat.le_div_iff_mul_le (by omega)).2
    ((Nat.mul_le_mul_left m (show 5^t - 2^(5^t-1).log2 ≤ 5^t - 2^(total t m) by omega)).trans bound)

theorem successor_not_five (x : ℕ) (hr : regular x) : ¬ 5 ∣ a x := by
  intro h
  have e := edge x hr
  have dvd := h.trans (dvd_mul_left (a x) (2^((5*x-3).factorization 2)))
  omega

#print axioms computable_ceiling
#print axioms successor_not_five
end FiveMinusThree
