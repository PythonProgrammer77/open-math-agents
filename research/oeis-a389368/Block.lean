import Cycle

namespace FiveMinusThree
def raw (x : ℕ) : ℕ := if x%2=0 then x/2 else (5*x-3)/2
def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1,x => (if x%2=0 then 0 else 1) + oddCount k (raw x)

theorem raw_lift (r q : ℕ) : raw (r+2*q) = raw r + (if r%2=0 then 1 else 5)*q := by
  by_cases h : r%2=0 <;> simp [raw,Nat.add_mod,h] <;> omega

theorem block_lift (k r q : ℕ) :
    raw^[k] (r+2^k*q) = raw^[k] r + 5^(oddCount k r)*q := by
  induction k generalizing r q with
  | zero => simp [oddCount]
  | succ k ih =>
    simp only [Function.iterate_succ_apply,oddCount]
    rw [show r+2^(k+1)*q = r+2*(2^k*q) by ring,raw_lift]
    rw [show raw r + (if r%2=0 then 1 else 5)*(2^k*q) =
      raw r + 2^k*((if r%2=0 then 1 else 5)*q) by ring,ih]
    by_cases h : r%2=0 <;> simp [h,pow_succ, Nat.one_add] <;> ring

theorem half_le_raw (x : ℕ) : x ≤ 2*raw x := by
  by_cases h : x%2=0 <;> simp [raw,h] <;> omega

theorem max_skip (k x : ℕ) : x ≤ 2^k*raw^[k] x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    simpa only [pow_succ,Function.iterate_succ_apply, mul_assoc,mul_left_comm,mul_comm]
      using (half_le_raw x).trans (Nat.mul_le_mul_left 2 (ih (raw x)))

theorem no_skipped_minimum {k x m : ℕ} (h : 2^k*m < x) :
    ∀ j ≤ k, m < raw^[j] x := by
  intro j hj
  by_contra! hz
  have p := (max_skip j x).trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) hj) hz)
  omega

#print axioms block_lift
#print axioms no_skipped_minimum
end FiveMinusThree
