import Mathlib

/-!
# OEIS A190846

Source: https://oeis.org/A190846 and https://oeis.org/A190846/b190846.txt
Credit: @PythonProgrammer77

For A = 1, B = b ≥ 1 and C = b + 1, the entry rounds rad(ABC)/C to the nearest
integer. The table resolves exact halves in favor of the even neighbor. For
example, a(19) = 10 rounds 19/2 upward and a(147) = 10 rounds 21/2 downward.
-/

namespace OMA.S_oeis_a190846

/-- Round a nonnegative ratio using its quotient and remainder (for d > 0). -/
def roundedQuotient (s d : ℕ) : ℕ :=
  let q := s / d
  let twiceRem := 2 * (s % d)
  if twiceRem < d ∨ (twiceRem = d ∧ q % 2 = 0) then q else q + 1

/-- Compute the sequence by factoring the consecutive integers b and b + 1 separately. -/
def a (b : ℕ) : ℕ :=
  let radB := ∏ p ∈ b.primeFactors, p
  let radC := ∏ p ∈ (b + 1).primeFactors, p
  roundedQuotient (radB * radC) (b + 1)

/-- The distance from k to s/d is less than half, or exactly half with k even.
Multiplication by 2d expresses the condition in natural numbers. -/
def nearestEven (s d k : ℕ) : Prop :=
  let twiceError := 2 * Nat.dist s (d * k)
  twiceError < d ∨ (twiceError = d ∧ k % 2 = 0)

/-- The sequence has precisely the nearest-integer values specified by OEIS. -/
theorem main : ∀ b : ℕ, 1 ≤ b → ∀ k : ℕ,
    a b = k ↔ nearestEven (UniqueFactorizationMonoid.radical (b * (b + 1))) (b + 1) k := by
  sorry

end OMA.S_oeis_a190846
