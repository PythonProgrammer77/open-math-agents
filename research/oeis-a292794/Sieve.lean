import Roots
namespace FibOffset
open OMA.S_oeis_a292794

/-- The first two nonconstant orbit equations use a linear and a quadratic
polynomial of the proposed quotient. For c=1 their Fibonacci constants are 1
and 2. For c=2 they are 3 and 8. -/
theorem two_tests {n p u c s : ℕ} (hn : 1 ≤ n) (hp : p.Prime) (np : n < p)
    (index : s+1=c*p) (e : fibLcm n=u*Nat.fib (s+1)+Nat.fib s) :
    Nat.gcd (fibLcm n) (1-2*(u:ℤ)).natAbs = Nat.gcd (fibLcm n) (Nat.fib (2*c)) ∧
    Nat.gcd (fibLcm n) (3*(u:ℤ)^2-3*u+2).natAbs = Nat.gcd (fibLcm n) (Nat.fib (3*c)) := by
  have h₂ : quotientLucas u 2 = 1-2*(u:ℤ) := by simp [quotientLucas]
  have h₃ : quotientLucas u 3 = 3*(u:ℤ)^2-3*u+2 := by simp [quotientLucas]; ring
  exact ⟨h₂ ▸ root_profile hn hp np index e 2, h₃ ▸ root_profile hn hp np index e 3⟩

#print axioms two_tests
end FibOffset
