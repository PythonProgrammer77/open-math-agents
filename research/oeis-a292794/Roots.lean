import Profile
import Barrier
import Rough
namespace FibOffset
open OMA.S_oeis_a292794

/-- A single profile covers both open families in the published index split. -/
theorem root_profile {n p u c s : ℕ} (hn : 1 ≤ n) (hp : p.Prime) (np : n < p)
    (index : s+1=c*p) (e : fibLcm n=u*Nat.fib (s+1)+Nat.fib s) (m : ℕ) :
    Nat.gcd (fibLcm n) (quotientLucas u m).natAbs = Nat.gcd (fibLcm n) (Nat.fib (m*c)) := by
  rw [gcd_profile e m,index,←Nat.mul_assoc,drop_prime hn hp np]

/-- Apply the infinite orbit test directly to the original forbidden congruence. -/
theorem test_congruence {n p c s : ℕ} (hn : 1 ≤ n) (hp : p.Prime) (np : n < p)
    (hs : 2 ≤ s) (index : s+1=c*p) (e : fibLcm n ≡ Nat.fib s [MOD Nat.fib (s+1)]) :
    let u := fibLcm n / Nat.fib (s+1)
    ∀ m, Nat.gcd (fibLcm n) (quotientLucas u m).natAbs = Nat.gcd (fibLcm n) (Nat.fib (m*c)) := by
  have hlt : Nat.fib s < Nat.fib (s+1) := (Nat.fib_lt_fib hs).mpr (by omega)
  have h := Nat.mod_add_div (fibLcm n) (Nat.fib (s+1))
  change fibLcm n % Nat.fib (s+1) = Nat.fib s % Nat.fib (s+1) at e
  rw [Nat.mod_eq_of_lt hlt] at e
  rw [e, Nat.mul_comm, Nat.add_comm] at h
  exact root_profile hn hp np index h.symm

#print axioms root_profile
#print axioms test_congruence
end FibOffset
