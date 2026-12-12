import Mathlib
import OMAStatements.S_oeis_a292794
namespace FibOffset
open OMA.S_oeis_a292794

theorem determinant (k t : ℕ) :
    (Nat.fib (k+1):ℤ)*Nat.fib (k+t) - (Nat.fib k:ℤ)*Nat.fib (k+t+1) =
      (-1:ℤ)^k * Nat.fib t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have a : Nat.fib (k+1+1) = Nat.fib k+Nat.fib (k+1) := Nat.fib_add_two
    have b : Nat.fib (k+1+t+1) = Nat.fib (k+t)+Nat.fib (k+t+1) := by
      rw [show k+1+t+1 = (k+t)+2 by omega, Nat.fib_add_two]
    rw [a,b,show k+1+t=k+t+1 by omega]
    push_cast
    linarith only [ih]

/-- Transfer the unknown quotient to a Fibonacci index an arbitrary offset to
the left. The modulus may be any shared divisor of the LCM and the Fibonacci
number at the new index. -/
theorem transfer {L u m k t : ℕ}
    (val : L = u*Nat.fib (k+t+1) + Nat.fib (k+t))
    (dL : m ∣ L) (dt : m ∣ Nat.fib t) :
    m ∣ u*Nat.fib (k+1)+Nat.fib k := by
  have cf : (Nat.fib (k+t+1)).Coprime L := by
    rw [val,Nat.add_comm (u*Nat.fib (k+t+1)) _,Nat.coprime_add_mul_right_right]
    exact (Nat.fib_coprime_fib_succ _).symm
  have cm : m.Coprime (Nat.fib (k+t+1)) := (cf.of_dvd_right dL).symm
  have hz := determinant k t
  have ve : (L:ℤ) = (u:ℤ)*Nat.fib (k+t+1)+Nat.fib (k+t) := by exact_mod_cast val
  have eq : ((u:ℤ)*Nat.fib (k+1)+Nat.fib k)*Nat.fib (k+t+1) =
      L*(Nat.fib (k+1):ℤ) - (-1:ℤ)^k*Nat.fib t := by rw [ve,←hz]; ring
  have dlz : (m:ℤ) ∣ (L:ℤ) := by exact_mod_cast dL
  have dtz : (m:ℤ) ∣ (Nat.fib t:ℤ) := by exact_mod_cast dt
  have dprod : (m:ℤ) ∣ ((u:ℤ)*Nat.fib (k+1)+Nat.fib k)*Nat.fib (k+t+1) := by
    rw [eq]
    exact dvd_sub (dvd_mul_of_dvd_left dlz _) (dvd_mul_of_dvd_right dtz _)
  exact cm.dvd_of_dvd_mul_right (by exact_mod_cast dprod)

#print axioms determinant
#print axioms transfer
end FibOffset
