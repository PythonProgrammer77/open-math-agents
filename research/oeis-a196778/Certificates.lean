import Mathlib
import OMAStatements.S_oeis_a196778

namespace FourPrime
open OMA.S_oeis_a196778

theorem fermat_excludes (m b : ℕ) (co : b.Coprime m)
    (h : b^(m-1) % m ≠ 1 % m) : ¬ m.Prime := by
  intro hp
  exact h (Nat.ModEq.pow_card_sub_one_eq_one hp co)

theorem proper_residue (m p : ℕ) (h : 1<p) (small : p < m) (zero : m%p=0) : ¬ m.Prime := by
  intro prime
  have d := Nat.dvd_of_mod_eq_zero zero
  rcases (Nat.dvd_prime prime).1 d with v|v <;> omega

theorem square_middle (k : ℕ) :
    (4 : ℤ)^(2*k+1)-4^(k+1)+1 = (2*4^k-1)^2 := by
  rw [show 2*k+1=k*2+1 by omega,pow_succ,pow_mul,pow_succ]
  ring

theorem neg_row (n : ℕ) (positive : 1 ≤ n)
    (row : ∀ k < n, ∀ s : ℤ, s=1 ∨ s= -1 → ∀ t : ℤ, t=1 ∨ t= -1 →
      ∀ p : ℕ, (p : ℤ) = 4^(n:ℕ)+s*4^(k:ℕ)+t → ¬ p.Prime) :
    ¬ (type_of% @OMA.S_oeis_a196778.main) := by
  intro h
  obtain ⟨k,hk,s,t,hs,ht,p,hp,eq⟩ := h n positive
  exact row k hk s hs t ht p eq hp

#print axioms fermat_excludes
#print axioms square_middle
#print axioms neg_row
end FourPrime
