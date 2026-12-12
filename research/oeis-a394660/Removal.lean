import Mathlib
import OMAStatements.S_oeis_a394660

namespace SmoothGap

/-- Equality of powers reduces the exponent to one period. -/
theorem reducePow {r m T : ℕ} (h : r^T ≡ 1 [MOD m]) (a : ℕ) :
    r^a ≡ r^(a%T) [MOD m] := by
  calc r^a = r^(a % T + T*(a/T)) := by rw [Nat.mod_add_div]
       _ = r^(a%T)*(r^T)^(a/T) := by rw [pow_add,pow_mul]
       _ ≡ r^(a%T)*1^(a/T) [MOD m] := Nat.ModEq.mul_left _ (h.pow _)
       _ = r^(a%T) := by simp

/-- A single finite cover suffices if, for each covering modulus, subtracting
it from p never gives a smooth shift. This treats collisions q = m exactly. -/
theorem refute_of_period {p T : ℕ} (hp : p.Prime) (oddp : 3≤p) (ht : 0 < T)
    (cover : ∀ a < T, ∀ b < T, ∃ m, 1 < m ∧ (2^T ≡ 1 [MOD m]) ∧ (3^T ≡ 1 [MOD m]) ∧
       (p ≡ 2^a*3^b [MOD m]) ∧ ∀ x y : ℕ, p ≠ m+2^x*3^y) :
    ¬ (∀ n : ℕ, n.Prime → 3≤n → ∃ q : ℕ, q.Prime ∧ q < n ∧ ∃ a b : ℕ, n-q=2^a*3^b) := by
  intro all
  obtain ⟨q,hq,lt,a,b,hab⟩ := all p hp oddp
  obtain ⟨m,hm,h2,h3,hh,exc⟩ := cover _ (Nat.mod_lt a ht) _ (Nat.mod_lt b ht)
  have hs := (reducePow h2 a).mul (reducePow h3 b)
  have cong : p ≡ 2^a*3^b [MOD m] := hh.trans hs.symm
  have eq : p = 2^a*3^b+q := by omega
  have div : m ∣ q := by
    rw [eq] at cong
    exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' (2^a*3^b) (by simpa using cong))
  have same := (Nat.dvd_prime hq).1 div
  rcases same with one|self
  · omega
  · subst m; apply exc a b; omega

#print axioms reducePow
#print axioms refute_of_period
end SmoothGap
