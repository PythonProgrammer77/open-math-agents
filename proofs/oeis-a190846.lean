import OMAStatements.S_oeis_a190846
import Mathlib

/-! Correctness of the OEIS A190846 computation for all positive indices. -/

namespace OMA.P_oeis_a190846

open OMA.S_oeis_a190846

private theorem rounding_spec (s d k : ℕ) (hd : 0 < d) :
    roundedQuotient s d = k ↔ nearestEven s d k := by
  let q := s / d
  let r := s % d
  have hr : r < d := Nat.mod_lt s hd
  have hs : d * q + r = s := Nat.div_add_mod s d
  change (if 2 * r < d ∨ (2 * r = d ∧ q % 2 = 0) then q else q + 1) = k ↔ _
  by_cases hlo : k = q
  · subst k
    have hdist : Nat.dist s (d * q) = r := by
      rw [Nat.dist_eq_sub_of_le_right (by omega)]
      omega
    simp only [nearestEven, hdist]
    split_ifs <;> omega
  by_cases hhi : k = q + 1
  · subst k
    have hdist : Nat.dist s (d * (q + 1)) = d - r := by
      rw [Nat.mul_add, Nat.mul_one, Nat.dist_eq_sub_of_le (by omega)]
      omega
    simp only [nearestEven, hdist]
    split_ifs <;> omega
  have hfar : d ≤ Nat.dist s (d * k) := by
    by_cases hk : k < q
    · have hmul := Nat.mul_le_mul_left d (show k + 1 ≤ q by omega)
      rw [Nat.mul_add, Nat.mul_one] at hmul
      have := Nat.dist_tri_left' s (d * k)
      omega
    · have hmul := Nat.mul_le_mul_left d (show (q + 1) + 1 ≤ k by omega)
      simp only [Nat.mul_add, Nat.mul_one] at hmul
      have := Nat.dist_tri_right s (d * k)
      omega
  unfold nearestEven
  split_ifs <;> omega

end OMA.P_oeis_a190846

open OMA.S_oeis_a190846 OMA.P_oeis_a190846 UniqueFactorizationMonoid in
theorem OMA.solution : type_of% @OMA.S_oeis_a190846.main := by
  intro b _ k
  have hcop : Nat.Coprime b (b + 1) := by simp
  rw [radical_mul (Nat.coprime_iff_isRelPrime.mp hcop),
    Nat.radical_eq_prod_primeFactors, Nat.radical_eq_prod_primeFactors]
  exact rounding_spec _ (b + 1) k (Nat.succ_pos b)
