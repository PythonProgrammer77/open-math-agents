import OMAStatements.S_oeis_a164338
import Mathlib

namespace RATSEvidence
open OMA.S_oeis_a164338

private lemma decimal_mod (d : List ℕ) : Nat.ofDigits 10 d ≡ d.sum [MOD 9] := by
  simpa only [show 10 % 9 = 1 by decide, Nat.ofDigits_one] using Nat.ofDigits_modEq 10 9 d

theorem step_mod (n : ℕ) : rats n ≡ 2 * n [MOD 9] := by
  let r := Nat.ofDigits 10 (Nat.digits 10 n).reverse
  have hr : r ≡ n [MOD 9] := by
    have h := decimal_mod (Nat.digits 10 n).reverse
    rw [List.sum_reverse] at h
    exact h.trans (Nat.modEq_digits_sum 9 10 (by decide) n).symm
  let d := Nat.digits 10 (n + r)
  let s := d.mergeSort fun a b => decide (b ≤ a)
  have perm : s.Perm d := List.mergeSort_perm _ _
  calc
    rats n ≡ s.sum [MOD 9] := decimal_mod s
    _ = d.sum := perm.sum_eq
    _ ≡ n + r [MOD 9] := (Nat.modEq_digits_sum 9 10 (by decide) (n + r)).symm
    _ ≡ n + n [MOD 9] := (Nat.ModEq.refl n).add hr
    _ = 2 * n := by omega

theorem iterate_mod (n k : ℕ) : (rats^[k]) n ≡ 2 ^ k * n [MOD 9] := by
  induction k with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    exact (step_mod _).trans (by simpa [Nat.mul_assoc] using ih.mul_left 2)

theorem three_dvd_iterate_iff (n k : ℕ) : 3 ∣ (rats^[k]) n ↔ 3 ∣ n := by
  have h : (rats^[k]) n ≡ 2 ^ k * n [MOD 3] :=
    (iterate_mod n k).of_dvd (by decide : 3 ∣ 9)
  have cp : Nat.Coprime 3 (2 ^ k) := (by decide : Nat.Coprime 3 2).pow_right k
  exact (h.dvd_iff (dvd_refl 3)).trans cp.dvd_mul_left

theorem multiple_of_three_excludes_creeper {n : ℕ} (hn : 3 ∣ n) (k j : ℕ) :
    (rats^[k]) n ≠ (rats^[j]) 12334444 := by
  intro eq
  have h := (three_dvd_iterate_iff n k).2 hn
  rw [eq] at h
  have := (three_dvd_iterate_iff 12334444 j).1 h
  omega

end RATSEvidence
