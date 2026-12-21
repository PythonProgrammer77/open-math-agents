import OMAStatements.S_oeis_a233542

/-! Local restrictions for A233542. Congruences with residue −1 are stated
as divisibility of the successor or as equality modulo a positive modulus. -/
namespace Sun233

def value (k m : ℕ) := (k ^ 2).totient * m.totient - 1

theorem phi_square (k : ℕ) : (k ^ 2).totient = k * k.totient := by
  obtain rfl | hk := Nat.eq_zero_or_pos k
  · simp
  have h := Nat.totient_gcd_mul_totient_mul k k
  rw [Nat.gcd_self, mul_assoc] at h
  rw [sq, mul_comm k k.totient]
  exact Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hk) h

theorem successor {k m : ℕ} (hk : 0 < k) (hm : 0 < m) :
    value k m + 1 = (k ^ 2).totient * m.totient :=
  Nat.sub_add_cancel (Nat.mul_pos (Nat.totient_pos.mpr (pow_pos hk 2)) (Nat.totient_pos.mpr hm))

theorem gcd_remainder {n k : ℕ} (h : k ^ 2 ≤ n) :
    k.gcd (n - k ^ 2) = k.gcd n := by
  have ht := Nat.gcd_add_mul_right_right k (n - k ^ 2) k
  rw [← sq, Nat.sub_add_cancel h] at ht
  exact ht.symm

theorem minus_one_mod {d x : ℕ} (hd : 0 < d) (h : d ∣ x + 1) : x % d = d - 1 := by
  have hh := Nat.mod_eq_zero_of_dvd h
  have lo := Nat.mod_lt x hd
  rw [Nat.add_mod] at hh
  by_cases he : d = 1
  · rw [he, Nat.mod_one]
  rw [Nat.mod_eq_of_lt (by omega : 1 < d)] at hh
  by_contra hne
  rw [Nat.mod_eq_of_lt (by omega : x % d + 1 < d)] at hh
  omega

theorem four_dvd {k m : ℕ} (hk : 2 ≤ k) (hm : 3 ≤ m) :
    4 ∣ value k m + 1 := by
  rw [successor (by omega) (by omega)]
  exact Nat.mul_dvd_mul (even_iff_two_dvd.mp (Nat.totient_even (by nlinarith : 2 < k ^ 2)))
    (even_iff_two_dvd.mp (Nat.totient_even hm))

theorem congruences {k m : ℕ} (hk : 2 ≤ k) (hm : 3 ≤ m) :
    value k m % 4 = 3 ∧ value k m % k = k - 1 ∧
    value k m % (k ^ 2).totient = (k ^ 2).totient - 1 ∧
    value k m % m.totient = m.totient - 1 := by
  refine ⟨minus_one_mod (by decide : 0 < 4) (four_dvd hk hm), ?_, ?_, ?_⟩
  · apply minus_one_mod (by omega)
    rw [successor (by omega) (by omega), phi_square, mul_assoc]
    exact dvd_mul_right _ _
  · apply minus_one_mod (Nat.totient_pos.mpr (by positivity))
    rw [successor (by omega) (by omega)]
    exact dvd_mul_right _ _
  · apply minus_one_mod (Nat.totient_pos.mpr (by omega))
    rw [successor (by omega) (by omega)]
    exact dvd_mul_left _ _

theorem inverse_constraint {k m p q : ℕ} (hk : 0 < k) (hm : 0 < m)
    (hf : value k m = p * q) :
    p.Coprime (k * k.totient) ∧ (p * q + 1) % (k * k.totient) = 0 := by
  have he := successor hk hm
  rw [hf, phi_square] at he
  have hd : k * k.totient ∣ p * q + 1 := by rw [he]; exact dvd_mul_right _ _
  have hc : (p*q+1).Coprime (p*q) := by
    rw [add_comm]
    exact Nat.coprime_add_self_left.mpr (Nat.coprime_one_left _)
  exact ⟨(hc.symm.of_dvd_left (dvd_mul_right _ _)).of_dvd_right hd,
    Nat.mod_eq_zero_of_dvd hd⟩

theorem gap_square {k m p d : ℕ} (hk : 0 < k) (hm : 0 < m)
    (hf : value k m = p * (p + d)) :
    (2*p+d)^2 + 4 = d^2 + 4 * (k * k.totient * m.totient) := by
  have he := successor hk hm
  rw [hf, phi_square] at he
  rw [← he]
  ring

theorem twin_square {k m p : ℕ} (hk : 0 < k) (hm : 0 < m)
    (hf : value k m = p * (p + 2)) :
    k * k.totient * m.totient = (p+1)^2 := by
  rw [← phi_square, ← successor hk hm, hf]
  ring

end Sun233
#print axioms Sun233.congruences
#print axioms Sun233.gcd_remainder
#print axioms Sun233.inverse_constraint
#print axioms Sun233.gap_square
#print axioms Sun233.twin_square
