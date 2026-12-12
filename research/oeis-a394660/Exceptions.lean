import Certified
namespace SmoothGap

/-- A simultaneous large residue modulo the two prime powers eliminates all
small preceding primes, including equality with one of the covering divisors. -/
theorem large_only {p q H u v a b : ℕ}
    (pu : H < p % (2^u)) (pv : H < p % (3^v))
    (big : 2^u*3^v + H < p) (small : q≤H) (eq : p=q+2^a*3^b) : False := by
  have kill {m : ℕ} (res : H < p%m) (d : m ∣ 2^a*3^b) : False := by
    have zero := Nat.modEq_zero_iff_dvd.mpr d
    have same : p ≡ q [MOD m] := by simpa [eq] using zero.add_left q
    change p%m=q%m at same
    have := Nat.mod_le q m
    omega
  by_cases hu : u≤a
  · exact kill pu (dvd_mul_of_dvd_left (pow_dvd_pow 2 hu) _)
  by_cases hv : v≤b
  · exact kill pv (dvd_mul_of_dvd_right (pow_dvd_pow 3 hv) _)
  have aa : 2^a ≤ 2^u := Nat.pow_le_pow_right (by decide) (by omega)
  have bb : 3^b ≤ 3^v := Nat.pow_le_pow_right (by decide) (by omega)
  have := Nat.mul_le_mul aa bb
  omega

theorem small_of_witness {p q c M s H : ℕ} (hq : q.Prime) (eq : p=q+s)
    (hp : p ≡ c [MOD M])
    (w : ∃ m, 1 < m ∧ m ≤ H ∧ m ∣ M ∧ c ≡ s [MOD m]) : q≤H := by
  obtain ⟨m,hm,hH,d,ms⟩ := w
  have pc := (hp.of_dvd d).trans ms
  rw [eq,Nat.add_comm q s] at pc
  have dv : m∣q := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' s (by simpa using pc))
  have z := (Nat.dvd_prime hq).1 dv
  omega

#print axioms large_only
#print axioms small_of_witness
end SmoothGap
