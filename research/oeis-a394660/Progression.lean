import Exceptions
import Certificates

namespace SmoothGap

theorem co_transfer {a b m : ℕ} (z : a ≡ b [MOD m]) (h : b.Coprime m) : a.Coprime m := by
  change a%m=b%m at z
  change a.gcd m=1
  rw [Nat.gcd_comm a m,Nat.gcd_rec m a,z,←Nat.gcd_rec m b,Nat.gcd_comm m b]
  exact h

theorem prime_pair {u v s t : ℕ} (pos : u*v ≠ 0) (uv : u.Coprime v)
    (cs : s.Coprime u) (ct : t.Coprime v) (N : ℕ) :
    ∃ p > N, p.Prime ∧ (p ≡ s [MOD u]) ∧ p ≡ t [MOD v] := by
  let z := Nat.chineseRemainder uv s t
  have cz : z.val.Coprime (u*v) := Nat.coprime_mul_iff_right.mpr
    ⟨co_transfer z.property.1 cs,co_transfer z.property.2 ct⟩
  obtain ⟨p,pN,hp,rel⟩ := Nat.forall_exists_prime_gt_and_modEq N pos cz
  exact ⟨p,pN,hp,(rel.of_dvd (dvd_mul_right _ _)).trans z.property.1,
    (rel.of_dvd (dvd_mul_left _ _)).trans z.property.2⟩

theorem large_plus {p q H e a b : ℕ} (h2 : H+1 < 2^e) (h3 : H+1 < 3^e)
    (d : 6^e ∣ p+1) (big : 6^e+H < p) (small : q≤H) (eq : p=q+2^a*3^b) : False := by
  have fac : 6^e=2^e*3^e := by rw [←Nat.mul_pow]
  have kill {m : ℕ} (size : H+1 < m) (dm : m ∣ 6^e) (ds : m ∣ 2^a*3^b) : False := by
    have use := Nat.modEq_zero_iff_dvd.mpr ds
    have cp : p+1 ≡ q+1 [MOD m] := by simpa [eq] using (use.add_left q).add_right 1
    have t := Nat.modEq_zero_iff_dvd.mp (cp.symm.trans (Nat.modEq_zero_iff_dvd.mpr (dm.trans d)))
    have := Nat.le_of_dvd (Nat.succ_pos q) t
    omega
  by_cases ha : e≤a
  · exact kill h2 (by rw [fac]; exact dvd_mul_right _ _) (dvd_mul_of_dvd_left (pow_dvd_pow 2 ha) _)
  by_cases hb : e≤b
  · exact kill h3 (by rw [fac]; exact dvd_mul_left _ _) (dvd_mul_of_dvd_right (pow_dvd_pow 3 hb) _)
  have aa : 2^a ≤ 2^e := Nat.pow_le_pow_right (by decide) (by omega)
  have bb : 3^b ≤ 3^e := Nat.pow_le_pow_right (by decide) (by omega)
  have := Nat.mul_le_mul aa bb
  omega

#print axioms prime_pair
#print axioms large_plus
end SmoothGap
