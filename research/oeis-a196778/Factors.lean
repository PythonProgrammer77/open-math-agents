import Progressions

namespace FourPrime
private theorem four_pow (n : ℕ) : (2:ℤ)^(2*n)=4^n := by rw [pow_mul]; norm_num
/-- The shifted Mersenne divisors are from the earlier A196778 desk handoff. -/
theorem minus_plus (n k d : ℕ) (hk : 0<k) (h1 : d ∣ n) (h2 : d ∣ 2*k-1) :
    (2:ℤ)^d-1 ∣ 4^n-4^k+1 := by
  have a := dvd_pow_sub_one_of_dvd (r:=(2:ℤ)) (h1.trans (dvd_mul_left n 2))
  have b := dvd_pow_sub_one_of_dvd (r:=(2:ℤ)) h2
  have e : 2*(2:ℤ)^(2*k-1)=2^(2*k) := by
    conv_rhs => rw [← Nat.sub_add_cancel (show 1≤2*k by omega),pow_succ]
    ring
  have q := dvd_sub a (dvd_mul_of_dvd_right b (2:ℤ))
  rw [show (4:ℤ)^n-4^k+1 = (2^(2*n)-1)-2*(2^(2*k-1)-1) by
    simp only [four_pow] at *; linarith]
  exact q

theorem minus_minus (n k d : ℕ) (hn : 0<n) (h1 : d ∣ 2*n-1) (h2 : d ∣ k) :
    (2:ℤ)^d-1 ∣ 4^n-4^k-1 := by
  have a := dvd_pow_sub_one_of_dvd (r:=(2:ℤ)) h1
  have b := dvd_pow_sub_one_of_dvd (r:=(2:ℤ)) (h2.trans (dvd_mul_left k 2))
  have e : 2*(2:ℤ)^(2*n-1)=2^(2*n) := by
    conv_rhs => rw [← Nat.sub_add_cancel (show 1≤2*n by omega),pow_succ]
    ring
  have q := dvd_sub (dvd_mul_of_dvd_right a (2:ℤ)) b
  rw [show (4:ℤ)^n-4^k-1 = 2*(2^(2*n-1)-1)-(2^(2*k)-1) by
    simp only [four_pow] at *; linarith]
  exact q

theorem plus_minus (n k d : ℕ) (hd : 0<d) (h1 : d ∣ 2*n+1) (h2 : d ∣ 2*k+1) :
    (2:ℤ)^d-1 ∣ 4^n+4^k-1 := by
  have a := dvd_pow_sub_one_of_dvd (r:=(2:ℤ)) h1
  have b := dvd_pow_sub_one_of_dvd (r:=(2:ℤ)) h2
  have twice : (2:ℤ)^d-1 ∣ 2*(4^n+4^k-1) := by
    rw [show 2*((4:ℤ)^n+4^k-1) = (2^(2*n+1)-1)+(2^(2*k+1)-1) by simp only [pow_succ,four_pow]; ring]
    exact dvd_add a b
  have p : (2:ℤ)^(d-1)*2=2^d := by
    conv_rhs => rw [← Nat.sub_add_cancel (show 1≤d by omega),pow_succ]
  have q := dvd_sub (dvd_mul_of_dvd_right twice ((2:ℤ)^(d-1)))
    (dvd_mul_right ((2:ℤ)^d-1) (4^n+4^k-1))
  rw [show (4:ℤ)^n+4^k-1 = 2^(d-1)*(2*(4^n+4^k-1)) - (2^d-1)*(4^n+4^k-1) by
    linear_combination -(4^n+4^k-1)*p]
  exact q

theorem true_not_prime (n k d p : ℕ) (hn : 3≤n) (hk : k<n) (hd : 2≤d) (dn : d≤n)
    (hp : p.Prime) (lo : (4:ℤ)^n-4^k-1 ≤ p) (dv : (2:ℤ)^d-1 ∣ (p:ℤ)) : False := by
  have z : (1:ℤ)<2^d-1 := by have := pow_le_pow_right₀ (by decide : (1:ℤ)≤2) hd; norm_num at this; omega
  have big : (2:ℤ)^d-1 < p := by
    have lhs := pow_le_pow_right₀ (by decide : (1:ℤ)≤2) dn
    have a := pow_le_pow_right₀ (by decide : (1:ℤ)≤4) (show k+1≤n by omega)
    have b := pow_le_pow_left₀ (by decide : (0:ℤ)≤2) (by decide : (2:ℤ)≤4) (n-1)
    have h3 := pow_le_pow_right₀ (by decide : (1:ℤ)≤4) (show 1≤n-1 by omega)
    have en : n-1+1=n := by omega
    rw [pow_succ] at a
    have f2 : (2:ℤ)^n=2^(n-1)*2 := by conv_lhs => rw [← en,pow_succ]
    have f4 : (4:ℤ)^n=4^(n-1)*4 := by conv_lhs => rw [← en,pow_succ]
    norm_num at h3; linarith
  have pn : (p:ℤ).natAbs=p := by simp
  have dnat := (Int.natAbs_dvd_natAbs).2 dv
  rw [pn] at dnat
  have pos : (0:ℤ)≤2^d-1 := by omega
  have cast : (((2:ℤ)^d-1).natAbs : ℤ) = 2^d-1 := by rw [Int.natCast_natAbs,abs_of_nonneg pos]
  rcases (Nat.dvd_prime hp).1 dnat with h|h <;> omega

#print axioms plus_minus
#print axioms true_not_prime
end FourPrime
