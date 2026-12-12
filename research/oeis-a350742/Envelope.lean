import Orbit
namespace SquareSisyphus

lemma one_depth {k : ℕ} (hk : 0<k) : 1≤depth k := by
  obtain ⟨i,hi⟩ := (valley_band hk).2.1
  obtain ⟨j,hj⟩ := inc_odd k
  exact Nat.prime_two.factorization_pos_of_dvd (by omega : valley k+inc k≠0) (by omega)

lemma twice_valley {k : ℕ} (hk : 0<k) : 2*valley (k+1) ≤ valley k+inc k := by
  have p : 2^1≤2^(depth k) := Nat.pow_le_pow_right (by decide) (one_depth hk)
  rw [←valley_eq hk]
  simpa using Nat.mul_le_mul_right (valley (k+1)) p

/-- The full trajectory stays below the exact polynomial solution obtained
when each block has a single halving. -/
theorem envelope {k : ℕ} (hk : 0<k) :
    valley k+28*k ≤ 8*k^2+41 := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have e := twice_valley hk
    unfold inc at e
    nlinarith only [ih,e]

/-- At every dyadic multiple of q, the next compressed odd value cannot be
q squared. This includes the uniform exclusion of 1 after powers of two. -/
theorem square_excluded {k q m : ℕ} (hk : 2≤k) (eq : k=q*2^m) :
    valley (k+1)≠q^2 := by
  intro hit
  have eqn := valley_eq (show 0<k by omega)
  rw [hit] at eqn
  have pos := (valley_band (by omega : 0<k)).1
  have bound := envelope (by omega : 0<k)
  have bot : 8*k^2 < 2^(depth k)*q^2 := by
    rw [eqn];unfold inc;nlinarith
  have top : 2^(depth k)*q^2 < 16*k^2 := by
    rw [eqn];unfold inc;nlinarith only [bound,hk]
  have a : (2:ℕ)^(2*m+3)*q^2=8*k^2 := by rw [eq,Nat.mul_comm 2 m,pow_add,pow_mul];ring
  have b : (2:ℕ)^(2*m+4)*q^2=16*k^2 := by rw [eq,Nat.mul_comm 2 m,pow_add,pow_mul];ring
  by_cases small : depth k≤2*m+3
  · rw [←a] at bot
    exact bot.not_ge (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) small))
  · rw [←b] at top
    exact top.not_ge (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))
#print axioms envelope
#print axioms square_excluded
end SquareSisyphus
