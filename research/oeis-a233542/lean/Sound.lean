import CertTest

namespace Sun

theorem test_prime (p : ℕ) (h : test p = true) : p.Prime := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h2, hp⟩, hg⟩ := h
  by_contra hc
  have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hc
  have hm := (Nat.not_prime_iff_minFac_lt h2).mp hc
  by_cases hsmall : p ≤ 6400
  · rw [if_pos hsmall, beq_iff_eq] at hg
    have hlt := (Nat.coprime_factorial_iff (by omega : p ≠ 1)).mp
      (show p.Coprime (min 80 (p-1)).factorial from hg)
    have := Nat.pow_le_pow_left (by omega : 81 ≤ p.minFac) 2
    omega
  · rw [if_neg hsmall, beq_iff_eq, wheel_eq] at hg
    have hlt := (Nat.coprime_factorial_iff (by omega : p ≠ 1)).mp
      (show p.Coprime (Nat.factorial 6400) from hg)
    have := Nat.pow_le_pow_left (by omega : 6401 ≤ p.minFac) 2
    omega

def Block (b len : ℕ) : Prop := ∀ n, b ≤ n → n < b + len → check n = true

theorem combine {b l m : ℕ} (h : Block b l) (g : Block (b+l) m) : Block b (l+m) := by
  intro n hlo hhi
  by_cases hl : n < b+l
  · exact h n hlo hl
  · exact g n (by omega) (by omega)

theorem readChunk {i b : ℕ} (hv : chunk i b = true) : Block b (2^i) := by
  induction i generalizing b with
  | zero =>
    intro n hn hlt
    rw [pow_zero] at hlt
    have : n = b := by omega
    subst n
    exact hv
  | succ i ih =>
    rw [chunk, Bool.and_eq_true] at hv
    rw [pow_succ, Nat.mul_two]
    exact combine (ih hv.1) (ih hv.2)

theorem phi_sound (h : Block 0 100001) : ∀ n, n < 100001 → phi n = Nat.totient n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have g := h n (Nat.zero_le n) hn
    simp only [check, Bool.and_eq_true] at g
    have ht := g.1
    by_cases hsmall : n ≤ 1
    · simp only [phiCheck, if_pos hsmall, beq_iff_eq] at ht
      rw [ht]
      interval_cases n <;> simp
    simp only [phiCheck, if_neg hsmall] at ht
    by_cases hd0 : divisor n = 0
    · rw [if_pos hd0, Bool.and_eq_true, beq_iff_eq] at ht
      exact ht.2.trans (Nat.totient_prime (test_prime n ht.1)).symm
    rw [if_neg hd0] at ht
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ht
    obtain ⟨⟨⟨⟨hd, _⟩, hp⟩, hm⟩, eq⟩ := ht
    have lt := Nat.div_lt_self (by omega : 0 < n) hd
    have prod := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm)
    have hp' := test_prime (divisor n) hp
    rw [eq, ih _ lt (by omega)]
    by_cases hdiv : divisor n ∣ n / divisor n
    · rw [if_pos (Nat.mod_eq_zero_of_dvd hdiv)]
      have mul := Nat.totient_mul_of_prime_of_dvd hp' hdiv
      rw [prod] at mul
      exact mul.symm
    · rw [if_neg (mt Nat.dvd_of_mod_eq_zero hdiv)]
      have mul := Nat.totient_mul_of_prime_of_not_dvd hp' hdiv
      rw [prod] at mul
      exact mul.symm

theorem sound (h : Block 0 100001) :
    ∀ n : ℕ, 5 < n → n ≤ 100000 → ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime := by
  intro n hn hmax
  have g := h n (Nat.zero_le n) (by omega)
  simp only [check, Bool.and_eq_true, if_neg (by omega : ¬n ≤ 5), decide_eq_true_eq] at g
  obtain ⟨_, ⟨hk, hs⟩, ht⟩ := g
  refine ⟨witness n, n - witness n ^ 2, hk, by omega, by omega, ?_⟩
  rw [phi_sound h _ (by omega), phi_sound h _ (by omega)] at ht
  exact test_prime _ ht

end Sun
