import OMAStatements.S_oeis_a233542

/-!
# Shifted totients forced by the conjecture for [A233542](https://oeis.org/A233542)

For prime inputs the two summands are necessarily coprime. Multiplicativity
then gives a prime one less than a single totient. A size estimate on the
totient forces these primes to be unbounded.
-/

namespace Sun

/-- Retaining the factor gcd(2,x) makes this bound multiplicative on coprime inputs. -/
theorem totient_gcd_bound (x : ℕ) :
    x ≤ Nat.gcd 2 x * x.totient ^ 2 := by
  induction x using Nat.recOnPrimeCoprime with
  | zero => exact Nat.zero_le _
  | prime_pow p r hp =>
    cases r with
    | zero => simp
    | succ r =>
      have hsmall : p ≤ Nat.gcd 2 (p ^ (r + 1)) * (p - 1) ^ 2 := by
        by_cases h : p = 2
        · subst p
          rw [Nat.gcd_eq_left (dvd_pow_self 2 (Nat.succ_ne_zero r))]
          decide
        have hg : 0 < Nat.gcd 2 (p ^ (r + 1)) := Nat.gcd_pos_of_pos_left _ (by decide)
        have hp3 : 3 ≤ p := by have := hp.two_le; omega
        have he : p = (p - 1) + 1 := by omega
        have h2 : 2 ≤ p - 1 := by omega
        exact le_trans (by nlinarith : p ≤ (p - 1) ^ 2) (Nat.le_mul_of_pos_left _ hg)
      have hpow : p ^ r ≤ (p ^ r) ^ 2 := by
        have hpos := pow_pos hp.pos r
        nlinarith
      rw [Nat.totient_prime_pow_succ hp]
      calc
        p ^ (r + 1) = p ^ r * p := pow_succ _ _
        _ ≤ (p ^ r) ^ 2 * (Nat.gcd 2 (p ^ (r + 1)) * (p - 1) ^ 2) :=
          Nat.mul_le_mul hpow hsmall
        _ = _ := by ring
  | coprime a b _ _ hab ha hb =>
    rw [hab.gcd_mul, Nat.totient_mul hab]
    exact (Nat.mul_le_mul ha hb).trans_eq (by ring)

/-- A prime input n forces a prime q with q+1 a totient and
n−1 ≤ 2(q+1)², 4(q+1) ≤ n². -/
theorem shifted_prime_bounds (sun : type_of% @OMA.S_oeis_a233542.main) {n : ℕ}
    (hn : n.Prime) (h5 : 5 < n) :
    ∃ q : ℕ, q.Prime ∧ (∃ x : ℕ, x.totient = q + 1) ∧
      n - 1 ≤ 2 * (q + 1) ^ 2 ∧ 4 * (q + 1) ≤ n ^ 2 := by
  obtain ⟨k, m, hk, hm, he, hp⟩ := sun n h5
  have hk2 : 0 < k ^ 2 := pow_pos hk 2
  have hcop : (k ^ 2).Coprime m := by
    have h := Nat.coprime_of_lt_prime hm.ne' (by omega : m < n) hn
    rwa [he, Nat.coprime_add_self_left] at h
  let x := k ^ 2 * m
  have hpos : 0 < x := Nat.mul_pos hk2 hm
  have ht : 0 < x.totient := Nat.totient_pos.mpr hpos
  rw [← Nat.totient_mul hcop] at hp
  refine ⟨x.totient - 1, hp, ⟨x, by omega⟩, ?_⟩
  rw [Nat.sub_add_cancel ht]
  have hlow : n - 1 ≤ x := by
    obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k ^ 2 from hk2)
    obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (show 1 ≤ m from hm)
    unfold x
    rw [he, ha, hb, Nat.sub_le_iff_le_add]
    nlinarith
  have hupp : 4 * x ≤ n ^ 2 := by
    unfold x
    rw [he, ← mul_assoc]
    exact four_mul_le_sq_add _ _
  constructor
  · exact hlow.trans ((totient_gcd_bound x).trans
      (Nat.mul_le_mul_right _ (Nat.gcd_le_left x (by decide))))
  · exact (Nat.mul_le_mul_left 4 (Nat.totient_le x)).trans hupp

/-- Infinitely many primes would be one less than an Euler totient. -/
theorem infinitely_many_shifted_primes (sun : type_of% @OMA.S_oeis_a233542.main) :
    {q : ℕ | q.Prime ∧ ∃ x : ℕ, x.totient = q + 1}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨n, hsize, hn⟩ := Nat.exists_infinite_primes (2 * (N + 1) ^ 2 + 6)
  obtain ⟨q, hq, hx, hlow, _⟩ := shifted_prime_bounds sun hn (by omega)
  refine ⟨q, ⟨hq, hx⟩, ?_⟩
  by_contra! h
  have : (q + 1) ^ 2 ≤ (N + 1) ^ 2 := Nat.pow_le_pow_left (Nat.succ_le_succ h) 2
  omega

end Sun

#print axioms Sun.shifted_prime_bounds
#print axioms Sun.infinitely_many_shifted_primes
