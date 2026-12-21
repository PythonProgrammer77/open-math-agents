import OMAStatements.S_oeis_a233542

/-!
# Avoiding every fixed set of prime divisors in [A233542](https://oeis.org/A233542)

Multiples of the primorial of z supply many candidate indices with no prime
factor up to z in the corresponding value. This bounds the total number of
prime factors counted with multiplicity. A composite value may still qualify.
-/

namespace Sun

/-- The integer tested for primality when n = k² + m. -/
def sieveValue (k m : ℕ) : ℕ := (k ^ 2).totient * m.totient - 1

theorem totient_square (k : ℕ) : (k ^ 2).totient = k * k.totient := by
  obtain rfl | hk := Nat.eq_zero_or_pos k
  · simp
  have h := Nat.totient_gcd_mul_totient_mul k k
  rw [Nat.gcd_self, mul_assoc] at h
  rw [sq, mul_comm k k.totient]
  exact Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr hk) h

theorem dvd_totient_square (k : ℕ) : k ∣ (k ^ 2).totient := by
  rw [totient_square]
  exact dvd_mul_right _ _

/-- The candidate is automatically coprime to its index. -/
theorem index_coprime {k m : ℕ} (hk : 0 < k) (hm : 0 < m) :
    Nat.Coprime k (sieveValue k m) := by
  have hpos : 0 < (k ^ 2).totient * m.totient :=
    Nat.mul_pos (Nat.totient_pos.mpr (pow_pos hk _)) (Nat.totient_pos.mpr hm)
  have hd := dvd_mul_of_dvd_left (dvd_totient_square k) m.totient
  exact Nat.Coprime.of_dvd_left hd ((Nat.coprime_self_sub_right hpos).mpr
    (Nat.coprime_one_right _))

/-- Every positive multiple of M whose square is below n avoids all primes dividing M. -/
theorem fixed_modulus {n t M : ℕ} (hM : 0 < M) (ht : 0 < t) (hn : (t * M) ^ 2 < n) :
    ∃ m : ℕ, 0 < m ∧ n = (t * M) ^ 2 + m ∧ Nat.Coprime M (sieveValue (t * M) m) := by
  refine ⟨n - (t * M) ^ 2, Nat.sub_pos_of_lt hn, (Nat.add_sub_of_le hn.le).symm, ?_⟩
  exact (index_coprime (Nat.mul_pos ht hM) (Nat.sub_pos_of_lt hn)).of_dvd_left
    (dvd_mul_left _ _)

theorem value_gt_one {k m : ℕ} (hk : 3 ≤ k) (hm : 0 < m) : 1 < sieveValue k m := by
  have hp : 0 < k.totient * m.totient :=
    Nat.mul_pos (Nat.totient_pos.mpr (by omega)) (Nat.totient_pos.mpr hm)
  have : k ≤ k * (k.totient * m.totient) := Nat.le_mul_of_pos_right _ hp
  rw [sieveValue, totient_square, mul_assoc]
  omega

/-- Using the primorial eliminates all primes up to z simultaneously. -/
theorem avoid_small_primes {z k m : ℕ} (hd : primorial z ∣ k)
    (hk : 3 ≤ k) (hm : 0 < m) : z < (sieveValue k m).minFac := by
  have hp := Nat.minFac_prime (value_gt_one hk hm).ne'
  by_contra! h
  have hd' := (hp.dvd_primorial_iff.mpr h).trans hd
  exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hd' (Nat.minFac_dvd _)
    (index_coprime (by omega) hm)

private theorem pow_le_prod {b : ℕ} (l : List ℕ) (hl : ∀ p ∈ l, b ≤ p) :
    b ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.length_cons, pow_succ', List.prod_cons]
    exact Nat.mul_le_mul (hl p (by simp)) (ih fun q hq => hl q (by simp [hq]))

/-- The exponent counts prime factors with multiplicity. -/
theorem factor_bounds {z k m n : ℕ} (hd : primorial z ∣ k)
    (hk : 3 ≤ k) (hm : 0 < m) (hn : n = k ^ 2 + m) :
    (z + 1) ^ (sieveValue k m).primeFactorsList.length ≤ sieveValue k m ∧
      4 * (sieveValue k m + 1) ≤ n ^ 2 := by
  constructor
  · have hrough := avoid_small_primes hd hk hm
    have hpos : 0 < sieveValue k m := by have := value_gt_one hk hm; omega
    refine (pow_le_prod _ ?_).trans_eq (Nat.prod_primeFactorsList hpos.ne')
    intro p hp
    exact Nat.le_trans hrough (Nat.minFac_le_of_dvd
      (Nat.prime_of_mem_primeFactorsList hp).two_le (Nat.dvd_of_mem_primeFactorsList hp))
  · have hpos : 0 < (k ^ 2).totient * m.totient :=
      Nat.mul_pos (Nat.totient_pos.mpr (by positivity)) (Nat.totient_pos.mpr hm)
    rw [sieveValue, Nat.sub_add_cancel hpos, hn]
    refine (Nat.mul_le_mul_left 4 (Nat.mul_le_mul (Nat.totient_le _) (Nat.totient_le _))).trans ?_
    rw [← mul_assoc]
    exact four_mul_le_sq_add _ _

/-- Count indices, allowing different indices to produce the same value. -/
theorem rough_count {n T z : ℕ} (hz : 3 ≤ z) (hT : (T * primorial z) ^ 2 < n) :
    T ≤ ((Finset.Icc 1 (Nat.sqrt (n - 1))).filter fun k =>
       1 < sieveValue k (n - k ^ 2) ∧ z < (sieveValue k (n - k ^ 2)).minFac).card := by
  let f := fun t : ℕ => t * primorial z
  have inj : Function.Injective f := fun _ _ h => Nat.eq_of_mul_eq_mul_right (primorial_pos _) h
  have hcard : ((Finset.Icc 1 T).image f).card = T := by
    rw [Finset.card_image_of_injective _ inj, Nat.card_Icc]
    omega
  apply hcard.ge.trans
  apply Finset.card_le_card
  intro k hk
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨ht1, htT⟩ := Finset.mem_Icc.mp ht
  have hk3 : 3 ≤ f t := hz.trans (le_primorial_self.trans (Nat.le_mul_of_pos_left _ ht1))
  have hkn : (f t) ^ 2 < n :=
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ htT) 2).trans_lt hT
  have hm := Nat.sub_pos_of_lt hkn
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, Nat.le_sqrt.mpr (by rw [← sq]; omega)⟩,
    value_gt_one hk3 hm, avoid_small_primes (dvd_mul_left _ _) hk3 hm⟩

/-- An explicit sufficient threshold follows from the elementary primorial bound. -/
theorem rough_count_explicit {n T z : ℕ} (hz : 3 ≤ z) (hT : (T * 4 ^ z) ^ 2 < n) :
    T ≤ ((Finset.Icc 1 (Nat.sqrt (n - 1))).filter fun k =>
       1 < sieveValue k (n - k ^ 2) ∧ z < (sieveValue k (n - k ^ 2)).minFac).card :=
  rough_count hz ((Nat.pow_le_pow_left
    (Nat.mul_le_mul_left T (primorial_le_four_pow z)) 2).trans_lt hT)

end Sun

#print axioms Sun.fixed_modulus
#print axioms Sun.factor_bounds
#print axioms Sun.rough_count_explicit
