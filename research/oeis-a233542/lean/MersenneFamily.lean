import OMAStatements.S_oeis_a233542

/-!
# Explicit families for [A233542](https://oeis.org/A233542)

A Mersenne prime supplies many exact witnesses. The final example uses
Mathlib's Lucas–Lehmer criterion, so the primality input is kernel checked.
-/

namespace Sun

/-- Split the exponent of a Mersenne prime between two totients. -/
theorem mersenne_family {e j s a d : ℕ} (hj : 0 < j) (hs : 0 < s) (hd : 0 < d)
    (hc : Nat.Coprime 2 d) (ha : d.totient = 2 ^ a)
    (he : 2 * j + s + a = e + 2) (hp : (mersenne e).Prime) :
    ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ 2 ^ (2 * j) + 2 ^ s * d = k ^ 2 + m ∧
      (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime := by
  refine ⟨2 ^ j, 2 ^ s * d, by positivity, by positivity, ?_, ?_⟩
  · rw [← pow_mul, Nat.mul_comm j 2]
  · have hpow : j * 2 - 1 + (s - 1 + a) = e := by omega
    rw [← pow_mul, Nat.totient_mul (hc.pow_left s),
      Nat.totient_prime_pow Nat.prime_two hs,
      Nat.totient_prime_pow Nat.prime_two (by omega : 0 < j * 2),
      show (2 : ℕ) - 1 = 1 by decide, mul_one, mul_one, ha, ← pow_add, ← pow_add, hpow]
    exact hp

/-- A common sum and product determine an unordered pair. -/
private theorem pair_eq {x y u v : ℕ} (hs : x + y = u + v) (hp : x * y = u * v) :
    x = u ∨ x = v := by
  have hsum : (x : ℤ) + y = u + v := by exact_mod_cast hs
  have hprod : (x : ℤ) * y = u * v := by exact_mod_cast hp
  have hf : ((x : ℤ) - u) * (x - v) = 0 := by
    linear_combination (x : ℤ) * hsum - hprod
  rcases mul_eq_zero.mp hf with h | h
  · left
    exact_mod_cast sub_eq_zero.mp h
  · right
    exact_mod_cast sub_eq_zero.mp h

/-- For an odd Mersenne exponent, assigning each possible even positive
exponent to the square gives distinct inputs. -/
theorem mersenne_many (e : ℕ) (he : Odd e) (hp : (mersenne e).Prime) :
    ∃ inputs : Finset ℕ, inputs.card = (e + 1) / 2 ∧
      ∀ n ∈ inputs, 2 ^ (e / 2) < n ∧
        ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n = k ^ 2 + m ∧
          (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime := by
  let f (j : ℕ) := 2 ^ (2 * j) + 2 ^ (e + 2 - 2 * j)
  let js := Finset.Icc 1 ((e + 1) / 2)
  have inj : Set.InjOn f (↑js : Set ℕ) := by
    intro i hi j hj h
    obtain ⟨_, hi'⟩ := Finset.mem_Icc.mp hi
    obtain ⟨_, hj'⟩ := Finset.mem_Icc.mp hj
    have p (b : ℕ) (hb : b ≤ (e + 1) / 2) :
        (2 : ℕ) ^ (2 * b) * 2 ^ (e + 2 - 2 * b) = 2 ^ (e + 2) := by
      rw [← pow_add, show 2 * b + (e + 2 - 2 * b) = e + 2 by omega]
    rcases pair_eq h ((p i hi').trans (p j hj').symm) with h' | h'
    · have hx := Nat.pow_right_injective (by decide : 2 ≤ (2 : ℕ)) h'
      omega
    · have hx := Nat.pow_right_injective (by decide : 2 ≤ (2 : ℕ)) h'
      obtain ⟨r, hr⟩ := he
      omega
  refine ⟨js.image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn inj, Nat.card_Icc]
    omega
  intro n hn
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
  obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
  constructor
  · unfold f
    have hpos : 0 < (2 : ℕ) := by decide
    by_cases ht : e / 2 ≤ 2 * j
    · exact lt_of_le_of_lt (Nat.pow_le_pow_right hpos ht) (Nat.lt_add_of_pos_right (by positivity))
    · exact lt_of_le_of_lt (Nat.pow_le_pow_right hpos (by omega : e / 2 ≤ e + 2 - 2 * j))
        (Nat.lt_add_of_pos_left (by positivity))
  · simpa only [f, mul_one] using
      (mersenne_family (j := j) (s := e + 2 - 2 * j) (d := 1) (a := 0)
        hj1 (by omega) (by decide) (Nat.coprime_one_right 2) (by simp) (by omega) hp)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
/-- A concrete family of 2212 inputs above 2^2211. -/
theorem large_inputs :
    ∃ inputs : Finset ℕ, inputs.card = 2212 ∧
      ∀ n ∈ inputs, 2 ^ 2211 < n ∧
        ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n = k ^ 2 + m ∧
          (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime := by
  exact mersenne_many 4423 ⟨2211, rfl⟩
    (lucas_lehmer_sufficiency 4423 (by decide) (by norm_num))

end Sun

#print axioms Sun.mersenne_family
#print axioms Sun.mersenne_many
#print axioms Sun.large_inputs
