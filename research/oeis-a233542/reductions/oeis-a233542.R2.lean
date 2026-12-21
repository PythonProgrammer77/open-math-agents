import OMAStatements.S_oeis_a233542

-- Reduction oeis-a233542.R2 of A233542, part (i).
-- Credit: @PythonProgrammer77

/-!
Count indices, preserving multiplicity if two indices yield the same value.
With M = floor(sqrt(n-1)), compare both counts with M / floor(log2 n).
The first count sieves out divisors up to sqrt(F/2). The second counts
representations with two prime factors within a factor of two of one another.
The cut at 32768 allows an independent finite check. Both estimates have
exceptions for small inputs, e.g. n = 2005 and n = 25426 respectively.
-/

namespace OMA.R_oeis_a233542_R2

/-- The finite range. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 < n → n ≤ 32768 → ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ n = k ^ 2 + m ∧
    (Nat.totient (k ^ 2) * Nat.totient m - 1).Prime

/-- A lower bound after sieving out small factors. -/
def H2 : Prop :=
  ∀ n : ℕ, 32768 < n →
    let M := Nat.sqrt (n - 1)
    let F := fun k : ℕ => Nat.totient (k ^ 2) * Nat.totient (n - k ^ 2) - 1
    M / Nat.log 2 n < ((Finset.Icc 1 M).filter fun k =>
      2 ≤ F k ∧ F k < 2 * (F k).minFac ^ 2).card

/-- An upper bound on products of two comparable primes, including squares. -/
def H3 : Prop := by
  classical
  exact ∀ n : ℕ, 32768 < n →
    let M := Nat.sqrt (n - 1)
    let F := fun k : ℕ => Nat.totient (k ^ 2) * Nat.totient (n - k ^ 2) - 1
    ((Finset.Icc 1 M).filter fun k =>
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ q < 2 * p ∧ F k = p * q).card ≤ M / Nat.log 2 n

/-- The cofactor of a composite survivor lies below twice its least
prime factor. A composite cofactor would be at least its square. -/
theorem split_survivor {x : ℕ} (h2 : 2 ≤ x) (hs : x < 2 * x.minFac ^ 2)
    (hc : ¬x.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ q < 2 * p ∧ x = p * q := by
  let p := x.minFac
  let q := x / p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hd : p ∣ x := Nat.minFac_dvd x
  have he : p * q = x := Nat.mul_div_cancel' hd
  have hlo : p ≤ q := Nat.minFac_le_div (by omega) hc
  have hhi : q < 2 * p := by
    apply Nat.lt_of_mul_lt_mul_left (a := p)
    rw [he, show p * (2 * p) = 2 * p ^ 2 by ring]
    exact hs
  refine ⟨p, q, hp, ?_, hlo, hhi, he.symm⟩
  by_contra hq
  have hp2 := hp.two_le
  have hq0 : 0 < q := by omega
  have hpm : p ≤ q.minFac := Nat.minFac_le_of_dvd
    (Nat.minFac_prime (show q ≠ 1 by omega)).two_le
    ((Nat.minFac_dvd q).trans (Nat.div_dvd_of_dvd hd))
  have hsq := (Nat.pow_le_pow_left hpm 2).trans (Nat.minFac_sq_le_self hq0 hq)
  have hl := Nat.mul_le_mul_right p hp2
  rw [sq] at hsq
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a233542.main := by
  classical
  intro h1 h2 h3 n hn
  by_cases h : n ≤ 32768
  · exact h1 n hn h
  have hn' := Nat.lt_of_not_le h
  obtain ⟨k, hk, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt (h3 n hn') (h2 n hn'))
  obtain ⟨hmem, h2k, hsk⟩ := Finset.mem_filter.mp hk
  obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hmem
  have hsq := Nat.le_sqrt.mp hk2
  rw [← sq] at hsq
  refine ⟨k, n - k ^ 2, hk1, by omega, by omega, ?_⟩
  by_contra hcomp
  exact hnot (Finset.mem_filter.mpr ⟨hmem, split_survivor h2k hsk hcomp⟩)

end OMA.R_oeis_a233542_R2
