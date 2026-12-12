import Entropy
namespace CatalanGap
open OMA.R_oeis_a152763_R1 OMA.S_oeis_a152763

theorem log_factor_sum {M : ℕ} (hm : M ≠ 0) :
    (∑ p ∈ M.primeFactors, (M.factorization p : ℝ) * Real.log p) = Real.log M := by
  have h : (M : ℝ) = ∏ p ∈ M.primeFactors, (p : ℝ) ^ M.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hm
  calc
    _ = Real.log (∏ p ∈ M.primeFactors, (p : ℝ) ^ M.factorization p) := by
      rw [Real.log_prod (fun p hp => pow_ne_zero _ (Nat.cast_ne_zero.mpr
        (Nat.prime_of_mem_primeFactors hp).ne_zero))]
      simp only [Real.log_pow]
    _ = _ := congrArg Real.log h.symm

/-- A counterexample to the official strict Catalan inequality must have a
prime factor with an unusually small Catalan valuation. -/
theorem small_carry_of_failure {k : ℕ} (hk : 3 ≤ k)
    (fail : ¬ a (2^k-1) < a (2^k-2)) :
    let M : ℕ := 2^(k+1)-3
    let d := catalan (2^k-2) / 2^(k-1)
    ∃ p ∈ M.primeFactors, Real.log k * (((d.factorization p : ℝ)+1)*Real.log p) ≤ Real.log M := by
  dsimp only
  let M : ℕ := 2^(k+1)-3
  have pk : 2^4 ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have m1 : 1 < M := by dsimp [M]; omega
  have hm : M ≠ 0 := by omega
  obtain ⟨d, od, e, f⟩ := normalized k hk
  have hd : d ≠ 0 := by rintro rfl; simp at od
  rw [e, Nat.mul_div_cancel_left _ (by positivity)]
  have hn : k * (∏ p ∈ M.primeFactors, (d.factorization p+1)) ≤
      ∏ p ∈ M.primeFactors, (M.factorization p+d.factorization p+1) := by
    by_contra! better
    apply fail
    unfold a
    rw [e,f,((Nat.coprime_two_left.mpr od).pow_left (k-1)).card_divisors_mul,
      ← ArithmeticFunction.sigma_zero_apply (2^(k-1)),
      ArithmeticFunction.sigma_zero_apply_prime_pow Nat.prime_two,Nat.sub_add_cancel (by omega)]
    exact compare_on_support M d k hm hd better
  have hr : (k : ℝ) * (∏ p ∈ M.primeFactors, ((d.factorization p : ℝ)+1)) ≤
      ∏ p ∈ M.primeFactors, ((M.factorization p : ℝ)+d.factorization p+1) := by exact_mod_cast hn
  have den : 0 < ∏ p ∈ M.primeFactors, ((d.factorization p : ℝ)+1) :=
    Finset.prod_pos fun _ _ => by positivity
  have ratio : (k : ℝ) ≤ ∏ p ∈ M.primeFactors,
      (1+(M.factorization p : ℝ)/((d.factorization p : ℝ)+1)) := by
    apply ((le_div_iff₀ den).mpr hr).trans_eq
    rw [←Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p _
    field_simp
    <;> ring
  obtain ⟨p,hp,hdiv⟩ := Nat.exists_prime_and_dvd m1.ne'
  have hne : M.primeFactors.Nonempty := ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hdiv,hm⟩⟩
  have hit := sparse_factor hne (fun q => (M.factorization q : ℝ))
    (fun q => (d.factorization q : ℝ)+1)
    (fun q hq => by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd hm (Nat.dvd_of_mem_primeFactors hq))
    (fun _ _ => by positivity) (by exact_mod_cast (show 1<k by omega)) ratio
  simpa only [log_factor_sum hm] using hit
#print axioms small_carry_of_failure
end CatalanGap
