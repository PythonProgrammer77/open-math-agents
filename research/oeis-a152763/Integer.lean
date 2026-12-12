import Bridge
import Mathlib.Analysis.Complex.ExponentialBounds
namespace CatalanGap
open OMA.S_oeis_a152763

/-- An integer test for possible exceptional primes in an actual counterexample.
All three integers can be compared exactly. -/
theorem integer_sparse {k : ℕ} (hk : 3 ≤ k) (fail : ¬ a (2^k-1) < a (2^k-2)) :
    let M : ℕ := 2^(k+1)-3
    let d := catalan (2^k-2) / 2^(k-1)
    ∃ p ∈ M.primeFactors, p^(69*(Nat.log 2 k)*(d.factorization p+1)) ≤ M^100 := by
  let M : ℕ := 2^(k+1)-3
  let d := catalan (2^k-2) / 2^(k-1)
  let h := Nat.log 2 k
  change ∃ p ∈ M.primeFactors, p^(69*h*(d.factorization p+1)) ≤ M^100
  obtain ⟨p,hp,b⟩ := small_carry_of_failure hk fail
  change p ∈ M.primeFactors at hp
  change Real.log k * (((d.factorization p : ℝ)+1)*Real.log p) ≤ Real.log M at b
  have pr := Nat.prime_of_mem_primeFactors hp
  have kp : 0 < (2 : ℝ)^h := by positivity
  have kle : (2 : ℝ)^h ≤ k := by exact_mod_cast (Nat.pow_log_le_self 2 (by omega : k≠0))
  have l := Real.log_le_log kp kle
  rw [Real.log_pow] at l
  have l2 : (69:ℝ)/100 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have lh := (mul_le_mul_of_nonneg_left l2 (Nat.cast_nonneg h)).trans l
  have w : 0 ≤ ((d.factorization p : ℝ)+1)*Real.log p := by
    apply mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast pr.one_le))
  have bd := (mul_le_mul_of_nonneg_right lh w).trans b
  have pw : (2:ℕ)^4 ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have mpos : 0 < M := by dsimp [M]; omega
  have ppos : 0 < (p : ℝ) := Nat.cast_pos.mpr pr.pos
  have mpos' : 0 < (M : ℝ) := Nat.cast_pos.mpr mpos
  refine ⟨p,hp,?_⟩
  suffices z : (p:ℝ)^(69*h*(d.factorization p+1)) ≤ (M:ℝ)^100 by exact_mod_cast z
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_pow,Real.log_pow]
  push_cast
  nlinarith only [bd]
#print axioms integer_sparse
end CatalanGap
