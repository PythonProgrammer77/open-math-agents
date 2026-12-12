import Mathlib

/-!
# Multiplicative independence for the Fibonacci logarithm estimate

For every nonzero rational `q`, no nontrivial integer powers of the golden
ratio, `10` and `sqrt 5 * q` multiply to `1`. Squaring a proposed relation
isolates a rational power of the golden ratio. The 2-adic and 5-adic
valuations of the remaining relation then give incompatible parities.

Contributed by @PythonProgrammer77 with OpenAI Codex for OEIS A273003.
Released under Apache 2.0.
-/

namespace FibonacciIndependence

open Real

private theorem rational_relation (q : ℚ) (hq : q ≠ 0) (b c : ℤ)
    (rel : (10 : ℚ)^(2*b) * (5*q^2)^c = 1) : b = 0 ∧ c = 0 := by
  have atPrime (p : ℕ) [Fact p.Prime] :
      2*b*padicValRat p 10 + c*(padicValRat p 5 + 2*padicValRat p q) = 0 := by
    have h := congrArg (padicValRat p) rel
    rwa [padicValRat.mul (zpow_ne_zero _ (by norm_num))
      (zpow_ne_zero _ (mul_ne_zero (by norm_num) (pow_ne_zero _ hq))),
      padicValRat.zpow, padicValRat.zpow, padicValRat.mul (by norm_num) (pow_ne_zero _ hq),
      padicValRat.pow, padicValRat.one, Nat.cast_ofNat] at h
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h2 := atPrime 2
  have h5 := atPrime 5
  have v25 : padicValRat 2 5 = 0 := by decide +kernel
  have v55 : padicValRat 5 5 = 1 := by decide +kernel
  have v210 : padicValRat 2 10 = 1 := by decide +kernel
  have v510 : padicValRat 5 10 = 1 := by decide +kernel
  rw [v25,v210] at h2
  rw [v55,v510] at h5
  have parity : c * (2 * padicValRat 2 q - (1 + 2 * padicValRat 5 q)) = 0 := by
    linear_combination h2 - h5
  have hc : c = 0 := (mul_eq_zero.mp parity).resolve_right (by omega)
  exact ⟨by simpa [hc] using h2, hc⟩

private theorem phi_power_irrational (a : ℤ) (ha : a ≠ 0) : Irrational (goldenRatio^a) := by
  have posCase (n : ℕ) : Irrational (goldenRatio^(n+1)) := by
    rw [← goldenRatio_mul_fib_succ_add_fib]
    exact (goldenRatio_irrational.mul_natCast (Nat.fib_pos.mpr (Nat.succ_pos n)).ne').add_natCast _
  cases a with
  | ofNat n =>
    cases n with
    | zero => contradiction
    | succ n =>
      change Irrational (goldenRatio ^ ((n+1 : ℕ) : ℤ))
      rw [zpow_natCast]
      exact posCase n
  | negSucc n => simpa [zpow_negSucc] using (posCase n).inv

/-- The three positive bases needed for the Fibonacci digit estimate have no
nontrivial multiplicative relation. The rational can vary with the prefix. -/
theorem multiplicatively_independent (q : ℚ) (hq : q ≠ 0) (a b c : ℤ)
    (rel : goldenRatio^a * (10 : ℝ)^b * (sqrt 5 * (q : ℝ))^c = 1) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  let rest : ℚ := (10 : ℚ)^(2*b) * (5*q^2)^c
  have double (x : ℝ) (n : ℤ) : x^(2*n) = (x^n)^2 := by
    rw [mul_comm (2 : ℤ),zpow_mul]; norm_num
  have interchange (x : ℝ) (n : ℤ) : (x^n)^2 = (x^2)^n := by
    rw [← double, zpow_mul]; norm_num
  have hs : (sqrt 5 * (q : ℝ))^2 = 5*(q : ℝ)^2 := by
    rw [mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have squared : goldenRatio^(2*a) * (rest : ℝ) = 1 := by
    have h := congrArg (fun x : ℝ => x^2) rel
    simp only [mul_pow, one_pow] at h
    change goldenRatio^(2*a) * (((10 : ℚ)^(2*b) * (5*q^2)^c : ℚ) : ℝ) = 1
    push_cast
    rw [double goldenRatio, double 10, ← hs, ← interchange, ← mul_assoc]
    exact h
  have ha : a = 0 := by
    by_contra h
    apply phi_power_irrational (2*a) (mul_ne_zero (by norm_num) h)
    refine ⟨rest⁻¹, ?_⟩
    rw [Rat.cast_inv]
    exact (eq_inv_of_mul_eq_one_left squared).symm
  have hr : rest = 1 := by
    exact_mod_cast (by simpa [ha] using squared : (rest : ℝ) = 1)
  exact ⟨ha, rational_relation q hq b c hr⟩

#print axioms multiplicatively_independent

end FibonacciIndependence
