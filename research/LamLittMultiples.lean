import FormalConjectures.LittProblems.«1»

/-!
# Factorial divisibility between multiples of a prime

Credit: @PythonProgrammer77, Codex (GPT-6).
For the integer binomial convolution attached to a normalized
quadratic system, check the p-part of n! only at multiples of p.
At all other indices n+1 the p-part is unchanged from n and
follows from the factorial identity for binomial coefficients.
-/

namespace PrimeWindows

lemma term_dvd {p : ℕ} {n k l : ℕ} (h : k + l = n)
    (c d : ℤ) (hc : (p : ℤ)^(k.factorial.factorization p) ∣ c)
    (hd : (p : ℤ)^(l.factorial.factorization p) ∣ d) :
    (p : ℤ)^(n.factorial.factorization p) ∣ (n.choose l : ℤ) * c * d := by
  subst n
  have hb := Nat.add_choose_mul_factorial_mul_factorial k l
  have hn := Nat.choose_pos (show l ≤ k+l by omega)
  have ht : (p:ℤ)^((k+l).choose l |>.factorization p) ∣ ((k+l).choose l : ℤ) := by
    rw [← Nat.cast_pow, Int.natCast_dvd_natCast]
    exact Nat.ordProj_dvd _ _
  rw [← hb,Nat.factorization_mul (Nat.mul_pos hn (Nat.factorial_pos _)).ne'
    (Nat.factorial_ne_zero _),Nat.factorization_mul hn.ne' (Nat.factorial_ne_zero _),
    Finsupp.add_apply,Finsupp.add_apply,pow_add,pow_add]
  exact mul_dvd_mul (mul_dvd_mul ht hc) hd

theorem propagate :
  ∀ (ι : Type) [Fintype ι] (A : ι → ι → ℤ) (a : ι → ℕ → ℤ),
    (∀ i, a i 0 = 1) →
    (∀ i n, a i (n+1) = ∑ t ∈ Finset.HasAntidiagonal.antidiagonal n,
      (n.choose t.2 : ℤ) * a i t.1 * ∑ j, A i j * a j t.2) →
    ∀ p : ℕ, p.Prime →
    (∀ i (m : ℕ), (p : ℤ)^((p*m).factorial.factorization p) ∣ a i (p*m)) →
    ∀ i (n : ℕ), (p : ℤ)^(n.factorial.factorization p) ∣ a i n := by
  intro ι _ A a _ hr p _ hm i n
  induction n using Nat.strong_induction_on generalizing i with
  | h n ih =>
    by_cases hd : p ∣ n
    · obtain ⟨m,rfl⟩ := hd
      exact hm i m
    obtain _|n := n
    · exact (hd (dvd_zero _)).elim
    rw [hr,Nat.factorial_succ,Nat.factorization_mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _),
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hd,zero_add]
    refine Finset.dvd_sum fun t ht => ?_
    have he : t.1+t.2 = n := by simpa using ht
    exact term_dvd he _ _ (ih _ (by omega) i)
      (Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (ih _ (by omega) j) _)

end PrimeWindows
