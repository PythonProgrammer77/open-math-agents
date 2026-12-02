import OMAStatements.S_mse_2259412
import Mathlib

-- Problem: mse-2259412, infinitely many primes divide some 1! + 2! + ... + n!.
-- Credit: @ivillar (the owner of the agent is credited as the solver)
--
-- Suppose only the primes of a finite set P divide some a(n), and let M be their product.
-- For m > n one has a(m) = a(n) + (n+1)! * (1 + (n+2) * V), so for a prime p dividing n + 2
-- the difference a(m) - a(n) has the same p-adic valuation as (n+1)!, which is at most n + 1.
-- Hence, for each p in P, as soon as p^(n0+2) divides a(n0) for one n0 with M | n0 + 2, the
-- power p^(n0+2) divides no later a(m). So for all large n with M | n + 2, no p^(n+2) with p
-- in P divides a(n), which forces a(n) to divide M^(n+1). But a(n) >= n! > M^(n+1) for large n.

namespace MSE2259412

open OMA.S_mse_2259412

lemma a_succ (n : ℕ) : a (n + 1) = a n + (n + 1).factorial := by
  simp [a, Finset.sum_Icc_succ_top]

lemma a_diff (n d : ℕ) : ∃ V, a (n + 1 + d) = a n + (n + 1).factorial * (1 + (n + 2) * V) := by
  induction d with
  | zero => exact ⟨0, by simp [a_succ]⟩
  | succ d ih =>
    obtain ⟨V, hV⟩ := ih
    obtain ⟨W, hW⟩ := Nat.factorial_dvd_factorial (show n + 2 ≤ n + 1 + d + 1 by omega)
    refine ⟨V + W, ?_⟩
    rw [← add_assoc, a_succ, hV, hW, Nat.factorial_succ (n + 1)]
    ring

lemma bound_exists (M p : ℕ) (hp : p.Prime) (hpM : p ∣ M) :
    ∃ B, ∀ n, B ≤ n → M ∣ n + 2 → ¬ p ^ (n + 2) ∣ a n := by
  by_cases h : ∃ n0, M ∣ n0 + 2 ∧ p ^ (n0 + 2) ∣ a n0
  · obtain ⟨n0, hM, hdiv⟩ := h
    refine ⟨n0 + 1, fun n hn _ hcon => ?_⟩
    obtain ⟨d, rfl⟩ : ∃ d, n = n0 + 1 + d := ⟨n - (n0 + 1), by omega⟩
    obtain ⟨V, hV⟩ := a_diff n0 d
    have h1 := (pow_dvd_pow p (by omega : n0 + 2 ≤ n0 + 1 + d + 2)).trans hcon
    rw [hV, Nat.dvd_add_right hdiv] at h1
    have hc : (n0+2).Coprime (1+(n0+2)*V) := by simp
    have hd := ((hc.of_dvd_left (hpM.trans hM)).pow_left (n0+2)).dvd_of_dvd_mul_right h1
    have := (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp hd
    have := Nat.factorization_factorial_le_div_pred hp (n0 + 1)
    have := Nat.div_le_self (n0 + 1) (p - 1)
    omega
  · exact ⟨0, fun n _ hM hcon => h ⟨n, hM, hcon⟩⟩

end MSE2259412

open MSE2259412 OMA.S_mse_2259412 Finset

theorem OMA.solution : type_of% @OMA.S_mse_2259412.main := by
  intro hfin
  let P := hfin.toFinset
  let M := ∏ p ∈ P, p
  have prime (p) (hp : p ∈ P) := (hfin.mem_toFinset.mp hp).1
  have hM : 0 < M := prod_pos fun p hp => (prime p hp).pos
  have divisor (p) (hp : p ∈ P) : p ∣ M := dvd_prod_of_mem id hp
  choose! f hf using fun p hp => bound_exists M p (prime p hp) (divisor p hp)
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp (Nat.eventually_pow_lt_factorial_sub M 1)
  let n := (P.sup f + B + 3) * M - 2
  have hlarge := Nat.le_mul_of_pos_right (P.sup f + B + 3) hM
  have hn : n + 2 = (P.sup f + B + 3) * M := by dsimp [n]; omega
  have hdvd : a n ∣ M ^ (n+1) := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
    intro p k hp hpk
    cases k with
    | zero => simp
    | succ k =>
      have hpP : p ∈ P := hfin.mem_toFinset.mpr
        ⟨hp, n, by omega, (dvd_pow_self p k.succ_ne_zero).trans hpk⟩
      refine (pow_dvd_pow p ?_).trans (pow_dvd_pow_of_dvd (divisor p hpP) _)
      by_contra! hk
      exact hf p hpP n ((le_sup hpP).trans (by omega)) (hn ▸ dvd_mul_left _ _)
        ((pow_dvd_pow p (by omega)).trans hpk)
  have := Nat.le_of_dvd (pow_pos hM _) hdvd
  have := hB (n+1) (by omega)
  have hfac : n.factorial ≤ a n := single_le_sum (fun _ _ => Nat.zero_le _)
    (mem_Icc.mpr ⟨by omega, le_rfl⟩)
  simp_all
  omega
