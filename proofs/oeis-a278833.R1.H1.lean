import OMAReductions.R_oeis_a278833_R1

/-!
M. F. Hasler recorded the indices of strict record highs of the decimal digit
sum of the nth Fibonacci number minus n in OEIS A278833. This verifies the
published finite data through index 2619. Perturbedmuffin also checked this
prefix in the parent discussion. Source: https://oeis.org/A278833
-/

namespace FibonacciDigitRecords

open OMA.S_oeis_a278833

private def threeDigits (r : ℕ) : ℕ := r % 10 + (r / 10) % 10 + r / 100

private theorem sum_step (n : ℕ) :
    (Nat.digits 10 n).sum = n % 10 + (Nat.digits 10 (n / 10)).sum := by
  by_cases h : n = 0
  · simp [h]
  · rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) h, List.sum_cons]

private theorem sum_three (n : ℕ) :
    (Nat.digits 10 n).sum = threeDigits (n % 1000) + (Nat.digits 10 (n / 1000)).sum := by
  have h₀ := sum_step n
  have h₁ := sum_step (n / 10)
  have h₂ := sum_step (n / 100)
  norm_num [Nat.div_div_eq_div_mul] at h₁ h₂
  unfold threeDigits
  omega

/-- Peel six decimal digits per step to keep kernel memory bounded. -/
private def digitSum : ℕ → ℕ → ℕ
  | 0, n => (Nat.digits 10 n).sum
  | k+1, n =>
    if n = 0 then 0 else
      let r := n % 1000000
      threeDigits (r % 1000) + threeDigits (r / 1000) + digitSum k (n / 1000000)

private theorem digitSum_correct (k n : ℕ) : digitSum k n = (Nat.digits 10 n).sum := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    by_cases hn : n = 0
    · simp [digitSum, hn]
    · rw [digitSum, if_neg hn, ih]
      have h₀ := sum_three n
      have h₁ := sum_three (n / 1000)
      norm_num only [Nat.div_div_eq_div_mul, Nat.reduceMul] at h₁
      have hlow : n % 1000000 % 1000 = n % 1000 := by omega
      have hhigh : n % 1000000 / 1000 = n / 1000 % 1000 := by omega
      dsimp only
      rw [hlow, hhigh, h₀, h₁, Nat.add_assoc]

private def indices : List ℕ :=
  [0, 6, 11, 16, 58, 178, 195, 273, 695, 862, 989, 2477, 2619]

/-- Scan consecutive Fibonacci pairs, retaining the largest score seen so far. -/
private def scan : ℕ → ℕ → ℕ → ℕ → ℤ → Bool
  | 0, _, _, _, _ => true
  | steps + 1, n, a, b, peak =>
    let z : ℤ := (digitSum 100 a : ℤ) - n
    decide ((peak < z) ↔ n ∈ indices) && scan steps (n+1) b (a+b) (max peak z)

set_option maxRecDepth 16000 in
private theorem scan_ok : scan 2619 1 1 1 0 = true := by decide +kernel

private theorem scan_sound (steps n a b : ℕ) (peak : ℤ)
    (ha : a = Nat.fib n) (hb : b = Nat.fib (n+1))
    (hupper : ∀ m < n, v m ≤ peak) (hseen : ∃ m < n, v m = peak)
    (ok : scan steps n a b peak = true) :
    ∀ i, n ≤ i → i < n+steps → ((∀ m < i, v m < v i) ↔ i ∈ indices) := by
  induction steps generalizing n a b peak with
  | zero => omega
  | succ steps ih =>
    subst a
    subst b
    have hstep : (peak < v n ↔ n ∈ indices) ∧
        scan steps (n+1) (Nat.fib (n+1)) (Nat.fib n + Nat.fib (n+1)) (max peak (v n)) = true := by
      simpa only [scan, digitSum_correct, v, Bool.and_eq_true, decide_eq_true_eq] using ok
    intro i hlo hhi
    by_cases eq : i = n
    · subst i
      refine Iff.trans ?_ hstep.1
      constructor
      · intro h
        obtain ⟨m, hm, he⟩ := hseen
        exact he ▸ h m hm
      · exact fun h m hm => lt_of_le_of_lt (hupper m hm) h
    · refine ih (n+1) (Nat.fib (n+1)) (Nat.fib n + Nat.fib (n+1)) (max peak (v n))
          rfl Nat.fib_add_two.symm ?_ ?_ hstep.2 i (by omega) (by omega)
      · intro m hm
        by_cases hmn : m = n
        · exact hmn ▸ le_max_right _ _
        · exact (hupper m (by omega)).trans (le_max_left _ _)
      · by_cases h : peak ≤ v n
        · exact ⟨n, by omega, (max_eq_right h).symm⟩
        · obtain ⟨m, hm, he⟩ := hseen
          exact ⟨m, by omega, he.trans (max_eq_left (le_of_not_ge h)).symm⟩

end FibonacciDigitRecords

open OMA.S_oeis_a278833 FibonacciDigitRecords in
theorem OMA.solution : OMA.R_oeis_a278833_R1.H1 := by
  intro n hn
  by_cases hz : n = 0
  · subst n
    simp
  have hzero : v 0 = 0 := by simp [v]
  have h := scan_sound 2619 1 1 1 0 rfl rfl (by
      intro m hm
      have : m = 0 := by omega
      simp [this, hzero]) ⟨0, by decide, hzero⟩ scan_ok n (by omega) (by omega)
  simpa only [indices, List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff,
    Set.mem_singleton_iff] using h
