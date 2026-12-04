import OMAReductions.R_Erdos312_erdos_312_R1_H1_R1

-- Reduction Erdos312.erdos_312.R1.H1.R1.H1.R1 of step Erdos312.erdos_312.R1.H1.R1.H1
-- Credit: @PythonProgrammer77

/-! In the sparse repeated-prime subproblem it suffices to consider primes
whose multiplicities all exceed a fixed multiple of their logarithms.
For the complementary multiset the weighted Chebyshev bound leaves enough
mass on large denominators to apply the parent reduction's greedy lemma. -/

namespace OMA.R_Erdos312_erdos_312_R1_H1_R1_H1_R1

open OMA.R_Erdos312_erdos_312_R1_H1_R1

def H1 : Prop :=
  ∀ L : ℝ, 1 ≤ L → ∀ K : ℝ, 1 < K → ∀ A : Multiset ℕ,
    (∀ p ∈ A, p.Prime) → (∀ p ∈ A, (A.count p : ℝ) ≤ L * Real.log p) →
    K < (A.map (fun n : ℕ => (n : ℝ)⁻¹)).sum →
    ∃ S ≤ A, 1 - Real.exp (-(1 / (16 * L) * K)) < (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ∧
      (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ 1

def H2 : Prop :=
  ∃ L : ℝ, 1 ≤ L ∧ ∃ c : ℝ, 0 < c ∧ ∀ K : ℝ, 1 < K → ∀ A : Multiset ℕ,
    (∀ p ∈ A, p.Prime) →
    (∀ n ∈ A, ∀ p : ℕ, p.Prime → p ∣ n → A.count n < p) →
    (∀ p ∈ A, 2 ≤ A.count p ∧ (A.count p)^2 ≤ p ∧ L * Real.log p < (A.count p : ℝ)) →
    K < (A.map (fun n : ℕ => (n : ℝ)⁻¹)).sum →
    ∃ S ≤ A, 1 - Real.exp (-(c*K)) < (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ∧
      (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ 1

theorem main : H1 → H2 → OMA.R_Erdos312_erdos_312_R1_H1_R1.H1 := by
  classical
  intro low high
  obtain ⟨L,hL,d,hd,heavy⟩ := high
  let e := 1 / (16 * L)
  have Lpos : 0 < L := by linarith
  have he : 0 < e := by dsimp [e]; positivity
  have light := low L hL
  let c : ℝ := min (min (d/3) (e/3)) (1/8)
  have hc : 0 < c := by dsimp [c]; positivity
  have cd : c ≤ d/3 := (min_le_left _ _).trans (min_le_left _ _)
  have ce : c ≤ e/3 := (min_le_left _ _).trans (min_le_right _ _)
  have c8 : c ≤ 1/8 := min_le_right _ _
  refine ⟨c,hc,?_⟩
  intro K hK A prime stable sparse mass
  have Kpos : 0 ≤ K := by linarith
  by_cases small : K ≤ 3
  · have coin (p : ℕ) (hp : p ∈ A) : (p:ℝ)⁻¹ ≤ 1/2 := by
      simpa only [one_div] using inv_anti₀ (by norm_num : (0:ℝ) < 2)
        (Nat.cast_le.mpr (prime p hp).two_le)
    obtain ⟨S,hS,lo,hi⟩ := greedy A (1/2) (by norm_num) coin 1 zero_le_one (hK.trans mass).le
    have scale := mul_le_mul_of_nonneg_right c8 Kpos
    refine ⟨S,hS,?_,hi⟩
    linarith [Real.add_one_le_exp (-(c*K))]
  · have third : 1 < K/3 := by linarith
    let B := A.filter (fun p => (A.count p : ℝ) ≤ L * Real.log p)
    let T := A.filter (fun p => ¬ (A.count p : ℝ) ≤ L * Real.log p)
    have subB : B ≤ A := Multiset.filter_le _ _
    have subT : T ≤ A := Multiset.filter_le _ _
    by_cases enough : K/3 < (B.map (fun n : ℕ => (n:ℝ)⁻¹)).sum
    · obtain ⟨S,hS,lo,hi⟩ := light (K/3) third B (fun p hp => prime p (Multiset.mem_of_le subB hp))
        (fun p hp => (Nat.cast_le.mpr (Multiset.count_le_of_le p subB)).trans
          (Multiset.mem_filter.mp hp).2) enough
      exact exponential_transfer Kpos ce hS subB lo hi
    · have split : B + T = A := Multiset.filter_add_not _ _
      have eqmass : (B.map (fun n : ℕ => (n:ℝ)⁻¹)).sum +
          (T.map (fun n : ℕ => (n:ℝ)⁻¹)).sum = (A.map (fun n : ℕ => (n:ℝ)⁻¹)).sum := by
        rw [←mass_add,split]
      have plenty : K/3 < (T.map (fun n : ℕ => (n:ℝ)⁻¹)).sum := by linarith
      obtain ⟨S,hS,lo,hi⟩ := heavy (K/3) third T (fun p hp => prime p (Multiset.mem_of_le subT hp))
        (stable_submultiset subT stable) (fun p hp => by
          have m := Multiset.mem_filter.mp hp
          have eqc : T.count p = A.count p := Multiset.count_filter_of_pos m.2
          rw [eqc]
          exact ⟨(sparse p m.1).1,(sparse p m.1).2,lt_of_not_ge m.2⟩) plenty
      exact exponential_transfer Kpos cd hS subT lo hi

end OMA.R_Erdos312_erdos_312_R1_H1_R1_H1_R1
