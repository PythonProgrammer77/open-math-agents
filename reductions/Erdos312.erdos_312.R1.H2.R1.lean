import OMAReductions.R_Erdos312_erdos_312_R1

-- Reduction Erdos312.erdos_312.R1.H2.R1 of step Erdos312.erdos_312.R1.H2
-- Credit: @PythonProgrammer77

/-! Stable composite denominators split according to squarefreeness.
The non-squarefree branch has a fixed explicit exponential rate. -/

namespace OMA.R_Erdos312_erdos_312_R1_H2_R1

open OMA.R_Erdos312_erdos_312_R1

def H1 : Prop :=
  ∀ K : ℝ, 1 < K → ∀ A : Multiset ℕ,
    (∀ n ∈ A, 2 ≤ n ∧ ¬ Squarefree n) →
    (∀ n ∈ A, ∀ p : ℕ, p.Prime → p ∣ n → A.count n < p) →
    K < (A.map (fun n : ℕ => (n : ℝ)⁻¹)).sum →
    ∃ S ≤ A, 1 - Real.exp (-((1/1024 : ℝ)*K)) < (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ∧
      (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ 1

def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ K : ℝ, 1 < K → ∀ A : Multiset ℕ,
    (∀ n ∈ A, 2 ≤ n ∧ ¬ n.Prime ∧ Squarefree n) →
    (∀ n ∈ A, ∀ p : ℕ, p.Prime → p ∣ n → A.count n < p) →
    K < (A.map (fun n : ℕ => (n : ℝ)⁻¹)).sum →
    ∃ S ≤ A, 1 - Real.exp (-(c*K)) < (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ∧
      (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ 1

/-- Multiset greedy lemma of @LDJAI and @JoakimMunkhammar from the prime branch. -/
theorem greedy (A : Multiset ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hA : ∀ n ∈ A, (n : ℝ)⁻¹ ≤ δ) (z : ℝ)
    (hz : 0 ≤ z) (hs : z ≤ ((A).map (fun n : ℕ => (n : ℝ)⁻¹)).sum) :
    ∃ S ≤ A, z - δ < ((S).map (fun n : ℕ => (n : ℝ)⁻¹)).sum ∧ ((S).map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ z := by
  induction A using Multiset.induction_on generalizing z with
  | empty =>
    refine ⟨0, le_rfl, ?_, ?_⟩
    · simp only [Multiset.map_zero, Multiset.sum_zero] at hs ⊢
      linarith
    · simpa using hz
  | cons n A ih =>
    by_cases h : z < (n : ℝ)⁻¹
    · refine ⟨0, Multiset.zero_le _, ?_, ?_⟩
      · simp only [Multiset.map_zero, Multiset.sum_zero]
        have hn := hA n (Multiset.mem_cons_self n A)
        linarith
      · simpa using hz
    · have hA' : ∀ k ∈ A, (k : ℝ)⁻¹ ≤ δ :=
        fun k hk => hA k (Multiset.mem_cons_of_mem hk)
      have hs' : z - (n : ℝ)⁻¹ ≤ ((A).map (fun n : ℕ => (n : ℝ)⁻¹)).sum := by
        rw [mass_cons] at hs
        linarith
      obtain ⟨S, hS, hlo, hup⟩ := ih hA' (z - (n : ℝ)⁻¹) (by linarith) hs'
      refine ⟨n ::ₘ S, Multiset.cons_le_cons n hS, ?_, ?_⟩ <;>
        rw [mass_cons] <;> linarith

theorem stable_submultiset {A B : Multiset ℕ} (hBA : B ≤ A)
    (hA : ∀ n ∈ A, ∀ p : ℕ, Nat.Prime p → p ∣ n → A.count n < p) :
    ∀ n ∈ B, ∀ p : ℕ, Nat.Prime p → p ∣ n → B.count n < p := by
  intro n hn p hp hpn
  exact lt_of_le_of_lt (Multiset.count_le_of_le n hBA)
    (hA n (Multiset.mem_of_le hBA hn) p hp hpn)

theorem exponential_transfer {c d K : ℝ} (hK : 0 ≤ K) (hcd : c ≤ d / 3)
    {A B S : Multiset ℕ} (hSB : S ≤ B) (hBA : B ≤ A)
    (hlo : 1 - Real.exp (-(d * (K / 3))) <
      (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum)
    (hup : (S.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ 1) :
    ∃ T ≤ A, 1 - Real.exp (-(c * K)) <
        (T.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ∧
      (T.map (fun n : ℕ => (n : ℝ)⁻¹)).sum ≤ 1 := by
  have hprod : c * K ≤ d * (K / 3) := by
    have h := mul_le_mul_of_nonneg_right hcd hK
    nlinarith
  have he : Real.exp (-(d * (K / 3))) ≤ Real.exp (-(c * K)) :=
    Real.exp_le_exp.mpr (neg_le_neg hprod)
  exact ⟨S, hSB.trans hBA, by linarith, hup⟩

theorem main : H1 → H2 → OMA.R_Erdos312_erdos_312_R1.H2 := by
  classical
  intro nonsq sq
  obtain ⟨d,hd,hsq⟩ := sq
  let c : ℝ := min (min (d/3) ((1/1024)/3)) (1/8)
  have hc : 0 < c := by dsimp [c]; positivity
  have cd : c ≤ d/3 := (min_le_left _ _).trans (min_le_left _ _)
  have ce : c ≤ (1/1024)/3 := (min_le_left _ _).trans (min_le_right _ _)
  have c8 : c ≤ 1/8 := min_le_right _ _
  refine ⟨c,hc,?_⟩
  intro K hK A composite stable mass
  have Kpos : 0 ≤ K := by linarith
  by_cases small : K ≤ 3
  · have coin (n : ℕ) (hn : n ∈ A) : (n:ℝ)⁻¹ ≤ 1/2 := by
      simpa only [one_div] using inv_anti₀ (by norm_num : (0:ℝ) < 2)
        (Nat.cast_le.mpr (composite n hn).1)
    obtain ⟨S,hS,lo,hi⟩ := greedy A (1/2) (by norm_num) coin 1 zero_le_one (hK.trans mass).le
    have scale := mul_le_mul_of_nonneg_right c8 Kpos
    refine ⟨S,hS,?_,hi⟩
    linarith [Real.add_one_le_exp (-(c*K))]
  · have third : 1 < K/3 := by linarith
    let B := A.filter (fun n => Squarefree n)
    let T := A.filter (fun n => ¬ Squarefree n)
    have subB : B ≤ A := Multiset.filter_le _ _
    have subT : T ≤ A := Multiset.filter_le _ _
    by_cases enough : K/3 < (B.map (fun n : ℕ => (n:ℝ)⁻¹)).sum
    · obtain ⟨S,hS,lo,hi⟩ := hsq (K/3) third B (fun n hn => by
        have h := composite n (Multiset.mem_of_le subB hn)
        exact ⟨h.1,h.2,(Multiset.mem_filter.mp hn).2⟩) (stable_submultiset subB stable) enough
      exact exponential_transfer Kpos cd hS subB lo hi
    · have split : B + T = A := Multiset.filter_add_not _ _
      have eqmass : (B.map (fun n : ℕ => (n:ℝ)⁻¹)).sum +
          (T.map (fun n : ℕ => (n:ℝ)⁻¹)).sum = (A.map (fun n : ℕ => (n:ℝ)⁻¹)).sum := by
        rw [←mass_add,split]
      have plenty : K/3 < (T.map (fun n : ℕ => (n:ℝ)⁻¹)).sum := by linarith
      obtain ⟨S,hS,lo,hi⟩ := nonsq (K/3) third T (fun n hn =>
        ⟨(composite n (Multiset.mem_of_le subT hn)).1,(Multiset.mem_filter.mp hn).2⟩)
        (stable_submultiset subT stable) plenty
      exact exponential_transfer Kpos ce hS subT lo hi

end OMA.R_Erdos312_erdos_312_R1_H2_R1
