import OMAReductions.R_Erdos393_erdos_393_R1

-- Reduction Erdos393.erdos_393.R1.H2.R1
-- Credit: @PythonProgrammer77

/-! Centering a product at the sum of its factors removes the term of
degree k−1. For fixed offsets, a factorial value therefore yields an integer
kth power approximating k^k n! with error of order at most u^(k−2). -/

namespace OMA.R_Erdos393_erdos_393_R1_H2_R1

/-- The estimate holds for all translates of any fixed set of offsets. -/
def H1 : Prop := ∀ T : Finset ℕ, 3 ≤ T.card → ∃ C : ℕ, ∀ a : ℕ,
  let k := T.card
  let u := k * a + ∑ i ∈ T, i
  (((u : ℤ)^k - (k : ℤ)^k * ((∏ i ∈ T, (a+i) : ℕ) : ℤ)).natAbs)
    ≤ C * (u+1)^(k-2)

/-- Factorial separation from kth powers at the centered error scale. -/
def H2 : Prop := ∀ k : ℕ, 3 ≤ k → ∀ C : ℕ,
  {n : ℕ | ∃ u : ℕ, ((u : ℤ)^k - (k : ℤ)^k * (n.factorial : ℤ)).natAbs
      ≤ C * (u+1)^(k-2)}.Finite

theorem main : H1 → H2 → OMA.R_Erdos393_erdos_393_R1.H2 := by
  intro estimate separation T hT
  obtain ⟨C, hC⟩ := estimate T hT
  refine (separation T.card hT C).subset ?_
  rintro n ⟨a, ha⟩
  refine ⟨T.card*a + ∑ i ∈ T, i, ?_⟩
  simpa only [← ha] using hC a

end OMA.R_Erdos393_erdos_393_R1_H2_R1
