import OMAReductions.R_Erdos461_erdos_461_R1_H1_R1

-- Reduction Erdos461.erdos_461.R1.H1.R1.H1.R1 of step Erdos461.erdos_461.R1.H1.R1.H1
-- Credit: @PythonProgrammer77

/-! Small starting heights reduce to the region just below the quadratic
threshold. Outside that region the factorial for the interval cancels
the small primes in the product of its entries. -/

namespace OMA.R_Erdos461_erdos_461_R1_H1_R1_H1_R1

open Filter Erdos461

def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ t : ℕ in atTop, ∀ n : ℕ,
    ((n+t:ℕ):ℝ) ≤ (t:ℝ)^(2-δ) → (δ/2)*(t:ℝ) ≤ (f n t:ℝ)

def H2 : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℕ in atTop, ∀ n : ℕ,
    n ≤ t^2 → (t:ℝ)^(2-δ) < ((n+t:ℕ):ℝ) → c*(t:ℝ) ≤ (f n t:ℝ)

theorem main : H1 → H2 → OMA.R_Erdos461_erdos_461_R1_H1_R1.H1 := by
  rintro low ⟨δ,hδ,_,c,hc,high⟩
  refine ⟨min (δ/2) c,lt_min (by positivity) hc,?_⟩
  filter_upwards [low δ hδ,high] with t hlo hhi
  intro n hsize
  rcases le_or_gt ((n+t:ℕ):ℝ) ((t:ℝ)^(2-δ)) with h | h
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg t)).trans (hlo n h)
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg t)).trans (hhi n hsize h)

end OMA.R_Erdos461_erdos_461_R1_H1_R1_H1_R1
