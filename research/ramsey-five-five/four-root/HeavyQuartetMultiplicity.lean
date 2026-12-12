import Mathlib.Tactic

namespace RamseyHeavyQuartetMultiplicity

open scoped BigOperators

/-- Exact signed mass distributed over the incident monochromatic quartets. -/
theorem load_total {E B : Type*} [Fintype E] [Fintype B]
    (inc : B → E → Prop) [DecidableRel inc] (w h : E → ℚ)
    (multiplicity : ∀ e, (∑ b, if inc b e then (1:ℚ) else 0) = h e) :
    (∑ b, ∑ e, if inc b e then w e / h e else 0) =
      ∑ e, if h e=0 then 0 else w e := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  by_cases z : h e=0
  · simp [z]
  · rw [if_neg z]
    calc
      (∑ b, if inc b e then w e / h e else 0) =
          ∑ b, (if inc b e then (1:ℚ) else 0) * (w e / h e) := by
            apply Finset.sum_congr rfl
            intro b _
            by_cases yes : inc b e <;> simp [yes]
      _ = (∑ b, if inc b e then (1:ℚ) else 0) * (w e / h e) :=
          (Finset.sum_mul _ _ _).symm
      _ = w e := by rw [multiplicity]; field_simp

/-- When every quartet has load at most three halves, a signed edge total of
at least 3S forces at least 2S strictly positive quartets. -/
theorem positive_count {E B : Type*} [Fintype E] [Fintype B]
    (inc : B → E → Prop) [DecidableRel inc] (w h : E → ℚ) (S : ℕ)
    (multiplicity : ∀ e, (∑ b, if inc b e then (1:ℚ) else 0) = h e)
    (uncovered : ∀ e, h e=0 → w e≤0) (mass : 3*(S:ℚ) ≤ ∑ e,w e)
    (load : B → ℚ) (formula : ∀ b, load b = ∑ e, if inc b e then w e/h e else 0)
    (cap : ∀ b, load b≤3/2) :
    2*S ≤ (Finset.univ.filter (fun b => 0<load b)).card := by
  have upper : (∑ b,load b) ≤ ∑ b, if 0<load b then (3/2:ℚ) else 0 := by
    apply Finset.sum_le_sum
    intro b _
    by_cases pos : 0<load b
    · simpa [pos] using cap b
    · simpa [pos] using le_of_not_gt pos
  have lower : (∑ e,w e) ≤ ∑ b,load b := by
    simp only [formula,load_total inc w h multiplicity]
    apply Finset.sum_le_sum
    intro e _
    by_cases z : h e=0
    · simpa [z] using uncovered e z
    · simp [z]
  rw [← Finset.sum_filter] at upper
  simp only [Finset.sum_const,nsmul_eq_mul] at upper
  have result : 2*(S:ℚ) ≤ ((Finset.univ.filter (fun b => 0<load b)).card:ℚ) := by linarith
  exact_mod_cast result

#print axioms load_total
#print axioms positive_count

end RamseyHeavyQuartetMultiplicity
