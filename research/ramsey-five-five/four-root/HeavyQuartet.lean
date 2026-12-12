import Mathlib.Tactic

namespace RamseyHeavyQuartet

open scoped BigOperators

/-- The arithmetic part of Goodman's two-color triangle count at order 43. -/
theorem goodman_43 (d : Fin 43 → ℤ) (t : ℕ)
    (count : 2 * (t : ℤ) + ∑ v, d v * (42 - d v) = 24682) :
    2860 ≤ t := by
  have each (v : Fin 43) : d v * (42 - d v) ≤ 441 := by
    nlinarith [sq_nonneg (d v - 21)]
  have total : (∑ v, d v * (42 - d v)) ≤ ∑ _v : Fin 43, (441 : ℤ) :=
    Finset.sum_le_sum (fun v _ => each v)
  norm_num at total
  omega

/-- Summing an indicator either over the blocks or over their elements gives
the same rational incidence count. Both colors can occur in the same block
index type. -/
theorem incidence_count {E B : Type*} [Fintype E] [Fintype B]
    (inc : B → E → Prop) [DecidableRel inc] (r : ℚ)
    (perBlock : ∀ b, (∑ e, if inc b e then (1 : ℚ) else 0) = r) :
    (∑ e, ∑ b, if inc b e then (1 : ℚ) else 0) = r * Fintype.card B := by
  rw [Finset.sum_comm]
  simp [perBlock,mul_comm]

/-- A positive signed total on the edges yields a block with positive
reciprocal-incidence load, as long as a positive edge occurs in some block.
The edge and block index types may represent both colors together. -/
theorem positive_block {E B : Type*} [Fintype E] [Fintype B]
    (inc : B → E → Prop) [DecidableRel inc] (w h : E → ℚ)
    (multiplicity : ∀ e, (∑ b, if inc b e then (1 : ℚ) else 0) = h e)
    (uncovered : ∀ e, h e = 0 → w e ≤ 0) (positive : 0 < ∑ e, w e) :
    ∃ b, 0 < ∑ e, if inc b e then w e / h e else 0 := by
  have each (e : E) :
      (∑ b, if inc b e then w e / h e else 0) =
        if h e = 0 then 0 else w e := by
    by_cases z : h e = 0
    · simp [z]
    · rw [if_neg z]
      calc
        (∑ b, if inc b e then w e / h e else 0) =
            ∑ b, (if inc b e then (1 : ℚ) else 0) * (w e / h e) := by
              apply Finset.sum_congr rfl
              intro b _
              by_cases member : inc b e <;> simp [member]
        _ = (∑ b, if inc b e then (1 : ℚ) else 0) * (w e / h e) :=
              (Finset.sum_mul _ _ _).symm
        _ = w e := by rw [multiplicity]; field_simp
  have total : (∑ e, w e) ≤ ∑ b, ∑ e, if inc b e then w e / h e else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro e _
    rw [each]
    by_cases z : h e = 0
    · simpa [z] using uncovered e z
    · simp [z]
  by_contra! no
  have nonpos := Finset.sum_nonpos (fun b (_ : b ∈ (Finset.univ : Finset B)) => no b)
  linarith

/-- The codegree threshold follows from the complete 43-vertex edge count,
the total monochromatic triangle count, and the two typed incidences. -/
theorem reciprocal_quartet_43 {E T Q : Type*}
    [Fintype E] [Fintype T] [Fintype Q]
    (p : T → E → Prop) [DecidableRel p] (inc : Q → E → Prop) [DecidableRel inc]
    (c h : E → ℚ) (edges : Fintype.card E = 903)
    (triangle_count : 2860 ≤ Fintype.card T)
    (three : ∀ t, (∑ e, if p t e then (1 : ℚ) else 0) = 3)
    (tri_links : ∀ e, (∑ t, if p t e then (1 : ℚ) else 0) = c e)
    (four_links : ∀ e, (∑ q, if inc q e then (1 : ℚ) else 0) = h e)
    (empty_link : ∀ e, h e = 0 → c e ≤ 4) :
    ∃ q, 0 < ∑ e, if inc q e then (2 * c e - 19) / h e else 0 := by
  apply positive_block inc (fun e => 2 * c e - 19) h four_links
  · intro e zero; linarith [empty_link e zero]
  · have count := incidence_count p 3 three
    simp only [tri_links] at count
    have many : (2860 : ℚ) ≤ Fintype.card T := by exact_mod_cast triangle_count
    rw [Finset.sum_sub_distrib,← Finset.mul_sum]
    simp [edges]
    linarith

#print axioms goodman_43
#print axioms incidence_count
#print axioms positive_block
#print axioms reciprocal_quartet_43

end RamseyHeavyQuartet
