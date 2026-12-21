import SignedPlane

namespace SignedTwelve
open Configuration Finset
open scoped Classical
variable {P L : Type} [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]

/-- Signed mass one and squared norm 25 saturate the integer moment inequality. -/
theorem balancedTwentyFive (ord : ProjectivePlane.order P L = 12) (x : P → ℤ)
    (mass : ∑ p, x p = 1) (weight : ∑ p, x p ^ 2 = 25)
    (residue : ∀ l : L, lineSum x l % 3 = 1) :
    (∀ l : L, lineSum x l = 1 ∨ lineSum x l = -2) ∧
    (∑ l : L, if lineSum x l = -2 then (1 : ℤ) else 0) = 48 ∧
    ∀ p : P, (∑ l : L, if p ∈ l ∧ lineSum x l = -2 then (1 : ℤ) else 0) = 4-4*x p := by
  classical
  have card : Fintype.card L = 157 := by simpa [ord] using ProjectivePlane.card_lines P L
  have first := first_moment ord x
  have second := second_moment ord x
  rw [mass] at first
  rw [mass,weight] at second
  let F (l : L) := (lineSum x l - 1)*(lineSum x l + 2)
  have nn (l : L) : 0 ≤ F l := by
    have h := residue l
    by_cases low : lineSum x l ≤ -2
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have eq (l : L) : F l = (lineSum x l)^2 + lineSum x l - 2 := by dsimp [F]; ring
  have total : ∑ l : L, F l = 0 := by
    simp only [eq, Finset.sum_sub_distrib, Finset.sum_add_distrib, first, second,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card]
    norm_num
  have dich (l : L) : lineSum x l = 1 ∨ lineSum x l = -2 := by
    have z := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => nn i)).mp total l (Finset.mem_univ l)
    change (_ - 1)*(_ + 2) = 0 at z
    rcases mul_eq_zero.mp z with ha|hb
    · left; omega
    · right; omega
  have formula (l : L) : lineSum x l = 1-3*(if lineSum x l = -2 then (1 : ℤ) else 0) := by
    rcases dich l with e|e <;> rw [e] <;> decide
  refine ⟨dich,?_,?_⟩
  · have s := Finset.sum_congr (s₁ := Finset.univ) rfl (fun l _ => formula l)
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, card, first] at s
    omega
  · intro p
    have pen := pencil ord x p
    rw [mass] at pen
    have term (l : L) : (if p ∈ l then lineSum x l else 0) =
        (if p ∈ l then (1 : ℤ) else 0)-3*(if p ∈ l ∧ lineSum x l = -2 then (1 : ℤ) else 0) := by
      by_cases hp : p ∈ l
      · simpa [hp] using formula l
      · simp [hp]
    have s := Finset.sum_congr (s₁ := Finset.univ) rfl (fun l _ => term l)
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, through_point ord p, pen] at s
    omega

#print axioms balancedTwentyFive
end SignedTwelve
