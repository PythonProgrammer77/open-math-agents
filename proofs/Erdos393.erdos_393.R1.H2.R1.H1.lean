import OMAReductions.R_Erdos393_erdos_393_R1_H2_R1

-- Step Erdos393.erdos_393.R1.H2.R1.H1
-- Credit: @PythonProgrammer77

/-! The sum of the centered roots is zero. Two leading coefficients
therefore cancel identically in the error polynomial. Its remaining
coefficients give an effective bound independent of the translate. -/

open Polynomial Finset

/-- Subtracting a monic product with centered roots cancels its two
highest coefficients. -/
private theorem centered_degree (T : Finset ℕ) (hk : 2 ≤ T.card)
    (z : ℕ → ℤ) (hz : ∑ i ∈ T, z i = 0) :
    ((X : ℤ[X])^T.card - ∏ i ∈ T, (X - C (z i))).natDegree ≤ T.card-2 := by
  let P : ℤ[X] := ∏ i ∈ T, (X - C (z i))
  have hmon : P.Monic := monic_prod_X_sub_C z T
  have hdeg : P.natDegree = T.card := by
    dsimp only [P]
    rw [natDegree_prod_of_monic T (fun i => (X - C (z i) : ℤ[X])) (fun i _ => monic_X_sub_C (z i))]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
  have htop : P.coeff T.card = 1 := by rw [← hdeg, hmon.coeff_natDegree]
  have hnext : P.coeff (T.card-1) = 0 := by
    calc
      _ = -∑ i ∈ T, z i := prod_X_sub_C_coeff_card_pred T z (by omega)
      _ = 0 := by rw [hz, neg_zero]
  change ((X : ℤ[X])^T.card - P).natDegree ≤ T.card-2
  refine natDegree_le_iff_coeff_eq_zero.mpr ?_
  intro j hj
  rw [coeff_sub, coeff_X_pow]
  rcases eq_or_ne j T.card with rfl | h
  · simp [htop]
  · rw [if_neg h]
    rcases eq_or_ne j (T.card-1) with rfl | hj'
    · simp [hnext]
    · rw [coeff_eq_zero_of_natDegree_lt (show P.natDegree < j by omega), sub_zero]

/-- The sum of absolute coefficient values gives one bound for every input. -/
private theorem eval_bound (P : ℤ[X]) (d : ℕ) (hd : P.natDegree ≤ d) :
    ∃ B : ℕ, ∀ u : ℕ, (P.eval (u : ℤ)).natAbs ≤ B * (u+1)^d := by
  refine ⟨∑ j ∈ range (d+1), (P.coeff j).natAbs, fun u => ?_⟩
  rw [eval_eq_sum_range' (show P.natDegree < d+1 by omega)]
  calc
    _ ≤ ∑ j ∈ range (d+1), (P.coeff j * (u : ℤ)^j).natAbs :=
      Int.natAbs_sum_le _ _
    _ ≤ ∑ j ∈ range (d+1), (P.coeff j).natAbs * (u+1)^d := by
      refine sum_le_sum fun j hj => ?_
      simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      apply Nat.mul_le_mul_left
      exact (Nat.pow_le_pow_left (Nat.le_succ u) j).trans
        (Nat.pow_le_pow_right (by omega) (by simpa using mem_range.mp hj))
    _ = _ := (Finset.sum_mul _ _ _).symm

private theorem centered_bound (T : Finset ℕ) (hT : 2 ≤ T.card) :
    ∃ B : ℕ, ∀ a : ℕ,
      let k := T.card
      let u := k*a + ∑ i ∈ T, i
      ((u : ℤ)^k - (k : ℤ)^k * ((∏ i ∈ T, (a+i) : ℕ) : ℤ)).natAbs
        ≤ B * (u+1)^(k-2) := by
  let z (i : ℕ) : ℤ := ((∑ j ∈ T, j : ℕ) : ℤ) - (T.card : ℤ)*i
  have hz : ∑ i ∈ T, z i = 0 := by
    simp [z, Finset.sum_sub_distrib, ← Finset.mul_sum]
  let Q : ℤ[X] := X^T.card - ∏ i ∈ T, (X - C (z i))
  obtain ⟨B, hB⟩ := eval_bound Q (T.card-2) (centered_degree T hT z hz)
  refine ⟨B, fun a => ?_⟩
  let u := T.card*a + ∑ i ∈ T, i
  have hlin (i : ℕ) : (u : ℤ) - z i = (T.card : ℤ) * ((a+i : ℕ) : ℤ) := by
    dsimp [u, z]
    push_cast
    ring
  have heval : Q.eval (u : ℤ) = (u : ℤ)^T.card -
      (T.card : ℤ)^T.card * ((∏ i ∈ T, (a+i) : ℕ) : ℤ) := by
    simp only [Q, eval_sub, eval_pow, eval_X, eval_prod, eval_C, hlin,
      Finset.prod_mul_distrib, Finset.prod_const, Nat.cast_prod]
  simpa only [heval] using hB u


theorem OMA.solution : OMA.R_Erdos393_erdos_393_R1_H2_R1.H1 :=
  fun T hT => centered_bound T (by omega)
