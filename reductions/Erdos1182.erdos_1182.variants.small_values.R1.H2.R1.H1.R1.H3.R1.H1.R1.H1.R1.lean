import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H1_R1

-- Reduction Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R1 of step Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1
-- Credit: @PythonProgrammer77

/-! For the order-nine Ramsey witness in the small-values table of
Burr, Erdős, Faudree, Rousseau and Schelp and Brandt, Brinkmann and Harmuth,
an independent seven can be extended by two vertices whenever their
neighborhood counts and overlap fit the nine-edge complement template.
The second branch only concerns hosts with none of these configurations. -/

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1

open scoped Classical

def H1 : Prop :=
  ∀ C : SimpleGraph (Fin 17), (∃ (b : (Fin 7 ⊕ Bool) ↪ Fin 17) (S T : Finset (Fin 7)),
      (∀ i j, ¬ C.Adj (b (.inl i)) (b (.inl j))) ∧
      (∀ i, i ∈ S ↔ C.Adj (b (.inr false)) (b (.inl i))) ∧
      (∀ i, i ∈ T ↔ C.Adj (b (.inr true)) (b (.inl i))) ∧
      ((S.card ≤ 3 ∧ T.card ≤ 2 ∧ (S.card + T.card ≤ 4 ∨ 0 < (S ∩ T).card)) ∨
        (¬ C.Adj (b (.inr false)) (b (.inr true)) ∧
          ((S.card = 3 ∧ T.card = 3 ∧ (S ∩ T).card = 3) ∨
            (S.card = 4 ∧ T.card ≤ 2 ∧ (S ∩ T).card = T.card))))) →
    ∃ f : Fin 9 ↪ Fin 17, ∀ i j, i < j →
      (2251801971660822 : ℕ).testBit (i.val * 9 + j.val) = false → ¬ C.Adj (f i) (f j)

def H2 : Prop :=
  ∀ C : SimpleGraph (Fin 17), C.CliqueFree 3 →
    (∀ v, C.degree v ≤ 7) →
    (∀ I : Finset (Fin 17), I.card = 8 → ¬ C.IsIndepSet (I : Set (Fin 17))) →
    (∀ i j : Fin 17, i.val < 7 → j.val < 7 → ¬ C.Adj i j) →
    (∀ i j : Fin 17, 7 ≤ i.val → i.val < 11 → 7 ≤ j.val → j.val < 11 → ¬ C.Adj i j) →
    ¬ (∃ (b : (Fin 7 ⊕ Bool) ↪ Fin 17) (S T : Finset (Fin 7)),
      (∀ i j, ¬ C.Adj (b (.inl i)) (b (.inl j))) ∧
      (∀ i, i ∈ S ↔ C.Adj (b (.inr false)) (b (.inl i))) ∧
      (∀ i, i ∈ T ↔ C.Adj (b (.inr true)) (b (.inl i))) ∧
      ((S.card ≤ 3 ∧ T.card ≤ 2 ∧ (S.card + T.card ≤ 4 ∨ 0 < (S ∩ T).card)) ∨
        (¬ C.Adj (b (.inr false)) (b (.inr true)) ∧
          ((S.card = 3 ∧ T.card = 3 ∧ (S ∩ T).card = 3) ∨
            (S.card = 4 ∧ T.card ≤ 2 ∧ (S ∩ T).card = T.card))))) →
    ∃ f : Fin 9 ↪ Fin 17, ∀ i j, i < j →
      (2251801971660822 : ℕ).testBit (i.val * 9 + j.val) = false → ¬ C.Adj (f i) (f j)

theorem main : H1 → H2 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
  classical
  intro localCase remaining C triangle degree independent8 firstSeven nextFour
  by_cases h : ∃ (b : (Fin 7 ⊕ Bool) ↪ Fin 17) (S T : Finset (Fin 7)),
      (∀ i j, ¬ C.Adj (b (.inl i)) (b (.inl j))) ∧
      (∀ i, i ∈ S ↔ C.Adj (b (.inr false)) (b (.inl i))) ∧
      (∀ i, i ∈ T ↔ C.Adj (b (.inr true)) (b (.inl i))) ∧
      ((S.card ≤ 3 ∧ T.card ≤ 2 ∧ (S.card + T.card ≤ 4 ∨ 0 < (S ∩ T).card)) ∨
        (¬ C.Adj (b (.inr false)) (b (.inr true)) ∧
          ((S.card = 3 ∧ T.card = 3 ∧ (S ∩ T).card = 3) ∨
            (S.card = 4 ∧ T.card ≤ 2 ∧ (S ∩ T).card = T.card))))
  · exact localCase C h
  · exact remaining C triangle degree independent8 firstSeven nextFour h

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
