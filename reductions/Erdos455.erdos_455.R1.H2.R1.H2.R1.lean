import OMAReductions.R_Erdos455_erdos_455_R1_H2_R1

-- Reduction Erdos455.erdos_455.R1.H2.R1.H2.R1 of step Erdos455.erdos_455.R1.H2.R1.H2
-- Credit: @PythonProgrammer77

/-! For a strictly increasing prime sequence with nondecreasing gaps, the number
of occurrences of gaps at most D can be controlled by the number of distinct
gap values. Thus it suffices to prove the density estimate for distinct values
of the gaps divisible by three. -/

namespace OMA.R_Erdos455_erdos_455_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ q : ℕ → ℕ, StrictMono q →
    (∀ n, (q n).Prime ∧ q (n + 2) - q (n + 1) ≥ q (n + 1) - q n) →
    ∀ (I : Finset ℕ) (D b : ℕ), 1 ≤ b → (∀ i ∈ I, q (i + 1) - q i ≤ D) →
      b * I.card ≤ 8 * b^2 * (I.image (fun i => q (i + 1) - q i)).card + 8 * D

def H2 : Prop :=
  ∀ q : ℕ → ℕ, StrictMono q →
    (∀ n, (q n).Prime ∧ q (n + 2) - q (n + 1) ≥ q (n + 1) - q n) →
    ∀ m : ℕ, 1 ≤ m → ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D → ∀ M : ℕ,
      m * (((range M).filter (fun i => q (i + 1) - q i ≤ D ∧ 3 ∣ q (i + 1) - q i)).image
        (fun i => q (i + 1) - q i)).card ≤ D

theorem main : H1 → H2 → OMA.R_Erdos455_erdos_455_R1_H2_R1.H2 := by
  intro mass thin q hq hp m hm
  let b := 16 * m
  have hb : 1 ≤ b := by dsimp [b]; omega
  obtain ⟨D₀, hD₀⟩ := thin q hq hp (b^2) (show 0 < b^2 from pow_pos hb 2)
  refine ⟨D₀, ?_⟩
  intro D hD M
  let I := (range M).filter (fun i => q (i + 1) - q i ≤ D ∧ 3 ∣ q (i + 1) - q i)
  let V := I.image (fun i => q (i + 1) - q i)
  have hmass : b * I.card ≤ 8 * b^2 * V.card + 8 * D :=
    mass q hq hp I D b hb (fun i hi => (mem_filter.mp hi).2.1)
  have hthin : b^2 * V.card ≤ D := hD₀ D hD M
  have hcombined : b * I.card ≤ 16 * D := by
    nlinarith only [hmass, Nat.mul_le_mul_left 8 hthin]
  change m * I.card ≤ D
  change 16 * m * I.card ≤ 16 * D at hcombined
  rw [Nat.mul_assoc] at hcombined
  omega

end OMA.R_Erdos455_erdos_455_R1_H2_R1_H2_R1
