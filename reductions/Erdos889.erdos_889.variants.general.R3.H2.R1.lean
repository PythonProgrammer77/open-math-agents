import OMAReductions.R_Erdos889_erdos_889_variants_general_R3

/-! A finite-prime sieve for the fixed shift leaves a sparse family of residue
classes where a different shift may be needed. -/

-- Credit: @PythonProgrammer77

namespace OMA.R_Erdos889_erdos_889_variants_general_R3_H2_R1

open Finset Filter

/-- The fixed-shift sieve works with any prescribed exceptional proportion. -/
def H1 : Prop := ∀ l M D : ℕ, ∃ P : ℕ, (∃ N : ℕ, ∀ a t : ℕ, 0 < a → N ≤ t →
    D * ((Ico a (a+t)).filter fun x => (x.primeFactors.filter fun p => l < p ∧ p ≤ P).card < M).card ≤ t)

/-- It remains to provide shifts for the exceptional residue classes of a
finite prime sieve once its exceptional proportion is sufficiently small. -/
def H2 : Prop := ∀ l M : ℕ, ∃ D : ℕ, 0 < D ∧ ∀ P : ℕ, (∃ N : ℕ, ∀ a t : ℕ, 0 < a → N ≤ t →
    D * ((Ico a (a+t)).filter fun x => (x.primeFactors.filter fun p => l < p ∧ p ≤ P).card < M).card ≤ t) →
  ∀ᶠ n : ℕ in atTop, ((n+l).primeFactors.filter fun p => l < p ∧ p ≤ P).card < M → ∃ k ≥ l, M ≤ Erdos889.v n k

theorem main : H1 → H2 → OMA.R_Erdos889_erdos_889_variants_general_R3.H2 := by
  intro sieve residual l M
  obtain ⟨D, _, hD⟩ := residual l M
  obtain ⟨P,hP⟩ := sieve l M D
  filter_upwards [hD P hP] with n hn
  by_cases h : ((n+l).primeFactors.filter fun p => l < p ∧ p ≤ P).card < M
  · exact hn h
  refine ⟨l, le_rfl, (Nat.le_of_not_gt h).trans (card_le_card ?_)⟩
  intro p hp
  obtain ⟨hf, hlow, _⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨hf, ?_⟩
  intro i hi hd
  have hn := (Nat.mem_primeFactors.mp hf).2.1
  have hdiff := Nat.dvd_sub hn hd
  rw [show n+l-(n+i)=l-i by omega] at hdiff
  have hil := mem_range.mp hi
  have := Nat.le_of_dvd (show 0 < l-i by omega) hdiff
  omega

end OMA.R_Erdos889_erdos_889_variants_general_R3_H2_R1
