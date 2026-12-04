import OMAReductions.R_Erdos885_erdos_885_R1

-- Reduction Erdos885.erdos_885.R1.H1.R1
-- Credit: @PythonProgrammer77

/-! A pair u<v of common factor differences bounds a finite search via the
factorization of v²−u². The remaining differences are tested by integer
square roots. The open question becomes finding arbitrarily large finite
configurations passing this explicit test. -/

namespace OMA.R_Erdos885_erdos_885_R1_H1_R1

open Erdos885 Filter

/-- The finite search is exact for each set of prescribed differences with two seeds. -/
def H1 : Prop := ∀ (u v : ℕ) (D : Finset ℕ), u < v → u ∈ D → v ∈ D →
  let delta := v^2-u^2
  let candidates := delta.divisors.image (fun q => (((delta/q-q)/2)^2-u^2)/4)
  let hits := candidates.filter (fun n => 0 < n ∧ ∀ d ∈ D, (d^2+4*n).sqrt^2 = d^2+4*n)
  ∀ n : ℕ, n ∈ hits ↔ 0 < n ∧ ∀ d ∈ D, d ∈ factorDifferenceSet n

/-- Find k prescribed differences for which at least k distinct candidates survive. -/
def H2 : Prop := ∀ k : ℕ, 5 ≤ k → ∃ D : Finset ℕ, D.card = k ∧
  ∃ u ∈ D, ∃ v ∈ D, u < v ∧
  let delta := v^2-u^2
  let candidates := delta.divisors.image (fun q => (((delta/q-q)/2)^2-u^2)/4)
  let hits := candidates.filter (fun n => 0 < n ∧ ∀ d ∈ D, (d^2+4*n).sqrt^2 = d^2+4*n)
  k ≤ hits.card

theorem main : H1 → H2 → OMA.R_Erdos885_erdos_885_R1.H1 := by
  intro characterize search k hk
  obtain ⟨D, hD, u, hu, v, hv, huv, hcount⟩ := search k hk
  obtain ⟨N, hsub, hcard⟩ := Finset.exists_subset_card_eq hcount
  have member (n : ℕ) (hn : n ∈ N) := (characterize u v D huv hu hv n).mp (hsub hn)
  refine ⟨N, fun n hn => (member n hn).1, hcard, ?_⟩
  have hdiff : (D : Set ℕ) ⊆ ⋂ n ∈ N, factorDifferenceSet n := by
    intro d hd
    exact Set.mem_iInter₂.mpr fun n hn => (member n hn).2 d hd
  have hN : N.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨n, hn⟩ := hN
  have hfin : (⋂ n ∈ N, factorDifferenceSet n).Finite :=
    (factorDifferenceSet_finite (member n hn).1).subset (Set.iInter₂_subset n hn)
  simpa only [Set.ncard_coe_finset, hD] using Set.ncard_le_ncard hdiff hfin

end OMA.R_Erdos885_erdos_885_R1_H1_R1
