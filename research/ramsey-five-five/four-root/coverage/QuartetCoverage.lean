module
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

universe u
open scoped BigOperators
namespace RamseyQuartetCoverage

variable {V : Type u}

/-- On every subset of at least `n` vertices, one of the two requested clique sizes occurs. -/
def Forces (G : SimpleGraph V) (r b n : ℕ) : Prop :=
  ∀ s : Finset V, n ≤ s.card →
    (∃ K ⊆ s, G.IsNClique r K) ∨ (∃ K ⊆ s, Gᶜ.IsNClique b K)

private theorem singleton {s : Finset V} (G : SimpleGraph V) (h : 1 ≤ s.card) :
    ∃ K ⊆ s, G.IsNClique 1 K := by
  classical
  obtain ⟨v, hv⟩ := Finset.card_pos.mp h
  exact ⟨{v}, Finset.singleton_subset_iff.mpr hv, SimpleGraph.isNClique_singleton.mpr rfl⟩

private theorem step (G : SimpleGraph V) {r b p q : ℕ} (hp : 0 < p)
    (lowerRed : Forces G r (b+1) p) (lowerBlue : Forces G (r+1) b q) :
    Forces G (r+1) (b+1) (p+q) := by
  classical
  intro s hs
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  let rest := s.erase v
  let red := rest.filter (G.Adj v)
  let blue := rest.filter (fun x => ¬G.Adj v x)
  have rr : red ⊆ rest := Finset.filter_subset _ _
  have br : blue ⊆ rest := Finset.filter_subset _ _
  have rs : rest ⊆ s := Finset.erase_subset _ _
  have total : red.card + blue.card = rest.card := rest.card_filter_add_card_filter_not _
  have left : rest.card = s.card - 1 := Finset.card_erase_of_mem hv
  by_cases enough : p ≤ red.card
  · rcases lowerRed red enough with ⟨K, hK, hc⟩ | ⟨K, hK, hc⟩
    · exact Or.inl ⟨insert v K, Finset.insert_subset hv (hK.trans (rr.trans rs)),
        hc.insert (fun w hw => (Finset.mem_filter.mp (hK hw)).2)⟩
    · exact Or.inr ⟨K, hK.trans (rr.trans rs), hc⟩
  · rcases lowerBlue blue (by omega) with ⟨K, hK, hc⟩ | ⟨K, hK, hc⟩
    · exact Or.inl ⟨K, hK.trans (br.trans rs), hc⟩
    · refine Or.inr ⟨insert v K, Finset.insert_subset hv (hK.trans (br.trans rs)), hc.insert ?_⟩
      intro w hw
      have h := Finset.mem_filter.mp (hK hw)
      exact (G.compl_adj _ _).mpr ⟨(Finset.mem_erase.mp h.1).1.symm, h.2⟩

/-- Every two-coloring of the edges on twenty vertices has a monochromatic four-clique. -/
theorem forces_four (G : SimpleGraph V) : Forces G 4 4 20 := by
  have one (b : ℕ) : Forces G 1 b 1 := fun _ h => Or.inl (singleton G h)
  have other (r : ℕ) : Forces G r 1 1 := fun _ h => Or.inr (singleton Gᶜ h)
  have h22 : Forces G 2 2 2 := step G (by decide) (one 2) (other 2)
  have h23 : Forces G 2 3 3 := step G (by decide) (one 3) h22
  have h32 : Forces G 3 2 3 := step G (by decide) h22 (other 3)
  have h24 : Forces G 2 4 4 := step G (by decide) (one 4) h23
  have h42 : Forces G 4 2 4 := step G (by decide) h32 (other 4)
  have h33 : Forces G 3 3 6 := step G (by decide) h23 h32
  have h34 : Forces G 3 4 10 := step G (by decide) h24 h33
  have h43 : Forces G 4 3 10 := step G (by decide) h33 h42
  exact step G (by decide) h34 h43

/-- The neighbors of `v` in the selected monochromatic root. -/
noncomputable def pattern (G : SimpleGraph V) (K : Finset V) (v : V) : Finset V := by
  classical exact K.filter (fun w => G.Adj v w)

/-- All proper subsets, including the empty subset. -/
noncomputable def cells (K : Finset V) : Finset (Finset V) := by
  classical exact K.powerset.erase K

private theorem proper (G : SimpleGraph V) {K : Finset V} (hc : G.IsNClique 4 K)
    (avoid : G.CliqueFree 5) {v : V} : pattern G K v ∈ cells K := by
  classical
  refine Finset.mem_erase.mpr ⟨?_, Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
  intro all
  apply avoid (insert v K)
  apply hc.insert
  intro w hw
  have h : w ∈ pattern G K v := all.symm ▸ hw
  exact (Finset.mem_filter.mp h).2

/-- The fiber sizes of the 15 proper root patterns count all 39 outside vertices. -/
noncomputable def Partition [Fintype V] (G : SimpleGraph V) (K : Finset V) : Prop := by
  classical
  exact (cells K).card = 15 ∧
    (∀ x ∈ Finset.univ \ K, ∃! s, s ∈ cells K ∧ pattern G K x = s) ∧
    (∑ s ∈ cells K, ((Finset.univ \ K).filter (fun x => pattern G K x = s)).card) = 39

private theorem partition [Fintype V] (G : SimpleGraph V) {K : Finset V}
    (hc : G.IsNClique 4 K) (avoid : G.CliqueFree 5) (host : Fintype.card V = 43) :
    Partition G K := by
  classical
  have hm : K ∈ K.powerset := Finset.mem_powerset.mpr (fun _ h => h)
  refine ⟨?_, ?_, ?_⟩
  · change (K.powerset.erase K).card = 15
    rw [Finset.card_erase_of_mem hm, Finset.card_powerset, hc.card_eq]
    decide
  · intro x hx
    exact ⟨pattern G K x, ⟨proper G hc avoid, rfl⟩, fun s h => h.2.symm⟩
  · have hs := Finset.card_eq_sum_card_fiberwise (s := Finset.univ \ K)
      (t := cells K) (f := pattern G K) (fun _ _ => proper G hc avoid)
    rw [← hs, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, host, hc.card_eq]

/-- In every good order-43 graph, one orientation has a four-clique whose fifteen
proper adjacency cells partition every vertex outside the clique. -/
theorem coverage_43 [Fintype V] (G : SimpleGraph V) (host : Fintype.card V = 43)
    (red : G.CliqueFree 5) (blue : Gᶜ.CliqueFree 5) :
    ∃ (H : SimpleGraph V) (K : Finset V), (H = G ∨ H = Gᶜ) ∧ H.IsNClique 4 K ∧ Partition H K := by
  classical
  have hn : 20 ≤ (Finset.univ : Finset V).card := by rw [Finset.card_univ, host]; decide
  rcases forces_four G _ hn with ⟨K, _, hc⟩ | ⟨K, _, hc⟩
  · exact ⟨G, K, Or.inl rfl, hc, partition G hc red host⟩
  · exact ⟨Gᶜ, K, Or.inr rfl, hc, partition Gᶜ hc blue host⟩

#print axioms forces_four
#print axioms coverage_43
end RamseyQuartetCoverage
