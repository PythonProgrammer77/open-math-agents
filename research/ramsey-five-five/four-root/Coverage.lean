import RootPopulations

open SimpleGraph
open scoped BigOperators
namespace RamseyFourRootCoverage

variable {V : Type*} [DecidableEq V]

def Contains (G : SimpleGraph V) (s : Finset V) (n : ℕ) : Prop :=
  ∃ K : Finset V, K ⊆ s ∧ G.IsClique K ∧ K.card = n

def Forces (G : SimpleGraph V) (r b n : ℕ) : Prop :=
  ∀ s : Finset V, n ≤ s.card → Contains G s r ∨ Contains Gᶜ s b

lemma singleton_in (G : SimpleGraph V) {s : Finset V} (size : 1 ≤ s.card) : Contains G s 1 := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  exact ⟨{a}, Finset.singleton_subset_iff.mpr ha, by simp, by simp⟩

lemma promote {G : SimpleGraph V} {K s : Finset V} {v : V} {r : ℕ}
    (hv : v ∈ s) (hk : K ⊆ s.erase v) (cl : G.IsClique K) (size : K.card=r)
    (allAdj : ∀ w ∈ K, G.Adj v w) : Contains G s (r+1) := by
  have ne : v ∉ K := fun h => Finset.notMem_erase v s (hk h)
  refine ⟨insert v K, Finset.insert_subset hv (hk.trans (Finset.erase_subset v s)), ?_, ?_⟩
  · rw [Finset.coe_insert]
    exact cl.insert (fun w hw _ => allAdj w hw)
  · rw [Finset.card_insert_of_notMem ne,size]

lemma mono {G : SimpleGraph V} {K s : Finset V} {n : ℕ} (h : Contains G K n)
    (sub : K ⊆ s) : Contains G s n := by
  obtain ⟨q,hq,hcl,hc⟩ := h
  exact ⟨q,hq.trans sub,hcl,hc⟩

lemma step (G : SimpleGraph V) [DecidableRel G.Adj] {r b p q : ℕ}
    (hp : 0 < p) (smallR : Forces G r (b+1) p) (smallB : Forces G (r+1) b q) :
    Forces G (r+1) (b+1) (p+q) := by
  intro s size
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  let a := (s.erase v).filter (G.Adj v)
  let bset := (s.erase v).filter (fun x => ¬G.Adj v x)
  have total : a.card+bset.card=(s.erase v).card := (s.erase v).card_filter_add_card_filter_not _
  have er := Finset.card_erase_of_mem hv
  have ha : a ⊆ s.erase v := Finset.filter_subset _ _
  have hb : bset ⊆ s.erase v := Finset.filter_subset _ _
  by_cases enough : p ≤ a.card
  · rcases smallR a enough with ⟨K,sub,c,n⟩ | blue
    · exact Or.inl (promote hv (sub.trans ha) c n (fun w hw => (Finset.mem_filter.mp (sub hw)).2))
    · exact Or.inr (mono blue (ha.trans (Finset.erase_subset v s)))
  · rcases smallB bset (by omega) with red | ⟨K,sub,c,n⟩
    · exact Or.inl (mono red (hb.trans (Finset.erase_subset v s)))
    · apply Or.inr (promote hv (sub.trans hb) c n ?_)
      intro w hw
      obtain ⟨inErase,nonadj⟩ := Finset.mem_filter.mp (sub hw)
      exact (G.compl_adj v w).mpr ⟨(Finset.mem_erase.mp inErase).1.symm,nonadj⟩

/-- Elementary finite Ramsey recurrence, specialized to the bound 20. -/
theorem four (G : SimpleGraph V) [DecidableRel G.Adj] : Forces G 4 4 20 := by
  have one (b : ℕ) : Forces G 1 b 1 := fun _ h => Or.inl (singleton_in G h)
  have other (r : ℕ) : Forces G r 1 1 := fun _ h => Or.inr (singleton_in Gᶜ h)
  have h22 : Forces G 2 2 2 := step G (by decide) (one 2) (other 2)
  have h23 : Forces G 2 3 3 := step G (by decide) (one 3) h22
  have h32 : Forces G 3 2 3 := step G (by decide) h22 (other 3)
  have h33 : Forces G 3 3 6 := step G (by decide) h23 h32
  have h24 : Forces G 2 4 4 := step G (by decide) (one 4) h23
  have h42 : Forces G 4 2 4 := step G (by decide) h32 (other 4)
  have h34 : Forces G 3 4 10 := step G (by decide) h24 h33
  have h43 : Forces G 4 3 10 := step G (by decide) h33 h42
  exact step G (by decide) h34 h43

/-- The proper-cell partition, independent of a choice of decidability instance. -/
def IsPartition [Fintype V] (H : SimpleGraph V) (test : DecidableRel H.Adj) (K : Finset V) : Prop := by
  letI := test
  exact (K.powerset.erase K).card=15 ∧
      (∑ S ∈ K.powerset.erase K,
        ((Finset.univ \ K).filter (fun v => RamseyRootPopulations.pattern H K v=S)).card)=39

/-- Unconditional coverage of all good graphs by one of the two color orientations
and the fifteen proper pattern cells of its root. -/
theorem coverage_43 [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (host : Fintype.card V=43) (red : G.CliqueFree 5) (blue : Gᶜ.CliqueFree 5) :
    ∃ (H : SimpleGraph V) (test : DecidableRel H.Adj) (K : Finset V),
      (H=G ∨ H=Gᶜ) ∧ H.IsClique K ∧ K.card=4 ∧ IsPartition H test K := by
  have size : 20 ≤ (Finset.univ : Finset V).card := by rw [Finset.card_univ,host]; decide
  rcases four G Finset.univ size with ⟨K,_,c,n⟩ | ⟨K,_,c,n⟩
  · exact ⟨G, inferInstance, K, Or.inl rfl,c,n,RamseyRootPopulations.partition_43 G c n red host⟩
  · exact ⟨Gᶜ, inferInstance, K, Or.inr rfl,c,n,RamseyRootPopulations.partition_43 Gᶜ c n blue host⟩

#print axioms four
#print axioms coverage_43
end RamseyFourRootCoverage
