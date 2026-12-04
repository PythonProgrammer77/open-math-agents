import OMAStatements.S_arxiv_2208_06237

/-!
Omid Amini and Hernan Iriarte, *Geometry of higher rank valuations*,
Lemma 7.9 (https://arxiv.org/abs/2208.06237). The ultrametric equality
for two terms of distinct valuations expresses the lexicographic nonpositive
locus as the union of two closed equality loci of Euclidean-valued evaluations.
-/

open OMA.S_arxiv_2208_06237

namespace TopologyMixing

private lemma eval_eq_iff {K : Type*} [Field K] {k : ℕ}
    (v : AddValuation K (Value k)) (f g : Kˣ) :
    eval v f = eval v g ↔ v (f : K) = v (g : K) := by
  obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.mp ((AddValuation.ne_top_iff v).mpr f.ne_zero)
  obtain ⟨y, hy⟩ := WithTop.ne_top_iff_exists.mp ((AddValuation.ne_top_iff v).mpr g.ne_zero)
  simp [eval, ← hx, ← hy]

private lemma nonpositive_iff {K : Type*} [Field K] {k : ℕ}
    (v : AddValuation K (Value k)) (f : K) :
    v f ≤ 0 ↔ v f = 0 ∨ v f = v (f + 1) := by
  constructor
  · intro h
    rcases lt_or_eq_of_le h with h | h
    · right
      exact (v.map_add_eq_of_lt_left (y := 1) (by simpa using h)).symm
    · exact Or.inl h
  · rintro (h | h)
    · exact h.le
    · by_contra! hp
      have he : v (f + 1) = v 1 := v.map_add_eq_of_lt_right (by simpa using hp)
      exact hp.ne' (h.trans (he.trans v.map_one))

end TopologyMixing

open TopologyMixing in
theorem OMA.solution : type_of% @OMA.S_arxiv_2208_06237.main := by
  intro K _ k S f
  letI : TopologicalSpace S := tropicalTopology S
  change IsClosed {v : S | v.val (f : K) ≤ 0}
  by_cases h : (f : K) + 1 = 0
  · have hf : (f : K) = -1 := eq_neg_of_add_eq_zero_left h
    simpa [hf] using (isClosed_univ : IsClosed (Set.univ : Set S))
  · let g : Kˣ := Units.mk0 _ h
    have cont (a : Kˣ) : Continuous (fun v : S => eval v.val a) :=
      (continuous_apply a).comp
        (continuous_induced_dom : Continuous (fun v : S => fun u : Kˣ => eval v.val u))
    have locus : {v : S | v.val (f : K) ≤ 0} =
        {v : S | eval v.val f = eval v.val (1 : Kˣ)} ∪
          {v : S | eval v.val f = eval v.val g} := by
      ext v
      simp only [Set.mem_setOf_eq, Set.mem_union, eval_eq_iff, Units.val_one, AddValuation.map_one]
      exact nonpositive_iff v.val (f : K)
    rw [locus]
    exact (isClosed_eq (cont f) (cont 1)).union (isClosed_eq (cont f) (cont g))
