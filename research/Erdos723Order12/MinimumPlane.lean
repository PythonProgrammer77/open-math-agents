import LineComplexity

open Configuration Matrix Finset
open scoped Classical
namespace SignedTwelve.MinimumOrbits

private theorem mark_add : ∀ a b : K, mark (a+b) ≤ mark a+mark b := by decide

theorem wt_add {P : Type} [Fintype P] (f g : P → K) : wt (f+g) ≤ wt f+wt g := by
  simp only [wt,Pi.add_apply,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun p _ => mark_add _ _

private theorem wt_single {L : Type} [Fintype L] (l : L) (a : K) :
    wt (Pi.single l a) ≤ 1 := by
  classical
  have one (m : L) : mark ((Pi.single l a : L → K) m) = if m=l then mark a else 0 := by
    by_cases h : m=l
    · subst m; simp
    · simp [h,mark]
  simp only [wt,one,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  exact (show ∀ a : K, mark a ≤ 1 by decide) a

theorem uses_coeff {P L : Type} [Membership P L] [Fintype L] {k : ℕ} {f : P → K}
    (s : Uses (lines (L:=L)) k f) :
    ∃ c : L → K, wt c ≤ k ∧ (ternaryMatrix P L)ᵀ *ᵥ c = f := by
  obtain ⟨list,bound,gens,eq⟩ := s
  suffices ex : ∀ a : List (P → K), (∀ v ∈ a, v ∈ lines (L:=L)) →
      ∃ c : L → K, wt c ≤ a.length ∧ (ternaryMatrix P L)ᵀ *ᵥ c = a.sum by
    obtain ⟨c,hc,e⟩ := ex list gens
    exact ⟨c,hc.trans bound,e.trans eq⟩
  intro a
  induction a with
  | nil => exact fun _ => ⟨0,by simp [wt,mark],by simp⟩
  | cons v a ih =>
    intro h
    obtain ⟨c,hc,e⟩ := ih (fun w hw => h _ (List.mem_cons_of_mem _ hw))
    obtain ⟨l,hv⟩ := h v (List.mem_cons_self ..)
    have gen : ∃ b : K, (ternaryMatrix P L)ᵀ *ᵥ Pi.single l b = v := by
      rcases hv with he | he
      · exact ⟨1, (Matrix.mulVec_single_one _ _).trans he.symm⟩
      · refine ⟨-1, ?_⟩
        funext p
        rw [Matrix.mulVec_single,he]
        change (ternaryMatrix P L) l p * (-1) = -((ternaryMatrix P L) l p)
        ring
    obtain ⟨b,hb⟩ := gen
    refine ⟨Pi.single l b + c,?_,?_⟩
    · have b1 := wt_single l b
      have le := wt_add (Pi.single l b) c
      simp only [List.length_cons]
      omega
    · rw [Matrix.mulVec_add,hb,e,List.sum_cons]

/-- Global minimum among words without a representation on at most three lines.
Nonsparsity is stated directly on the coefficients of the incidence matrix. -/
theorem minimum_plane_support {P L : Type} [Membership P L] [Fintype P] [Fintype L]
    [ProjectivePlane P L] (h : ProjectivePlane.order P L=12) (f g : incidenceRows P L)
    (nonsparse : ∀ c : L → K, (ternaryMatrix P L)ᵀ *ᵥ c = f.val → 4 ≤ wt c)
    (small : wt f.val ≤ 40)
    (minimal : ∀ v : incidenceRows P L, wt v.val < wt f.val → Uses (lines (L:=L)) 3 v.val)
    (inside : outside f.val g.val=0) : g.val=0 ∨ g.val=f.val ∨ g.val= -f.val := by
  have large : ¬ Uses (lines (L:=L)) 6 f.val := by
    intro use
    obtain ⟨c,hc,eq⟩ := uses_coeff use
    have contradiction := four_to_fourteen h c (nonsparse c eq) (by omega)
    rw [eq] at contradiction
    omega
  have pos : 0 < wt f.val := by
    by_contra! hn
    have zero := wt_zero (v:=f.val) (by omega)
    have bad := nonsparse 0 (by rw [zero,Matrix.mulVec_zero])
    simp [wt,mark] at bad
  exact support_rigidity f g large minimal pos inside

end SignedTwelve.MinimumOrbits
#print axioms SignedTwelve.MinimumOrbits.uses_coeff
#print axioms SignedTwelve.MinimumOrbits.minimum_plane_support
