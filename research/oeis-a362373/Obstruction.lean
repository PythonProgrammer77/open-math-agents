import Accounting
namespace ResponseFlow
open OMA.S_oeis_a362373

theorem repeated_add {f} (h : IsA362373 f) {k : ℕ} (pos : 0<k) (fresh : ¬used f k)
    (repeated : ∃ j<k,f j=f k) :
    f k=f (k-1)+k ∧ (k≤f (k-1) → ∃ t<k, f t=f (k-1)-k) := by
  have rule:=(h.2 k pos).2 fresh
  split at rule
  next g =>
    obtain ⟨j,hj,e⟩:=repeated
    exact (g.2 j hj (by omega)).elim
  next g =>
    refine ⟨rule,?_⟩
    intro high
    by_contra! free
    exact g ⟨high,free⟩

/-- If a missed index has a return smaller than twice itself, it was either
the first source of a lower value or it made an ordinary addition that
merged with an older source. There is a second earlier witness whenever
subtraction was numerically possible in the latter case. -/
theorem missed_source {f} (h : IsA362373 f) {k : ℕ} (missing : ¬hit f k) :
    (f k < k ∧ (∀ j<k, f j≠f k)) ∨
    (k<f k ∧ 2*k≤f (f k)) ∨
    (k<f k ∧ k<f (f k) ∧ f (f k)<2*k ∧ f k=f (k-1)+k ∧
      (∃ j<k, f j=f k ∧ k+j≤f (f k)) ∧
      (2*k≤f k → ∃ t<k, f t=f k-2*k)) := by
  have pos : 0<k := by by_contra! lo;exact missing ⟨0,by have :=h.1;omega⟩
  have neq : f k≠k := fun eq=>missing ⟨k,eq⟩
  rcases lt_or_gt_of_ne neq with smaller|up
  · exact Or.inl ⟨smaller,(missing_descent h missing smaller).2.2⟩
  by_cases big : 2*k≤f (f k)
  · exact Or.inr (Or.inl ⟨up,big⟩)
  obtain ⟨j,hj,e,ne⟩:=collision h up (fun eq=>missing ⟨f k,eq⟩)
  obtain ⟨jp,bound⟩:=collision_bound h up hj e ne
  obtain ⟨add,bef⟩:=repeated_add h pos (fun ⟨t,_,e⟩=>missing ⟨t,e⟩) ⟨j,by omega,e⟩
  refine Or.inr (Or.inr ⟨up,by omega,by omega,add,⟨j,by omega,e,bound⟩,?_⟩)
  intro b
  obtain ⟨t,bt,x⟩:=bef (by omega)
  exact ⟨t,bt,by omega⟩

/-- An interval of missed outputs forces large values immediately before
every early index of the interval. -/
theorem missing_interval {f} (h : IsA362373 f) {L U t : ℕ} (pos : 0<L)
    (isolated : ∀ n, L≤n → n≤U → ¬hit f n) (lo : L≤t) (wide : L+t≤U) :
    U+t<f (t-1) := by
  have point:=isolated t lo (by omega)
  have unseen:¬used f t:=fun ⟨j,_,e⟩=>point ⟨j,e⟩
  have rule:=(h.2 t (by omega)).2 unseen
  have avoid (j : ℕ) : f j<L ∨ U<f j := by
    by_contra! b
    exact isolated (f j) b.1 b.2 ⟨j,rfl⟩
  rcases avoid (t-1) with small|large
  · rw [if_neg (by omega)] at rule
    rcases avoid t with e|e <;> omega
  by_contra! le
  have target:=isolated (f (t-1)-t) (by omega) (by omega)
  have allowed:∀ j, j<t → f j≠f (t-1)-t := fun j _ e=>target ⟨j,e⟩
  rw [if_pos ⟨by omega,allowed⟩] at rule
  exact target ⟨t,rule⟩

#print axioms missed_source
#print axioms missing_interval
end ResponseFlow
