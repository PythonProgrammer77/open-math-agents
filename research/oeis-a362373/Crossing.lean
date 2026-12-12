import Budget
namespace ResponseFlow
open OMA.S_oeis_a362373

/-- The first index at which the sequence reaches or exceeds L occurs by L. -/
lemma crosses_by {f} (h : IsA362373 f) {L : ℕ} (p : 0<L) :
    ∃ t≤L, L≤f t := by
  by_contra! fail
  have prev:=fail (L-1) (by omega)
  have atL:=fail L le_rfl
  have fresh : ¬used f L := by
    rintro ⟨i,lt,e⟩
    have:=fail i (by omega)
    omega
  have move:=(h.2 L p).2 fresh
  rw [if_neg (by omega)] at move
  omega

/-- The value of the first crossing is at most the larger of the ordinary
addition bound and the sharp response budget used here. -/
theorem first_crossing {f} (h : IsA362373 f) {L : ℕ} (p : 0<L) :
    ∃ t≤L, L≤f t ∧ (∀ s<t, f s<L) ∧
      (f t≤2*L-1 ∨ 3*f t≤(L-1)^2) := by
  classical
  obtain ⟨m,ml,up⟩:=crosses_by h p
  have ex : ∃ t,L≤f t := ⟨m,up⟩
  let t:=Nat.find ex
  have lt : L≤f t:=Nat.find_spec ex
  have small : ∀ s<t, f s<L := fun s hs=>Nat.lt_of_not_ge (Nat.find_min ex hs)
  have le : t≤L:=le_trans (Nat.find_min' ex up) ml
  have tz : 0<t := by
    by_contra! bound
    have z:t=0:=by omega
    rw [z,h.1] at lt
    omega
  refine ⟨t,le,lt,small,?_⟩
  by_cases seen:used f t
  · right
    obtain ⟨i,hi,e⟩:=seen
    have before:=small i hi
    have b:=response_square h t
    have eq : f t=due f t := responds h ⟨i,hi,e⟩
    rw [← eq] at b
    exact le_trans b (Nat.pow_le_pow_left (by omega) 2)
  · left
    have before:=small (t-1) (by omega)
    have move:=(h.2 t tz).2 seen
    split at move <;> omega

#print axioms first_crossing
end ResponseFlow
