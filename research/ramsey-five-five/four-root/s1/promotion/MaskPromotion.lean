module
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic

public section
namespace RamseyMaskPromotion

variable {I V : Type*} [Fintype I] [DecidableEq V]

/-- The bits of a contact column. A row gives the vertices having that bit. -/
noncomputable def mask (R : I → Finset V) (v : V) : Finset I := by
  classical exact Finset.univ.filter (fun i => v ∈ R i)

private theorem mem_mask (R : I → Finset V) (i : I) (v : V) :
    i ∈ mask R v ↔ v ∈ R i := by classical simp [mask]

/-- Add bits only in columns that already have at least two. This reaches all
prescribed row sizes, preserves each singleton column, and only shrinks the
number of columns omitted from any two specified rows. -/
theorem promote (R : I → Finset V) (M : Finset V) (target : I → Nat)
    (lower : ∀ i, (R i).card ≤ target i) (capacity : ∀ i, target i ≤ M.card)
    (multi : ∀ v ∈ M, 2 ≤ (mask R v).card) :
    ∃ R' : I → Finset V,
      (∀ i, R i ⊆ R' i ∧ R' i ⊆ R i ∪ M ∧ (R' i).card = target i) ∧
      (∀ i v, mask R' v = {i} ↔ mask R v = {i}) ∧
      (∀ i j (B : Finset V), (B.filter (fun v => v ∉ R' i ∧ v ∉ R' j)).card ≤
        (B.filter (fun v => v ∉ R i ∧ v ∉ R j)).card) := by
  classical
  have possible (i : I) : ∃ X ⊆ M \ R i, X.card = target i - (R i).card := by
    apply Finset.exists_subset_card_eq
    exact (Nat.sub_le_sub_right (capacity i) _).trans (Finset.le_card_sdiff (R i) M)
  choose X avail count using possible
  let R' : I → Finset V := fun i => R i ∪ X i
  have grows (i : I) : R i ⊆ R' i := Finset.subset_union_left
  have stays (i : I) : R' i ⊆ R i ∪ M := by
    intro v hv
    rcases Finset.mem_union.mp hv with h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mp (avail i h)).1
  refine ⟨R', ?_, ?_, ?_⟩
  · intro i
    have disj : Disjoint (R i) (X i) := Finset.disjoint_left.mpr
      (fun _ a b => (Finset.mem_sdiff.mp (avail i b)).2 a)
    refine ⟨grows i, stays i, ?_⟩
    change (R i ∪ X i).card = _
    rw [Finset.card_union_of_disjoint disj, count i]
    have := lower i
    omega
  · intro i v
    by_cases h : v ∈ M
    · have inc : mask R v ⊆ mask R' v := by
        intro j hj
        exact (mem_mask _ _ _).mpr (grows j ((mem_mask _ _ _).mp hj))
      have old := multi v h
      have new := old.trans (Finset.card_le_card inc)
      constructor
      · intro singleton
        rw [singleton, Finset.card_singleton] at new
        omega
      · intro singleton
        rw [singleton, Finset.card_singleton] at old
        omega
    · have same : mask R' v = mask R v := by
        ext j
        rw [mem_mask, mem_mask]
        exact ⟨fun hv => (Finset.mem_union.mp (stays j hv)).resolve_right h, fun hv => grows j hv⟩
      rw [same]
  · intro i j B
    apply Finset.card_le_card
    intro v hv
    obtain ⟨inB, hi, hj⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨inB, fun x => hi (grows i x), fun x => hj (grows j x)⟩

/-- Among the 22 outside vertices at least ten have more than one bit.
At a high root, a row promoted to ambient red degree 21 needs at most ten. -/
theorem adequate_capacity (singles multiple h d row : Nat)
    (cover : singles + multiple = 22) (cap : singles ≤ 12)
    (heavy : 10 ≤ h) (degree : 1+h+row=d) (low : d≤21) :
    row ≤ 20-h ∧ 20-h ≤ multiple := by omega

/-- A shrinking book preserves both the light/heavy matching condition and
the two opposite-tip bounds, whose singleton terms do not change. -/
theorem inherited_caps (c' c s₁ s₂ : Nat) (drop : c' ≤ c)
    (maxBook : c ≤ 13) (tipOne : c ≤ 10+s₁) (tipTwo : c ≤ 10+s₂) :
    c' ≤ 13 ∧ c' ≤ 10+s₁ ∧ c' ≤ 10+s₂ ∧ (10 ≤ c' → 10 ≤ c) := by omega

/-- Incidence corollaries if the only global red degrees are 20 and 21. -/
theorem degree_classes (r k : Nat) (order : k+2*r=43) (budget : 2*k≤r) :
    36 ≤ 2*r ∧ k≤7 := by omega

theorem low_neighbor_count (k r b s : Nat) (order : k+2*r=43)
    (degree : b+s=20) (reserve : s+2≤r) : k+1≤2*b := by omega

#print axioms promote
#print axioms adequate_capacity
#print axioms inherited_caps
#print axioms degree_classes
#print axioms low_neighbor_count
end RamseyMaskPromotion
