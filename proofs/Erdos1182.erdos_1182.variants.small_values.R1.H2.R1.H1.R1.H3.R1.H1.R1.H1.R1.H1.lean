import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @PythonProgrammer77

/-! The order-nine complement mask is supplied by the parent reduction.
Classifying two outside vertices by their incidences with an independent
seven gives small certificates for the known finite Ramsey table. -/

namespace RamseyNine

open Finset

/-- Types zero to three record incidence with the two outside vertices.
Types four and five designate those two vertices themselves. -/
def anchorType (S T : Finset (Fin 7)) (v : Fin 7) : Fin 6 :=
  if v ∈ S then (if v ∈ T then 3 else 1) else (if v ∈ T then 2 else 0)

def vertexType (S T : Finset (Fin 7)) : Fin 7 ⊕ Bool → Fin 6
  | .inl i => anchorType S T i
  | .inr false => 4
  | .inr true => 5

def multiplicities (s t r : ℕ) : Fin 6 → ℕ :=
  ![7 - (s+t-r), s-r, t-r, r, 1, 1]

theorem vertexType_card (S T : Finset (Fin 7)) (c : Fin 6) :
    Fintype.card {i // vertexType S T i = c} =
      multiplicities S.card T.card (S ∩ T).card c := by
  have split : Fintype.card {i // vertexType S T i = c} =
      (univ.filter (fun i => anchorType S T i = c)).card +
      (if (4 : Fin 6) = c then 1 else 0) + (if (5 : Fin 6) = c then 1 else 0) := by
    rw [Fintype.card_subtype, card_filter, Fintype.sum_sum_type, card_filter]
    simp [vertexType, add_assoc, add_comm, add_left_comm]
    simp only [card_filter]
    congr 2
  rw [split]
  have zero : univ.filter (fun i => anchorType S T i = 0) = univ \ (S ∪ T) := by
    apply Finset.ext
    intro i
    simp only [mem_filter,mem_univ,true_and,mem_sdiff,mem_union]
    by_cases h : i ∈ S <;> by_cases h' : i ∈ T <;> simp [h,h',anchorType]
  have one : univ.filter (fun i => anchorType S T i = 1) = S \ T := by
    apply Finset.ext
    intro i
    simp only [mem_filter,mem_univ,true_and,mem_sdiff]
    by_cases h : i ∈ S <;> by_cases h' : i ∈ T <;> simp [h,h',anchorType]
  have two : univ.filter (fun i => anchorType S T i = 2) = T \ S := by
    apply Finset.ext
    intro i
    simp only [mem_filter,mem_univ,true_and,mem_sdiff]
    by_cases h : i ∈ S <;> by_cases h' : i ∈ T <;> simp [h,h',anchorType]
  have three : univ.filter (fun i => anchorType S T i = 3) = S ∩ T := by
    apply Finset.ext
    intro i
    simp only [mem_filter,mem_univ,true_and,mem_inter]
    by_cases h : i ∈ S <;> by_cases h' : i ∈ T <;> simp [h,h',anchorType]
  have four : univ.filter (fun i => anchorType S T i = 4) = ∅ := by
    apply Finset.ext
    intro i
    simp only [mem_filter,mem_univ,true_and,notMem_empty]
    by_cases h : i ∈ S <;> by_cases h' : i ∈ T <;> simp [h,h',anchorType]
  have five : univ.filter (fun i => anchorType S T i = 5) = ∅ := by
    apply Finset.ext
    intro i
    simp only [mem_filter,mem_univ,true_and,notMem_empty]
    by_cases h : i ∈ S <;> by_cases h' : i ∈ T <;> simp [h,h',anchorType]
  have uh := card_union_add_card_inter S T
  have ah := card_sdiff_add_card_inter S T
  have bh := card_sdiff_add_card_inter T S
  rw [inter_comm T S] at bh
  have zh := card_sdiff_add_card_eq_card (subset_univ (S ∪ T))
  simp only [card_univ,Fintype.card_fin] at zh
  fin_cases c <;> simp [multiplicities,zero,one,two,three,four,five] <;> omega

/-- Red edges on the chosen nine vertices can only run from an outside
vertex to one of its recorded neighbors or between the two outside vertices. -/
def permitted (e : Bool) (i j : Fin 6) : Bool :=
  (i == 4 && (j == 1 || j == 3)) || (j == 4 && (i == 1 || i == 3)) ||
  (i == 5 && (j == 2 || j == 3)) || (j == 5 && (i == 2 || i == 3)) ||
  (e && ((i == 4 && j == 5) || (i == 5 && j == 4)))

theorem edge_type (C : SimpleGraph (Fin 17)) [DecidableRel C.Adj]
    (b : (Fin 7 ⊕ Bool) ↪ Fin 17) (S T : Finset (Fin 7))
    (hi : ∀ i j, ¬ C.Adj (b (.inl i)) (b (.inl j)))
    (hS : ∀ i, i ∈ S ↔ C.Adj (b (.inr false)) (b (.inl i)))
    (hT : ∀ i, i ∈ T ↔ C.Adj (b (.inr true)) (b (.inl i)))
    (u v : Fin 7 ⊕ Bool) (h : C.Adj (b u) (b v)) :
    permitted (decide (C.Adj (b (.inr false)) (b (.inr true))))
      (vertexType S T u) (vertexType S T v) = true := by
  cases u with
  | inl i =>
    cases v with
    | inl j => exact (hi i j h).elim
    | inr j =>
      cases j with
      | false =>
        have hs := (hS i).mpr h.symm
        by_cases ht : i ∈ T <;> simp [vertexType,anchorType,permitted,hs,ht]
      | true =>
        have ht := (hT i).mpr h.symm
        by_cases hs : i ∈ S <;> simp [vertexType,anchorType,permitted,hs,ht]
  | inr i =>
    cases v with
    | inl j =>
      cases i with
      | false =>
        have hs := (hS j).mpr h
        by_cases ht : j ∈ T <;> simp [vertexType,anchorType,permitted,hs,ht]
      | true =>
        have ht := (hT j).mpr h
        by_cases hs : j ∈ S <;> simp [vertexType,anchorType,permitted,hs,ht]
    | inr j =>
      cases i <;> cases j
      · exact (C.loopless.irrefl _ h).elim
      · simp [vertexType,permitted,h]
      · simp [vertexType,permitted,h.symm]
      · exact (C.loopless.irrefl _ h).elim


/-- Admissible counts for the larger and smaller neighborhoods, their
intersection, and the edge joining the outside pair. -/
def admissible (s t r : ℕ) (e : Bool) : Prop :=
  (s ≤ 3 ∧ t ≤ 2 ∧ (s+t ≤ 4 ∨ 0 < r)) ∨
    (e = false ∧ ((s = 3 ∧ t = 3 ∧ r = 3) ∨ (s = 4 ∧ t ≤ 2 ∧ r = t)))

instance (s t r : ℕ) (e : Bool) : Decidable (admissible s t r e) := by
  unfold admissible
  infer_instance

/-- Rows assign incidence types to the nine vertices of the published
template. The following lemma verifies every multiplicity and every edge. -/
def assignment : ℕ → ℕ → ℕ → Fin 9 → Fin 6
  | 0, 0, 0 => ![4, 5, 0, 0, 0, 0, 0, 0, 0]
  | 0, 1, 0 => ![4, 5, 2, 0, 0, 0, 0, 0, 0]
  | 0, 2, 0 => ![4, 5, 2, 2, 0, 0, 0, 0, 0]
  | 1, 0, 0 => ![4, 5, 1, 0, 0, 0, 0, 0, 0]
  | 1, 1, 0 => ![4, 5, 1, 2, 0, 0, 0, 0, 0]
  | 1, 1, 1 => ![4, 5, 3, 0, 0, 0, 0, 0, 0]
  | 1, 2, 0 => ![4, 5, 2, 2, 1, 0, 0, 0, 0]
  | 1, 2, 1 => ![4, 5, 3, 2, 0, 0, 0, 0, 0]
  | 2, 0, 0 => ![4, 5, 1, 0, 1, 0, 0, 0, 0]
  | 2, 1, 0 => ![4, 5, 1, 2, 1, 0, 0, 0, 0]
  | 2, 1, 1 => ![4, 5, 3, 0, 1, 0, 0, 0, 0]
  | 2, 2, 0 => ![4, 1, 5, 2, 1, 2, 0, 0, 0]
  | 2, 2, 1 => ![4, 5, 3, 2, 1, 0, 0, 0, 0]
  | 2, 2, 2 => ![3, 4, 5, 3, 0, 0, 0, 0, 0]
  | 3, 0, 0 => ![5, 1, 4, 1, 0, 1, 0, 0, 0]
  | 3, 1, 0 => ![5, 1, 4, 1, 2, 1, 0, 0, 0]
  | 3, 1, 1 => ![5, 3, 4, 1, 0, 1, 0, 0, 0]
  | 3, 2, 1 => ![5, 3, 4, 1, 2, 1, 0, 0, 0]
  | 3, 2, 2 => ![3, 5, 4, 3, 0, 1, 0, 0, 0]
  | 3, 3, 3 => ![4, 3, 3, 5, 3, 0, 0, 0, 0]
  | 4, 0, 0 => ![1, 1, 4, 1, 5, 1, 0, 0, 0]
  | 4, 1, 1 => ![3, 1, 4, 1, 5, 1, 0, 0, 0]
  | 4, 2, 2 => ![3, 1, 4, 3, 5, 1, 0, 0, 0]
  | _, _, _ => fun _ => 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem checked_rows : ∀ (s : Fin 5) (t r : Fin 4) (e : Bool),
    r.val ≤ s.val → r.val ≤ t.val → admissible s.val t.val r.val e →
    (∀ c, Fintype.card {i // assignment s.val t.val r.val i = c} =
      multiplicities s.val t.val r.val c) ∧
    (∀ i j : Fin 9, i < j → (2251801971660822 : ℕ).testBit (i.val*9+j.val) = false →
      permitted e (assignment s.val t.val r.val i) (assignment s.val t.val r.val j) = false) := by
  decide

/-- Relabel the vertices by equivalences between the incidence classes.
The checked rows then exclude every forbidden edge of the given mask. -/
theorem extends_pair (C : SimpleGraph (Fin 17)) (b : (Fin 7 ⊕ Bool) ↪ Fin 17)
    (S T : Finset (Fin 7))
    (hi : ∀ i j, ¬ C.Adj (b (.inl i)) (b (.inl j)))
    (hS : ∀ i, i ∈ S ↔ C.Adj (b (.inr false)) (b (.inl i)))
    (hT : ∀ i, i ∈ T ↔ C.Adj (b (.inr true)) (b (.inl i)))
    (conditions : (S.card ≤ 3 ∧ T.card ≤ 2 ∧ (S.card+T.card ≤ 4 ∨ 0 < (S∩T).card)) ∨
      (¬ C.Adj (b (.inr false)) (b (.inr true)) ∧
        ((S.card = 3 ∧ T.card = 3 ∧ (S∩T).card = 3) ∨
         (S.card = 4 ∧ T.card ≤ 2 ∧ (S∩T).card = T.card)))) :
    ∃ f : Fin 9 ↪ Fin 17, ∀ i j, i < j →
      (2251801971660822 : ℕ).testBit (i.val*9+j.val) = false → ¬ C.Adj (f i) (f j) := by
  classical
  let e := decide (C.Adj (b (.inr false)) (b (.inr true)))
  have good : admissible S.card T.card (S∩T).card e := by
    rcases conditions with h | ⟨hne, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨by simp [e,hne],h⟩
  have sizes : S.card < 5 ∧ T.card < 4 := by
    rcases conditions with ⟨_,_,_⟩ | ⟨_,⟨_,_,_⟩ | ⟨_,_,_⟩⟩ <;> omega
  have hleft := card_le_card (inter_subset_left (s₁ := S) (s₂ := T))
  have hright := card_le_card (inter_subset_right (s₁ := S) (s₂ := T))
  obtain ⟨counts,edges⟩ := checked_rows ⟨S.card,sizes.1⟩ ⟨T.card,sizes.2⟩
    ⟨(S∩T).card,hright.trans_lt sizes.2⟩ e hleft hright good
  let row := assignment S.card T.card (S∩T).card
  let fibers (c : Fin 6) : {i // row i = c} ≃ {i // vertexType S T i = c} :=
    Fintype.equivOfCardEq ((counts c).trans (vertexType_card S T c).symm)
  let π := Equiv.ofFiberEquiv fibers
  have transfer (i : Fin 9) : vertexType S T (π i) = row i := Equiv.ofFiberEquiv_map fibers i
  refine ⟨π.toEmbedding.trans b,?_⟩
  intro i j hij hm adj
  have h := edge_type C b S T hi hS hT (π i) (π j) adj
  change permitted e (vertexType S T (π i)) (vertexType S T (π j)) = true at h
  rw [transfer i,transfer j] at h
  have forbid : permitted e (row i) (row j) = false := edges i j hij hm
  rw [forbid] at h
  contradiction

end RamseyNine

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
  rintro C ⟨b,S,T,hi,hS,hT,h⟩
  exact RamseyNine.extends_pair C b S T hi hS hT h
