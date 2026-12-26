import Mathlib

/-!
# Construct a simple graph with given triangle counts, MO 299522

An edge is stored once, with its smaller endpoint first. Search the interval
between the mandatory and possible edges. A branch can be discarded as
soon as either boundary rules out the target.
-/

namespace TriangleSearch
variable {n : ℕ}
abbrev Edge (n : ℕ) := Fin n × Fin n
abbrev Graph (n : ℕ) := Finset (Edge n)
abbrev Target (n : ℕ) := Fin n → ℕ

def edges (n : ℕ) : List (Edge n) :=
  (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter fun j => i < j).map fun j => (i,j)

lemma mem_edges (i j : Fin n) : (i,j) ∈ (edges n).toFinset ↔ i < j := by
  simp [edges]

abbrev adjacent (G : Graph n) (u v : Fin n) := (u,v) ∈ G ∨ (v,u) ∈ G

def triangles (G : Graph n) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun p : Edge n =>
    p.1 < p.2 ∧ i ≠ p.1 ∧ i ≠ p.2 ∧ adjacent G i p.1 ∧
      adjacent G i p.2 ∧ adjacent G p.1 p.2).card

lemma monotone {G H : Graph n} (h : G ⊆ H) (i : Fin n) :
    triangles G i ≤ triangles H i := by
  have adj (a b : Fin n) : adjacent G a b → adjacent H a b := Or.imp (@h _) (@h _)
  apply Finset.card_le_card
  intro p hp
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨h0,h1,h2,h3,adj _ _ h4,adj _ _ h5,adj _ _ h6⟩

variable (m : ℕ) (t : Target n)

def Solution (G : Graph n) : Prop :=
  (∀ i j, (i,j) ∈ G → i < j) ∧ G.card = m ∧ ∀ i, triangles G i = t i

abbrev viable (A H : Graph n) :=
  A.card ≤ m ∧ m ≤ H.card ∧ ∀ i, triangles A i ≤ t i ∧ t i ≤ triangles H i

def Possible (A : Graph n) (L : List (Edge n)) (G : Graph n) : Prop :=
  A ⊆ G ∧ G ⊆ A ∪ L.toFinset ∧ G.card = m ∧ ∀ i, triangles G i = t i

lemma necessary {A G : Graph n} {L : List (Edge n)} (h : Possible m t A L G) :
    viable m t A (A ∪ L.toFinset) := by
  obtain ⟨ha,hb,hm,ht⟩ := h
  refine ⟨hm ▸ Finset.card_le_card ha,hm ▸ Finset.card_le_card hb,fun i => ?_⟩
  rw [← ht i]
  exact ⟨monotone ha i,monotone hb i⟩

lemma split_iff (A G : Graph n) (e : Edge n) (L : List (Edge n)) :
    Possible m t A (e::L) G ↔
      Possible m t (insert e A) L G ∨ Possible m t A L G := by
  simp only [Possible,List.toFinset_cons]
  constructor
  · rintro ⟨ha,hb,hm,ht⟩
    by_cases he : e ∈ G
    · left
      refine ⟨Finset.insert_subset he ha,?_,hm,ht⟩
      simpa [Finset.insert_union,Finset.union_insert] using hb
    · right
      refine ⟨ha,?_,hm,ht⟩
      intro i hi
      have h := hb hi
      simp only [Finset.mem_union,Finset.mem_insert] at h ⊢
      exact h.imp_right (fun z => z.resolve_left (by rintro rfl; exact he hi))
  · rintro (⟨ha,hb,hm,ht⟩|⟨ha,hb,hm,ht⟩)
    · refine ⟨(Finset.subset_insert _ _).trans ha,?_,hm,ht⟩
      simpa [Finset.insert_union,Finset.union_insert] using hb
    · exact ⟨ha,hb.trans (Finset.union_subset_union (Finset.Subset.refl _)
        (Finset.subset_insert _ _)),hm,ht⟩

def search (A : Graph n) : List (Edge n) → Option (Graph n)
  | [] => if viable m t A A then some A else none
  | e::L =>
    if viable m t A (A ∪ (e::L).toFinset) then
      match search (insert e A) L with
      | some G => some G
      | none => search A L
    else none

def Correct (p : Graph n → Prop) : Option (Graph n) → Prop
  | some G => p G
  | none => ∀ G, ¬ p G

theorem search_correct (A : Graph n) (L : List (Edge n)) :
    Correct (Possible m t A L) (search m t A L) := by
  induction L generalizing A with
  | nil =>
    rw [search]
    split
    · rename_i h
      exact ⟨Finset.Subset.refl _,by simp,le_antisymm h.1 h.2.1,
        fun i => le_antisymm (h.2.2 i).1 (h.2.2 i).2⟩
    · rename_i h
      intro G hG
      exact h (by simpa using necessary m t hG)
  | cons e L ih =>
    rw [search]
    split
    · have hi := ih (insert e A)
      cases he : search m t (insert e A) L with
      | some G =>
        rw [he] at hi
        exact (split_iff m t A G e L).mpr (.inl hi)
      | none =>
        rw [he] at hi
        have ha := ih A
        cases hE : search m t A L with
        | some G =>
          rw [hE] at ha
          exact (split_iff m t A G e L).mpr (.inr ha)
        | none =>
          rw [hE] at ha
          intro G hG
          exact ((split_iff m t A G e L).mp hG).elim (hi G) (ha G)
    · rename_i h
      exact fun _ hG => h (necessary m t hG)

def solve : Option (Graph n) := search m t ∅ (edges n)

lemma initial (G : Graph n) : Possible m t ∅ (edges n) G ↔ Solution m t G := by
  simp only [Possible,Solution,Finset.empty_subset,true_and,Finset.empty_union]
  have e : G ⊆ (edges n).toFinset ↔ ∀ i j, (i,j) ∈ G → i < j := by
    constructor
    · exact fun h i j hij => (mem_edges i j).mp (h hij)
    · rintro h ⟨i,j⟩ hij
      exact (mem_edges i j).mpr (h i j hij)
  rw [e]

theorem correct : Correct (Solution m t) (solve m t) := by
  have hp : Possible m t ∅ (edges n) = Solution m t :=
    funext fun G => propext (initial m t G)
  rw [← hp]
  exact search_correct m t ∅ (edges n)

theorem construct (h : ∃ G, Solution m t G) :
    ∃ G, solve m t = some G ∧ Solution m t G := by
  have hc := correct m t
  cases e : solve m t with
  | some G => rw [e] at hc; exact ⟨G,rfl,hc⟩
  | none =>
    rw [e] at hc
    obtain ⟨G,hG⟩ := h
    exact (hc G hG).elim

theorem impossible : solve m t = none ↔ ¬∃ G, Solution m t G := by
  have hc := correct m t
  cases e : solve m t with
  | some G =>
    rw [e] at hc
    exact iff_of_false (by simp) (fun h => h ⟨G,hc⟩)
  | none =>
    rw [e] at hc
    exact iff_of_true rfl (by rintro ⟨G,h⟩; exact hc G h)

end TriangleSearch
