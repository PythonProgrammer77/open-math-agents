import Crossings

namespace RocheWalk
open OMA.S_oeis_a088643

/-- Append a successor of 0 to the terminal vertex to record the endpoint. -/
def arcs (x : ℕ) : List ℕ → List (ℕ × ℕ)
  | [] => [(x,0)]
  | y::ys => (x,y) :: arcs y ys

lemma arc_sources (x : ℕ) (vs : List ℕ) : (arcs x vs).map Prod.fst=x::vs := by
  induction vs generalizing x with
  | nil => rfl
  | cons v vs ih => simp [arcs,ih]

/-- Any later source adjacent to an earlier source is bounded by the successor
which was actually chosen at the earlier source. -/
theorem chord_order (n f : ℕ) (r : List ℕ) :
    (arcs r.getLast! (choices n f r)).Pairwise
      (fun e g => (e.1+g.1).Prime → g.1≤e.2) := by
  induction f generalizing r with
  | zero => simp [choices,arcs]
  | succ f ih =>
    cases e : next n r with
    | none => simp [choices,e,arcs]
    | some v =>
      have tail := ih (r++[v])
      rw [show (r++[v]).getLast! = v by simp] at tail
      simp only [choices,e,arcs,List.pairwise_cons]
      refine ⟨?_,tail⟩
      intro g hg hp
      have hgm : g.1 ∈ (arcs v (choices n f (r++[v]))).map Prod.fst := List.mem_map_of_mem hg
      rw [arc_sources,List.mem_cons] at hgm
      rcases hgm with H | H
      · exact H.le
      · obtain ⟨hn,_,hnr⟩:=fresh H
        by_contra! larger
        exact priority e larger hn (fun hm => hnr (List.mem_append_left _ hm)) hp

def compatible (e g : ℕ × ℕ) : Prop :=
  (e.1+g.1).Prime → g.1≤e.2 ∨ e.1≤g.2

lemma compatible_comm {e g : ℕ × ℕ} : compatible e g ↔ compatible g e := by
  unfold compatible
  rw [Nat.add_comm e.1 g.1,or_comm]

lemma symmetric_pairs {α : Type} {R : α → α → Prop}
    (swap : ∀ {a b}, R a b → R b a) {l : List α} (hl : l.Pairwise R) :
    ∀ a ∈ l, ∀ b ∈ l, a≠b → R a b := by
  induction l with
  | nil => simp
  | cons v l ih =>
    obtain ⟨head,tail⟩:=List.pairwise_cons.mp hl
    intro a ha b hb hne
    rcases List.mem_cons.mp ha with hax | hat
    · subst a
      rcases List.mem_cons.mp hb with hbx | hbt
      · exact (hne hbx.symm).elim
      · exact head _ hbt
    · rcases List.mem_cons.mp hb with hbx | hbt
      · subst b
        exact swap (head _ hat)
      · exact ih tail a hat b hbt hne

theorem row_compatible (n : ℕ) {e g : ℕ × ℕ}
    (he : e∈arcs n (row n).tail) (hg : g∈arcs n (row n).tail) (hd : e≠g) :
    compatible e g := by
  have hh := chord_order n n [n]
  have hp : (arcs n (row n).tail).Pairwise compatible := by
    simpa [row,build_eq] using hh.imp (S:=compatible) (fun h p => Or.inl (h p))
  exact symmetric_pairs (fun h => compatible_comm.mp h) hp e he g hg hd

#print axioms chord_order
#print axioms row_compatible
end RocheWalk
