import Terminal
namespace RocheWalk
open OMA.S_oeis_a088643

lemma arc_legal_absent (n f : ℕ) (r : List ℕ) {u : ℕ} (hun : u<n)
    (missing : u∉build n f r) {x y : ℕ} (he : (x,y)∈arcs r.getLast! (choices n f r))
    (hy : y≠0) : y<n ∧ (x+y).Prime ∧ ((x+u).Prime → u<y) := by
  induction f generalizing r x y with
  | zero => simp [choices,arcs] at he;exact (hy he.2).elim
  | succ f ih =>
    cases e : next n r with
    | none => simp [choices,e,arcs] at he;exact (hy he.2).elim
    | some v =>
      simp only [choices,e,arcs,List.mem_cons] at he
      rcases he with eql | later
      · obtain ⟨rfl,rfl⟩:=Prod.mk.inj eql
        have A:=legal e
        refine ⟨A.1,Nat.add_comm _ _ ▸ A.2.2.2,?_⟩
        intro prime
        have un : u∉r := fun h => missing (add_current h)
        have uv : u≠y := by
          rintro rfl
          apply missing
          simp [build_eq,choices,e]
        by_contra! H
        exact priority e (by omega) hun un prime
      · have H : u∉build n f (r++[v]) := by simpa [build,e] using missing
        apply ih (r++[v]) H _ hy
        simpa using later

/-- An integral matching constraint on any set of neighbors of the terminal
vertex. If u were missing, common neighbors of t and u require targets both
at least t and strictly above u. Every target must also be a prime neighbor
of its own source and every target is used at most once. -/
theorem joint_terminal_matching (n u : ℕ) (hun : u<n) (missing : u∉row n)
    (positive : 0<(row n).getLast!) (S : Finset ℕ)
    (hs : ∀ x∈S, 1≤x ∧ x≤n ∧ x≠(row n).getLast! ∧ ((row n).getLast!+x).Prime) :
    ∃ f : ℕ → ℕ, Set.InjOn f (↑S : Set ℕ) ∧
      ∀ x∈S, (row n).getLast!≤f x ∧ f x<n ∧ (x+f x).Prime ∧ ((x+u).Prime → u<f x) := by
  classical
  have W : ∀ x∈S, ∃ y, (x,y)∈arcs n (row n).tail ∧ (row n).getLast!≤y := by
    intro x hx
    obtain ⟨a,b,c,d⟩:=hs x hx
    exact terminal_neighbor_successor a b d c
  let f := fun x => if h:x∈S then (W x h).choose else 0
  have F (x) (hx : x∈S) : (x,f x)∈arcs n (row n).tail ∧ (row n).getLast!≤f x := by
    simp only [f,dif_pos hx];exact (W x hx).choose_spec
  refine ⟨f,?_,?_⟩
  · intro a ha b hb H
    have eq:=List.inj_on_of_nodup_map (targets_nodup n) (F a ha).1 (F b hb).1 H
    exact congrArg Prod.fst eq
  · intro x hx
    obtain ⟨h,ge⟩:=F x hx
    have ar : (x,f x)∈arcs [n].getLast! (choices n n [n]) := by simpa [row,build_eq] using h
    have L:=arc_legal_absent n n [n] hun missing ar (by omega)
    exact ⟨ge,L⟩

def available (n t u : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (Finset.Ico t n).filter (fun y => ∃ x∈S, (x+y).Prime ∧ ((x+u).Prime → u<y))

theorem terminal_hall (n u : ℕ) (hun : u<n) (missing : u∉row n)
    (positive : 0<(row n).getLast!) (S : Finset ℕ)
    (hs : ∀ x∈S, 1≤x ∧ x≤n ∧ x≠(row n).getLast! ∧ ((row n).getLast!+x).Prime) :
    S.card≤(available n (row n).getLast! u S).card := by
  obtain ⟨f,inj,H⟩:=joint_terminal_matching n u hun missing positive S hs
  apply Finset.card_le_card_of_injOn f _ inj
  intro x hx
  obtain ⟨ge,lt,pr,miss⟩:=H x hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨ge,lt⟩,x,hx,pr,miss⟩

#print axioms joint_terminal_matching
#print axioms terminal_hall
end RocheWalk
