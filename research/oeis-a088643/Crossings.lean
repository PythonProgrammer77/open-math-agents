import OMAStatements.S_oeis_a088643

namespace RocheWalk
open OMA.S_oeis_a088643

/-- The new entries appended to an existing prefix. -/
def choices (n : ℕ) : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | f+1, r => match next n r with
    | none => []
    | some v => v :: choices n f (r ++ [v])

theorem build_eq (n f : ℕ) (r : List ℕ) : build n f r = r ++ choices n f r := by
  induction f generalizing r with
  | zero => simp [build,choices]
  | succ f ih => cases e : next n r <;> simp [build,choices,e,ih,List.append_assoc]

lemma legal {n v : ℕ} {r : List ℕ} (e : next n r=some v) :
    v<n ∧ 1≤v ∧ v∉r ∧ (v+r.getLast!).Prime := by
  unfold next at e
  have hv:=List.mem_of_mem_head? (a:=v) (by rw [e];rfl)
  simpa only [List.mem_filter,List.mem_reverse,List.mem_range,decide_eq_true_eq] using hv

lemma priority {n v z : ℕ} {r : List ℕ} (e : next n r=some v)
    (h : v<z) (hn : z<n) (hz : z∉r) : ¬ (r.getLast!+z).Prime := by
  intro hp
  let good := fun x : ℕ => decide (1≤x ∧ x∉r ∧ (x+r.getLast!).Prime)
  let opts := (List.range n).reverse.filter good
  have eqh : opts.head? = some v := e
  have hz' : z∈opts := by
    simp only [opts, List.mem_filter,List.mem_reverse,List.mem_range,good,decide_eq_true_eq]
    exact ⟨hn,by omega,hz,Nat.add_comm _ _ ▸ hp⟩
  have sorted : opts.Pairwise (· > ·) := (List.pairwise_reverse.mpr List.pairwise_lt_range).filter _
  obtain ⟨tail,et⟩ := List.head?_eq_some_iff.mp eqh
  rw [et,List.pairwise_cons] at sorted
  rw [et,List.mem_cons] at hz'
  cases hz' with
  | inl eq => omega
  | inr mem => have := sorted.1 z mem; omega

lemma fresh {n f z : ℕ} {r : List ℕ} (hz : z∈choices n f r) :
    z<n ∧ 1≤z ∧ z∉r := by
  induction f generalizing r with
  | zero => simp [choices] at hz
  | succ f ih =>
    cases e : next n r with
    | none => simp [choices,e] at hz
    | some v =>
      simp only [choices,e,List.mem_cons] at hz
      rcases hz with rfl | hz
      · have a:=legal e;exact ⟨a.1,a.2.1,a.2.2.1⟩
      · obtain ⟨a,b,c⟩:=ih hz
        exact ⟨a,b,fun h => c (List.mem_append_left _ h)⟩

/-- Sources of steps from above h to a number at most h, in chronological order. -/
def exits (h atVertex : ℕ) : List ℕ → List ℕ
  | [] => []
  | v::vs => if h<atVertex ∧ v≤h then atVertex :: exits h v vs else exits h v vs

lemma exit_member {h x z : ℕ} {vs : List ℕ} (hz : z∈exits h x vs) :
    h<z ∧ (z=x ∨ z∈vs) := by
  induction vs generalizing x with
  | nil => simp [exits] at hz
  | cons v vs ih =>
    simp only [exits] at hz
    split at hz <;> rename_i hx
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨hx.1,Or.inl rfl⟩
      · have e:=ih hz; exact ⟨e.1,Or.inr (List.mem_cons.mpr e.2)⟩
    · have e:=ih hz; exact ⟨e.1,Or.inr (List.mem_cons.mpr e.2)⟩

/-- Across any horizontal threshold, no two downward exits can be joined by
an edge of the prime-sum graph. -/
theorem exits_independent (n f h : ℕ) (r : List ℕ) :
    (exits h r.getLast! (choices n f r)).Pairwise (fun x z => ¬ (x+z).Prime) := by
  induction f generalizing r with
  | zero => simp [choices,exits]
  | succ f ih =>
    cases e : next n r with
    | none => simp [choices,e,exits]
    | some v =>
      have tail := ih (r++[v])
      rw [show (r++[v]).getLast! = v by simp] at tail
      simp only [choices,e,exits]; split
      · rename_i hv
        refine List.pairwise_cons.mpr ⟨?_,tail⟩
        intro z hz
        obtain ⟨hg,he⟩:=exit_member hz
        have hz' : z∈choices n f (r++[v]) := he.resolve_left (by omega)
        obtain ⟨hn,_,hnr⟩:=fresh hz'
        exact priority e (by omega) hn (fun hm => hnr (List.mem_append_left _ hm))
      · exact tail

theorem row_exits_independent (n h : ℕ) :
    (exits h n (row n).tail).Pairwise (fun x z => ¬ (x+z).Prime) := by
  simpa [row,build_eq] using exits_independent n n h [n]

#print axioms row_exits_independent
end RocheWalk
