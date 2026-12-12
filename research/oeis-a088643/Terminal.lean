import Chords
namespace RocheWalk
open OMA.S_oeis_a088643

/-- Stopping proof from the existing A088643 reduction R3 by chuyeow. -/
lemma legal_next {n m : ℕ} {r : List ℕ} (h : next n r = some m) :
    m < n ∧ 1 ≤ m ∧ m ∉ r ∧ (m+r.getLast!).Prime := by
  unfold next at h
  have hm := List.mem_filter.mp (List.mem_of_head? h)
  simpa using hm

/-- The fuel in the OEIS definition suffices to reach a genuine stopping point. -/
lemma stopped_of_remaining_le (n f : ℕ) (r : List ℕ)
    (hsize : ((Finset.range n) \ r.toFinset).card ≤ f) :
    next n (build n f r) = none := by
  induction f generalizing r with
  | zero =>
    change next n r = none
    cases h : next n r with
    | none => rfl
    | some z =>
      obtain ⟨hlt,_,hz,_⟩ := legal_next h
      have hm : z ∈ (Finset.range n) \ r.toFinset := by simp [hlt,hz]
      have := Finset.card_pos.mpr ⟨z,hm⟩
      omega
  | succ f ih =>
    simp only [build]
    cases h : next n r with
    | none => exact h
    | some z =>
      obtain ⟨hlt,_,hz,_⟩ := legal_next h
      have hm : z ∈ (Finset.range n) \ r.toFinset := by simp [hlt,hz]
      have remove : Finset.range n \ (r++[z]).toFinset =
          ((Finset.range n) \ r.toFinset).erase z := by
        ext a
        simp [and_left_comm]
      apply ih
      rw [remove, Finset.card_erase_of_mem hm]
      omega

theorem row_stopped (n : ℕ) : next n (row n) = none := by
  apply stopped_of_remaining_le
  exact (Finset.card_le_card Finset.sdiff_subset).trans_eq (Finset.card_range n)

lemma add_current {n f : ℕ} {r : List ℕ} {u : ℕ} (h : u∈r) : u∈build n f r := by
  rw [build_eq]; exact List.mem_append_left _ h

lemma first_in_row (n : ℕ) : n ∈ row n := add_current (by simp)

lemma stopped_mem {n z : ℕ} (hz : 1≤z) (hzn : z≤n) (hp : ((row n).getLast!+z).Prime) :
    z∈row n := by
  by_cases e : z=n
  · exact e ▸ first_in_row n
  by_contra hm
  have h := row_stopped n
  unfold next at h
  have empty:=List.head?_eq_none_iff.mp h
  have inside : z∈(List.range n).reverse.filter (fun m => decide (1 ≤ m ∧ m ∉ row n ∧ (m + (row n).getLast!).Prime)) := by
    simp only [List.mem_filter,List.mem_reverse,List.mem_range,decide_eq_true_eq]
    exact ⟨by omega,hz,hm,Nat.add_comm _ _ ▸ hp⟩
  exact (List.eq_nil_iff_forall_not_mem.mp empty) z inside

lemma arc_last (x : ℕ) (vs : List ℕ) : (((x::vs).getLast!),0) ∈ arcs x vs := by
  induction vs generalizing x with
  | nil => simp [arcs]
  | cons v vs ih => simpa [arcs] using Or.inr (ih v) (a:=((x::v::vs).getLast!,0)=(x,v))

lemma row_last_arc (n : ℕ) : ((row n).getLast!,0)∈arcs n (row n).tail := by
  simpa [row,build_eq] using arc_last n (choices n n [n])

lemma target_list (x : ℕ) (vs : List ℕ) : (arcs x vs).map Prod.snd=vs++[0] := by
  induction vs generalizing x with
  | nil => rfl
  | cons v vs ih => simp [arcs,ih]

lemma fresh_nodup (n f : ℕ) (r : List ℕ) : (choices n f r).Nodup := by
  induction f generalizing r with
  | zero => simp [choices]
  | succ f ih => cases h : next n r with
    | none => simp [choices,h]
    | some v =>
      simp only [choices,h,List.nodup_cons];refine ⟨?_,ih _⟩
      intro H;exact (fresh H).2.2 (by simp)

lemma targets_nodup (n : ℕ) : ((arcs n (row n).tail).map Prod.snd).Nodup := by
  rw [target_list];simp only [row,build_eq,List.singleton_append,List.tail_cons]
  rw [List.nodup_append];refine ⟨fresh_nodup ..,by simp,?_⟩
  intro z hz; simp only [List.mem_singleton]; have := (fresh hz).2.1;omega

lemma arc_for_source {n x : ℕ} (hx : x∈row n) : ∃ e∈arcs n (row n).tail, e.1=x := by
  have e : x ∈ (arcs n (row n).tail).map Prod.fst := by
    rw [arc_sources]; simpa [row,build_eq] using hx
  exact List.mem_map.mp e

theorem terminal_neighbor_successor {n x : ℕ} (hx : 1≤x) (hxn : x≤n)
    (hp : ((row n).getLast!+x).Prime) (hne : x≠(row n).getLast!) :
    ∃ y, (x,y)∈arcs n (row n).tail ∧ (row n).getLast!≤y := by
  obtain ⟨⟨z,y⟩,h,eq⟩:=arc_for_source (stopped_mem hx hxn hp)
  change z=x at eq;subst z
  have H:=row_compatible n h (row_last_arc n) (by intro h; exact hne (congrArg Prod.fst h))
  rcases H (Nat.add_comm _ _ ▸ hp) with big | zero
  · exact ⟨y,h,big⟩
  · change x≤0 at zero;omega

#print axioms terminal_neighbor_successor
end RocheWalk
