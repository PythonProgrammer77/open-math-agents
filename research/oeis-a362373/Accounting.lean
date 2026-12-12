import Flow
namespace ResponseFlow
open OMA.S_oeis_a362373

lemma paid {f} (h : IsA362373 f) {k : ℕ} (up : k<f k) :
    f (f k)=k+∑ i∈(incoming f (f k)).erase k,i := by
  have mem : k∈incoming f (f k) := by simp [incoming,up]
  rw [responds h ⟨k,up,rfl⟩]
  exact (Finset.add_sum_erase _ _ mem).symm

/-- Every competing preimage belongs to a finite interval bounded by the
excess of the return over the source index. -/
theorem collision_bound {f} (h : IsA362373 f) {k j : ℕ} (up : k<f k)
    (earlier : j<f k) (same : f j=f k) (other : j≠k) :
    0<j ∧ k+j≤f (f k) := by
  have mem : j∈(incoming f (f k)).erase k := by simp [incoming,earlier,same,other]
  have le := Finset.single_le_sum (s:=(incoming f (f k)).erase k) (f:=fun i:ℕ=>i) (fun i _=>Nat.zero_le i) mem
  have pos : 0<j := by
    by_contra! e
    have z : j=0 := by omega
    rw [z,h.1] at same
    omega
  have eqn:=paid h up
  exact ⟨pos,by omega⟩

def due (f : ℕ → ℕ) (n : ℕ) := ∑ i∈incoming f n,i

theorem due_eq (f : ℕ→ℕ) (n : ℕ) (h : IsA362373 f) :
    due f n=if (incoming f n).Nonempty then f n else 0 := by
  classical
  split
  next t =>
    obtain ⟨j,hj⟩:=t
    exact (responds h ⟨j,by simpa [incoming] using hj⟩).symm
  next t => simp [due,Finset.not_nonempty_iff_eq_empty.mp t]

theorem conservation (f : ℕ→ℕ) (N : ℕ) :
    ∑ n∈Finset.range N, due f n =
      ∑ i∈(Finset.range N).filter (fun i=>i<f i ∧ f i<N),i := by
  classical
  have expand (n : ℕ) (hn : n<N) :
      due f n = ∑ i∈Finset.range N, if i<n ∧ f i=n then i else 0 := by
    unfold due incoming
    rw [←Finset.sum_filter]
    congr 1
    ext a
    simp only [Finset.mem_filter,Finset.mem_range]
    constructor
    · rintro ⟨lo,eq⟩;exact ⟨by omega,lo,eq⟩
    · rintro ⟨_,lo,eq⟩;exact ⟨lo,eq⟩
  calc
    _ = ∑ n∈Finset.range N, ∑ i∈Finset.range N, if i<n ∧ f i=n then i else 0 :=
      Finset.sum_congr rfl (fun n hn=>expand n (Finset.mem_range.mp hn))
    _ = ∑ i∈Finset.range N, ∑ n∈Finset.range N, if i<n ∧ f i=n then i else 0 := Finset.sum_comm
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases paid : i<f i ∧ f i<N
      · rw [if_pos paid,Finset.sum_eq_single (f i)]
        · simp [paid.1]
        · intro b hb ne
          have : f i≠b := Ne.symm ne
          simp [this]
        · intro absent
          exact (absent (Finset.mem_range.mpr paid.2)).elim
      · rw [if_neg paid]
        apply Finset.sum_eq_zero
        intro n hn
        rw [if_neg]
        rintro ⟨lt,eq⟩
        exact paid ⟨eq ▸ lt,eq.symm ▸ Finset.mem_range.mp hn⟩

#print axioms conservation
#print axioms collision_bound
end ResponseFlow
