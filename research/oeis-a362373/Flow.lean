import OMAStatements.S_oeis_a362373
namespace ResponseFlow
open OMA.S_oeis_a362373

def incoming (f : ℕ→ℕ) (n : ℕ) := (Finset.range n).filter (fun j=>f j=n)
def used (f : ℕ→ℕ) (n : ℕ) := ∃ i<n, f i=n
def hit (f : ℕ→ℕ) (n : ℕ) := ∃ i, f i=n

lemma responds {f} (h : IsA362373 f) {n : ℕ} (haveN : used f n) :
    f n=∑ i∈incoming f n, i := by
  obtain ⟨i,hi,eqn⟩ := haveN
  exact (h.2 n (by omega)).1 ⟨i,hi,eqn⟩

theorem single_return {f} (h : IsA362373 f) {k : ℕ} (up : k<f k)
    (unique : ∀ j<f k, f j=f k → j=k) : f (f k)=k := by
  have mem : used f (f k) := ⟨k,up,rfl⟩
  have inc : incoming f (f k)={k} := by
    ext j
    simp only [incoming,Finset.mem_filter,Finset.mem_range,Finset.mem_singleton]
    exact ⟨fun ⟨hj,eq⟩=>unique j hj eq,fun e=>by subst j;exact ⟨up,rfl⟩⟩
  rw [responds h mem,inc,Finset.sum_singleton]

theorem collision {f} (h : IsA362373 f) {k : ℕ} (up : k<f k)
    (noReturn : f (f k)≠k) : ∃ j<f k, f j=f k ∧ j≠k := by
  by_contra! fail
  exact noReturn (single_return h up fail)

theorem missing_descent {f} (h : IsA362373 f) {k : ℕ} (miss : ¬hit f k)
    (dn : f k<k) : k≤f (k-1) ∧ f k=f (k-1)-k ∧ ∀ j<k, f j≠f k := by
  have fresh : ¬used f k := fun ⟨j,_,e⟩=>miss ⟨j,e⟩
  have rule:=(h.2 k (by omega)).2 fresh
  split at rule
  · rename_i good
    exact ⟨good.1,rule,by rw [rule];exact good.2⟩
  · omega

theorem two_step {f} (h : IsA362373 f) {t k : ℕ} (low : f t=k+1) (large : k+1<t+1)
    (s₁ : ¬used f (t+1)) (s₂ : ¬used f (t+2))
    (vacant : ∀ j<t+2, f j≠k) : f (t+2)=k := by
  have A:=(h.2 (t+1) (by omega)).2 s₁
  have B:=(h.2 (t+2) (by omega)).2 s₂
  rw [show t+1-1=t by omega,low] at A
  rw [if_neg (by omega)] at A
  rw [show t+2-1=t+1 by omega,A] at B
  rw [if_pos ⟨by omega,by simpa [show k+1+(t+1)-(t+2)=k by omega] using vacant⟩] at B
  omega

#print axioms single_return
#print axioms collision
#print axioms missing_descent
#print axioms two_step
end ResponseFlow
