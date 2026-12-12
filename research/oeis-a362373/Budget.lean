import Obstruction
namespace ResponseFlow
open OMA.S_oeis_a362373
open Finset

lemma previous_outside {f} (h : IsA362373 f) {i n : ℕ} (p : i < n) (val : f i=n)
    (silent : ¬used f i) : 0 < i ∧ f (i-1) ≠ n := by
  have pos : 0 < i := by
    by_contra! z
    have e : i=0 := by omega
    rw [e,h.1] at val
    omega
  have e:=(h.2 i pos).2 silent
  refine ⟨pos,?_⟩
  intro prev
  rw [prev,val] at e
  split at e <;> omega

/-- A triggered index pays its response in earlier sources. For a set
of outputs B, those charges occupy distinct source indices. -/
lemma batch_budget {f} (h : IsA362373 f) {n : ℕ} (B : Finset ℕ)
    (inside : ∀ i∈B, i < n ∧ used f i) :
    ∑ i∈B, f i ≤ ∑ j∈(range n).filter (fun j=>f j≠n),j := by
  classical
  have row (i : ℕ) (hi : i∈B) : f i=∑ j∈range n, if j < i ∧ f j=i then j else 0 := by
    rw [responds h (inside i hi).2,←Finset.sum_filter]
    congr 1
    ext j
    simp only [incoming,mem_filter,mem_range]
    have := (inside i hi).1
    constructor
    · rintro ⟨l,v⟩;exact ⟨by omega,l,v⟩
    · exact fun ⟨_,l,v⟩=>⟨l,v⟩
  calc
    _ = ∑ i∈B, ∑ j∈range n, if j < i ∧ f j=i then j else 0 :=
      sum_congr rfl row
    _ = ∑ j∈range n, ∑ i∈B, if j < i ∧ f j=i then j else 0 := sum_comm
    _ ≤ _ := by
      rw [sum_filter]
      apply sum_le_sum
      intro j hj
      by_cases ok : f j ∈ B ∧ j < f j
      · have fj:= (inside _ ok.1).1
        rw [if_pos (by omega),sum_eq_single (f j)]
        · simp [ok.2]
        · intro i hi ne
          simp [Ne.symm ne]
        · intro no
          exact (no ok.1).elim
      · have zero : ∑ i∈B, (if j < i ∧ f j=i then j else 0)=0 := by
          apply sum_eq_zero
          intro i hi
          rw [if_neg]
          rintro ⟨lt,rfl⟩
          exact ok ⟨hi,lt⟩
        rw [zero]
        exact Nat.zero_le _

theorem response_square {f} (h : IsA362373 f) (n : ℕ) : 3*due f n ≤ n^2 := by
  classical
  let A:=incoming f n
  let B:=A.filter (fun i=>used f i)
  let C:=A.filter (fun i=>¬used f i)
  let D:=(range n).filter (fun j=>f j≠n)
  have bmem {i : ℕ} (hi : i∈B) : i < n ∧ f i=n ∧ used f i := by
    simpa [B,A,incoming, and_assoc] using hi
  have cmem {i : ℕ} (hi : i∈C) : i < n ∧ f i=n ∧ ¬used f i := by
    simpa [C,A,incoming,and_assoc] using hi
  have bcost : ∑ i∈B,i ≤ ∑ j∈D,j := by
    exact le_trans (sum_le_sum fun i hi=>by obtain ⟨p,e,_⟩:=bmem hi;exact le_of_lt (e ▸ p))
      (batch_budget h B (fun i hi=>⟨(bmem hi).1,(bmem hi).2.2⟩))
  have prev {i : ℕ} (hi : i∈C) : 0 < i ∧ i-1∈D := by
    obtain ⟨p,e,s⟩:=cmem hi
    obtain ⟨q,ne⟩:=previous_outside h p e s
    exact ⟨q,by simp [D,ne,show i-1 < n by omega]⟩
  have inj : Set.InjOn (fun i:ℕ=>i-1) C := by
    intro i hi j hj e
    have := (prev hi).1
    have := (prev hj).1
    dsimp at e;omega
  have prevsum : ∑ i∈C, (i-1) ≤ ∑ j∈D,j := by
    calc
      _ = ∑ j∈C.image (fun i:ℕ=>i-1),j := (sum_image inj).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (by
        intro j hj
        obtain ⟨i,hi,rfl⟩:=mem_image.mp hj
        exact (prev hi).2) (by intros;omega)
  have csum : ∑ i∈C,i = (∑ i∈C,(i-1))+C.card := by
    calc
      _ = ∑ i∈C, ((i-1)+1) := sum_congr rfl (fun i hi=>by have :=(prev hi).1;omega)
      _ = _ := by simp [sum_add_distrib]
  have ccard : C.card ≤ n := by
    calc
      _ ≤ (range n).card := card_le_card (by intro i hi;exact mem_range.mpr (cmem hi).1)
      _ = _ := card_range _
  have part : (∑ i∈B,i)+(∑ i∈C,i)=due f n := by
    exact sum_filter_add_sum_filter_not A (fun i=>used f i) (fun i=>i)
  have all : due f n+(∑ i∈D,i)=∑ i∈range n,i :=
    sum_filter_add_sum_filter_not (range n) (fun i=>f i=n) (fun i=>i)
  have tri := Finset.sum_range_id_mul_two n
  have id : n*(n-1)+n=n^2 := by cases n <;> simp [Nat.succ_sub_one] <;> ring
  omega

#print axioms response_square
end ResponseFlow
