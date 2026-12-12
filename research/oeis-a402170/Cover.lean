import Squares

namespace RectMatch
open OMA.S_oeis_a402170 Finset

/-- A necessary square-wide covering inequality for vertices lacking 2.
A separate bound is allowed for each of the two wings. -/
theorem hole_cover {S : ℕ → ℕ → ℕ} (h : IsSumArray S) (K : ℕ)
    (A B : Finset ℕ) (ha : ∀ n ∈ A, hole S K n) (hb : ∀ k ∈ B, hole S K k)
    (L R : ℕ → ℕ)
    (lo : ∀ n ∈ A, ∀ j, 0<j → j ≤ K → L j≤S n j)
    (ro : ∀ k ∈ B, ∀ i, 0 < i → i ≤ K → R i≤S k i) :
    A.card*B.card ≤ ∑ z ∈ (Ico 1 K).product (Ico 1 K),
      ((S z.1 z.2+3)-(L z.2+R z.1)) := by
  classical
  let T := (Ico 1 K).product (Ico 1 K)
  let E (z : ℕ×ℕ) := (A.product B).filter fun p =>
    z.1<p.1 ∧ z.2<p.2 ∧ 2+S z.1 z.2=S p.1 z.2+S p.2 z.1
  have inside : A.product B ⊆ T.biUnion E := by
    intro p hp
    obtain ⟨an,bk⟩ := Finset.mem_product.mp hp
    obtain ⟨i,hi,j,hj,pi,pj,_,_,eq⟩ := pair_witness h (ha _ an) (hb _ bk)
    apply Finset.mem_biUnion.mpr
    refine ⟨(i,j),Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨pi,lt_of_lt_of_le hi (ha _ an).2.1⟩,
      Finset.mem_Ico.mpr ⟨pj,lt_of_lt_of_le hj (hb _ bk).2.1⟩⟩,?_⟩
    exact Finset.mem_filter.mpr ⟨hp,hi,hj,eq⟩
  have local_bound (z : ℕ×ℕ) (hz : z∈T) : (E z).card≤(S z.1 z.2+3)-(L z.2+R z.1) := by
    obtain ⟨ai,bj⟩ := Finset.mem_product.mp hz
    obtain ⟨pi,ik⟩ := Finset.mem_Ico.mp ai
    obtain ⟨pj,jk⟩ := Finset.mem_Ico.mp bj
    have cap := capacity (v:=2) (L:=L z.2) (R:=R z.1) h pi pj (E z) (by
      intro p he
      obtain ⟨ap,_,_,eq⟩ := Finset.mem_filter.mp he
      obtain ⟨an,bk⟩ := Finset.mem_product.mp ap
      exact ⟨lo _ an _ pj jk.le,ro _ bk _ pi ik.le,eq⟩)
    simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using cap
  calc A.card*B.card = (A.product B).card := by simp
       _ ≤ (T.biUnion E).card := Finset.card_le_card inside
       _ ≤ ∑ z ∈ T, (E z).card := Finset.card_biUnion_le
       _ ≤ _ := Finset.sum_le_sum local_bound

#print axioms hole_cover
end RectMatch
