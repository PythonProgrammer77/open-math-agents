import OMAReductions.R_Erdos839_erdos_839_parts_i_R2

/-! A quantitative obstruction to a positive-lower-density counterexample
for Erdős 839(i). In every residue class a valid sequence omits a positive
fraction of the integers. A density increment that exceeds this explicit
bound would rule out an eventual linear bound on the sequence. -/

open Finset Erdos839
open scoped Classical

namespace OMA.R_Erdos839_erdos_839_parts_i_R2_H2_R1

/-- Each fixed residue class has a quantitative supply of omitted integers.
Here B is the number of disjoint blocks of d+1 progression marks. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, (∀ n, 1 ≤ a n) → StrictMono a → SumOfConsecutiveFree a →
    ∀ d r B : ℕ, 0 < d → r < d →
      let K := d^2+1
      let H := (range (K*(r+B*(d^2+d))+1)).filter fun x => x%d=r ∧ x ∉ Set.range a
      B ≤ K*H.card

/-- The remaining density-increment problem. An eventual linear bound
forces a progression segment with fewer omissions than the block count. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, (∀ n, 1 ≤ a n) → StrictMono a → SumOfConsecutiveFree a →
    ∀ M N : ℕ, (∀ n ≥ N, a n < M*n) →
      ∃ d r B : ℕ, 0 < d ∧ r < d ∧
        let K := d^2+1
        let H := (range (K*(r+B*(d^2+d))+1)).filter fun x => x%d=r ∧ x ∉ Set.range a
        K*H.card < B

theorem main : H1 → H2 → OMA.R_Erdos839_erdos_839_parts_i_R2.H2 := by
  intro holes incr a hp hm hf M N
  by_contra! bounded
  obtain ⟨d,r,B,hd,hr,bad⟩ := incr a hp hm hf M N bounded
  exact (Nat.not_lt_of_ge (holes a hp hm hf d r B hd hr)) bad

end OMA.R_Erdos839_erdos_839_parts_i_R2_H2_R1
