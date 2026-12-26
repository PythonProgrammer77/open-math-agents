import Mathlib

namespace CutTableau
open Matrix Finset
variable {I J R : Type*} [Fintype I] [DecidableEq I] [Fintype J] [CommRing R]

/-- Keep only intermediate levels with the required side of a cut. -/
def cut (A : I → J → R) (B : J → I → R) (P : I → J → Prop)
    [∀ i j, Decidable (P i j)] : Matrix I I R :=
  Matrix.of fun i j => ∑ h : J, (if P i h then A i h else 0) * B h j

def minorRows (B : J → I → R) (h : I → J) : Matrix I I R :=
  Matrix.of fun i j => B (h i) j

open scoped Classical in
theorem expansion (A : I → J → R) (B : J → I → R) (P : I → J → Prop)
    [∀ i j, Decidable (P i j)] :
    (cut A B P).det =
    ∑ h : I → J, if Function.Injective h ∧ (∀ i, P i (h i))
      then (∏ i, A i (h i)) * (minorRows B h).det else 0 := by
  let L := (Matrix.detRowAlternating (n := I) (R := R)).toMultilinearMap
  let W (i : I) (h : J) := if P i h then A i h else 0
  have row : cut A B P = Matrix.of (fun i => ∑ h : J, W i h • B h) := by
    ext i j
    simp only [cut, W, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [row]
  change L (fun i => ∑ h : J, W i h • B h) = _
  rw [L.map_sum (α := fun _ => J) (fun i h => W i h • B h)]
  apply sum_congr rfl
  intro h _
  rw [L.map_smul_univ (fun i => W i (h i)) (fun i => B (h i)), smul_eq_mul]
  change (∏ i, W i (h i)) * (minorRows B h).det = _
  by_cases ok : Function.Injective h ∧ ∀ i, P i (h i)
  · rw [if_pos ok]
    simp [W,ok.2]
  rw [if_neg ok]
  by_cases inj : Function.Injective h
  · have bad : ¬ ∀ i, P i (h i) := fun all => ok ⟨inj,all⟩
    obtain ⟨i, hi⟩ := not_forall.mp bad
    rw [prod_eq_zero (mem_univ i) (show W i (h i) = 0 by simp [W,hi]), zero_mul]
  · unfold Function.Injective at inj
    push Not at inj
    obtain ⟨i,j,e,ne⟩ := inj
    rw [det_zero_of_row_eq ne (show minorRows B h i = minorRows B h j by
      funext k; simp [minorRows,e]), mul_zero]

theorem threshold {n : ℕ} (shape μ : Fin n → ℕ) (r : Fin n) (h : μ r ≤ shape r) :
    shape r + (n-1-r.val) ≤ μ r + (n-1-r.val) ↔ μ r = shape r := by omega

end CutTableau
