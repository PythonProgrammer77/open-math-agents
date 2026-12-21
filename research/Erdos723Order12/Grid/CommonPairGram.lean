import TernaryStructure

open Configuration Matrix
open scoped Classical

namespace SignedTwelve
variable {P L : Type} [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]
variable {I J : Type} [Fintype I] [Fintype J]

/-- Two independently chosen families of centered words annihilate one another's
    coordinate Gram matrices over the ternary field in an order-twelve plane. -/
theorem commonPointGrams (h : ProjectivePlane.order P L = 12)
    (X : Matrix I P K) (Y : Matrix J P K)
    (hx : ∀ i, X i ∈ kernel3 P L) (hy : ∀ j, Y j ∈ kernel3 P L) :
    (Xᵀ * X) * (Yᵀ * Y) = 0 := by
  have sub : kernel3 P L ≤ (dotForm P).orthogonal (kernel3 P L) := by
    rw [(ternary_spaces h).2.1]
    exact le_sup_left
  have xy : X * Yᵀ = 0 := by
    ext i j
    exact sub (hy j) _ (hx i)
  calc
    (Xᵀ * X) * (Yᵀ * Y) = Xᵀ * ((X * Yᵀ) * Y) := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [xy, Matrix.zero_mul, Matrix.mul_zero]

omit [Fintype L] [ProjectivePlane P L] [Fintype I] in
/-- Subtracting a common reference word centers any constant-syndrome family. -/
theorem centerForPointGram (F : Matrix I P K) (ref : P → K)
    (common : ∀ i, ternaryMatrix P L *ᵥ F i = ternaryMatrix P L *ᵥ ref) (i : I) :
    F i - ref ∈ kernel3 P L := by
  change ternaryMatrix P L *ᵥ (F i - ref) = 0
  rw [Matrix.mulVec_sub, common, sub_self]

#print axioms commonPointGrams
#print axioms centerForPointGram
end SignedTwelve
