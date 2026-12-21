import TernaryStructure

open Matrix Module
open scoped Matrix
namespace SignedTwelve.SubsetComplement

variable {P L S : Type} [Fintype P] [Fintype L] [Fintype S]

omit [Fintype P] [Fintype S] in
/-- Read the coordinates named by idx from an actual element of the row space. -/
noncomputable def readRows (A : Matrix L P K) (idx : S → P) :
    LinearMap.range Aᵀ.mulVecLin →ₗ[K] (S → K) where
  toFun v i := v.val (idx i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- With idx an inclusion of a subset, the two kernels are the shortening of the
point kernel on that subset and the shortening of the row space on its complement. -/
theorem shortening_dimensions (A : Matrix L P K) (idx : S → P) :
    A.rank + finrank K (LinearMap.ker (A.submatrix id idx).mulVecLin) =
      Fintype.card S + finrank K (LinearMap.ker (readRows A idx)) := by
  let B := A.submatrix id idx
  have hr : LinearMap.range (readRows A idx) = LinearMap.range Bᵀ.mulVecLin := by
    ext y
    constructor
    · rintro ⟨⟨_, z, rfl⟩, rfl⟩
      exact ⟨z, rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨⟨_, z, rfl⟩, rfl⟩
  have col := B.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at col
  change B.rank + finrank K (LinearMap.ker B.mulVecLin) = Fintype.card S at col
  have row := (readRows A idx).finrank_range_add_finrank_ker
  rw [hr] at row
  change Bᵀ.rank + finrank K (LinearMap.ker (readRows A idx)) = Aᵀ.rank at row
  rw [Matrix.rank_transpose, Matrix.rank_transpose] at row
  change A.rank + finrank K (LinearMap.ker B.mulVecLin) = _
  omega

theorem plane_shortening_dimensions [Membership P L] [Configuration.ProjectivePlane P L]
    (h : Configuration.ProjectivePlane.order P L = 12) (idx : S → P) :
    let A := ternaryMatrix P L
    79 + finrank K (LinearMap.ker (A.submatrix id idx).mulVecLin) =
      Fintype.card S + finrank K (LinearMap.ker (readRows A idx)) := by
  simpa only [(ternary_rank h).1] using shortening_dimensions (ternaryMatrix P L) idx

#print axioms shortening_dimensions
#print axioms plane_shortening_dimensions
end SignedTwelve.SubsetComplement
