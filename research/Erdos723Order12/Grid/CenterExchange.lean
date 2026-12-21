import SignedPlane

namespace SignedTwelve
open Configuration Finset
open scoped Classical
variable {P L : Type} [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]

/-- Exchange two evaluations by adding a signed line difference. -/
noncomputable def centerMove (o p : P) (a b : L) (f : P → ℤ) (z : P) : ℤ :=
  f z + (f p-f o)*(block a z - block b z)

theorem centerMoveSyndrome (ord : ProjectivePlane.order P L = 12) (o p : P)
    (a b : L) (f : P → ℤ) (k : L) :
    lineSum (centerMove o p a b f) k % 3 = lineSum f k % 3 := by
  change lineSum (fun z => f z + (f p-f o)*(block a z-block b z)) k % 3 = _
  rw [lsum_add, lsum_mul, lsum_sub, block_meets ord, block_meets ord]
  split_ifs <;> simp [Int.add_emod, Int.mul_emod]
  omega

omit [Fintype P] [Fintype L] [ProjectivePlane P L] in
theorem centerMoveInvolution (o p : P) (a b : L) (f : P → ℤ)
    (oa : o ∈ a) (ob : o ∉ b) (pa : p ∉ a) (pb : p ∈ b) :
    centerMove o p a b f o = f p ∧ centerMove o p a b f p = f o ∧
      centerMove o p a b (centerMove o p a b f) = f := by
  have oeq : centerMove o p a b f o = f p := by simp [centerMove,block,oa,ob]
  have peq : centerMove o p a b f p = f o := by simp [centerMove,block,pa,pb]
  refine ⟨oeq,peq,?_⟩
  funext z
  change centerMove o p a b f z +
    (centerMove o p a b f p-centerMove o p a b f o)*(block a z-block b z) = f z
  rw [peq,oeq]; unfold centerMove; ring

#print axioms centerMoveSyndrome
#print axioms centerMoveInvolution
end SignedTwelve
