import SignedPlane

namespace SignedTwelve
open Configuration Finset
open scoped Classical
variable {P L : Type} [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]

/-- Integral line coefficients of a balanced kernel word of squared norm twenty-four. -/
theorem balancedKernelEnergy (ord : ProjectivePlane.order P L = 12) (x : P → ℤ)
    (mass : ∑ p, x p = 0) (weight : ∑ p, x p ^ 2 = 24)
    (residue : ∀ l : L, lineSum x l % 3 = 0) :
    let y := fun l : L => lineSum x l / 3
    (∑ l, y l = 0) ∧ (∑ l, y l ^ 2 = 32) ∧
    ∀ p : P, (∑ l : L, if p ∈ l then y l else 0) = 4 * x p := by
  classical
  let y := fun l : L => lineSum x l / 3
  change (∑ l, y l = 0) ∧ (∑ l, y l ^ 2 = 32) ∧ _
  have eq (l : L) : lineSum x l = 3 * y l := by dsimp [y]; have := residue l; omega
  have first := first_moment ord x
  rw [mass] at first
  simp_rw [eq, ← Finset.mul_sum] at first
  have second := second_moment ord x
  rw [mass, weight] at second
  have sq (l : L) : (lineSum x l)^2 = 9 * y l ^ 2 := by rw [eq]; ring
  simp_rw [sq, ← Finset.mul_sum] at second
  refine ⟨by omega, by norm_num at second; omega, ?_⟩
  intro p
  have pen := pencil ord x p
  rw [mass] at pen
  have oneTerm (l : L) : (if p ∈ l then lineSum x l else 0) =
      3*(if p ∈ l then y l else 0) := by by_cases h : p ∈ l <;> simp [h,eq]
  simp_rw [oneTerm, ← Finset.mul_sum] at pen
  change (∑ l : L, if p ∈ l then y l else 0) = _
  omega

/-- All other lines split according to their intersection with a chosen line. -/
theorem dualPencilVariation (ord : ProjectivePlane.order P L = 12) (y : L → ℤ)
    (l : L) :
    lineSum (fun p : P => |(∑ m : L, if p ∈ m then y m else 0) - y l|) l ≤
    (∑ m : L, |y m|) - |y l| := by
  classical
  let Y (p : P) := ∑ m : L, if p ∈ m then y m else 0
  let A (p : P) := ∑ m : L, if p ∈ m then |y m| else 0
  have localBound (p : P) (hp : p ∈ l) : |Y p - y l| ≤ A p - |y l| := by
    let t (m : L) := if m ≠ l ∧ p ∈ m then y m else 0
    have e (m : L) : (if p ∈ m then y m else 0) =
        t m + (if m = l then y l else 0) := by
      by_cases h : m = l
      · subst m; simp [t,hp]
      · by_cases k : p ∈ m <;> simp [t,h,k]
    have a (m : L) : (if p ∈ m then |y m| else 0) =
        |t m| + (if m = l then |y l| else 0) := by
      by_cases h : m = l
      · subst m; simp [t,hp]
      · by_cases k : p ∈ m <;> simp [t,h,k]
    have es : Y p = (∑ m, t m) + y l := by simp [Y,e,Finset.sum_add_distrib]
    have as' : A p = (∑ m, |t m|) + |y l| := by simp [A,a,Finset.sum_add_distrib]
    rw [es,as']; simpa using (Finset.abs_sum_le_sum_abs t Finset.univ)
  have aggregate : lineSum A l = (∑ m : L, |y m|) + 12*|y l| :=
    pencil ((ProjectivePlane.Dual.order P L).trans ord) (fun m : Dual L => |y m|) (l : Dual L)
  have rhs : lineSum (fun _ : P => |y l|) l = 13*|y l| := by
    have z := lsum_mul (P:=P) (|y l|) (fun _ : P => (1 : ℤ)) l
    simpa [lsum_one ord, mul_comm] using z
  change lineSum (fun p => |Y p-y l|) l ≤ _
  have bound := lsum_mono_at (fun p => |Y p-y l|) (fun p => A p-|y l|) l localBound
  rw [lsum_sub, aggregate, rhs] at bound
  omega

#print axioms balancedKernelEnergy
#print axioms dualPencilVariation
end SignedTwelve
