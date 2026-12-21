import NetLift

/-! Binary margin parity on a full affine chart, obtained from its integral energy identity. -/
namespace OrderTwelveGrid.NetParity
open scoped BigOperators

def margin (f : Reading) (z : Cell → ℤ) (d : Direction) (s : Symbol) : ℤ :=
  ∑ x, if f d x = s then z x else 0

private theorem adjoint (f : Reading) (d : Direction) (z : Cell → ℤ) (a : Symbol → ℤ) :
    ∑ s, a s * margin f z d s = ∑ x, a (f d x) * z x := by
  classical
  simp_rw [margin, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  simp_rw [mul_ite, mul_zero]
  simp

theorem marginEnergy (f : Reading) (orth : Orthogonal f) (z : Cell → ℤ) :
    ∑ d : Direction, ∑ s : Symbol, (margin f z d s)^2 =
      12 * (∑ x, (z x)^2) + (∑ x, z x)^2 := by
  classical
  simp_rw [pow_two, adjoint]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  change (∑ x : Cell, (∑ d, ∑ y : Cell, if f d y = f d x then z y else 0) * z x) = _
  simp_rw [NetLift.pointMarginals f orth z, add_mul]
  rw [Finset.sum_add_distrib]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, ← Finset.mul_sum]

private theorem bitSquare (n : ℤ) : 4 ∣ n^2 - (n%2) := by
  have e : n % 2 + 2 * (n/2) = n := by omega
  rcases (by omega : n%2=0 ∨ n%2=1) with r | r
  · refine ⟨(n/2)^2, ?_⟩
    rw [r] at e ⊢
    linear_combination (n+2*(n/2))*e.symm
  · refine ⟨(n/2)^2+(n/2), ?_⟩
    rw [r] at e ⊢
    linear_combination (n+1+2*(n/2))*e.symm

/-- Every even integral selection of cells has a total number of odd
    line marginals divisible by four, across all thirteen directions. -/
theorem evenCellMargins (f : Reading) (orth : Orthogonal f) (z : Cell → ℤ)
    (even : 2 ∣ ∑ x, z x) : 4 ∣ ∑ d : Direction, ∑ s : Symbol, margin f z d s % 2 := by
  classical
  have squares : 4 ∣ ∑ d : Direction, ∑ s : Symbol, (margin f z d s)^2 := by
    obtain ⟨u,hu⟩ := even
    rw [marginEnergy f orth z, hu]
    exact ⟨3 * (∑ x, (z x)^2) + u^2, by ring⟩
  have delta : 4 ∣ ∑ d : Direction, ∑ s : Symbol,
      ((margin f z d s)^2 - margin f z d s % 2) := by
    exact Finset.dvd_sum (fun d _ => Finset.dvd_sum (fun s _ => bitSquare _))
  simp_rw [Finset.sum_sub_distrib] at delta
  omega

#print axioms marginEnergy
#print axioms evenCellMargins
end OrderTwelveGrid.NetParity
