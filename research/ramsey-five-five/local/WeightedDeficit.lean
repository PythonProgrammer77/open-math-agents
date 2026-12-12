import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Basic

open scoped BigOperators

namespace RamseyWeightedDeficit

/-- Column minima and upper bounds on triangle multiplicities yield an
integer inequality for deviations from prescribed vertex multiplicities. -/
theorem local_deficit {B V T : Type*} (cols : Finset B) (verts : Finset V) (tris : Finset T)
    (miss : B → V → ℤ) (hit : B → T → ℤ) (w base delta : V → ℤ) (q : T → ℤ)
    (m cap : ℤ)
    (col : ∀ b ∈ cols, m ≤ (∑ v ∈ verts, miss b v * w v) + ∑ t ∈ tris, hit b t * q t)
    (counts : ∀ v ∈ verts, ∑ b ∈ cols, miss b v = base v + delta v)
    (slots : ∀ t ∈ tris, (∑ b ∈ cols, hit b t) ≤ cap)
    (qpos : ∀ t ∈ tris, 0 ≤ q t) :
    (cols.card : ℤ) * m - (∑ v ∈ verts, base v * w v) - cap * (∑ t ∈ tris, q t) ≤
      ∑ v ∈ verts, delta v * w v := by
  have rows : (∑ b ∈ cols, ∑ v ∈ verts, miss b v * w v) =
      (∑ v ∈ verts, base v * w v) + ∑ v ∈ verts, delta v * w v := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v hv
    rw [← Finset.sum_mul, counts v hv, add_mul]
  have ts : (∑ b ∈ cols, ∑ t ∈ tris, hit b t * q t) ≤ cap * ∑ t ∈ tris, q t := by
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t ht
    rw [← Finset.sum_mul]
    exact Int.mul_le_mul_of_nonneg_right (slots t ht) (qpos t ht)
  have total := Finset.sum_le_sum col
  rw [Finset.sum_add_distrib, rows] at total
  simp only [Finset.sum_const, nsmul_eq_mul] at total
  omega

/-- Convert a strictly positive weighted gap into an integer number of units. -/
theorem five_units {V : Type*} (verts : Finset V) (w deficit : V → ℤ)
    (nonneg : ∀ v ∈ verts, 0 ≤ deficit v) (bound : ∀ v ∈ verts, w v ≤ 1000)
    (gap : 4424 ≤ ∑ v ∈ verts, deficit v * w v) :
    5 ≤ ∑ v ∈ verts, deficit v := by
  have h : (∑ v ∈ verts, deficit v * w v) ≤ (∑ v ∈ verts, deficit v) * 1000 := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun v hv => Int.mul_le_mul_of_nonneg_left (bound v hv) (nonneg v hv))
  omega

#print axioms local_deficit
#print axioms five_units
end RamseyWeightedDeficit
