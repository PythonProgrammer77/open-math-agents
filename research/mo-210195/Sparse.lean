import Mathlib

/-!
# Algebraic steps for MathOverflow 210195

The geometric count using normalization, Rolle and Bézout is in the
accompanying note. This file checks the Euler reduction, derivative degree
bounds, the tangential numerator identity, and the final numerical estimate.
-/

noncomputable section
namespace SparseCurve
open MvPolynomial
abbrev Poly := MvPolynomial (Fin 2) ℝ
abbrev Point := Fin 2 → ℝ

def curve (a b : ℝ) (r : ℕ) (p : Poly) :=
  C a * X 0 ^ (r+1) + C b * X 1 ^ (r+1) + p

def Singular (f : Poly) (z : Point) :=
  eval z f = 0 ∧ eval z (pderiv 0 f) = 0 ∧ eval z (pderiv 1 f) = 0

def low (r : ℕ) (p : Poly) :=
  X 0 * pderiv 0 p + X 1 * pderiv 1 p - C (↑(r+1) : ℝ) * p

theorem euler (a b : ℝ) (r : ℕ) (p : Poly) :
    low r p = low r (curve a b r p) := by
  simp only [low,curve,map_add,pderiv_C_mul,pderiv_pow]
  simp [pderiv_X,pow_succ]
  ring

theorem reduction {a b : ℝ} {r : ℕ} {p : Poly} {z : Point}
    (hs : Singular (curve a b r p) z) : eval z (low r p) = 0 := by
  rw [euler a b]
  simp [low,hs.1,hs.2.1,hs.2.2]

lemma derivative_degree (p : Poly) (i : Fin 2) :
    (pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
  conv_lhs => rw [p.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro s hs
  rw [pderiv_monomial]
  by_cases hi : s i = 0
  · simp [hi]
  refine (totalDegree_monomial_le _ _).trans ?_
  change Finsupp.degree (s - Finsupp.single i 1) ≤ _
  have h1 : Finsupp.single i 1 ≤ s := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
  have h2 : Finsupp.degree s ≤ p.totalDegree := le_totalDegree hs
  have h3 := congrArg Finsupp.degree (tsub_add_cancel_of_le h1)
  rw [map_add,Finsupp.degree_single] at h3
  omega

lemma timesX {p : Poly} {k : ℕ} (hk : 0 < k) (hp : p.totalDegree ≤ k)
    (i j : Fin 2) : (X i * pderiv j p).totalDegree ≤ k := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X]
  have h := derivative_degree p j
  omega

lemma scale_degree (a : ℝ) (p : Poly) : (C a * p).totalDegree ≤ p.totalDegree := by
  simpa only [totalDegree_C,zero_add] using (totalDegree_mul (C a) p)

theorem low_degree {p : Poly} {k : ℕ} (hk : 0 < k) (hp : p.totalDegree ≤ k) (r : ℕ) :
    (low r p).totalDegree ≤ k :=
  (totalDegree_sub _ _).trans (max_le
    ((totalDegree_add _ _).trans (max_le (timesX hk hp 0 0) (timesX hk hp 1 1)))
    ((scale_degree _ p).trans hp))

/-- The tangential numerator for h/u^r on g = 0. -/
def numerator (i j : Fin 2) (r : ℕ) (g h : Poly) :=
  (X i * pderiv i h - C (r : ℝ) * h) * pderiv j g -
  (X i * pderiv j h) * pderiv i g

theorem numerator_degree {k d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d)
    {g p : Poly} (hg : g.totalDegree ≤ d) (hp : p.totalDegree ≤ k)
    (i j : Fin 2) (r : ℕ) :
    (numerator i j r g (pderiv i p)).totalDegree ≤ d + k - 2 := by
  have hh : (pderiv i p).totalDegree ≤ k-1 :=
    (derivative_degree p i).trans (by omega)
  have hi := timesX (by omega : 0 < k-1) hh i i
  have hj := timesX (by omega : 0 < k-1) hh i j
  have hc := (scale_degree (r:ℝ) _).trans hh
  have h1 := (totalDegree_sub _ _).trans (max_le hi hc)
  refine (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_)
    ((totalDegree_mul _ _).trans ?_))
  · have := derivative_degree g j
    omega
  · have := derivative_degree g i
    omega

theorem tangent_identity (i j : Fin 2) (r : ℕ) (g h : Poly) :
    X i * (pderiv i h * pderiv j g - pderiv j h * pderiv i g) -
      C (r : ℝ) * h * pderiv j g = numerator i j r g h := by
  unfold numerator
  ring

theorem quartic_reduction {p : Poly} (hp : p.totalDegree ≤ 4) :
    (low 99 p).totalDegree ≤ 4 ∧
    (∀ z, Singular (X 0 ^ 100 + X 1 ^ 100 + p) z → eval z (low 99 p) = 0) ∧
    (∀ g : Poly, g.totalDegree ≤ 4 → ∀ i j,
      (numerator i j 99 g (pderiv i p)).totalDegree ≤ 6) := by
  refine ⟨low_degree (by decide) hp 99,?_,fun g hg i j =>
    numerator_degree (by decide) (by decide) hg hp i j 99⟩
  intro z hs
  apply reduction (a := 1) (b := 1)
  simpa [curve] using hs

theorem sum_bound {I : Type} (s : Finset I) (d : I → ℕ) (k : ℕ)
    (h : ∑ i ∈ s, d i ≤ k) : ∑ i ∈ s, (d i * (d i + k - 2) + 2 * d i) ≤ 2*k^2 := by
  have ht : ∀ i ∈ s, d i ≤ k := fun i hi =>
    (Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) hi).trans h
  by_cases hk : 2 ≤ k
  · calc
      _ ≤ ∑ i ∈ s, d i * (2*k) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [mul_comm 2 (d i),← Nat.left_distrib]
        exact Nat.mul_le_mul_left _ (by have := ht i hi; omega)
      _ ≤ k * (2*k) := by rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right _ h
      _ = _ := by ring
  · calc
      _ = ∑ i ∈ s, 2 * d i := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [show d i + k - 2 = 0 by have := ht i hi; omega,mul_zero,zero_add]
      _ ≤ 2*k := by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ h
      _ ≤ _ := by interval_cases k <;> decide

end SparseCurve
