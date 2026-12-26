import Mathlib

/-! Minimum degree from graded pivots. The last two theorems specialize to
two values and one derivative over the rationals. -/
namespace JetPivots
open Finset Polynomial

variable {K J : Type*} [Field K] {m : ℕ}

def Interpolates (c : J → Fin m → K) (deg : J → ℕ) (d : ℕ) :=
  ∀ y : Fin m → K, ∃ (r : ℕ) (a : Fin r → J) (x : Fin r → K),
    (∀ j, deg (a j) ≤ d) ∧ ∑ j, x j • c (a j) = y

theorem exact_degree (c : J → Fin m → K) (deg : J → ℕ)
    (E : (Fin m → K) ≃ₗ[K] (Fin m → K)) (p : Fin m → J)
    (tri : ∀ i j, j < i → E (c (p j)) i = 0)
    (nz : ∀ i, E (c (p i)) i ≠ 0)
    (low : ∀ i a, deg a < deg (p i) → E (c a) i = 0) (d : ℕ) :
    Interpolates c deg d ↔ ∀ i, deg (p i) ≤ d := by
  constructor
  · intro h i
    by_contra! small
    obtain ⟨r, a, x, bound, eq⟩ := h (E.symm (fun _ => 1))
    have q := congrArg E eq
    rw [E.apply_symm_apply, map_sum] at q
    have v := congrFun q i
    rw [Finset.sum_apply, sum_eq_zero] at v
    · exact zero_ne_one v
    · intro j _
      rw [map_smul, Pi.smul_apply, low i (a j) (lt_of_le_of_lt (bound j) small), smul_zero]
  · intro h y
    let A : Matrix (Fin m) (Fin m) K := Matrix.of fun i j => E (c (p j)) i
    have up : A.IsUpperTriangular := by
      intro i j hj
      exact tri i j hj
    have inv : IsUnit A := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular up, isUnit_iff_ne_zero]
      exact prod_ne_zero_iff.mpr fun i _ => nz i
    obtain ⟨x,hx⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr inv (E y)
    refine ⟨m,p,x,h,E.injective ?_⟩
    rw [map_sum, ← hx]
    ext i
    simp [Finset.sum_apply, Matrix.mulVec, dotProduct, A, mul_comm]

def good (t : ℚ) (d : ℕ) :=
  ∀ u v w : ℚ, ∃ P : ℚ[X], P.natDegree ≤ d ∧ P.eval (-1) = u ∧
    P.eval 1 = v ∧ (derivative P).eval t = w

theorem midpoint : ∀ d, good 0 d ↔ 3 ≤ d := by
  intro d
  constructor
  · intro h
    obtain ⟨P,hP,a,b,c⟩ := h 0 0 1
    by_contra! hn
    have eq := P.as_sum_range_C_mul_X_pow' (n := 3) (by omega)
    rw [eq] at a b c
    norm_num [sum_range_succ, derivative_mul] at a b c
    linarith
  · intro h u v w
    refine ⟨C ((v+u)/2) + C w * X + C ((v-u)/2-w) * X^3, ?_, ?_, ?_, ?_⟩
    · apply le_trans _ h
      compute_degree!
    all_goals norm_num [derivative_mul] <;> ring

theorem off_center : ∀ d, good 2 d ↔ 2 ≤ d := by
  intro d
  constructor
  · intro h
    obtain ⟨P,hP,a,b,c⟩ := h 0 0 1
    by_contra! hn
    have eq := P.as_sum_range_C_mul_X_pow' (n := 2) (by omega)
    rw [eq] at a b c
    norm_num [sum_range_succ, derivative_mul] at a b c
    linarith
  · intro h u v w
    let r := (w-(v-u)/2)/4
    refine ⟨C ((v+u)/2-r) + C ((v-u)/2) * X + C r * X^2, ?_, ?_, ?_, ?_⟩
    · apply le_trans _ h
      compute_degree!
    all_goals norm_num [derivative_mul, r] <;> ring
end JetPivots
