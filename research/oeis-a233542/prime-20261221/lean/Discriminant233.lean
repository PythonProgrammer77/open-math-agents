import Pair233

/-! Algebra for the local density estimate. The input to the character sum
cannot become a square after extension of the coefficient field. -/
namespace Sun233.Large
open Polynomial

theorem discriminant_form {K : Type*} [CommRing K] (u P : K) :
    (P*(u+1)-1)^2 - 4*u*P^2 = (P*(u-1)-1)^2 - 4*P := by
  ring

theorem degree_obstruction {K : Type*} [Field K] [NeZero (2 : K)]
    (B A : K[X]) (ha : A ≠ 0) (hd : A.natDegree < B.natDegree)
    (H : K[X]) : B^2 - A ≠ H^2 := by
  intro he
  have hprod : (B-H)*(B+H) = A := by linear_combination he
  have hnn : (B-H)*(B+H) ≠ 0 := hprod.symm ▸ ha
  have hm : B-H ≠ 0 := left_ne_zero_of_mul hnn
  have hp : B+H ≠ 0 := right_ne_zero_of_mul hnn
  have hsum : (B-H)+(B+H) = C (2:K) * B := by rw [map_ofNat]; ring
  have hdeg : (B-H).natDegree + (B+H).natDegree = A.natDegree := by
    rw [← Polynomial.natDegree_mul hm hp,hprod]
  have hu := Polynomial.natDegree_add_le (B-H) (B+H)
  rw [hsum,Polynomial.natDegree_C_mul (NeZero.ne (2:K))] at hu
  omega

theorem discriminant_not_square {K : Type*} [Field K] [NeZero (2 : K)]
    (P : K[X]) (hp : P.natDegree = 3) (H : K[X]) :
    (P*(X+1)-1)^2 - 4*X*P^2 ≠ H^2 := by
  rw [discriminant_form]
  apply degree_obstruction
  · have hf : (4 : K) ≠ 0 := by
      rw [show (4 : K) = 2*2 by ring]
      exact mul_ne_zero (NeZero.ne _) (NeZero.ne _)
    have h0 : P ≠ 0 := by intro h; rw [h,natDegree_zero] at hp; omega
    rw [show (4 : K[X]) = C (4:K) by rw [map_ofNat]]
    exact mul_ne_zero (C_ne_zero.mpr hf) h0
  · have h0 : P ≠ 0 := by intro h; rw [h,natDegree_zero] at hp; omega
    have hu : (P*(X-1)).natDegree = 4 := by
      rw [← map_one (C : K →+* K[X]),natDegree_mul h0 (X_sub_C_ne_zero _),hp,natDegree_X_sub_C]
    have hl : (4*P).natDegree ≤ (4 : K[X]).natDegree + P.natDegree := natDegree_mul_le
    have hs := natDegree_add_le (P*(X-1)-1) (1 : K[X])
    rw [sub_add_cancel,hu,natDegree_one] at hs
    simp only [natDegree_ofNat,zero_add] at hl
    omega

end Sun233.Large
#print axioms Sun233.Large.discriminant_not_square
