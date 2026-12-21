import MinimumOrbits

/-! A signed incidence count and its application to actual minimum words. -/
open Configuration Matrix Finset
open scoped Classical
namespace SignedTwelve.MinimumOrbits

private def plus (a : K) : ℤ := if a=1 then 1 else 0
private def minus (a : K) : ℤ := if a= -1 then 1 else 0
private theorem states : ∀ a : K, plus a + minus a = (mark a : ℤ) ∧
    (mark a : ℤ)^2 = (mark a : ℤ) ∧ plus a * minus a = 0 ∧
    (plus a : K) - (minus a : K) = a := by decide

private theorem local_loss (i j : ℤ) (hi : 0 ≤ i) (hj : 0 ≤ j) :
    4*(i+j)-2*((i+j)^2-(i+j))-4*(i*j)  ≤ 
      4*(mark ((i:K)-(j:K)) : ℤ) := by
  by_cases h : 3 ≤ i+j
  · have p := mul_nonneg (show 0 ≤ i+j-3 by omega) (show 0 ≤ i+j by omega)
    have q := mul_nonneg hi hj
    have nn : (0:ℤ) ≤ (mark ((i:K)-(j:K)) : ℤ) := by positivity
    nlinarith
  · have bi : i ≤ 2 := by omega
    have bj : j ≤ 2 := by omega
    interval_cases i <;> interval_cases j <;> decide

theorem line_complexity {P L : Type} [Membership P L] [Fintype P] [Fintype L]
    [ProjectivePlane P L] (h : ProjectivePlane.order P L=12) (c : L → K) :
    54*(wt c : ℤ)-3*(wt c : ℤ)^2  ≤  4*(wt ((ternaryMatrix P L)ᵀ *ᵥ c) : ℤ) := by
  let x : Dual L → ℤ := fun l => plus (c l)
  let y : Dual L → ℤ := fun l => minus (c l)
  let z : Dual L → ℤ := fun l => mark (c l)
  have ho := (ProjectivePlane.Dual.order P L).trans h
  have exy (l : Dual L) : x l+y l=z l := (states _).1
  have ez (l : Dual L) : (z l)^2=z l := (states _).2.1
  have dis (l : Dual L) : x l*y l=0 := (states _).2.2.1
  have mass : (∑ l, z l)=(wt c : ℤ) := by simp [z,wt]; rfl
  have add : (∑ l, x l)+(∑ l, y l)=(wt c : ℤ) := by
    rw [← Finset.sum_add_distrib]
    simpa only [exy] using mass
  have fe := first_moment ho z
  have se := second_moment ho z
  have me := mixed_moment ho x y
  simp only [mass,ez] at fe se
  simp only [dis, Finset.sum_const_zero, mul_zero, add_zero] at me
  have lin (p : Dual P) : lineSum x p + lineSum y p = lineSum z p := by
    rw [← lsum_add]
    exact congrArg (fun a : Dual L → ℤ => lineSum a p) (funext exy)
  have coord (p : Dual P) :
      ((lineSum x p : ℤ) : K)-((lineSum y p : ℤ) : K) = ((ternaryMatrix P L)ᵀ *ᵥ c) p := by
    simp only [lineSum, Int.cast_sum, ← Finset.sum_sub_distrib, mulVec, dotProduct]
    apply Finset.sum_congr rfl
    intro l _
    change ((if (show P from p) ∈ (show L from l) then x l else 0 : ℤ) : K) - ((if (show P from p) ∈ (show L from l) then y l else 0 : ℤ) : K) =
      (if (show P from p) ∈ (show L from l) then 1 else 0)*c l
    by_cases hp : (show P from p) ∈ (show L from l)
    · simpa [hp,x,y] using (states (c l)).2.2.2
    · simp [hp]
  have point_bound (p : Dual P) := local_loss (lineSum x p) (lineSum y p)
    (lsum_nonneg (f:=x) (fun _ => by unfold x plus; split <;> omega) p)
    (lsum_nonneg (f:=y) (fun _ => by unfold y minus; split <;> omega) p)
  have bound := Finset.sum_le_sum (s:=Finset.univ) (fun p _ => point_bound p)
  simp only [lin,coord, Finset.sum_sub_distrib, ← Finset.mul_sum, fe,se,me] at bound
  have finalMass : (∑ p : Dual P, (mark (((ternaryMatrix P L)ᵀ *ᵥ c) p) : ℤ)) =
      (wt ((ternaryMatrix P L)ᵀ *ᵥ c) : ℤ)  := by simp [wt]; rfl
  rw [finalMass] at bound
  have square := sq_nonneg ((∑ l, x l)-(∑ l,y l))
  rw [← add] at bound ⊢
  nlinarith

theorem four_to_fourteen {P L : Type} [Membership P L] [Fintype P] [Fintype L]
    [ProjectivePlane P L] (h : ProjectivePlane.order P L=12) (c : L → K)
    (lo : 4  ≤  wt c) (hi : wt c  ≤  14) : 42  ≤  wt ((ternaryMatrix P L)ᵀ *ᵥ c) := by
  have estimate := line_complexity h c
  have p := mul_nonneg (show (0:ℤ)  ≤  (wt c : ℤ)-4 by omega)
    (show (0:ℤ)  ≤  14-(wt c : ℤ) by omega)
  zify
  nlinarith

end SignedTwelve.MinimumOrbits
#print axioms SignedTwelve.MinimumOrbits.line_complexity
#print axioms SignedTwelve.MinimumOrbits.four_to_fourteen
