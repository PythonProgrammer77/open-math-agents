import MinimumOrbits

open Configuration Finset SignedTwelve.MinimumOrbits
open scoped Classical
namespace SignedTwelve.ShiftPacking

def gain (a b : K) : ℤ := (mark (a+b) : ℤ) - mark a

private theorem bounds : ∀ a b : K, -1 ≤ gain a b ∧ gain a b ≤ 1 ∧
    (a=0 → 0 ≤ gain a b) ∧ (a≠0 → gain a b ≤ 0) := by decide

private theorem cell (a : K) (i j : ℤ) (hi : 0 ≤ i) (hj : 0 ≤ j) :
    2*(gain a 1*i + gain a (-1)*j) ≤
    2*gain a ((i:K)-(j:K)) + ((i+j)^2-(i+j)) + 2*(i*j) := by
  by_cases h : 3 ≤ i+j
  · have prod := mul_nonneg hi hj
    have sq := mul_nonneg (show 0 ≤ i+j-3 by omega) (show 0 ≤ i+j by omega)
    by_cases zero : a=0
    · have nn := (bounds a ((i:K)-(j:K))).2.2.1 zero
      have x := mul_le_mul_of_nonneg_right (bounds a 1).2.1 hi
      have y := mul_le_mul_of_nonneg_right (bounds a (-1)).2.1 hj
      nlinarith
    · have low := (bounds a ((i:K)-(j:K))).1
      have x := mul_nonpos_of_nonpos_of_nonneg ((bounds a 1).2.2.2 zero) hi
      have y := mul_nonpos_of_nonpos_of_nonneg ((bounds a (-1)).2.2.2 zero) hj
      nlinarith
  · have ii : i ≤ 2 := by omega
    have jj : j ≤ 2 := by omega
    interval_cases i <;> interval_cases j <;> first | omega | revert a; decide

variable {P L : Type} [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]

omit [ProjectivePlane P L] in
private theorem aggregate (g : P→ℤ) (x : Dual L→ℤ) (b : ℤ)
    (nonneg : ∀ l, 0 ≤ x l) (low : ∀ l : L, b ≤ lineSum g l) :
    b*(∑ l, x l) ≤ ∑ p : P, g p * lineSum x (show Dual P from p) := by
  have hb := Finset.sum_le_sum (s:=Finset.univ)
    (fun (l : L) _ => mul_le_mul_of_nonneg_right (low l) (nonneg l))
  calc
    b*(∑ l, x l) = ∑ l : L, b*x l := by rw [Finset.mul_sum]; rfl
    _ ≤ ∑ l : L, lineSum g l * x l := hb
    _ = _ := incidence_pairing g (show L → ℤ from x)

/-- Total weight change for disjoint positive and negative line selections.
The integer indicators are specified by nonnegativity, idempotence, and disjointness. -/
theorem cost (h : ProjectivePlane.order P L=12) (f : P→K) (x y : Dual L→ℤ)
    (nx : ∀ l, 0 ≤ x l) (ny : ∀ l, 0 ≤ y l)
    (bit : ∀ l, (x l+y l)^2=x l+y l) (dis : ∀ l, x l*y l=0)
    (positive : ∀ l : L, 3 ≤ lineSum (fun p => gain (f p) 1) l)
    (negative : ∀ l : L, 5 ≤ lineSum (fun p => gain (f p) (-1)) l) :
    let I:=∑ l, x l; let J:=∑ l, y l
    2*(3*I+5*J) ≤ 2*(∑ p : Dual P, gain (f p) ((lineSum x p : K)-(lineSum y p : K))) +
      ((I+J)^2-(I+J))+2*(I*J) := by
  dsimp only
  have a := aggregate (fun p => gain (f p) 1) x 3 nx positive
  have b := aggregate (fun p => gain (f p) (-1)) y 5 ny negative
  have ho := (ProjectivePlane.Dual.order P L).trans h
  have m := mixed_moment ho x y
  simp only [dis,sum_const_zero,mul_zero,add_zero] at m
  have one := first_moment ho (fun l => x l+y l)
  have two := second_moment ho (fun l => x l+y l)
  simp only [bit,Finset.sum_add_distrib] at one two
  have q := Finset.sum_le_sum (s:=Finset.univ) (fun (p : Dual P) _ =>
    cell (f p) (lineSum x p) (lineSum y p) (lsum_nonneg nx p) (lsum_nonneg ny p))
  simp only [← lsum_add,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum] at q
  rw [one,two,m] at q
  calc
    _ ≤ 2*((∑ p : Dual P, gain (f p) 1 * lineSum x p) +
      ∑ p : Dual P, gain (f p) (-1) * lineSum y p) :=
      mul_le_mul_of_nonneg_left (add_le_add a b) (by decide : (0 : ℤ) ≤ 2)
    _ ≤ _ := q.trans_eq (by ring)

theorem positive_through_five (i j g : ℤ) (hi : 0 ≤ i) (hj : 0 ≤ j)
    (lo : 1 ≤ i+j) (up : i+j ≤ 5)
    (bound : 2*(3*i+5*j) ≤ 2*g+((i+j)^2-(i+j))+2*(i*j)) : 0<g := by
  have ix : i ≤ 5 := by omega
  have jx : j ≤ 5 := by omega
  interval_cases i <;> interval_cases j <;> omega

#print axioms cost
#print axioms positive_through_five
end SignedTwelve.ShiftPacking
