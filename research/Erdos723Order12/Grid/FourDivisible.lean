import SignedPlane

open Configuration Finset
open scoped Classical
namespace SignedTwelve
variable {P L : Type} [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]

noncomputable def pencilTotal (t : L → ℤ) (p : P) : ℤ :=
  lineSum (show Dual L → ℤ from t) (show Dual P from p)

noncomputable def pencilQuarter (t : L → ℤ) (p : P) : ℤ :=
  pencilTotal t p / 4

/-- Exact lift of a binary mask whose pencil sizes are divisible by four. -/
theorem fourDivisibleLift (h : ProjectivePlane.order P L = 12) (t : L → ℤ)
    (binary : ∀ l, t l = 0 ∨ t l = 1) (div : ∀ p : P, pencilTotal t p % 4 = 0) :
    ∃ b : ℤ, (∑ l, t l) = 4*b ∧
      (∀ p : P, 0 ≤ pencilQuarter t p ∧ pencilQuarter t p ≤ 3) ∧
      (∑ p : P, pencilQuarter t p) = 13*b ∧
      (∑ p : P, (pencilQuarter t p)^2) = b^2+3*b ∧
      (∀ l : L, lineSum (pencilQuarter (P:=P) t) l = b+3*t l) := by
  classical
  have dual := (ProjectivePlane.Dual.order P L).trans h
  have lift (p : P) : pencilTotal t p = 4*pencilQuarter t p := by
    have r := div p
    unfold pencilQuarter
    omega
  have nn (p : P) : 0 ≤ pencilTotal t p := by
    exact lsum_nonneg (P:=Dual L) (L:=Dual P) (fun l => by rcases binary l with a|a <;> omega) _
  have le (p : P) : pencilTotal t p ≤ 13 := by
    calc
      pencilTotal t p ≤ lineSum (fun _ : Dual L => (1 : ℤ)) (show Dual P from p) :=
        lsum_mono_at _ _ _ (fun l _ => by rcases binary l with a|a <;> omega)
      _ = 13 := lsum_one dual _
  have first := first_moment dual (show Dual L → ℤ from t)
  change (∑ p : P, pencilTotal t p) = 13*∑ l : L, t l at first
  simp_rw [lift] at first
  rw [← Finset.mul_sum] at first
  let b := (∑ l, t l)/4
  have size : (∑ l, t l)=4*b := by dsimp [b]; omega
  have sqt (l : L) : (t l)^2 = t l := by rcases binary l with e|e <;> rw [e] <;> norm_num
  have second := second_moment dual (show Dual L → ℤ from t)
  change (∑ p : P, (pencilTotal t p)^2) = (∑ l : L, t l)^2 + 12*∑ l : L, (t l)^2 at second
  simp_rw [sqt, lift, mul_pow] at second
  rw [← Finset.mul_sum, size] at second
  refine ⟨b,size,fun p => ?_,by omega,by nlinarith only [second],fun l => ?_⟩
  · have a := nn p
    have d := le p
    have v := lift p
    omega
  · have pen := pencil dual (show Dual L → ℤ from t) (show Dual L from l)
    change lineSum (pencilTotal (P:=P) t) l = (∑ m : L, t m) + 12*t l at pen
    have fun_eq : pencilTotal (P:=P) t = fun p : P => 4*pencilQuarter t p := funext lift
    rw [fun_eq, lsum_mul, size] at pen
    omega

/-- The two incidence moments leave only eight mask sizes. -/
theorem fourDivisibleSpectrum (b n₀ n₁ n₂ n₃ : ℤ) (lo : 0 ≤ b) (hi : b ≤ 39)
    (h₀ : 0 ≤ n₀) (h₁ : 0 ≤ n₁) (h₂ : 0 ≤ n₂) (h₃ : 0 ≤ n₃)
    (number : n₀+n₁+n₂+n₃=157) (first : n₁+2*n₂+3*n₃=13*b)
    (second : n₁+4*n₂+9*n₃=b^2+3*b) :
    b=0 ∨ b=10 ∨ b=12 ∨ b=14 ∨ b=22 ∨ b=24 ∨ b=26 ∨ b=36 := by
  interval_cases b <;> norm_num at second first ⊢ <;> omega

/-- The possible cardinalities follow for every mask on an actual plane. -/
theorem fourDivisibleSizes (h : ProjectivePlane.order P L = 12) (t : L → ℤ)
    (binary : ∀ l, t l = 0 ∨ t l = 1) (div : ∀ p : P, pencilTotal t p % 4 = 0) :
    let w := ∑ l, t l
    w=0 ∨ w=40 ∨ w=48 ∨ w=56 ∨ w=88 ∨ w=96 ∨ w=104 ∨ w=144 := by
  classical
  obtain ⟨b,sw,range,m1,m2,_⟩ := fourDivisibleLift h t binary div
  let r := pencilQuarter (P:=P) t
  let ind (j : ℤ) (p : P) : ℤ := if r p=j then 1 else 0
  let n (j : ℤ) : ℤ := ∑ p, ind j p
  have nn (j : ℤ) : 0 ≤ n j := Finset.sum_nonneg (fun p _ => by dsimp [ind]; split <;> omega)
  have classify (p : P) : r p=0 ∨ r p=1 ∨ r p=2 ∨ r p=3 := by
    have hh := range p
    change 0 ≤ r p ∧ r p ≤ 3 at hh
    omega
  have i0 (p : P) : ind 0 p + ind 1 p + ind 2 p + ind 3 p = 1 := by
    rcases classify p with z|z|z|z <;> norm_num [ind,z]
  have i1 (p : P) : ind 1 p + 2*ind 2 p + 3*ind 3 p = r p := by
    rcases classify p with z|z|z|z <;> norm_num [ind,z]
  have i2 (p : P) : ind 1 p + 4*ind 2 p + 9*ind 3 p = (r p)^2 := by
    rcases classify p with z|z|z|z <;> norm_num [ind,z]
  have cp : Fintype.card P = 157 := by simpa [h] using ProjectivePlane.card_points P L
  have cl : Fintype.card L = 157 := by simpa [h] using ProjectivePlane.card_lines P L
  have pop : n 0 + n 1 + n 2 + n 3 = 157 := by
    simp only [n, ← Finset.sum_add_distrib, i0, Finset.sum_const, Finset.card_univ,
      cp, nsmul_eq_mul]; norm_num
  have lin : n 1 + 2*n 2 + 3*n 3 = 13*b := by
    simp only [n, Finset.mul_sum, ← Finset.sum_add_distrib, i1]
    exact m1
  have sq : n 1 + 4*n 2 + 9*n 3 = b^2+3*b := by
    simp only [n, Finset.mul_sum, ← Finset.sum_add_distrib, i2]
    exact m2
  have low : 0 ≤ ∑ l, t l := Finset.sum_nonneg (fun l _ => by rcases binary l with z|z <;> omega)
  have high : ∑ l, t l ≤ ∑ _ : L, (1:ℤ) :=
    Finset.sum_le_sum (fun l _ => by rcases binary l with z|z <;> omega)
  simp only [Finset.sum_const, Finset.card_univ, cl, nsmul_eq_mul] at high
  have bspec := fourDivisibleSpectrum b (n 0) (n 1) (n 2) (n 3) (by omega) (by omega)
    (nn 0) (nn 1) (nn 2) (nn 3) pop lin sq
  dsimp only
  omega

/-- If the lift of a 48-line mask reaches degree twelve, its four exceptional
    centers are collinear and determine the entire mask. -/
theorem maskFortyEightTwelve (h : ProjectivePlane.order P L=12) (t : L → ℤ)
    (binary : ∀ l, t l=0 ∨ t l=1) (div : ∀ p : P, pencilTotal t p % 4=0)
    (size : ∑ l, t l=48) (twelve : ∃ p : P, pencilTotal t p=12) :
    let e (p : P) : ℤ := if pencilQuarter t p=3 then 1 else 0
    ∃ axis : L, (∑ p, e p)=4 ∧ (∀ p, e p=1 → p ∈ axis) ∧
      ∀ l : L, lineSum e l=t l+(if axis=l then 4 else 0) := by
  classical
  obtain ⟨b,sz,rng,first,second,inc⟩ := fourDivisibleLift h t binary div
  have b12 : b=12 := by omega
  subst b
  let r := pencilQuarter (P:=P) t
  let e (p : P) : ℤ := if r p=3 then 1 else 0
  let z (p : P) : ℤ := 1-r p
  let x (p : P) : ℤ := z p+3*e p
  have card : Fintype.card P=157 := by simpa [h] using ProjectivePlane.card_points P L
  have point (p : P) : r p=0 ∨ r p=1 ∨ r p=2 ∨ r p=3 := by
    have rr := rng p
    change 0 ≤ r p ∧ r p ≤ 3 at rr
    omega
  have xval (p : P) : x p= -1 ∨ x p=0 ∨ x p=1 := by
    rcases point p with v|v|v|v <;> norm_num [x,z,e,v]
  have xsq (p : P) : (x p)^2=(1-2*r p+(r p)^2)-3*e p := by
    rcases point p with v|v|v|v <;> norm_num [x,z,e,v]
  have zsum : (∑ p, z p)=1 := by
    simp only [z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card,
      nsmul_eq_mul, r, first]; norm_num
  have xline (l : L) : lineSum x l=1-3*t l+3*lineSum e l := by
    simp only [x,z,lsum_add,lsum_sub,lsum_mul,lsum_one h,r,inc]
    ring
  have xres (l : L) : lineSum x l % 3=1 := by rw [xline]; omega
  obtain ⟨p,hp⟩ := twelve
  have ep : e p=1 := by simp [e,r,pencilQuarter,hp]
  have enn (q : P) : 0 ≤ e q := by dsimp [e]; split <;> omega
  have et : 1 ≤ ∑ q, e q := ep ▸ Finset.single_le_sum (f:=e) (fun q _ => enn q) (Finset.mem_univ p)
  have weight : ∑ q, (x q)^2 ≤ 22 := by
    simp only [xsq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, card, nsmul_eq_mul]
    change _ - 2*(∑ q, pencilQuarter t q) + (∑ q, (pencilQuarter t q)^2) - _ ≤ _
    rw [first,second]
    omega
  obtain ⟨l₀,hl₀⟩ := signed_weight_gap h x xval xres weight
  have axis_size : ∑ q : P, block l₀ q=13 := lsum_one h l₀
  have xsum : ∑ q, x q=13 := hl₀ ▸ axis_size
  simp only [x, Finset.sum_add_distrib, ← Finset.mul_sum, zsum] at xsum
  refine ⟨l₀,by change ∑ q, e q=4; omega,?_,?_⟩
  · intro q hq
    change e q=1 at hq
    have one : x q=1 := by
      have vr : r q=3 := by
        by_contra hv
        simp [e,hv] at hq
      norm_num [x,z,e,vr]
    rw [hl₀] at one
    by_contra out
    simp [block,out] at one
  · intro l
    change lineSum e l=_
    have both := xline l
    rw [hl₀,block_meets h] at both
    split_ifs at both ⊢ <;> omega

#print axioms fourDivisibleLift
#print axioms fourDivisibleSpectrum
#print axioms fourDivisibleSizes
#print axioms maskFortyEightTwelve
end SignedTwelve
