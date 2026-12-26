import Mathlib

/-!
# Algebraic lemmas for MathOverflow 413703
The finite hypergeometric summation by telescoping, and the signed-product
and differential identities used in the proof. All arithmetic is exact.
-/
namespace Heron
open Finset
def Regular (a : ℚ) : Prop := ∀ i : ℕ, a + i ≠ 0

lemma parameter (q : ℕ) : Regular (-2*(q:ℚ) - 1/2) := by
  intro i h
  have e : 2*i = 4*q+1 := by
    exact_mod_cast (show 2*(i:ℚ) = 4*(q:ℚ)+1 by linarith)
  omega

/-- (a)_j (-q)_j / (j! (1+a+q)_j). -/
def base (a : ℚ) (q : ℕ) : ℕ → ℚ
  | 0 => 1
  | j+1 => base a q j * (a+j) * ((j:ℚ)-q) / (((j:ℚ)+1)*(a+j+1+q))

/-- (-1)^j (-l)_j / (1+a+l)_j. -/
def ratio (a : ℚ) (l : ℕ) : ℕ → ℚ
  | 0 => 1
  | j+1 => ratio a l j * ((l:ℚ)-j)/(a+l+1+j)

def W (a : ℚ) (q l j : ℕ) := (a+2*j)/a * base a q j * ratio a l j
def G (a : ℚ) (q l j : ℕ) := (j:ℚ)*(a+q+j)*(a+l+j)/a * base a q j * ratio a l j

variable {a : ℚ}

lemma reg (ha : Regular a) (i j : ℕ) : a+i+1+j ≠ 0 := by
  have h := ha (i+1+j)
  push_cast at h
  convert h using 1
  ring

lemma shift (ha : Regular a) (l j : ℕ) :
    ((l:ℚ)+1) * (a+l+1) * ratio a l j =
      ((l:ℚ)+1-j) * (a+l+1+j) * ratio a (l+1) j := by
  induction j with
  | zero => simp [ratio]
  | succ j ih =>
    rw [ratio,ratio]
    push_cast
    have h1 := reg ha l j
    have h2 := reg ha (l+1) j
    push_cast at h2
    calc
      _ = (((l:ℚ)+1) * (a+l+1) * ratio a l j) * ((l:ℚ)-j)/(a+l+1+j) := by ring
      _ = _ := by
        rw [ih]
        field_simp
        ring

lemma flux (ha : Regular a) (q l j : ℕ) :
    G a q l j - G a q l (j+1) =
      ((l:ℚ)*q+j*(a+j))*W a q l j := by
  have h0 : a ≠ 0 := by simpa using ha 0
  have h1 := reg ha j q
  have h2 := reg ha l j
  have h3 : (j:ℚ)+1 ≠ 0 := by positivity
  simp only [G,W,base,ratio,Nat.cast_add,Nat.cast_one]
  rw [show a+q+(j+1) = a+j+1+q by ring,
    show a+l+(j+1) = a+l+1+j by ring]
  field_simp
  ring

lemma step (ha : Regular a) (q l j : ℕ) :
    ((l:ℚ)+1) * ((a+q+(l+1)) * W a q (l+1) j - (a+l+1) * W a q l j)
    = G a q (l+1) j - G a q (l+1) (j+1) := by
  rw [flux ha]
  unfold W
  push_cast
  linear_combination -((a+2*j)/a * base a q j) * shift ha l j

def series (a : ℚ) (q l : ℕ) := ∑ j ∈ range (l+1), W a q l j

lemma recur (ha : Regular a) (q l : ℕ) :
    (a+q+(l+1)) * series a q (l+1) = (a+l+1) * series a q l := by
  have he := sum_congr (s₁ := range (l+2)) rfl (fun j _ => step ha q l j)
  rw [sum_range_sub',← mul_sum,sum_sub_distrib,← mul_sum,← mul_sum] at he
  have h0 : G a q (l+1) 0 = 0 := by simp [G]
  have hend : G a q (l+1) (l+2) = 0 := by simp [G,ratio]
  have last : W a q l (l+1) = 0 := by simp [W,ratio]
  have heq : (∑ j ∈ range (l+2), W a q l j) = series a q l := by
    rw [sum_range_succ,last,add_zero]; rfl
  rw [h0,hend,sub_zero,heq] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (by positivity))

/-- The summation used to convert the four-variable polynomial basis. -/
theorem telescope (ha : Regular a) (q l : ℕ) :
    series a q l = ∏ j ∈ range l, ((a+j+1)/(a+q+(j+1))) := by
  induction l with
  | zero =>
    have h0 : a ≠ 0 := by simpa using ha 0
    simp [series,W,base,ratio,h0]
  | succ l ih =>
    rw [prod_range_succ,← ih,← mul_div_assoc]
    have h1 : a+q+(l+1) ≠ 0 := by
      convert reg ha q l using 1
      ring
    exact (eq_div_iff h1).mpr (by rw [mul_comm,recur ha,mul_comm])


/-- Specialization to the half-integral parameter of the question. -/
theorem summation (q l : ℕ) :
    let A := -2*(q:ℚ)-1/2
    series A q l = ∏ j ∈ range l, ((A+j+1)/(A+q+(j+1))) :=
  telescope (parameter q) q l

section Algebra
variable {R : Type} [CommRing R]

def D (s e : R) := s^2 - 4*e
def P4 (s e y : R) := (D s e)^2 - 64*y
def P5 (s e f y z : R) := (P4 s e y)^2 - 2048*z*(s*D s e + 8*f)

theorem three (x y z : R) :
    (z+x+y)*(z+x-y)*(z-x+y)*(z-x-y) =
    D (x^2+y^2+z^2) (x^2*y^2+x^2*z^2+y^2*z^2) := by
  unfold D
  ring

/-- Here a,b denote the elementary symmetric functions in the first two squares. -/
theorem four (a b r s : R) :
    D (a+(r+s)^2) (b+a*(r+s)^2) * D (a+(r-s)^2) (b+a*(r-s)^2) =
      P4 (a+r^2+s^2) (b+a*(r^2+s^2)+r^2*s^2) (b*r^2*s^2) := by
  unfold P4 D
  ring

set_option maxHeartbeats 4000000 in
/-- Here a,b,c denote the elementary symmetric functions in the first three squares. -/
theorem five (a b c r s : R) :
    P4 (a+(r+s)^2) (b+a*(r+s)^2) (c*(r+s)^2) *
    P4 (a+(r-s)^2) (b+a*(r-s)^2) (c*(r-s)^2) =
      P5 (a+r^2+s^2) (b+a*(r^2+s^2)+r^2*s^2)
        (c+b*(r^2+s^2)+a*r^2*s^2) (c*(r^2+s^2)+b*r^2*s^2) (c*r^2*s^2) := by
  unfold P5 P4 D
  ring

/-- Chain-rule expansion of (L_1 - L_2) applied to a function of D and Y.
The inputs p,q,h,i,j stand for F_D,F_Y,F_DD,F_DY,F_YY. -/
theorem differential (u v w z b p q h i j : R) :
    let S := u+v+w+z
    let E := u*v+u*w+u*z+v*w+v*z+w*z
    let Y := u*v*w*z
    let L := fun x t : R =>
      x*(2*p+(4*x-2*S)^2*h+2*(4*x-2*S)*t*i+t^2*j)+b*((4*x-2*S)*p+t*q)
    L u (v*w*z) - L v (u*w*z) = (u-v) *
      (4*D S E*h+8*Y*i+(2+4*b)*p+w*z*(16*h-Y*j-b*q)) := by
  dsimp [D]
  ring

end Algebra
end Heron
