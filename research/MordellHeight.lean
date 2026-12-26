import OMAStatements.S_mo_213033

/-!
# The height parallelogram identity up to bounded error on y² = x³ − 3

Credit: @PythonProgrammer77, Codex (GPT-6), for MathOverflow 213033.

The map from ordered to unordered pairs of x-coordinates costs bounded
height. For the reverse bound, the componentwise square of the tensor
is a linear projection of its tensor with the unordered pair. We then
identify the action of the homogeneous addition/subtraction polynomials
on every pair of points, including coincident points and opposites.
This gives the approximate parallelogram law and a descent theorem
using the height estimates for addSubMap and the descent machinery
in mathlib. The only arithmetic input needed by descent is finiteness
of the point group modulo doubling.
-/

namespace MordellWeilSeven
open OMA.S_mo_213033 WeierstrassCurve Height
open WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open MvPolynomial
noncomputable section
variable {K : Type} [Field K]

section
variable {W : Affine K} [AdmissibleAbsValues K]

def naive (P : W.Point) := logHeight P.xRep

/-- Projection from ordered to unordered pairs costs bounded height. -/
theorem upper (W : Affine K) :
    ∃ C : ℝ, ∀ P Q : W.Point, logHeight (P.sym2x Q) ≤ C + (naive P + naive Q) := by
  let f : Fin 3 → MvPolynomial (Fin 2 × Fin 2) K :=
    ![X (0,0), X (0,1) + X (1,0), X (1,1)]
  have hf : ∀ i, (f i).IsHomogeneous 1 := by
    intro i
    fin_cases i
    · exact isHomogeneous_X K _
    · exact (isHomogeneous_X K _).add (isHomogeneous_X K _)
    · exact isHomogeneous_X K _
  obtain ⟨C,hC⟩ := logHeight_eval_le' hf
  refine ⟨C,?_⟩
  intro P Q
  let u := fun a : Fin 2 × Fin 2 => P.xRep a.1 * Q.xRep a.2
  have hu : (fun j => eval u (f j)) = P.sym2x Q := by
    funext i
    fin_cases i <;> simp [f,u,sym2x]
  simpa only [hu, Nat.cast_one, one_mul, naive, show logHeight u =
      logHeight P.xRep + logHeight Q.xRep from logHeight_fun_mul_eq P.xRep_ne_zero Q.xRep_ne_zero]
    using hC u

/-- The ordered pair squared is a linear projection of its tensor with the
unordered pair. This gives the reverse height estimate. -/
theorem lower (W : Affine K) :
    ∃ C : ℝ, ∀ P Q : W.Point, naive P + naive Q ≤ C + logHeight (P.sym2x Q) := by
  let f : Fin 2 × Fin 2 → MvPolynomial ((Fin 2 × Fin 2) × Fin 3) K :=
    Function.uncurry ![![X ((0,0),0), X ((0,1),1) - X ((0,0),2)],
                        ![X ((1,0),1) - X ((0,0),2), X ((1,1),2)]]
  have hf : ∀ i, (f i).IsHomogeneous 1 := by
    rintro ⟨i,j⟩
    fin_cases i <;> fin_cases j
    · exact isHomogeneous_X K _
    · exact (isHomogeneous_X K _).sub (isHomogeneous_X K _)
    · exact (isHomogeneous_X K _).sub (isHomogeneous_X K _)
    · exact isHomogeneous_X K _
  obtain ⟨C,hC⟩ := logHeight_eval_le' hf
  refine ⟨C,?_⟩
  intro P Q
  let u := fun a : Fin 2 × Fin 2 => P.xRep a.1 * Q.xRep a.2
  let v := fun a : (Fin 2 × Fin 2) × Fin 3 => u a.1 * P.sym2x Q a.2
  have hu : (fun j => eval v (f j)) = u ^ 2 := by
    funext ⟨i,j⟩
    fin_cases i <;> fin_cases j <;> simp [f,u,v,sym2x] <;> ring
  have hn : u ≠ 0 := by
    intro he
    obtain ⟨i,hi⟩ := Function.ne_iff.mp P.xRep_ne_zero
    obtain ⟨j,hj⟩ := Function.ne_iff.mp Q.xRep_ne_zero
    exact mul_ne_zero hi hj (congrFun he (i,j))
  have hv : logHeight v = logHeight u + logHeight (P.sym2x Q) :=
    logHeight_fun_mul_eq hn (sym2x_ne_zero P Q)
  have hh : logHeight u = naive P + naive Q :=
    logHeight_fun_mul_eq P.xRep_ne_zero Q.xRep_ne_zero
  have hb := hC v
  rw [hu,logHeight_pow,hv,hh] at hb
  push_cast at hb
  linarith

end

section
def curve (K : Type) [Field K] : Affine K := ⟨0,0,0,0,-3⟩

variable [CharZero K]

instance good : (curve K).IsElliptic := by
  constructor
  apply isUnit_iff_ne_zero.mpr
  norm_num [curve, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]

omit [CharZero K] in
lemma eqn {x y : K} (h : (curve K).Nonsingular x y) : y^2 = x^3 - 3 := by
  have e := (equation_iff _ _).mp ((nonsingular_iff _ _).mp h).1
  simp [curve] at e
  linear_combination e

lemma ns {x y : K} (h : y^2 = x^3 - 3) : (curve K).Nonsingular x y := by
  rw [nonsingular_iff, equation_iff]
  simp [curve]
  grind

omit [CharZero K] in
lemma opp (x y : K) : (curve K).negY x y = -y := by simp [curve,negY]

def transform (u : Fin 3 → K) := fun i => eval u ((curve K).addSubMap i)

omit [CharZero K] in
lemma transform_eq (s t u : K) :
    transform ![s,t,u] = ![s^2+12*t*u,2*t*s-12*u^2,t^2-4*s*u] := by
  funext i
  fin_cases i <;> simp [transform,addSubMap,curve,b₂,b₄,b₆,b₈] <;> ring_nf
  simp

omit [CharZero K] in
lemma chord {x y u v : K} (h : y^2 = x^3 - 3) (g : v^2 = u^3 - 3) (hx : x ≠ u) :
    (x-u)^2*((((y-v)/(x-u))^2 - x)-u) = x*u*(x+u)-6-2*y*v := by
  have hn := sub_ne_zero.mpr hx
  field_simp
  linear_combination h + g

omit [CharZero K] in
lemma chord_pair {x y u v : K} (h : y^2 = x^3 - 3) (g : v^2 = u^3 - 3) (hx : x ≠ u)
    {A B : K} (ha : (x-u)^2*A = x*u*(x+u)-6-2*y*v)
    (hb : (x-u)^2*B = x*u*(x+u)-6-2*y*(-v)) :
    (x-u)^2*(A*B) = (x*u)^2+12*(x+u) := by
  apply mul_left_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr hx))
  calc
    _ = ((x-u)^2*A)*((x-u)^2*B) := by ring
    _ = _ := by
      rw [ha,hb]
      linear_combination -4*v^2*h - 4*(x^3-3)*g

end

section
variable [DecidableEq K] [CharZero K]

lemma tangent {x y : K} (h : (curve K).Nonsingular x y) (hy : y ≠ 0) :
    (curve K).addX x x ((curve K).slope x x y y) = x*(x^3+24)/(4*y^2) := by
  have hn : y ≠ (curve K).negY x y := by rw [opp];grind
  rw [addX, slope_of_Y_ne rfl hn,opp]
  simp [curve,sub_neg_eq_add,← two_mul]
  field_simp
  linear_combination -32*x*(eqn h)

lemma doubled {x y : K} (h : (curve K).Nonsingular x y) :
    ∃ a : K, a ≠ 0 ∧ transform ![x*x,x+x,1] =
      a • ((Point.some x y h + Point.some x y h).sym2x 0) := by
  rw [transform_eq]
  have he := eqn h
  by_cases hy : y = 0
  · have h0 : x^3 = 3 := by rw [hy] at he;linear_combination -he
    have hn : x ≠ 0 := by intro h;rw [h] at h0;norm_num at h0
    refine ⟨27*x, mul_ne_zero (by norm_num) hn, ?_⟩
    rw [add_self_of_Y_eq (by rw [opp,hy,_root_.neg_zero]),sym2x_zero_zero]
    funext i
    fin_cases i <;> simp <;> grind
  · refine ⟨4*y^2,mul_ne_zero (by norm_num) (pow_ne_zero 2 hy),?_⟩
    have hn : y ≠ (curve K).negY x y := by rw [opp];grind
    rw [add_self_of_Y_ne hn, sym2x_some_zero, tangent h hy]
    funext i
    fin_cases i <;> simp
    · field_simp
      ring
    · linear_combination -4*he
    · ring

omit [CharZero K] in
lemma distinct {x y u v : K} (h : (curve K).Nonsingular x y)
    (g : (curve K).Nonsingular u v) (hx : x ≠ u) :
    transform ![x*u,x+u,1] = (x-u)^2 •
      ((Point.some x y h + Point.some u v g).sym2x (Point.some x y h - Point.some u v g)) := by
  rw [sub_eq_add_neg (Point.some x y h),transform_eq,neg_some,add_of_X_ne hx,add_of_X_ne hx,sym2x_some_some]
  have h1 := eqn h
  have h2 := eqn g
  have h3 : (-v)^2 = u^3-3 := (neg_sq _).trans h2
  have ha := chord h1 h2 hx
  have hb := chord h1 h3 hx
  have hc := chord_pair h1 h2 hx ha hb
  funext i
  fin_cases i <;> simp only [Pi.smul_apply,smul_eq_mul,
    addX,slope_of_X_ne hx,opp] <;>
    simp [curve]
  · simpa only [mul_one,sub_neg_eq_add] using hc.symm
  · linear_combination -ha - hb
  · ring

end

section
lemma same_x {x y v : K} (h : (curve K).Nonsingular x y) (g : (curve K).Nonsingular x v) :
    Point.some x v g = Point.some x y h ∨ Point.some x v g = -Point.some x y h := by
  rcases eq_or_eq_neg_of_sq_eq_sq v y ((eqn g).trans (eqn h).symm) with he|he
  · subst v
    exact .inl rfl
  · right
    rw [neg_some]
    have hv : v = (curve K).negY x y := he.trans (opp x y).symm
    clear he
    subst v
    rfl

theorem scale [DecidableEq K] [CharZero K] (P Q : (curve K).Point) :
    ∃ a : K, a ≠ 0 ∧ transform (P.sym2x Q) = a • ((P+Q).sym2x (P-Q)) := by
  cases P with
  | zero =>
    change ∃ a : K, a ≠ 0 ∧ transform ((0 : (curve K).Point).sym2x Q) =
      a • (((0 : (curve K).Point)+Q).sym2x (0-Q))
    refine ⟨1, one_ne_zero, ?_⟩
    rw [zero_add, zero_sub, sym2x_neg_right,one_smul]
    cases Q with
    | zero => rw [← zero_def, sym2x_zero_zero,transform_eq];simp
    | some x y h =>
      rw [sym2x_zero_some,transform_eq,sym2x_some_some]
      funext i
      fin_cases i <;> simp <;> ring
  | some x y h =>
    cases Q with
    | zero =>
      refine ⟨1, one_ne_zero, ?_⟩
      rw [← zero_def,add_zero,sub_zero,one_smul,sym2x_some_zero,transform_eq,sym2x_some_some]
      funext i
      fin_cases i <;> simp <;> ring
    | some u v g =>
      rw [sym2x_some_some]
      by_cases he : x = u
      · subst u
        rcases same_x h g with hq|hq
        · rw [hq,sub_self]
          exact doubled h
        · rw [hq,add_neg_cancel,sub_neg_eq_add,sym2x_comm]
          exact doubled h
      · exact ⟨_,pow_ne_zero 2 (sub_ne_zero.mpr he),distinct h g he⟩

theorem parallelogram (K : Type) [Field K] [DecidableEq K] [CharZero K] [AdmissibleAbsValues K] :
    ∃ C : ℝ, ∀ P Q : (curve K).Point,
      |naive (P+Q) + naive (P-Q) - 2*(naive P + naive Q)| ≤ C := by
  obtain ⟨A,ha⟩ := upper (curve K)
  obtain ⟨B,hb⟩ := lower (curve K)
  obtain ⟨C,hc⟩ := (curve K).abs_logHeight_addSubMap_sub_two_mul_logHeight_le
  refine ⟨C+max (2*A+B) (2*B+A),?_⟩
  intro P Q
  obtain ⟨a,hn,he⟩ := scale P Q
  have ht : |logHeight (transform (P.sym2x Q)) - 2 * logHeight (P.sym2x Q)| ≤ C := hc _
  rw [he,logHeight_smul_eq_logHeight _ hn,abs_le] at ht
  rw [abs_le]
  constructor
  · linarith [ha (P+Q) (P-Q), hb P Q, le_max_right (2*A+B) (2*B+A)]
  · linarith [hb (P+Q) (P-Q), ha P Q, le_max_left (2*A+B) (2*B+A)]

end

section
def fiber (x : K) : Set (curve K).Point :=
  {P | ∃ (y : K) (h : (curve K).Nonsingular x y), P = Point.some x y h}

lemma fiber_finite (x : K) : (fiber x).Finite := by
  by_cases he : ∃ y : K, (curve K).Nonsingular x y
  · obtain ⟨y,h⟩ := he
    apply ((Set.finite_singleton (-Point.some x y h)).insert (Point.some x y h)).subset
    rintro P ⟨v,g,rfl⟩
    exact same_x h g
  · apply (Set.finite_empty).subset
    rintro P ⟨v,g,rfl⟩
    exact (he ⟨v,g⟩).elim

theorem northcott (K : Type) [Field K] [NumberField K] :
    Northcott (naive (W := curve K)) := by
  constructor
  intro b
  have hf : {x : K | logHeight₁ x ≤ b}.Finite := Northcott.finite_le b
  apply ((hf.biUnion (t := fiber) fun i _ => fiber_finite i).insert 0).subset
  intro P hp
  cases P with
  | zero => exact .inl rfl
  | some x y h =>
    right
    refine Set.mem_iUnion₂.mpr ⟨x,?_,y,h,rfl⟩
    change logHeight₁ x ≤ b
    rw [logHeight₁_eq_logHeight]
    exact hp

theorem descent (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (h : (nsmulAddMonoidHom (α := (curve K).Point) 2).range.FiniteIndex) :
    AddGroup.FG (curve K).Point := by
  let := northcott K
  obtain ⟨C,hC⟩ := parallelogram K
  exact AddCommGroup.fg_of_descent' (h := naive) h (fun P => logHeight_nonneg P.xRep) hC

end

end
end MordellWeilSeven
