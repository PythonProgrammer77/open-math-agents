import OMAStatements.S_mo_351829

/-!
# A counterexample to MathOverflow 351829

Credit: @PythonProgrammer77. The registered formulation is due to @matteson.
Source: https://mathoverflow.net/questions/351829/positive-definiteness-of-matrix

Choose the positive definite matrix with rows (5,2) and (2,1), and test
the quadratic form on (3,-2). The inverse has rows (1,-2) and (-2,5).
For the corresponding density let m(i,j) denote the normalized monomial
moments. Integration by parts in each coordinate expresses every moment of
total degree at most 12 in terms of nine moments with i,j at most two.
Nine explicit squares of sextic polynomials give linear inequalities on
those moments. All coefficients and the resulting bounds are rational.

Writing P = 3x-2y+1 and S = -x+3y-149/100, we prove that the expectation of
(P-EP)^2 (S-ES) is strictly positive. Its negative is the quadratic
form from the original question in the chosen direction.
-/

open scoped BigOperators Matrix
open MeasureTheory

namespace OMA.S_mo_351829.Counterexample

def sigma : Mat := !![5,2;2,1]
def precision : Mat := !![1,-2;-2,5]
def testVector : Vec := ![3,-2]

lemma sigma_inv : sigma⁻¹ = precision := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sigma, precision, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

lemma sigma_pos : sigma.PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  constructor
  · change sigma.conjTranspose = sigma
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro z hz
    simp [sigma, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    by_cases h : z 0 = 0
    · have k : z 1 ≠ 0 := by
        intro k
        apply hz
        ext i
        fin_cases i <;> assumption
      rw [h]
      nlinarith [sq_pos_of_ne_zero k]
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (2*z 0+z 1)]

noncomputable def weight (x y : ℝ) : ℝ :=
  Real.exp (-((x-2*y+1)^2+(y-1)^2+x^4+y^4))

lemma density_eq (x : Vec) : density sigma x = weight (x 0) (x 1) := by
  unfold density weight
  rw [sigma_inv]
  congr 1
  have ha (a : ℝ) : |a|^4 = a^4 := by rw [show 4 = 2*2 by decide, pow_mul, sq_abs, ← pow_mul]
  simp [precision, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two, ha]
  ring

lemma field_eq : sigma⁻¹ *ᵥ v = ![-1,3] := by
  rw [sigma_inv]
  ext i
  fin_cases i <;> norm_num [precision,v,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

lemma test_nonneg (h : (thirdMomentMatrix sigma).PosSemidef) :
    0 ≤ 9 * thirdMomentMatrix sigma 0 0 - 6 * thirdMomentMatrix sigma 0 1 -
      6 * thirdMomentMatrix sigma 1 0 + 4 * thirdMomentMatrix sigma 1 1 := by
  have hx := (Matrix.posSemidef_iff_dotProduct_mulVec.mp h).2 testVector
  norm_num [testVector,Matrix.mulVec,dotProduct,Fin.sum_univ_two] at hx
  linarith

end OMA.S_mo_351829.Counterexample

open scoped BigOperators Matrix Topology
open MeasureTheory Filter

namespace OMA.S_mo_351829.Counterexample
noncomputable section

abbrev Plane := ℝ × ℝ
def kernel (i j : ℕ) (z : Plane) : ℝ := z.1^i * z.2^j * weight z.1 z.2
def gauss (n : ℕ) (x : ℝ) : ℝ := |x|^n * Real.exp (-x^2)

lemma gauss_int (n : ℕ) : Integrable (gauss n) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (s := (n:ℝ)) (b := 1)
    (by norm_num) (by exact_mod_cast (show (-1 : ℤ) < (n:ℤ) by omega))
  convert h.norm using 1
  ext x
  simp [gauss, Real.rpow_natCast, Real.norm_eq_abs, abs_mul,
    abs_of_pos (Real.exp_pos _), abs_pow]

lemma weight_dom (x y : ℝ) :
    weight x y ≤ Real.exp 1 * Real.exp (-x^2) * Real.exp (-y^2) := by
  unfold weight
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg (x^2-1/2), sq_nonneg (y^2-1/2),
    sq_nonneg (x-2*y+1), sq_nonneg (y-1)]

lemma kernel_int (i j : ℕ) : Integrable (kernel i j) := by
  have h := ((gauss_int i).mul_prod (gauss_int j)).const_mul (Real.exp 1)
  apply h.mono'
  · unfold kernel weight
    fun_prop
  · filter_upwards with z
    rw [Real.norm_eq_abs]
    simp only [kernel, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
    have hpositive : 0 < weight z.1 z.2 := Real.exp_pos _
    rw [abs_of_pos hpositive]
    calc
      _ ≤ |z.1|^i * |z.2|^j * (Real.exp 1 * Real.exp (-z.1^2) * Real.exp (-z.2^2)) :=
        mul_le_mul_of_nonneg_left (weight_dom z.1 z.2) (by positivity)
      _ = _ := by dsimp [gauss]; ring

def mass : ℝ := ∫ z : Plane, weight z.1 z.2
lemma mass_pos : 0 < mass := by
  apply integral_exp_pos
  have h : (kernel 0 0) = (fun z : Plane => weight z.1 z.2) := by funext z; simp [kernel]
  exact h ▸ kernel_int 0 0

def moment (i j : ℕ) : ℝ := (∫ z, kernel i j z) / mass
lemma moment_zero : moment 0 0 = 1 := by
  unfold moment
  simp only [kernel,pow_zero,one_mul]
  exact div_self mass_pos.ne'

lemma partial_x (x y : ℝ) :
    HasDerivAt (fun t => weight t y)
      (-(4*x^3+2*x-4*y+2) * weight x y) x := by
  unfold weight
  have a := (((hasDerivAt_id x).sub_const (2*y)).add_const 1).pow 2
  have b := (hasDerivAt_id x).pow 4
  convert (((a.add_const ((y-1)^2)).add b).add_const (y^4)).neg.exp using 1 <;>
    dsimp <;> ring

lemma partial_y (x y : ℝ) :
    HasDerivAt (fun t => weight x t)
      (-(4*y^3+10*y-4*x-6) * weight x y) y := by
  unfold weight
  have a := ((((hasDerivAt_id y).const_mul 2).const_sub x).add_const 1).pow 2
  have b := ((hasDerivAt_id y).sub_const 1).pow 2
  have c := (hasDerivAt_id y).pow 4
  convert (((a.add b).add_const (x^4)).add c).neg.exp using 1 <;>
    dsimp <;> ring

def derivX (i j : ℕ) (z : Plane) : ℝ :=
  i * kernel (i-1) j z - 4*kernel (i+3) j z - 2*kernel (i+1) j z +
  4*kernel i (j+1) z - 2*kernel i j z

def derivY (i j : ℕ) (z : Plane) : ℝ :=
  j * kernel i (j-1) z - 4*kernel i (j+3) z - 10*kernel i (j+1) z +
  4*kernel (i+1) j z + 6*kernel i j z

lemma kernel_dx (i j : ℕ) (x y : ℝ) :
    HasDerivAt (fun t => kernel i j (t,y)) (derivX i j (x,y)) x := by
  have h := ((((hasDerivAt_id x).pow i).mul_const (y^j)).mul (partial_x x y))
  convert h using 1 <;> first | rfl | (simp only [kernel,derivX,pow_add,Pi.pow_apply,id_eq]; ring)

lemma kernel_dy (i j : ℕ) (x y : ℝ) :
    HasDerivAt (fun t => kernel i j (x,t)) (derivY i j (x,y)) y := by
  have h := ((((hasDerivAt_id y).pow j).const_mul (x^i)).mul (partial_y x y))
  convert h using 1 <;> first | rfl | (simp only [kernel,derivY,pow_add,Pi.pow_apply,id_eq]; ring)

end
end OMA.S_mo_351829.Counterexample

open scoped BigOperators Matrix
open MeasureTheory

namespace OMA.S_mo_351829.Counterexample
noncomputable section

abbrev Terms := List (ℝ × ℕ × ℕ)

def evaluate : Terms → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | (c,i,j)::ts, x, y => c*x^i*y^j + evaluate ts x y

def combine : Terms → ℝ
  | [] => 0
  | (c,i,j)::ts => c * moment i j + combine ts

def integrand (l : Terms) (z : Plane) := evaluate l z.1 z.2 * weight z.1 z.2

lemma integrand_cons (c : ℝ) (i j : ℕ) (ts : Terms) (z : Plane) :
    integrand ((c,i,j)::ts) z = c * kernel i j z + integrand ts z := by
  dsimp [integrand,evaluate,kernel]
  ring

lemma integrand_int (ts : Terms) : Integrable (integrand ts) := by
  induction ts with
  | nil =>
    change Integrable (fun z : Plane => 0 * weight z.1 z.2)
    simp
  | cons t ts ih =>
    obtain ⟨c,i,j⟩ := t
    exact (show (integrand ((c,i,j)::ts)) = (fun z => c * kernel i j z + integrand ts z) from
      funext (integrand_cons c i j ts)) ▸ (((kernel_int i j).const_mul c).add ih)

lemma polynomial_integral (ts : Terms) :
    (∫ z, integrand ts z) = combine ts * mass := by
  induction ts with
  | nil => simp [integrand,evaluate,combine]
  | cons t ts ih =>
    obtain ⟨c,i,j⟩ := t
    simp only [integrand_cons, integral_add ((kernel_int i j).const_mul c) (integrand_int ts),
      integral_const_mul, ih, combine, moment]
    field_simp [mass_pos.ne']

lemma combine_nonneg (ts : Terms) (h : ∀ x y, 0 ≤ evaluate ts x y) : 0 ≤ combine ts := by
  have hp : 0 ≤ ∫ z, integrand ts z := integral_nonneg fun z =>
    mul_nonneg (h z.1 z.2) (Real.exp_pos _).le
  rw [polynomial_integral] at hp
  exact nonneg_of_mul_nonneg_left hp mass_pos

def dxTerms (i j : ℕ) : Terms :=
  [(i,i-1,j),(-4,i+3,j),(-2,i+1,j),(4,i,j+1),(-2,i,j)]

def dyTerms (i j : ℕ) : Terms :=
  [(j,i,j-1),(-4,i,j+3),(-10,i,j+1),(4,i+1,j),(6,i,j)]

lemma dx_eq (i j : ℕ) (z : Plane) : integrand (dxTerms i j) z = derivX i j z := by
  simp [dxTerms,integrand,evaluate,derivX,kernel]
  ring

lemma dy_eq (i j : ℕ) (z : Plane) : integrand (dyTerms i j) z = derivY i j z := by
  simp [dyTerms,integrand,evaluate,derivY,kernel]
  ring

theorem recurrenceX (i j : ℕ) :
    4*moment (i+3) j = i * moment (i-1) j - 2*moment (i+1) j +
      4*moment i (j+1) - 2*moment i j := by
  have hd := integrand_int (dxTerms i j)
  have h : (∫ z, integrand (dxTerms i j) z) = 0 := by
    rw [Measure.volume_eq_prod ℝ ℝ, integral_prod_symm _ hd]
    apply integral_eq_zero_of_ae
    filter_upwards [hd.prod_left_ae,(kernel_int i j).prod_left_ae] with y hy hky
    exact integral_eq_zero_of_hasDerivAt_of_integrable
      (fun x => (dx_eq i j (x,y)) ▸ kernel_dx i j x y) hy hky
  rw [polynomial_integral] at h
  have hc := (mul_eq_zero.mp h).resolve_right mass_pos.ne'
  simp only [dxTerms,combine] at hc
  linarith

theorem recurrenceY (i j : ℕ) :
    4*moment i (j+3) = j * moment i (j-1) - 10*moment i (j+1) +
      4*moment (i+1) j + 6*moment i j := by
  have hd := integrand_int (dyTerms i j)
  have h : (∫ z, integrand (dyTerms i j) z) = 0 := by
    rw [Measure.volume_eq_prod ℝ ℝ, integral_prod _ hd]
    apply integral_eq_zero_of_ae
    filter_upwards [hd.prod_right_ae,(kernel_int i j).prod_right_ae] with x hx hkx
    exact integral_eq_zero_of_hasDerivAt_of_integrable
      (fun y => (dy_eq i j (x,y)) ▸ kernel_dy i j x y) hx hkx
  rw [polynomial_integral] at h
  have hc := (mul_eq_zero.mp h).resolve_right mass_pos.ne'
  simp only [dyTerms,combine] at hc
  linarith

end
end OMA.S_mo_351829.Counterexample

open scoped BigOperators Matrix
open MeasureTheory
namespace OMA.S_mo_351829.Counterexample
noncomputable section


/- Integration by parts expresses every moment used below in terms of the nine moments of bidegree at most (2,2). -/

theorem m_0_3 : moment 0 3 = (3 + (-5) * moment 0 1 + 2 * moment 1 0) / 2 := by
  have h := recurrenceY 0 0
  norm_num1 at h
  simp only [moment_zero] at h
  linear_combination (1/4) * h

theorem m_3_0 : moment 3 0 = (-1 + 2 * moment 0 1 + (-moment 1 0)) / 2 := by
  have h := recurrenceX 0 0
  norm_num1 at h
  simp only [moment_zero] at h
  linear_combination (1/4) * h

theorem m_0_4 : moment 0 4 = (1 + 6 * moment 0 1 + (-10) * moment 0 2 + 4 * moment 1 1) / 4 := by
  have h := recurrenceY 0 1
  norm_num1 at h
  simp only [moment_zero] at h
  linear_combination (1/4) * h

theorem m_1_3 : moment 1 3 = (3 * moment 1 0 + (-5) * moment 1 1 + 2 * moment 2 0) / 2 := by
  have h := recurrenceY 1 0
  norm_num1 at h
  linear_combination (1/4) * h

theorem m_3_1 : moment 3 1 = ((-moment 0 1) + 2 * moment 0 2 + (-moment 1 1)) / 2 := by
  have h := recurrenceX 0 1
  norm_num1 at h
  linear_combination (1/4) * h

theorem m_4_0 : moment 4 0 = (1 + (-2) * moment 1 0 + 4 * moment 1 1 + (-2) * moment 2 0) / 4 := by
  have h := recurrenceX 1 0
  norm_num1 at h
  simp only [moment_zero] at h
  linear_combination (1/4) * h

theorem m_0_5 : moment 0 5 = (-15 + 27 * moment 0 1 + 6 * moment 0 2 + (-10) * moment 1 0 + 4 * moment 1 2) / 4 := by
  have h := recurrenceY 0 2
  norm_num1 at h
  simp only [m_0_3] at h
  linear_combination (1/4) * h

theorem m_1_4 : moment 1 4 = (moment 1 0 + 6 * moment 1 1 + (-10) * moment 1 2 + 4 * moment 2 1) / 4 := by
  have h := recurrenceY 1 1
  norm_num1 at h
  linear_combination (1/4) * h

theorem m_2_3 : moment 2 3 = (-1 + 2 * moment 0 1 + (-moment 1 0) + 3 * moment 2 0 + (-5) * moment 2 1) / 2 := by
  have h := recurrenceY 2 0
  norm_num1 at h
  simp only [m_3_0] at h
  linear_combination (1/4) * h

theorem m_3_2 : moment 3 2 = (3 + (-5) * moment 0 1 + (-moment 0 2) + 2 * moment 1 0 + (-moment 1 2)) / 2 := by
  have h := recurrenceX 0 2
  norm_num1 at h
  simp only [m_0_3] at h
  linear_combination (1/4) * h

theorem m_4_1 : moment 4 1 = (moment 0 1 + (-2) * moment 1 1 + 4 * moment 1 2 + (-2) * moment 2 1) / 4 := by
  have h := recurrenceX 1 1
  norm_num1 at h
  linear_combination (1/4) * h

theorem m_5_0 : moment 5 0 = (1 + (-2) * moment 0 1 + 3 * moment 1 0 + (-2) * moment 2 0 + 4 * moment 2 1) / 4 := by
  have h := recurrenceX 2 0
  norm_num1 at h
  simp only [m_3_0] at h
  linear_combination (1/4) * h

theorem m_0_6 : moment 0 6 = (13 + (-60) * moment 0 1 + 56 * moment 0 2 + 24 * moment 1 0 + (-40) * moment 1 1 + 8 * moment 2 0) / 8 := by
  have h := recurrenceY 0 3
  norm_num1 at h
  simp only [m_0_3, m_0_4, m_1_3] at h
  linear_combination (1/4) * h

theorem m_1_5 : moment 1 5 = ((-15) * moment 1 0 + 27 * moment 1 1 + 6 * moment 1 2 + (-10) * moment 2 0 + 4 * moment 2 2) / 4 := by
  have h := recurrenceY 1 2
  norm_num1 at h
  simp only [m_1_3] at h
  linear_combination (1/4) * h

theorem m_2_4 : moment 2 4 = ((-2) * moment 0 1 + 4 * moment 0 2 + (-2) * moment 1 1 + moment 2 0 + 6 * moment 2 1 + (-10) * moment 2 2) / 4 := by
  have h := recurrenceY 2 1
  norm_num1 at h
  simp only [m_3_1] at h
  linear_combination (1/4) * h

theorem m_3_3 : moment 3 3 = (-2 + 11 * moment 0 1 + (-10) * moment 0 2 + (-5) * moment 1 0 + 9 * moment 1 1 + (-2) * moment 2 0) / 4 := by
  have h := recurrenceX 0 3
  norm_num1 at h
  simp only [m_0_3, m_0_4, m_1_3] at h
  linear_combination (1/4) * h

theorem m_4_2 : moment 4 2 = (moment 0 2 + 6 * moment 1 0 + (-10) * moment 1 1 + (-2) * moment 1 2 + 4 * moment 2 0 + (-2) * moment 2 2) / 4 := by
  have h := recurrenceX 1 2
  norm_num1 at h
  simp only [m_1_3] at h
  linear_combination (1/4) * h

theorem m_5_1 : moment 5 1 = (moment 0 1 + (-2) * moment 0 2 + 3 * moment 1 1 + (-2) * moment 2 1 + 4 * moment 2 2) / 4 := by
  have h := recurrenceX 2 1
  norm_num1 at h
  simp only [m_3_1] at h
  linear_combination (1/4) * h

theorem m_6_0 : moment 6 0 = (1 + (-8) * moment 0 1 + 8 * moment 0 2 + 4 * moment 1 0 + (-8) * moment 1 1 + 8 * moment 2 0) / 8 := by
  have h := recurrenceX 3 0
  norm_num1 at h
  simp only [m_3_0, m_3_1, m_4_0] at h
  linear_combination (1/4) * h

theorem m_0_7 : moment 0 7 = (90 + (-137) * moment 0 1 + (-60) * moment 0 2 + 60 * moment 1 0 + 24 * moment 1 1 + (-40) * moment 1 2 + 8 * moment 2 1) / 8 := by
  have h := recurrenceY 0 4
  norm_num1 at h
  simp only [m_0_3, m_0_4, m_0_5, m_1_4] at h
  linear_combination (1/4) * h

theorem m_1_6 : moment 1 6 = (-4 + 8 * moment 0 1 + 9 * moment 1 0 + (-60) * moment 1 1 + 56 * moment 1 2 + 24 * moment 2 0 + (-40) * moment 2 1) / 8 := by
  have h := recurrenceY 1 3
  norm_num1 at h
  simp only [m_1_3, m_1_4, m_2_3] at h
  linear_combination (1/4) * h

theorem m_2_5 : moment 2 5 = (11 + (-20) * moment 0 1 + (-2) * moment 0 2 + 9 * moment 1 0 + (-2) * moment 1 2 + (-15) * moment 2 0 + 27 * moment 2 1 + 6 * moment 2 2) / 4 := by
  have h := recurrenceY 2 2
  norm_num1 at h
  simp only [m_2_3, m_3_2] at h
  linear_combination (1/4) * h

theorem m_3_4 : moment 3 4 = (-31 + 48 * moment 0 1 + 22 * moment 0 2 + (-21) * moment 1 0 + (-10) * moment 1 1 + 18 * moment 1 2 + (-4) * moment 2 1) / 8 := by
  have h := recurrenceX 0 4
  norm_num1 at h
  simp only [m_0_4, m_0_5, m_1_4] at h
  linear_combination (1/4) * h

theorem m_4_3 : moment 4 3 = (5 + (-9) * moment 0 1 + 22 * moment 1 1 + (-20) * moment 1 2 + (-10) * moment 2 0 + 18 * moment 2 1) / 8 := by
  have h := recurrenceX 1 3
  norm_num1 at h
  simp only [m_0_3, m_1_3, m_1_4, m_2_3] at h
  linear_combination (1/4) * h

theorem m_5_2 : moment 5 2 = (-5 + 9 * moment 0 1 + moment 0 2 + (-4) * moment 1 0 + 3 * moment 1 2 + 6 * moment 2 0 + (-10) * moment 2 1 + (-2) * moment 2 2) / 4 := by
  have h := recurrenceX 2 2
  norm_num1 at h
  simp only [m_2_3, m_3_2] at h
  linear_combination (1/4) * h

theorem m_6_1 : moment 6 1 = (12 + (-19) * moment 0 1 + (-8) * moment 0 2 + 8 * moment 1 0 + 4 * moment 1 1 + (-8) * moment 1 2 + 8 * moment 2 1) / 8 := by
  have h := recurrenceX 3 1
  norm_num1 at h
  simp only [m_3_1, m_3_2, m_4_1] at h
  linear_combination (1/4) * h

theorem m_7_0 : moment 7 0 = (-6 + 12 * moment 0 1 + (-5) * moment 1 0 + (-8) * moment 1 1 + 8 * moment 1 2 + 4 * moment 2 0 + (-8) * moment 2 1) / 8 := by
  have h := recurrenceX 4 0
  norm_num1 at h
  simp only [m_3_0, m_4_0, m_4_1, m_5_0] at h
  linear_combination (1/4) * h

theorem m_0_8 : moment 0 8 = (-75 + 246 * moment 0 1 + (-147) * moment 0 2 + (-120) * moment 1 0 + 164 * moment 1 1 + 24 * moment 1 2 + (-40) * moment 2 0 + 8 * moment 2 2) / 8 := by
  have h := recurrenceY 0 5
  norm_num1 at h
  simp only [m_0_4, m_0_5, m_0_6, m_1_5] at h
  linear_combination (1/4) * h

theorem m_1_7 : moment 1 7 = ((-4) * moment 0 1 + 8 * moment 0 2 + 90 * moment 1 0 + (-141) * moment 1 1 + (-60) * moment 1 2 + 60 * moment 2 0 + 24 * moment 2 1 + (-40) * moment 2 2) / 8 := by
  have h := recurrenceY 1 4
  norm_num1 at h
  simp only [m_1_3, m_1_4, m_1_5, m_2_4] at h
  linear_combination (1/4) * h

theorem m_2_6 : moment 2 6 = (-10 + 44 * moment 0 1 + (-40) * moment 0 2 + (-16) * moment 1 0 + 28 * moment 1 1 + 9 * moment 2 0 + (-60) * moment 2 1 + 56 * moment 2 2) / 8 := by
  have h := recurrenceY 2 3
  norm_num1 at h
  simp only [m_2_3, m_2_4, m_3_3] at h
  linear_combination (1/4) * h

theorem m_3_5 : moment 3 5 = (28 + (-87) * moment 0 1 + 50 * moment 0 2 + 49 * moment 1 0 + (-67) * moment 1 1 + (-10) * moment 1 2 + 18 * moment 2 0 + (-4) * moment 2 2) / 8 := by
  have h := recurrenceX 0 5
  norm_num1 at h
  simp only [m_0_5, m_0_6, m_1_5] at h
  linear_combination (1/4) * h

theorem m_4_4 : moment 4 4 = (1 + 10 * moment 0 1 + (-18) * moment 0 2 + (-62) * moment 1 0 + 104 * moment 1 1 + 44 * moment 1 2 + (-42) * moment 2 0 + (-20) * moment 2 1 + 36 * moment 2 2) / 16 := by
  have h := recurrenceX 1 4
  norm_num1 at h
  simp only [m_0_4, m_1_4, m_1_5, m_2_4] at h
  linear_combination (1/4) * h

theorem m_5_3 : moment 5 3 = (4 + (-19) * moment 0 1 + 18 * moment 0 2 + 13 * moment 1 0 + (-23) * moment 1 1 + 2 * moment 2 0 + 22 * moment 2 1 + (-20) * moment 2 2) / 8 := by
  have h := recurrenceX 2 3
  norm_num1 at h
  simp only [m_1_3, m_2_3, m_2_4, m_3_3] at h
  linear_combination (1/4) * h

theorem m_6_2 : moment 6 2 = (-10 + 32 * moment 0 1 + (-19) * moment 0 2 + (-20) * moment 1 0 + 28 * moment 1 1 + 4 * moment 1 2 + (-8) * moment 2 0 + 8 * moment 2 2) / 8 := by
  have h := recurrenceX 3 2
  norm_num1 at h
  simp only [m_3_2, m_3_3, m_4_2] at h
  linear_combination (1/4) * h

theorem m_7_1 : moment 7 1 = ((-6) * moment 0 1 + 12 * moment 0 2 + 12 * moment 1 0 + (-25) * moment 1 1 + (-8) * moment 1 2 + 8 * moment 2 0 + 4 * moment 2 1 + (-8) * moment 2 2) / 8 := by
  have h := recurrenceX 4 1
  norm_num1 at h
  simp only [m_3_1, m_4_1, m_4_2, m_5_1] at h
  linear_combination (1/4) * h

theorem m_8_0 : moment 8 0 = (1 + 8 * moment 0 1 + (-8) * moment 0 2 + (-10) * moment 1 0 + 20 * moment 1 1 + (-7) * moment 2 0 + (-8) * moment 2 1 + 8 * moment 2 2) / 8 := by
  have h := recurrenceX 5 0
  norm_num1 at h
  simp only [m_4_0, m_5_0, m_5_1, m_6_0] at h
  linear_combination (1/4) * h

theorem m_0_9 : moment 0 9 = (-509 + 683 * moment 0 1 + 504 * moment 0 2 + (-270) * moment 1 0 + (-360) * moment 1 1 + 336 * moment 1 2 + 72 * moment 2 0 + (-120) * moment 2 1) / 16 := by
  have h := recurrenceY 0 6
  norm_num1 at h
  simp only [m_0_5, m_0_6, m_0_7, m_1_6] at h
  linear_combination (1/4) * h

theorem m_1_8 : moment 1 8 = (32 + (-60) * moment 0 1 + (-4) * moment 0 2 + (-47) * moment 1 0 + 246 * moment 1 1 + (-151) * moment 1 2 + (-120) * moment 2 0 + 164 * moment 2 1 + 24 * moment 2 2) / 8 := by
  have h := recurrenceY 1 5
  norm_num1 at h
  simp only [m_1_4, m_1_5, m_1_6, m_2_5] at h
  linear_combination (1/4) * h

theorem m_2_7 : moment 2 7 = (-90 + 150 * moment 0 1 + 44 * moment 0 2 + (-70) * moment 1 0 + (-16) * moment 1 1 + 28 * moment 1 2 + 90 * moment 2 0 + (-141) * moment 2 1 + (-60) * moment 2 2) / 8 := by
  have h := recurrenceY 2 4
  norm_num1 at h
  simp only [m_2_3, m_2_4, m_2_5, m_3_4] at h
  linear_combination (1/4) * h

theorem m_3_6 : moment 3 6 = (171 + (-222) * moment 0 1 + (-176) * moment 0 2 + 87 * moment 1 0 + 148 * moment 1 1 + (-136) * moment 1 2 + (-32) * moment 2 0 + 56 * moment 2 1) / 16 := by
  have h := recurrenceX 0 6
  norm_num1 at h
  simp only [m_0_6, m_0_7, m_1_6] at h
  linear_combination (1/4) * h

theorem m_4_5 : moment 4 5 = (-45 + 83 * moment 0 1 + 10 * moment 0 2 + 20 * moment 1 0 + (-174) * moment 1 1 + 108 * moment 1 2 + 98 * moment 2 0 + (-134) * moment 2 1 + (-20) * moment 2 2) / 16 := by
  have h := recurrenceX 1 5
  norm_num1 at h
  simp only [m_0_5, m_1_5, m_1_6, m_2_5] at h
  linear_combination (1/4) * h

theorem m_5_4 : moment 5 4 = (75 + (-124) * moment 0 1 + (-38) * moment 0 2 + 59 * moment 1 0 + 26 * moment 1 1 + (-46) * moment 1 2 + (-62) * moment 2 0 + 108 * moment 2 1 + 44 * moment 2 2) / 16 := by
  have h := recurrenceX 2 4
  norm_num1 at h
  simp only [m_1_4, m_2_4, m_2_5, m_3_4] at h
  linear_combination (1/4) * h

theorem m_6_3 : moment 6 3 = (-69 + 95 * moment 0 1 + 64 * moment 0 2 + (-38) * moment 1 0 + (-60) * moment 1 1 + 56 * moment 1 2 + 32 * moment 2 0 + (-56) * moment 2 1) / 16 := by
  have h := recurrenceX 3 3
  norm_num1 at h
  simp only [m_2_3, m_3_3, m_3_4, m_4_3] at h
  linear_combination (1/4) * h

theorem m_7_2 : moment 7 2 = (22 + (-38) * moment 0 1 + (-6) * moment 0 2 + 6 * moment 1 0 + 32 * moment 1 1 + (-25) * moment 1 2 + (-20) * moment 2 0 + 28 * moment 2 1 + 4 * moment 2 2) / 8 := by
  have h := recurrenceX 4 2
  norm_num1 at h
  simp only [m_3_2, m_4_2, m_4_3, m_5_2] at h
  linear_combination (1/4) * h

theorem m_8_1 : moment 8 1 = (-16 + 29 * moment 0 1 + 8 * moment 0 2 + (-12) * moment 1 0 + (-10) * moment 1 1 + 20 * moment 1 2 + 12 * moment 2 0 + (-27) * moment 2 1 + (-8) * moment 2 2) / 8 := by
  have h := recurrenceX 5 1
  norm_num1 at h
  simp only [m_4_1, m_5_1, m_5_2, m_6_1] at h
  linear_combination (1/4) * h

theorem m_9_0 : moment 9 0 = (35 + (-54) * moment 0 1 + (-24) * moment 0 2 + 35 * moment 1 0 + 24 * moment 1 1 + (-24) * moment 1 2 + (-24) * moment 2 0 + 48 * moment 2 1) / 16 := by
  have h := recurrenceX 6 0
  norm_num1 at h
  simp only [m_5_0, m_6_0, m_6_1, m_7_0] at h
  linear_combination (1/4) * h

theorem m_0_10 : moment 0 10 = (1381 + (-3718) * moment 0 1 + 1534 * moment 0 2 + 2088 * moment 1 0 + (-2340) * moment 1 1 + (-720) * moment 1 2 + 696 * moment 2 0 + 144 * moment 2 1 + (-240) * moment 2 2) / 32 := by
  have h := recurrenceY 0 7
  norm_num1 at h
  simp only [m_0_6, m_0_7, m_0_8, m_1_7] at h
  linear_combination (1/4) * h

theorem m_1_9 : moment 1 9 = (-32 + 132 * moment 0 1 + (-120) * moment 0 2 + (-545) * moment 1 0 + 743 * moment 1 1 + 504 * moment 1 2 + (-270) * moment 2 0 + (-360) * moment 2 1 + 336 * moment 2 2) / 16 := by
  have h := recurrenceY 1 6
  norm_num1 at h
  simp only [m_1_5, m_1_6, m_1_7, m_2_6] at h
  linear_combination (1/4) * h

theorem m_2_8 : moment 2 8 = (86 + (-262) * moment 0 1 + 154 * moment 0 2 + 116 * moment 1 0 + (-142) * moment 1 1 + (-16) * moment 1 2 + (-47) * moment 2 0 + 246 * moment 2 1 + (-151) * moment 2 2) / 8 := by
  have h := recurrenceY 2 5
  norm_num1 at h
  simp only [m_2_4, m_2_5, m_2_6, m_3_5] at h
  linear_combination (1/4) * h

theorem m_3_7 : moment 3 7 = (-240 + 633 * moment 0 1 + (-242) * moment 0 2 + (-390) * moment 1 0 + 445 * moment 1 1 + 148 * moment 1 2 + (-140) * moment 2 0 + (-32) * moment 2 1 + 56 * moment 2 2) / 16 := by
  have h := recurrenceX 0 7
  norm_num1 at h
  simp only [m_0_7, m_0_8, m_1_7] at h
  linear_combination (1/4) * h

theorem m_4_6 : moment 4 6 = (41 + (-180) * moment 0 1 + 168 * moment 0 2 + 398 * moment 1 0 + (-540) * moment 1 1 + (-352) * moment 1 2 + 182 * moment 2 0 + 296 * moment 2 1 + (-272) * moment 2 2) / 32 := by
  have h := recurrenceX 1 6
  norm_num1 at h
  simp only [m_0_6, m_1_6, m_1_7, m_2_6] at h
  linear_combination (1/4) * h

theorem m_5_5 : moment 5 5 = (-70 + 215 * moment 0 1 + (-126) * moment 0 2 + (-129) * moment 1 0 + 177 * moment 1 1 + 26 * moment 1 2 + 10 * moment 2 0 + (-174) * moment 2 1 + 112 * moment 2 2) / 16 := by
  have h := recurrenceX 2 5
  norm_num1 at h
  simp only [m_1_5, m_2_5, m_2_6, m_3_5] at h
  linear_combination (1/4) * h

theorem m_6_4 : moment 6 4 = (173 + (-466) * moment 0 1 + 198 * moment 0 2 + 300 * moment 1 0 + (-364) * moment 1 1 + (-120) * moment 1 2 + 120 * moment 2 0 + 64 * moment 2 1 + (-112) * moment 2 2) / 32 := by
  have h := recurrenceX 3 4
  norm_num1 at h
  simp only [m_2_4, m_3_4, m_3_5, m_4_4] at h
  linear_combination (1/4) * h

theorem m_7_3 : moment 7 3 = (-16 + 82 * moment 0 1 + (-76) * moment 0 2 + (-95) * moment 1 0 + 141 * moment 1 1 + 64 * moment 1 2 + (-42) * moment 2 0 + (-60) * moment 2 1 + 56 * moment 2 2) / 16 := by
  have h := recurrenceX 4 3
  norm_num1 at h
  simp only [m_3_3, m_4_3, m_4_4, m_5_3] at h
  linear_combination (1/4) * h

theorem m_8_2 : moment 8 2 = (14 + (-44) * moment 0 1 + 29 * moment 0 2 + 42 * moment 1 0 + (-62) * moment 1 1 + (-10) * moment 1 2 + 10 * moment 2 0 + 32 * moment 2 1 + (-27) * moment 2 2) / 8 := by
  have h := recurrenceX 5 2
  norm_num1 at h
  simp only [m_4_2, m_5_2, m_5_3, m_6_2] at h
  linear_combination (1/4) * h

theorem m_9_1 : moment 9 1 = (-32 + 95 * moment 0 1 + (-54) * moment 0 2 + (-60) * moment 1 0 + 95 * moment 1 1 + 24 * moment 1 2 + (-24) * moment 2 0 + (-24) * moment 2 1 + 48 * moment 2 2) / 16 := by
  have h := recurrenceX 6 1
  norm_num1 at h
  simp only [m_5_1, m_6_1, m_6_2, m_7_1] at h
  linear_combination (1/4) * h

theorem m_10_0 : moment 10 0 = (17 + (-120) * moment 0 1 + 120 * moment 0 2 + 106 * moment 1 0 + (-180) * moment 1 1 + (-48) * moment 1 2 + 94 * moment 2 0 + 48 * moment 2 1 + (-48) * moment 2 2) / 32 := by
  have h := recurrenceX 7 0
  norm_num1 at h
  simp only [m_6_0, m_7_0, m_7_1, m_8_0] at h
  linear_combination (1/4) * h

theorem m_0_11 : moment 0 11 = (2943 + (-3275) * moment 0 1 + (-3898) * moment 0 2 + 922 * moment 1 0 + 3960 * moment 1 1 + (-2460) * moment 1 2 + (-1080) * moment 2 0 + 1320 * moment 2 1 + 144 * moment 2 2) / 32 := by
  have h := recurrenceY 0 8
  norm_num1 at h
  simp only [m_0_7, m_0_8, m_0_9, m_1_8] at h
  linear_combination (1/4) * h

theorem m_1_10 : moment 1 10 = (-708 + 1232 * moment 0 1 + 264 * moment 0 2 + 793 * moment 1 0 + (-3790) * moment 1 1 + 1654 * moment 1 2 + 2088 * moment 2 0 + (-2340) * moment 2 1 + (-720) * moment 2 2) / 32 := by
  have h := recurrenceY 1 7
  norm_num1 at h
  simp only [m_1_6, m_1_7, m_1_8, m_2_7] at h
  linear_combination (1/4) * h

theorem m_2_9 : moment 2 9 = (657 + (-960) * moment 0 1 + (-528) * moment 0 2 + 443 * moment 1 0 + 312 * moment 1 1 + (-288) * moment 1 2 + (-545) * moment 2 0 + 743 * moment 2 1 + 504 * moment 2 2) / 16 := by
  have h := recurrenceY 2 6
  norm_num1 at h
  simp only [m_2_5, m_2_6, m_2_7, m_3_6] at h
  linear_combination (1/4) * h

theorem m_3_8 : moment 3 8 = (-466 + 497 * moment 0 1 + 655 * moment 0 2 + (-103) * moment 1 0 + (-770) * moment 1 1 + 463 * moment 1 2 + 232 * moment 2 0 + (-284) * moment 2 1 + (-32) * moment 2 2) / 16 := by
  have h := recurrenceX 0 8
  norm_num1 at h
  simp only [m_0_8, m_0_9, m_1_8] at h
  linear_combination (1/4) * h

theorem m_4_7 : moment 4 7 = (398 + (-669) * moment 0 1 + (-180) * moment 0 2 + (-168) * moment 1 0 + 1322 * moment 1 1 + (-580) * moment 1 2 + (-780) * moment 2 0 + 898 * moment 2 1 + 296 * moment 2 2) / 32 := by
  have h := recurrenceX 1 7
  norm_num1 at h
  simp only [m_0_7, m_1_7, m_1_8, m_2_7] at h
  linear_combination (1/4) * h

theorem m_5_6 : moment 5 6 = (-519 + 750 * moment 0 1 + 432 * moment 0 2 + (-317) * moment 1 0 + (-388) * moment 1 1 + 360 * moment 1 2 + 422 * moment 2 0 + (-580) * moment 2 1 + (-352) * moment 2 2) / 32 := by
  have h := recurrenceX 2 6
  norm_num1 at h
  simp only [m_1_6, m_2_6, m_2_7, m_3_6] at h
  linear_combination (1/4) * h

theorem m_6_5 : moment 6 5 = (397 + (-473) * moment 0 1 + (-474) * moment 0 2 + 110 * moment 1 0 + 604 * moment 1 1 + (-372) * moment 1 2 + (-288) * moment 2 0 + 408 * moment 2 1 + 64 * moment 2 2) / 32 := by
  have h := recurrenceX 3 5
  norm_num1 at h
  simp only [m_2_5, m_3_5, m_3_6, m_4_5] at h
  linear_combination (1/4) * h

theorem m_7_4 : moment 7 4 = (-290 + 472 * moment 0 1 + 164 * moment 0 2 + (-41) * moment 1 0 + (-518) * moment 1 1 + 290 * moment 1 2 + 300 * moment 2 0 + (-372) * moment 2 1 + (-120) * moment 2 2) / 32 := by
  have h := recurrenceX 4 4
  norm_num1 at h
  simp only [m_3_4, m_4_4, m_4_5, m_5_4] at h
  linear_combination (1/4) * h

theorem m_8_3 : moment 8 3 = (118 + (-175) * moment 0 1 + (-88) * moment 0 2 + 65 * moment 1 0 + 134 * moment 1 1 + (-124) * moment 1 2 + (-105) * moment 2 0 + 159 * moment 2 1 + 64 * moment 2 2) / 16 := by
  have h := recurrenceX 5 3
  norm_num1 at h
  simp only [m_4_3, m_5_3, m_5_4, m_6_3] at h
  linear_combination (1/4) * h

theorem m_9_2 : moment 9 2 = (-111 + 155 * moment 0 1 + 95 * moment 0 2 + (-48) * moment 1 0 + (-120) * moment 1 1 + 95 * moment 1 2 + 96 * moment 2 0 + (-144) * moment 2 1 + (-24) * moment 2 2) / 16 := by
  have h := recurrenceX 6 2
  norm_num1 at h
  simp only [m_5_2, m_6_2, m_6_3, m_7_2] at h
  linear_combination (1/4) * h

theorem m_10_1 : moment 10 1 = (204 + (-331) * moment 0 1 + (-120) * moment 0 2 + 80 * moment 1 0 + 226 * moment 1 1 + (-180) * moment 1 2 + (-120) * moment 2 0 + 214 * moment 2 1 + 48 * moment 2 2) / 32 := by
  have h := recurrenceX 7 1
  norm_num1 at h
  simp only [m_6_1, m_7_1, m_7_2, m_8_1] at h
  linear_combination (1/4) * h

theorem m_11_0 : moment 11 0 = (-149 + 250 * moment 0 1 + 72 * moment 0 2 + (-103) * moment 1 0 + (-168) * moment 1 1 + 168 * moment 1 2 + 118 * moment 2 0 + (-204) * moment 2 1 + (-48) * moment 2 2) / 32 := by
  have h := recurrenceX 8 0
  norm_num1 at h
  simp only [m_7_0, m_8_0, m_8_1, m_9_0] at h
  linear_combination (1/4) * h

theorem m_0_12 : moment 0 12 = (-11437 + 27644 * moment 0 1 + (-7772) * moment 0 2 + (-16400) * moment 1 0 + 15464 * moment 1 1 + 8064 * moment 1 2 + (-4848) * moment 2 0 + (-2880) * moment 2 1 + 2688 * moment 2 2) / 64 := by
  have h := recurrenceY 0 9
  norm_num1 at h
  simp only [m_0_8, m_0_9, m_0_10, m_1_9] at h
  linear_combination (1/4) * h

theorem m_1_11 : moment 1 11 = (696 + (-2100) * moment 0 1 + 1256 * moment 0 2 + 3627 * moment 1 0 + (-3935) * moment 1 1 + (-3970) * moment 1 2 + 922 * moment 2 0 + 3960 * moment 2 1 + (-2460) * moment 2 2) / 32 := by
  have h := recurrenceY 1 8
  norm_num1 at h
  simp only [m_1_7, m_1_8, m_1_9, m_2_8] at h
  linear_combination (1/4) * h

theorem m_2_10 : moment 2 10 = (-1950 + 5094 * moment 0 1 + (-2040) * moment 0 2 + (-2472) * moment 1 0 + 2410 * moment 1 1 + 624 * moment 1 2 + 793 * moment 2 0 + (-3790) * moment 2 1 + 1654 * moment 2 2) / 32 := by
  have h := recurrenceY 2 7
  norm_num1 at h
  simp only [m_2_6, m_2_7, m_2_8, m_3_7] at h
  linear_combination (1/4) * h

theorem m_3_9 : moment 3 9 = (1922 + (-4533) * moment 0 1 + 1150 * moment 0 2 + 2903 * moment 1 0 + (-2723) * moment 1 1 + (-1560) * moment 1 2 + 894 * moment 2 0 + 624 * moment 2 1 + (-576) * moment 2 2) / 32 := by
  have h := recurrenceX 0 9
  norm_num1 at h
  simp only [m_0_9, m_0_10, m_1_9] at h
  linear_combination (1/4) * h

theorem m_4_8 : moment 4 8 = (-375 + 1154 * moment 0 1 + (-687) * moment 0 2 + (-1348) * moment 1 0 + 1442 * moment 1 1 + 1366 * moment 1 2 + (-246) * moment 2 0 + (-1540) * moment 2 1 + 934 * moment 2 2) / 32 := by
  have h := recurrenceX 1 8
  norm_num1 at h
  simp only [m_0_8, m_1_8, m_1_9, m_2_8] at h
  linear_combination (1/4) * h

theorem m_5_7 : moment 5 7 = (764 + (-1989) * moment 0 1 + 786 * moment 0 2 + 1174 * moment 1 0 + (-1263) * moment 1 1 + (-388) * moment 1 2 + (-108) * moment 2 0 + 1346 * moment 2 1 + (-620) * moment 2 2) / 32 := by
  have h := recurrenceX 2 7
  norm_num1 at h
  simp only [m_1_7, m_2_7, m_2_8, m_3_7] at h
  linear_combination (1/4) * h

theorem m_6_6 : moment 6 6 = (-1403 + 3420 * moment 0 1 + (-1024) * moment 0 2 + (-2228) * moment 1 0 + 2192 * moment 1 1 + 1216 * moment 1 2 + (-624) * moment 2 0 + (-896) * moment 2 1 + 832 * moment 2 2) / 64 := by
  have h := recurrenceX 3 6
  norm_num1 at h
  simp only [m_2_6, m_3_6, m_3_7, m_4_6] at h
  linear_combination (1/4) * h

theorem m_7_5 : moment 7 5 = (268 + (-826) * moment 0 1 + 484 * moment 0 2 + 703 * moment 1 0 + (-811) * moment 1 1 + (-526) * moment 1 2 + 146 * moment 2 0 + 604 * moment 2 1 + (-380) * moment 2 2) / 32 := by
  have h := recurrenceX 4 5
  norm_num1 at h
  simp only [m_3_5, m_4_5, m_4_6, m_5_5] at h
  linear_combination (1/4) * h

theorem m_8_4 : moment 8 4 = (-299 + 812 * moment 0 1 + (-358) * moment 0 2 + (-622) * moment 1 0 + 770 * moment 1 1 + 268 * moment 1 2 + (-83) * moment 2 0 + (-538) * moment 2 1 + 326 * moment 2 2) / 32 := by
  have h := recurrenceX 5 4
  norm_num1 at h
  simp only [m_4_4, m_5_4, m_5_5, m_6_4] at h
  linear_combination (1/4) * h

theorem m_9_3 : moment 9 3 = (282 + (-757) * moment 0 1 + 318 * moment 0 2 + 511 * moment 1 0 + (-583) * moment 1 1 + (-240) * moment 1 2 + 142 * moment 2 0 + 312 * moment 2 1 + (-288) * moment 2 2) / 32 := by
  have h := recurrenceX 6 3
  norm_num1 at h
  simp only [m_5_3, m_6_3, m_6_4, m_7_3] at h
  linear_combination (1/4) * h

theorem m_10_2 : moment 10 2 = (-174 + 552 * moment 0 1 + (-331) * moment 0 2 + (-426) * moment 1 0 + 538 * moment 1 1 + 226 * moment 1 2 + (-120) * moment 2 0 + (-240) * moment 2 1 + 214 * moment 2 2) / 32 := by
  have h := recurrenceX 7 2
  norm_num1 at h
  simp only [m_6_2, m_7_2, m_7_3, m_8_2] at h
  linear_combination (1/4) * h

theorem m_11_1 : moment 11 1 = (120 + (-377) * moment 0 1 + 250 * moment 0 2 + 348 * moment 1 0 + (-523) * moment 1 1 + (-168) * moment 1 2 + 104 * moment 2 0 + 238 * moment 2 1 + (-204) * moment 2 2) / 32 := by
  have h := recurrenceX 8 1
  norm_num1 at h
  simp only [m_7_1, m_8_1, m_8_2, m_9_1] at h
  linear_combination (1/4) * h

theorem m_12_0 : moment 12 0 = (-197 + 752 * moment 0 1 + (-432) * moment 0 2 + (-596) * moment 1 0 + 872 * moment 1 1 + 192 * moment 1 2 + (-268) * moment 2 0 + (-384) * moment 2 1 + 384 * moment 2 2) / 64 := by
  have h := recurrenceX 9 0
  norm_num1 at h
  simp only [m_8_0, m_9_0, m_9_1, m_10_0] at h
  linear_combination (1/4) * h

end
end OMA.S_mo_351829.Counterexample

open scoped BigOperators Matrix
open MeasureTheory
namespace OMA.S_mo_351829.Counterexample
noncomputable section


/- Nine explicit integer polynomials of degree six give the square inequalities.
The rational bounds only use that these squares have nonnegative expectation. -/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem square_bound_0 : 0 ≤ 3653105 + (-3328416) * moment 0 1 + (-4427056) * moment 0 2 + (-242020) * moment 1 0 + 7819768 * moment 1 1 + (-2690336) * moment 1 2 + (-5513664) * moment 2 0 + 3241488 * moment 2 1 + 2020024 * moment 2 2 := by
  let ts : Terms := [(16,0,0), (-8,0,3), (24,0,4), (-16,0,5), (1,0,6), (-6,0,7), (13,0,8), (-12,0,9), (4,0,10), (8,1,0), (40,1,1), (-8,1,2), (-50,1,3), (76,1,4), (-4,1,5), (-14,1,6), (-52,1,7), (92,1,8), (-64,1,9), (16,1,10), (-447,2,0), (10,2,1), (39,2,2), (10,2,3), (-335,2,4), (324,2,5), (8,2,6), (-190,2,7), (218,2,8), (-100,2,9), (16,2,10), (-136,3,0), (-664,3,1), (172,3,2), (646,3,3), (-1206,3,4), (414,3,5), (252,3,6), (-328,3,7), (196,3,8), (-40,3,9), (3930,4,0), (-64,4,1), (-302,4,2), (1044,4,3), (88,4,4), (-766,4,5), (440,4,6), (-252,4,7), (57,4,8), (544,5,0), (2494,5,1), (-998,5,2), (-704,5,3), (2258,5,4), (-1128,5,5), (218,5,6), (-72,5,7), (-11517,6,0), (210,6,1), (127,6,2), (-2102,6,3), (903,6,4), (110,6,5), (16,6,6), (-794,7,0), (-3564,7,1), (1488,7,2), (-426,7,3), (-846,7,4), (346,7,5), (14586,8,0), (-256,8,1), (521,8,2), (874,8,3), (-434,8,4), (446,9,0), (2064,9,1), (-576,9,2), (368,9,3), (-8199,10,0), (92,10,1), (-303,10,2), (-82,11,0), (-410,11,1), (1681,12,0)]
  have h := combine_nonneg ts (fun x y => by
    change 0 ≤ evaluate ts x y
    calc
      0 ≤ (-4 + (-x) + (-5) * x*y + 56 * x^2 + y^3 + x*y^2 + 3 * x^3 + (-3) * y^4 + 6 * x*y^3 + (-2) * x^2*y^2 + 13 * x^3*y + (-100) * x^4 + 2 * y^5 + (-10) * x*y^4 + 10 * x^2*y^3 + (-7) * x^3*y^2 + x^4*y + (-x^5) + 4 * x*y^5 + (-5) * x^2*y^4 + 4 * x^3*y^3 + (-4) * x^4*y^2 + (-5) * x^5*y + 41 * x^6)^2 := sq_nonneg _
      _ = evaluate ts x y := by dsimp [ts,evaluate]; ring)
  simp only [ts,combine,moment_zero,m_0_3,m_3_0,m_0_4,m_1_3,m_3_1,m_4_0,m_0_5,m_1_4,m_2_3,m_3_2,m_4_1,m_5_0,m_0_6,m_1_5,m_2_4,m_3_3,m_4_2,m_5_1,m_6_0,m_0_7,m_1_6,m_2_5,m_3_4,m_4_3,m_5_2,m_6_1,m_7_0,m_0_8,m_1_7,m_2_6,m_3_5,m_4_4,m_5_3,m_6_2,m_7_1,m_8_0,m_0_9,m_1_8,m_2_7,m_3_6,m_4_5,m_5_4,m_6_3,m_7_2,m_8_1,m_9_0,m_0_10,m_1_9,m_2_8,m_3_7,m_4_6,m_5_5,m_6_4,m_7_3,m_8_2,m_9_1,m_10_0,m_1_10,m_2_9,m_3_8,m_4_7,m_5_6,m_6_5,m_7_4,m_8_3,m_9_2,m_10_1,m_11_0,m_2_10,m_3_9,m_4_8,m_5_7,m_6_6,m_7_5,m_8_4,m_9_3,m_10_2,m_11_1,m_12_0] at h
  linear_combination (64/1 : ℝ) * h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem square_bound_1 : 0 ≤ 22290151 + (-23969268) * moment 0 1 + (-31233168) * moment 0 2 + (-2330372) * moment 1 0 + 49916008 * moment 1 1 + (-16540416) * moment 1 2 + (-20617412) * moment 2 0 + 16173000 * moment 2 1 + 10673872 * moment 2 2 := by
  let ts : Terms := [(1,0,0), (8,0,1), (-2,0,2), (-80,0,3), (97,0,4), (254,0,5), (-472,0,6), (-166,0,7), (760,0,8), (-176,0,9), (-359,0,10), (80,0,11), (64,0,12), (-6,1,0), (30,1,1), (314,1,2), (-360,1,3), (-1078,1,4), (1762,1,5), (1564,1,6), (-2774,1,7), (-806,1,8), (1922,1,9), (-42,1,10), (-400,1,11), (-35,2,0), (-370,2,1), (953,2,2), (2076,2,3), (-3692,2,4), (-1774,2,5), (4795,2,6), (-1978,2,7), (-99,2,8), (230,2,9), (113,2,10), (154,3,0), (-1204,3,1), (-2980,3,2), (5846,3,3), (-536,3,4), (-10230,3,5), (8862,3,6), (1084,3,7), (-5134,3,8), (2176,3,9), (526,4,0), (2320,4,1), (-7916,4,2), (-234,4,3), (12932,4,4), (-11192,4,5), (4625,4,6), (-1104,4,7), (-1048,4,8), (-820,5,0), (7030,5,1), (4108,5,2), (-14696,5,3), (20962,5,4), (-14470,5,5), (8032,5,6), (-2126,5,7), (-2273,6,0), (-4500,6,1), (17908,6,2), (-18768,6,3), (11903,6,4), (-8096,6,5), (4916,6,6), (1614,7,0), (-14024,7,1), (4470,7,2), (-1264,7,3), (-3684,7,4), (114,7,5), (3972,8,0), (2448,8,1), (-9599,8,2), (9100,8,3), (-4463,8,4), (-1242,9,0), (9996,9,1), (-3702,9,2), (3372,9,3), (-2880,10,0), (-234,10,1), (846,10,2), (324,11,0), (-2268,11,1), (729,12,0)]
  have h := combine_nonneg ts (fun x y => by
    change 0 ≤ evaluate ts x y
    calc
      0 ≤ (-1 + (-4) * y + 3 * x + 9 * y^2 + (-27) * x*y + 22 * x^2 + 4 * y^3 + (-22) * x*y^2 + 16 * x^2*y + (-11) * x^3 + (-24) * y^4 + 37 * x*y^3 + (-44) * x^2*y^2 + 100 * x^3*y + (-54) * x^4 + 5 * y^5 + 13 * x*y^4 + 75 * x^2*y^3 + (-57) * x^3*y^2 + 5 * x^4*y + 6 * x^5 + 8 * y^6 + (-25) * x*y^5 + (-32) * x^2*y^4 + 36 * x^3*y^3 + (-17) * x^4*y^2 + (-42) * x^5*y + 27 * x^6)^2 := sq_nonneg _
      _ = evaluate ts x y := by dsimp [ts,evaluate]; ring)
  simp only [ts,combine,moment_zero,m_0_3,m_3_0,m_0_4,m_1_3,m_3_1,m_4_0,m_0_5,m_1_4,m_2_3,m_3_2,m_4_1,m_5_0,m_0_6,m_1_5,m_2_4,m_3_3,m_4_2,m_5_1,m_6_0,m_0_7,m_1_6,m_2_5,m_3_4,m_4_3,m_5_2,m_6_1,m_7_0,m_0_8,m_1_7,m_2_6,m_3_5,m_4_4,m_5_3,m_6_2,m_7_1,m_8_0,m_0_9,m_1_8,m_2_7,m_3_6,m_4_5,m_5_4,m_6_3,m_7_2,m_8_1,m_9_0,m_0_10,m_1_9,m_2_8,m_3_7,m_4_6,m_5_5,m_6_4,m_7_3,m_8_2,m_9_1,m_10_0,m_0_11,m_1_10,m_2_9,m_3_8,m_4_7,m_5_6,m_6_5,m_7_4,m_8_3,m_9_2,m_10_1,m_11_0,m_0_12,m_1_11,m_2_10,m_3_9,m_4_8,m_5_7,m_6_6,m_7_5,m_8_4,m_9_3,m_10_2,m_11_1,m_12_0] at h
  linear_combination (64/1 : ℝ) * h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem square_bound_2 : 0 ≤ -29111329 + 62203824 * moment 0 1 + (-6316552) * moment 0 2 + (-61002580) * moment 1 0 + 93379612 * moment 1 1 + (-4666456) * moment 1 2 + (-40456462) * moment 2 0 + 35071852 * moment 2 1 + (-3107204) * moment 2 2 := by
  let ts : Terms := [(1,0,0), (-14,0,1), (37,0,2), (220,0,3), (-1096,0,4), (506,0,5), (5274,0,6), (-12640,0,7), (12292,0,8), (-5308,0,9), (601,0,10), (124,0,11), (4,0,12), (4,1,0), (-34,1,1), (-38,1,2), (880,1,3), (-1892,1,4), (-2744,1,5), (17742,1,6), (-32028,1,7), (28908,1,8), (-13040,1,9), (2080,1,10), (160,1,11), (2,2,0), (2,2,1), (-55,2,2), (76,2,3), (282,2,4), (-1692,2,5), (5708,2,6), (-11596,2,7), (12948,2,8), (-7322,2,9), (1652,2,10), (-4,3,0), (-36,3,1), (564,3,2), (-1256,3,3), (-3586,3,4), (18898,3,5), (-30834,3,6), (23318,3,7), (-7914,3,8), (844,3,9), (9,4,0), (-184,4,1), (680,4,2), (1104,4,3), (-11152,4,4), (25908,4,5), (-28696,4,6), (15986,4,7), (-3659,4,8), (20,5,0), (-108,5,1), (-96,5,2), (1488,5,3), (-3188,5,4), (3030,5,5), (-1680,5,6), (546,5,7), (12,6,1), (457,6,2), (-3390,6,3), (8139,6,4), (-7842,6,5), (2599,6,6), (-4,7,0), (-158,7,1), (1564,7,2), (-4790,7,3), (5794,7,4), (-2384,7,5), (16,8,0), (-260,8,1), (1162,8,2), (-1918,8,3), (1019,8,4), (16,9,0), (-128,9,1), (312,9,2), (-230,9,3), (4,10,0), (-20,10,1), (25,10,2)]
  have h := combine_nonneg ts (fun x y => by
    change 0 ≤ evaluate ts x y
    calc
      0 ≤ (-1 + 7 * y + (-2) * x + 6 * y^2 + 3 * x*y + x^2 + (-68) * y^3 + 28 * x*y^2 + 90 * y^4 + (-90) * x*y^3 + (-18) * x^2*y^2 + 21 * x^3*y + (-4) * x^4 + (-31) * y^5 + 100 * x*y^4 + 32 * x^2*y^3 + (-71) * x^3*y^2 + 22 * x^4*y + (-2) * x^5 + (-2) * y^6 + (-40) * x*y^5 + (-13) * x^2*y^4 + 49 * x^3*y^3 + (-23) * x^4*y^2 + 5 * x^5*y)^2 := sq_nonneg _
      _ = evaluate ts x y := by dsimp [ts,evaluate]; ring)
  simp only [ts,combine,moment_zero,m_0_3,m_3_0,m_0_4,m_1_3,m_3_1,m_4_0,m_0_5,m_1_4,m_2_3,m_3_2,m_4_1,m_5_0,m_0_6,m_1_5,m_2_4,m_3_3,m_4_2,m_5_1,m_0_7,m_1_6,m_2_5,m_3_4,m_4_3,m_5_2,m_6_1,m_7_0,m_0_8,m_1_7,m_2_6,m_3_5,m_4_4,m_5_3,m_6_2,m_7_1,m_8_0,m_0_9,m_1_8,m_2_7,m_3_6,m_4_5,m_5_4,m_6_3,m_7_2,m_8_1,m_9_0,m_0_10,m_1_9,m_2_8,m_3_7,m_4_6,m_5_5,m_6_4,m_7_3,m_8_2,m_9_1,m_10_0,m_0_11,m_1_10,m_2_9,m_3_8,m_4_7,m_5_6,m_6_5,m_7_4,m_8_3,m_9_2,m_10_1,m_0_12,m_1_11,m_2_10,m_3_9,m_4_8,m_5_7,m_6_6,m_7_5,m_8_4,m_9_3,m_10_2] at h
  linear_combination (64/1 : ℝ) * h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem square_bound_3 : 0 ≤ -128185654 + 215118148 * moment 0 1 + 57883019 * moment 0 2 + (-76086128) * moment 1 0 + (-110461710) * moment 1 1 + 128622958 * moment 1 2 + 94597395 * moment 2 0 + (-171792010) * moment 2 1 + (-24292376) * moment 2 2 := by
  let ts : Terms := [(16,0,2), (48,0,3), (-292,0,4), (-332,0,5), (2289,0,6), (-1360,0,7), (-3780,0,8), (4628,0,9), (756,0,10), (-3128,0,11), (1156,0,12), (-8,1,1), (-68,1,2), (462,1,3), (1078,1,4), (-6156,1,5), (2662,1,6), (14092,1,7), (-15432,1,8), (-5108,1,9), (13240,1,10), (-4760,1,11), (1,2,0), (-10,2,1), (-271,2,2), (-668,2,3), (5888,2,4), (-3032,2,5), (-16723,2,6), (18700,2,7), (8420,2,8), (-19392,2,9), (7076,2,10), (6,3,0), (116,3,1), (-146,3,2), (-3262,3,3), (3802,3,4), (9748,3,5), (-15064,3,6), (-4216,3,7), (14960,3,8), (-5976,3,9), (1,4,0), (186,4,1), (1297,4,2), (-3166,4,3), (-5034,4,4), (11698,4,5), (1932,4,6), (-11864,4,7), (4988,4,8), (-46,5,0), (-288,5,1), (2004,5,2), (2338,5,3), (-8028,5,4), (-474,5,5), (8628,5,6), (-3976,5,7), (-44,6,0), (-680,6,1), (-714,6,2), (4376,6,3), (-322,6,4), (-5908,6,5), (3264,6,6), (118,7,0), (-60,7,1), (-2194,7,2), (596,7,3), (3328,7,4), (-2116,7,5), (133,8,0), (710,8,1), (-461,8,2), (-1386,8,3), (1037,8,4), (-114,9,0), (332,9,1), (628,9,2), (-550,9,3), (-123,10,0), (-222,10,1), (277,10,2), (36,11,0), (-132,11,1), (36,12,0)]
  have h := combine_nonneg ts (fun x y => by
    change 0 ≤ evaluate ts x y
    calc
      0 ≤ ((-4) * y + x + (-6) * y^2 + 7 * x*y + 3 * x^2 + 41 * y^3 + (-58) * x*y^2 + 21 * x^2*y + (-4) * x^3 + (-20) * y^4 + 19 * x*y^3 + (-14) * x^2*y^2 + 14 * x^3*y + (-11) * x^4 + (-46) * y^5 + 100 * x*y^4 + (-36) * x^2*y^3 + 22 * x^3*y^2 + (-13) * x^4*y + 3 * x^5 + 34 * y^6 + (-70) * x*y^5 + 32 * x^2*y^4 + (-22) * x^3*y^3 + 13 * x^4*y^2 + (-11) * x^5*y + 6 * x^6)^2 := sq_nonneg _
      _ = evaluate ts x y := by dsimp [ts,evaluate]; ring)
  simp only [ts,combine,moment_zero,m_0_3,m_3_0,m_0_4,m_1_3,m_3_1,m_4_0,m_0_5,m_1_4,m_2_3,m_3_2,m_4_1,m_5_0,m_0_6,m_1_5,m_2_4,m_3_3,m_4_2,m_5_1,m_6_0,m_0_7,m_1_6,m_2_5,m_3_4,m_4_3,m_5_2,m_6_1,m_7_0,m_0_8,m_1_7,m_2_6,m_3_5,m_4_4,m_5_3,m_6_2,m_7_1,m_8_0,m_0_9,m_1_8,m_2_7,m_3_6,m_4_5,m_5_4,m_6_3,m_7_2,m_8_1,m_9_0,m_0_10,m_1_9,m_2_8,m_3_7,m_4_6,m_5_5,m_6_4,m_7_3,m_8_2,m_9_1,m_10_0,m_0_11,m_1_10,m_2_9,m_3_8,m_4_7,m_5_6,m_6_5,m_7_4,m_8_3,m_9_2,m_10_1,m_11_0,m_0_12,m_1_11,m_2_10,m_3_9,m_4_8,m_5_7,m_6_6,m_7_5,m_8_4,m_9_3,m_10_2,m_11_1,m_12_0] at h
  linear_combination (32/1 : ℝ) * h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem square_bound_4 : 0 ≤ 16231784 + (-34510576) * moment 0 1 + 3840089 * moment 0 2 + 13141938 * moment 1 0 + (-2276356) * moment 1 1 + (-2518270) * moment 1 2 + (-15516157) * moment 2 0 + 25620894 * moment 2 1 + 8429908 * moment 2 2 := by
  let ts : Terms := [(25,0,2), (20,0,3), (-496,0,4), (350,0,5), (2870,0,6), (-5690,0,7), (1425,0,8), (4150,0,9), (-2525,0,10), (-750,0,11), (625,0,12), (-30,1,1), (78,1,2), (706,1,3), (-2022,1,4), (-2546,1,5), (14052,1,6), (-16016,1,7), (3160,1,8), (5600,1,9), (-3420,1,10), (450,1,11), (9,2,0), (-94,2,1), (-167,2,2), (2146,2,3), (-1833,2,4), (-11078,2,5), (29434,2,6), (-27100,2,7), (5781,2,8), (5426,2,9), (-2519,2,10), (24,3,0), (-26,3,1), (-890,3,2), (2022,3,3), (4568,3,4), (-22542,3,5), (33898,3,6), (-23372,3,7), (6092,3,8), (164,3,9), (-8,4,0), (308,4,1), (-841,4,2), (-2000,4,3), (11404,4,4), (-22518,4,5), (24070,4,6), (-13378,4,7), (2900,4,8), (-68,5,0), (334,5,1), (628,5,2), (-4790,5,3), (10260,5,4), (-12160,5,5), (8692,5,6), (-2810,5,7), (-20,6,0), (-316,6,1), (1644,6,2), (-2354,6,3), (2022,6,4), (-1648,6,5), (888,6,6), (82,7,0), (-498,7,1), (248,7,2), (1092,7,3), (-1910,7,4), (814,7,5), (44,8,0), (130,8,1), (-871,8,2), (1224,8,3), (-692,8,4), (-48,9,0), (296,9,1), (-298,9,2), (204,9,3), (-32,10,0), (-6,10,1), (57,10,2), (12,11,0), (-54,11,1), (9,12,0)]
  have h := combine_nonneg ts (fun x y => by
    change 0 ≤ evaluate ts x y
    calc
      0 ≤ (5 * y + (-3) * x + 2 * y^2 + 9 * x*y + (-4) * x^2 + (-50) * y^3 + 37 * x*y^2 + (-x^2*y) + 4 * x^3 + 55 * y^4 + (-94) * x*y^3 + 52 * x^2*y^2 + (-28) * x^3*y + 6 * x^4 + 15 * y^5 + 63 * x*y^4 + (-100) * x^2*y^3 + 32 * x^3*y^2 + (-5) * x^4*y + (-2) * x^5 + (-25) * y^6 + (-9) * x*y^5 + 52 * x^2*y^4 + (-22) * x^3*y^3 + 4 * x^4*y^2 + 9 * x^5*y + (-3) * x^6)^2 := sq_nonneg _
      _ = evaluate ts x y := by dsimp [ts,evaluate]; ring)
  simp only [ts,combine,moment_zero,m_0_3,m_3_0,m_0_4,m_1_3,m_3_1,m_4_0,m_0_5,m_1_4,m_2_3,m_3_2,m_4_1,m_5_0,m_0_6,m_1_5,m_2_4,m_3_3,m_4_2,m_5_1,m_6_0,m_0_7,m_1_6,m_2_5,m_3_4,m_4_3,m_5_2,m_6_1,m_7_0,m_0_8,m_1_7,m_2_6,m_3_5,m_4_4,m_5_3,m_6_2,m_7_1,m_8_0,m_0_9,m_1_8,m_2_7,m_3_6,m_4_5,m_5_4,m_6_3,m_7_2,m_8_1,m_9_0,m_0_10,m_1_9,m_2_8,m_3_7,m_4_6,m_5_5,m_6_4,m_7_3,m_8_2,m_9_1,m_10_0,m_0_11,m_1_10,m_2_9,m_3_8,m_4_7,m_5_6,m_6_5,m_7_4,m_8_3,m_9_2,m_10_1,m_11_0,m_0_12,m_1_11,m_2_10,m_3_9,m_4_8,m_5_7,m_6_6,m_7_5,m_8_4,m_9_3,m_10_2,m_11_1,m_12_0] at h
  linear_combination (32/1 : ℝ) * h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem square_bound_5 : 0 ≤ 17870374 + (-26613782) * moment 0 1 + (-13034041) * moment 0 2 + 19913062 * moment 1 0 + 2182794 * moment 1 1 + (-27591214) * moment 1 2 + (-794394) * moment 2 0 + 19479184 * moment 2 1 + (-6685382) * moment 2 2 := by
  let ts : Terms := [(1,0,0), (-14,0,1), (73,0,2), (-124,0,3), (-322,0,4), (1790,0,5), (-2556,0,6), (-1240,0,7), (9049,0,8), (-13468,0,9), (10192,0,10), (-4056,0,11), (676,0,12), (-32,1,1), (194,1,2), (-18,1,3), (-2356,1,4), (5224,1,5), (318,1,6), (-17224,1,7), (30596,1,8), (-26292,1,9), (11752,1,10), (-2184,1,11), (-12,2,0), (122,2,1), (-202,2,2), (970,2,3), (-757,2,4), (-4870,2,5), (14452,2,6), (-17710,2,7), (11676,2,8), (-4292,2,9), (724,2,10), (-4,3,0), (290,3,1), (-884,3,2), (-634,3,3), (8850,3,4), (-13044,3,5), (290,3,6), (15326,3,7), (-13500,3,8), (3604,3,9), (46,4,0), (-274,4,1), (41,4,2), (-3982,4,3), (4382,4,4), (7094,4,5), (-19119,4,6), (15180,4,7), (-4060,4,8), (28,5,0), (-738,5,1), (1850,5,2), (386,5,3), (-11188,5,4), (14672,5,5), (-8150,5,6), (2108,5,7), (-54,6,0), (212,6,1), (577,6,2), (5942,6,3), (-5967,6,4), (902,6,5), (89,6,6), (-44,7,0), (798,7,1), (-2246,7,2), (1186,7,3), (4518,7,4), (-2920,7,5), (5,8,0), (86,8,1), (-1114,8,2), (-3440,8,3), (2714,8,4), (16,9,0), (-280,9,1), (1266,9,2), (-1478,9,3), (14,10,0), (-148,10,1), (781,10,2), (4,11,0), (-54,11,1), (1,12,0)]
  have h := combine_nonneg ts (fun x y => by
    change 0 ≤ evaluate ts x y
    calc
      0 ≤ (1 + (-7) * y + 12 * y^2 + (-16) * x*y + (-6) * x^2 + 22 * y^3 + (-15) * x*y^2 + 19 * x^2*y + (-2) * x^3 + (-79) * y^4 + 78 * x*y^3 + (-24) * x^2*y^2 + 35 * x^3*y + 5 * x^4 + 78 * y^5 + (-100) * x*y^4 + (-19) * x^2*y^3 + 41 * x^3*y^2 + (-20) * x^4*y + 2 * x^5 + (-26) * y^6 + 42 * x*y^5 + 20 * x^2*y^4 + (-37) * x^3*y^3 + 26 * x^4*y^2 + (-27) * x^5*y + x^6)^2 := sq_nonneg _
      _ = evaluate ts x y := by dsimp [ts,evaluate]; ring)
  simp only [ts,combine,moment_zero,m_0_3,m_3_0,m_0_4,m_1_3,m_3_1,m_4_0,m_0_5,m_1_4,m_2_3,m_3_2,m_4_1,m_5_0,m_0_6,m_1_5,m_2_4,m_3_3,m_4_2,m_5_1,m_6_0,m_0_7,m_1_6,m_2_5,m_3_4,m_4_3,m_5_2,m_6_1,m_7_0,m_0_8,m_1_7,m_2_6,m_3_5,m_4_4,m_5_3,m_6_2,m_7_1,m_8_0,m_0_9,m_1_8,m_2_7,m_3_6,m_4_5,m_5_4,m_6_3,m_7_2,m_8_1,m_9_0,m_0_10,m_1_9,m_2_8,m_3_7,m_4_6,m_5_5,m_6_4,m_7_3,m_8_2,m_9_1,m_10_0,m_0_11,m_1_10,m_2_9,m_3_8,m_4_7,m_5_6,m_6_5,m_7_4,m_8_3,m_9_2,m_10_1,m_11_0,m_0_12,m_1_11,m_2_10,m_3_9,m_4_8,m_5_7,m_6_6,m_7_5,m_8_4,m_9_3,m_10_2,m_11_1,m_12_0] at h
  linear_combination (32/1 : ℝ) * h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem square_bound_6 : 0 ≤ -52161531 + 125090324 * moment 0 1 + (-36762022) * moment 0 2 + (-87247040) * moment 1 0 + 64588632 * moment 1 1 + 82924956 * moment 1 2 + (-12138994) * moment 2 0 + (-81202660) * moment 2 1 + 54008848 * moment 2 2 := by
  let ts : Terms := [(1,0,0), (-12,0,1), (22,0,2), (208,0,3), (-813,0,4), (-202,0,5), (4978,0,6), (-7358,0,7), (485,0,8), (5950,0,9), (-2863,0,10), (-1176,0,11), (784,0,12), (6,1,0), (-34,1,1), (-186,1,2), (1350,1,3), (-546,1,4), (-9626,1,5), (20822,1,6), (-11186,1,7), (-7892,1,8), (8682,1,9), (-322,1,10), (-1064,1,11), (15,2,0), (6,2,1), (-747,2,2), (1236,2,3), (6444,2,4), (-21876,2,5), (22936,2,6), (-4954,2,7), (-6380,2,8), (3616,2,9), (-311,2,10), (12,3,0), (174,3,1), (-724,3,2), (-2300,3,3), (11530,3,4), (-15698,3,5), (7964,3,6), (-744,3,7), (-94,3,8), (-160,3,9), (-23,4,0), (236,4,1), (776,4,2), (-4528,4,3), (4121,4,4), (1786,4,5), (-1510,4,6), (-2068,4,7), (1234,4,8), (-56,5,0), (-158,5,1), (1828,5,2), (-636,5,3), (-5112,5,4), (5670,5,5), (-736,5,6), (-696,5,7), (-13,6,0), (-488,6,1), (80,6,2), (3268,6,3), (-4400,6,4), (1168,6,5), (399,6,6), (78,7,0), (-76,7,1), (-1516,7,2), (2036,7,3), (-482,7,4), (-200,7,5), (61,8,0), (400,8,1), (-599,8,2), (-152,8,3), (246,8,4), (-52,9,0), (178,9,1), (326,9,2), (-304,9,3), (-52,10,0), (-124,10,1), (177,10,2), (16,11,0), (-72,11,1), (16,12,0)]
  have h := combine_nonneg ts (fun x y => by
    change 0 ≤ evaluate ts x y
    calc
      0 ≤ (1 + (-6) * y + 3 * x + (-7) * y^2 + x*y + 3 * x^2 + 62 * y^3 + (-66) * x*y^2 + 18 * x^2*y + (-3) * x^3 + (-59) * y^4 + 100 * x*y^3 + (-47) * x^2*y^2 + 12 * x^3*y + (-7) * x^4 + (-21) * y^5 + (-20) * x*y^4 + 42 * x^2*y^3 + 10 * x^3*y^2 + (-11) * x^4*y + 2 * x^5 + 28 * y^6 + (-19) * x*y^5 + (-12) * x^2*y^4 + (-11) * x^3*y^3 + 12 * x^4*y^2 + (-9) * x^5*y + 4 * x^6)^2 := sq_nonneg _
      _ = evaluate ts x y := by dsimp [ts,evaluate]; ring)
  simp only [ts,combine,moment_zero,m_0_3,m_3_0,m_0_4,m_1_3,m_3_1,m_4_0,m_0_5,m_1_4,m_2_3,m_3_2,m_4_1,m_5_0,m_0_6,m_1_5,m_2_4,m_3_3,m_4_2,m_5_1,m_6_0,m_0_7,m_1_6,m_2_5,m_3_4,m_4_3,m_5_2,m_6_1,m_7_0,m_0_8,m_1_7,m_2_6,m_3_5,m_4_4,m_5_3,m_6_2,m_7_1,m_8_0,m_0_9,m_1_8,m_2_7,m_3_6,m_4_5,m_5_4,m_6_3,m_7_2,m_8_1,m_9_0,m_0_10,m_1_9,m_2_8,m_3_7,m_4_6,m_5_5,m_6_4,m_7_3,m_8_2,m_9_1,m_10_0,m_0_11,m_1_10,m_2_9,m_3_8,m_4_7,m_5_6,m_6_5,m_7_4,m_8_3,m_9_2,m_10_1,m_11_0,m_0_12,m_1_11,m_2_10,m_3_9,m_4_8,m_5_7,m_6_6,m_7_5,m_8_4,m_9_3,m_10_2,m_11_1,m_12_0] at h
  linear_combination (64/1 : ℝ) * h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem square_bound_7 : 0 ≤ -37450207 + 3953192 * moment 0 1 + 107682958 * moment 0 2 + (-2955752) * moment 1 0 + (-73757216) * moment 1 1 + 34405028 * moment 1 2 + (-6217844) * moment 2 0 + 16384320 * moment 2 1 + 14451228 * moment 2 2 := by
  let ts : Terms := [(1,0,0), (-10,0,1), (-11,0,2), (300,0,3), (-260,0,4), (-2440,0,5), (4416,0,6), (4040,0,7), (-13808,0,8), (4640,0,9), (10832,0,10), (-10400,0,11), (2704,0,12), (-18,1,1), (116,1,2), (172,1,3), (-1458,1,4), (1936,1,5), (928,1,6), (-5344,1,7), (4832,1,8), (1048,1,9), (-3440,1,10), (1248,1,11), (-24,2,1), (221,2,2), (132,2,3), (-1641,2,4), (480,2,5), (4929,2,6), (-4724,2,7), (-2828,2,8), (5328,2,9), (-1832,2,10), (2,3,0), (22,3,1), (10,3,2), (-888,3,3), (2284,3,4), (80,3,5), (-3932,3,6), (3062,3,7), (-732,3,8), (64,3,9), (-10,4,1), (-162,4,2), (120,4,3), (-348,4,4), (564,4,5), (-549,4,6), (-50,4,7), (273,4,8), (-2,5,0), (-30,5,1), (-320,5,2), (782,5,3), (-830,5,4), (-642,5,5), (1992,5,6), (-1070,5,7), (1,6,0), (50,6,1), (268,6,2), (-208,6,3), (477,6,4), (-134,6,5), (-91,6,6), (32,7,1), (296,7,2), (-298,7,3), (-174,7,4), (284,7,5), (-2,8,0), (-48,8,1), (-230,8,2), (54,8,3), (-76,8,4), (-8,9,1), (-60,9,2), (32,9,3), (1,10,0), (16,10,1), (64,10,2)]
  have h := combine_nonneg ts (fun x y => by
    change 0 ≤ evaluate ts x y
    calc
      0 ≤ (1 + (-5) * y + (-18) * y^2 + (-9) * x*y + 60 * y^3 + 13 * x*y^2 + (-12) * x^2*y + x^3 + 8 * y^4 + (-11) * x*y^3 + 10 * x^2*y^2 + 16 * x^3*y + (-100) * y^5 + (-10) * x*y^4 + 17 * x^2*y^3 + (-5) * x^3*y^2 + 4 * x^4*y + (-x^5) + 52 * y^6 + 12 * x*y^5 + (-19) * x^2*y^4 + 5 * x^3*y^3 + (-2) * x^4*y^2 + (-8) * x^5*y)^2 := sq_nonneg _
      _ = evaluate ts x y := by dsimp [ts,evaluate]; ring)
  simp only [ts,combine,moment_zero,m_0_3,m_3_0,m_0_4,m_1_3,m_3_1,m_0_5,m_1_4,m_2_3,m_3_2,m_4_1,m_5_0,m_0_6,m_1_5,m_2_4,m_3_3,m_4_2,m_5_1,m_6_0,m_0_7,m_1_6,m_2_5,m_3_4,m_4_3,m_5_2,m_6_1,m_0_8,m_1_7,m_2_6,m_3_5,m_4_4,m_5_3,m_6_2,m_7_1,m_8_0,m_0_9,m_1_8,m_2_7,m_3_6,m_4_5,m_5_4,m_6_3,m_7_2,m_8_1,m_0_10,m_1_9,m_2_8,m_3_7,m_4_6,m_5_5,m_6_4,m_7_3,m_8_2,m_9_1,m_10_0,m_0_11,m_1_10,m_2_9,m_3_8,m_4_7,m_5_6,m_6_5,m_7_4,m_8_3,m_9_2,m_10_1,m_0_12,m_1_11,m_2_10,m_3_9,m_4_8,m_5_7,m_6_6,m_7_5,m_8_4,m_9_3,m_10_2] at h
  linear_combination (64/1 : ℝ) * h

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem square_bound_8 : 0 ≤ -41892133 + 76338188 * moment 0 1 + 8315330 * moment 0 2 + (-91084492) * moment 1 0 + 86634776 * moment 1 1 + 55661164 * moment 1 2 + (-2017374) * moment 2 0 + (-82586388) * moment 2 1 + 14562552 * moment 2 2 := by
  let ts : Terms := [(1,0,0), (8,0,1), (-28,0,2), (-182,0,3), (598,0,4), (582,0,5), (-3429,0,6), (1854,0,7), (4935,0,8), (-7056,0,9), (3015,0,10), (-306,0,11), (9,0,12), (-2,1,0), (-12,1,1), (104,1,2), (384,1,3), (-2054,1,4), (-748,1,5), (10468,1,6), (-7466,1,7), (-13296,1,8), (20232,1,9), (-8046,1,10), (438,1,11), (-5,2,0), (-24,2,1), (40,2,2), (-16,2,3), (1458,2,4), (-1052,2,5), (-7413,2,6), (9432,2,7), (5402,2,8), (-13076,2,9), (5245,2,10), (6,3,0), (-2,3,1), (-266,3,2), (332,3,3), (-62,3,4), (350,3,5), (1310,3,6), (-5714,3,7), (6120,3,8), (-2098,3,9), (21,4,0), (70,4,1), (-254,4,2), (-610,4,3), (1610,4,4), (-246,4,5), (-1804,4,6), (2322,4,7), (-1082,4,8), (-12,5,0), (44,5,1), (454,5,2), (-498,5,3), (-1002,5,4), (2646,5,5), (-2686,5,6), (1146,5,7), (-42,6,0), (-30,6,1), (157,6,2), (232,6,3), (-493,6,4), (-188,6,5), (333,6,6), (6,7,0), (-114,7,1), (-36,7,2), (-274,7,3), (900,7,4), (-630,7,5), (54,8,0), (-36,8,1), (46,8,2), (-78,8,3), (66,8,4), (90,9,1), (-90,9,2), (90,9,3), (-36,10,0), (24,10,1), (-27,10,2), (-18,11,1), (9,12,0)]
  have h := combine_nonneg ts (fun x y => by
    change 0 ≤ evaluate ts x y
    calc
      0 ≤ (1 + 4 * y + (-x) + (-22) * y^2 + (-2) * x*y + (-3) * x^2 + (-3) * y^3 + 38 * x*y^2 + (-2) * x^2*y + 69 * y^4 + (-7) * x*y^3 + (-2) * x^2*y^2 + (-9) * x^3*y + 6 * x^4 + (-51) * y^5 + (-100) * x*y^4 + 16 * x^2*y^3 + 11 * x^3*y^2 + (-4) * x^4*y + 3 * y^6 + 73 * x*y^5 + (-14) * x^2*y^4 + (-9) * x^3*y^3 + 6 * x^4*y^2 + 3 * x^5*y + (-3) * x^6)^2 := sq_nonneg _
      _ = evaluate ts x y := by dsimp [ts,evaluate]; ring)
  simp only [ts,combine,moment_zero,m_0_3,m_3_0,m_0_4,m_1_3,m_3_1,m_4_0,m_0_5,m_1_4,m_2_3,m_3_2,m_4_1,m_5_0,m_0_6,m_1_5,m_2_4,m_3_3,m_4_2,m_5_1,m_6_0,m_0_7,m_1_6,m_2_5,m_3_4,m_4_3,m_5_2,m_6_1,m_7_0,m_0_8,m_1_7,m_2_6,m_3_5,m_4_4,m_5_3,m_6_2,m_7_1,m_8_0,m_0_9,m_1_8,m_2_7,m_3_6,m_4_5,m_5_4,m_6_3,m_7_2,m_8_1,m_0_10,m_1_9,m_2_8,m_3_7,m_4_6,m_5_5,m_6_4,m_7_3,m_8_2,m_9_1,m_10_0,m_0_11,m_1_10,m_2_9,m_3_8,m_4_7,m_5_6,m_6_5,m_7_4,m_8_3,m_9_2,m_10_1,m_0_12,m_1_11,m_2_10,m_3_9,m_4_8,m_5_7,m_6_6,m_7_5,m_8_4,m_9_3,m_10_2,m_11_1,m_12_0] at h
  linear_combination (64/1 : ℝ) * h

/- The anchored linear forms are P=3x-2y+1 and S=-x+3y-149/100. -/
def anchoredP : ℝ := 1 + (-2) * moment 0 1 + 3 * moment 1 0

def anchoredS : ℝ := (-149 + 300 * moment 0 1 + (-100) * moment 1 0) / 100

def anchoredPP : ℝ := 1 + (-4) * moment 0 1 + 4 * moment 0 2 + 6 * moment 1 0 + (-12) * moment 1 1 + 9 * moment 2 0

def anchoredPS : ℝ := (-149 + 598 * moment 0 1 + (-600) * moment 0 2 + (-547) * moment 1 0 + 1100 * moment 1 1 + (-300) * moment 2 0) / 100

def anchoredPPS : ℝ := (2101 + (-3004) * moment 0 1 + (-1796) * moment 0 2 + 656 * moment 1 0 + 3988 * moment 1 1 + (-4000) * moment 1 2 + (-1941) * moment 2 0 + 3900 * moment 2 1) / 100

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P_lower : anchoredP ≥ -(6/1000) := by
  unfold anchoredP
  linarith only [square_bound_0, square_bound_1, square_bound_2, square_bound_3, square_bound_4, square_bound_5, square_bound_6, square_bound_7, square_bound_8]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem P_upper : anchoredP ≤ 2/100 := by
  unfold anchoredP
  linarith only [square_bound_0, square_bound_1, square_bound_2, square_bound_3, square_bound_4, square_bound_5, square_bound_6, square_bound_7, square_bound_8]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem S_upper : anchoredS ≤ 0 := by
  unfold anchoredS
  linarith only [square_bound_0, square_bound_1, square_bound_2, square_bound_3, square_bound_4, square_bound_5, square_bound_6, square_bound_7, square_bound_8]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem PP_lower : anchoredPP ≥ 1 := by
  unfold anchoredPP
  linarith only [square_bound_0, square_bound_1, square_bound_2, square_bound_3, square_bound_4, square_bound_5, square_bound_6, square_bound_7, square_bound_8]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem PS_lower : anchoredPS ≥ -(55/100) := by
  unfold anchoredPS
  linarith only [square_bound_0, square_bound_1, square_bound_2, square_bound_3, square_bound_4, square_bound_5, square_bound_6, square_bound_7, square_bound_8]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem PS_upper : anchoredPS ≤ 0 := by
  unfold anchoredPS
  linarith only [square_bound_0, square_bound_1, square_bound_2, square_bound_3, square_bound_4, square_bound_5, square_bound_6, square_bound_7, square_bound_8]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem PPS_lower : anchoredPPS ≥ 1/100 := by
  unfold anchoredPPS
  linarith only [square_bound_0, square_bound_1, square_bound_2, square_bound_3, square_bound_4, square_bound_5, square_bound_6, square_bound_7, square_bound_8]

end
end OMA.S_mo_351829.Counterexample

open scoped BigOperators Matrix
open MeasureTheory
namespace OMA.S_mo_351829.Counterexample
noncomputable section

lemma plane_integral (f : Vec → ℝ) (g : Plane → ℝ)
    (h : ∀ x : Vec, f x = g (x 0,x 1)) : (∫ x, f x) = ∫ z, g z := by
  calc
    _ = ∫ x : Vec, g (MeasurableEquiv.finTwoArrow x) :=
      integral_congr_ae (Filter.Eventually.of_forall h)
    _ = _ := (volume_preserving_finTwoArrow ℝ).integral_comp' g

lemma normalization_eq : normalization sigma = mass :=
  plane_integral _ _ density_eq

lemma mean_zero_eq : mean sigma 0 = moment 1 0 := by
  have he := plane_integral (fun x : Vec => x 0 * density sigma x) (kernel 1 0)
    (fun x => by simp [kernel,density_eq])
  rw [mean,normalization_eq,he,moment]
  ring

lemma mean_one_eq : mean sigma 1 = moment 0 1 := by
  have he := plane_integral (fun x : Vec => x 1 * density sigma x) (kernel 0 1)
    (fun x => by simp [kernel,density_eq])
  rw [mean,normalization_eq,he,moment]
  ring

def centeredAt (i : Fin 2) (z : Plane) : ℝ :=
  if i = 0 then z.1 - moment 1 0 else z.2 - moment 0 1

lemma centered_eq (u : Vec) (i : Fin 2) : centered sigma u i = centeredAt i (u 0,u 1) := by
  fin_cases i <;> simp [centered,centeredAt,mean_zero_eq,mean_one_eq]

lemma entry_expansion (i j : Fin 2) (ts : Terms) (he : ∀ z,
    centeredAt i z * (-centeredAt 0 z + 3*centeredAt 1 z) * centeredAt j z = evaluate ts z.1 z.2) :
    thirdMomentMatrix sigma i j = -(combine ts) := by
  let f (x : Vec) := centered sigma x i * (centered sigma x ⬝ᵥ (sigma⁻¹ *ᵥ v)) *
    centered sigma x j * density sigma x
  have hi : (∫ x : Vec, f x) = ∫ z, integrand ts z := by
    apply plane_integral
    intro x
    rw [integrand, ← he]
    dsimp [f]
    rw [density_eq, field_eq]
    simp only [dotProduct,Fin.sum_univ_two,centered_eq]
    norm_num <;> ring_nf <;> simp
  change -(normalization sigma)⁻¹ * (∫ x : Vec, f x) = _
  rw [normalization_eq, hi, polynomial_integral]
  field_simp [mass_pos.ne']

end
end OMA.S_mo_351829.Counterexample

open scoped BigOperators Matrix
open MeasureTheory
namespace OMA.S_mo_351829.Counterexample
noncomputable section

def entryTerms00 : Terms :=
    [(-1, 3, 0),
     (3, 2, 1),
     (3*(moment 1 0) - 3*(moment 0 1), 2, 0),
     (-6*(moment 1 0), 1, 1),
     (-3*(moment 1 0)^2 + 6*(moment 1 0)*(moment 0 1), 1, 0),
     (3*(moment 1 0)^2, 0, 1),
     ((moment 1 0)^3 - 3*(moment 1 0)^2*(moment 0 1), 0, 0)]

theorem entry_value_00 : thirdMomentMatrix sigma 0 0 = -(combine entryTerms00) := by
  apply entry_expansion
  intro z
  norm_num [entryTerms00,centeredAt,evaluate]
  ring

def entryTerms01 : Terms :=
    [(-1, 2, 1),
     ((moment 0 1), 2, 0),
     (3, 1, 2),
     (2*(moment 1 0) - 6*(moment 0 1), 1, 1),
     (-2*(moment 1 0)*(moment 0 1) + 3*(moment 0 1)^2, 1, 0),
     (-3*(moment 1 0), 0, 2),
     (-(moment 1 0)^2 + 6*(moment 1 0)*(moment 0 1), 0, 1),
     ((moment 1 0)^2*(moment 0 1) - 3*(moment 1 0)*(moment 0 1)^2, 0, 0)]

theorem entry_value_01 : thirdMomentMatrix sigma 0 1 = -(combine entryTerms01) := by
  apply entry_expansion
  intro z
  norm_num [entryTerms01,centeredAt,evaluate]
  ring

def entryTerms11 : Terms :=
    [(-1, 1, 2),
     (2*(moment 0 1), 1, 1),
     (-(moment 0 1)^2, 1, 0),
     (3, 0, 3),
     ((moment 1 0) - 9*(moment 0 1), 0, 2),
     (-2*(moment 1 0)*(moment 0 1) + 9*(moment 0 1)^2, 0, 1),
     ((moment 1 0)*(moment 0 1)^2 - 3*(moment 0 1)^3, 0, 0)]

theorem entry_value_11 : thirdMomentMatrix sigma 1 1 = -(combine entryTerms11) := by
  apply entry_expansion
  intro z
  norm_num [entryTerms11,centeredAt,evaluate]
  ring

theorem entry_value_10 : thirdMomentMatrix sigma 1 0 = -(combine entryTerms01) := by
  apply entry_expansion
  intro z
  norm_num [entryTerms01,centeredAt,evaluate]
  ring
end
end OMA.S_mo_351829.Counterexample

open scoped BigOperators Matrix
open MeasureTheory
namespace OMA.S_mo_351829.Counterexample
noncomputable section

def central : ℝ :=
  anchoredPPS - (anchoredPP - 2*anchoredP^2)*anchoredS - 2*anchoredP*anchoredPS

lemma central_pos : 0 < central := by
  have h₁ : 0 ≤ anchoredP + 1/10 := by linarith only [P_lower]
  have h₂ : 0 ≤ 1/10 - anchoredP := by linarith only [P_upper]
  have h₃ : 0 ≤ anchoredPP - 2*anchoredP^2 := by nlinarith only [PP_lower,mul_nonneg h₁ h₂]
  have h₄ : 0 ≤ anchoredP + 6/1000 := by linarith only [P_lower]
  have h₅ := mul_nonneg h₄ (neg_nonneg.mpr PS_upper)
  have h₆ := mul_nonneg h₃ (neg_nonneg.mpr S_upper)
  unfold central
  nlinarith only [PPS_lower,PS_lower,h₅,h₆]

lemma quadratic_form_eq :
    9 * thirdMomentMatrix sigma 0 0 - 6 * thirdMomentMatrix sigma 0 1 -
    6 * thirdMomentMatrix sigma 1 0 + 4 * thirdMomentMatrix sigma 1 1 = -central := by
  rw [entry_value_00,entry_value_01,entry_value_10,entry_value_11]
  simp only [entryTerms00,entryTerms01,entryTerms11,combine,moment_zero,m_0_3,m_3_0,
    central,anchoredPPS,anchoredPP,anchoredP,anchoredS,anchoredPS]
  ring

end
end OMA.S_mo_351829.Counterexample

open OMA.S_mo_351829.Counterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_351829.main) := by
  intro h
  have hn := test_nonneg (h sigma sigma_pos)
  rw [quadratic_form_eq] at hn
  linarith only [central_pos,hn]
