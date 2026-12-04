import OMAStatements.S_mo_328488
import Mathlib

/-!
The classical length-four perfect binary sequence gives a counterexample.
With the negative sign at residue two, its unnormalized Fourier transform
is (2, 2, -2, 2). Multiplying each input sign by the same clock matrix
also gives every input and output the full clock spectrum.

Credit: @PythonProgrammer77
-/

namespace OMA.S_mo_328488
open Complex Matrix

private def signFour (k : Fin 4) : ℂ := if k.val = 2 then -1 else 1

private noncomputable def clockFour : Square 4 := diagonal fun j => I ^ j.val
private noncomputable def family (k : Fin 4) : Square 4 := signFour k • clockFour

private theorem phase_four : phase 4 = I := by
  unfold phase
  convert exp_pi_div_two_mul_I using 2 <;> push_cast <;> ring

private theorem coefficient_four :
    exp ((Real.pi : ℂ) / (2:ℝ) * I) / (Real.sqrt (4:ℕ) : ℂ) = I / 2 := by
  norm_num [exp_pi_div_two_mul_I]

private theorem clock_pow : clockFour ^ 4 = 1 := by
  change (diagonal fun j : Fin 4 => I ^ j.val) ^ 4 = 1
  rw [Matrix.diagonal_pow]
  have hw : (fun j : Fin 4 => I ^ j.val) ^ 4 = fun _ => (1:ℂ) := by
    funext j
    change (I ^ j.val)^4 = 1
    rw [← pow_mul, Nat.mul_comm, pow_mul, I_pow_four, one_pow]
  rw [hw, Matrix.diagonal_one]

private theorem family_pow (k : Fin 4) : family k ^ 4 = 1 := by
  simp only [family, smul_pow, clock_pow]
  by_cases h : k.val = 2 <;> norm_num [signFour,h]

private theorem transform_sum (l : Fin 4) :
    (∑ k : Fin 4, phase 4 ^ (k.val*l.val) * signFour k) = 2 * signFour l := by
  rw [phase_four, Fin.sum_univ_four]
  fin_cases l <;> norm_num [signFour, pow_succ, Complex.ext_iff, Complex.mul_re, Complex.mul_im]

private theorem transform_pow (l : Fin 4) :
    ((exp ((Real.pi : ℂ) / (2:ℝ) * I) / (Real.sqrt (4:ℕ) : ℂ)) •
      (∑ k : Fin 4, phase 4 ^ (k.val*l.val) • family k)) ^ 4 = 1 := by
  simp only [coefficient_four,family,smul_smul,← Finset.sum_smul,transform_sum,smul_pow,clock_pow]
  by_cases h : l.val=2 <;> norm_num [signFour,h,mul_pow,I_pow_four]

end OMA.S_mo_328488

open Complex Matrix OMA.S_mo_328488 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_328488.main) := by
  intro h
  obtain ⟨P, hP, _, hc, hs⟩ := h 4 (by decide) 2 family (by norm_num) family_pow transform_pow
  let C : Square 4 := diagonal fun j => phase 4 ^ j.val
  let S : Square 4 := of fun i j => if j.val = (i.val+1)%4 then 1 else 0
  change family 1 = P*C*Pᴴ at hc
  change family 2 = P*S*Pᴴ at hs
  have rel : P*S*Pᴴ = -(P*C*Pᴴ) := by
    rw [← hc, ← hs]
    norm_num [family,signFour]
  have cancel (A : Square 4) : Pᴴ * (P*A*Pᴴ) * P = A := by
    calc Pᴴ * (P*A*Pᴴ) * P = (Pᴴ*P)*A*(Pᴴ*P) := by simp only [mul_assoc]
         _ = A := by simp [hP]
  have e := congrArg (fun A : Square 4 => Pᴴ * A * P) rel
  change Pᴴ * (P*S*Pᴴ) * P = Pᴴ * (-(P*C*Pᴴ)) * P at e
  rw [mul_neg, neg_mul, cancel, cancel] at e
  have e₀ := congrArg (fun A : Square 4 => A 0 0) e
  norm_num [S,C,Matrix.of_apply,Matrix.diagonal_apply] at e₀
