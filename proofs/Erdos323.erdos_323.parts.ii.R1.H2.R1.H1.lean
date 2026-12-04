import OMAReductions.R_Erdos323_erdos_323_parts_ii_R1_H2_R1
import Mathlib

/-! Taking the nonnegative kth root converts the integer-power estimate in
@Oceanswave’s reduction to the required real asymptotic inequality. -/

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos323_erdos_323_parts_ii_R1_H2_R1.H1 := by
  intro bound k m hm hmk
  obtain ⟨C,X,_,control⟩ := bound k m hm hmk
  have kp : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  let r := 1 / (k:ℝ)
  have rpos : 0 ≤ r := (one_div_pos.mpr kp).le
  refine isBigO_iff.mpr ⟨(C:ℝ)^r, ?_⟩
  filter_upwards [eventually_ge_atTop X] with x hx
  let F := Erdos323.f k m x
  have estimate : (x:ℝ)^m ≤ (C:ℝ)*(F:ℝ)^k := by exact_mod_cast control x hx
  have left : (x:ℝ)^(m/(k:ℝ)) = ((x:ℝ)^m)^r := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg x)]
    simp [r, div_eq_mul_inv]
  have right : ((F:ℝ)^k)^r = (F:ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg F)]
    simp [r, kp.ne']
  change ‖(x:ℝ)^(m/(k:ℝ))‖ ≤ (C:ℝ)^r * ‖(F:ℝ)‖
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg x) _),
    Real.norm_of_nonneg (Nat.cast_nonneg F),left]
  calc
    ((x:ℝ)^m)^r ≤ ((C:ℝ)*(F:ℝ)^k)^r := Real.rpow_le_rpow (by positivity) estimate rpos
    _ = (C:ℝ)^r * (F:ℝ) := by rw [Real.mul_rpow (Nat.cast_nonneg C) (by positivity),right]
