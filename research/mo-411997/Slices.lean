import Mathlib
/-! Truncated stars-and-bars contributions and a uniform remainder for
their signed sum. The power in the remainder is one less than the number
of factors. -/
namespace BoxSlices
open Finset

theorem stars (p : ℕ) (q : ℤ) :
    (∏ j ∈ range (p+1), max 0 ((q:ℝ)+1+j)) =
      if 0 ≤ q then ((p+1).factorial : ℝ) * (q.toNat+p+1).choose (p+1) else 0 := by
  split
  next h =>
    rw [show q.toNat+p+1 = q.toNat+(p+1) by omega, ← Nat.cast_mul,
      ← Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_prod_range, Nat.cast_prod]
    apply prod_congr rfl
    intro j hj
    rw [max_eq_right (by positivity)]
    push_cast
    rw [show (q.toNat:ℝ) = (q:ℝ) by exact_mod_cast Int.toNat_of_nonneg h]
  next h =>
    apply prod_eq_zero (mem_range.mpr (show 0 < p+1 by omega))
    have hn : (q:ℝ) ≤ -1 := by exact_mod_cast (show q ≤ -1 by omega)
    exact max_eq_left (by push_cast; linarith)

lemma product_error (f : ℕ → ℝ) (u B R : ℝ) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hu : |u| ≤ R) (hf : ∀ j, |f j| ≤ R) (hd : ∀ j, |f j-u| ≤ B) (p : ℕ) :
    |(∏ j ∈ range (p+1), f j) - u^(p+1)| ≤ (p+1:ℝ) * B * R^p := by
  induction p with
  | zero => simpa using hd 0
  | succ p ih =>
    let x := ∏ j ∈ range (p+1), f j
    rw [prod_range_succ]
    change |x*f (p+1)-u^(p+1+1)| ≤ _
    rw [show x*f (p+1)-u^(p+1+1) =
      (x-u^(p+1))*f (p+1)+u^(p+1)*(f (p+1)-u) by ring]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul, abs_mul, abs_pow]
    have h : |u|^(p+1) ≤ R^(p+1) := pow_le_pow_left₀ (abs_nonneg u) hu _
    refine le_trans (add_le_add (mul_le_mul ih (hf _) (abs_nonneg _) (by positivity))
      (mul_le_mul h (hd _) (abs_nonneg _) (by positivity))) ?_
    push_cast
    exact le_of_eq (by ring)

theorem slice_bound {W B m θ : ℝ} (hm : 1 ≤ m) (hW : 0 ≤ W) (hB : 0 ≤ B)
    (hθ : |θ| ≤ W) (e : ℕ → ℝ) (he : ∀ j, |e j| ≤ B) (p : ℕ) :
    |(∏ j ∈ range (p+1), max 0 (m*θ+e j)) - m^(p+1)*(max 0 θ)^(p+1)| ≤
      (p+1:ℝ) * B * (W+B)^p * m^p := by
  have mp : 0 ≤ m := by linarith
  have ht : max 0 θ ≤ W := max_le hW ((le_abs_self θ).trans hθ)
  have hu : |m * max 0 θ| ≤ (W+B)*m := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith
  have hf (j : ℕ) : |max 0 (m*θ+e j)| ≤ (W+B)*m := by
    have a := (le_abs_self (e j)).trans (he j)
    have b := (le_abs_self θ).trans hθ
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le (by positivity) (by nlinarith)
  have hd (j : ℕ) : |max 0 (m*θ+e j) - m*max 0 θ| ≤ B := by
    have h := abs_le.mp (he j)
    rw [mul_max_of_nonneg _ _ mp, mul_zero, abs_le]
    constructor <;> cases max_choice 0 (m*θ+e j) <;> cases max_choice 0 (m*θ) <;>
      linarith [le_max_left 0 (m*θ), le_max_right 0 (m*θ),
        le_max_left 0 (m*θ+e j), le_max_right 0 (m*θ+e j)]
  rw [← mul_pow, mul_assoc (((p:ℝ)+1)*B), ← mul_pow]
  exact product_error _ _ _ _ hB (by positivity) hu hf hd p

theorem total {ι : Type*} (s : Finset ι) (sign θ : ι → ℝ) (e : ι → ℕ → ℝ) (p : ℕ)
    {W B m : ℝ} (hm : 1 ≤ m) (hW : 0 ≤ W) (hB : 0 ≤ B)
    (hs : ∀ i ∈ s, |sign i| ≤ 1) (hθ : ∀ i ∈ s, |θ i| ≤ W)
    (he : ∀ i ∈ s, ∀ j, |e i j| ≤ B) :
    |(∑ i ∈ s, sign i * ∏ j ∈ range (p+1), max 0 (m*θ i+e i j)) -
      m^(p+1) * (∑ i ∈ s, sign i * (max 0 (θ i))^(p+1))| ≤
      (s.card:ℝ) * ((p+1:ℝ)*B*(W+B)^p) * m^p := by
  rw [mul_sum, ← sum_sub_distrib, mul_assoc (s.card:ℝ)]
  apply le_trans (abs_sum_le_sum_abs _ _)
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro i hi
  rw [mul_left_comm (m^(p+1)) (sign i), ← mul_sub, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hs i hi)).trans
    (slice_bound hm hW hB (hθ i hi) (e i) (he i hi) p)

end BoxSlices
