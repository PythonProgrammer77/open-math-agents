import OMAStatements.S_oeis_a295687

/-!
# Peter Bala's A295687 Fibonacci series conjecture

The theorem `BalaSeries.intended` proves convergence and the exact 2021
identity for all positive indices using the registered sequence `a`.
`BalaSeries.finite_value` also identifies both sides as a finite expression.

The registered bisection theorem at the end reproduces the accepted upstream
proof from commit 6ea5db71ea043eabe7283ea852d2f6b0f584c407. The statement
was formalized by ceejcake. The proof of the series conjecture is independent
of that endpoint. Source: https://oeis.org/A295687
-/

namespace BalaSeries

lemma choose_pair (k : ℕ) : 2 * (((k+2).choose 2 : ℕ) : ℝ) = (k+1 : ℝ) * (k+2) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show k.succ + 2 = (k+2)+1 by omega, Nat.choose_succ_succ]
    simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_succ]
    nlinarith

lemma second_moment {r : ℝ} (hr : ‖r‖ < 1) :
    HasSum (fun k : ℕ => (k:ℝ)^2 * r^k) (r * (1+r) / (1-r)^3) := by
  have hu : r < 1 := lt_of_le_of_lt (le_abs_self r) hr
  have h := (((hasSum_choose_mul_geometric_of_norm_lt_one 2 hr).mul_left 2).sub
    ((hasSum_coe_mul_geometric_of_norm_lt_one hr).mul_left 3)).sub
    ((hasSum_geometric_of_norm_lt_one hr).mul_left 2)
  convert! h using 1 <;> try rfl
  · funext k
    change (k:ℝ)^2 * r^k = 2 * (_ * r^k) - 3 * (k * r^k) - 2 * r^k
    linear_combination -(r^k) * choose_pair k
  · field_simp [ne_of_gt (sub_pos.mpr hu)]
    ring

lemma root_sum {t u f w : ℝ} (ht : 0 < t) (hu : |u| < t) (hc : (t-u)*w^2=f) :
    HasSum (fun k : ℕ => f^3 * (k:ℝ)^2 * u^k / t^(k+1)) (w^6 * u * (t+u)) := by
  have hu' : u < t := lt_of_le_of_lt (le_abs_self _) hu
  have hnorm : ‖u/t‖ < 1 := by rwa [Real.norm_eq_abs, abs_div, abs_of_pos ht, div_lt_one ht]
  have h := (second_moment hnorm).mul_left (f^3/t)
  convert! h using 1 <;> try rfl
  · funext k
    simp only [pow_succ, div_eq_mul_inv, mul_inv_rev]
    ring
  · rw [←hc, show 1-u/t = (t-u)/t by field_simp [ht.ne']]
    field_simp [ht.ne', ne_of_gt (sub_pos.mpr hu')]

open Real
open scoped goldenRatio

lemma phi_cancel (n : ℕ) : ((Nat.fib (n+2):ℝ)-φ^n)*φ^2 = Nat.fib n := by
  rw [←fib_succ_sub_goldenConj_mul_fib, Nat.fib_add_two, Nat.cast_add]
  have h : (1+ψ)*φ^2=1 := by rw [goldenRatio_sq]; nlinarith [goldenRatio_mul_goldenConj, goldenRatio_add_goldenConj]
  linear_combination (Nat.fib n:ℝ)*h

lemma psi_cancel (n : ℕ) : ((Nat.fib (n+2):ℝ)-ψ^n)*ψ^2 = Nat.fib n := by
  rw [←fib_succ_sub_goldenRatio_mul_fib, Nat.fib_add_two, Nat.cast_add]
  have h : (1+φ)*ψ^2=1 := by rw [goldenConj_sq]; nlinarith [goldenRatio_mul_goldenConj, goldenRatio_add_goldenConj]
  linear_combination (Nat.fib n:ℝ)*h

end BalaSeries

namespace BalaSeries
open OMA.S_oeis_a295687

private def quad (u v w : ℝ) (n : ℕ) : ℝ :=
  u * (n.fib : ℝ)^2 + v * n.fib * (n+1).fib + w * ((n+1).fib : ℝ)^2

private lemma four_values (n : ℕ) :
    (a (2*n+4) : ℝ) = quad 2 5 4 n ∧ (a (2*n+5) : ℝ) = quad 1 7 8 n ∧
    (a (2*n+6) : ℝ) = quad 4 13 11 n ∧ (a (2*n+7) : ℝ) = quad 8 23 16 n := by
  induction n with
  | zero => norm_num [a,quad,Nat.fib]
  | succ n ih =>
    obtain ⟨h4,h5,h6,h7⟩ := ih
    have h8 : (a (2*n+8):ℝ) = (a (2*n+7):ℝ) + a (2*n+5) + a (2*n+4) := by
      exact_mod_cast (show a (2*n+8) = a (2*n+7) + a (2*n+5) + a (2*n+4) from rfl)
    have h9 : (a (2*n+9):ℝ) = (a (2*n+8):ℝ) + a (2*n+6) + a (2*n+5) := by
      exact_mod_cast (show a (2*n+9) = a (2*n+8) + a (2*n+6) + a (2*n+5) from rfl)
    change (a (2*(n+1)+4):ℝ) = _ ∧ _
    simp only [show 2*(n+1)+4=2*n+6 by omega, show 2*(n+1)+5=2*n+7 by omega,
      show 2*(n+1)+6=2*n+8 by omega, show 2*(n+1)+7=2*n+9 by omega,
      h9,h8,h7,h6,h5,h4,quad,show n+1+1=n+2 by omega,Nat.fib_add_two,Nat.cast_add]
    exact ⟨by ring,by ring,by ring,by ring⟩

lemma finite_value (n : ℕ) : (a (2*n+7):ℝ) =
    (Nat.fib (n+2):ℝ) * Nat.fib (n+6) + Nat.fib (2*n+6) := by
  rw [(four_values n).2.2.2, show 2*n+6=2*(n+2)+2 by omega, Nat.fib_two_mul_add_two]
  simp only [quad,show n+6=n+4+2 by omega,show n+4=n+2+2 by omega,
    show n+4+1=n+3+2 by omega,show n+2+1=n+1+2 by omega,
    Nat.fib_add_two,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  ring

end BalaSeries

namespace BalaSeries
open OMA.S_oeis_a295687 Real
open scoped goldenRatio

/-- The unscaled summand in Peter Bala's November 2021 formula. -/
noncomputable def summand (n k : ℕ) : ℝ :=
  (k:ℝ)^2 * (Nat.fib (n*k):ℝ) / (Nat.fib (n+2):ℝ)^(k+1)

lemma weighted_series (n : ℕ) (hn : 0<n) :
    HasSum (fun k => (n.fib:ℝ)^3 * summand n k) (a (2*n+7):ℝ) := by
  have hf : (0:ℝ) < n.fib := by exact_mod_cast Nat.fib_pos.mpr hn
  have ht1 : (1:ℝ) < (n+2).fib := by exact_mod_cast Nat.fib_add_two_strictMono hn
  have ht : (0:ℝ) < (n+2).fib := by linarith
  have hp : |φ^n| < ((n+2).fib:ℝ) := by
    rw [abs_of_pos (pow_pos goldenRatio_pos _)]
    have h : 0 < (((n+2).fib:ℝ) - φ^n)*φ^2 := by rwa [phi_cancel]
    exact sub_pos.mp ((mul_pos_iff_of_pos_right (pow_pos goldenRatio_pos _)).mp h)
  have hc : |ψ^n| < ((n+2).fib:ℝ) := by
    rw [abs_pow]
    exact lt_of_le_of_lt (pow_le_one₀ (abs_nonneg _) (abs_le.mpr
      ⟨neg_one_lt_goldenConj.le,by linarith [goldenConj_neg]⟩)) ht1
  have P := root_sum ht hp (phi_cancel n)
  have Q := root_sum ht hc (psi_cancel n)
  convert! ((P.sub Q).mul_left (√5)⁻¹) using 1 <;> try rfl
  · funext k
    simp only [summand,coe_fib_eq (n*k),pow_mul]
    ring
  · rw [finite_value,coe_fib_eq (n+6),show 2*n+6=n+n+6 by omega,coe_fib_eq (n+n+6)]
    simp only [pow_add]
    ring

/-- `j+1` indexes exactly the positive integers in the published series. -/
theorem intended (n : ℕ) (hn : 1 ≤ n) :
    Summable (fun j => summand n (j+1)) ∧
    (a (2*n+7):ℝ) = (Nat.fib n:ℝ)^3 * ∑' j : ℕ, summand n (j+1) := by
  have hf : (Nat.fib n:ℝ) ≠ 0 := by exact_mod_cast (Nat.fib_pos.mpr hn).ne'
  have h := (weighted_series n hn).mul_left ((Nat.fib n:ℝ)^3)⁻¹
  have hz : HasSum (summand n) (((n.fib:ℝ)^3)⁻¹ * a (2*n+7)) := by
    simpa only [inv_mul_cancel_left₀ (pow_ne_zero 3 hf)] using h
  have hp := (hasSum_nat_add_iff' 1).mpr hz
  simp only [Finset.sum_range_one,show summand n 0 = 0 by simp [summand],sub_zero] at hp
  exact ⟨hp.summable,by rw [hp.tsum_eq]; field_simp [hf]⟩

end BalaSeries

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6ea5db71ea043eabe7283ea852d2f6b0f584c407/proofs/oeis-a295687.lean

open OMA.S_oeis_a295687 in
theorem OMA.solution : type_of% @OMA.S_oeis_a295687.main := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero => simp [a]
  | succ k ih =>
    have h := ih (by omega)
    simp [a, mul_add, pow_succ] at h ⊢
    constructor <;> linarith
