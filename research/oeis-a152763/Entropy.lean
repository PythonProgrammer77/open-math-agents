import Bounds
namespace CatalanGap

/-- If all prime valuations are large relative to their weighted logarithmic
sizes, the product of their divisor multipliers is strictly below k. -/
theorem sparse_factor {S : Finset ℕ} (hne : S.Nonempty) (e r : ℕ → ℝ)
    (ep : ∀ p ∈ S, 0<e p) (rp : ∀ p ∈ S, 0<r p)
    {k : ℝ} (hk : 1<k)
    (fails : k ≤ ∏ p ∈ S, (1+e p/r p)) :
    ∃ p ∈ S, Real.log k * (r p * Real.log p) ≤ ∑ q ∈ S, e q * Real.log q := by
  have bound : (∏ p ∈ S, (1+e p/r p)) ≤ Real.exp (∑ p ∈ S, e p/r p) := by
    rw [Real.exp_sum]
    apply Finset.prod_le_prod
    · intro p hp; have h1 := ep p hp; have h2 := rp p hp; positivity
    · intro p hp; simpa only [add_comm] using Real.add_one_le_exp (e p/r p)
  have hlog : Real.log k ≤ ∑ p ∈ S, e p/r p := by
    apply Real.exp_le_exp.mp
    rw [Real.exp_log (by linarith)]
    exact fails.trans bound
  by_contra! every
  let W := ∑ q ∈ S, e q*Real.log q
  have Wpos : 0<W := by
    obtain ⟨p,hp⟩ := hne
    have left : 0 ≤ Real.log k * (r p * Real.log p) := by
      have lg := Real.log_pos hk; have rr := rp p hp
      by_cases pos : p=0
      · rw [pos, Nat.cast_zero, Real.log_zero]; simp
      · have z : (1:ℝ)≤p := by exact_mod_cast (show 1≤p by omega)
        have z' := Real.log_nonneg z; positivity
    by_contra! neg
    -- W is the sum of nonnegative weighted logarithms.
    have nonneg (q : ℕ) (hq : q ∈ S) : 0≤e q * Real.log q := by
      have ez := ep q hq
      by_cases zero : q=0
      · simp [zero]
      · have z : (1:ℝ)≤q := by exact_mod_cast (show 1≤q by omega)
        exact mul_nonneg ez.le (Real.log_nonneg z)
    have z := le_antisymm neg (Finset.sum_nonneg nonneg)
    have allz := (Finset.sum_eq_zero_iff_of_nonneg nonneg).mp z
    have lp : Real.log p=0 := (mul_eq_zero.mp (allz p hp)).resolve_left (ep p hp).ne'
    have b := every p hp; change W<_ at b
    rw [lp,mul_zero,mul_zero] at b
    exact (Finset.sum_nonneg nonneg).not_gt b
  have term (p : ℕ) (hp : p∈S) :
      W*(e p/r p) < Real.log k * (e p*Real.log p) := by
    have z := every p hp; change W < _ at z
    have m := mul_lt_mul_of_pos_right z (ep p hp)
    rw [←mul_div_assoc,div_lt_iff₀ (rp p hp)]
    nlinarith only [m]
  have total := Finset.sum_lt_sum_of_nonempty hne term
  rw [←Finset.mul_sum,←Finset.mul_sum] at total
  change W*_ < Real.log k*W at total
  rw [mul_comm (Real.log k)] at total
  exact (not_lt_of_ge hlog) ((mul_lt_mul_iff_right₀ Wpos).mp total)

#print axioms sparse_factor
end CatalanGap
