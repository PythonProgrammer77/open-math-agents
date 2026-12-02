import FormalConjectures.Books.BugeaudDistributionModuloOne.Problem10_8

/-!
The quadratic case via Pell’s equation. Clear denominators to write
`θ = a * ξ + m` with `a > 0`, `m` integral, and `θ²` a nonsquare integer.
Applying Pell to `θ² * p^(2*k)` gives a good integer approximation at a
denominator divisible by `p^k`. The p-adic factor then tends to zero.
-/

open Polynomial

theorem OMA.solution : type_of% @Bugeaud08.problem_10_8.variants.quadratic := by
  intro ξ p hp hξ
  have := Fact.mk hp
  have hi : IsIntegral ℚ ξ := by_contra fun h => by simp [minpoly.eq_zero h] at hξ
  have hr : Irrational ξ := (minpoly.two_le_natDegree_iff hi).mp hξ.ge
  obtain ⟨a, m, D, ha, hs⟩ : ∃ (a : ℕ) (m D : ℤ), 0 < a ∧ ((a : ℝ) * ξ + m)^2 = D := by
    have h₂ : (minpoly ℚ ξ).coeff 2 = 1 := by
      simpa [leadingCoeff, hξ] using (minpoly.monic hi).leadingCoeff
    have hq := minpoly.aeval ℚ ξ
    simp [aeval_eq_sum_range, hξ, Finset.sum_range_succ, h₂, Algebra.smul_def, eq_ratCast] at hq
    set b := (minpoly ℚ ξ).coeff 1
    set c := (minpoly ℚ ξ).coeff 0
    let d := b.den * c.den
    have := b.pos
    have := c.pos
    let B : ℤ := b.num * c.den
    refine ⟨2*d, B, B^2 - 4*d*(c.num*b.den), by positivity, ?_⟩
    rw [Rat.cast_def b, Rat.cast_def c] at hq
    field_simp at hq
    dsimp [B, d]
    push_cast
    linear_combination 4 * (b.den : ℝ) * (c.den : ℝ) * hq
  set θ := (a : ℝ) * ξ + m with hθ
  have ht : Irrational θ := (hr.natCast_mul ha.ne').add_intCast m
  have := abs_pos.2 ht.ne_zero
  have := hp.pos
  have hpN (q : ℕ) := Rat.cast_nonneg (K := ℝ).2 (padicNorm.nonneg (q : ℚ) (p := p))
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨_, 1, le_rfl, rfl⟩ ?_ fun ε hε => ?_
  · rintro _ ⟨q, -, rfl⟩
    exact mul_nonneg (mul_nonneg (by positivity) (hpN q)) (distToNearestInt_nonneg _)
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((a : ℝ) / (|θ| * ε))
    (by exact_mod_cast hp.one_lt : (1 : ℝ) < p)
  -- Absorb the desired power of p into the Pell discriminant.
  let E := D * ((p : ℤ)^k)^2
  have hE : (E : ℝ) = (θ * p ^ k)^2 := by push_cast [E]; rw [mul_pow, hs]
  have hi := ht.mul_natCast (pow_ne_zero k hp.ne_zero)
  push_cast at hi
  have hEp : 0 < E := by exact_mod_cast (hE ▸ sq_pos_of_ne_zero hi.ne_zero : 0 < (E : ℝ))
  have hns : ¬IsSquare E := by
    rw [← irrational_sqrt_intCast_iff_of_nonneg hEp.le, hE, Real.sqrt_sq_eq_abs]
    rcases abs_choice (θ * p ^ k) with e | e <;> rw [e]
    exacts [hi, hi.neg]
  obtain ⟨x, y, h, hy⟩ := Pell.exists_of_not_isSquare hEp hns
  let N := p ^ k * y.natAbs
  have hN : 0 < N := Nat.mul_pos (pow_pos hp.pos _) (Int.natAbs_pos.mpr hy)
  have H : (x : ℝ)^2 - (θ * N)^2 = 1 := by
    have e : (x : ℝ)^2 - E * (y : ℝ)^2 = 1 := by exact_mod_cast h
    simpa [N, Nat.cast_natAbs, Int.cast_abs, ← mul_assoc, mul_pow, hE] using e
  set u := θ * (N : ℝ)
  let n : ℤ := if 0 ≤ u * x then x else -x
  have factor : ((n : ℝ) - u) * (n + u) = 1 ∧ |u| ≤ |n + u| := by
    dsimp [n]
    split <;> push_cast <;> constructor <;> first
      | apply sq_le_sq.mp; nlinarith [sq_nonneg (x : ℝ)]
      | nlinarith
  let q := a * N
  have hdist : distToNearestInt (q * ξ) ≤ 1 / (|θ| * N) := by
    apply (round_le _ (n - m * N)).trans
    rw [show (q : ℝ)*ξ - (↑(n - m*N : ℤ) : ℝ) = u-n by simp [u,q,hθ]; ring]
    apply (le_div_iff₀ (by positivity)).mpr
    rw [abs_sub_comm, ← show |u| = |θ| * N by simp [u, abs_mul]]
    calc
      _ ≤ |(n : ℝ) - u| * |n + u| := by gcongr |(n : ℝ) - u| * ?_; exact factor.2
      _ = 1 := by rw [← abs_mul, factor.1, abs_one]
  refine ⟨_, ⟨q, Nat.mul_pos ha hN, rfl⟩, ?_⟩
  have hd : ↑(p^k) ∣ (q : ℤ) := by
    exact_mod_cast (show p ^ k ∣ q from (dvd_mul_right (p^k) _).mul_left a)
  have hpad := Rat.cast_le (K := ℝ).2 (padicNorm.dvd_iff_norm_le.1 hd)
  simp [zpow_neg] at hpad
  have := hpN q
  calc
    _ ≤ (q : ℝ) * ((p : ℝ) ^ k)⁻¹ * (1 / (|θ| * N)) := by
      gcongr
      exact distToNearestInt_nonneg _
    _ = (a : ℝ) / (|θ| * (p : ℝ)^k) := by dsimp [q]; push_cast; field_simp
    _ < ε := by
      rw [div_lt_iff₀ (by positivity)] at hk ⊢
      nlinarith
