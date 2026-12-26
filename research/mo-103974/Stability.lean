import Mathlib

/-! A necessary and sufficient finite-grid certificate for a two-delay equation. -/
namespace DelayGrid
open Complex Metric
noncomputable section

def H (a b c : ℂ) (k : ℝ) (z : ℂ) :=
  z + a + b * exp (-z) + c * exp (-(k*z))

def L (b c : ℂ) (k : ℝ) := 1 + ‖b‖ + ‖c‖ * k

lemma elip {x y : ℂ} (hx : x.re ≤ 0) (hy : y.re ≤ 0) :
    ‖exp x - exp y‖ ≤ ‖x-y‖ := by
  have cv : Convex ℝ {z : ℂ | z.re ≤ 0} := convex_halfSpace_le reLm.isLinear 0
  have bd : ∀ z ∈ {w : ℂ | w.re ≤ 0}, ‖deriv exp z‖ ≤ 1 := by
    intro z hz
    rw [(hasDerivAt_exp z).deriv, norm_exp]
    exact Real.exp_le_one_iff.mpr hz
  simpa using cv.norm_image_sub_le_of_norm_deriv_le
    (fun z _ => (hasDerivAt_exp z).differentiableAt) bd hy hx

lemma lip (a b c : ℂ) {k : ℝ} (hk : 0 ≤ k) {x y : ℂ} (hx : 0 ≤ x.re) (hy : 0 ≤ y.re) :
    ‖H a b c k x - H a b c k y‖ ≤ L b c k * ‖x-y‖ := by
  have p : ‖exp (-x) - exp (-y)‖ ≤ ‖x-y‖ := by
    have t := elip (x := -x) (y := -y) (by simpa) (by simpa)
    rwa [show -x - -y = -(x-y) by ring, norm_neg] at t
  have q : ‖exp (-(k*x)) - exp (-(k*y))‖ ≤ k * ‖x-y‖ := by
    have t := elip (x := -(k*x)) (y := -(k*y))
      (by simpa using mul_nonneg hk hx) (by simpa using mul_nonneg hk hy)
    rw [show -(k*x) - -(k*y) = -(k*(x-y)) by ring, norm_neg, norm_mul, norm_real,
      Real.norm_eq_abs, abs_of_nonneg hk] at t
    exact t
  let u := b * (exp (-x) - exp (-y))
  let v := c * (exp (-(k*x)) - exp (-(k*y)))
  rw [show H a b c k x - H a b c k y = x-y+u+v by unfold H u v; ring]
  have hu : ‖u‖ ≤ ‖b‖ * ‖x-y‖ := by
    unfold u
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left p (norm_nonneg b)
  have hv : ‖v‖ ≤ ‖c‖ * (k * ‖x-y‖) := by
    unfold v
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left q (norm_nonneg c)
  unfold L
  linarith [norm_add_le (x-y) u, norm_add_le (x-y+u) v]

theorem bound {a b c z : ℂ} {k : ℝ} (hk : 0 ≤ k) (hz : 0 ≤ z.re)
    (h : H a b c k z = 0) : ‖z‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
  have hb : ‖b * exp (-z)‖ ≤ ‖b‖ := by
    rw [norm_mul, norm_exp]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr (by simpa))
  have hc : ‖c * exp (-(k*z))‖ ≤ ‖c‖ := by
    rw [norm_mul, norm_exp]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (by simpa using mul_nonneg hk hz))
  have eq : z = -(a + b * exp (-z) + c * exp (-(k*z))) := by
    unfold H at h
    linear_combination h
  calc
    ‖z‖ = ‖a + b * exp (-z) + c * exp (-(k*z))‖ := by conv_lhs => rw [eq,norm_neg]
    _ ≤ _ := by
      linarith [norm_add_le a (b * exp (-z)),
        norm_add_le (a+b*exp (-z)) (c*exp (-(k*z)))]

def grid (N i j : ℕ) (R : ℝ) : ℂ := ⟨i / (N:ℝ), j / (N:ℝ) - R⟩
def certificate (a b c : ℂ) (k R : ℝ) :=
  ∃ N : ℕ, 0 < N ∧ ∀ i j : ℕ, i / (N:ℝ) ≤ R → j / (N:ℝ) ≤ 2*R →
    2 * L b c k / N < ‖H a b c k (grid N i j R)‖

lemma mesh {x : ℝ} (hx : 0 ≤ x) {N : ℕ} (hn : 0 < N) :
    ∃ i : ℕ, i / (N:ℝ) ≤ x ∧ x - i / (N:ℝ) ≤ 1 / (N:ℝ) := by
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  refine ⟨⌊x*N⌋₊, (div_le_iff₀ hn').mpr (Nat.floor_le (by positivity)), ?_⟩
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn']
  linarith [Nat.lt_floor_add_one (x*(N:ℝ))]

theorem stable_iff (a b c : ℂ) {k R : ℝ} (hk : 0 ≤ k) (hR : ‖a‖ + ‖b‖ + ‖c‖ ≤ R) :
    (∀ z, H a b c k z = 0 → z.re < 0) ↔ certificate a b c k R := by
  have h0 : 0 ≤ R := le_trans (by positivity) hR
  have hl : 0 < L b c k := by unfold L; positivity
  constructor
  · intro stable
    let K := closedBall (0:ℂ) (2*R) ∩ {z : ℂ | 0 ≤ z.re}
    have hc : IsCompact K := (isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const continuous_re)
    have hne : K.Nonempty := ⟨0, mem_closedBall_self (by positivity), by simp⟩
    have cont : Continuous (fun z => ‖H a b c k z‖) := by unfold H; fun_prop
    obtain ⟨z,hz,hm⟩ := hc.exists_isMinOn hne cont.continuousOn
    have nz : 0 < ‖H a b c k z‖ := norm_pos_iff.mpr fun e =>
      (not_lt.mpr hz.2) (stable z e)
    obtain ⟨N,hn⟩ := exists_nat_gt (2 * L b c k / ‖H a b c k z‖)
    have hn' : (0:ℝ) < N := lt_trans (by positivity) hn
    refine ⟨N, by exact_mod_cast hn', ?_⟩
    intro i j hi hj
    refine lt_of_lt_of_le ?_ (hm (a := grid N i j R) ?_)
    · rw [div_lt_iff₀ hn']
      rw [div_lt_iff₀ nz] at hn
      linarith
    constructor
    · rw [mem_closedBall, dist_zero_right]
      apply le_trans (norm_le_abs_re_add_abs_im _)
      change |(i:ℝ)/N| + |(j:ℝ)/N-R| ≤ 2*R
      have h : |(j:ℝ)/N-R| ≤ R := abs_le.mpr ⟨by linarith [show 0 ≤ (j:ℝ)/N by positivity],
        by linarith⟩
      rw [abs_of_nonneg (show 0 ≤ (i:ℝ)/N by positivity)]
      linarith
    · change 0 ≤ (i:ℝ)/N
      positivity
  · rintro ⟨N,hn,hg⟩ z hz
    by_contra! h
    have bnd := (bound hk h hz).trans hR
    have hi := (le_abs_self z.re).trans ((abs_re_le_norm z).trans bnd)
    obtain ⟨lo,up⟩ := abs_le.mp ((abs_im_le_norm z).trans bnd)
    obtain ⟨i,hix,di⟩ := mesh h hn
    obtain ⟨j,hjy,dj⟩ := mesh (show 0 ≤ z.im + R by linarith) hn
    have gs := hg i j (hix.trans hi) (by linarith)
    have x : 0 ≤ (grid N i j R).re := by change 0 ≤ (i:ℝ)/N; positivity
    have near : ‖z - grid N i j R‖ ≤ 2 / (N:ℝ) := by
      apply le_trans (norm_le_abs_re_add_abs_im _)
      change |z.re - (i:ℝ)/N| + |z.im - ((j:ℝ)/N-R)| ≤ _
      rw [abs_of_nonneg (by linarith : 0 ≤ z.re - (i:ℝ)/N),
        abs_of_nonneg (by linarith : 0 ≤ z.im - ((j:ℝ)/N-R))]
      rw [show (2:ℝ)/N = 1/N+1/(N:ℝ) by ring]
      linarith
    have v := lip a b c hk h x
    rw [hz, zero_sub, norm_neg] at v
    apply (not_le.mpr gs)
    exact (v.trans (mul_le_mul_of_nonneg_left near hl.le)).trans_eq (by ring)
end
end DelayGrid
