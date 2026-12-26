import Mathlib
namespace TraceLaw
open Finset Set Filter Topology
noncomputable section
def r (t x : ℝ) := x / (1+t*x)

lemma diff {t x y : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    r t x - r t y = (x-y) / ((1+t*x)*(1+t*y)) := by
  unfold r
  field_simp
  ring

lemma lip {t x y : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |r t x - r t y| ≤ |x-y| := by
  rw [diff ht hx hy, abs_div, abs_of_pos (by positivity : 0 < (1+t*x)*(1+t*y))]
  exact div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le
    (by nlinarith) (by nlinarith))

variable {ι : Type*} [Fintype ι] (w t : ι → ℝ) (a : ℝ)
def law (x : ℝ) := a*x + ∑ i, w i * r (t i) x

theorem lower (hw : ∀ i, 0 ≤ w i) (ht : ∀ i, 0 ≤ t i)
    {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) :
    a*(y-x) ≤ law w t a y - law w t a x := by
  have k : 0 ≤ ∑ i, w i * (r (t i) y - r (t i) x) := by
    apply sum_nonneg
    intro i _
    apply mul_nonneg (hw i)
    rw [diff (ht i) (hx.trans h) hx]
    exact div_nonneg (sub_nonneg.mpr h) (by have := ht i; have := hx.trans h; positivity)
  simp only [mul_sub, sum_sub_distrib] at k
  unfold law
  linarith

theorem gap (hw : ∀ i, 0 ≤ w i) (ht : ∀ i, 0 ≤ t i)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    a*|x-y| ≤ |law w t a x - law w t a y| := by
  rcases le_total x y with h|h
  · rw [abs_sub_comm, abs_sub_comm (law w t a x), abs_of_nonneg (sub_nonneg.mpr h)]
    exact (lower w t a hw ht hx h).trans (le_abs_self _)
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  exact (lower w t a hw ht hy h).trans (le_abs_self _)

theorem root (hw : ∀ i, 0 ≤ w i) (ht : ∀ i, 0 ≤ t i) (ha : 0 < a)
    {ρ : ℝ} (hr : 0 < ρ) : ∃! x, 0 ≤ x ∧ law w t a x = ρ := by
  have hc : ContinuousOn (law w t a) (Icc 0 (ρ/a)) := by
    unfold law r
    refine (continuous_const.mul continuous_id).continuousOn.add ?_
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_const.mul
    apply ContinuousOn.div continuousOn_id (by fun_prop)
    intro x h
    have := ht i
    have := h.1
    positivity
  have z : law w t a 0 = 0 := by simp [law,r]
  have b := lower w t a hw ht le_rfl (show 0 ≤ ρ/a by positivity)
  rw [sub_zero,mul_div_cancel₀ _ ha.ne',z,sub_zero] at b
  obtain ⟨x,hx,e⟩ := intermediate_value_Icc (show 0 ≤ ρ/a by positivity) hc
    (show ρ ∈ Icc (law w t a 0) (law w t a (ρ/a)) from ⟨by rw [z]; exact hr.le,b⟩)
  refine ⟨x,⟨hx.1,e⟩,?_⟩
  rintro y ⟨hy,ey⟩
  by_contra neq
  have h := gap w t a hw ht hy hx.1
  rw [ey,e,sub_self,abs_zero] at h
  exact (not_lt.mpr h) (mul_pos ha (abs_pos.mpr (sub_ne_zero.mpr neq)))

theorem error_bound (hw : ∀ i, 0 ≤ w i) (ht : ∀ i, 0 ≤ t i)
    {x s : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) (Y : ι → ℝ) (hy : ∀ i, 0 ≤ Y i)
    (eq : law w t a s = a*x + ∑ i, w i * r (t i) (Y i)) :
    a*|x-s| ≤ ∑ i, w i * |x-Y i| := by
  apply (gap w t a hw ht hx hs).trans
  rw [eq,law,add_sub_add_left_eq_sub,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [← mul_sub, abs_mul, abs_of_nonneg (hw i)]
  exact mul_le_mul_of_nonneg_left (lip (ht i) hx (hy i)) (hw i)

theorem convergence (ha : 0 < a) (s e : ℕ → ℝ) (q : ℝ)
    (bound : ∀ n, a * |s n-q| ≤ |e n|) (he : Tendsto e atTop (𝓝 0)) :
    Tendsto s atTop (𝓝 q) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp he (a*ε) (by positivity)] with n hn
  rw [Real.dist_eq,sub_zero] at hn
  rw [Real.dist_eq]
  exact lt_of_mul_lt_mul_left ((bound n).trans_lt hn) ha.le

theorem two_laws :
    1/2 + r 1 1 = 1 ∧ 1/2 + (1/4)*r (1/2) 1 + (3/4)*r (3/2) 1 = 29/30 := by
  norm_num [r]
end
end TraceLaw
