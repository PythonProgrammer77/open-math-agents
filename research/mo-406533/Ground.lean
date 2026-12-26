import Mathlib

/-! MO 406533. Uniform scalar resolvent estimates for any finite positive
spectrum, with a nonnegative reciprocal pin strength (zero = deleted vertex). -/

noncomputable section
open Filter Topology Finset Set
namespace Ground
variable {ι : Type*} [Fintype ι]
def resol (d : ι → ℝ) (b t : ℝ) := b + ∑ i, 1 / (d i - t)
def moment (d : ι → ℝ) := ∑ i, 1 / (d i)^2
variable {d : ι → ℝ} {b δ : ℝ}

lemma rising (hd : ∀ i, δ ≤ d i) {x y : ℝ} (h : x ≤ y) (hy : y < δ) :
    resol d b x ≤ resol d b y := by
  apply add_le_add_right
  apply sum_le_sum
  intro i _
  exact one_div_le_one_div_of_le (by linarith [hd i]) (by linarith)

theorem root (hδ : 0 < δ) (hd : ∀ i, δ ≤ d i)
    (hg : 4 ≤ δ * resol d b 0) :
    ∃! t, t ∈ Ioo 0 δ ∧ t * resol d b t = 1 := by
  have h0 : 0 < resol d b 0 := pos_of_mul_pos_right (by linarith : 0 < δ * resol d b 0) hδ.le
  have hm : StrictMonoOn (fun t => t * resol d b t) (Ioo 0 δ) := by
    intro x hx y hy hxy
    have hp := h0.trans_le (rising hd hx.1.le hx.2)
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hxy hp)
      (mul_le_mul_of_nonneg_left (rising hd hxy.le hy.2) hy.1.le)
  have hc : ContinuousOn (fun t => t * resol d b t) (Icc 0 (δ/4)) := by
    unfold resol
    refine continuousOn_id.mul (continuousOn_const.add (continuousOn_finsetSum _ ?_))
    intro i _
    apply continuousOn_const.div (continuousOn_const.sub continuousOn_id)
    intro t ht
    change d i - t ≠ 0
    linarith [ht.2,hd i]
  have hu : 1 ≤ δ/4 * resol d b (δ/4) := by
    have hh : resol d b 0 ≤ resol d b (δ/4) := rising hd (by linarith) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hh hδ.le]
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (by linarith : 0 ≤ δ/4) hc
    (show (1:ℝ) ∈ Icc (0 * resol d b 0) (δ/4 * resol d b (δ/4)) from ⟨by simp,hu⟩)
  change t * resol d b t = 1 at he
  have hi : t ∈ Ioo 0 δ := by
    refine ⟨lt_of_le_of_ne ht.1 ?_,by linarith [ht.2]⟩
    rintro rfl
    simp at he
  exact ⟨t,⟨hi,he⟩,fun _ hu' => hm.injOn hu'.1 hi (hu'.2.trans he.symm)⟩

lemma increment {u t : ℝ} (hp : 0 < u) (ht : 0 ≤ t) (h : 4*t ≤ u) :
    1/(u-t) - 1/u ≤ (4/3*t)*(1/u^2) := by
  have hm : 0 < u-t := by linarith
  field_simp
  nlinarith

/-- Relative error in replacing the root by the reciprocal of the resolvent at zero. -/
theorem brackets (hδ : 0 < δ) (hd : ∀ i, δ ≤ d i)
    (hg : 4 ≤ δ * resol d b 0) {t : ℝ} (ht : t ∈ Ioo 0 δ)
    (he : t * resol d b t = 1) :
    0 ≤ 1-t*resol d b 0 ∧ 1-t*resol d b 0 ≤ (4/3*moment d) / (resol d b 0)^2 := by
  have hp : 0 < resol d b 0 := pos_of_mul_pos_right (by linarith : 0 < δ * resol d b 0) hδ.le
  have hm : t*resol d b 0 ≤ 1 := by
    rw [←he]
    exact mul_le_mul_of_nonneg_left (rising hd ht.1.le ht.2) ht.1.le
  have hu : 4*t ≤ δ := le_of_mul_le_mul_right (by linarith : (4*t)*resol d b 0 ≤ δ*resol d b 0) hp
  have hs : resol d b t - resol d b 0 ≤ (4/3*t) * moment d := by
    unfold resol moment
    rw [add_sub_add_left_eq_sub,← Finset.sum_sub_distrib,mul_sum]
    apply sum_le_sum
    intro i _
    rw [sub_zero]
    exact increment (hδ.trans_le (hd i)) ht.1.le (hu.trans (hd i))
  refine ⟨by linarith,?_⟩
  have hmo : 0 ≤ moment d := by unfold moment; positivity
  calc
    _ = t * (resol d b t - resol d b 0) := by rw [mul_sub,he]
    _ ≤ t * (4/3*t * moment d) := mul_le_mul_of_nonneg_left hs ht.1.le
    _ = 4/3*moment d * t^2 := by ring
    _ ≤ _ := by
      rw [le_div_iff₀ (by positivity),mul_assoc,← mul_pow]
      exact mul_le_of_le_one_right (by positivity)
        (by nlinarith [mul_nonneg ht.1.le hp.le])

theorem scaling {D t : ℕ → ℝ} (hD : Tendsto D atTop atTop)
    (h : ∀ᶠ n in atTop, 0 ≤ 1-t n * D n ∧ 1-t n * D n ≤ (1/12)/(D n)^2) :
    Tendsto (fun n => t n * D n) atTop (𝓝 1) := by
  have h2 : Tendsto (fun n => (D n)^2) atTop atTop := by
    refine tendsto_atTop.mpr (fun y => ?_)
    filter_upwards [hD.eventually (eventually_ge_atTop (max y 1))] with n hn
    rw [max_le_iff] at hn
    nlinarith [hn.1,hn.2]
  have hh := (h2.const_div_atTop (1/12)).const_sub 1
  rw [sub_zero] at hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hh tendsto_const_nhds
    (h.mono fun i hi => by linarith [hi.2]) (h.mono fun i hi => by linarith [hi.1])

end Ground
