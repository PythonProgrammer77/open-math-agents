import Mathlib

/-!
Real smoothness of functions holomorphic on a neighborhood in several complex variables.
Average over the complex lines through the evaluation point, then switch the order of
integration to reproduce the function by a smooth compactly supported convolution.
No global regularity outside the neighborhood is required.
-/
open Metric Set Filter Topology MeasureTheory Real
open scoped ContDiff Convolution
noncomputable section
namespace HolomorphicSmooth
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [MeasurableSpace H] [BorelSpace H]
variable [InnerProductSpace ℝ H] [IsScalarTower ℝ ℂ H] [FiniteDimensional ℝ H]

omit [FiniteDimensional ℂ H] in
lemma rotate (a : ℂ) (ha : ‖a‖ = 1) (g : H → ℂ) :
    (∫ z : H, g (a • z)) = ∫ z : H, g z := by
  have hn : a ≠ 0 := norm_ne_zero_iff.mp (ha.symm ▸ one_ne_zero)
  let e : H ≃ₗᵢ[ℝ] H := {
    (LinearEquiv.smulOfNeZero ℂ H a hn).restrictScalars ℝ with
    norm_map' := fun z => by change ‖a • z‖ = ‖z‖; rw [norm_smul,ha,one_mul] }
  exact e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding g

lemma radial (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] {r : ℝ} (hr : 0 < r) :
    ∃ b : H → ℝ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ (0 < ∫ z, b z) ∧
      (∀ x y : H, ‖x‖ = ‖y‖ → b x = b y) ∧ (∀ x, r ≤ ‖x‖ → b x = 0) := by
  let f : ContDiffBump (0 : ℝ) := ⟨r^2/2,r^2,by positivity,by nlinarith⟩
  let b := fun x : H => f (‖x‖ ^ 2)
  have hb : ContDiff ℝ ∞ b := f.contDiff.comp (contDiff_norm_sq ℝ)
  have he (x : H) (hx : r ≤ ‖x‖) : b x = 0 := by
    apply f.zero_of_le_dist
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ hr.le hx _
  have hc : HasCompactSupport b := HasCompactSupport.intro (isCompact_closedBall (0:H) r)
    (fun z hz => he z (by rw [mem_closedBall,dist_zero_right,not_le] at hz;exact hz.le))
  refine ⟨b,hb,hc,?_,fun x y h => by simp only [b,h],he⟩
  apply integral_pos_of_integrable_nonneg_nonzero (x := (0:H)) hb.continuous
    (hb.continuous.integrable_of_hasCompactSupport hc) (fun x => f.nonneg)
  simpa only [b,norm_zero,ne_eq,zero_pow (by decide : 2 ≠ 0)] using
    (show f 0 ≠ 0 from (show f 0 = 1 from f.eventuallyEq_one.eq_of_nhds).symm ▸ one_ne_zero)

omit [FiniteDimensional ℂ H] [InnerProductSpace ℂ H] [IsScalarTower ℝ ℂ H] in
lemma swap (b : H → ℝ) (hc : HasCompactSupport b) (G : ℝ → H → ℂ)
    (hg : Continuous (Function.uncurry G)) (hgb : ∀ θ z, b z = 0 → G θ z = 0) :
    (∫ θ in (0:ℝ)..2*π, ∫ z, G θ z) = ∫ z, ∫ θ in (0:ℝ)..2*π, G θ z := by
  have he (g : ℝ → ℂ) : (∫ θ in (0:ℝ)..2*π, g θ) = ∫ θ : Icc (0:ℝ) (2*π), g θ ∂(Measure.comap Subtype.val volume) := by
    rw [intervalIntegral.integral_of_le (by positivity), integral_subtype_comap measurableSet_Icc,
        integral_Icc_eq_integral_Ioc]
  simp_rw [he]
  have : IsFiniteMeasureOnCompacts (Measure.comap (Subtype.val : Icc (0:ℝ) (2*π) → ℝ) volume) :=
    IsFiniteMeasureOnCompacts.comap' volume continuous_subtype_val
      (MeasurableEmbedding.subtype_coe measurableSet_Icc)
  apply integral_integral_swap_of_hasCompactSupport
  · exact hg.comp (continuous_subtype_val.prodMap continuous_id)
  · apply HasCompactSupport.intro (isCompact_univ.prod (show IsCompact (tsupport b) from hc))
    intro p hp
    apply hgb
    by_contra hn
    exact hp ⟨mem_univ _,subset_tsupport b hn⟩

omit [InnerProductSpace ℝ H] [IsScalarTower ℝ ℂ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] [FiniteDimensional ℂ H] in
lemma line {g : H → ℂ} (x z : H) {r : ℝ}
    (hd : ∀ w ∈ ball x r, DifferentiableAt ℂ g w) (hz : ‖z‖ < r) :
    (∫ θ in (0:ℝ)..2*π, g (x - circleMap 0 1 θ • z)) = (2 * π) • g x := by
  have hd' : DiffContOnCl ℂ (fun t : ℂ => g (x - t • z)) (ball 0 |(1:ℝ)|) := by
    apply DifferentiableOn.diffContOnCl
    rw [abs_one,closure_ball _ (by norm_num : (1:ℝ) ≠ 0)]
    intro t ht
    rw [mem_closedBall,dist_zero_right] at ht
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.comp t (hd (x - t • z) ?_) (by fun_prop : DifferentiableAt ℂ (fun a : ℂ => x - a • z) t)
    rw [mem_ball,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans_lt hz
  have h := hd'.circleAverage
  rw [circleAverage, zero_smul,sub_zero, inv_smul_eq_iff₀ (by positivity)] at h
  exact h

omit [FiniteDimensional ℂ H] in
lemma average (b : H → ℝ) (hc : HasCompactSupport b) (hb : Continuous b)
    (hrad : ∀ x y : H, ‖x‖ = ‖y‖ → b x = b y) {r : ℝ}
    (hs : ∀ x, r ≤ ‖x‖ → b x = 0) {g : H → ℂ} (hg : Continuous g) (x : H)
    (hd : ∀ w ∈ ball x r, DifferentiableAt ℂ g w) :
    (∫ z, b z • g (x - z)) = (∫ z, b z) • g x := by
  let G := fun (θ : ℝ) (z : H) => b z • g (x - circleMap 0 1 θ • z)
  have hcirc := continuous_circleMap (0:ℂ) 1
  have he := swap b hc G (by unfold Function.uncurry G; fun_prop)
    (fun θ z hz => by simp only [G,hz,zero_smul])
  have ht (θ : ℝ) : (∫ z, G θ z) = ∫ z, b z • g (x - z) := by
    have hn : ‖circleMap 0 1 θ‖ = 1 := by simp [norm_circleMap_zero]
    rw [← rotate _ hn (fun z => b z • g (x - z))]
    apply integral_congr_ae
    filter_upwards with z
    exact congrArg (· • g (x - circleMap 0 1 θ • z))
      (hrad z _ (by rw [norm_smul, hn, one_mul]))
  have hz (z : H) : (∫ θ in (0:ℝ)..2*π, G θ z) = b z • ((2*π) • g x) := by
    unfold G
    rw [intervalIntegral.integral_smul]
    by_cases h : b z = 0
    · rw [h,zero_smul,zero_smul]
    rw [line x z hd (lt_of_not_ge (fun h' => h (hs z h')))]
  simp_rw [ht,hz] at he
  rw [intervalIntegral.integral_const,sub_zero,integral_smul_const,smul_comm (∫ z,b z)] at he
  exact (smul_right_injective ℂ (by positivity : (2:ℝ)*π ≠ 0)) he

omit [FiniteDimensional ℂ H] in
theorem smooth {x : H} {f : H → ℂ} (hf : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ f z) :
    ContDiffAt ℝ ∞ f x := by
  obtain ⟨R,hR,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hf
  let r := R / 4
  have hr : 0 < r := by unfold r; positivity
  have hR' : R = 4*r := by unfold r; ring
  let u : ContDiffBump x := ⟨2*r,3*r,by positivity,by linarith⟩
  let g := fun z => u z • f z
  have hg : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z ∈ closedBall x R
    · have hd : DifferentiableAt ℂ f z := hsub hz
      exact u.continuous.continuousAt.smul hd.continuousAt
    · apply (continuousAt_const (y := (0:ℂ))).congr
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with w hw
      have hw' : R < dist w x := lt_of_not_ge hw
      change (0:ℂ) = u w • f w
      rw [u.zero_of_le_dist (show 3*r ≤ dist w x by linarith), zero_smul]
  have he (z : H) (hz : z ∈ ball x (2*r)) : g z = f z := by
    rw [show g z = u z • f z from rfl, u.one_of_mem_closedBall (ball_subset_closedBall hz),one_smul]
  obtain ⟨b,hb,hc,hm,hrad,hs⟩ := radial H hr
  have hconv := hc.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ (E:=ℂ) ℝ)
    hb (hg.locallyIntegrable (μ := volume))
  apply (hconv.const_smul (∫ z,b z)⁻¹).contDiffAt.congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds x hr] with y hy
  have hd : ∀ w ∈ ball y r, DifferentiableAt ℂ g w := by
    intro w hw
    have hw' : w ∈ ball x (2*r) := ball_subset_ball' (by
      rw [mem_ball] at hy;linarith : r + dist y x ≤ 2*r) hw
    have hd' : DifferentiableAt ℂ f w :=
      hsub (ball_subset_closedBall (ball_subset_ball (by linarith : 2*r ≤ R) hw'))
    exact hd'.congr_of_eventuallyEq (eventuallyEq_of_mem (isOpen_ball.mem_nhds hw') he)
  change f y = (∫ z,b z)⁻¹ • ∫ z, b z • g (y - z)
  rw [average b hc hb.continuous hrad hs hg y hd,inv_smul_smul₀ hm.ne',
    he y (ball_subset_ball (by linarith : r ≤ 2*r) hy)]

theorem scalar {n : ℕ} {x : Fin n → ℂ} {f : (Fin n → ℂ) → ℂ}
    (hf : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ f z) : ContDiffAt ℝ ∞ f x := by
  let e : EuclideanSpace ℂ (Fin n) ≃L[ℂ] (Fin n → ℂ) :=
    PiLp.continuousLinearEquiv 2 ℂ (fun _ => ℂ)
  let := InnerProductSpace.complexToReal (G := EuclideanSpace ℂ (Fin n))
  have hd : ∀ᶠ z in 𝓝 (e.symm x), DifferentiableAt ℂ (f ∘ e) z := by
    have h : Tendsto e (𝓝 (e.symm x)) (𝓝 x) := by
      simpa only [e.apply_symm_apply] using e.continuous.tendsto (e.symm x)
    filter_upwards [h.eventually hf] with z hz
    exact hz.comp z e.differentiableAt
  have he := (smooth hd).comp x (e.symm.contDiff.restrict_scalars ℝ).contDiffAt
  simpa only [Function.comp_assoc,
    ContinuousLinearEquiv.self_comp_symm, Function.comp_id] using he

theorem vector {n m : ℕ} {x : Fin n → ℂ} {f : (Fin n → ℂ) → Fin m → ℂ}
    (hf : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ f z) : ContDiffAt ℝ ∞ f x := by
  rw [contDiffAt_pi]
  intro i
  apply scalar
  filter_upwards [hf] with z hz
  exact (differentiableAt_pi.mp hz) i

end HolomorphicSmooth
end
