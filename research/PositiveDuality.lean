import OMAStatements.S_mo_245543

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


/-!
Real alternating forms on paired complex frames. Change of complex frame multiplies
the real evaluation by a squared modulus. Reduce to a compact set by taking a
unitary frame of the image. Summing finitely many pulled back volume forms then
produces a form strictly positive on every complex plane of the given dimension.
-/
open OMA.S_mo_245543
open Set Filter Topology Module
open scoped ContDiff Matrix
noncomputable section
namespace FrameOrder
variable {n m p : ℕ} {X : Type} [TopologicalSpace X]

lemma paired (p : ℕ) : ∃ b : Basis (Fin (2 * p)) ℝ (E p),
    (∀ i, b (evenSlot i) = Pi.basisFun ℂ (Fin p) i) ∧
    (∀ i, b (oddSlot i) = Complex.I • Pi.basisFun ℂ (Fin p) i) := by
  let e := Pi.basisFun ℂ (Fin p)
  let index : Fin (2*p) → Fin p := fun i => ⟨i.val / 2,by omega⟩
  let v := fun i : Fin (2*p) =>
    if i.val % 2 = 0 then e (index i) else Complex.I • e (index i)
  have he (i : Fin p) : v (evenSlot i) = e i := by
    have hi : index (evenSlot i) = i := Fin.ext (by simp [index,evenSlot])
    unfold v
    rw [hi,if_pos (by simp [evenSlot])]
  have ho (i : Fin p) : v (oddSlot i) = Complex.I • e i := by
    have hi : index (oddSlot i) = i := Fin.ext (by simp only [index,oddSlot];omega)
    unfold v
    rw [hi,if_neg (by simp only [oddSlot];omega)]
  let S := Submodule.span ℝ (range v)
  have hspan : ⊤ ≤ S := by
    intro x _
    rw [← e.sum_repr x]
    apply S.sum_mem
    intro i _
    have he' : e i ∈ S := Submodule.subset_span ⟨_,he i⟩
    have ho' : Complex.I • e i ∈ S := Submodule.subset_span ⟨_,ho i⟩
    generalize (e.repr x) i = a
    rw [← Complex.re_add_im a,add_smul,mul_smul,Complex.coe_smul,Complex.coe_smul]
    exact S.add_mem (S.smul_mem _ he') (S.smul_mem _ ho')
  have hdim : Fintype.card (Fin (2*p)) = finrank ℝ (E p) := by
    rw [← Module.finrank_mul_finrank ℝ ℂ (E p),Complex.finrank_real_complex,
      finrank_pi,Fintype.card_fin,Fintype.card_fin]
  refine ⟨basisOfTopLeSpanOfCardEqFinrank v hspan hdim,?_,?_⟩
  · rw [coe_basisOfTopLeSpanOfCardEqFinrank];exact he
  rw [coe_basisOfTopLeSpanOfCardEqFinrank];exact ho

lemma isFrame {b : Basis (Fin (2*p)) ℝ (E p)}
    (he : ∀ i, b (evenSlot i) = Pi.basisFun ℂ (Fin p) i)
    (ho : ∀ i, b (oddSlot i) = Complex.I • Pi.basisFun ℂ (Fin p) i)
    (v : Fin (2*p) → E n) :
    (LinearIndependent ℂ (fun i : Fin p => v (evenSlot i)) ∧
      (∀ i : Fin p, v (oddSlot i) = Complex.I • v (evenSlot i))) ↔
    ∃ L : E p →ₗ[ℂ] E n, Function.Injective L ∧ v = L ∘ b := by
  constructor
  · rintro ⟨hl,hv⟩
    let L := (Pi.basisFun ℂ (Fin p)).constr ℂ (fun i => v (evenSlot i))
    refine ⟨L,?_,?_⟩
    · exact (Pi.basisFun ℂ (Fin p)).injective_constr_of_linearIndependent hl
    funext i
    have h : ∃ j : Fin p, i = evenSlot j ∨ i = oddSlot j := by
      refine ⟨⟨i.val/2,by omega⟩,?_⟩
      simp only [Fin.ext_iff,evenSlot,oddSlot]
      omega
    obtain ⟨j,rfl|rfl⟩ := h
    · rw [Function.comp_apply,he]
      simp only [L,Basis.constr_basis]
    rw [Function.comp_apply,ho,map_smul,hv]
    simp only [L,Basis.constr_basis]
  · rintro ⟨L,hl,rfl⟩
    simp only [Function.comp_apply,he,ho,map_smul]
    exact ⟨(Pi.basisFun ℂ (Fin p)).linearIndependent.map' L (LinearMap.ker_eq_bot.mpr hl),
      fun _ => trivial⟩

lemma detValue (b : Basis (Fin (2*p)) ℝ (E p)) (U : E p →ₗ[ℂ] E p) :
    b.det (U ∘ b) = Complex.normSq (LinearMap.det U) := by
  change b.det ((U.restrictScalars ℝ) ∘ b) = _
  rw [b.det_comp, b.det_self, mul_one, LinearMap.det_restrictScalars,Algebra.norm_complex_eq]
  rfl

lemma scale (b : Basis (Fin (2*p)) ℝ (E p))
    (L : E p →ₗ[ℂ] E n) (U : E p →ₗ[ℂ] E p)
    (g : E n [⋀^Fin (2*p)]→L[ℝ] ℂ) :
    (g (L ∘ U ∘ b)).re = (g (L ∘ b)).re * Complex.normSq (LinearMap.det U) := by
  let f := Complex.reCLM.toLinearMap.compAlternatingMap
    (g.toAlternatingMap.compLinearMap (L.restrictScalars ℝ))
  change f (U ∘ b) = f b * _
  conv_lhs => rw [AlternatingMap.eq_smul_basis_det b f]
  rw [AlternatingMap.smul_apply,smul_eq_mul,detValue]

lemma scale_pos (U : E p →ₗ[ℂ] E p) (hU : Function.Injective U) :
    0 < Complex.normSq (LinearMap.det U) :=
  Complex.normSq_pos.mpr ((U.isUnit_iff_isUnit_det).mp
    ((LinearMap.isUnit_iff_ker_eq_bot U).mpr (LinearMap.ker_eq_bot.mpr hU))).ne_zero

lemma volume (b : Basis (Fin (2*p)) ℝ (E p)) (B : E n →ₗ[ℂ] E p) :
    ∃ g : E n [⋀^Fin (2*p)]→L[ℝ] ℂ, ∀ L : E p →ₗ[ℂ] E n,
      (g (L ∘ b)).re = Complex.normSq (LinearMap.det (B.comp L)) := by
  let f := Complex.ofRealCLM.toLinearMap.compAlternatingMap
    (b.det.compLinearMap (B.restrictScalars ℝ))
  have hf : Continuous f := by
    change Continuous (fun v : Fin (2*p) → E n => (b.det (B ∘ v) : ℂ))
    simp only [Basis.det_apply]
    apply Complex.continuous_ofReal.comp
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    exact (b.coord i).continuous_of_finiteDimensional.comp
      (B.continuous_of_finiteDimensional.comp (continuous_apply j))
  let g : E n [⋀^Fin (2*p)]→L[ℝ] ℂ :=
    { f.toMultilinearMap with
      cont := hf
      map_eq_zero_of_eq' := fun v i j => f.map_eq_zero_of_eq v }
  refine ⟨g,fun L => ?_⟩
  change ((b.det ((B.comp L) ∘ b) : ℂ)).re = _
  rw [Complex.ofReal_re,detValue]

lemma normalized (n p : ℕ) :
    ∃ K : Set (E p →L[ℂ] E n), IsCompact K ∧ (∀ L ∈ K, Function.Injective L) ∧
      ∀ M : E p →ₗ[ℂ] E n, Function.Injective M →
        ∃ L ∈ K, ∃ U : E p →ₗ[ℂ] E p, Function.Injective U ∧ M = L.toLinearMap.comp U := by
  let e := EuclideanSpace.equiv (Fin n) ℂ
  let a := EuclideanSpace.equiv (Fin p) ℂ
  let K : Set (E p →L[ℂ] E n) := {L | ∀ x, ‖e.symm (L x)‖ = ‖a.symm x‖}
  refine ⟨K,?_,?_,?_⟩
  · have hc : IsClosed K := by
      unfold K
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun x => isClosed_eq (by fun_prop) continuous_const
    apply IsCompact.of_isClosed_subset (isCompact_closedBall (0 : E p →L[ℂ] E n)
      (‖e.toContinuousLinearMap‖ * ‖a.symm.toContinuousLinearMap‖)) hc
    intro L hL
    rw [Metric.mem_closedBall,dist_zero_right]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    have he : ‖e (e.symm (L x))‖ ≤ ‖e.toContinuousLinearMap‖ * ‖e.symm (L x)‖ :=
      e.toContinuousLinearMap.le_opNorm _
    rw [e.apply_symm_apply,hL x] at he
    rw [mul_assoc]
    exact he.trans (mul_le_mul_of_nonneg_left (a.symm.toContinuousLinearMap.le_opNorm x)
      (norm_nonneg _))
  · intro L hL x y he
    have h : ‖a.symm (x-y)‖ = 0 := by
      rw [← hL _,map_sub,he,sub_self,map_zero,norm_zero]
    exact sub_eq_zero.mp (a.symm.injective ((norm_eq_zero.mp h).trans (map_zero _).symm))
  intro M hm
  let F := e.symm.toLinearEquiv.toLinearMap.comp M
  have hF : Function.Injective F := e.symm.injective.comp hm
  have hd : finrank ℂ (LinearMap.range F) = p := by
    rw [LinearMap.finrank_range_of_inj hF,finrank_pi,Fintype.card_fin]
  let o := ((stdOrthonormalBasis ℂ (LinearMap.range F)).reindex (finCongr hd)).repr
  let U := a.toLinearEquiv.toLinearMap.comp (o.toLinearEquiv.toLinearMap.comp F.rangeRestrict)
  let J := e.toLinearEquiv.toLinearMap.comp ((LinearMap.range F).subtype.comp
    (o.symm.toLinearEquiv.toLinearMap.comp a.symm.toLinearEquiv.toLinearMap))
  refine ⟨J.toContinuousLinearMap,?_,U,?_,?_⟩
  · intro x
    change ‖e.symm (e (o.symm (a.symm x) : EuclideanSpace ℂ (Fin n)))‖ = _
    rw [e.symm_apply_apply]
    exact o.symm.norm_map _
  · intro x y h
    exact hF (congrArg Subtype.val (o.injective (a.injective h)))
  · apply LinearMap.ext
    intro x
    change M x = e (o.symm (a.symm (a (o (F.rangeRestrict x)))) : EuclideanSpace ℂ (Fin n))
    rw [a.symm_apply_apply,o.symm_apply_apply]
    exact (e.apply_symm_apply _).symm

theorem positive_volume (n : ℕ) (b : Basis (Fin (2*p)) ℝ (E p)) :
    ∃ g : E n [⋀^Fin (2*p)]→L[ℝ] ℂ, ∀ M : E p →ₗ[ℂ] E n,
      Function.Injective M → 0 < (g (M ∘ b)).re := by
  classical
  obtain ⟨K,hK,hi,hN⟩ := normalized n p
  choose g hg using volume (n := n) b
  let V := fun (B : E n →ₗ[ℂ] E p) => {L : E p →L[ℂ] E n | 0 < (g B (L ∘ b)).re}
  have ho (B : E n →ₗ[ℂ] E p) : IsOpen (V B) := by
    apply isOpen_lt continuous_const
    exact Complex.continuous_re.comp ((g B).cont.comp
      (continuous_pi fun j => continuous_id.clm_apply continuous_const))
  have hc : K ⊆ ⋃ B, V B := by
    intro L hL
    obtain ⟨B,hB⟩ := L.toLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr (hi L hL))
    apply mem_iUnion.mpr
    refine ⟨B,?_⟩
    change 0 < (g B (L.toLinearMap ∘ b)).re
    rw [hg,hB]
    exact scale_pos _ Function.injective_id
  obtain ⟨t,ht⟩ := hK.elim_finite_subcover V ho hc
  refine ⟨∑ B ∈ t,g B,fun M hM => ?_⟩
  obtain ⟨L,hL,U,hU,rfl⟩ := hN M hM
  change 0 < ((∑ B ∈ t,g B) (L.toLinearMap ∘ U ∘ b)).re
  rw [scale,ContinuousAlternatingMap.sum_apply,Complex.re_sum]
  refine mul_pos (Finset.sum_pos' ?_ ?_) (scale_pos U hU)
  · intro B _
    rw [hg]
    exact Complex.normSq_nonneg _
  obtain ⟨B,hB,h⟩ := mem_iUnion₂.mp (ht hL)
  exact ⟨B,hB,h⟩

end FrameOrder
end

/-!
Smooth positive reference forms and uniform bounds over a compact complex atlas.
The form here is an order unit for evaluations on complex frames. No requirement
of closedness is made on the reference form, or on the form that it bounds.
-/
open OMA.S_mo_245543
open Set Filter Topology Module
open scoped ContDiff Matrix
noncomputable section
namespace FrameOrder
variable {n m p : ℕ} {X : Type} [TopologicalSpace X]

lemma eval_smooth {k : ℕ} {f : E n → E m [⋀^Fin k]→L[ℝ] ℂ} {z : E n}
    (hf : ∀ v, ContDiffAt ℝ ∞ (fun x => f x v) z) : ContDiffAt ℝ ∞ f z := by
  obtain ⟨b,_,_⟩ := paired m
  let T : (E m [⋀^Fin k]→L[ℝ] ℂ) →ₗ[ℝ] ((Fin k → Fin (2*m)) → ℂ) :=
    { toFun := fun g v => g (b ∘ v)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective T := by
    intro g h he
    apply ContinuousAlternatingMap.toAlternatingMap_injective
    exact b.ext_alternating (fun v _ => congrFun he v)
  obtain ⟨S,hS⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  have ht : ContDiffAt ℝ ∞ (fun x => T (f x)) z :=
    contDiffAt_pi.mpr (fun v => hf (b ∘ v))
  apply (S.toContinuousLinearMap.contDiff.contDiffAt.comp z ht).congr_of_eventuallyEq
  exact Eventually.of_forall fun x => (LinearMap.congr_fun hS (f x)).symm

lemma pull_smooth {k : ℕ} (g : E n [⋀^Fin k]→L[ℝ] ℂ)
    {T : E n → E n →L[ℝ] E n} {z : E n} (ht : ContDiffAt ℝ ∞ T z) :
    ContDiffAt ℝ ∞ (fun x => g.compContinuousLinearMap (T x)) z := by
  apply eval_smooth
  intro v
  have h : ContDiffAt ℝ ∞ (fun x i => T x (v i)) z :=
    contDiffAt_pi.mpr (fun _ => ht.clm_apply contDiffAt_const)
  exact g.toContinuousMultilinearMap.contDiff.contDiffAt.comp z h

variable {A : Atlas n X}

lemma transition (ha : ComplexAtlas A) (i j k x : X) (hi : x ∈ (A i).source)
    (hj : x ∈ (A j).source) (hk : x ∈ (A k).source) :
    fderiv ℝ (fun z => A k ((A i).symm z)) (A i x) =
      (fderiv ℝ (fun z => A k ((A j).symm z)) (A j x)).comp
        (fderiv ℝ (fun z => A j ((A i).symm z)) (A i x)) := by
  let T := fun i j z => A j ((A i).symm z)
  have he : T i j (A i x) = A j x := by simp only [T,(A i).left_inv hi]
  have hc : T i k =ᶠ[𝓝 (A i x)] T j k ∘ T i j := by
    have h : ∀ᶠ z in 𝓝 (A i x), (A i).symm z ∈ (A j).source := by
      apply ((A i).continuousAt_symm ((A i).map_source hi)).eventually
      rw [(A i).left_inv hi]
      exact (A j).open_source.eventually_mem hj
    filter_upwards [h] with z hz
    simp only [T,Function.comp_apply,(A j).left_inv hz]
  have hd : DifferentiableAt ℝ (T j k) (T i j (A i x)) := by
    rw [he]
    exact (ha.2 j k x hj hk).restrictScalars ℝ
  change fderiv ℝ (T i k) (A i x) = (fderiv ℝ (T j k) (A j x)).comp _
  rw [hc.fderiv_eq,fderiv_comp (A i x) hd ((ha.2 i j x hi hj).restrictScalars ℝ),he]

lemma tangent (ha : ComplexAtlas A) (i j x : X) (hi : x ∈ (A i).source)
    (hj : x ∈ (A j).source) :
    ∃ D : E n →ₗ[ℂ] E n, Function.Injective D ∧
      ∀ v, fderiv ℝ (fun z => A j ((A i).symm z)) (A i x) v = D v := by
  let T := fun i j z => A j ((A i).symm z)
  have ht := transition ha i j i x hi hj hi
  have he : T i i =ᶠ[𝓝 (A i x)] id :=
    eventuallyEq_of_mem ((A i).open_target.mem_nhds ((A i).map_source hi))
      (fun _ h => (A i).right_inv h)
  have hid : fderiv ℝ (T i i) (A i x) = ContinuousLinearMap.id ℝ (E n) := by
    rw [he.fderiv_eq,fderiv_id]
  rw [show fderiv ℝ (fun z => A i ((A i).symm z)) (A i x) = _ from hid,
    (ha.2 i j x hi hj).fderiv_restrictScalars ℝ] at ht
  refine ⟨(fderiv ℂ (T i j) (A i x)).toLinearMap,?_,fun v => ?_⟩
  · exact Function.LeftInverse.injective (f := ⇑(fderiv ℂ (T i j) (A i x)))
      (g := ⇑(fderiv ℝ (T j i) (A j x))) (fun v => DFunLike.congr_fun ht.symm v)
  rw [(ha.2 i j x hi hj).fderiv_restrictScalars ℝ]
  rfl

variable {A : Atlas n X}

lemma localForm [T2Space X] (ha : ComplexAtlas A) (i : X)
    (g : E n [⋀^Fin (2*p)]→L[ℝ] ℂ) :
    ∃ (b : X → ℝ) (F : Form n (2*p) X), Continuous b ∧ b i = 1 ∧
      (∀ x, 0 ≤ b x) ∧ (∀ x, b x ≠ 0 → x ∈ (A i).source) ∧ SmoothForm A F ∧
      ∀ j x, x ∈ (A j).source → F j (A j x) =
        b x • g.compContinuousLinearMap (fderiv ℝ (fun z => A i ((A j).symm z)) (A j x)) := by
  classical
  obtain ⟨f,hf,hc,hd,hr,h1⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    ((A i).open_target.mem_nhds ((A i).map_source (ha.1 i)))
  let K := (A i).symm '' tsupport f
  have hK : IsClosed K := (IsCompact.image_of_continuousOn hc
    ((A i).continuousOn_symm.mono hf)).isClosed
  have hk : K ⊆ (A i).source := by
    rintro _ ⟨z,hz,rfl⟩
    exact (A i).map_target (hf hz)
  let b := fun x => if x ∈ (A i).source then f (A i x) else 0
  have hb (x : X) (hx : b x ≠ 0) : x ∈ K := by
    by_cases h : x ∈ (A i).source
    · refine ⟨A i x,subset_tsupport f ?_,(A i).left_inv h⟩
      show f (A i x) ≠ 0
      intro he
      exact hx (by simp [b,h,he])
    exact False.elim (hx (if_neg h))
  let T := fun j z => A i ((A j).symm z)
  let F : Form n (2*p) X := fun j z => b ((A j).symm z) •
    g.compContinuousLinearMap (fderiv ℝ (T j) z)
  have ht (j x : X) (hj : x ∈ (A j).source) : F j (A j x) =
      b x • g.compContinuousLinearMap (fderiv ℝ (T j) (A j x)) := by
    simp only [F,(A j).left_inv hj]
  refine ⟨b,F,?_,by simp [b,ha.1 i,h1],?_,fun x hx => hk (hb x hx),⟨?_,?_⟩,ht⟩
  · rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ K
    · have h := hd.continuous
      apply (h.continuousAt.comp ((A i).continuousAt (hk hx))).congr
      filter_upwards [(A i).open_source.mem_nhds (hk hx)] with y hy
      exact (if_pos hy).symm
    apply (continuousAt_const (y := (0:ℝ))).congr
    filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
    exact (not_ne_iff.mp (mt (hb y) hy)).symm
  · intro x
    unfold b
    split
    · exact (hr (mem_range_self _)).1
    exact le_rfl
  · intro j z hz
    apply ContDiffAt.contDiffWithinAt
    have hcont := (A j).continuousAt_symm hz
    by_cases hx : (A j).symm z ∈ K
    · have h₁ := hcont.eventually ((A i).open_source.eventually_mem (hk hx))
      have h₂ := (A j).open_target.eventually_mem hz
      have he : ContDiffAt ℝ ∞ (T j) z := by
        apply HolomorphicSmooth.vector
        filter_upwards [h₁,h₂] with w hw hw'
        simpa only [(A j).right_inv hw'] using ha.2 j i _ ((A j).map_target hw') hw
      have hD : ContDiffAt ℝ ∞ (fderiv ℝ (T j)) z := he.fderiv_right (by simp)
      apply ((hd.contDiffAt.comp z he).smul (pull_smooth g hD)).congr_of_eventuallyEq
      filter_upwards [h₁] with w hw
      simp only [F,b,if_pos hw,T]
      rfl
    apply (contDiffAt_const (c := (0:E n [⋀^Fin (2*p)]→L[ℝ] ℂ))).congr_of_eventuallyEq
    filter_upwards [hcont.eventually (hK.isOpen_compl.eventually_mem hx)] with w hw
    apply ContinuousAlternatingMap.ext
    intro v
    simp only [F,not_ne_iff.mp (mt (hb _) hw),ContinuousAlternatingMap.smul_apply,
      zero_smul]
    rfl
  intro j k x hj hk'
  dsimp only
  rw [ht j x hj,ht k x hk']
  by_cases h : b x = 0
  · apply ContinuousAlternatingMap.ext
    intro v
    simp [h]
  have he : fderiv ℝ (T j) (A j x) =
      (fderiv ℝ (T k) (A k x)).comp (fderiv ℝ (fun z => A k ((A j).symm z)) (A j x)) :=
    transition ha _ _ _ _ hj hk' (hk (hb x h))
  rw [he]
  rfl

variable {A : Atlas n X} {k : ℕ}

lemma smooth_zero (A : Atlas n X) (k : ℕ) : SmoothForm A (0 : Form n k X) :=
  ⟨fun _ => contDiffOn_const,fun _ _ _ _ _ => rfl⟩

lemma smooth_add {f g : Form n k X} (hf : SmoothForm A f) (hg : SmoothForm A g) :
    SmoothForm A (f+g) := by
  refine ⟨fun i => (hf.1 i).add (hg.1 i),?_⟩
  intro i j x hi hj
  simp only [Pi.add_apply,hf.2 i j x hi hj,hg.2 i j x hi hj]
  rfl

lemma smooth_smul {f : Form n k X} (c : ℝ) (hf : SmoothForm A f) :
    SmoothForm A (c • f) := by
  refine ⟨fun i => (hf.1 i).const_smul c,?_⟩
  intro i j x hi hj
  simp only [Pi.smul_apply,hf.2 i j x hi hj]
  rfl

lemma smooth_sum {ι : Type} {F : ι → Form n k X}
    (hf : ∀ i, SmoothForm A (F i)) (t : Finset ι) : SmoothForm A (∑ i ∈ t, F i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty];exact smooth_zero A k
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact smooth_add (hf i) ih

variable {A : Atlas n X}

theorem global_positive [T2Space X] [CompactSpace X] (ha : ComplexAtlas A)
    (b : Basis (Fin (2*p)) ℝ (E p)) :
    ∃ F : Form n (2*p) X, SmoothForm A F ∧
      ∀ i x, x ∈ (A i).source → ∀ L : E p →ₗ[ℂ] E n, Function.Injective L →
        0 < (F i (A i x) (L ∘ b)).re := by
  classical
  obtain ⟨g,hg⟩ := positive_volume n b
  choose u f hc h1 hn hs hf he using fun j => localForm ha j g
  let V := fun j => {x | 0 < u j x}
  have ho : ∀ i, IsOpen (V i) := fun i => isOpen_lt continuous_const (hc i)
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover V ho (fun x _ =>
    mem_iUnion.mpr ⟨x,show 0 < u x x by rw [h1];exact zero_lt_one⟩)
  refine ⟨∑ j ∈ t, f j,smooth_sum hf t,?_⟩
  intro i x hx L hL
  have hp (j : X) (h : 0 < u j x) : 0 < (f j i (A i x) (L ∘ b)).re := by
    obtain ⟨D,hD,hE⟩ := tangent ha i j x hx (hs j x h.ne')
    rw [he _ _ _ hx,ContinuousAlternatingMap.smul_apply,Complex.smul_re,smul_eq_mul]
    apply mul_pos h
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    simpa only [Function.comp_def,LinearMap.comp_apply,hE] using
      hg (D.comp L) (hD.comp hL)
  rw [Finset.sum_apply,Finset.sum_apply,ContinuousAlternatingMap.sum_apply,Complex.re_sum]
  apply Finset.sum_pos'
  · intro j _
    rcases (hn j x).eq_or_lt with h|h
    · rw [he _ _ _ hx,ContinuousAlternatingMap.smul_apply,← h,zero_smul,Complex.zero_re]
    exact (hp j h).le
  obtain ⟨j,hj,h⟩ := mem_iUnion₂.mp (ht (mem_univ x))
  exact ⟨j,hj,hp j h⟩

variable {A : Atlas n X}

lemma chart_bound (b : Basis (Fin (2*p)) ℝ (E p))
    {u f : Form n (2*p) X} (hu : SmoothForm A u) (hf : SmoothForm A f)
    (hp : ∀ i x, x ∈ (A i).source → ∀ M : E p →ₗ[ℂ] E n, Function.Injective M →
      0 < (u i (A i x) (M ∘ b)).re)
    (i : X) {K : Set (E n)} (hc : IsCompact K) (ht : K ⊆ (A i).target) :
    ∃ c : ℝ, ∀ z ∈ K, ∀ M : E p →ₗ[ℂ] E n, Function.Injective M →
      (f i z (M ∘ b)).re ≤ c * (u i z (M ∘ b)).re := by
  obtain ⟨S,hS,hi,hN⟩ := normalized n p
  let W := K ×ˢ S
  let V := fun (g : Form n (2*p) X) (q : E n × (E p →L[ℂ] E n)) =>
    (g i q.1 (q.2 ∘ b)).re
  have hV (g : Form n (2*p) X) (hg : SmoothForm A g) : ContinuousOn (V g) W := by
    have h₁ : ContinuousOn (fun q : E n × (E p →L[ℂ] E n) => g i q.1) W :=
      (hg.1 i).continuousOn.comp continuous_fst.continuousOn (fun q hq => ht hq.1)
    have h₂ : Continuous (fun q : E n × (E p →L[ℂ] E n) => q.2 ∘ b) :=
      continuous_pi fun _ => continuous_snd.clm_apply continuous_const
    exact Complex.continuous_re.comp_continuousOn (h₁.eval h₂.continuousOn)
  have hv (q : E n × (E p →L[ℂ] E n)) (hq : q ∈ W) : 0 < V u q := by
    have h := ht hq.1
    have h' := hp i _ ((A i).map_target h) q.2.toLinearMap (hi q.2 hq.2)
    rw [(A i).right_inv h] at h'
    exact h'
  obtain ⟨c,hl⟩ := (hc.prod hS).bddAbove_image
    ((hV f hf).div (hV u hu) (fun q hq => (hv q hq).ne'))
  refine ⟨c,fun z hz M hM => ?_⟩
  obtain ⟨L,hL,U,hU,rfl⟩ := hN M hM
  have hq : (z,L) ∈ W := ⟨hz,hL⟩
  have he : V f (z,L) / V u (z,L) ≤ c := hl (mem_image_of_mem _ hq)
  change (f i z (L.toLinearMap ∘ U ∘ b)).re ≤ c * (u i z (L.toLinearMap ∘ U ∘ b)).re
  rw [scale,scale,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (hv _ hq)).mp he) (scale_pos U hU).le

theorem dominates [CompactSpace X] (ha : ComplexAtlas A) (b : Basis (Fin (2*p)) ℝ (E p))
    {u f : Form n (2*p) X} (hu : SmoothForm A u) (hf : SmoothForm A f)
    (hp : ∀ i x, x ∈ (A i).source → ∀ M : E p →ₗ[ℂ] E n, Function.Injective M →
      0 < (u i (A i x) (M ∘ b)).re) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, ∀ M : E p →ₗ[ℂ] E n, Function.Injective M →
      (f x (A x x) (M ∘ b)).re ≤ c * (u x (A x x) (M ∘ b)).re := by
  classical
  have hloc (i : X) : ∃ (V : Set X) (c : ℝ), IsOpen V ∧ i ∈ V ∧
      ∀ x ∈ V, ∀ M : E p →ₗ[ℂ] E n, Function.Injective M →
        (f x (A x x) (M ∘ b)).re ≤ c * (u x (A x x) (M ∘ b)).re := by
    obtain ⟨r,hr,ht⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      ((A i).open_target.mem_nhds ((A i).map_source (ha.1 i)))
    obtain ⟨c,hc⟩ := chart_bound b hu hf hp i (isCompact_closedBall _ _) ht
    refine ⟨(A i).source ∩ (A i) ⁻¹' Metric.ball (A i i) r,c,
      (A i).continuousOn.isOpen_inter_preimage (A i).open_source Metric.isOpen_ball,
      ⟨ha.1 i,Metric.mem_ball_self hr⟩,?_⟩
    intro x hx M hM
    obtain ⟨D,hD,hE⟩ := tangent ha x i x (ha.1 x) hx.1
    rw [hf.2 x i x (ha.1 x) hx.1,hu.2 x i x (ha.1 x) hx.1]
    simpa only [ContinuousAlternatingMap.compContinuousLinearMap_apply,Function.comp_def,
      LinearMap.comp_apply,hE] using
        hc _ (Metric.ball_subset_closedBall hx.2) (D.comp M) (hD.comp hM)
  choose V c ho hi hl using hloc
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover V ho (fun x _ =>
    mem_iUnion.mpr ⟨x,hi x⟩)
  obtain ⟨C,hC⟩ := (t.finite_toSet.image c).bddAbove
  refine ⟨max C 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),fun x M hM => ?_⟩
  obtain ⟨i,hix,hx⟩ := mem_iUnion₂.mp (ht (mem_univ x))
  exact (hl i x hx M hM).trans (mul_le_mul_of_nonneg_right
    ((hC (mem_image_of_mem c hix)).trans (le_max_left _ _)) (hp x x (ha.1 x) M hM).le)

end FrameOrder
end


/-!
Algebraic separation for a family of linear tests with a common order unit.
If no translate of f by D is strictly positive, extend the value one on u
to a functional nonnegative on the cone generated by weakly positive
vectors, D, and the ray through the negative of f.
-/
open Submodule Set
open scoped NNReal
noncomputable section
namespace PositiveSeparation
variable {V : Type} [AddCommGroup V] [Module ℝ V] {ι : Type}

lemma cone (a : ι → V →ₗ[ℝ] ℝ) (D : Submodule ℝ V) (f : V) :
    ∃ K : PointedCone ℝ V, ∀ x, x ∈ K ↔
      ∃ d ∈ D, ∃ t : ℝ, 0 ≤ t ∧ ∀ i, 0 ≤ a i x + a i d + t * a i f := by
  refine ⟨{ carrier := {x | ∃ d ∈ D, ∃ t : ℝ, 0 ≤ t ∧ ∀ i, 0 ≤ a i x + a i d + t * a i f}
            zero_mem' := ⟨0,D.zero_mem,0,le_rfl,fun _ => by simp⟩
            add_mem' := ?_
            smul_mem' := ?_ },fun _ => Iff.rfl⟩
  · rintro x y ⟨d,hd,t,ht,hx⟩ ⟨e,he,s,hs,hy⟩
    refine ⟨d+e,D.add_mem hd he,t+s,add_nonneg ht hs,fun i => ?_⟩
    rw [map_add,map_add,add_mul]
    linarith [hx i,hy i]
  rintro c x ⟨d,hd,t,ht,hx⟩
  refine ⟨(c:ℝ) • d,D.smul_mem _ hd,(c:ℝ)*t,mul_nonneg c.2 ht,fun i => ?_⟩
  change 0 ≤ a i ((c:ℝ) • x) + _ + _
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_assoc,← mul_add,← mul_add]
  exact mul_nonneg c.2 (hx i)

lemma span_nonneg (a : ι → V →ₗ[ℝ] ℝ) (D : Submodule ℝ V) (f u : V)
    (hu : ∀ i, 0 < a i u) (hb : ∀ x, ∃ c : ℝ, 0 < c ∧ ∀ i, a i x ≤ c * a i u)
    (h : ¬ ∃ d ∈ D, ∀ i, 0 < a i (f+d)) {r : ℝ} {d : V} (hd : d ∈ D)
    {t : ℝ} (ht : 0 ≤ t) (hx : ∀ i, 0 ≤ a i (r • u) + a i d + t * a i f) : 0 ≤ r := by
  by_contra! hr
  apply h
  simp only [map_smul,smul_eq_mul] at hx
  rcases ht.eq_or_lt with he | hp
  · subst t
    obtain ⟨c,hc,hle⟩ := hb (-f)
    let b := (c+1) / (-r)
    have hpos : 0 < b := div_pos (by linarith) (by linarith)
    refine ⟨b • d,D.smul_mem _ hd,fun i => ?_⟩
    have he : (c+1) * a i u ≤ b * a i d := by
      calc
        _ = b * (-r * a i u) := by unfold b;rw [← mul_assoc, div_mul_cancel₀ _ (neg_ne_zero.mpr hr.ne)]
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [hx i]) hpos.le
    have hl := hle i
    rw [map_neg] at hl
    rw [map_add,map_smul,smul_eq_mul]
    linarith [hu i]
  refine ⟨t⁻¹ • d,D.smul_mem _ hd,fun i => ?_⟩
  rw [map_add,map_smul,smul_eq_mul]
  apply pos_of_mul_pos_right _ hp.le
  rw [mul_add,mul_inv_cancel_left₀ hp.ne']
  linarith [hx i,mul_neg_of_neg_of_pos hr (hu i)]

theorem separate (a : ι → V →ₗ[ℝ] ℝ) (D : Submodule ℝ V) (f u : V)
    (hu : ∀ i, 0 < a i u) (hb : ∀ x, ∃ c : ℝ, 0 < c ∧ ∀ i, a i x ≤ c * a i u)
    (h : ¬ ∃ d ∈ D, ∀ i, 0 < a i (f+d)) :
    ∃ L : V →ₗ[ℝ] ℝ, L u = 1 ∧ (∀ x, (∀ i, 0 ≤ a i x) → 0 ≤ L x) ∧
      (∀ d ∈ D, L d = 0) ∧ L f ≤ 0 := by
  have hn : u ≠ 0 := by
    intro he
    apply h
    refine ⟨0,D.zero_mem,fun i => ?_⟩
    have hi := hu i
    rw [he,map_zero] at hi
    exact False.elim (lt_irrefl _ hi)
  obtain ⟨K,hK⟩ := cone a D f
  let e := LinearEquiv.toSpanNonzeroSingleton ℝ V u hn
  let l : V →ₗ.[ℝ] ℝ := ⟨ℝ ∙ u,e.symm.toLinearMap⟩
  have he (c : ℝ) : (e c : V) = c • u := rfl
  have hl (c : ℝ) : l (e c) = c := e.symm_apply_apply _
  have hp : ∀ x : l.domain, (x : V) ∈ K → 0 ≤ l x := by
    intro x hx
    obtain ⟨c,rfl⟩ := e.surjective x
    rw [hl]
    obtain ⟨d,hd,t,ht,hi⟩ := (hK _).mp hx
    exact span_nonneg a D f u hu hb h hd ht hi
  have hd : ∀ y : V, ∃ x : l.domain, (x : V) + y ∈ K := by
    intro y
    obtain ⟨c,_,hc⟩ := hb (-y)
    refine ⟨e c,(hK _).mpr ⟨0,D.zero_mem,0,le_rfl,fun i => ?_⟩⟩
    change 0 ≤ a i (c • u + y) + _ + _
    rw [map_add,map_smul,smul_eq_mul,map_zero]
    have hi := hc i
    rw [map_neg] at hi
    linarith
  obtain ⟨L,hL,hp'⟩ := riesz_extension K l hp hd
  have ha' (d : V) (hD : d ∈ D) : 0 ≤ L d := by
    exact hp' d ((hK _).mpr ⟨-d,D.neg_mem hD,0,le_rfl,fun i => by simp⟩)
  refine ⟨L,?_,?_,?_,?_⟩
  · have h1 := (hL (e 1)).trans (hl 1)
    rw [he,one_smul] at h1
    exact h1
  · intro x hx
    exact hp' x ((hK _).mpr ⟨0,D.zero_mem,0,le_rfl,fun i => by simpa using hx i⟩)
  · intro d hd'
    exact le_antisymm (by simpa using ha' _ (D.neg_mem hd')) (ha' _ hd')
  · have hh := hp' (-f) ((hK _).mpr ⟨0,D.zero_mem,1,zero_le_one,fun i => by simp⟩)
    simpa using hh

theorem test (a : ι → V →ₗ[ℝ] ℝ) (S D : Submodule ℝ V) (hD : D ≤ S)
    {f u : V} (hf : f ∈ S) (hu : u ∈ S) (hp : ∀ i, 0 < a i u)
    (hb : ∀ x ∈ S, ∃ c : ℝ, 0 < c ∧ ∀ i, a i x ≤ c * a i u)
    (H : ∀ L : V →ₗ[ℝ] ℝ, (∃ x ∈ S, L x ≠ 0) →
      (∀ x ∈ S, (∀ i, 0 ≤ a i x) → 0 ≤ L x) → (∀ d ∈ D, L d = 0) → 0 < L f) :
    ∃ d ∈ D, ∀ i, 0 < a i (f+d) := by
  by_contra h
  have hn : ¬ ∃ d ∈ D.comap S.subtype, ∀ i, 0 < (a i).comp S.subtype (⟨f,hf⟩ + d) := by
    rintro ⟨d,hd,hd'⟩
    exact h ⟨d,hd,hd'⟩
  obtain ⟨l,hl,hnn,hz,hf'⟩ := separate (fun i => (a i).comp S.subtype)
    (D.comap S.subtype) ⟨f,hf⟩ ⟨u,hu⟩ hp (fun x => hb x x.property) hn
  obtain ⟨L,hL⟩ := l.exists_extend
  have he (x : V) (hx : x ∈ S) : L x = l ⟨x,hx⟩ := LinearMap.congr_fun hL ⟨x,hx⟩
  have h₁ : L u ≠ 0 := by rw [he u hu,hl];exact one_ne_zero
  have h₂ (x : V) (hx : x ∈ S) (h : ∀ i, 0 ≤ a i x) : 0 ≤ L x :=
    (he x hx).symm ▸ hnn ⟨x,hx⟩ h
  have h₃ (d : V) (hd : d ∈ D) : L d = 0 := (he d (hD hd)).trans (hz _ hd)
  have h' := H L ⟨u,hu,h₁⟩ h₂ h₃
  rw [he f hf] at h'
  exact h'.not_ge hf'

end PositiveSeparation
end

/-!
A closed real form of type (p,p) admits a positive representative in the same
de Rham class if and only if it pairs strictly positively with every positive
linear functional nonzero on smooth forms and vanishing on exact closed real
forms of type (p,p). Positivity of a functional is tested on smooth forms by
the real part of their evaluation on the paired frames of the problem.
-/
open OMA.S_mo_245543
open Set Filter Topology Module
open scoped ContDiff Matrix
noncomputable section
namespace FrameOrder
variable {n m p : ℕ} {X : Type} [TopologicalSpace X]

variable {A : Atlas n X} {k : ℕ}

lemma diff (ha : ComplexAtlas A) {f : Form n k X} (hf : SmoothForm A f) (i : X) :
    DifferentiableAt ℝ (f i) (A i i) :=
  ((hf.1 i).contDiffAt ((A i).open_target.mem_nhds ((A i).map_source (ha.1 i)))).differentiableAt
    (by simp)

lemma exactZero (A : Atlas n X) (k : ℕ) :
    Exact A k (fun _ _ => 0) := by
  cases k with
  | zero => exact fun _ _ => rfl
  | succ k =>
    refine ⟨0,smooth_zero A k,fun x v => ?_⟩
    have he : extDeriv ((0:ℝ) • (0 : Form n k X) x) (A x x) v = 0 := by
      rw [extDeriv_smul,ContinuousAlternatingMap.smul_apply,zero_smul]
    have hz : (0:ℝ) • (0 : Form n k X) x = (0 : Form n k X) x := by
      funext y
      apply ContinuousAlternatingMap.ext
      intro w
      rw [Pi.smul_apply,ContinuousAlternatingMap.smul_apply,zero_smul]
      rfl
    rw [hz] at he
    exact he

lemma exactAdd (ha : ComplexAtlas A)
    {f g : X → (Fin k → E n) → ℂ} (hf : Exact A k f) (hg : Exact A k g) :
    Exact A k (fun x v => f x v + g x v) := by
  cases k with
  | zero =>
    simp only [Exact] at *
    intro x v
    rw [hf,hg,add_zero]
  | succ k =>
    obtain ⟨u,hu,hu'⟩ := hf
    obtain ⟨w,hw,hw'⟩ := hg
    refine ⟨u+w,smooth_add hu hw,fun x v => ?_⟩
    rw [Pi.add_apply,extDeriv_add (diff ha hu x) (diff ha hw x),
      ContinuousAlternatingMap.add_apply,hu',hw']

lemma exactSmul {f : X → (Fin k → E n) → ℂ} (c : ℝ) (hf : Exact A k f) :
    Exact A k (fun x v => c • f x v) := by
  cases k with
  | zero =>
    simp only [Exact] at *
    intro x v
    rw [hf,smul_zero]
  | succ k =>
    obtain ⟨u,hu,hu'⟩ := hf
    refine ⟨c • u,smooth_smul c hu,fun x v => ?_⟩
    rw [Pi.smul_apply,extDeriv_smul,ContinuousAlternatingMap.smul_apply,hu']

theorem smooth_space (A : Atlas n X) (k : ℕ) :
    ∃ S : Submodule ℝ (Form n k X), ∀ f, f ∈ S ↔ SmoothForm A f := by
  exact ⟨{ carrier := {f | SmoothForm A f}
           zero_mem' := smooth_zero A k
           add_mem' := fun hf hg => smooth_add hf hg
           smul_mem' := fun c _ hf => smooth_smul c hf },fun _ => Iff.rfl⟩

variable {A : Atlas n X}

lemma pure (ha : ComplexAtlas A) (p : ℕ) :
    ∃ T : Submodule ℝ (Form n (2*p) X), ∀ f, f ∈ T ↔ SmoothForm A f ∧
      ∀ x, extDeriv (f x) (A x x) = 0 ∧
        ∀ v, (f x (A x x) v).im = 0 ∧
          (∑ i, f x (A x x) (Function.update v i (Complex.I • v i))) = 0 := by
  let W : Set (Form n (2*p) X) := {f | SmoothForm A f ∧
      ∀ x, extDeriv (f x) (A x x) = 0 ∧
        ∀ v, (f x (A x x) v).im = 0 ∧
          (∑ i, f x (A x x) (Function.update v i (Complex.I • v i))) = 0}
  refine ⟨{carrier := W,zero_mem' := ?_,add_mem' := ?_,smul_mem' := ?_},fun _ => Iff.rfl⟩
  · rintro f g ⟨hf,hf'⟩ ⟨hg,hg'⟩
    refine ⟨smooth_add hf hg,fun x => ⟨?_,fun v => ?_⟩⟩
    · rw [Pi.add_apply,extDeriv_add (diff ha hf x) (diff ha hg x),
        (hf' x).1,(hg' x).1,add_zero]
    simp only [Pi.add_apply,ContinuousAlternatingMap.add_apply,Complex.add_im,
      ((hf' x).2 v).1,((hg' x).2 v).1,Finset.sum_add_distrib,
      ((hf' x).2 v).2,((hg' x).2 v).2,add_zero,and_self]
  · refine ⟨smooth_zero A _,fun x => ⟨?_,fun v => ?_⟩⟩
    · change extDeriv (fun _ => (0 : E n [⋀^Fin (2*p)]→L[ℝ] ℂ)) (A x x) = 0
      simp [extDeriv]
      apply ContinuousAlternatingMap.ext
      intro w
      rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply]
      exact Finset.sum_eq_zero fun _ _ => smul_zero _
    · exact ⟨rfl,Finset.sum_eq_zero fun _ _ => rfl⟩
  · rintro c f ⟨hf,hf'⟩
    refine ⟨smooth_smul c hf,fun x => ⟨?_,fun v => ?_⟩⟩
    · rw [Pi.smul_apply,extDeriv_smul,(hf' x).1,smul_zero]
    simp only [Pi.smul_apply,ContinuousAlternatingMap.smul_apply,Complex.smul_im,
      ((hf' x).2 v).1,← Finset.smul_sum,((hf' x).2 v).2,smul_zero,and_self]

lemma exact_space (ha : ComplexAtlas A) (k : ℕ) :
    ∃ B : Submodule ℝ (Form n k X), ∀ f, f ∈ B ↔
      Exact A k (fun x v => f x (A x x) v) := by
  refine ⟨{ carrier := {f | Exact A k (fun x v => f x (A x x) v)}
            zero_mem' := exactZero A k
            add_mem' := ?_
            smul_mem' := ?_ },fun _ => Iff.rfl⟩
  · intro f g hf hg
    exact exactAdd ha hf hg
  intro c f hf
  exact exactSmul c hf

variable {A : Atlas n X}

lemma strict [CompactSpace X] (ha : ComplexAtlas A) (b : Basis (Fin (2*p)) ℝ (E p))
    {f : Form n (2*p) X} (hf : SmoothForm A f)
    (hp : ∀ x, ∀ M : E p →ₗ[ℂ] E n, Function.Injective M → 0 < (f x (A x x) (M ∘ b)).re)
    {L : Form n (2*p) X →ₗ[ℝ] ℝ}
    (hne : ∃ g, SmoothForm A g ∧ L g ≠ 0)
    (hL : ∀ g, SmoothForm A g → (∀ x, ∀ M : E p →ₗ[ℂ] E n, Function.Injective M →
      0 ≤ (g x (A x x) (M ∘ b)).re) → 0 ≤ L g) : 0 < L f := by
  have hp' (i x : X) (hx : x ∈ (A i).source) (M : E p →ₗ[ℂ] E n)
      (hM : Function.Injective M) : 0 < (f i (A i x) (M ∘ b)).re := by
    obtain ⟨D,hD,hE⟩ := tangent ha i x x hx (ha.1 x)
    rw [hf.2 i x x hx (ha.1 x)]
    simpa only [ContinuousAlternatingMap.compContinuousLinearMap_apply,Function.comp_def,
      LinearMap.comp_apply,hE] using hp x (D.comp M) (hD.comp hM)
  by_contra! hn
  have hle (g : Form n (2*p) X) (hg : SmoothForm A g) : L g ≤ 0 := by
    obtain ⟨c,hc,h⟩ := dominates ha b hf hg hp'
    have hi := hL _ (smooth_add (smooth_smul c hf) (smooth_smul (-1) hg)) (by
      intro x M hM
      simp only [Pi.add_apply,Pi.smul_apply,ContinuousAlternatingMap.add_apply,
        ContinuousAlternatingMap.smul_apply,Complex.add_re,Complex.smul_re,smul_eq_mul]
      linarith [h x M hM])
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hi
    linarith [mul_nonpos_of_nonneg_of_nonpos hc.le hn]
  obtain ⟨g,hg,hn⟩ := hne
  have h := hle _ (smooth_smul (-1) hg)
  rw [map_smul,smul_eq_mul] at h
  exact hn (le_antisymm (hle _ hg) (by linarith))

variable {A : Atlas n X}

theorem dual [T2Space X] [CompactSpace X] (ha : ComplexAtlas A)
    {f : Form n (2*p) X} (hf : SmoothForm A f)
    (D : Submodule ℝ (Form n (2*p) X)) (hD : ∀ g ∈ D, SmoothForm A g) :
    (∃ g ∈ D, ∀ x, ∀ v : Fin (2*p) → E n,
      LinearIndependent ℂ (fun i : Fin p => v (evenSlot i)) →
      (∀ i : Fin p, v (oddSlot i) = Complex.I • v (evenSlot i)) →
      0 < ((f+g) x (A x x) v).re) ↔
    ∀ L : Form n (2*p) X →ₗ[ℝ] ℝ,
      (∃ g, SmoothForm A g ∧ L g ≠ 0) →
      (∀ g, SmoothForm A g → (∀ x, ∀ v : Fin (2*p) → E n,
        LinearIndependent ℂ (fun i : Fin p => v (evenSlot i)) →
        (∀ i : Fin p, v (oddSlot i) = Complex.I • v (evenSlot i)) →
        0 ≤ (g x (A x x) v).re) → 0 ≤ L g) →
      (∀ g ∈ D, L g = 0) → 0 < L f := by
  obtain ⟨b,he,ho⟩ := paired p
  constructor
  · rintro ⟨g,hg,hpos⟩ L hne hL hz
    have h : 0 < L (f+g) := by
      apply strict ha b (smooth_add hf (hD g hg)) _ hne
      · intro w hw h
        apply hL w hw
        intro x v hv hv'
        obtain ⟨M,hM,rfl⟩ := (isFrame he ho v).mp ⟨hv,hv'⟩
        exact h x M hM
      intro x M hM
      obtain ⟨hi,hj⟩ := (isFrame he ho (M ∘ b)).mpr ⟨M,hM,rfl⟩
      exact hpos x _ hi hj
    rwa [map_add,hz g hg,add_zero] at h
  intro H
  obtain ⟨u,hu,hu'⟩ := global_positive ha b
  obtain ⟨S,hS⟩ := smooth_space A (2*p)
  let I := X × {M : E p →ₗ[ℂ] E n // Function.Injective M}
  let a : I → Form n (2*p) X →ₗ[ℝ] ℝ := fun i =>
    { toFun := fun w => (w i.1 (A i.1 i.1) (i.2.val ∘ b)).re
      map_add' := fun w g => by
        rw [Pi.add_apply,Pi.add_apply,ContinuousAlternatingMap.add_apply,Complex.add_re]
      map_smul' := fun c w => by
        rw [Pi.smul_apply,Pi.smul_apply,ContinuousAlternatingMap.smul_apply,Complex.smul_re];rfl }
  have hDS : D ≤ S := fun g hg => (hS g).mpr (hD g hg)
  have hp : ∀ i, 0 < a i u := fun i => hu' _ _ (ha.1 i.1) _ i.2.property
  have hb : ∀ w ∈ S, ∃ c : ℝ, 0 < c ∧ ∀ i, a i w ≤ c * a i u := by
    intro w hw
    obtain ⟨c,hc,h⟩ := dominates ha b hu ((hS w).mp hw) hu'
    exact ⟨c,hc,fun i => h i.1 _ i.2.property⟩
  have hl (L : Form n (2*p) X →ₗ[ℝ] ℝ) (hne : ∃ w ∈ S, L w ≠ 0)
      (hn : ∀ w ∈ S, (∀ i, 0 ≤ a i w) → 0 ≤ L w) (hz : ∀ g ∈ D, L g = 0) : 0 < L f := by
    obtain ⟨w,hw,hw'⟩ := hne
    apply H L ⟨w,(hS w).mp hw,hw'⟩ _ hz
    intro z hZ hz'
    apply hn z ((hS z).mpr hZ)
    intro i
    obtain ⟨hi,hj⟩ := (isFrame he ho (i.2.val ∘ b)).mpr ⟨_,i.2.property,rfl⟩
    exact hz' i.1 _ hi hj
  obtain ⟨g,hg,hg'⟩ := PositiveSeparation.test a S D hDS
    ((hS f).mpr hf) ((hS u).mpr hu) hp hb hl
  refine ⟨g,hg,fun x v hv hv' => ?_⟩
  obtain ⟨M,hM,rfl⟩ := (isFrame he ho v).mp ⟨hv,hv'⟩
  exact hg' (x,⟨M,hM⟩)

variable {A : Atlas n X}

theorem criterion [T2Space X] [CompactSpace X] (ha : ComplexAtlas A)
    {f : Form n (2*p) X} (hf : SmoothForm A f)
    (ht : ∀ x, extDeriv (f x) (A x x) = 0 ∧
      ∀ v, (f x (A x x) v).im = 0 ∧
        (∑ i, f x (A x x) (Function.update v i (Complex.I • v i))) = 0) :
    (∃ w : Form n (2*p) X, SmoothForm A w ∧
      Exact A (2*p) (fun x v => w x (A x x) v - f x (A x x) v) ∧
      ∀ x, extDeriv (w x) (A x x) = 0 ∧
        ∀ v, (w x (A x x) v).im = 0 ∧
          (∑ i, w x (A x x) (Function.update v i (Complex.I • v i))) = 0 ∧
          (LinearIndependent ℂ (fun i : Fin p => v (evenSlot i)) →
            (∀ i : Fin p, v (oddSlot i) = Complex.I • v (evenSlot i)) →
            0 < (w x (A x x) v).re)) ↔
    ∀ L : Form n (2*p) X →ₗ[ℝ] ℝ,
      (∃ g, SmoothForm A g ∧ L g ≠ 0) →
      (∀ g, SmoothForm A g → (∀ x, ∀ v : Fin (2*p) → E n,
        LinearIndependent ℂ (fun i : Fin p => v (evenSlot i)) →
        (∀ i : Fin p, v (oddSlot i) = Complex.I • v (evenSlot i)) →
        0 ≤ (g x (A x x) v).re) → 0 ≤ L g) →
      (∀ g, SmoothForm A g →
        Exact A (2*p) (fun x v => g x (A x x) v) →
        (∀ x, extDeriv (g x) (A x x) = 0 ∧
          ∀ v, (g x (A x x) v).im = 0 ∧
            (∑ i, g x (A x x) (Function.update v i (Complex.I • v i))) = 0) →
        L g = 0) → 0 < L f := by
  obtain ⟨T,hT⟩ := pure ha p
  obtain ⟨B,hB⟩ := exact_space ha (2*p)
  let D := T ⊓ B
  have hD (g : Form n (2*p) X) (hg : g ∈ D) : SmoothForm A g := ((hT g).mp hg.1).1
  have hf' : f ∈ T := (hT f).mpr ⟨hf,ht⟩
  constructor
  · rintro ⟨w,hw,hex,hpos⟩ L hne hl hz
    have hw' : w ∈ T := (hT w).mpr ⟨hw,fun x => ⟨(hpos x).1,fun v =>
      ⟨((hpos x).2 v).1,((hpos x).2 v).2.1⟩⟩⟩
    have he : w-f ∈ D := by
      refine ⟨T.sub_mem hw' hf',(hB _).mpr ?_⟩
      simpa only [Pi.sub_apply,ContinuousAlternatingMap.sub_apply] using hex
    apply (dual ha hf D hD).mp _ L hne hl
    · exact fun g hg => hz g (hD g hg) ((hB g).mp hg.2) ((hT g).mp hg.1).2
    refine ⟨w-f,he,?_⟩
    rw [add_sub_cancel]
    exact fun x v => ((hpos x).2 v).2.2
  intro H
  have hall : ∃ g ∈ D, ∀ x, ∀ v : Fin (2*p) → E n,
      LinearIndependent ℂ (fun i : Fin p => v (evenSlot i)) →
      (∀ i : Fin p, v (oddSlot i) = Complex.I • v (evenSlot i)) →
      0 < ((f+g) x (A x x) v).re := by
    apply (dual ha hf D hD).mpr
    exact fun L hne hl hz => H L hne hl fun g hg he ht =>
      hz g ⟨(hT _).mpr ⟨hg,ht⟩,(hB _).mpr he⟩
  obtain ⟨g,hg,hpos⟩ := hall
  obtain ⟨hw,hw'⟩ := (hT _).mp (T.add_mem hf' hg.1)
  refine ⟨f+g,hw,?_,fun x => ⟨(hw' x).1,fun v => ⟨((hw' x).2 v).1,
    ((hw' x).2 v).2,hpos x v⟩⟩⟩
  simp only [Pi.add_apply,ContinuousAlternatingMap.add_apply,add_sub_cancel_left]
  exact (hB g).mp hg.2

end FrameOrder
end
