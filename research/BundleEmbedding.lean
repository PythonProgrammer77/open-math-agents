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
Construct a global orthogonal projection from arbitrary holomorphic transition matrices
over a compact Hausdorff base. The rows of the embedding matrix are the local frames
multiplied by smooth cutoffs supported in their charts.
-/
open OMA.S_mo_245543
open Set Filter Topology
open scoped ContDiff Matrix
noncomputable section
namespace BundleProjection
variable {n r d : ℕ} {X : Type} [TopologicalSpace X]

open scoped ComplexOrder
lemma gram (L : Matrix (Fin d) (Fin r) ℂ) (h : Function.Injective L.mulVec) :
    IsUnit (Lᴴ * L).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.PosDef.conjTranspose_mul_self L h).isUnit

lemma hermitian (L : Matrix (Fin d) (Fin r) ℂ) :
    (L * (Lᴴ * L)⁻¹ * Lᴴ).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_nonsing_inv,
    Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

lemma retract (L : Matrix (Fin d) (Fin r) ℂ) (h : Function.Injective L.mulVec) :
    L * (Lᴴ * L)⁻¹ * Lᴴ * L = L := by
  rw [Matrix.mul_assoc,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (gram L h),Matrix.mul_one]

lemma idem (L : Matrix (Fin d) (Fin r) ℂ) (h : Function.Injective L.mulVec) :
    (L * (Lᴴ * L)⁻¹ * Lᴴ) * (L * (Lᴴ * L)⁻¹ * Lᴴ) = (L * (Lᴴ * L)⁻¹ * Lᴴ) := by
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,retract L h]

lemma sameRange (L : Matrix (Fin d) (Fin r) ℂ) (h : Function.Injective L.mulVec) :
    range L.mulVec = range (L * (Lᴴ * L)⁻¹ * Lᴴ).mulVec := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,rfl⟩
    exact ⟨_,(Matrix.mulVec_mulVec x _ L).trans (by rw [retract L h])⟩
  · rintro _ ⟨x,rfl⟩
    rw [Matrix.mul_assoc,← Matrix.mulVec_mulVec]
    exact Set.mem_range_self _

lemma invariant (L M : Matrix (Fin d) (Fin r) ℂ)
    (h : Function.Injective L.mulVec) (k : Function.Injective M.mulVec)
    {U V : Mat r} (hu : L * U = M) (hv : M * V = L) :
    L * (Lᴴ * L)⁻¹ * Lᴴ = M * (Mᴴ * M)⁻¹ * Mᴴ := by
  let P := L * (Lᴴ * L)⁻¹ * Lᴴ
  let Q := M * (Mᴴ * M)⁻¹ * Mᴴ
  have h₁ : P * M = M := by rw [← hu,← Matrix.mul_assoc,show P * L = L from retract L h]
  have h₂ : Q * L = L := by rw [← hv,← Matrix.mul_assoc,show Q * M = M from retract M k]
  have h₃ : P * Q = Q := by
    change P * (M * _ * Mᴴ) = _
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,h₁]
  have h₄ : Q * P = P := by
    change Q * (L * _ * Lᴴ) = _
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,h₂]
  have he := congrArg Matrix.conjTranspose h₄
  rw [Matrix.conjTranspose_mul,show Pᴴ = P from hermitian L,show Qᴴ = Q from hermitian M,h₃] at he
  exact he.symm

variable {s : Set (E n)} {k : ℕ}

lemma mulSmooth {L : E n → Matrix (Fin d) (Fin r) ℂ}
    {B : E n → Matrix (Fin r) (Fin k) ℂ}
    (hL : ∀ i j, ContDiffOn ℝ ∞ (fun z => L z i j) s)
    (hB : ∀ i j, ContDiffOn ℝ ∞ (fun z => B z i j) s)
    (i : Fin d) (j : Fin k) : ContDiffOn ℝ ∞ (fun z => (L z * B z) i j) s := by
  simp only [Matrix.mul_apply]
  exact ContDiffOn.sum fun a _ => (hL i a).mul (hB a j)

lemma detSmooth {B : E n → Mat r}
    (hB : ∀ i j, ContDiffOn ℝ ∞ (fun z => B z i j) s) :
    ContDiffOn ℝ ∞ (fun z => (B z).det) s := by
  simp only [Matrix.det_apply]
  apply ContDiffOn.sum
  intro σ _
  apply ContDiffOn.const_smul
  exact contDiffOn_prod (fun i _ => hB (σ i) i)

lemma invSmooth {B : E n → Mat r}
    (hB : ∀ i j, ContDiffOn ℝ ∞ (fun z => B z i j) s)
    (hn : ∀ z ∈ s, IsUnit (B z).det) (i j : Fin r) :
    ContDiffOn ℝ ∞ (fun z => (B z)⁻¹ i j) s := by
  simp only [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul,
    Matrix.adjugate_apply]
  apply ((detSmooth hB).inv (fun z hz => (hn z hz).ne_zero)).mul
  apply detSmooth (B := fun z => (B z).updateRow j (Pi.single i 1))
  intro a b
  by_cases h : a = j
  · subst a
    simp only [Matrix.updateRow_self]
    exact contDiffOn_const
  simp only [Matrix.updateRow_ne h]
  exact hB a b

lemma smooth {L : E n → Matrix (Fin d) (Fin r) ℂ}
    (hL : ∀ i j, ContDiffOn ℝ ∞ (fun z => L z i j) s)
    (hn : ∀ z ∈ s, Function.Injective (L z).mulVec) (i j : Fin d) :
    ContDiffOn ℝ ∞ (fun z => (L z * ((L z)ᴴ * L z)⁻¹ * (L z)ᴴ) i j) s := by
  have hT : ∀ i j, ContDiffOn ℝ ∞ (fun z => (L z)ᴴ i j) s := by
    intro a b
    exact (starL' ℝ : ℂ ≃L[ℝ] ℂ).contDiff.comp_contDiffOn (hL b a)
  have hinv := invSmooth (B := fun z => (L z)ᴴ * L z)
    (mulSmooth hT hL) (fun z hz => gram _ (hn z hz))
  exact mulSmooth (L := fun z => L z * ((L z)ᴴ * L z)⁻¹)
    (B := fun z => (L z)ᴴ) (mulSmooth hL hinv) hT i j

variable {A : Atlas n X} {G : Frames r X}

lemma cutoff [T2Space X] (ha : ComplexAtlas A) (hg : BundleData A G) (i : X) :
    ∃ b : X → ℂ, Continuous b ∧ b i = 1 ∧ (∀ x, b x ≠ 0 → x ∈ (A i).source) ∧
      ∀ (j : X) (a c : Fin r), ContDiffOn ℝ ∞
        (fun z => b ((A j).symm z) * G j i ((A j).symm z) a c) (A j).target := by
  classical
  obtain ⟨f,hf,hc,hd,_,h1⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    ((A i).open_target.mem_nhds ((A i).map_source (ha.1 i)))
  let K := (A i).symm '' tsupport f
  have hK : IsClosed K := (IsCompact.image_of_continuousOn hc
    ((A i).continuousOn_symm.mono hf)).isClosed
  have hk : K ⊆ (A i).source := by
    rintro _ ⟨z,hz,rfl⟩
    exact (A i).map_target (hf hz)
  let b := fun x => if x ∈ (A i).source then (f (A i x) : ℂ) else 0
  have hb (x : X) (hx : b x ≠ 0) : x ∈ K := by
    by_cases h : x ∈ (A i).source
    · refine ⟨A i x,subset_tsupport f ?_,(A i).left_inv h⟩
      show f (A i x) ≠ 0
      intro he
      exact hx (by simp [b,h,he])
    exact False.elim (hx (if_neg h))
  refine ⟨b,?_,by simp [b,ha.1 i,h1],fun x hx => hk (hb x hx),?_⟩
  · rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ K
    · have h := Complex.continuous_ofReal.comp (hd.continuous)
      apply (h.continuousAt.comp ((A i).continuousAt (hk hx))).congr
      filter_upwards [(A i).open_source.mem_nhds (hk hx)] with y hy
      exact (if_pos hy).symm
    apply (continuousAt_const (y := (0:ℂ))).congr
    filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
    exact (not_ne_iff.mp (mt (hb y) hy)).symm
  intro j a c z hz
  apply ContDiffAt.contDiffWithinAt
  have ht := (A j).continuousAt_symm hz
  by_cases hx : (A j).symm z ∈ K
  · have h₁ := ht.eventually ((A i).open_source.eventually_mem (hk hx))
    have h₂ := (A j).open_target.eventually_mem hz
    have he : ContDiffAt ℝ ∞ (fun w => A i ((A j).symm w)) z := by
      apply HolomorphicSmooth.vector
      filter_upwards [h₁,h₂] with w hw hw'
      simpa only [(A j).right_inv hw'] using ha.2 j i _ ((A j).map_target hw') hw
    have hm : ContDiffAt ℝ ∞ (fun w => G j i ((A j).symm w) a c) z := by
      apply HolomorphicSmooth.scalar
      filter_upwards [h₁,h₂] with w hw hw'
      simpa only [(A j).right_inv hw'] using hg.2.2 j i _ ((A j).map_target hw') hw a c
    apply (((Complex.ofRealCLM.contDiff.comp hd).contDiffAt.comp z he).mul hm).congr_of_eventuallyEq
    filter_upwards [h₁] with w hw
    simp only [b,if_pos hw,Function.comp_apply,Complex.ofRealCLM_apply]
  apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
  filter_upwards [ht.eventually (hK.isOpen_compl.eventually_mem hx)] with w hw
  rw [not_ne_iff.mp (mt (hb _) hw),zero_mul]

variable {A : Atlas n X} {G : Frames r X}

theorem exists_projection [T2Space X] [CompactSpace X]
    (ha : ComplexAtlas A) (hg : BundleData A G) : ∃ d, ∃ P : X → Mat d, Projection A G P := by
  classical
  choose b hc h1 hb hs using cutoff ha hg
  let U := fun i => {x | b i x ≠ 0}
  have ho (i : X) : IsOpen (U i) := isOpen_ne_fun (hc i) continuous_const
  have hcov : (univ : Set X) ⊆ ⋃ i, U i := fun x _ =>
    mem_iUnion.mpr ⟨x,show b x x ≠ 0 by rw [h1];exact one_ne_zero⟩
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover U ho hcov
  let D := Fintype.card (t × Fin r)
  let e : Fin D ≃ (t × Fin r) := (Fintype.equivFin _).symm
  let L := fun (j : X) (z : E n) => Matrix.of fun (a : Fin D) (c : Fin r) =>
    b (e a).1 ((A j).symm z) * G j (e a).1 ((A j).symm z) (e a).2 c
  have hL (j : X) (a : Fin D) (c : Fin r) :
      ContDiffOn ℝ ∞ (fun z => L j z a c) (A j).target := hs _ j _ c
  have htr (i j x : X) (hi : x ∈ (A i).source) (hj : x ∈ (A j).source) :
      L j (A j x) * G i j x = L i (A i x) := by
    ext a c
    simp only [Matrix.mul_apply,L,Matrix.of_apply,(A i).left_inv hi,(A j).left_inv hj,
      mul_assoc,← Finset.mul_sum]
    by_cases hn : b (e a).1 x = 0
    · rw [hn,zero_mul,zero_mul]
    rw [← Matrix.mul_apply, hg.2.1 i j _ x hi hj (hb _ x hn)]
  have hinj (i x : X) (hi : x ∈ (A i).source) :
      Function.Injective (L i (A i x)).mulVec := by
    obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp (ht (mem_univ x))
    have hn : b j x ≠ 0 := hx
    have hj' := hb j x hn
    have ha' : Function.Injective (L j (A j x)).mulVec := by
      intro u v h
      funext a
      have he := congrFun h (e.symm (⟨j,hj⟩,a))
      simp only [Matrix.mulVec,dotProduct,L,Matrix.of_apply,e.apply_symm_apply,
        (A j).left_inv hj',mul_assoc,← Finset.mul_sum] at he
      have he' : (G j j x).mulVec u a = (G j j x).mulVec v a := mul_left_cancel₀ hn he
      rwa [hg.1 j x hj',Matrix.one_mulVec, Matrix.one_mulVec] at he'
    intro u v h
    have he : (G i j x).mulVec u = (G i j x).mulVec v := by
      apply ha'
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,htr i j x hi hj',h]
    have he' := congrArg (G j i x).mulVec he
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,hg.2.1 i j i x hi hj' hi,
      hg.1 i x hi,Matrix.one_mulVec,Matrix.one_mulVec] at he'
  let Q := fun i z => L i z * ((L i z)ᴴ * L i z)⁻¹ * (L i z)ᴴ
  let P := fun x => Q x (A x x)
  refine ⟨D,P,L,hL,?_,htr,fun x =>
    ⟨hermitian _,idem _ (hinj x x (ha.1 x)),hinj x x (ha.1 x),sameRange _ (hinj x x (ha.1 x))⟩⟩
  intro i a c
  have hn (z : E n) (hz : z ∈ (A i).target) : Function.Injective (L i z).mulVec := by
    simpa only [(A i).right_inv hz] using hinj i _ ((A i).map_target hz)
  apply (smooth (L := L i) (hL i) hn a c).congr
  intro z hz
  let x := (A i).symm z
  have hi : x ∈ (A i).source := (A i).map_target hz
  have he : Q x (A x x) = Q i (A i x) := invariant _ _ (hinj x x (ha.1 x)) (hinj i x hi)
    (htr i x x hi (ha.1 x)) (htr x i x (ha.1 x) hi)
  rw [show A i x = z from (A i).right_inv hz] at he
  exact congrArg (fun B => B a c) he

end BundleProjection
end
