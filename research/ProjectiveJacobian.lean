import OMAStatements.S_mo_179573

/-!
# A Jacobian obstruction for a compact zero set in two complex dimensions

Credit: @PythonProgrammer77, Codex (GPT-6), for MathOverflow 179573.

A twice continuously differentiable map between real vector spaces of the same
positive dimension which is constant off a compact set has zero integral of
its determinant. Integrate one determinant column by parts. For each other
column the resulting terms cancel under the transposition of the derivative
directions by symmetry of the second derivative. Passing to coordinatewise
primitives gives a weighted formula. On complex two-space, if the constant
at infinity is nonzero and the map is holomorphic near its zeros, localize
to a small box around zero in the target. The determinant there is a squared
norm. The weighted integral rules out any zero with nonsingular derivative.
-/

namespace ProjectiveJacobian
open OMA.S_mo_179573 Set MeasureTheory Filter Topology
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma d_smooth (f : E → ℝ) (h : ContDiff ℝ 2 f) (v : E) :
    ContDiff ℝ 1 (fun x => fderiv ℝ f x v) :=
  (h.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

lemma d_symm (f : E → ℝ) (h : ContDiff ℝ 2 f) (x v w : E) :
    fderiv ℝ (fun y => fderiv ℝ f y v) x w =
    fderiv ℝ (fun y => fderiv ℝ f y w) x v := by
  have hh := (h.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  rw [fderiv_clm_apply hh (differentiableAt_const v),
    fderiv_clm_apply hh (differentiableAt_const w)]
  simpa using (h.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) |>.eq w v

lemma d_support (f : E → ℝ) (h : HasCompactSupport f) (v : E) :
    HasCompactSupport (fun x => fderiv ℝ f x v) := by
  apply HasCompactSupport.of_support_subset_isCompact (h.fderiv ℝ)
  intro x hx
  apply subset_tsupport
  intro he
  exact hx (by change fderiv ℝ f x v = 0;rw [he];rfl)

lemma swap_cancel {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : Equiv.Perm ι → ℝ) (i j : ι) (h : i ≠ j)
    (hs : ∀ σ, f (σ * Equiv.swap i j) = f σ) :
    ∑ σ : Equiv.Perm ι, (↑(↑σ.sign : ℤ) : ℝ) * f σ = 0 := by
  let g := fun σ : Equiv.Perm ι => (↑(↑σ.sign : ℤ) : ℝ) * f σ
  have ht (σ : Equiv.Perm ι) : g (σ * Equiv.swap i j) = -g σ := by
    simp [g,map_mul,Equiv.Perm.sign_swap h,hs]
  have he := Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)) g
  change (∑ σ, g (σ * Equiv.swap i j)) = _ at he
  simp only [ht,Finset.sum_neg_distrib] at he
  change (∑ σ, g σ) = 0
  exact eq_zero_of_neg_eq he

lemma cancel {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : ι → E → ℝ) (hf : ∀ i, ContDiff ℝ 2 (f i)) (v : ι → E) (i : ι) (x : E) :
    ∑ σ : Equiv.Perm ι, (↑(↑σ.sign : ℤ) : ℝ) *
      (fderiv ℝ (fun y => ∏ j ∈ Finset.univ.erase i, fderiv ℝ (f j) y (v (σ j)))
        x (v (σ i))) = 0 := by
  let s := Finset.univ.erase i
  let d := fun (σ : Equiv.Perm ι) j (y : E) => fderiv ℝ (f j) y (v (σ j))
  have hd (σ : Equiv.Perm ι) (j : ι) (_ : j ∈ s) : DifferentiableAt ℝ (d σ j) x :=
    (d_smooth _ (hf j) _).differentiable one_ne_zero _
  have he (σ : Equiv.Perm ι) :
      fderiv ℝ (fun y => ∏ j ∈ s, d σ j y) x (v (σ i)) =
      ∑ j ∈ s, (∏ k ∈ s.erase j, d σ k x) * fderiv ℝ (d σ j) x (v (σ i)) := by
    rw [fderiv_finsetProd (hd σ)]
    simp only [sum_apply,smul_apply,smul_eq_mul]
  change (∑ σ : Equiv.Perm ι, (↑(↑σ.sign : ℤ) : ℝ) * fderiv ℝ
    (fun y => ∏ j ∈ s, d σ j y) x (v (σ i))) = 0
  simp only [he,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j hj
  have hji := (Finset.mem_erase.mp hj).1
  apply swap_cancel _ i j hji.symm
  intro σ
  have hh : (∏ k ∈ s.erase j, d (σ * Equiv.swap i j) k x) =
      ∏ k ∈ s.erase j, d σ k x := by
    apply Finset.prod_congr rfl
    intro k hk
    obtain ⟨h₁,h₂⟩ := Finset.mem_erase.mp hk
    simp only [d,Equiv.Perm.mul_apply,Equiv.swap_apply_of_ne_of_ne
      (Finset.mem_erase.mp h₂).1 h₁]
  rw [hh]
  simp only [d,Equiv.Perm.mul_apply,Equiv.swap_apply_left,Equiv.swap_apply_right]
  rw [d_symm _ (hf j)]

lemma parts [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (f g : E → ℝ)
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) (hg : ContDiff ℝ 1 g) (v : E) :
    Integrable (fun x => fderiv ℝ f x v * g x) μ ∧
    Integrable (fun x => f x * fderiv ℝ g x v) μ ∧
    (∫ x, f x * fderiv ℝ g x v ∂μ) = -∫ x, fderiv ℝ f x v * g x ∂μ := by
  have hd : Continuous (fun x => fderiv ℝ g x v) :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h₁ : Integrable (fun x => fderiv ℝ f x v * g x) μ :=
    ((d_smooth f hf v).continuous.mul hg.continuous).integrable_of_hasCompactSupport
      (d_support f hc v).mul_right
  have h₂ : Integrable (fun x => f x * fderiv ℝ g x v) μ :=
    (hf.continuous.mul hd).integrable_of_hasCompactSupport hc.mul_right
  have h₃ : Integrable (fun x => f x * g x) μ :=
    (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_right
  exact ⟨h₁,h₂,integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    h₁ h₂ h₃ (fun x _ => hf.differentiable (by norm_num) x)
      (fun x _ => hg.differentiable one_ne_zero x)⟩

theorem compact_integral [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : ι → E → ℝ) (hf : ∀ i, ContDiff ℝ 2 (f i)) (v : ι → E) (i : ι)
    (hc : HasCompactSupport (f i)) :
    (∫ x, (Matrix.of fun a b => fderiv ℝ (f b) x (v a)).det ∂μ) = 0 := by
  let s := Finset.univ.erase i
  let g := fun (σ : Equiv.Perm ι) (x : E) => ∏ j ∈ s, fderiv ℝ (f j) x (v (σ j))
  have hg (σ : Equiv.Perm ι) : ContDiff ℝ 1 (g σ) := by
    have hd (j : ι) := d_smooth _ (hf j) (v (σ j))
    unfold g
    fun_prop
  let a := fun (σ : Equiv.Perm ι) => (↑(↑σ.sign : ℤ) : ℝ)
  let F := fun (σ : Equiv.Perm ι) x => a σ * (fderiv ℝ (f i) x (v (σ i)) * g σ x)
  let G := fun (σ : Equiv.Perm ι) x => a σ * (f i x * fderiv ℝ (g σ) x (v (σ i)))
  have h (σ : Equiv.Perm ι) := parts μ _ _ (hf i) hc (hg σ) (v (σ i))
  have hF (σ : Equiv.Perm ι) (_ : σ ∈ Finset.univ) : Integrable (F σ) μ :=
    (h σ).1.const_mul _
  have hG (σ : Equiv.Perm ι) (_ : σ ∈ Finset.univ) : Integrable (G σ) μ :=
    (h σ).2.1.const_mul _
  have he (x : E) : (Matrix.of fun a b => fderiv ℝ (f b) x (v a)).det = ∑ σ, F σ x := by
    rw [Matrix.det_apply']
    apply Finset.sum_congr rfl
    intro σ _
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    rfl
  have h₀ (x : E) : ∑ σ, G σ x = 0 := by
    have hh := congrArg (fun r : ℝ => f i x * r) (cancel f hf v i x)
    simp only [Finset.mul_sum,mul_zero] at hh
    simpa only [G,a,g,s,mul_left_comm] using hh
  have h₁ (σ : Equiv.Perm ι) : (∫ x, F σ x ∂μ) = -∫ x, G σ x ∂μ := by
    unfold F G
    rw [integral_const_mul,integral_const_mul,(h σ).2.2,mul_neg,neg_neg]
  simp only [he]
  rw [integral_finsetSum _ hF]
  simp only [h₁,Finset.sum_neg_distrib,← integral_finsetSum _ hG,h₀,integral_zero,neg_zero]

lemma primitive (r : ℝ) (hr : 0 < r) :
    ∃ (F b : ℝ → ℝ), ContDiff ℝ 2 F ∧ (∀ x, HasDerivAt F (b x) x) ∧
      b 0 = 1 ∧ (∀ x, 0 ≤ b x) ∧ ∀ x, b x ≠ 0 → ‖x‖ < r := by
  let b : ContDiffBump (0 : ℝ) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let F := fun u => ∫ x in (0 : ℝ)..u, b x
  have hd (x : ℝ) : HasDerivAt F (b x) x :=
    intervalIntegral.integral_hasDerivAt_right (b.continuous.intervalIntegrable _ _)
      b.continuous.stronglyMeasurable.stronglyMeasurableAtFilter b.continuous.continuousAt
  refine ⟨F,b,?_,hd,?_,fun _ => b.nonneg,?_⟩
  · rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num,contDiff_succ_iff_deriv]
    refine ⟨fun x => (hd x).differentiableAt,by simp,?_⟩
    rw [show deriv F = ⇑b from funext fun x => (hd x).deriv]
    exact b.contDiff (n := 1)
  · exact b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  intro x hx
  by_contra! h
  exact hx (b.zero_of_le_dist (by rw [dist_zero_right];exact h))

lemma det_cont [FiniteDimensional ℝ E] {f : E → E} (hf : ContDiff ℝ 2 f) :
    Continuous (fun x => (fderiv ℝ f x).det) := by
  let b := Module.finBasis ℝ E
  have h (x : E) : (fderiv ℝ f x).det =
      (LinearMap.toMatrix b b (fderiv ℝ f x).toLinearMap).det :=
    (LinearMap.det_toMatrix b _).symm
  simp only [h]
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  simp only [LinearMap.toMatrix_apply]
  change Continuous (fun x => b.coord i (fderiv ℝ f x (b j)))
  exact (b.coord i).continuous_of_finiteDimensional.comp
    ((hf.continuous_fderiv (by norm_num)).clm_apply (continuous_const (y := b j)))

lemma weighted [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {ι : Type} [Fintype ι] [DecidableEq ι]
    (B : Module.Basis ι ℝ E) (i : ι) (f : E → E) (hf : ContDiff ℝ 2 f)
    (c : E) (hfc : ∀ᶠ x in cocompact E, f x = c)
    (F b : ℝ → ℝ) (hF : ContDiff ℝ 2 F) (h : ∀ x, HasDerivAt F (b x) x) :
    (∫ x, (∏ j, b (B.coord j (f x))) * (fderiv ℝ f x).det ∂μ) = 0 := by
  let L := fun j => (B.coord j).toContinuousLinearMap
  let g := fun j x => F (L j (f x)) - F (L j c)
  have hg (j : ι) : ContDiff ℝ 2 (g j) :=
    (hF.comp ((L j).contDiff.comp hf)).sub contDiff_const
  have hc : HasCompactSupport (g i) := by
    rw [hasCompactSupport_iff_eventuallyEq,coclosedCompact_eq_cocompact]
    filter_upwards [hfc] with x hx
    simp only [g,hx,sub_self,Pi.zero_apply]
  have hd (x : E) (j k : ι) : fderiv ℝ (g j) x (B k) =
      b (B.coord j (f x)) * (LinearMap.toMatrix B B (fderiv ℝ f x).toLinearMap) j k := by
    have h₁ := (L j).hasFDerivAt.comp x ((hf.differentiable (by norm_num) x).hasFDerivAt)
    have h₂ := (h (L j (f x))).comp_hasFDerivAt (f := L j ∘ f) x h₁
    have h₃ := (h₂.sub_const (F (L j c))).fderiv
    unfold g
    change fderiv ℝ (fun x => (F ∘ L j ∘ f) x - F (L j c)) x (B k) = _
    rw [h₃,LinearMap.toMatrix_apply]
    rfl
  have e (x : E) : (Matrix.of fun a j => fderiv ℝ (g j) x (B a)).det =
      (∏ j, b (B.coord j (f x))) * (fderiv ℝ f x).det := by
    let M := LinearMap.toMatrix B B (fderiv ℝ f x).toLinearMap
    simp only [hd]
    change (Matrix.of fun a j => b (B.coord j (f x)) * M.transpose a j).det = _
    rw [Matrix.det_mul_row,Matrix.det_transpose]
    exact congrArg (fun r => _ * r) (LinearMap.det_toMatrix B (fderiv ℝ f x).toLinearMap)
  simpa only [e] using compact_integral μ g hg B i hc

lemma near [FiniteDimensional ℝ E] (f : E → E) (hf : Continuous f)
    (c : E) (hc : c ≠ 0) (hfc : ∀ᶠ x in cocompact E, f x = c)
    {p : E → Prop} (h : ∀ x, f x = 0 → ∀ᶠ y in 𝓝 x, p y) :
    ∃ s : Set E, IsCompact s ∧ ∀ᶠ z in 𝓝 (0 : E), ∀ x, f x = z → x ∈ s ∧ p x := by
  obtain ⟨s,hs,he⟩ := mem_cocompact.mp hfc
  let t := interior {x | p x}
  have ho : IsOpen t := isOpen_interior
  have hn : (0 : E) ∉ f '' (s \ t) := by
    rintro ⟨x,hx,hx'⟩
    exact hx.2 (mem_interior_iff_mem_nhds.mpr (h x hx'))
  refine ⟨s,hs,?_⟩
  filter_upwards [((hs.diff ho).image hf).isClosed.isOpen_compl.mem_nhds hn,
    isOpen_compl_singleton.mem_nhds (show (0 : E) ∈ ({c} : Set E)ᶜ from hc.symm)]
      with z hz hz'
  rintro x rfl
  have hx : x ∈ s := by
    by_contra h'
    exact hz' (he (show x ∈ sᶜ from h'))
  have ht : x ∈ t := by
    by_contra h'
    exact hz ⟨x,⟨hx,h'⟩,rfl⟩
  exact ⟨hx,interior_subset ht⟩

lemma orientation {f : Space 2 → Space 2} {x : Space 2} (h : DifferentiableAt ℂ f x) :
    (fderiv ℝ f x).det = Complex.normSq (fderiv ℂ f x).det := by
  rw [h.fderiv_restrictScalars ℝ]
  change LinearMap.det ((fderiv ℂ f x).toLinearMap.restrictScalars ℝ) = _
  rw [LinearMap.det_restrictScalars,Algebra.norm_complex_apply]

theorem smooth_obstruction (f : Space 2 → Space 2) (hf : ContDiff ℝ 2 f)
    (c : Space 2) (hc : c ≠ 0) (hfc : ∀ᶠ x in cocompact (Space 2), f x = c)
    (h : ∀ x, f x = 0 → ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ f y)
    (x : Space 2) (hx : f x = 0) (hn : (fderiv ℂ f x).det ≠ 0) : False := by
  let B := Module.finBasis ℝ (Space 2)
  let L := B.equivFun.toContinuousLinearEquiv
  obtain ⟨s,hs,hz⟩ := near f hf.continuous c hc hfc h
  have hh : Tendsto L.symm (𝓝 0) (𝓝 0) := by
    simpa using L.symm.continuous.continuousAt (x := 0) |>.tendsto
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp (hh.eventually hz)
  obtain ⟨F,b,hF,hb,hb₀,hb',hr'⟩ := primitive r hr
  let w := fun y => ∏ j, b (B.coord j (f y))
  have ho (y : Space 2) (hy : w y ≠ 0) : y ∈ s ∧ DifferentiableAt ℂ f y := by
    have ht : L (f y) ∈ Metric.ball 0 r := by
      rw [Metric.mem_ball,dist_zero_right,pi_norm_lt_iff hr]
      intro i
      exact hr' _ ((Finset.prod_ne_zero_iff.mp hy) i (Finset.mem_univ i))
    exact he ht y (L.symm_apply_apply _).symm
  let J := fun y => w y * (fderiv ℝ f y).det
  have hcon : Continuous J := by
    apply Continuous.mul _ (det_cont hf)
    have hcb : Continuous b := by
      rw [show b = deriv F from (funext fun y => (hb y).deriv).symm]
      exact hF.continuous_deriv (by norm_num)
    unfold w
    have hl (i) : Continuous (B.coord i) := (B.coord i).continuous_of_finiteDimensional
    fun_prop
  have hsup : HasCompactSupport J :=
    HasCompactSupport.of_support_subset_isCompact hs fun y hy =>
      (ho y (left_ne_zero_of_mul (show J y ≠ 0 from hy))).1
  have hpos : 0 ≤ J := by
    intro y
    change 0 ≤ w y * _
    by_cases h₁ : w y = 0
    · simp [h₁]
    rw [orientation (ho y h₁).2]
    exact mul_nonneg (Finset.prod_nonneg fun _ _ => hb' _) (Complex.normSq_nonneg _)
  have hne : J x ≠ 0 := by
    simp only [J,w,hx,map_zero,hb₀,Finset.prod_const_one,one_mul,
      orientation (h x hx).self_of_nhds,ne_eq,Complex.normSq_eq_zero]
    exact hn
  have ht : 0 < ∫ y, J y :=
    hcon.integral_pos_of_hasCompactSupport_nonneg_nonzero hsup hpos hne
  let i : Fin (Module.finrank ℝ (Space 2)) := ⟨0,Module.finrank_pos⟩
  exact ht.ne' (weighted volume B i f hf c hfc F b hF hb)

end ProjectiveJacobian
