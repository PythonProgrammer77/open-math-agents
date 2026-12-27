import OMAStatements.S_mo_245543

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
