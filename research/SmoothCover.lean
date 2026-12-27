import OMAStatements.S_mo_244299
/-!
# Standard smooth charts covering valuations over three

For the precise integral generic fibre assumption of MO 244299,
flatness makes the generic fibre schematically dense. Its inclusion
is open since inverting three gives the fraction field. Properness
then puts the closed point of each valuation over three on the special
fibre. Quasicompactness gives finitely many standard smooth charts.
-/
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
noncomputable section
namespace SmoothCover
open OMA.S_mo_244299

lemma fixFraction (A : Type) [CommRing A] [Algebra ℤ A] (S : Submonoid ℤ)
    [IsLocalization S A] :
    ∀ f : Algebra A (FractionRing A), letI := f; IsFractionRing A (FractionRing A) := by
  let a := (inferInstance : Algebra A (FractionRing A))
  have hf : IsFractionRing A (FractionRing A) := inferInstance
  intro f
  have h : f = a := by
    apply Algebra.algebra_ext
    apply DFunLike.congr_fun
    exact IsLocalization.ringHom_ext S (by ext n;simp)
  subst f
  exact hf

lemma fraction : IsFractionRing Z3 (FractionRing Z3) := fixFraction Z3 P3.primeCompl _

lemma z3char : CharZero Z3 := by
  have hi := IsLocalization.injective Z3 P3.primeCompl_le_nonZeroDivisors
  exact ⟨fun a b hab => Nat.cast_injective (R := ℤ) (hi (by simpa only [map_natCast] using hab))⟩

lemma maximal : IsLocalRing.maximalIdeal Z3 = Ideal.span {(3:Z3)} := by
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P3]
  change Ideal.map (algebraMap ℤ Z3) (Ideal.span {(3:ℤ)}) = _
  rw [Ideal.map_span,Set.image_singleton,map_ofNat]

lemma dvr : IsDiscreteValuationRing Z3 := by
  have hn : P3 ≠ ⊥ := by rw [P3,Ne,Ideal.span_singleton_eq_bot];norm_num
  exact ((IsDiscreteValuationRing.TFAE Z3 (IsLocalization.AtPrime.not_isField ℤ hn Z3)).out
    4 0).mp (by rw [maximal];infer_instance)

lemma prime : Prime (3:Z3) := by
  have := dvr
  exact (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr maximal |>.prime

lemma openImmersion : IsOpenImmersion OMA.S_mo_244299.genericPoint := by
  have := dvr
  have hl : IsLocalization.Away (3:Z3) (FractionRing Z3) := by
    apply (IsLocalization.iff_of_le_of_exists_dvd (Submonoid.powers (3:Z3))
      (nonZeroDivisors Z3) ?_ ?_).mpr
    · exact fraction
    · rintro _ ⟨n,rfl⟩
      exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero _ prime.ne_zero)
    · intro a ha
      obtain ⟨n,hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible
        (mem_nonZeroDivisors_iff_ne_zero.mp ha) prime.irreducible
      exact ⟨_,⟨n,rfl⟩,hn.dvd⟩
  exact IsOpenImmersion.of_isLocalization 3

lemma integralModel {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of Z3))
    [Smooth π] [AlgebraicGeometry.IsIntegral (pullback π OMA.S_mo_244299.genericPoint)] :
    AlgebraicGeometry.IsIntegral X := by
  let g := OMA.S_mo_244299.genericPoint
  have := fraction
  have hg : IsDominant g := by
    rw [isDominant_iff]
    exact (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical (algebraMap Z3 (FractionRing Z3))).mpr
      (((RingHom.injective_iff_ker_eq_bot _).mp (IsFractionRing.injective Z3 (FractionRing Z3))).le.trans bot_le)
  have : IsSchemeTheoreticallyDominant g := .of_isDominant _
  let f := pullback.fst π g
  have : AlgebraicGeometry.IsReduced X := IsSchemeTheoreticallyDominant.isReduced f
  have : IrreducibleSpace X := by
    have hd : DenseRange f := IsDominant.denseRange
    have he := ((IrreducibleSpace.isIrreducible_univ _).image f f.continuous.continuousOn).closure
    rw [Set.image_univ,hd.closure_range] at he
    exact (irreducibleSpace_def _).mpr he
  exact isIntegral_of_irreducibleSpace_of_isReduced X

lemma restrictField {X Y : Scheme.{0}} (f : Y ⟶ X) [IsOpenImmersion f]
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y] :
    Nonempty (X.functionField ≃+* Y.functionField) := by
  let e : X.functionField ≅ Y.functionField :=
    eqToIso (congrArg X.presheaf.stalk (genericPoint_eq_of_isOpenImmersion f).symm) ≪≫
      asIso (f.stalkMap (_root_.genericPoint Y))
  exact ⟨e.commRingCatIsoToRingEquiv⟩

open IsLocalRing

lemma trait {K : Type} [Field K] (V : ValuationSubring K) (hV : (3:K)⁻¹ ∉ V) :
    ∃ l : Z3 →+* V, Spec.map (CommRingCat.ofHom l) (closedPoint V) = closedPoint Z3 := by
  have hm : (3:V) ∈ maximalIdeal V := V.coe_mem_nonunits_iff.mp
    (V.mem_nonunits_iff_or.mpr (.inr hV))
  have : CharP (ResidueField V) 3 :=
    (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 3)).mpr (by
      simpa only [map_ofNat,Nat.cast_ofNat] using (residue_eq_zero_iff _).mpr hm)
  have h (a : P3.primeCompl) : IsUnit (Int.castRingHom V a) := by
    by_contra hn
    have he := (residue_eq_zero_iff _).mpr
      (show Int.castRingHom V a ∈ maximalIdeal V from hn)
    rw [Int.coe_castRingHom,map_intCast,CharP.intCast_eq_zero_iff _ 3] at he
    exact a.property (Ideal.mem_span_singleton.mpr (by exact_mod_cast he))
  let l : Z3 →+* V := IsLocalization.lift h
  refine ⟨l,?_⟩
  apply PrimeSpectrum.ext
  change (maximalIdeal V).comap l = maximalIdeal Z3
  symm
  apply (maximalIdeal.isMaximal Z3).eq_of_le Ideal.IsPrime.ne_top'
  rw [maximal,Ideal.span_singleton_le_iff_mem,Ideal.mem_comap,map_ofNat]
  exact hm

lemma center {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Spec (CommRingCat.of Z3)) [IsProper π]
    (V : ValuationSubring X.functionField) (hV : (3:X.functionField)⁻¹ ∉ V) :
    ∃ l : Spec (CommRingCat.of V) ⟶ X, π (l (closedPoint V)) = closedPoint Z3 ∧
      Spec.map (CommRingCat.ofHom V.subtype) ≫ l = X.fromSpecStalk (_root_.genericPoint X) := by
  obtain ⟨f,hf⟩ := trait V hV
  let i := X.fromSpecStalk (_root_.genericPoint X)
  let j := Spec.map (CommRingCat.ofHom f)
  have he : i ≫ π = Spec.map (CommRingCat.ofHom V.subtype) ≫ j := by
    rw [← Spec.map_preimage (i ≫ π),show j = _ from rfl,← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    exact IsLocalization.ringHom_ext P3.primeCompl (by ext n;simp)
  have h : IsProper π := inferInstance
  rw [IsProper.eq_valuativeCriterion] at h
  have vc : ValuativeCriterion.Existence π := h.1.1.1.existence
  let sq : CommSq i (Spec.map (CommRingCat.ofHom V.subtype)) π j := ⟨he⟩
  have : sq.HasLift := vc {
    R := V
    K := X.functionField
    i₁ := i
    i₂ := j
    commSq := sq }
  refine ⟨sq.lift,?_,sq.fac_left⟩
  exact (congrArg (fun g => (g : Spec (CommRingCat.of V) ⟶ Spec (CommRingCat.of Z3))
    (closedPoint V)) sq.fac_right).trans hf


lemma containsChart {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (V : ValuationSubring X.functionField) (l : Spec (CommRingCat.of V) ⟶ X)
    (he : Spec.map (CommRingCat.ofHom V.subtype) ≫ l = X.fromSpecStalk (_root_.genericPoint X))
    (U : X.Opens) [Nonempty U] (ha : IsAffineOpen U) (hl : l (closedPoint V) ∈ U) :
    (X.germToFunctionField U).hom.range ≤ V.toSubring := by
  have hs : Set.range l ⊆ Set.range ha.fromSpec := by
    rw [ha.range_fromSpec]
    rintro _ ⟨x,rfl⟩
    exact ((specializes_closedPoint x).map l.continuous).mem_open U.2 hl
  let r := IsOpenImmersion.lift ha.fromSpec l hs
  let m : CommRingCat.of V ⟶ X.functionField := CommRingCat.ofHom V.subtype
  have eq : Spec.preimage r ≫ m = X.germToFunctionField U := by
    apply Spec.map_injective
    rw [Spec.map_comp,Spec.map_preimage]
    apply (cancel_mono ha.fromSpec).mp
    rw [Category.assoc,show r ≫ ha.fromSpec = l from IsOpenImmersion.lift_fac _ _ _]
    have hgu : _root_.genericPoint X ∈ U := ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr
      (by simpa using (inferInstance : Nonempty U))
    exact he.trans (ha.fromSpecStalk_eq_fromSpecStalk hgu).symm
  rintro _ ⟨a,rfl⟩
  exact (show (Spec.preimage r ≫ m).hom a = (X.germToFunctionField U).hom a from
    congrArg (fun g => CommRingCat.Hom.hom g a) eq) ▸ ((Spec.preimage r).hom a).property

open IsLocalRing

lemma imageFraction (A K : Type) [CommRing A] [Field K] [Algebra A K] [IsFractionRing A K] :
    IsFractionRing (algebraMap A K).range K := by
  apply IsFractionRing.of_field
  intro x
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective A x
  exact ⟨(algebraMap A K).rangeRestrict a,(algebraMap A K).rangeRestrict b,rfl⟩

lemma chart {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Spec (CommRingCat.of Z3)) [Smooth π]
    (x : X) (hx : π x = closedPoint Z3) :
    ∃ (U : X.Opens) (_ : x ∈ U) (A : Subring X.functionField), IsFractionRing A X.functionField ∧
      (∃ f : Z3 →+* A, f.IsStandardSmooth) ∧
      ∀ (V : ValuationSubring X.functionField) (l : Spec (CommRingCat.of V) ⟶ X),
        Spec.map (CommRingCat.ofHom V.subtype) ≫ l = X.fromSpecStalk (_root_.genericPoint X) →
        l (closedPoint V) ∈ U → A ≤ V.toSubring := by
  obtain ⟨W,_,U,hU,hxU,e,hs⟩ := Smooth.exists_isStandardSmooth π x
  have hw : W = ⊤ := (closedPoint_mem_iff _).mp (hx ▸ (show π x ∈ W from e hxU))
  subst W
  have : Nonempty U := ⟨x,hxU⟩
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  let i := (X.germToFunctionField U).hom
  let a := RingEquiv.ofBijective i.rangeRestrict
    ⟨fun _ _ h => X.germToFunctionField_injective U (congrArg i.range.subtype h),
     i.rangeRestrict_surjective⟩
  let b := (Scheme.ΓSpecIso (CommRingCat.of Z3)).symm.commRingCatIsoToRingEquiv
  refine ⟨U,hxU,i.range,imageFraction Γ(X,U) X.functionField,?_,
    fun V l he hl => containsChart V l he U hU hl⟩
  exact ⟨_,RingHom.isStandardSmooth_respectsIso.1 _ a
    (RingHom.isStandardSmooth_respectsIso.2 _ b hs)⟩

theorem cover {X : Scheme.{0}} [AlgebraicGeometry.IsIntegral X]
    (π : X ⟶ Spec (CommRingCat.of Z3)) [Smooth π] [IsProper π] :
    ∃ (ι : Type) (_ : Finite ι) (A : ι → Subring X.functionField),
      (∀ i, IsFractionRing (A i) X.functionField ∧ ∃ f : Z3 →+* A i, f.IsStandardSmooth) ∧
      ∀ V : ValuationSubring X.functionField, (3:X.functionField)⁻¹ ∉ V →
        ∃ i, A i ≤ V.toSubring := by
  classical
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace π
  let T : Set X := π ⁻¹' {closedPoint Z3}
  have hT : IsCompact T := IsClosed.isCompact (IsClosed.preimage π.continuous
    ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr (maximalIdeal.isMaximal Z3)))
  choose U hu A hf hs hv using fun x : T => chart π x x.property
  obtain ⟨s,he⟩ := hT.elim_finite_subcover (fun x => (U x : Set X)) (fun x => (U x).2)
    (fun x hx => Set.mem_iUnion.mpr ⟨⟨x,hx⟩,hu _⟩)
  refine ⟨s,inferInstance,fun i => A i.val,fun i => ⟨hf _,hs _⟩,fun V hV => ?_⟩
  obtain ⟨l,hl,he'⟩ := center π V hV
  obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp (he (show l (closedPoint V) ∈ T from hl))
  exact ⟨⟨i,hi⟩,hv i V l he' hx⟩
end SmoothCover
end
