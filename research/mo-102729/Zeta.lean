import Mathlib

/-!
# A geometric characterization of the zeta series (MathOverflow 102729)

For each r > 0, a weight vanishes on schemes with no closed point of
degree dividing r. It is additive under excision of one closed point
and normalized on spectra of fields. Exponentiating these weights gives
exactly one series assignment. The proof uses actual morphisms of schemes,
proves finiteness via affine charts, and constructs the excision bijection.
This is a second axiom system, independent of the positivity proof in the note.
-/

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
noncomputable section
namespace SchemeZeta

variable {k : Type} [Field k]

/-- Quasi-compact and locally of finite type over the ground field. -/
structure FTScheme (k : Type) [Field k] where
  X : Scheme.{0}
  f : X ⟶ Spec (.of k)
  [ft : LocallyOfFiniteType f]
  [qc : QuasiCompact f]

attribute [instance] FTScheme.ft FTScheme.qc

variable (L : Type) [Field L] [Finite L] [Algebra k L]

abbrev baseMap (k : Type) [Field k] (L : Type) [Field L] [Algebra k L] :=
  Spec.map (CommRingCat.ofHom (algebraMap k L))

abbrev Pts {X : Scheme.{0}} (f : X ⟶ Spec (.of k)) :=
  {g : Spec (.of L) ⟶ X // g ≫ f = baseMap k L}

private theorem finiteSpec {R : CommRingCat.{0}} (f : Spec R ⟶ Spec (.of k))
    [LocallyOfFiniteType f] : Finite (Pts L f) := by
  obtain ⟨a, rfl⟩ := Spec.map_surjective f
  have ha : a.hom.FiniteType := HasRingHomProperty.Spec_iff.mp ‹_›
  let := a.hom.toAlgebra
  have : Algebra.FiniteType k R := ha
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := R)
  let alg (x : Pts L (Spec.map a)) : R →ₐ[k] L :=
    { (Spec.preimage x.val).hom with
      commutes' := by
        intro c
        have eq : a ≫ Spec.preimage x.val = CommRingCat.ofHom (algebraMap k L) := by
          apply Spec.map_injective
          rw [Spec.map_comp, Spec.map_preimage]
          exact x.property
        exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom eq) c }
  refine Finite.of_injective (fun x (r : s) ↦ alg x r) ?_
  intro x y h
  have H : alg x = alg y := AlgHom.ext_of_adjoin_eq_top hs
    (fun r hr ↦ congrFun h ⟨r, hr⟩)
  have e : Spec.preimage x.val = Spec.preimage y.val := by
    apply CommRingCat.hom_ext
    exact congrArg AlgHom.toRingHom H
  exact Subtype.ext (by simpa only [Spec.map_preimage] using congrArg Spec.map e)

private theorem finiteAffine {X : Scheme.{0}} [IsAffine X] (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] : Finite (Pts L f) := by
  let e := X.isoSpec
  have := finiteSpec L (e.inv ≫ f)
  refine Finite.of_injective (β := Pts L (e.inv ≫ f)) (fun x : Pts L f ↦
    (⟨x.val ≫ e.hom, by simp [x.property]⟩ : Pts L (e.inv ≫ f))) ?_
  intro x y h
  exact Subtype.ext ((cancel_mono e.hom).mp (congrArg Subtype.val h))

/-- The number of field-valued points used below is always finite. -/
instance pointsFinite (V : FTScheme k) : Finite (Pts L V.f) := by
  have : CompactSpace V.X := QuasiCompact.compactSpace_of_compactSpace V.f
  let C := V.X.affineCover.finiteSubcover
  have (i : C.I₀) : IsAffine (C.X i) := by
    unfold C
    infer_instance
  have (i : C.I₀) := finiteAffine L (C.f i ≫ V.f)
  refine Finite.of_surjective (fun x : Σ i : C.I₀, Pts L (C.f i ≫ V.f) ↦
    (⟨x.2.val ≫ C.f x.1, by rw [Category.assoc]; exact x.2.property⟩ : Pts L V.f)) ?_
  intro y
  obtain ⟨i, z, hz⟩ := C.exists_eq (y.val (IsLocalRing.closedPoint L))
  have inc : Set.range y.val ⊆ Set.range (C.f i) := by
    rintro _ ⟨a, rfl⟩
    exact ⟨z, hz.trans (congrArg y.val (Subsingleton.elim _ _))⟩
  refine ⟨⟨i, IsOpenImmersion.lift (C.f i) y.val inc, ?_⟩,
    Subtype.ext (IsOpenImmersion.lift_fac _ _ _)⟩
  rw [← Category.assoc, IsOpenImmersion.lift_fac]
  exact y.property

/-- An extension-valued point has closed image, also for a nonseparated scheme. -/
theorem pointClosed (V : FTScheme k) (y : Pts L V.f) :
    IsClosed {y.val (IsLocalRing.closedPoint L)} := by
  have : LocallyOfFiniteType (y.val ≫ V.f) := by
    rw [y.property]
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    apply RingHom.FiniteType.of_finite
    let := (algebraMap k L).toAlgebra
    exact Module.Finite.of_finite
  have := locallyOfFiniteType_of_comp y.val V.f
  have := LocallyOfFiniteType.jacobsonSpace V.f
  exact y.val.closePoints_subset_preimage_closedPoints
    (IsLocalRing.isClosed_singleton_closedPoint L)

variable (V : FTScheme k) (x : V.X) (hx : IsClosed {x})
include hx in
abbrev residuePoint : FTScheme k where
  X := Spec (V.X.residueField x)
  f := V.X.fromSpecResidueField x ≫ V.f
  ft := by
    have := isClosed_singleton_iff_isClosedImmersion.mp hx
    infer_instance
  qc := by infer_instance

def puncturedOpen : V.X.Opens := ⟨{x}ᶜ, hx.isOpen_compl⟩

abbrev puncture : FTScheme k where
  X := (puncturedOpen V x hx).toScheme
  f := (puncturedOpen V x hx).ι ≫ V.f
  ft := by infer_instance
  qc := by
    have : IsNoetherian V.X :=
      { __ := LocallyOfFiniteType.isLocallyNoetherian V.f
        __ := QuasiCompact.compactSpace_of_compactSpace V.f }
    infer_instance

/-- The two maps into X give a disjoint partition on actual field-valued points. -/
theorem excision :
    Nat.card (Pts L V.f) = Nat.card (Pts L (residuePoint V x hx).f) +
      Nat.card (Pts L (puncture V x hx).f) := by
  let U := puncturedOpen V x hx
  let j := V.X.fromSpecResidueField x
  let i := U.ι
  have hiOpen : IsOpenImmersion i := by unfold i; infer_instance
  let a : Pts L (residuePoint V x hx).f → Pts L V.f :=
    fun y ↦ ⟨y.val ≫ j, by rw [Category.assoc]; exact y.property⟩
  let b : Pts L (puncture V x hx).f → Pts L V.f :=
    fun y ↦ ⟨y.val ≫ i, by rw [Category.assoc]; exact y.property⟩
  have ha : Function.Injective a := fun _ _ h ↦
    Subtype.ext ((cancel_mono j).mp (congrArg Subtype.val h))
  have hb : Function.Injective b := fun _ _ h ↦
    Subtype.ext ((cancel_mono i).mp (congrArg Subtype.val h))
  have hi : Set.range i = {x}ᶜ := U.range_ι
  have disj : ∀ y z, a y ≠ b z := by
    intro y z h
    let o := IsLocalRing.closedPoint L
    have e : j (y.val o) = i (z.val o) :=
      congrArg (fun v : Pts L V.f ↦ v.val o) h
    have mem : i (z.val o) ∈ Set.range i := ⟨_, rfl⟩
    rw [hi, ← e] at mem
    exact mem (Scheme.fromSpecResidueField_apply _ _)
  have surj : Function.Surjective (Sum.elim a b) := by
    intro y
    by_cases h : y.val (IsLocalRing.closedPoint L) = x
    · subst x
      let r := Spec.map (Scheme.descResidueField (Scheme.stalkClosedPointTo y.val))
      have fac : r ≫ j = y.val :=
        Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField L V.X y.val
      refine ⟨.inl ⟨r, ?_⟩, Subtype.ext fac⟩
      change r ≫ j ≫ V.f = _
      rw [← Category.assoc, fac]
      exact y.property
    · have inc : Set.range y.val ⊆ Set.range i := by
        rw [hi]
        rintro _ ⟨z, rfl⟩
        rw [Subsingleton.elim z (IsLocalRing.closedPoint L)]
        exact h
      refine ⟨.inr ⟨IsOpenImmersion.lift i y.val inc, ?_⟩,
        Subtype.ext (IsOpenImmersion.lift_fac _ _ _)⟩
      change IsOpenImmersion.lift i y.val inc ≫ i ≫ V.f = _
      rw [← Category.assoc, IsOpenImmersion.lift_fac]
      exact y.property
  have hf := pointsFinite L (residuePoint V x hx)
  have hu := pointsFinite L (puncture V x hx)
  exact (Nat.card_congr (Equiv.ofBijective _ ⟨ha.sumElim hb disj, surj⟩).symm).trans
    Nat.card_sum

/-- Degree of a field point over k via its structure morphism. -/
def specDegree {R : CommRingCat.{0}} (f : Spec R ⟶ Spec (.of k)) : ℕ :=
  letI := (Spec.preimage f).hom.toAlgebra
  Module.finrank k R

def degree : ℕ := specDegree (V.X.fromSpecResidueField x ≫ V.f)

private theorem field_count {K : Type} [Field K] (f : Spec (.of K) ⟶ Spec (.of k)) :
    Nat.card (Pts L f) =
      if specDegree f ∣ Module.finrank k L then specDegree f else 0 := by
  obtain ⟨a, rfl⟩ := Spec.map_surjective f
  unfold specDegree
  rw [Spec.preimage_map]
  let := a.hom.toAlgebra
  let alg (y : Pts L (Spec.map a)) : K →ₐ[k] L :=
    { (Spec.preimage y.val).hom with
      commutes' := by
        intro c
        have eq : a ≫ Spec.preimage y.val = CommRingCat.ofHom (algebraMap k L) := by
          apply Spec.map_injective
          rw [Spec.map_comp, Spec.map_preimage]
          exact y.property
        exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom eq) c }
  have bij : Function.Bijective alg := by
    constructor
    · intro u v h
      have e : Spec.preimage u.val = Spec.preimage v.val :=
        CommRingCat.hom_ext (congrArg AlgHom.toRingHom h)
      exact Subtype.ext (by simpa only [Spec.map_preimage] using congrArg Spec.map e)
    · intro φ
      let g := CommRingCat.ofHom φ.toRingHom
      have comm : a ≫ g = CommRingCat.ofHom (algebraMap k L) := by
        apply CommRingCat.hom_ext
        exact RingHom.ext (fun r ↦ φ.commutes r)
      refine ⟨⟨Spec.map g, by rw [← Spec.map_comp, comm]⟩, ?_⟩
      apply AlgHom.ext
      intro r
      change (Spec.preimage (Spec.map g)).hom r = φ r
      rw [Spec.preimage_map]
      rfl
  rw [Nat.card_congr (Equiv.ofBijective _ bij)]
  change Nat.card (K →ₐ[k] L) =
    if Module.finrank k K ∣ Module.finrank k L then Module.finrank k K else 0
  split
  · exact FiniteField.natCard_algHom_of_finrank_dvd ‹_›
  · rename_i h
    have : IsEmpty (K →ₐ[k] L) :=
      not_nonempty_iff.mp (mt FiniteField.nonempty_algHom_iff_finrank_dvd.mp h)
    simp

theorem residue_count :
    Nat.card (Pts L (residuePoint V x hx).f) =
      if degree V x ∣ Module.finrank k L then degree V x else 0 :=
  field_count L (K := V.X.residueField x) (residuePoint V x hx).f

include hx in
theorem degree_pos : 0 < degree V x := by
  let f := (residuePoint V x hx).f
  let a := Spec.preimage f
  have hft : LocallyOfFiniteType f := (residuePoint V x hx).ft
  have hfin : IsFinite f :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr hft
  have h : a.hom.Finite := (IsFinite.SpecMap_iff a).mp (by
    unfold a
    rw [Spec.map_preimage]
    exact hfin)
  let := a.hom.toAlgebra
  have : Module.Finite k (V.X.residueField x) := h
  exact Module.finrank_pos

/-- If an extension-valued point exists, the degree of its image divides
the extension degree. -/
theorem image_divides (y : Pts L V.f) :
    degree V (y.val (IsLocalRing.closedPoint L)) ∣ Module.finrank k L := by
  let z := y.val (IsLocalRing.closedPoint L)
  have hz : IsClosed {z} := pointClosed L V y
  have : Nonempty (Pts L (residuePoint V z hz).f) := by
    let r := Spec.map (Scheme.descResidueField (Scheme.stalkClosedPointTo y.val))
    refine ⟨⟨r, ?_⟩⟩
    change r ≫ V.X.fromSpecResidueField z ≫ V.f = _
    rw [← Category.assoc, show r ≫ V.X.fromSpecResidueField z = y.val from
      Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField L V.X y.val]
    exact y.property
  have hf := pointsFinite L (residuePoint V z hz)
  have hp := Nat.card_pos (α := Pts L (residuePoint V z hz).f)
  by_contra h
  rw [residue_count, if_neg h] at hp
  exact (Nat.lt_irrefl 0) hp

/-- Geometric rules for the coefficient of index r. They refer only to
closed points, residue degrees, and open complements. -/
structure LocalRules (r : ℕ) (w : FTScheme k → ℚ) : Prop where
  support : ∀ Y, (∀ y : Y.X, IsClosed {y} → ¬ degree Y y ∣ r) → w Y = 0
  normal : ∀ (Y : FTScheme k) (y : Y.X) (h : IsClosed {y}),
    w (residuePoint Y y h) = if degree Y y ∣ r then (degree Y y : ℚ) else 0
  cut : ∀ (Y : FTScheme k) (y : Y.X) (h : IsClosed {y}),
    w Y = w (residuePoint Y y h) + w (puncture Y y h)

theorem count_rules : LocalRules (Module.finrank k L)
    (fun Y : FTScheme k ↦ (Nat.card (Pts L Y.f) : ℚ)) where
  support Y h := by
    have : IsEmpty (Pts L Y.f) :=
      ⟨fun y ↦ h _ (pointClosed L Y y) (image_divides L Y y)⟩
    simp
  normal Y y hy := by rw [residue_count]; split <;> simp_all
  cut Y y hy := by rw [excision L Y y hy, Nat.cast_add]

theorem weight_unique (w : FTScheme k → ℚ) (h : LocalRules (Module.finrank k L) w)
    (Y : FTScheme k) : w Y = Nat.card (Pts L Y.f) := by
  suffices ∀ m : ℕ, ∀ T : FTScheme k, Nat.card (Pts L T.f) ≤ m →
      w T = Nat.card (Pts L T.f) from this _ Y (le_refl _)
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro T hT
    by_cases hzero : ∀ z : T.X, IsClosed {z} → ¬ degree T z ∣ Module.finrank k L
    · exact (h.support T hzero).trans ((count_rules L).support T hzero).symm
    push Not at hzero
    obtain ⟨z, hz, hd⟩ := hzero
    have hp : 0 < Nat.card (Pts L (residuePoint T z hz).f) := by
      rw [residue_count, if_pos hd]
      exact degree_pos T z hz
    have e := excision L T z hz
    have lt : Nat.card (Pts L (puncture T z hz).f) < m := by omega
    have hn := (h.normal T z hz).trans ((count_rules L).normal T z hz).symm
    rw [h.cut T z hz, hn, ih _ lt _ le_rfl, e, Nat.cast_add]

variable [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]

/-- The index n corresponds to extension degree n + 1. -/
def counts (n : ℕ) (T : FTScheme k) : ℚ :=
  Nat.card (Pts (FiniteField.Extension k p (n + 1)) T.f)

/-- Build the series from weights in logarithmic coordinates, with zero
constant term in the exponent. -/
def assemble (w : ℕ → FTScheme k → ℚ) (T : FTScheme k) : PowerSeries ℚ :=
  let A : PowerSeries ℚ := PowerSeries.mk fun
    | 0 => 0
    | n + 1 => w n T / (n + 1 : ℚ)
  PowerSeries.subst A (PowerSeries.exp ℚ)

/-- The point-count definition of Hasse–Weil zeta. -/
def zeta : FTScheme k → PowerSeries ℚ := assemble (counts (k := k) p)

/-- No count of a general scheme enters the axioms. The only numerical
normalization is on spectra of residue fields. -/
def Satisfies (F : FTScheme k → PowerSeries ℚ) : Prop :=
  ∃ w : ℕ → FTScheme k → ℚ,
    (∀ n, LocalRules (n + 1) (w n)) ∧ F = assemble w

theorem characterization (F : FTScheme k → PowerSeries ℚ) :
    Satisfies F ↔ F = zeta p := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    have eq : w = counts (k := k) p := by
      funext n T
      apply weight_unique (FiniteField.Extension k p (n + 1)) (w n) _ T
      rw [FiniteField.finrank_extension]
      exact hw n
    rw [eq]
    rfl
  · rintro rfl
    refine ⟨counts p, fun n ↦ ?_, rfl⟩
    have h := count_rules (k := k) (FiniteField.Extension k p (n + 1))
    rw [FiniteField.finrank_extension] at h
    exact h

include p in
theorem unique_assignment : ∃! F : FTScheme k → PowerSeries ℚ, Satisfies F :=
  ⟨zeta p, (characterization p _).mpr rfl, fun _ h ↦ (characterization p _).mp h⟩

end SchemeZeta

#check SchemeZeta.characterization
#check SchemeZeta.unique_assignment
#print axioms SchemeZeta.characterization
#print axioms SchemeZeta.unique_assignment
