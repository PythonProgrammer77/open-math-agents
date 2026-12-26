import OMAStatements.S_mo_230432

/-! # Finite étale covers from locally compatible labels on open subschemes

For a labelled atlas, construct the scheme, identify its functor of sections
on arbitrary test schemes and prove finiteness and étaleness for finite frames.
The construction applies on arbitrary base schemes in the first universe.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.S_mo_230432
noncomputable section
namespace GraphTower

/-- A family of local labels. Two charts identify their sheets where their
labels agree. The labels need not be locally constant in a global frame. -/
structure Atlas (X : Scheme.{0}) (A : Type) where
  I : Type
  U : I → X.Opens
  label : I → X → A
  overlap : ∀ i j, IsOpen {x : X | x ∈ U i ∧ x ∈ U j ∧ label i x = label j x}

namespace Atlas
variable {X : Scheme.{0}} {A : Type} (D : Atlas X A)

def V (i j : D.I) : X.Opens := ⟨_, D.overlap i j⟩

@[simp] lemma memV (i j : D.I) (x : X) :
    x ∈ D.V i j ↔ x ∈ D.U i ∧ x ∈ D.U j ∧ D.label i x = D.label j x := Iff.rfl

lemma vself (i : D.I) : D.V i i = D.U i := by ext; simp
lemma vsymm (i j : D.I) : D.V i j ≤ D.V j i :=
  fun _ h => ⟨h.2.1,h.1,h.2.2.symm⟩

abbrev incl (i j : D.I) : (D.V i j).toScheme ⟶ (D.U i).toScheme :=
  X.homOfLE (show D.V i j ≤ D.U i from fun _ h => h.1)

abbrev flip (i j : D.I) : (D.V i j).toScheme ⟶ (D.V j i).toScheme :=
  X.homOfLE (D.vsymm i j)

lemma iso_incl (i : D.I) : IsIso (D.incl i i) := by
  unfold incl
  generalize_proofs h
  revert h
  rw [vself]
  intro h
  have he : X.homOfLE h = 𝟙 _ := by
    rw [← cancel_mono (D.U i).ι,Scheme.homOfLE_ι,Category.id_comp]
  rw [he]
  infer_instance

abbrev triple (i j k : D.I) := pullback (D.incl i j) (D.incl i k)
abbrev toX (i j k : D.I) : D.triple i j k ⟶ X :=
  pullback.fst _ _ ≫ (D.V i j).ι

lemma range_toX (i j k : D.I) :
    Set.range (D.toX i j k) = {x | x ∈ D.V i j ∧ x ∈ D.V i k} := by
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    have h : D.toX i j k = pullback.snd (D.incl i j) (D.incl i k) ≫ (D.V i k).ι := by
      rw [toX, ← Scheme.homOfLE_ι X (show D.V i j ≤ D.U i from fun _ h => h.1),
        ← Category.assoc, pullback.condition,Category.assoc,Scheme.homOfLE_ι]
    constructor
    · exact (pullback.fst (D.incl i j) (D.incl i k) p).2
    · rw [h]
      exact (pullback.snd (D.incl i j) (D.incl i k) p).2
  · rintro ⟨hx,hy⟩
    obtain ⟨p,hp,_⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := D.incl i j) (g := D.incl i k) ⟨x,hx⟩ ⟨x,hy⟩ (by
        apply (D.U i).ι.injective
        erw [← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply, incl, incl,
          Scheme.homOfLE_ι,Scheme.homOfLE_ι];rfl)
    exact ⟨p, by rw [toX,Scheme.Hom.comp_apply,hp]; rfl⟩

lemma rotate_le (i j k : D.I) : Set.range (D.toX i j k) ⊆ Set.range (D.toX j k i) := by
  rw [range_toX,range_toX]
  rintro x ⟨a,b⟩
  exact ⟨⟨a.2.1,b.2.1,a.2.2.symm.trans b.2.2⟩,D.vsymm i j a⟩

abbrev rotate (i j k : D.I) : D.triple i j k ⟶ D.triple j k i :=
  IsOpenImmersion.lift _ _ (D.rotate_le i j k)

lemma rotate_toX (i j k : D.I) : D.rotate i j k ≫ D.toX j k i = D.toX i j k :=
  IsOpenImmersion.lift_fac _ _ _


def schemeData : Scheme.GlueData.{0} where
  J := D.I
  U i := (D.U i).toScheme
  V ij := (D.V ij.1 ij.2).toScheme
  f := D.incl
  f_id := D.iso_incl
  f_open := by intros;infer_instance
  t := D.flip
  t_id i := by rw [← cancel_mono (D.V i i).ι,flip,Scheme.homOfLE_ι,Category.id_comp]
  t' := D.rotate
  t_fac i j k := by
    rw [← cancel_mono (D.V j i).ι,Category.assoc,Category.assoc,flip,Scheme.homOfLE_ι]
    have h : pullback.snd (D.incl j k) (D.incl j i) ≫ (D.V j i).ι = D.toX j k i := by
      rw [toX, ← Scheme.homOfLE_ι X (show D.V j k ≤ D.U j from fun _ h => h.1),
        ← Category.assoc,pullback.condition,Category.assoc,Scheme.homOfLE_ι]
    rw [h,rotate_toX]
  cocycle i j k := by
    rw [← cancel_mono (D.toX i j k),Category.assoc,Category.assoc,rotate_toX,
      rotate_toX,rotate_toX,Category.id_comp]


abbrev space : Scheme := D.schemeData.glued

abbrev chart (i : D.I) : (D.U i).toScheme ⟶ D.space :=
  D.schemeData.ι i

instance (i : D.I) : IsOpenImmersion (D.chart i) := D.schemeData.ι_isOpenImmersion i

def proj : D.space ⟶ X := by
  fapply Multicoequalizer.desc
  · exact fun i => (D.U i).ι
  rintro ⟨i,j⟩
  change D.incl i j ≫ (D.U i).ι = (D.flip i j ≫ D.incl j i) ≫ (D.U j).ι
  simp only [Category.assoc,incl,flip,Scheme.homOfLE_ι]

lemma chart_proj (i : D.I) : D.chart i ≫ D.proj = (D.U i).ι :=
  Multicoequalizer.π_desc _ _ _ _ _

lemma proj_chart (i : D.I) (x : D.U i) : D.proj (D.chart i x) = (x : X) := by
  erw [← Scheme.Hom.comp_apply,chart_proj]; rfl

lemma chart_surj (y : D.space) : ∃ (i : D.I) (x : D.U i), D.chart i x = y :=
  D.schemeData.ι_jointly_surjective y

end Atlas

namespace Atlas
variable {X : Scheme.{0}} {A : Type} (D : Atlas X A)

lemma chart_eq {i j : D.I} {x : D.U i} {y : D.U j} :
    D.chart i x = D.chart j y ↔
      (x : X) = (y : X) ∧ D.label i x = D.label j y := by
  constructor
  · intro h
    have he := congrArg D.proj h
    rw [D.proj_chart,D.proj_chart] at he
    refine ⟨he,?_⟩
    obtain ⟨z,hz,_⟩ := (D.schemeData.ι_eq_iff i j x y).mp h
    change D.incl i j z = x at hz
    have eh : (z : D.V i j).val = x.val := by
      change (D.V i j).ι z = (D.U i).ι x
      rw [ ← Scheme.homOfLE_ι X
        (show D.V i j ≤ D.U i from fun _ h => h.1)]
      erw [Scheme.Hom.comp_apply,hz]
    rw [← he,← eh]
    exact ((D.memV _ _ _).mp z.2).2.2
  · rintro ⟨he,hl⟩
    apply (D.schemeData.ι_eq_iff i j x y).mpr
    rw [← he] at hl
    let z : D.V i j := ⟨x.val, x.2, he.symm ▸ y.2, hl⟩
    refine ⟨z,?_,?_⟩
    · change D.incl i j z = x
      apply (D.U i).ι.injective
      erw [← Scheme.Hom.comp_apply, incl, Scheme.homOfLE_ι]
      rfl
    · change (D.flip i j ≫ D.incl j i) z = y
      apply (D.U j).ι.injective
      erw [← Scheme.Hom.comp_apply, Category.assoc, incl, Scheme.homOfLE_ι, flip,
        Scheme.homOfLE_ι]
      exact he

def read (y : D.space) : A :=
  D.label (D.chart_surj y).choose (D.proj y)

lemma read_chart (i : D.I) (x : D.U i) : D.read (D.chart i x) = D.label i x := by
  unfold read
  obtain ⟨z,hz⟩ := (D.chart_surj (D.chart i x)).choose_spec
  obtain ⟨he,hl⟩ := (D.chart_eq).mp hz
  rw [proj_chart,← he,hl,he]

lemma ext_point {y z : D.space} (hp : D.proj y = D.proj z)
    (hl : D.read y = D.read z) : y = z := by
  obtain ⟨i,x,rfl⟩ := D.chart_surj y
  obtain ⟨j,w,rfl⟩ := D.chart_surj z
  rw [proj_chart,proj_chart] at hp
  rw [read_chart,read_chart] at hl
  exact D.chart_eq.mpr ⟨hp,hl⟩

lemma chart_iff (i : D.I) (y : D.space) :
    y ∈ (D.chart i).opensRange ↔ D.proj y ∈ D.U i ∧ D.read y = D.label i (D.proj y) := by
  rw [Scheme.Hom.mem_opensRange]
  constructor
  · rintro ⟨x,rfl⟩
    erw [proj_chart,read_chart]
    exact ⟨x.2,rfl⟩
  · rintro ⟨hx,hy⟩
    refine ⟨⟨_,hx⟩, D.ext_point (D.proj_chart _ _) ?_⟩
    rw [read_chart]
    exact hy.symm

variable {T : Scheme.{0}}

lemma ext_hom {f g : T ⟶ D.space} (hp : f ≫ D.proj = g ≫ D.proj)
    (hl : ∀ x, D.read (f x) = D.read (g x)) : f = g := by
  refine Scheme.hom_ext_of_forall _ _ fun x => ?_
  obtain ⟨i,z,hz⟩ := D.chart_surj (f x)
  have eq (t : T) : f t = g t :=
    D.ext_point (by rw [← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,hp]) (hl _)
  let U := f ⁻¹ᵁ (D.chart i).opensRange
  have hf : Set.range (U.ι ≫ f) ⊆ Set.range (D.chart i) := by
    rintro _ ⟨a,rfl⟩
    exact a.2
  have hg : Set.range (U.ι ≫ g) ⊆ Set.range (D.chart i) := by
    rintro _ ⟨a,rfl⟩
    rw [Scheme.Hom.comp_apply, ← eq]
    exact a.2
  let u := IsOpenImmersion.lift _ _ hf
  let v := IsOpenImmersion.lift _ _ hg
  have hu : u ≫ D.chart i = U.ι ≫ f := IsOpenImmersion.lift_fac _ _ _
  have hv : v ≫ D.chart i = U.ι ≫ g := IsOpenImmersion.lift_fac _ _ _
  have he : u = v := by
    rw [← cancel_mono (D.U i).ι,← D.chart_proj,← Category.assoc,hu,← Category.assoc v,hv,
      Category.assoc,Category.assoc,hp]
  exact ⟨U, (Scheme.Hom.mem_preimage _).mpr (Scheme.Hom.mem_opensRange.mpr ⟨_,hz⟩),
    hu.symm.trans (he.symm ▸ hv)⟩

end Atlas

namespace Atlas
variable {X : Scheme.{0}} {A : Type} (D : Atlas X A)
variable {T R : Scheme.{0}}

def Presented (a : T ⟶ X) (v : T → A) : Prop :=
  ∀ t : T, ∃ (i : D.I) (W : T.Opens), t ∈ W ∧ ∀ z ∈ W,
    a z ∈ D.U i ∧ v z = D.label i (a z)

lemma pull {a : T ⟶ X} {v : T → A} (h : D.Presented a v) (b : R ⟶ T) :
    D.Presented (b ≫ a) (fun z => v (b z)) := by
  intro t
  obtain ⟨i,W,ht,hw⟩ := h (b t)
  exact ⟨i,b ⁻¹ᵁ W,ht,fun z hz => hw (b z) hz⟩

lemma present_map {a : T ⟶ X} {f : T ⟶ D.space} (hf : f ≫ D.proj = a) :
    D.Presented a (fun x => D.read (f x)) := by
  subst a
  intro t
  obtain ⟨i,x,hx⟩ := D.chart_surj (f t)
  exact ⟨i,f ⁻¹ᵁ (D.chart i).opensRange,
    (Scheme.Hom.mem_preimage _).mpr (Scheme.Hom.mem_opensRange.mpr ⟨x,hx⟩),
    fun z hz => (D.chart_iff i _).mp hz⟩

lemma present_lift {a : T ⟶ X} {v : T → A} (h : D.Presented a v) :
    ∃ f : T ⟶ D.space, f ≫ D.proj = a ∧ ∀ t, D.read (f t) = v t := by
  classical
  choose i W ht hw using h
  have hc : TopologicalSpace.IsOpenCover W := by
    apply TopologicalSpace.IsOpenCover.mk
    exact top_unique fun t _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨t,ht t⟩
  let C := T.openCoverOfIsOpenCover W hc
  have hr (t : T) : Set.range ((W t).ι ≫ a) ⊆ Set.range (D.U (i t)).ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x,rfl⟩
    exact (hw t x.val x.2).1
  let b (t : T) := IsOpenImmersion.lift _ _ (hr t)
  have hb (t : T) : b t ≫ (D.U (i t)).ι = (W t).ι ≫ a := IsOpenImmersion.lift_fac _ _ _
  let F (t : C.I₀) : C.X t ⟶ D.space := b t ≫ D.chart (i t)
  have hp (t : C.I₀) : F t ≫ D.proj = C.f t ≫ a := by
    change (b t ≫ D.chart (i t)) ≫ _ = (W t).ι ≫ a
    rw [Category.assoc,chart_proj]
    exact hb t
  have hv (t : C.I₀) (x : C.X t) : D.read (F t x) = v (C.f t x) := by
    have he : D.proj (F t x) = a (C.f t x) := by
      rw [← Scheme.Hom.comp_apply,hp,Scheme.Hom.comp_apply]
    rw [(hw t (C.f t x) (show C.f t x ∈ W t from x.2)).2,← he]
    change D.read (D.chart (i t) (b t x)) = D.label (i t) (D.proj (D.chart (i t) (b t x)))
    erw [read_chart,proj_chart]
  have hgl (t u : C.I₀) :
      pullback.fst (C.f t) (C.f u) ≫ F t = pullback.snd (C.f t) (C.f u) ≫ F u := by
    apply D.ext_hom
    · rw [Category.assoc,Category.assoc,hp,hp,pullback.condition_assoc]
    · intro x
      rw [Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,hv,hv,
        ← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,pullback.condition]
  refine ⟨C.glueMorphisms F hgl,C.hom_ext _ _ ?_,?_⟩
  · intro t
    rw [← Category.assoc,Scheme.Cover.ι_glueMorphisms,hp]
  · intro t
    obtain ⟨i,x,rfl⟩ := C.exists_eq t
    rw [← Scheme.Hom.comp_apply,Scheme.Cover.ι_glueMorphisms,hv]

abbrev object : Over X := Over.mk D.proj

def sections (a : T ⟶ X) :
    Sections D.object a ≃ {v : T → A // D.Presented a v} :=
  Equiv.ofBijective (fun s => ⟨_,D.present_map (f := s.val) s.2⟩) (by
    constructor
    · intro f g h
      apply Subtype.ext
      apply D.ext_hom (f.2.trans g.2.symm)
      exact congrFun (congrArg Subtype.val h)
    · rintro ⟨v,hv⟩
      obtain ⟨f,hf,he⟩ := D.present_lift hv
      exact ⟨⟨f,hf⟩,Subtype.ext (funext he)⟩)

end Atlas

section
variable {X Y T : Scheme.{0}}

lemma coprod_cases (t : (X ⨿ Y : Scheme)) :
    (∃ x, (coprod.inl : X ⟶ X ⨿ Y) x = t) ∨ (∃ y, (coprod.inr : Y ⟶ X ⨿ Y) y = t) := by
  obtain ⟨x,rfl⟩ := (coprodMk X Y).surjective t
  cases x with
  | inl x => exact .inl ⟨x,(coprodMk_inl _ _ _).symm⟩
  | inr y => exact .inr ⟨y,(coprodMk_inr _ _ _).symm⟩

lemma coproduct_range (a : X ⟶ T) (b : Y ⟶ T) (x : T) :
    x ∈ Set.range (coprod.desc a b) ↔ x ∈ Set.range a ∨ x ∈ Set.range b := by
  constructor
  · rintro ⟨t,rfl⟩
    rcases coprod_cases t with ⟨x,rfl⟩|⟨y,rfl⟩
    · left; rw [← Scheme.Hom.comp_apply,coprod.inl_desc]; exact ⟨_,rfl⟩
    · right; rw [← Scheme.Hom.comp_apply,coprod.inr_desc]; exact ⟨_,rfl⟩
  · rintro (⟨x,rfl⟩|⟨y,rfl⟩)
    · exact ⟨(coprod.inl : X ⟶ X ⨿ Y) x,by rw [← Scheme.Hom.comp_apply,coprod.inl_desc]⟩
    · exact ⟨(coprod.inr : Y ⟶ X ⨿ Y) y, by rw [← Scheme.Hom.comp_apply,coprod.inr_desc]⟩

lemma coproduct_open (a : X ⟶ T) (b : Y ⟶ T)
    [IsOpenImmersion a] [IsOpenImmersion b] (h : ∀ x y, a x ≠ b y) :
    IsOpenImmersion (coprod.desc a b) := by
  apply IsOpenImmersion.of_openCover_source _ (coprodOpenCover.{0,0} X Y)
  · intro x y
    rcases coprod_cases x with ⟨x,rfl⟩|⟨x,rfl⟩ <;>
      rcases coprod_cases y with ⟨y,rfl⟩|⟨y,rfl⟩ <;>
      simp only [← Scheme.Hom.comp_apply,coprod.inl_desc,coprod.inr_desc]
    · exact fun e => congrArg _ (a.injective e)
    · exact fun e => (h x y e).elim
    · exact fun e => (h y x e.symm).elim
    · exact fun e => congrArg _ (b.injective e)
  · rintro (u|u)
    · change IsOpenImmersion (coprod.inl ≫ coprod.desc a b)
      rw [coprod.inl_desc];infer_instance
    · change IsOpenImmersion (coprod.inr ≫ coprod.desc a b)
      rw [coprod.inr_desc];infer_instance

theorem finite_of_sheets {A : Type} [Nonempty A] [Finite A] (p : Y ⟶ X)
    (i : A → (X ⟶ Y)) [∀ a, IsOpenImmersion (i a)] (hi : ∀ a, i a ≫ p = 𝟙 X)
    (hd : ∀ a b x y, i a x = i b y → a = b)
    (hc : ∀ y : Y, ∃ a, y ∈ Set.range (i a)) : IsFinite p := by
  classical
  let := Fintype.ofFinite A
  have aux (s : Finset A) (hs : s.Nonempty) :
      ∃ (Z : Scheme.{0}) (f : Z ⟶ Y), IsOpenImmersion f ∧ IsFinite (f ≫ p) ∧
        ∀ y : Y, y ∈ Set.range f ↔ ∃ a ∈ s, y ∈ Set.range (i a) := by
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a =>
      exact ⟨X,i a,inferInstance,by rw [hi];infer_instance,fun y => by simp⟩
    | cons a s ha _ ih =>
      obtain ⟨Z,f,hf,hfi,he⟩ := ih
      refine ⟨X ⨿ Z,coprod.desc (i a) f,coproduct_open _ _ ?_,?_,?_⟩
      · intro x y h
        obtain ⟨b,hb,z,hz⟩ := (he _).mp ⟨y,rfl⟩
        exact ha ((hd _ _ _ _ (h.trans hz.symm)).symm ▸ hb)
      · rw [coprod.desc_comp,hi];infer_instance
      · intro y
        rw [coproduct_range,he]
        simp [or_and_right,exists_or]
  obtain ⟨Z,f,hf,hfi,he⟩ := aux Finset.univ Finset.univ_nonempty
  have : IsIso f := isIso_of_isOpenImmersion_of_opensRange_eq_top f (by
    apply top_unique
    intro y _
    obtain ⟨a,ha⟩ := hc y
    exact (he y).mpr ⟨a,Finset.mem_univ _,ha⟩)
  rw [show p = inv f ≫ (f ≫ p) by simp]
  infer_instance

end

namespace Atlas
variable {X : Scheme.{0}} {A : Type} (D : Atlas X A)

theorem etale : Etale D.proj := by
  let : IsZariskiLocalAtSource @Etale.{0} :=
    @HasRingHomProperty.instIsZariskiLocalAtSource @Etale RingHom.Etale inferInstance
  apply (IsZariskiLocalAtSource.iff_of_openCover (P := @Etale) D.schemeData.openCover).mpr
  intro i
  change Etale (D.chart i ≫ D.proj)
  erw [chart_proj]
  infer_instance

/-- An open on which the cover has a frame. -/
structure Frame (V : X.Opens) where
  index : A → D.I
  sub : ∀ a, V ≤ D.U (index a)
  bij : ∀ x ∈ V, Function.Bijective (fun a => D.label (index a) x)

variable {D} {V : X.Opens} (F : D.Frame V)

namespace Frame

abbrev sheet (a : A) : V.toScheme ⟶ D.space :=
  X.homOfLE (F.sub a) ≫ D.chart (F.index a)

lemma sheet_proj (a : A) : F.sheet a ≫ D.proj = V.ι := by
  rw [sheet,Category.assoc,chart_proj,Scheme.homOfLE_ι]

lemma sheet_base (a : A) (x : V.toScheme) : D.proj (F.sheet a x) = x.val := by
  rw [← Scheme.Hom.comp_apply,sheet_proj];rfl

lemma sheet_read (a : A) (x : V.toScheme) :
    D.read (F.sheet a x) = D.label (F.index a) x.val := by
  have h : F.sheet a x ∈ (D.chart (F.index a)).opensRange :=
    Scheme.Hom.mem_opensRange.mpr ⟨X.homOfLE (F.sub a) x,rfl⟩
  rw [← F.sheet_base a x]
  exact ((D.chart_iff _ _).mp h).2

lemma range_sheet (a : A) : Set.range (F.sheet a) ⊆ Set.range (D.proj ⁻¹ᵁ V).ι := by
  rw [Scheme.Opens.range_ι]
  rintro _ ⟨x,rfl⟩
  change D.proj (F.sheet a x) ∈ V
  rw [F.sheet_base]
  exact x.2

def sectionMap (a : A) : V.toScheme ⟶ (D.proj ⁻¹ᵁ V).toScheme :=
  IsOpenImmersion.lift _ _ (F.range_sheet a)

lemma section_ι (a : A) : F.sectionMap a ≫ (D.proj ⁻¹ᵁ V).ι = F.sheet a :=
  IsOpenImmersion.lift_fac _ _ _

lemma section_base (a : A) : F.sectionMap a ≫ (D.proj ∣_ V) = 𝟙 _ := by
  rw [← cancel_mono V.ι,Category.assoc,morphismRestrict_ι,← Category.assoc,section_ι,
    sheet_proj,Category.id_comp]

instance (a : A) : IsOpenImmersion (F.sectionMap a) := by
  have h : IsOpenImmersion (F.sectionMap a ≫ (D.proj ⁻¹ᵁ V).ι) := by
    rw [section_ι,sheet];infer_instance
  exact IsOpenImmersion.of_comp _ (D.proj ⁻¹ᵁ V).ι

lemma disjoint (a b : A) (x y : V.toScheme) (he : F.sectionMap a x = F.sectionMap b y) :
    a = b := by
  have h := congrArg (D.proj ⁻¹ᵁ V).ι he
  rw [← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,section_ι,section_ι] at h
  have hx := congrArg D.proj h
  rw [sheet_base,sheet_base] at hx
  have hl := congrArg D.read h
  rw [sheet_read,sheet_read,← hx] at hl
  exact (F.bij _ x.2).1 hl

lemma cover (z : (D.proj ⁻¹ᵁ V).toScheme) : ∃ a, z ∈ Set.range (F.sectionMap a) := by
  have hz : D.proj z.val ∈ V := z.property
  obtain ⟨a,ha⟩ := (F.bij _ hz).2 (D.read z.val)
  let x : V.toScheme := ⟨_,hz⟩
  refine ⟨a,x,(D.proj ⁻¹ᵁ V).ι.injective ?_⟩
  rw [← Scheme.Hom.comp_apply,section_ι]
  exact D.ext_point (F.sheet_base a x) ((F.sheet_read a x).trans ha)

include F in
theorem finite [Nonempty A] [Finite A] : IsFinite (D.proj ∣_ V) :=
  finite_of_sheets _ F.sectionMap F.section_base F.disjoint F.cover

end Frame

variable (D)

theorem finite {J : Type} [Nonempty A] [Finite A] (V : J → X.Opens) (hv : iSup V = ⊤)
    (F : ∀ j, D.Frame (V j)) : IsFinite D.proj := by
  let : IsZariskiLocalAtTarget @IsFinite.{0} :=
    @HasAffineProperty.instIsZariskiLocalAtTarget @IsFinite _
      IsFinite.instHasAffinePropertyAndIsAffineFiniteCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensTopHomAppTop
  exact (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsFinite) V hv).mpr fun j => (F j).finite

end Atlas
end GraphTower
end
