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

/-! # Rank-one towers with graph monodromy given by a power of four -/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.S_mo_230432
noncomputable section
namespace GraphTower

/-- Two open sets with an overlap partitioned into two open pieces. -/
structure Bridge (X : Scheme.{0}) where
  exponent : ℕ
  V : Bool → X.Opens
  cover : ∀ x : X, ∃ b, x ∈ V b
  plain : X.Opens
  twist : X.Opens
  both : ∀ x ∈ V false, x ∈ V true → x ∈ plain ∨ x ∈ twist
  apart : ∀ x ∈ plain, x ∉ twist

abbrev Level (n : ℕ) := ZMod (3 ^ (n+1))

def reduce (n : ℕ) : Level (n+1) →+* Level n :=
  ZMod.castHom (pow_dvd_pow 3 (Nat.le_succ (n+1))) _

lemma reduce_val (n : ℕ) (a : Level (n+1)) : reduce n a = (a.val : Level n) := by
  rw [reduce,ZMod.castHom_apply,ZMod.cast_eq_val]

lemma four_unit (n : ℕ) : IsUnit (4 : Level n) := by
  simpa using (ZMod.isUnit_iff_coprime 4 (3^(n+1))).mpr
    ((by decide : Nat.Coprime 4 3).pow_right (n+1))

namespace Bridge
variable {X : Scheme.{0}} (B : Bridge X)
open scoped Classical

def changeLabel (b : Bool) (x : X) {n : ℕ} (a : Level n) : Level n :=
  if b = true ∧ x ∈ B.twist then 4 ^ B.exponent * a else a

lemma bij (n : ℕ) (b : Bool) (x : X) :
    Function.Bijective (B.changeLabel b x : Level n → Level n) := by
  unfold changeLabel
  by_cases h : b = true ∧ x ∈ B.twist
  · simp only [if_pos h]
    obtain ⟨u,hu⟩ := (four_unit n).pow B.exponent
    rw [← hu]
    exact Units.mulLeft_bijective _
  · simp only [if_neg h]
    exact Function.bijective_id

lemma changeAdd {n : ℕ} (b : Bool) (x : X) (a c : Level n) :
    B.changeLabel b x (a+c) = B.changeLabel b x a + B.changeLabel b x c := by
  unfold changeLabel
  split <;> simp [mul_add]

lemma changeDown {n : ℕ} (b : Bool) (x : X) (a : Level (n+1)) :
    B.changeLabel b x (reduce n a) = reduce n (B.changeLabel b x a) := by
  unfold changeLabel
  split <;> simp [map_ofNat]

lemma labelOpen {n : ℕ} (b c : Bool) (a d : Level n) :
    IsOpen {x : X | x ∈ B.V b ∧ x ∈ B.V c ∧ B.changeLabel b x a = B.changeLabel c x d} := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro x ⟨hb,hc,hx⟩
  by_cases e : b = c
  · subst c
    have had := (B.bij n b x).1 hx
    exact ⟨_, fun _ hz => ⟨hz,hz,congrArg _ had⟩,(B.V b).isOpen,hb⟩
  have ha : x ∈ B.plain ∨ x ∈ B.twist := by
    cases b <;> cases c
    · contradiction
    · exact B.both x hb hc
    · exact B.both x hc hb
    · contradiction
  rcases ha with ha|ha
  · refine ⟨_,?_,((B.V b ⊓ B.V c) ⊓ B.plain).isOpen,⟨⟨hb,hc⟩,ha⟩⟩
    rintro y ⟨⟨hy,hz⟩,hw⟩
    refine ⟨hy,hz,?_⟩
    simpa only [changeLabel,B.apart x ha,B.apart y hw,and_false,if_false] using hx
  · refine ⟨_,?_,((B.V b ⊓ B.V c) ⊓ B.twist).isOpen,⟨⟨hb,hc⟩,ha⟩⟩
    rintro y ⟨⟨hy,hz⟩,hw⟩
    refine ⟨hy,hz,?_⟩
    simpa only [changeLabel,ha,show y ∈ B.twist from hw] using hx

def atlas (n : ℕ) : Atlas X (Level n) where
  I := Bool × Level n
  U i := B.V i.1
  label i x := B.changeLabel i.1 x i.2
  overlap i j := B.labelOpen i.1 j.1 i.2 j.2

def frame (n : ℕ) (b : Bool) : (B.atlas n).Frame (B.V b) where
  index a := (b,a)
  sub _ := le_rfl
  bij x _ := B.bij n b x

lemma finite (n : ℕ) : IsFinite (B.atlas n).proj := by
  apply (B.atlas n).finite B.V _ (B.frame n)
  exact top_unique fun x _ => TopologicalSpace.Opens.mem_iSup.mpr (B.cover x)

end Bridge

namespace Bridge
variable {X T R : Scheme.{0}} (B : Bridge X) {n : ℕ}

abbrev Sec (n : ℕ) (t : T ⟶ X) := Sections (B.atlas n).object t

def value {t : T ⟶ X} (s : B.Sec n t) (x : T) : Level n :=
  ((B.atlas n).sections t s).val x

lemma values_ext {t : T ⟶ X} {s u : B.Sec n t} (h : ∀ x, B.value s x = B.value u x) : s = u :=
  ((B.atlas n).sections t).injective (Subtype.ext (funext h))

lemma value_pull {t : T ⟶ X} (s : B.Sec n t) (a : R ⟶ T) (x : R) :
    B.value (restrict a s) x = B.value s (a x) := rfl

lemma in_frame {t : T ⟶ X} {v : T → Level n} (h : (B.atlas n).Presented t v)
    {x : T} {b : Bool} (hx : t x ∈ B.V b) :
    ∃ (a : Level n) (W : T.Opens), x ∈ W ∧ ∀ y ∈ W,
      t y ∈ B.V b ∧ v y = B.changeLabel b (t y) a := by
  obtain ⟨i,U,hu,hi⟩ := h x
  obtain ⟨a,ha⟩ := (B.bij n b (t x)).2 (v x)
  let j : (B.atlas n).I := (b,a)
  refine ⟨a,U ⊓ t ⁻¹ᵁ (B.atlas n).V i j,⟨hu,?_⟩,?_⟩
  · exact ⟨(hi x hu).1,hx,(hi x hu).2.symm.trans ha.symm⟩
  · rintro y ⟨hy,hz⟩
    obtain ⟨_,hb,he⟩ := ((B.atlas n).memV i j (t y)).mp hz
    exact ⟨hb,(hi y hy).2.trans he⟩

lemma present_add {t : T ⟶ X} {v w : T → Level n}
    (hv : (B.atlas n).Presented t v) (hw : (B.atlas n).Presented t w) :
    (B.atlas n).Presented t (fun x => v x + w x) := by
  intro x
  obtain ⟨b,hb⟩ := B.cover (t x)
  obtain ⟨a,V,hx,ha⟩ := B.in_frame hv hb
  obtain ⟨d,W,hy,hd⟩ := B.in_frame hw hb
  refine ⟨(b,a+d),V ⊓ W,⟨hx,hy⟩,?_⟩
  rintro y ⟨hV,hW⟩
  exact ⟨(ha y hV).1, (congrArg₂ (· + ·) (ha y hV).2 (hd y hW).2).trans
    (B.changeAdd b _ a d).symm⟩

lemma present_down {t : T ⟶ X} {v : T → Level (n+1)}
    (hv : (B.atlas (n+1)).Presented t v) :
    (B.atlas n).Presented t (fun x => reduce n (v x)) := by
  intro x
  obtain ⟨b,hb⟩ := B.cover (t x)
  obtain ⟨a,V,hx,ha⟩ := B.in_frame hv hb
  refine ⟨(b,reduce n a),V,hx,?_⟩
  intro y hV
  exact ⟨(ha y hV).1,(congrArg (reduce n) (ha y hV).2).trans (B.changeDown b _ a).symm⟩

def sum {t : T ⟶ X} (s u : B.Sec n t) : B.Sec n t :=
  ((B.atlas n).sections t).symm ⟨_,B.present_add
    (((B.atlas n).sections t) s).2 (((B.atlas n).sections t) u).2⟩

def down {t : T ⟶ X} (s : B.Sec (n+1) t) : B.Sec n t :=
  ((B.atlas n).sections t).symm ⟨_,B.present_down (((B.atlas (n+1)).sections t) s).2⟩

lemma value_sum {t : T ⟶ X} (s u : B.Sec n t) (x : T) :
    B.value (B.sum s u) x = B.value s x + B.value u x := by
  unfold value sum
  rw [Equiv.apply_symm_apply]

lemma value_down {t : T ⟶ X} (s : B.Sec (n+1) t) (x : T) :
    B.value (B.down s) x = reduce n (B.value s x) := by
  unfold value down
  rw [Equiv.apply_symm_apply]

def tower : Tower X where
  cover n := (B.atlas n).object
  sum _ _ _ := B.sum
  down _ _ _ := B.down

lemma sum_natural {t : T ⟶ X} (s u : B.Sec n t) (a : R ⟶ T) :
    restrict a (B.sum s u) = B.sum (restrict a s) (restrict a u) := by
  apply B.values_ext
  intro x
  rw [value_pull,value_sum,value_sum,value_pull,value_pull]

lemma down_natural {t : T ⟶ X} (s : B.Sec (n+1) t) (a : R ⟶ T) :
    restrict a (B.down s) = B.down (restrict a s) := by
  apply B.values_ext
  intro x
  rw [value_pull,value_down,value_down,value_pull]

end Bridge

namespace Bridge
variable {X T : Scheme.{0}} (B : Bridge X) {n : ℕ}

lemma has_constant {t : T ⟶ X} (b : Bool) (h : ∀ x : T, t x ∈ B.V b) (a : Level n) :
    (B.atlas n).Presented t (fun x => B.changeLabel b (t x) a) :=
  fun _ => ⟨(b,a),⊤,trivial,fun y _ => ⟨h y,rfl⟩⟩

def constSec {t : T ⟶ X} (b : Bool) (h : ∀ x : T, t x ∈ B.V b) (a : Level n) : B.Sec n t :=
  ((B.atlas n).sections t).symm ⟨_,B.has_constant b h a⟩

lemma value_const {t : T ⟶ X} (b : Bool) (h : ∀ x : T, t x ∈ B.V b) (a : Level n) (x : T) :
    B.value (B.constSec b h a) x = B.changeLabel b (t x) a := by
  unfold value constSec
  rw [Equiv.apply_symm_apply]

lemma bij_value [Subsingleton T] (t : T ⟶ X) (x : T) (n : ℕ) :
    Function.Bijective (fun s : B.Sec n t => B.value s x) := by
  constructor
  · intro s u he
    exact B.values_ext fun y => by rw [Subsingleton.elim y x];exact he
  · intro a
    obtain ⟨b,hb⟩ := B.cover (t x)
    obtain ⟨d,hd⟩ := (B.bij n b (t x)).2 a
    have hh (y : T) : t y ∈ B.V b := by rw [Subsingleton.elim y x];exact hb
    exact ⟨B.constSec (t := t) b hh d,(B.value_const b hh d x).trans hd⟩

def fiber [Subsingleton T] (t : T ⟶ X) (x : T) (n : ℕ) :
    B.Sec n t ≃ (Fin 1 → Level n) :=
  Equiv.ofBijective (fun s _ => B.value s x) (by
    constructor
    · exact fun _ _ h => (B.bij_value t x n).1 (congrFun h 0)
    · intro f
      obtain ⟨s,hs⟩ := (B.bij_value t x n).2 (f 0)
      exact ⟨s,funext fun i => hs.trans (congrArg f (Subsingleton.elim 0 i))⟩)

theorem localSystem : LocalSystem 3 B.tower := by
  refine ⟨fun n => ⟨B.finite n,(B.atlas n).etale⟩,?_,?_⟩
  · intro n T R t a
    exact ⟨fun s u => B.sum_natural s u a,fun s => B.down_natural s a⟩
  · intro K _ _ t
    let x := Classical.arbitrary (Base K)
    refine ⟨1,B.fiber t x,?_⟩
    intro n
    exact ⟨fun s u => funext fun _ => B.value_sum s u x,
      fun s _ => (B.value_down s x).trans (reduce_val n (B.value s x))⟩

end Bridge
end GraphTower
end

/-! # The obstruction to a global generator on the two-component plane curve -/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.S_mo_230432
noncomputable section
namespace GraphTower

namespace Bridge
variable {X : Scheme.{0}} (B : Bridge X)
open scoped Classical

/-- Each chart is connected, with witnesses on both parts of their overlap. -/
structure Loop where
  conn : ∀ b, _root_.IsPreconnected (B.V b : Set X)
  p : X
  q : X
  pmem : ∀ b, p ∈ B.V b
  qmem : ∀ b, q ∈ B.V b
  hp : p ∈ B.plain
  hq : q ∈ B.twist

variable {B} {n : ℕ}

lemma same_frame (v : X → Level n) (hv : (B.atlas n).Presented (𝟙 X) v)
    (b : Bool) (hc : _root_.IsPreconnected (B.V b : Set X))
    {x y : X} (hx : x ∈ B.V b) (hy : y ∈ B.V b) :
    ∀ a : Level n, v x = B.changeLabel b x a → v y = B.changeLabel b y a := by
  let F (z : X) := (Equiv.ofBijective _ (B.bij n b z)).symm (v z)
  have he (z : X) (a : Level n) : v z = B.changeLabel b z a ↔ F z = a := by
    exact (Equiv.symm_apply_eq (Equiv.ofBijective _ (B.bij n b z))).symm
  have eq : F x = F y := by
    refine hc.induction₂ (fun i j => F i = F j) ?_ (fun _ _ _ _ _ _ => Eq.trans)
      (fun _ _ _ _ => Eq.symm) hx hy
    intro z hz
    obtain ⟨a,W,hw,ha⟩ := B.in_frame hv (b := b) (x := z) hz
    refine Filter.mem_of_superset (mem_nhdsWithin_of_mem_nhds (W.isOpen.mem_nhds hw)) ?_
    intro u hu
    exact ((he _ _).mp (ha _ hw).2).trans ((he _ _).mp (ha _ hu).2).symm
  intro a
  rw [he,he,eq]
  exact id

namespace Loop
variable (L : B.Loop)

lemma fixed (s : B.Sec n (𝟙 X)) : (4 : Level n)^B.exponent * B.value s L.p = B.value s L.p := by
  have h := ((B.atlas n).sections (𝟙 X) s).2
  have h₀ := same_frame (B := B) (B.value s) h false (L.conn _) (L.pmem _) (L.qmem _)
    (B.value s L.p) (by simp [changeLabel])
  have h₁ := same_frame (B := B) (B.value s) h true (L.conn _) (L.pmem _) (L.qmem _)
    (B.value s L.p) (by simp [changeLabel,B.apart _ L.hp])
  simpa [changeLabel,L.hq] using h₁.symm.trans h₀

lemma constant (s : B.Sec n (𝟙 X)) (z : X) : B.value s z = B.value s L.p := by
  obtain ⟨b,hb⟩ := B.cover z
  have h := ((B.atlas n).sections (𝟙 X) s).2
  have hz := same_frame (B := B) (B.value s) h b (L.conn _) (L.pmem _) hb
    (B.value s L.p) (by simp [changeLabel,B.apart _ L.hp])
  rw [hz]
  unfold changeLabel
  split
  · exact L.fixed s
  · rfl

def global (n : ℕ) : B.Sec n (𝟙 X) ≃ {a : Level n // 4^B.exponent * a = a} := by
  apply Equiv.ofBijective (fun s => ⟨_, L.fixed s⟩)
  constructor
  · intro s u h
    exact B.values_ext fun z => (L.constant s z).trans
      ((congrArg Subtype.val h).trans (L.constant u z).symm)
  · rintro ⟨a,ha⟩
    have hv : (B.atlas n).Presented (𝟙 X) (fun _ => a) := by
      intro t
      obtain ⟨b,hb⟩ := B.cover t
      refine ⟨(b,a),B.V b,hb,fun z hz => ⟨hz,?_⟩⟩
      change a = B.changeLabel b z a
      unfold changeLabel
      split
      · exact ha.symm
      · rfl
    refine ⟨((B.atlas n).sections (𝟙 X)).symm ⟨_,hv⟩,Subtype.ext ?_⟩
    change B.value _ L.p = a
    unfold value
    rw [Equiv.apply_symm_apply]

end Loop
end Bridge

lemma vanish_divisible (m : ℕ) (hm : 0 < m) :
    ∃ e : ℕ, ∀ n : ℕ, ∀ a : Level (n+e), (4:Level (n+e))^m * a = a →
      ((a.val : ℕ) : Level n) = 0 := by
  have h1 : 1 < 4^m := one_lt_pow₀ (by decide : 1 < (4 : ℕ)) hm.ne'
  obtain ⟨e,d,hd,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (show 4^m - 1 ≠ 0 by omega) 3 (by decide)
  refine ⟨e,?_⟩
  intro n a ha
  have h : 3^(n+e+1) ∣ (4^m - 1)*a.val := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_mul,Nat.cast_sub h1.le,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,
      ZMod.natCast_zmod_val,sub_mul,one_mul,ha,sub_self]
  rw [he,Nat.mul_assoc] at h
  conv_lhs at h => rw [show n+e+1 = e+(n+1) by omega,Nat.pow_add]
  apply (ZMod.natCast_eq_zero_iff _ _).mpr
  have hc := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr hd
  exact (hc.pow_left _).dvd_of_dvd_mul_left
    (Nat.dvd_of_mul_dvd_mul_left (by positivity : 0 < 3^e) h)

lemma compatible_values (f : ∀ n, Level n) (hf : ∀ n, reduce n (f (n+1)) = f n)
    (n e : ℕ) : ((f (n+e)).val : Level n) = f n := by
  induction e with
  | zero => exact ZMod.natCast_zmod_val _
  | succ e ih =>
    let r : Level (n+e) →+* Level n := ZMod.castHom (pow_dvd_pow 3 (by omega :
      n+1 ≤ n+e+1)) _
    have h := congrArg r (hf (n+e))
    rw [reduce_val,map_natCast] at h
    have h' : r (f (n+e)) = f n := by
      exact (ZMod.cast_eq_val _).trans ih
    exact h.trans h'

namespace Bridge.Loop
variable {X : Scheme.{0}} {B : Bridge X} (L : B.Loop)

include L in
theorem no_section (hm : 0 < B.exponent)
    (s : ∀ n, B.Sec n (𝟙 X)) (hc : ∀ n, B.down (s (n+1)) = s n) :
    ∀ n x, B.value (s n) x = 0 := by
  intro n x
  let f (i : ℕ) := B.value (s i) L.p
  have hf (i : ℕ) : reduce i (f (i+1)) = f i := by
    unfold f
    rw [← value_down,hc]
  obtain ⟨e,he⟩ := vanish_divisible B.exponent hm
  exact (L.constant _ x).trans ((compatible_values f hf n e).symm.trans
    (he n _ (L.fixed _)))

include L in
theorem no_generator (hm : 0 < B.exponent) :
    ∃ n : ℕ, ∀ (s : B.Sec n (𝟙 X)) (x : X), ¬IsUnit (B.value s x) := by
  obtain ⟨e,he⟩ := vanish_divisible B.exponent hm
  refine ⟨0+e,?_⟩
  intro s x hx
  rw [L.constant s x] at hx
  let r : Level (0+e) →+* Level 0 :=
    ZMod.castHom (pow_dvd_pow 3 (by omega : 0+1 ≤ 0+e+1)) _
  have hz : r (B.value s L.p) = 0 :=
    (ZMod.cast_eq_val _).trans (he 0 _ (L.fixed s))
  let : Fact (1 < 3^(0+1)) := ⟨by decide⟩
  exact (hx.map r).ne_zero hz

end Bridge.Loop

namespace Plane
open Polynomial
variable (k : Type) [Field k]

abbrev Ring := Polynomial (Polynomial k)
def gap : Polynomial k := X * (X - 1)
def divisor : Ring k := X * (X - C (gap k))
def ideal : Ideal (Ring k) := Ideal.span {divisor k}
abbrev Coord := (Ring k) ⧸ ideal k
abbrev mk : Ring k →+* Coord k := Ideal.Quotient.mk (ideal k)
abbrev Point := PrimeSpectrum (Coord k)

theorem finite_type : (algebraMap k (Ring k)).FiniteType := by
  apply RingHom.finiteType_algebraMap.mpr
  exact Algebra.FiniteType.trans (S := Polynomial k) inferInstance inferInstance

theorem gap_ne : gap k ≠ 0 :=
  mul_ne_zero X_ne_zero (by simpa using (X_sub_C_ne_zero (1 : k)))

theorem divisor_ne : divisor k ≠ 0 :=
  mul_ne_zero X_ne_zero (X_sub_C_ne_zero _)

def ht (a : Polynomial k) : Coord k := mk k (X - C a)
def along (a : k) : Coord k := mk k (C (X - C a))

lemma hit (z : Point k) : ht k 0 ∈ z.asIdeal ∨ ht k (gap k) ∈ z.asIdeal := by
  apply z.isPrime.mem_or_mem
  have he : ht k 0 * ht k (gap k) = 0 := by
    rw [ht,ht,← map_mul,map_zero,sub_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  rw [he]
  exact z.asIdeal.zero_mem

lemma excluded (z : Point k) (h : ht k 0 ∈ z.asIdeal) (h' : ht k (gap k) ∈ z.asIdeal) :
    along k 0 ∈ z.asIdeal ∨ along k 1 ∈ z.asIdeal := by
  apply z.isPrime.mem_or_mem
  have he : along k 0 * along k 1 = ht k 0 - ht k (gap k) := by
    simp only [along,ht,← map_mul,← map_sub,map_zero,map_one,sub_zero,sub_sub_cancel,gap]
  rw [he]
  exact Ideal.sub_mem (α := Coord k) z.asIdeal (a := ht k 0) (b := ht k (gap k)) h h'

lemma cover (z : Point k) : along k 0 ∉ z.asIdeal ∨ along k 1 ∉ z.asIdeal := by
  by_contra! h
  apply z.isPrime.one_notMem
  have he : along k 0 - along k 1 = 1 := by
    simp only [along,← map_sub,map_zero,map_one,sub_zero,sub_sub_cancel]
  rw [← he]
  exact Ideal.sub_mem (α := Coord k) z.asIdeal (a := along k 0) (b := along k 1) h.1 h.2

def graph (u : Polynomial k) (hu : u = 0 ∨ u = gap k) : Coord k →+* Polynomial k :=
  Ideal.Quotient.lift _ (evalRingHom u) (by
    change ideal k ≤ RingHom.ker (evalRingHom u)
    rw [ideal,Ideal.span_singleton_le_iff_mem,RingHom.mem_ker]
    rcases hu with rfl | rfl <;> simp [divisor])

lemma graph_mk {u : Polynomial k} {hu} (p : Ring k) :
    graph k u hu (mk k p) = eval u p := rfl

def generic (u : Polynomial k) (hu : u = 0 ∨ u = gap k) : Point k :=
  ⟨RingHom.ker (graph k u hu),RingHom.ker_isPrime _⟩

lemma generic_ht {u : Polynomial k} (hu : u = 0 ∨ u = gap k) (v : Polynomial k) :
    ht k v ∈ (generic k u hu).asIdeal ↔ u = v := by
  change graph k u hu (mk k (X - C v)) = 0 ↔ _
  rw [graph_mk,eval_sub,eval_X,eval_C,sub_eq_zero]

lemma generic_along {u : Polynomial k} (hu : u = 0 ∨ u = gap k) (a : k) :
    along k a ∉ (generic k u hu).asIdeal := by
  change graph k u hu (mk k (C (X-C a))) ≠ 0
  rw [graph_mk,eval_C]
  exact X_sub_C_ne_zero a

lemma generic_le {u : Polynomial k} (hu : u = 0 ∨ u = gap k) {z : Point k}
    (hz : ht k u ∈ z.asIdeal) : generic k u hu ≤ z := by
  apply (PrimeSpectrum.asIdeal_le_asIdeal _ _).mp
  intro x hx
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective x
  change graph k u hu (mk k p) = 0 at hx
  rw [graph_mk] at hx
  obtain ⟨q,rfl⟩ := (dvd_iff_isRoot (a := u) (p := p)).mpr hx
  change mk k ((X - C u) * q) ∈ z.asIdeal
  rw [map_mul]
  exact z.asIdeal.mul_mem_right _ hz

end Plane

namespace Plane
open Polynomial
variable (k : Type) [Field k]

def node (a : k) : Point k :=
  ⟨RingHom.ker ((evalRingHom a).comp (graph k 0 (Or.inl rfl))),RingHom.ker_isPrime _⟩

lemma node_along (a b : k) : along k b ∈ (node k a).asIdeal ↔ a = b := by
  change eval a (graph k 0 (Or.inl rfl) (mk k (C (X-C b)))) = 0 ↔ _
  rw [graph_mk,eval_C,eval_sub,eval_X,eval_C,sub_eq_zero]

lemma node_ht {a : k} (ha : a = 0 ∨ a = 1) {u : Polynomial k}
    (hu : u = 0 ∨ u = gap k) : ht k u ∈ (node k a).asIdeal := by
  change eval a (graph k 0 (Or.inl rfl) (mk k (X-C u))) = 0
  rw [graph_mk,eval_sub,eval_X,eval_C]
  rcases hu with rfl|rfl <;> rcases ha with rfl|rfl <;> simp [gap]

def patch (a : k) := PrimeSpectrum.basicOpen (along k a)

lemma conn_piece {u : Polynomial k} (hu : u = 0 ∨ u = gap k) (a : k) :
    _root_.IsPreconnected {z : Point k | z ∈ patch k a ∧ ht k u ∈ z.asIdeal} :=
  (isPreconnected_singleton (x := generic k u hu)).subset_closure
    (Set.singleton_subset_iff.mpr ⟨generic_along k hu a,(generic_ht k hu _).mpr rfl⟩)
    (fun _ hz => ((PrimeSpectrum.le_iff_specializes _ _).mp (generic_le k hu hz.2)).mem_closure)

lemma conn (a b : k) (hb : b = 0 ∨ b = 1) (hn : b ≠ a) :
    _root_.IsPreconnected (patch k a : Set (Point k)) := by
  have hh : node k b ∈ patch k a := fun h => hn ((node_along k b a).mp h)
  have hc := IsPreconnected.union (s := {z : Point k | z ∈ patch k a ∧ ht k 0 ∈ z.asIdeal})
    (t := {z : Point k | z ∈ patch k a ∧ ht k (gap k) ∈ z.asIdeal}) (node k b)
    ⟨hh,node_ht k hb (Or.inl rfl)⟩ ⟨hh,node_ht k hb (Or.inr rfl)⟩
    (conn_piece k (Or.inl rfl) a) (conn_piece k (Or.inr rfl) a)
  convert hc using 1
  ext z
  simp only [Set.mem_union, Set.mem_ofPred_eq,SetLike.mem_coe, ← and_or_left,
    hit k z,and_true]

def bridge (m : ℕ) : Bridge (Base (Coord k)) where
  exponent := m
  V b := patch k (if b then 1 else 0)
  cover z := by
    rcases cover k z with h|h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  plain := PrimeSpectrum.basicOpen (ht k (gap k))
  twist := PrimeSpectrum.basicOpen (ht k 0)
  both z hx hy := by
    change along k 0 ∉ (z : Point k).asIdeal at hx
    change along k 1 ∉ (z : Point k).asIdeal at hy
    by_cases h : ht k 0 ∈ (z : Point k).asIdeal
    · exact Or.inl (fun hh => (excluded k z h hh).elim hx hy)
    · exact Or.inr h
  apart z h g := (hit k z).elim g h

def loop (m : ℕ) : (bridge k m).Loop where
  conn b := by
    cases b
    · exact conn k 0 1 (Or.inr rfl) one_ne_zero
    · exact conn k 1 0 (Or.inl rfl) zero_ne_one
  p := generic k 0 (Or.inl rfl)
  q := generic k (gap k) (Or.inr rfl)
  pmem b := generic_along k (Or.inl rfl) (if b then 1 else 0)
  qmem b := generic_along k (Or.inr rfl) (if b then 1 else 0)
  hp h := gap_ne k ((generic_ht k (Or.inl rfl) _).mp h).symm
  hq h := gap_ne k ((generic_ht k (Or.inr rfl) _).mp h)

theorem obstruction (m : ℕ) (hm : 0 < m) :
    LocalSystem 3 (bridge k m).tower ∧
    ∃ n : ℕ, ∀ (s : (bridge k m).Sec n (𝟙 _)) (x : Point k),
      ¬IsUnit ((bridge k m).value s x) :=
  ⟨(bridge k m).localSystem,(loop k m).no_generator hm⟩

end Plane
end GraphTower
end
