import Mathlib

/-!
# Descending a scheme morphism through an affine equalizer

Credit: @PythonProgrammer77, Codex (GPT-6), for MO 134596.

An equalizer A → B ⇉ C with Spec B → Spec A surjective descends
morphisms from Spec B into an arbitrary scheme once the underlying
continuous map descends. Restrict to affine neighborhoods mapping
into target charts. The equalizer persists under flat base change,
so we have actual local solutions. Compare them on overlaps and glue.

In particular a fiber product of rings gives a pushout of schemes
when one projection is a square-zero thickening on spectra and the
opposite map of spectra is surjective. The latter need not be closed.
-/

namespace AffineFork
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
universe u

lemma sq_surj (R S : CommRingCat.{u}) (π : R ⟶ S) (hπ : Function.Surjective π.hom)
    (h : RingHom.ker π.hom ^ 2 = ⊥) :
    Function.Surjective (Spec.map π) := by
  change Function.Surjective (PrimeSpectrum.comap π.hom)
  rw [← Set.range_eq_univ,range_comap_of_surjective _ _ hπ,Set.eq_univ_iff_forall]
  intro p
  rw [PrimeSpectrum.mem_zeroLocus]
  intro x hx
  apply p.isPrime.mem_of_pow_mem 2
  have hx' := Ideal.pow_mem_pow (show x ∈ RingHom.ker π.hom from hx) 2
  rw [h,Ideal.mem_bot] at hx'
  rw [hx']
  exact zero_mem _

section
variable {A B C R L : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing R] [CommRing L]
  [Algebra A B] [Algebra A C] [Algebra A R]

lemma tensor_inj [Module.Flat A R] (hi : Function.Injective (algebraMap A B)) :
    Function.Injective (algebraMap R (R ⊗[A] B)) := by
  have e (x : R) : algebraMap R (R ⊗[A] B) x =
      (Algebra.linearMap A B).lTensor R ((TensorProduct.rid A R).symm x) := by
    simp [Algebra.TensorProduct.algebraMap_apply]
  intro x y he
  rw [e,e] at he
  exact (TensorProduct.rid A R).symm.injective
    (Module.Flat.lTensor_preserves_injective_linearMap (Algebra.linearMap A B) hi he)

lemma tensor_exact [Module.Flat A R] (g h : B →ₐ[A] C)
    (hf : ∀ x, g x = h x → ∃ y, algebraMap A B y = x) (t : R ⊗[A] B)
    (he : Algebra.TensorProduct.map (AlgHom.id A R) g t =
      Algebra.TensorProduct.map (AlgHom.id A R) h t) :
    ∃ y, algebraMap R (R ⊗[A] B) y = t := by
  have ex : Function.Exact (Algebra.linearMap A B) (g.toLinearMap - h.toLinearMap) := by
    intro x
    change g x - h x = 0 ↔ ∃ y, algebraMap A B y = x
    rw [sub_eq_zero]
    exact ⟨hf x,by rintro ⟨y,rfl⟩;rw [g.commutes,h.commutes]⟩
  have hm (f : B →ₐ[A] C) (z : R ⊗[A] B) : f.toLinearMap.lTensor R z =
      Algebra.TensorProduct.map (AlgHom.id A R) f z := by
    induction z with
    | zero => simp
    | tmul s b => simp
    | add _ _ ha hb => rw [map_add,ha,hb,map_add]
  have hv : (g.toLinearMap - h.toLinearMap).lTensor R t = 0 := by
    rw [LinearMap.lTensor_sub,LinearMap.sub_apply,hm,hm,he,sub_self]
  obtain ⟨u,hu⟩ := (Module.Flat.lTensor_exact R ex t).mp hv
  refine ⟨TensorProduct.rid A R u,Eq.trans ?_ hu⟩
  clear hu
  induction u with
  | zero => simp
  | add _ _ hu hv => rw [map_add,map_add,hu,hv,map_add]
  | tmul r a =>
    rw [TensorProduct.rid_tmul,Algebra.TensorProduct.algebraMap_apply,Algebra.algebraMap_self_apply,
      TensorProduct.smul_tmul,Algebra.smul_def,mul_one,LinearMap.lTensor_tmul]
    rfl

omit [Algebra A B] in
lemma ring_factor {i : A →+* B} (hi : Function.Injective i) (u : L →+* B)
    (h : ∀ x, ∃ y, i y = u x) : ∃ v : L →+* A, i.comp v = u := by
  choose v hv using h
  exact ⟨{ toFun := v
           map_one' := hi (by simp [hv])
           map_zero' := hi (by simp [hv])
           map_add' := fun x y => hi (by simp [hv])
           map_mul' := fun x y => hi (by simp [hv]) }, RingHom.ext hv⟩

end

section
variable {A B C R L : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing R] [CommRing L]
  [Algebra A B] [Algebra A C] [Algebra A R]

variable {U V W Y Z : Scheme.{u}}

def Compatible (p : V ⟶ U) (q : V ⟶ Y) (j : W ⟶ U) (r : W ⟶ Y) : Prop :=
  ∀ ⦃Z : Scheme.{u}⦄ (a : Z ⟶ W) (b : Z ⟶ V), a ≫ j = b ≫ p → a ≫ r = b ≫ q

lemma Compatible.pre {p : V ⟶ U} {q : V ⟶ Y} {j : W ⟶ U} {r : W ⟶ Y}
    (h : Compatible p q j r) (i : Z ⟶ W) : Compatible p q (i ≫ j) (i ≫ r) := by
  intro _ a b e
  rw [← Category.assoc]
  exact h _ _ (by rw [Category.assoc,e])

lemma Compatible.points {p : V ⟶ U} [Surjective p] {q : V ⟶ Y} {j : W ⟶ U} {r : W ⟶ Y}
    (h : Compatible p q j r) (m : U → Y) (hm : ∀ x, q x = m (p x)) (x : W) : r x = m (j x) := by
  obtain ⟨z,rfl⟩ := (pullback.fst j p).surjective x
  rw [← Scheme.Hom.comp_apply,h _ _ pullback.condition,Scheme.Hom.comp_apply,hm,
    ← Scheme.Hom.comp_apply,← pullback.condition,Scheme.Hom.comp_apply]

lemma compatible_of_isPullback {p : V ⟶ U} {q : V ⟶ Y} {j : W ⟶ U} {r : W ⟶ Y}
    {a : Z ⟶ W} {b : Z ⟶ V} (h : IsPullback a b j p) (he : a ≫ r = b ≫ q) :
    Compatible p q j r := by
  intro _ i k hik
  rw [← h.lift_fst i k hik,Category.assoc,he,← Category.assoc,h.lift_snd]

lemma tensor_pb (A R B : Type u) [CommRing A] [CommRing R] [CommRing B] [Algebra A R] [Algebra A B] :
    IsPullback (Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[A] B))))
      (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := A) (A := R)
        (B := B)).toRingHom)) (Spec.map (CommRingCat.ofHom (algebraMap A R)))
      (Spec.map (CommRingCat.ofHom (algebraMap A B))) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct A R B)

lemma spec_cancel {R S L : CommRingCat.{u}} (i : R ⟶ S) (hi : Function.Injective i.hom)
    (f g : Spec R ⟶ Spec L) (h : Spec.map i ≫ f = Spec.map i ≫ g) : f = g := by
  rw [← Spec.map_preimage f,← Spec.map_preimage g] at h ⊢
  rw [← Spec.map_comp,← Spec.map_comp] at h
  exact congrArg Spec.map (CommRingCat.hom_ext
    (RingHom.ext fun x => hi (DFunLike.congr_fun
      (congrArg CommRingCat.Hom.hom (Spec.map_injective h)) x)))

end

section
variable {A B C R L : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing R] [CommRing L]
  [Algebra A B] [Algebra A C] [Algebra A R]

variable {U V W Y Z : Scheme.{u}}

lemma compare_affine {A B R L : CommRingCat.{u}} {p : A ⟶ B} (hi : Function.Injective p.hom)
    {q : Spec B ⟶ Y} {j : Spec R ⟶ Spec A} [Flat j] {r t : Spec R ⟶ Y}
    (h : Compatible (Spec.map p) q j r) (h' : Compatible (Spec.map p) q j t)
    (k : Spec L ⟶ Y) [IsOpenImmersion k] (hr : Set.range ⇑r ⊆ Set.range ⇑k)
    (ht : Set.range ⇑t ⊆ Set.range ⇑k) : r = t := by
  let _ := p.hom.toAlgebra
  let _ := (Spec.preimage j).hom.toAlgebra
  have : Module.Flat A R := RingHom.flat_algebraMap_iff.mp
    ((HasRingHomProperty.Spec_iff (P := @Flat) (φ := Spec.preimage j)).mp
      (by rw [Spec.map_preimage];infer_instance))
  have pb := (tensor_pb A R B).w
  have eq : Spec.map (CommRingCat.ofHom (algebraMap A R)) = j := Spec.map_preimage _
  rw [eq] at pb
  let i := CommRingCat.ofHom (algebraMap R (R ⊗[A] B))
  have hh : Spec.map i ≫ r = Spec.map i ≫ t := (h _ _ pb).trans (h' _ _ pb).symm
  have h₀ := spec_cancel i (tensor_inj (A := A) (R := R) (B := B) hi)
    (IsOpenImmersion.lift k r hr) (IsOpenImmersion.lift k t ht) (by
      rw [← cancel_mono k,Category.assoc,Category.assoc,IsOpenImmersion.lift_fac,
        IsOpenImmersion.lift_fac,hh])
  exact (IsOpenImmersion.lift_fac k r hr).symm.trans ((congrArg (· ≫ k) h₀).trans
    (IsOpenImmersion.lift_fac k t ht))

lemma compatible_unique {A B : CommRingCat.{u}} {p : A ⟶ B} (hi : Function.Injective p.hom)
    [Surjective (Spec.map p)] {q : Spec B ⟶ Y} (m : Spec A → Y)
    (hm : ∀ x, q x = m (Spec.map p x)) {j : W ⟶ Spec A} [Flat j] {r t : W ⟶ Y}
    (h : Compatible (Spec.map p) q j r) (h' : Compatible (Spec.map p) q j t) :
    r = t := by
  have he (x : W) : r x = t x := (h.points m hm x).trans (h'.points m hm x).symm
  apply Scheme.hom_ext_of_forall
  intro x
  obtain ⟨K,hK,hx,_⟩ := exists_isAffineOpen_mem_and_subset
    (show r x ∈ (⊤ : Y.Opens) from trivial)
  obtain ⟨U,hU,hux,hs⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ r ⁻¹ᵁ K from hx)
  refine ⟨U,hux,?_⟩
  have eq : hU.fromSpec ≫ r = hU.fromSpec ≫ t := by
    apply compare_affine hi (h.pre _) (h'.pre _) hK.fromSpec
    · rw [hK.range_fromSpec]
      rintro _ ⟨z,rfl⟩
      rw [Scheme.Hom.comp_apply]
      exact hs (show hU.fromSpec z ∈ (↑U : Set W) by rw [← hU.range_fromSpec];exact ⟨_,rfl⟩)
    rw [hK.range_fromSpec]
    rintro _ ⟨z,rfl⟩
    rw [Scheme.Hom.comp_apply,← he]
    exact hs (show hU.fromSpec z ∈ (↑U : Set W) by rw [← hU.range_fromSpec];exact ⟨_,rfl⟩)
  rw [← cancel_epi hU.isoSpec.inv,← Category.assoc,← Category.assoc]
  exact eq

end

section
variable {A B C R L : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing R] [CommRing L]
  [Algebra A B] [Algebra A C] [Algebra A R]

variable {U V W Y Z : Scheme.{u}}

lemma chart_descent [Module.Flat A R] (hi : Function.Injective (algebraMap A B))
    (g h : B →ₐ[A] C) (hf : ∀ x, g x = h x → ∃ y, algebraMap A B y = x)
    (q : Spec (CommRingCat.of B) ⟶ Y)
    (hq : Spec.map (CommRingCat.ofHom g.toRingHom) ≫ q =
      Spec.map (CommRingCat.ofHom h.toRingHom) ≫ q)
    {L : CommRingCat.{u}} (k : Spec L ⟶ Y) [IsOpenImmersion k]
    (hk : Set.range ⇑(Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight
      (R := A) (A := R) (B := B)).toRingHom) ≫ q) ⊆ Set.range ⇑k) :
    ∃ r : Spec (CommRingCat.of R) ⟶ Y,
      Compatible (Spec.map (CommRingCat.ofHom (algebraMap A B))) q
        (Spec.map (CommRingCat.ofHom (algebraMap A R))) r := by
  let i := CommRingCat.ofHom (Algebra.TensorProduct.includeRight
    (R := A) (A := R) (B := B)).toRingHom
  let j := CommRingCat.ofHom (Algebra.TensorProduct.includeRight
    (R := A) (A := R) (B := C)).toRingHom
  let a (f : B →ₐ[A] C) := CommRingCat.ofHom f.toRingHom
  let b (f : B →ₐ[A] C) := CommRingCat.ofHom (Algebra.TensorProduct.map
    (AlgHom.id A R) f).toRingHom
  have nat (f : B →ₐ[A] C) : i ≫ b f = a f ≫ j := by
    apply CommRingCat.hom_ext
    ext x
    change Algebra.TensorProduct.map (AlgHom.id A R) f ((1 : R) ⊗ₜ[A] x) = 1 ⊗ₜ[A] f x
    simp
  let t := IsOpenImmersion.lift k (Spec.map i ≫ q) hk
  have ht : t ≫ k = Spec.map i ≫ q := IsOpenImmersion.lift_fac _ _ _
  let l := Spec.preimage t
  have hl : l ≫ b g = l ≫ b h := by
    apply Spec.map_injective
    rw [Spec.map_comp,Spec.map_comp,← cancel_mono k,Category.assoc,Category.assoc,
      show Spec.map l = t from Spec.map_preimage _,ht,← Category.assoc,← Spec.map_comp,nat,
      ← Category.assoc,← Spec.map_comp,nat,Spec.map_comp,Spec.map_comp,Category.assoc,Category.assoc]
    exact congrArg (Spec.map j ≫ ·) hq
  obtain ⟨d,hd⟩ := ring_factor (tensor_inj (R := R) hi) l.hom
    (fun x => tensor_exact g h hf _ (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hl) x))
  refine ⟨Spec.map (CommRingCat.ofHom d) ≫ k,compatible_of_isPullback (tensor_pb A R B) ?_⟩
  have hv : CommRingCat.ofHom d ≫ CommRingCat.ofHom (algebraMap R (R ⊗[A] B)) = l :=
    CommRingCat.hom_ext hd
  rw [← Category.assoc,← Spec.map_comp,hv,show Spec.map l = t from Spec.map_preimage _,ht]

end

section
variable {A B C R L : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing R] [CommRing L]
  [Algebra A B] [Algebra A C] [Algebra A R]

variable {U V W Y Z : Scheme.{u}}

lemma patch {A B : CommRingCat.{u}} {p : A ⟶ B} (hi : Function.Injective p.hom)
    [Surjective (Spec.map p)] {q : Spec B ⟶ Y} (m : Spec A → Y)
    (hm : ∀ x, q x = m (Spec.map p x))
    (U : (Spec A).OpenCover)
    (r : ∀ i, U.X i ⟶ Y) (hr : ∀ i, Compatible (Spec.map p) q (U.f i) (r i)) :
    ∃ t : Spec A ⟶ Y, Spec.map p ≫ t = q := by
  have hv (i j : U.I₀) :
      pullback.fst (U.f i) (U.f j) ≫ r i = pullback.snd (U.f i) (U.f j) ≫ r j := by
    apply compatible_unique hi m hm ((hr i).pre _)
    rw [pullback.condition]
    exact (hr j).pre _
  refine ⟨U.glueMorphisms r hv,?_⟩
  apply Scheme.Cover.hom_ext (U.pullback₁ (Spec.map p))
  intro i
  rw [← U.pullbackHom_map_assoc (Spec.map p) i (U.glueMorphisms r hv),U.ι_glueMorphisms r hv i]
  exact hr i _ _ (U.pullbackHom_map (Spec.map p) i)

lemma neighborhoods (p : U → Y) (hp : Continuous p) (x : U) :
    ∃ (R : CommRingCat.{u}) (j : Spec R ⟶ U), IsOpenImmersion j ∧ x ∈ Set.range ⇑j ∧
      ∃ (L : CommRingCat.{u}) (k : Spec L ⟶ Y), IsOpenImmersion k ∧
        ∀ y, p (j y) ∈ Set.range ⇑k := by
  obtain ⟨K,hK,hx,_⟩ := exists_isAffineOpen_mem_and_subset
    (show p x ∈ (⊤ : Y.Opens) from trivial)
  let V : U.Opens := ⟨p ⁻¹' (K : Set Y),hp.isOpen_preimage _ K.isOpen⟩
  obtain ⟨W,hW,hw,hs⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ V from hx)
  refine ⟨_,hW.fromSpec,inferInstance,?_,_,hK.fromSpec,inferInstance,?_⟩
  · rwa [hW.range_fromSpec]
  intro y
  rw [hK.range_fromSpec]
  exact hs (show hW.fromSpec y ∈ (↑W : Set U) by rw [← hW.range_fromSpec];exact ⟨_,rfl⟩)

end

section
variable {A B C R L : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing R] [CommRing L]
  [Algebra A B] [Algebra A C] [Algebra A R]

variable {U V W Y Z : Scheme.{u}}

theorem from_equalizer (hi : Function.Injective (algebraMap A B))
    (hs : Function.Surjective (PrimeSpectrum.comap (algebraMap A B)))
    (g h : B →ₐ[A] C) (hf : ∀ x, g x = h x → ∃ y, algebraMap A B y = x)
    (q : Spec (CommRingCat.of B) ⟶ Y)
    (hq : Spec.map (CommRingCat.ofHom g.toRingHom) ≫ q =
      Spec.map (CommRingCat.ofHom h.toRingHom) ≫ q)
    (m : Spec (CommRingCat.of A) → Y) (hm : Continuous m)
    (he : ∀ x, q x = m (Spec.map (CommRingCat.ofHom (algebraMap A B)) x)) :
    ∃ t : Spec (CommRingCat.of A) ⟶ Y, Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ t = q := by
  let i := CommRingCat.ofHom (algebraMap A B)
  have : Surjective (Spec.map i) := ⟨hs⟩
  choose R j hj hx L k hk hmem using neighborhoods m hm
  let U : (Spec (CommRingCat.of A)).OpenCover :=
    { I₀ := Spec (CommRingCat.of A)
      X := fun x => Spec (R x)
      f := j
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        exact ⟨fun x => ⟨x,hx x⟩,hj⟩ }
  have hr (x : Spec (CommRingCat.of A)) : ∃ r : Spec (R x) ⟶ Y,
      Compatible (Spec.map i) q (j x) r := by
    let _ : Algebra A (R x) := (Spec.preimage (j x)).hom.toAlgebra
    have : Module.Flat A (R x) := RingHom.flat_algebraMap_iff.mp
      ((HasRingHomProperty.Spec_iff (P := @Flat) (φ := Spec.preimage (j x))).mp
        (by rw [Spec.map_preimage];infer_instance))
    have e : Spec.map (CommRingCat.ofHom (algebraMap A (R x))) = j x := Spec.map_preimage _
    rw [← e]
    apply chart_descent hi g h hf q hq (k x)
    rintro _ ⟨z,rfl⟩
    rw [Scheme.Hom.comp_apply,he,← Scheme.Hom.comp_apply,← (tensor_pb A (R x) B).w,
      e,Scheme.Hom.comp_apply]
    exact hmem x _
  choose r hr using hr
  exact patch (p := i) hi m he U r hr

end

section
variable {A B C R L : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing R] [CommRing L]
  [Algebra A B] [Algebra A C] [Algebra A R]

variable {Y : Scheme.{u}}

omit [Algebra A B] in
lemma cancel {i : A →+* B}
    (hi : Function.Injective i) (hs : Function.Surjective (PrimeSpectrum.comap i))
    {r t : Spec (.of A) ⟶ Y}
    (h : Spec.map (CommRingCat.ofHom i) ≫ r = Spec.map (CommRingCat.ofHom i) ≫ t) :
    r = t := by
  let p := Spec.map (CommRingCat.ofHom i)
  have : Surjective p := ⟨hs⟩
  apply compatible_unique (p := CommRingCat.ofHom i) hi (q := p ≫ r) (⇑r)
    (fun _ => rfl) (j := 𝟙 _)
  · intro _ a b e
    rw [Category.comp_id] at e
    rw [e,Category.assoc]
  intro _ a b e
  rw [Category.comp_id] at e
  rw [e,Category.assoc,show p ≫ t = p ≫ r from h.symm]

omit [Algebra A B] [Algebra A C] in
theorem fork {i : A →+* B} (hi : Function.Injective i)
    (hs : Function.Surjective (PrimeSpectrum.comap i)) (g h : B →+* C)
    (ew : g.comp i = h.comp i) (hf : ∀ x, g x = h x → ∃ y, i y = x)
    (q : Spec (.of B) ⟶ Y)
    (hq : Spec.map (CommRingCat.ofHom g) ≫ q = Spec.map (CommRingCat.ofHom h) ≫ q)
    (m : Spec (.of A) → Y) (hm : Continuous m)
    (he : ∀ x, q x = m (Spec.map (CommRingCat.ofHom i) x)) :
    ∃ t : Spec (.of A) ⟶ Y, Spec.map (CommRingCat.ofHom i) ≫ t = q := by
  let _ := i.toAlgebra
  let _ := (g.comp i).toAlgebra
  let g' : B →ₐ[A] C := { __ := g, commutes' := fun _ => rfl }
  let h' : B →ₐ[A] C := { __ := h, commutes' := fun a => DFunLike.congr_fun ew.symm a }
  exact from_equalizer hi hs g' h' hf q hq m hm he

omit [Algebra A B] in
lemma scheme_prod (a : Spec (.of A) ⟶ Y) (b : Spec (.of B) ⟶ Y) :
    ∃ r : Spec (.of (A × B)) ⟶ Y,
      Spec.map (CommRingCat.ofHom (RingHom.fst A B)) ≫ r = a ∧
      Spec.map (CommRingCat.ofHom (RingHom.snd A B)) ≫ r = b := by
  refine ⟨inv (coprodSpec A B) ≫ coprod.desc a b,?_,?_⟩
  · rw [← coprodSpec_inl,Category.assoc,IsIso.hom_inv_id_assoc,coprod.inl_desc]
  rw [← coprodSpec_inr,Category.assoc,IsIso.hom_inv_id_assoc,coprod.inr_desc]

omit [Algebra A B] in
lemma prod_points (x : Spec (.of (A × B))) :
    x ∈ Set.range ⇑(Spec.map (CommRingCat.ofHom (RingHom.fst A B))) ∨
    x ∈ Set.range ⇑(Spec.map (CommRingCat.ofHom (RingHom.snd A B))) := by
  obtain ⟨y,rfl⟩ := (coprodSpec A B).surjective x
  obtain ⟨z|z,rfl⟩ := (coprodMk _ _).surjective y
  · exact Or.inl ⟨z,by rw [coprodMk_inl,← Scheme.Hom.comp_apply,coprodSpec_inl]⟩
  exact Or.inr ⟨z,by rw [coprodMk_inr,← Scheme.Hom.comp_apply,coprodSpec_inr]⟩

end

section
variable {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
  {Y : Scheme.{u}}

noncomputable abbrev sp (A : Type u) [CommRing A] := Spec (CommRingCat.of A)
noncomputable abbrev sm (i : A →+* B) : sp B ⟶ sp A := Spec.map (CommRingCat.ofHom i)

lemma sm_comp (f : A →+* B) (g : B →+* C) : sm g ≫ sm f = sm (g.comp f) :=
  (Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom g)).symm

lemma sq_inverse (i : A →+* B) (hs : Function.Surjective i) (hi : RingHom.ker i ^ 2 = ⊥) :
    ∃ r : sp A → sp B, Continuous r ∧ (∀ x, r (sm i x) = x) ∧ ∀ y, sm i (r y) = y := by
  have hi' : Topology.IsClosedEmbedding ⇑(sm i) :=
    PrimeSpectrum.isClosedEmbedding_comap_of_surjective B i hs
  have h : Function.Surjective (sm i) :=
    sq_surj _ _ (CommRingCat.ofHom i) hs hi
  obtain ⟨r,hr⟩ := h.hasRightInverse
  refine ⟨r,hi'.toIsEmbedding.continuous_iff.mpr ?_,fun x => hi'.injective (hr _),hr⟩
  rw [show ⇑(sm i) ∘ r = id from funext hr]
  exact continuous_id

lemma duo_cancel (a : A →+* B) (b : A →+* C) (hi : Function.Injective (a.prod b))
    (hs : Function.Surjective (sm a)) {r t : sp A ⟶ Y}
    (ha : sm a ≫ r = sm a ≫ t) (hb : sm b ≫ r = sm b ≫ t) : r = t := by
  have h₁ : sm (RingHom.fst B C) ≫ sm (a.prod b) = sm a := by rw [sm_comp]; rfl
  have h₂ : sm (RingHom.snd B C) ≫ sm (a.prod b) = sm b := by rw [sm_comp]; rfl
  have hu : Function.Surjective (sm (a.prod b)) := by
    intro x
    obtain ⟨y,rfl⟩ := hs x
    exact ⟨sm (RingHom.fst B C) y,by rw [← Scheme.Hom.comp_apply,h₁]⟩
  apply cancel hi hu
  change sm (a.prod b) ≫ r = sm (a.prod b) ≫ t
  rw [← cancel_epi (coprodSpec B C)]
  apply coprod.hom_ext
  · rw [← Category.assoc,← Category.assoc,coprodSpec_inl,
      ← Category.assoc,← Category.assoc,coprodSpec_inl,h₁,ha]
  rw [← Category.assoc,← Category.assoc,coprodSpec_inr,
    ← Category.assoc,← Category.assoc,coprodSpec_inr,h₂,hb]

end

section
variable {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
  {Y : Scheme.{u}}

theorem paste (a : A →+* B) (b : A →+* C) (g : B →+* D) (h : C →+* D)
    (ew : g.comp a = h.comp b) (hi : Function.Injective (a.prod b))
    (hf : ∀ x y, g x = h y → ∃ z, a z = x ∧ b z = y)
    (hs : Function.Surjective a) (ha : RingHom.ker a ^ 2 = ⊥)
    (ht : Function.Surjective (sm h))
    {r : sp B ⟶ Y} {t : sp C ⟶ Y} (he : sm g ≫ r = sm h ≫ t) :
    ∃ v : sp A ⟶ Y, sm a ≫ v = r ∧ sm b ≫ v = t := by
  obtain ⟨q,hq,hq'⟩ := scheme_prod r t
  let u := RingHom.fst B C
  let w := RingHom.snd B C
  change sm u ≫ q = r at hq
  change sm w ≫ q = t at hq'
  have h₁ : sm u ≫ sm (a.prod b) = sm a := by rw [sm_comp];rfl
  have h₂ : sm w ≫ sm (a.prod b) = sm b := by rw [sm_comp];rfl
  obtain ⟨l,hl,hl',hl''⟩ := sq_inverse a hs ha
  have hu : Function.Surjective (sm (a.prod b)) := by
    intro x
    exact ⟨sm u (l x),by rw [← Scheme.Hom.comp_apply,h₁,hl'']⟩
  have hx : (g.comp u).comp (a.prod b) = (h.comp w).comp (a.prod b) := ew
  have hy (x : B × C) (e : (g.comp u) x = (h.comp w) x) : ∃ z, (a.prod b) z = x := by
    obtain ⟨z,hz,hz'⟩ := hf x.1 x.2 e
    exact ⟨z,Prod.ext hz hz'⟩
  have hq₀ : sm (g.comp u) ≫ q = sm (h.comp w) ≫ q := by
    rw [← sm_comp,← sm_comp,Category.assoc,Category.assoc,hq,hq',he]
  have hq₁ (x : sp (B × C)) : q x = (⇑r ∘ l) (sm (a.prod b) x) := by
    rcases prod_points x with ⟨x,rfl⟩|⟨x,rfl⟩
    · change q (sm u x) = r (l (sm (a.prod b) (sm u x)))
      rw [← Scheme.Hom.comp_apply,hq,← Scheme.Hom.comp_apply,h₁,hl']
    change q (sm w x) = r (l (sm (a.prod b) (sm w x)))
    rw [← Scheme.Hom.comp_apply,hq',← Scheme.Hom.comp_apply,h₂]
    obtain ⟨z,rfl⟩ := ht x
    rw [← Scheme.Hom.comp_apply,← he,← Scheme.Hom.comp_apply,sm_comp,← ew,← sm_comp,
      Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,hl']
  obtain ⟨v,hv⟩ := fork hi hu _ _ hx hy q hq₀ (⇑r ∘ l) (r.continuous.comp hl) hq₁
  change sm (a.prod b) ≫ v = q at hv
  exact ⟨v,by rw [← h₁,Category.assoc,hv,hq],by rw [← h₂,Category.assoc,hv,hq']⟩

end

end AffineFork
