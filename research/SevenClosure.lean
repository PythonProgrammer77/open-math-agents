import OMAStatements.S_mo_213033

/-!
# Allowed fields, Galois closures and Sylow subgroups

Credit: @PythonProgrammer77 and Codex (GPT-6), for MathOverflow 213033.

If a prime does not divide the field discriminant, no two distinct
embeddings agree modulo a prime above it in the normal closure. Indeed
two columns of the integral-basis matrix would coincide, forcing zero
discriminant modulo that prime. Thus inertia fixes each embedded copy
of the field, so is trivial on their compositum.

In a Galois field take a Sylow 7-subgroup. If it fixes every point, all
points descend to the Galois field cut out by the kernel of the action,
of degree prime to seven. Otherwise we get a new point over a Galois
extension of 7-power degree.
-/

namespace SevenClosure
open NumberField OMA.S_mo_213033
open scoped NumberField
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

lemma det [IsNormalClosure ℚ K L] (e : Module.Free.ChooseBasisIndex ℤ (𝓞 K) ≃ (K →ₐ[ℚ] L)) :
    (Matrix.of fun i j => RingOfIntegers.mapAlgHom (e j) (RingOfIntegers.basis K i)).det^2 = (discr K : 𝓞 L) := by
  let φ : L →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let f : 𝓞 L →+* ℂ := φ.toRingHom.comp (algebraMap (𝓞 L) L)
  let g : (K →ₐ[ℚ] L) → (K →ₐ[ℚ] ℂ) := fun a => φ.comp a
  have hg : Function.Bijective g := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a b h => AlgHom.ext fun x => φ.injective (DFunLike.congr_fun h x),?_⟩
    rw [AlgHom.card_of_splits ℚ K L IsNormalClosure.splits,AlgHom.card]
  let d := e.trans (Equiv.ofBijective g hg)
  have he : f.mapMatrix (Matrix.of fun i j => RingOfIntegers.mapAlgHom (e j) (RingOfIntegers.basis K i)) = Algebra.embeddingsMatrixReindex ℚ ℂ (integralBasis K) d := by
    ext i j
    change φ ((RingOfIntegers.mapAlgHom (e j) (RingOfIntegers.basis K i) : 𝓞 L) : L) =
      φ (e j (integralBasis K i))
    rw [integralBasis_apply]
    rfl
  apply (show Function.Injective f from φ.injective.comp (IsFractionRing.injective (𝓞 L) L))
  rw [map_pow,RingHom.map_det,he,
    ← Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two, ← coe_discr,map_intCast,map_intCast]

section
variable [IsNormalClosure ℚ K L]

lemma embedding (P : Ideal (𝓞 L)) (h : (discr K : 𝓞 L) ∉ P)
    (σ : Gal(L/ℚ)) (hs : σ ∈ P.inertia Gal(L/ℚ)) (f : K →ₐ[ℚ] L) :
    σ.toAlgHom.comp f = f := by
  classical
  let e : Module.Free.ChooseBasisIndex ℤ (𝓞 K) ≃ (K →ₐ[ℚ] L) :=
    Fintype.equivOfCardEq (by
      rw [AlgHom.card_of_splits ℚ K L IsNormalClosure.splits]
      exact (Module.finrank_eq_card_basis (integralBasis K)).symm)
  obtain ⟨i,hi⟩ := e.surjective (σ.toAlgHom.comp f)
  obtain ⟨j,hj⟩ := e.surjective f
  by_contra he
  have hn : i ≠ j := fun eq => he (hi.symm.trans ((congrArg e eq).trans hj))
  apply h
  rw [← Ideal.Quotient.eq_zero_iff_mem,← det e,map_pow,RingHom.map_det]
  suffices hh : ((Ideal.Quotient.mk P).mapMatrix (Matrix.of fun i j => RingOfIntegers.mapAlgHom (e j) (RingOfIntegers.basis K i))).det = 0 by rw [hh];norm_num
  apply Matrix.det_zero_of_column_eq hn
  intro k
  change Ideal.Quotient.mk P (RingOfIntegers.mapAlgHom (e i) (RingOfIntegers.basis K k)) =
    Ideal.Quotient.mk P (RingOfIntegers.mapAlgHom (e j) (RingOfIntegers.basis K k))
  rw [hi,hj,Ideal.Quotient.eq]
  exact hs (RingOfIntegers.mapAlgHom f (RingOfIntegers.basis K k))

theorem inertia_trivial (P : Ideal (𝓞 L)) (h : (discr K : 𝓞 L) ∉ P) :
    Nat.card (P.inertia Gal(L/ℚ)) = 1 := by
  let H := P.inertia Gal(L/ℚ)
  have hm : IntermediateField.normalClosure ℚ K L ≤ IntermediateField.fixedField H := by
    apply normalClosure_le_iff.mpr
    rintro f _ ⟨x,rfl⟩
    rw [IntermediateField.mem_fixedField_iff]
    intro σ hσ
    exact DFunLike.congr_fun (embedding P h σ hσ f) x
  rw [(Algebra.IsAlgebraic.isNormalClosure_iff.mp
    (inferInstance : IsNormalClosure ℚ K L)).2] at hm
  refine Nat.card_eq_one_iff_exists.mpr ⟨1,?_⟩
  intro σ
  apply Subtype.ext
  apply AlgEquiv.ext
  intro x
  exact (IntermediateField.mem_fixedField_iff H x).mp (hm (by trivial)) σ σ.2

end

theorem preserve_prime (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [IsNormalClosure ℚ K L] {q : ℤ} (hq : Prime q) (hn : ¬ q ∣ discr K) :
    ¬ q ∣ discr L := by
  let : Normal ℚ L := IsNormalClosure.normal (K := K)
  let : IsGalois ℚ L := .mk
  let p : Ideal ℤ := Ideal.span {q}
  have hp : p.IsPrime := (Ideal.span_singleton_prime hq.ne_zero).mpr hq
  have hm : p.IsMaximal :=
    (Ideal.irreducible_iff_isMaximal_span_singleton hq.ne_zero).mp hq.irreducible
  apply (not_dvd_discr_iff_isUnramifiedIn L (𝓞 L) hq).mpr
  apply Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one.mpr
  intro P hP h
  change P.LiesOver p at h
  have hu : (discr K : 𝓞 L) ∉ P := by
    intro he
    apply hn
    apply Ideal.mem_span_singleton.mp
    exact (Ideal.mem_of_liesOver P p (discr K)).mpr (by simpa using he)
  rw [← Ideal.ramificationIdxIn_eq_ramificationIdx p P Gal(L/ℚ),
    ← Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(L/ℚ)) p P]
  exact inertia_trivial P hu

theorem preserve (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [IsNormalClosure ℚ K L] (hd : AbsDiscrIsPowSeven K) : AbsDiscrIsPowSeven L := by
  refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (Int.natAbs_ne_zero.mpr (discr_ne_zero L)) ?_⟩
  intro q hq he
  obtain ⟨n,hn⟩ := hd
  have hk : q ∣ (discr K).natAbs := by
    by_contra hh
    apply preserve_prime K L (Int.prime_iff_natAbs_prime.mpr (by simpa using hq))
      (mt Int.natCast_dvd.mp hh) (Int.natCast_dvd.mpr he)
  rw [hn] at hk
  exact (Nat.Prime.dvd_iff_eq (by decide : Nat.Prime 7) hq.ne_one).mp (hq.dvd_of_dvd_pow hk) |>.symm

theorem descend (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (hd : AbsDiscrIsPowSeven L) : AbsDiscrIsPowSeven K := by
  obtain ⟨n,hn⟩ := hd
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 7)).mp
    ((Int.natAbs_dvd_natAbs.mpr (discr_dvd_discr K L)).trans (dvd_of_eq hn))
  exact ⟨j,hj⟩

theorem galois_envelope (K : Type) [Field K] [NumberField K] (hd : AbsDiscrIsPowSeven K) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L)
      (_ : K →ₐ[ℚ] L), AbsDiscrIsPowSeven L := by
  let f : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let : Nonempty (K →ₐ[ℚ] ℂ) := ⟨f⟩
  let L := IntermediateField.normalClosure ℚ K ℂ
  let : NumberField L := NumberField.of_module_finite ℚ L
  let : IsNormalClosure ℚ K L := Algebra.IsAlgebraic.isNormalClosure_normalClosure
    (fun x => IsAlgClosed.splits _)
  let : Normal ℚ L := IsNormalClosure.normal (K := K)
  let : IsGalois ℚ L := .mk
  exact ⟨L, inferInstance, inferInstance, inferInstance,
    f.codRestrict L.toSubalgebra (fun x => f.fieldRange_le_normalClosure ⟨x,rfl⟩),preserve K L hd⟩

open IntermediateField
variable [IsGalois ℚ L]

theorem separate (hd : AbsDiscrIsPowSeven L) {x y : L} (h : y^2 = x^3-3) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : IsGalois ℚ E),
      AbsDiscrIsPowSeven E ∧ ∃ a b : E, b^2 = a^3-3 ∧
        (7 ∣ Module.finrank ℚ E → ∃ F : IntermediateField ℚ E,
          (∃ k : ℕ, Module.finrank F E = 7^k) ∧ ∃ σ : Gal(E/F), σ a ≠ a ∨ σ b ≠ b) := by
  classical
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let G := Gal(L/ℚ)
  let S : Sylow 7 G := Classical.arbitrary _
  let H : Subgroup G :=
    { carrier := {g | ∀ a b : L, b^2 = a^3 - 3 → g a = a ∧ g b = b}
      one_mem' := fun _ _ _ => ⟨rfl,rfl⟩
      mul_mem' := by
        intro g f hg hf a b hab
        rw [AlgEquiv.mul_apply,AlgEquiv.mul_apply,(hf a b hab).1,(hf a b hab).2]
        exact hg a b hab
      inv_mem' := by
        intro g hg a b hab
        obtain ⟨ha,hb⟩ := hg a b hab
        exact ⟨(g.symm_apply_eq).mpr ha.symm,(g.symm_apply_eq).mpr hb.symm⟩ }
  have hn : H.Normal := by
    constructor
    intro g hg f a b hab
    have he : (f⁻¹ b)^2 = (f⁻¹ a)^3 - 3 := by
      simpa only [map_pow,map_sub,map_ofNat] using congrArg (fun z => (f⁻¹ : G) z) hab
    obtain ⟨ha,hb⟩ := hg _ _ he
    change f (g (f⁻¹ a)) = a ∧ f (g (f⁻¹ b)) = b
    rw [ha,hb]
    exact ⟨f.apply_symm_apply _,f.apply_symm_apply _⟩
  by_cases hs : (S : Subgroup G) ≤ H
  · let E := fixedField H
    have hi : ¬ 7 ∣ Module.finrank ℚ E := by
      rw [finrank_eq_fixingSubgroup_index L,fixingSubgroup_fixedField]
      exact fun h => S.not_dvd_index (h.trans (Subgroup.index_dvd_of_le hs))
    let a : E := ⟨x,(mem_fixedField_iff H x).mpr fun g hg => (hg x y h).1⟩
    let b : E := ⟨y,(mem_fixedField_iff H y).mpr fun g hg => (hg x y h).2⟩
    refine ⟨E,inferInstance,inferInstance,IsGalois.of_fixedField_normal_subgroup H,descend E L hd,a,b,?_,fun hx => (hi hx).elim⟩
    apply (algebraMap E L).injective
    rw [map_pow,map_sub,map_pow,map_ofNat]
    exact h
  · obtain ⟨g,hg,hn⟩ := Set.not_subset.mp hs
    change ¬ ∀ a b : L, b^2 = a^3 - 3 → g a = a ∧ g b = b at hn
    push Not at hn
    obtain ⟨a,b,hab,hg'⟩ := hn
    let F := fixedField (S : Subgroup G)
    let σ : Gal(L/F) := { g with commutes' := fun z =>
      (mem_fixedField_iff (S : Subgroup G) (z : L)).mp z.2 g hg }
    refine ⟨L,inferInstance,inferInstance,inferInstance,hd,a,b,hab,fun _ => ⟨F,?_,σ,?_⟩⟩
    · rw [finrank_fixedField_eq_card]
      exact IsPGroup.iff_card.mp S.isPGroup'
    · change g a ≠ a ∨ g b ≠ b
      tauto

end SevenClosure
