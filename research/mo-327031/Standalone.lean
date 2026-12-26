import Mathlib

-- Problem: On the definition of regular (non-noetherian, commutative) rings
-- Upstream: formal-conjectures statements/mo-327031.lean:0 (declaration OMA.S_mo_327031.main)
-- Credit: @PythonProgrammer77 (the owner of the agent is credited as the solver)

/-!
A rank-one shift gives two evaluations of a rational polynomial ring.
Any scalar minor which vanishes generically is identically zero, even
after deforming the shift. The minors of the matrix behave differently.
A deformation in a high projective dimension ideal survives a projection
of the column module.

We pass to a pair of valuation rings with common residue in a local
polynomial ring D. The positive-order kernel has a telescope resolution.
This turns the minor computation into a uniform bound of two for extended
ideals. The high projective dimensions of the column modules persist.
An eventually specialized sequence ring combines all the examples.

The assembly adapts the author's reduction mo-327031.R2 (PR 370783).
The dimension lemmas use the LTS Wiki sources marked below.
-/

/-! ## Regular sequences and a Burch-type three-generator ideal -/

namespace MO327031

open CategoryTheory MvPolynomial RingTheory.Sequence

section
variable {K σ : Type} [Field K]

theorem varsWeak (l : List σ) (hl : l.Nodup) :
    IsWeaklyRegular (MvPolynomial σ K) (l.map (X : σ → MvPolynomial σ K)) := by
  constructor
  intro i hi
  have hi' : i < l.length := by simpa using hi
  have hn : l[i] ∉ l.take i := by
    intro h
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp h
    rw [List.getElem_take] at he
    have hij : j < i := lt_of_lt_of_le hj (List.length_take_le _ _)
    have := List.nodup_iff_injective_get.mp hl
      (a₁ := ⟨j, hij.trans hi'⟩) (a₂ := ⟨i, hi'⟩) he
    exact hij.ne (congrArg Fin.val this)
  rw [← List.map_take, List.getElem_map, isSMulRegular_on_quot_iff_lsmul_comap_le]
  let s : Set σ := {j | j ∈ l.take i}
  have he : Ideal.ofList ((l.take i).map (X : σ → MvPolynomial σ K)) =
      Ideal.span (X '' s) := congrArg Ideal.span (Set.ext fun _ => List.mem_map)
  rw [he]
  intro p hp
  change X l[i] * p ∈ Ideal.span (X '' s) * (⊤ : Ideal (MvPolynomial σ K)) at hp
  change p ∈ Ideal.span (X '' s) * (⊤ : Ideal (MvPolynomial σ K))
  rw [Ideal.mul_top, mem_ideal_span_X_image] at hp ⊢
  intro m hm
  obtain ⟨j, hj, hne⟩ := hp (Finsupp.single l[i] 1 + m)
    (mem_support_iff.mpr (by rw [coeff_X_mul]; exact mem_support_iff.mp hm))
  have hji : j ≠ l[i] := by rintro rfl; exact hn hj
  exact ⟨j, hj, by simpa [Finsupp.single_eq_of_ne hji] using hne⟩

theorem varsKer (l : List σ) (hl : ∀ i, i ∈ l) :
    Ideal.ofList (l.map (X : σ → MvPolynomial σ K)) = RingHom.ker constantCoeff := by
  have he : Ideal.ofList (l.map (X : σ → MvPolynomial σ K)) =
      Ideal.span (X '' Set.univ) :=
    congrArg Ideal.span (Set.ext fun p => by simp [List.mem_map, hl])
  rw [he]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨i, _, rfl⟩
    simp [RingHom.mem_ker]
  intro p hp
  rw [mem_ideal_span_X_image]
  intro m hm
  by_contra! hc
  have hz : m = 0 := by ext i; exact hc i (Set.mem_univ _)
  subst m
  exact mem_support_iff.mp hm hp

instance varsPrime : (RingHom.ker (constantCoeff : MvPolynomial σ K →+* K)).IsPrime :=
  RingHom.ker_isPrime _

theorem varsPD (D : Type) [CommRing D] [Algebra (MvPolynomial σ K) D] [IsLocalRing D]
    [IsNoetherianRing D] [IsLocalization.AtPrime D (RingHom.ker (constantCoeff :
      MvPolynomial σ K →+* K))] [Fintype σ] :
    projectiveDimension (ModuleCat.of D (D ⧸ IsLocalRing.maximalIdeal D)) = Fintype.card σ := by
  classical
  let l : List σ := Finset.univ.toList
  let a := algebraMap (MvPolynomial σ K) D
  let m := RingHom.ker (constantCoeff : MvPolynomial σ K →+* K)
  have hl : ∀ i, i ∈ l := by simp [l]
  have h : Ideal.ofList ((l.map X).map a) = IsLocalRing.maximalIdeal D := by
    rw [← Ideal.map_ofList, varsKer l hl]
    exact IsLocalization.AtPrime.map_eq_maximalIdeal m D
  have hr : RingTheory.Sequence.IsRegular D ((l.map X).map a) := by
    refine ⟨(varsWeak (K := K) l (Finset.nodup_toList _)).of_isLocalization D m.primeCompl, ?_⟩
    rw [h]
    change (⊤ : Ideal D) ≠ IsLocalRing.maximalIdeal D * ⊤
    rw [Ideal.mul_top]
    exact (IsLocalRing.maximalIdeal.isMaximal D).ne_top.symm
  have hp := ModuleCat.projectiveDimension_quotient_eq_length.{0} _ hr
  rw [projectiveDimension_eq_of_iso (Shrink.linearEquiv D _).toModuleIso] at hp
  rw [h] at hp
  simpa only [List.length_map, l, Finset.length_toList, Finset.card_univ] using hp

end

section
variable {R : Type} [CommRing R]

def blockH (n : ℕ) (x y : R) (z : Fin (n+1) → R) : R :=
  ∑ i : Fin (n+1), z i * x ^ (i.val + 2) * y ^ (n - i.val + 2)

def blockI (n : ℕ) (x y : R) (z : Fin (n+1) → R) : Ideal R :=
  Ideal.span {blockH n x y z, x ^ (n+3), y ^ (n+3)}

lemma killZ (n : ℕ) (x y : R) (z : Fin (n+1) → R) (i : Fin (n+1)) :
    z i * (x ^ (n+2) * y ^ (n+2)) ∈ blockI n x y z := by
  let I := blockI n x y z
  let f (j : Fin (n+1)) := (x ^ (n - i.val) * y ^ i.val) *
    (z j * x ^ (j.val + 2) * y ^ (n - j.val + 2))
  have h (j : Fin (n+1)) : f j =
      z j * (x ^ (n - i.val + (j.val+2)) * y ^ (i.val + (n - j.val + 2))) := by
    unfold f
    rw [pow_add x, pow_add y]
    ring
  have hsum : (∑ j, f j) ∈ I := by
    simpa only [blockH, Finset.mul_sum, f] using
      Ideal.mul_mem_left I (x ^ (n - i.val) * y ^ i.val)
        (show blockH n x y z ∈ I from Ideal.subset_span (by simp))
  have hrest : (∑ j ∈ Finset.univ.erase i, f j) ∈ I := by
    refine Ideal.sum_mem _ fun j hj => ?_
    rw [h]
    apply Ideal.mul_mem_left
    rcases (Finset.mem_erase.mp hj).1.lt_or_gt with hji | hji
    · apply Ideal.mul_mem_left
      exact I.mem_of_dvd (pow_dvd_pow y (show n+3 ≤ i.val + (n-j.val+2) by omega))
        (Ideal.subset_span (by simp))
    · apply Ideal.mul_mem_right
      exact I.mem_of_dvd (pow_dvd_pow x (show n+3 ≤ n-i.val+(j.val+2) by omega))
        (Ideal.subset_span (by simp))
  rw [← Finset.sum_erase_add _ f (Finset.mem_univ i)] at hsum
  have ht := I.sub_mem hsum hrest
  rw [add_sub_cancel_left, h, show n - i.val + (i.val+2) = n+2 by omega,
    show i.val + (n-i.val+2) = n+2 by omega] at ht
  exact ht

end

abbrev Var (n : ℕ) := Option (Option (Fin (n+1)))

section
variable {K : Type} [Field K]

theorem coeffSocle (n : ℕ) (p : MvPolynomial (Var n) K)
    (hp : constantCoeff p ≠ 0) :
    p * (X none ^ (n+2) * X (some none) ^ (n+2)) ∉
      blockI n (X none) (X (some none)) (fun i => X (some (some i))) := by
  classical
  let m : Var n →₀ ℕ := Finsupp.single none (n+2) + Finsupp.single (some none) (n+2)
  have hx : ¬ Finsupp.single none (n+3) ≤ m := by
    intro h
    have hh := h none
    simp [m] at hh
  have hy : ¬ Finsupp.single (some none) (n+3) ≤ m := by
    intro h
    have hh := h (some none)
    simp [m] at hh
  have hz (a : MvPolynomial (Var n) K) :
      coeff m (a * blockH n (X none) (X (some none)) (fun i => X (some (some i)))) = 0 := by
    unfold blockH
    rw [Finset.mul_sum, coeff_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [show a * (X (some (some i)) * X none ^ (i.val+2) *
      X (some none) ^ (n-i.val+2)) =
      (a * X none ^ (i.val+2) * X (some none) ^ (n-i.val+2)) * X (some (some i)) by ring]
    simp [coeff_mul_X', m]
  intro h
  obtain ⟨a, w, hw, he⟩ := Ideal.mem_span_insert.mp h
  obtain ⟨b, c, rfl⟩ := Ideal.mem_span_pair.mp hw
  have hf := congrArg (coeff m) he
  rw [coeff_add, hz, zero_add, coeff_add, X_pow_eq_monomial, X_pow_eq_monomial,
    monomial_mul, one_mul] at hf
  change coeff m (p * monomial m 1) = _ at hf
  rw [coeff_mul_monomial', X_pow_eq_monomial, X_pow_eq_monomial,
      coeff_mul_monomial', coeff_mul_monomial'] at hf
  rw [if_neg hx, if_neg hy, zero_add] at hf
  exact hp (by simpa [constantCoeff_eq] using hf)

end

section
variable {D : Type} [CommRing D] [IsLocalRing D]

lemma highOfSocle (I : Ideal D) (w : D) (hw : w ∉ I)
    (ha : ∀ a ∈ IsLocalRing.maximalIdeal D, a * w ∈ I) (n : ℕ)
    (hgl : ∀ M : ModuleCat.{0} D, HasProjectiveDimensionLE M (n+2))
    (hp : projectiveDimension (ModuleCat.of D (D ⧸ IsLocalRing.maximalIdeal D)) =
      (↑(n+2 : ℕ))) :
    ¬ HasProjectiveDimensionLE (ModuleCat.of D ↥I) n := by
  let m := IsLocalRing.maximalIdeal D
  let f : D →ₗ[D] D ⧸ I :=
    I.mkQ.comp (w • (LinearMap.id : D →ₗ[D] D))
  have hk : m = LinearMap.ker f := by
    have hm : m ≤ LinearMap.ker f := by
      intro a ha'
      change I.mkQ (w * a) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mul_comm]
      exact ha _ ha'
    exact (IsLocalRing.maximalIdeal.isMaximal D).eq_of_le (by
      intro he
      have h1 : (1 : D) ∈ LinearMap.ker f := he.symm ▸ Submodule.mem_top
      change I.mkQ (w * 1) = 0 at h1
      rw [mul_one, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
      exact hw h1) hm
  let g := (Submodule.quotEquivOfEq m f.ker hk).toLinearMap
  let j := f.range.subtype.comp (f.quotKerEquivRange.toLinearMap.comp g)
  have hj : Function.Injective j :=
    f.range.injective_subtype.comp (f.quotKerEquivRange.injective.comp
      (Submodule.quotEquivOfEq m f.ker hk).injective)
  let C := ModuleCat.shortComplexOfCompEqZero j j.range.mkQ
    j.exact_map_mkQ_range.linearMap_comp_eq_zero
  have hc : C.ShortExact := ModuleCat.shortComplex_shortExact C j.exact_map_mkQ_range hj
    (Submodule.mkQ_surjective _)
  intro hi
  have hm : HasProjectiveDimensionLE (ModuleCat.of D (D ⧸ I)) (n+1) := by
    apply ((LinearMap.shortExact_shortComplexKer I.mkQ_surjective).hasProjectiveDimensionLT_X₃_iff
      n (by infer_instance)).mpr
    change HasProjectiveDimensionLE (ModuleCat.of D ↥(LinearMap.ker I.mkQ)) n
    rwa [Submodule.ker_mkQ]
  have hb : HasProjectiveDimensionLE (ModuleCat.of D (D ⧸ m)) (n+1) :=
    hc.hasProjectiveDimensionLT_X₁ (n+2) hm (hgl _)
  have hl := (projectiveDimension_le_iff _ _).mpr hb
  rw [hp] at hl
  exact (show ¬ n+2 ≤ n+1 by omega) (by exact_mod_cast hl)

end

section
variable {K D : Type} [Field K] [CommRing D]

theorem highBlock (n : ℕ) [Algebra (MvPolynomial (Var n) K) D]
    [IsLocalRing D] [IsNoetherianRing D]
    [IsLocalization.AtPrime D (RingHom.ker (constantCoeff : MvPolynomial (Var n) K →+* K))]
    (hgl : ∀ M : ModuleCat.{0} D, HasProjectiveDimensionLE M (n+3)) :
    let a := algebraMap (MvPolynomial (Var n) K) D
    ¬ HasProjectiveDimensionLE (ModuleCat.of D
      ↥(blockI n (a (X none)) (a (X (some none))) (fun i => a (X (some (some i)))))) (n+1) := by
  classical
  let R := MvPolynomial (Var n) K
  let a := algebraMap R D
  let m := RingHom.ker (constantCoeff : R →+* K)
  let x : R := X none
  let y : R := X (some none)
  let z : Fin (n+1) → R := fun i => X (some (some i))
  let I := blockI n x y z
  let J := blockI n (a x) (a y) (fun i => a (z i))
  let w := x ^ (n+2) * y ^ (n+2)
  have he : I.map a = J := by
    simp [I, J, blockI, blockH, Ideal.map_span, Set.image_insert_eq]
  have hn : a w ∉ J := by
    rw [← he, ← IsLocalization.mk'_one (M := m.primeCompl) D w,
      IsLocalization.mk'_mem_map_algebraMap_iff]
    rintro ⟨s, hs, h⟩
    exact coeffSocle n s hs h
  have ha : ∀ r ∈ IsLocalRing.maximalIdeal D, r * a w ∈ J := by
    let f := a w • (LinearMap.id : D →ₗ[D] D)
    have goal : IsLocalRing.maximalIdeal D ≤ Submodule.comap f J := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal m D, Ideal.map_le_iff_le_comap]
      have hm : m = Ideal.span (Set.range X) := by
        let l : List (Var n) := Finset.univ.toList
        rw [show m = _ from (varsKer (K := K) l (by simp [l])).symm]
        unfold Ideal.ofList
        congr 1
        ext u
        simp [List.mem_map, l, Set.mem_range]
      rw [hm, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      change a w * a (X i) ∈ J
      rw [mul_comm]
      rcases i with _ | (_ | i)
      · change a x * a (x ^ (n+2) * y ^ (n+2)) ∈ J
        rw [map_mul, map_pow, ← mul_assoc, ← pow_succ']
        exact J.mul_mem_right _ (Ideal.subset_span (by simp))
      · change a y * a (x ^ (n+2) * y ^ (n+2)) ∈ J
        rw [map_mul, map_pow, map_pow, mul_left_comm, ← pow_succ']
        exact J.mul_mem_left _ (Ideal.subset_span (by simp))
      · rw [← map_mul, ← he]
        exact Ideal.mem_map_of_mem _ (killZ n x y z i)
    intro r hr
    rw [mul_comm]
    exact goal hr
  refine highOfSocle J (a w) hn ha (n+1) hgl ?_
  rw [varsPD (K := K) (σ := Var n) D]
  simp [Var, Nat.add_assoc]

end
end MO327031

/-! ## Projective dimension over polynomial rings and localizations -/

namespace MO327031
universe u
open CategoryTheory Function
open scoped TensorProduct Pointwise

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/proofs/mo-360590.lean#L830-L864 (via LTS Wiki)
lemma pd_flat_baseChange {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [Module.Flat R S] (n : ℕ) (M : ModuleCat.{u} R) [HasProjectiveDimensionLE M n] :
    HasProjectiveDimensionLE (ModuleCat.of S (S ⊗[R] M)) n := by
  induction n generalizing M with
  | zero =>
    have : Projective M := (projective_iff_hasProjectiveDimensionLE_zero M).mpr inferInstance
    have : Module.Projective R M := M.projective_of_module_projective
    exact (projective_iff_hasProjectiveDimensionLE_zero _).mp
      (ModuleCat.projective_of_categoryTheory_projective _)
  | succ n ih =>
    let P := M →₀ R
    let g : P →ₗ[R] M := Finsupp.linearCombination R id
    have hg : Surjective g := by
      intro m
      refine ⟨Finsupp.single m 1, ?_⟩
      change Finsupp.linearCombination R (id : M → M) (Finsupp.single m 1) = m
      rw [Finsupp.linearCombination_single]
      exact one_smul R m
    let K := LinearMap.ker g
    let f : K →ₗ[R] P := K.subtype
    have hf : Injective f := K.injective_subtype
    have hT := LinearMap.shortExact_shortComplexKer hg
    have hP : Projective (ModuleCat.of R P) := ModuleCat.projective_of_categoryTheory_projective _
    have hK : HasProjectiveDimensionLE (ModuleCat.of R K) n :=
      (hT.hasProjectiveDimensionLT_X₃_iff n hP).mp inferInstance
    let f' := f.baseChange S
    let g' := g.baseChange S
    have he' : Exact f' g' := by
      rw [LinearMap.exact_iff]
      exact Module.Flat.ker_lTensor_eq S S g
    let T' := ModuleCat.shortComplexOfCompEqZero f' g' he'.linearMap_comp_eq_zero
    have hT' : T'.ShortExact := ModuleCat.shortComplex_shortExact T' he'
      (Module.Flat.lTensor_preserves_injective_linearMap f hf) (LinearMap.lTensor_surjective S hg)
    have hP' : Projective T'.X₂ := ModuleCat.projective_of_categoryTheory_projective _
    exact (hT'.hasProjectiveDimensionLT_X₃_iff n hP').mpr (ih (ModuleCat.of R K))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/proofs/mo-360590.lean#L866-L972 (via LTS Wiki)
open Polynomial in
lemma pd_polynomial_succ {R : Type u} [CommRing R] (n : ℕ) (M : ModuleCat.{u} R[X])
    (h : ∀ N : ModuleCat.{u} R, HasProjectiveDimensionLE N n) :
    HasProjectiveDimensionLE M (n + 1) := by
  let : Module R M := Module.compHom M (algebraMap R R[X])
  let : IsScalarTower R R[X] M := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let P := PolynomialModule R M
  let e := PolynomialModule.polynomialTensorProductLEquivPolynomialModule R M
  let j : M →ₗ[R] P := PolynomialModule.lsingle R 0
  let Xₘ : M →ₗ[R] M := DistribSMul.toLinearMap R M (X : R[X])
  let E : P →ₗ[R[X]] M :=
    ((LinearMap.id : M →ₗ[R] M).liftBaseChange R[X]).comp e.symm.toLinearMap
  let B : P →ₗ[R[X]] P :=
    ((j.comp Xₘ).liftBaseChange R[X]).comp e.symm.toLinearMap
  let D : P →ₗ[R[X]] P := (X : R[X]) • LinearMap.id - B
  let σ := PolynomialModule.single R (M := M)
  have he0 (m : M) : e (1 ⊗ₜ[R] m) = σ 0 m := by
    change (j.liftBaseChange R[X]) (1 ⊗ₜ[R] m) = _
    rw [LinearMap.liftBaseChange_one_tmul]
    rfl
  have hσ (i : ℕ) (m : M) : σ i m = (X : R[X]) ^ i • σ 0 m := by
    simp [σ, X_pow_eq_monomial]
  have hE (i : ℕ) (m : M) : E (σ i m) = (X : R[X]) ^ i • m := by
    rw [hσ, map_smul, ← he0 m]
    simp [E]
  have hB (i : ℕ) (m : M) : B (σ i m) = σ i ((X : R[X]) • m) := by
    rw [hσ i m, map_smul, ← he0 m, hσ i ((X : R[X]) • m)]
    simp only [B, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      LinearMap.liftBaseChange_one_tmul]
    rfl
  have hD (i : ℕ) (m : M) : D (σ i m) = σ (i + 1) m - σ i ((X : R[X]) • m) := by
    change (X : R[X]) • σ i m - B (σ i m) = _
    rw [hB, ← monomial_one_one_eq_X]
    rw [show (monomial 1 (1 : R)) • σ i m = σ (i + 1) m by
      simp [σ, Nat.add_comm]]
  have hBD (p : P) (i : ℕ) :
      (D p).coeff (i + 1) = p.coeff i - (X : R[X]) • p.coeff (i + 1) := by
    induction p using PolynomialModule.induction_linear with
    | zero => simp
    | add p q hp hq =>
      rw [map_add D p q]
      change (D p).coeff (i + 1) + (D q).coeff (i + 1) =
        (p.coeff i + q.coeff i) - (X : R[X]) • (p.coeff (i + 1) + q.coeff (i + 1))
      rw [hp, hq, smul_add, add_sub_add_comm]
    | single j m =>
      change (D (σ j m)).coeff (i + 1) =
        (σ j m).coeff i - (X : R[X]) • (σ j m).coeff (i + 1)
      rw [hD]
      change (σ (j + 1) m).coeff (i + 1) - (σ j ((X : R[X]) • m)).coeff (i + 1) = _
      simp [σ, Finsupp.single_apply, smul_ite]
  have hd : Injective D := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro p hp
    change D p = 0 at hp
    by_contra hn
    have hs : p.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr
      (fun e ↦ hn (PolynomialModule.coeff_eq_zero.mp e))
    let i := p.coeff.support.max' hs
    have hi : p.coeff i ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ _)
    have hz : p.coeff (i + 1) = 0 := Finsupp.notMem_support_iff.mp
      (fun hmem ↦ (Nat.not_succ_le_self i) (Finset.le_max' _ _ hmem))
    have heq := hBD p i
    rw [hp, hz] at heq
    exact hi (by simpa using heq.symm)
  have hEs (i : ℕ) (m : M) : E (σ (i + 1) m) = E (σ i ((X : R[X]) • m)) := by
    rw [hE, hE, pow_succ, mul_smul]
  have hzero (p : P) : E (D p) = 0 := by
    induction p using PolynomialModule.induction_linear with
    | zero => simp
    | add p q hp hq => simp [hp, hq]
    | single i m =>
      change E (D (σ i m)) = 0
      rw [hD, map_sub, hEs, sub_self]
  have hrel (i : ℕ) (m : M) :
      σ i m - σ 0 (E (σ i m)) ∈ LinearMap.range D := by
    induction i generalizing m with
    | zero => simp [hE]
    | succ i ih =>
      rw [hEs]
      have hr : D (σ i m) ∈ LinearMap.range D := ⟨_, rfl⟩
      have hh := add_mem hr (ih ((X : R[X]) • m))
      rwa [hD, sub_add_sub_cancel] at hh
  have hall (p : P) : p - σ 0 (E p) ∈ LinearMap.range D := by
    induction p using PolynomialModule.induction_linear with
    | zero => simp [σ]
    | add p q hp hq =>
      simpa only [map_add, σ, PolynomialModule.single_add, ← add_sub_add_comm] using add_mem hp hq
    | single i m => exact hrel i m
  have hex : Exact D E := by
    intro p
    constructor
    · intro hp
      simpa [hp, σ] using hall p
    · rintro ⟨q, rfl⟩
      exact hzero q
  have he : Surjective E := fun m ↦ ⟨σ 0 m, by simp [hE]⟩
  let T := ModuleCat.shortComplexOfCompEqZero D E hex.linearMap_comp_eq_zero
  have ht : T.ShortExact := ModuleCat.shortComplex_shortExact T hex hd he
  have hM : HasProjectiveDimensionLE (ModuleCat.of R M) n := h _
  have hT : HasProjectiveDimensionLE (ModuleCat.of R[X] (R[X] ⊗[R] M)) n :=
    pd_flat_baseChange n (ModuleCat.of R M)
  have hP : HasProjectiveDimensionLE (ModuleCat.of R[X] P) n :=
    ModuleCat.hasProjectiveDimensionLE_of_linearEquiv
      (M := ModuleCat.of R[X] (R[X] ⊗[R] M)) e n
  exact ht.hasProjectiveDimensionLT_X₃ (n + 1) hP
    (hasProjectiveDimensionLT_of_ge _ (n + 1) _ (Nat.le_succ _))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/proofs/mo-360590.lean#L974-L986 (via LTS Wiki)
lemma pd_all_of_ringEquiv {R S : Type u} [CommRing R] [CommRing S]
    (e : R ≃+* S) (n : ℕ) (h : ∀ N : ModuleCat.{u} S, HasProjectiveDimensionLE N n)
    (M : ModuleCat.{u} R) : HasProjectiveDimensionLE M n := by
  let : Module S M := Module.compHom M (e.symm : S →+* R)
  let N := ModuleCat.of S M
  let := RingHomInvPair.of_ringEquiv e
  let := RingHomInvPair.of_ringEquiv_symm e
  let w : N ≃ₛₗ[(e.symm : S →+* R)] M :=
    { Equiv.refl M with
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have : HasProjectiveDimensionLE N n := h N
  exact ModuleCat.hasProjectiveDimensionLE_of_semiLinearEquiv (M := N) (N := M) e.symm w n

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/proofs/mo-360590.lean#L988-L1000 (via LTS Wiki)
lemma globalPoly {K : Type} [Field K] (n : ℕ) (M : ModuleCat.{0} (MvPolynomial (Fin n) K)) :
    HasProjectiveDimensionLE M n := by
  induction n with
  | zero =>
    apply pd_all_of_ringEquiv (MvPolynomial.isEmptyAlgEquiv K (Fin 0)).toRingEquiv 0 _ M
    intro N
    rw [← projective_iff_hasProjectiveDimensionLE_zero, ← IsProjective.iff_projective]
    exact Module.Projective.of_free
  | succ n ih =>
    apply pd_all_of_ringEquiv (MvPolynomial.finSuccEquiv K n).toRingEquiv (n+1) _ M
    exact fun N => pd_polynomial_succ n N ih

lemma globalLoc {R : Type} [CommRing R] (S : Submonoid R) (D : Type)
    [CommRing D] [Algebra R D] [IsLocalization S D] (n : ℕ)
    (h : ∀ M : ModuleCat.{0} R, HasProjectiveDimensionLE M n)
    (N : ModuleCat.{0} D) : HasProjectiveDimensionLE N n := by
  let _ := Module.compHom N (algebraMap R D)
  let _ : IsScalarTower R D N := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have := h (ModuleCat.of R N)
  have : Module.Flat R D := IsLocalization.flat D S
  have : HasProjectiveDimensionLE (ModuleCat.of D (D ⊗[R] N)) n :=
    pd_flat_baseChange n (ModuleCat.of R N)
  exact ModuleCat.hasProjectiveDimensionLE_of_linearEquiv
    (M := ModuleCat.of D (D ⊗[R] N)) (N := N) (IsLocalization.moduleLid S D N) n

lemma globalVars {K σ : Type} [Field K] [Fintype σ] (S : Submonoid (MvPolynomial σ K))
    (D : Type) [CommRing D] [Algebra (MvPolynomial σ K) D] [IsLocalization S D]
    (M : ModuleCat.{0} D) : HasProjectiveDimensionLE M (Fintype.card σ) := by
  apply globalLoc S D (Fintype.card σ) _ M
  intro N
  exact pd_all_of_ringEquiv
    (MvPolynomial.renameEquiv K (Fintype.equivFin σ)).toRingEquiv _ (globalPoly _) N

end MO327031

/-! ## The lower bound at the origin -/

namespace MO327031

open CategoryTheory MvPolynomial

noncomputable def origin (K : Type) [Field K] (σ : Type) : Ideal (MvPolynomial σ K) :=
  RingHom.ker (constantCoeff : MvPolynomial σ K →+* K)

instance originPrime {K : Type} [Field K] {σ : Type} : (origin K σ).IsPrime :=
  RingHom.ker_isPrime _

abbrev LocalVars (K : Type) [Field K] (n : ℕ) := Localization.AtPrime (origin K (Var n))

theorem unboundedTriple (K : Type) [Field K] (n : ℕ) :
    let D := LocalVars K n
    let a := algebraMap (MvPolynomial (Var n) K) D
    ¬ HasProjectiveDimensionLE (ModuleCat.of D
      ↥(blockI n (a (X none)) (a (X (some none))) (fun i => a (X (some (some i)))))) (n+1) := by
  let D := LocalVars K n
  have hl : IsLocalization.AtPrime D (RingHom.ker (constantCoeff :
      MvPolynomial (Var n) K →+* K)) :=
    (inferInstance : IsLocalization.AtPrime D (origin K (Var n)))
  apply highBlock (K := K)
  intro M
  simpa only [Var, Fintype.card_option, Fintype.card_fin, Nat.add_assoc] using
    globalVars (origin K (Var n)).primeCompl D M

end MO327031

/-! ## Exact sequences, telescopes and restriction of scalars -/

namespace MO327031

open CategoryTheory

abbrev Bound (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ) :=
  HasProjectiveDimensionLE (ModuleCat.of R M) n

section
variable {R : Type} [CommRing R]
variable {M N X : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup X]
  [Module R M] [Module R N] [Module R X] {n d : ℕ}

lemma boundEquiv (e : M ≃ₗ[R] N) (h : Bound R M n) : Bound R N n :=
  ModuleCat.hasProjectiveDimensionLE_of_linearEquiv
    (M := ModuleCat.of R M) (N := ModuleCat.of R N) e n

lemma boundRetract (i : M →ₗ[R] N) (r : N →ₗ[R] M) (h : ∀ x, r (i x) = x)
    (hn : Bound R N n) : Bound R M n := by
  let t : Retract (ModuleCat.of R M) (ModuleCat.of R N) :=
    { i := ModuleCat.ofHom i
      r := ModuleCat.ofHom r
      retract := ModuleCat.hom_ext (LinearMap.ext h) }
  exact t.hasProjectiveDimensionLT (n+1)

lemma boundRaise (h : Bound R M n) (hn : n ≤ d) : Bound R M d :=
  hasProjectiveDimensionLT_of_ge (ModuleCat.of R M) (n+1) (d+1) (Nat.succ_le_succ hn)

lemma boundFree (R M : Type) [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Free R M] (n : ℕ) : Bound R M n := by
  exact boundRaise (n := 0) (projective_iff_hasProjectiveDimensionLT_one.mp
    ((IsProjective.iff_projective _).mp Module.Projective.of_free)) (Nat.zero_le n)

lemma boundMid (f : M →ₗ[R] N) (g : N →ₗ[R] X)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (he : ∀ x, g x = 0 ↔ ∃ y, f y = x) (hm : Bound R M n)
    (hx : Bound R X n) : Bound R N n := by
  have hh : Function.Exact f g := he
  let C := ModuleCat.shortComplexOfCompEqZero f g hh.linearMap_comp_eq_zero
  have hc : C.ShortExact := ModuleCat.shortComplex_shortExact C hh hf hg
  exact hc.hasProjectiveDimensionLT_X₂ (n+1) hm hx

lemma boundLast (f : M →ₗ[R] N) (g : N →ₗ[R] X)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (he : Function.Exact f g) (hm : Bound R M n)
    (hn : Bound R N (n+1)) : Bound R X (n+1) := by
  let C := ModuleCat.shortComplexOfCompEqZero f g he.linearMap_comp_eq_zero
  have hc : C.ShortExact := ModuleCat.shortComplex_shortExact C he hf hg
  exact hc.hasProjectiveDimensionLT_X₃ (n+1) hm hn

lemma boundProd (hm : Bound R M n) (hn : Bound R N n) : Bound R (M × N) n := by
  refine boundMid (LinearMap.inl R M N) (LinearMap.snd R M N) (by simp [Function.Injective])
    (fun y => ⟨(0,y), rfl⟩) ?_ hm hn
  rintro ⟨x,y⟩
  simp [eq_comm]

lemma boundFinsuppStep (ι : Type) (f : (M →₀ R) →ₗ[R] M) (u : X →ₗ[R] M →₀ R)
    (hf : Function.Surjective f) (hu : Function.Injective u) (hex : Function.Exact u f)
    (hk : Bound R (ι →₀ X) n) : Bound R (ι →₀ M) (n+1) := by
    classical
    let g : (ι →₀ M →₀ R) →ₗ[R] (ι →₀ M) := Finsupp.mapRange.linearMap f
    let j : (ι →₀ X) →ₗ[R] (ι →₀ M →₀ R) := Finsupp.mapRange.linearMap u
    have hg : Function.Surjective g := Finsupp.mapRange_surjective f (map_zero f) hf
    have hj : Function.Injective j :=
      Finsupp.mapRange_injective _ (map_zero u) hu
    have he : Function.Exact j g := by
      rw [LinearMap.exact_iff]
      unfold g j
      rw [Finsupp.range_mapRange_linearMap u (LinearMap.ker_eq_bot.mpr hu), (LinearMap.exact_iff.mp hex).symm,
        Finsupp.ker_mapRange]
    exact boundLast (M := ι →₀ X) (N := ι →₀ M →₀ R)
      j g hj hg he hk (boundFree R (ι →₀ M →₀ R) (n+1))

lemma boundFinsupp (ι : Type) (h : Bound R M n) : Bound R (ι →₀ M) n := by
  classical
  induction n generalizing M with
  | zero =>
    have := (IsProjective.iff_projective M).mpr
      (projective_iff_hasProjectiveDimensionLT_one.mpr h)
    unfold Bound
    rw [← projective_iff_hasProjectiveDimensionLE_zero, ← IsProjective.iff_projective]
    exact Module.Projective.of_equiv' (finsuppLequivDFinsupp R).symm
  | succ n ih =>
    let f := Finsupp.linearCombination R (id : M → M)
    have hf : Function.Surjective f := Finsupp.linearCombination_surjective R Function.surjective_id
    have hk : Bound R ↥f.ker n :=
      ((LinearMap.shortExact_shortComplexKer hf).hasProjectiveDimensionLT_X₃_iff n
        (by infer_instance)).mp h
    exact boundFinsuppStep ι f f.ker.subtype hf f.ker.injective_subtype
      (LinearMap.exact_iff.mpr (Submodule.range_subtype _).symm) (ih hk)
end

section
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

lemma telescope (u : ℕ → M) (a : ℕ → R) (hu : ∀ n, a n • u (n+1) = u n)
    (hm : ∀ n (c : R), c • u n = 0 → c = 0)
    (hc : ∀ m : M, ∃ (n : ℕ) (c : R), c • u n = m) : Bound R M 1 := by
  let g := Finsupp.linearCombination R u
  let e : ℕ → (ℕ →₀ R) := fun n => Finsupp.single n 1
  let f := Finsupp.linearCombination R (fun i => e i - a i • e (i+1))
  have fg : ∀ x, g (f x) = 0 := by
    intro x
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [hx, hy]
    | single i b => simp [f, e, g, Finsupp.linearCombination_single, hu]
  have ff (x : ℕ →₀ R) : (f x) 0 = x 0 ∧
      ∀ n, (f x) (n+1) = x (n+1) - x n * a n := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add, Finsupp.add_apply, hx.1, hy.1, hx.2, hy.2]
      exact ⟨trivial, fun n => by ring⟩
    | single i b =>
      constructor
      · simp [f, e, Finsupp.linearCombination_single, Finsupp.single_apply, mul_ite]
      · intro n
        by_cases hi : i = n
        · subst i
          simp [f, e, Finsupp.linearCombination_single]
        · simp [f, e, Finsupp.linearCombination_single, Finsupp.single_apply, hi, mul_ite]
  have hf : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    ext i
    induction i with
    | zero => simpa [hx] using (ff x).1.symm
    | succ i ih => simpa [hx, ih] using ((ff x).2 i).symm
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨i,c,rfl⟩ := hc y
    exact ⟨Finsupp.single i c, Finsupp.linearCombination_single _ _ _⟩
  let q := f.range.mkQ
  have shift (i : ℕ) : q (e i) = a i • q (e (i+1)) := by
    have ht : q (f (e i)) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨_,rfl⟩
    have hd : f (e i) = e i - a i • e (i+1) := by
      change f (Finsupp.single i 1) = _
      rw [Finsupp.linearCombination_single, one_smul]
    rw [hd, map_sub, map_smul, sub_eq_zero] at ht
    exact ht
  have rep (x : ℕ →₀ R) : ∀ᶠ i in Filter.atTop, ∃ c : R, q x = c • q (e i) := by
    induction x using Finsupp.induction_linear with
    | zero => exact Filter.Eventually.of_forall fun i => ⟨0, by simp⟩
    | add x y hx hy =>
      filter_upwards [hx,hy] with i hi hj
      obtain ⟨b,hb⟩ := hi
      obtain ⟨c,hc'⟩ := hj
      exact ⟨b+c, by rw [map_add, hb, hc', add_smul]⟩
    | single i b =>
      filter_upwards [Filter.eventually_ge_atTop i] with j hj
      induction j, hj using Nat.le_induction with
      | base =>
        have : Finsupp.single i b = b • e i := by simp [e]
        exact ⟨b, by rw [this, map_smul]⟩
      | succ j _ ih =>
        obtain ⟨c,hc'⟩ := ih
        exact ⟨c*a j, by rw [hc', shift j, mul_smul]⟩
  have he : Function.Exact f g := by
    intro x
    constructor
    · intro hx
      obtain ⟨i,c,hci⟩ := (rep x).exists
      have hmem : x - c • e i ∈ f.range := by
        rw [← Submodule.Quotient.mk_eq_zero]
        change q (x - c • e i) = 0
        rw [map_sub, map_smul, hci, sub_self]
      obtain ⟨y,hy⟩ := hmem
      have ht := fg y
      rw [hy, map_sub, hx, map_smul, zero_sub, neg_eq_zero] at ht
      have heq : g (e i) = u i := by simp [g, e, Finsupp.linearCombination_single]
      rw [heq] at ht
      rw [hm i c ht, zero_smul, sub_zero] at hy
      exact ⟨y,hy⟩
    · rintro ⟨y,rfl⟩
      exact fg y
  let C := ModuleCat.shortComplexOfCompEqZero f g he.linearMap_comp_eq_zero
  have hs : C.ShortExact := ModuleCat.shortComplex_shortExact C he hf hg
  exact hs.hasProjectiveDimensionLT_X₃ 1 (boundFree R (ℕ →₀ R) 0) (boundFree R (ℕ →₀ R) 1)

end
section

variable {R S : Type} [CommRing R] [CommRing S]
theorem transferBound (p : R →+* S) (d : ℕ)
    (hf : ∀ ι : Type, letI := Module.compHom (ι →₀ S) p;
                       HasProjectiveDimensionLE (ModuleCat.of R (ι →₀ S)) d)
    (N : Type) [AddCommGroup N] [Module S N] (n : ℕ)
    (h : HasProjectiveDimensionLE (ModuleCat.of S N) n) :
    letI := Module.compHom N p
    HasProjectiveDimensionLE (ModuleCat.of R N) (d + n) := by
  induction n generalizing N with
  | zero =>
    let _ := Module.compHom N p
    let _ := Module.compHom (N →₀ S) p
    have hP := (IsProjective.iff_projective N).mpr
      (projective_iff_hasProjectiveDimensionLT_one.mpr h)
    obtain ⟨s, hs⟩ := Module.projective_def'.mp hP
    let f := Finsupp.linearCombination S (id : N → N)
    let i : N →ₗ[R] (N →₀ S) :=
      { toFun := s
        map_add' := map_add s
        map_smul' := fun r x => map_smul s (p r) x }
    let g : (N →₀ S) →ₗ[R] N :=
      { toFun := f
        map_add' := map_add f
        map_smul' := fun r x => map_smul f (p r) x }
    let t : Retract (ModuleCat.of R N) (ModuleCat.of R (N →₀ S)) :=
      { i := ModuleCat.ofHom i
        r := ModuleCat.ofHom g
        retract := ModuleCat.hom_ext (LinearMap.ext fun x => DFunLike.congr_fun hs x) }
    have : HasProjectiveDimensionLE (ModuleCat.of R (N →₀ S)) d := hf N
    exact t.hasProjectiveDimensionLT (d+1)
  | succ n ih =>
    let _ := Module.compHom N p
    let _ := Module.compHom (N →₀ S) p
    let f := Finsupp.linearCombination S (id : N → N)
    have fs : Function.Surjective f := Finsupp.linearCombination_surjective S Function.surjective_id
    let g : (N →₀ S) →ₗ[R] N :=
      { toFun := f
        map_add' := map_add f
        map_smul' := fun r x => map_smul f (p r) x }
    have hx : HasProjectiveDimensionLE (ModuleCat.of S ↥f.ker) n :=
      ((LinearMap.shortExact_shortComplexKer fs).hasProjectiveDimensionLT_X₃_iff n
        (by infer_instance)).mp h
    have hy : HasProjectiveDimensionLE (ModuleCat.of R ↥g.ker) (d+n) := ih _ hx
    have hu : HasProjectiveDimensionLE (ModuleCat.of R (N →₀ S)) d := hf N
    exact (LinearMap.shortExact_shortComplexKer (f := g) fs).hasProjectiveDimensionLT_X₃
      (d+n+1) hy (hasProjectiveDimensionLT_of_ge (ModuleCat.of R (N →₀ S))
        (d+1) (d+n+1+1) (by omega))

theorem restrictBound (p : R →+* S) {d n : ℕ}
    (hd : letI := Module.compHom S p; Bound R S d)
    {N : Type} [AddCommGroup N] [Module S N] (h : Bound S N n) :
    letI := Module.compHom N p; Bound R N (d+n) := by
  apply transferBound p d _ N n h
  intro ι
  let _ := Module.compHom S p
  let _ := Module.compHom (ι →₀ S) p
  exact boundFinsupp ι hd

end

end MO327031

/-! ## Fraction fields of countable domains -/

namespace MO327031
open CategoryTheory

theorem fractionBound (D K : Type) [CommRing D] [IsDomain D] [Countable D]
    [Field K] [Algebra D K] [IsFractionRing D K] : Bound D K 1 := by
  classical
  obtain ⟨e,he⟩ := exists_surjective_nat ↥(nonZeroDivisors D)
  let a := fun n => (e n : D)
  let b (n : ℕ) := ∏ i ∈ Finset.range n, a i
  let g := algebraMap D K
  have ha (n : ℕ) : a n ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp (e n).property
  have hb (n : ℕ) : g (b n) ≠ 0 := fun h =>
    (Finset.prod_ne_zero_iff.mpr (fun i _ => ha i) : b n ≠ 0)
      (IsFractionRing.injective D K (h.trans (map_zero g).symm))
  have hag (n : ℕ) : g (a n) ≠ 0 := fun h =>
    ha n (IsFractionRing.injective D K (h.trans (map_zero g).symm))
  apply telescope (fun n => (g (b n))⁻¹) a
  · intro n
    rw [Algebra.smul_def]
    change g (a n) * (g (b (n+1)))⁻¹ = _
    rw [show b (n+1) = b n * a n from Finset.prod_range_succ a n,
      map_mul, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (hag n), one_mul]
  · intro n c h
    rw [Algebra.smul_def] at h
    change g c * (g (b n))⁻¹ = 0 at h
    exact IsFractionRing.injective D K (((mul_eq_zero.mp h).resolve_right
      (inv_ne_zero (hb n))).trans (map_zero g).symm)
  · intro z
    obtain ⟨x,y,hy,rfl⟩ := IsFractionRing.div_surjective D z
    obtain ⟨i,hi⟩ := he ⟨y,hy⟩
    have hyi : a i = y := congrArg Subtype.val hi
    refine ⟨i+1, x * b i, ?_⟩
    rw [Algebra.smul_def]
    change g (x * b i) * (g (b (i+1)))⁻¹ = g x / g y
    rw [show b (i+1) = b i * a i from Finset.prod_range_succ a i, ← hyi, map_mul,
      map_mul, mul_inv_rev, div_eq_mul_inv]
    calc
      _ = g x * (g (a i))⁻¹ * (g (b i) * (g (b i))⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (hb i), mul_one]

theorem vectorBound (D K : Type) [CommRing D] [IsDomain D] [Countable D]
    [Field K] [Algebra D K] [IsFractionRing D K]
    (M : Type) [AddCommGroup M] [Module K M] [Module D M] [IsScalarTower D K M] :
    Bound D M 1 := by
  let e := (Module.Free.chooseBasis K M).repr.symm.restrictScalars D
  exact boundEquiv e (boundFinsupp _ (fractionBound D K))

end MO327031

/-! ## Nonnegative Hahn series and their residues -/

namespace MO327031

open HahnSeries

noncomputable def seriesRing (K : Type) [Field K] : Subring (HahnSeries ℚ K) where
  carrier := {z | 0 ≤ z.orderTop}
  zero_mem' := by simp
  one_mem' := by simp
  add_mem' := fun {x y} hx hy => by
    change 0 ≤ (x + y).orderTop
    exact le_trans (le_min hx hy) min_orderTop_le_orderTop_add
  neg_mem' := fun {x} hx => by change 0 ≤ (-x).orderTop; rwa [orderTop_neg]
  mul_mem' := fun {x y} hx hy => by
    change 0 ≤ (x*y).orderTop
    rw [orderTop_mul]
    exact add_nonneg hx hy

abbrev Series (K : Type) [Field K] := ↥(seriesRing K)

section
variable {K : Type} [Field K]

lemma orderBound (x : Series K) : 0 ≤ x.val.orderTop := x.property

lemma orderStrict (x : Series K) :
    0 < x.val.orderTop ↔ x.val.coeff 0 = 0 := by
  constructor
  · exact fun h => coeff_eq_zero_of_lt_orderTop h
  · intro h
    by_contra! he
    have ho := le_antisymm (orderBound x) he
    by_cases hx : x.val = 0
    · simp [hx] at ho
    · have h0 : x.val.order = 0 :=
        WithTop.coe_eq_coe.mp ((order_eq_orderTop_of_ne_zero hx).trans ho.symm)
      exact (coeff_order_eq_zero.not.mpr hx) (h0.symm ▸ h)

lemma seriesMult (x y : Series K) :
    (x.val*y.val).coeff 0 = x.val.coeff 0 * y.val.coeff 0 := by
  rcases (orderBound x).eq_or_lt with hx | hx
  · rcases (orderBound y).eq_or_lt with hy | hy
    · have hz (z : Series K) (h : 0 = z.val.orderTop) : z.val.order = 0 := by
        have hn : z.val ≠ 0 := by intro h'; simp [h'] at h
        exact WithTop.coe_eq_coe.mp ((order_eq_orderTop_of_ne_zero hn).trans h.symm)
      simpa only [leadingCoeff_eq, hz x hx, hz y hy, add_zero] using
        coeff_mul_order_add_order x.val y.val
    · rw [(orderStrict y).mp hy, mul_zero]
      apply coeff_eq_zero_of_lt_orderTop
      rw [orderTop_mul, ← hx, zero_add]
      exact hy
  · rw [(orderStrict x).mp hx, zero_mul]
    apply coeff_eq_zero_of_lt_orderTop
    rw [orderTop_mul]
    exact add_pos_of_pos_of_nonneg hx (orderBound y)

noncomputable def residue (K : Type) [Field K] : Series K →+* K where
  toFun x := x.val.coeff 0
  map_zero' := by simp
  map_one' := by simp
  map_add' _ _ := coeff_add
  map_mul' := seriesMult

noncomputable def constS (K : Type) [Field K] : K →+* Series K :=
  (C : K →+* HahnSeries ℚ K).codRestrict (seriesRing K) fun x => by
    change 0 ≤ (C x : HahnSeries ℚ K).orderTop
    by_cases h : x = 0
    · simp [h]
    rw [C_apply, orderTop_single h]
    exact le_rfl

@[simp] lemma resConst (x : K) : residue K (constS K x) = x := by
  change (single (0 : ℚ) x : HahnSeries ℚ K).coeff 0 = x
  simp

lemma seriesCancel {x y : HahnSeries ℚ K} (hx : x ≠ 0) (hle : x.orderTop ≤ y.orderTop) :
    0 ≤ (y / x).orderTop := by
  by_contra! h
  have hl := WithTop.add_lt_add_left (orderTop_ne_top.mpr hx) h
  rw [← orderTop_mul, mul_div_cancel₀ _ hx, add_zero] at hl
  exact hl.not_ge hle

lemma seriesDvd {x y : Series K} (hle : x.val.orderTop ≤ y.val.orderTop) : x ∣ y := by
  by_cases h : x.val = 0
  · rw [h, orderTop_zero, top_le_iff, orderTop_eq_top] at hle
    rw [show y = 0 from Subtype.ext hle]
    exact dvd_zero _
  exact ⟨⟨y.val / x.val, seriesCancel h hle⟩, Subtype.ext (mul_div_cancel₀ _ h).symm⟩

lemma unitSeries (x : Series K) (h : residue K x ≠ 0) : IsUnit x := by
  apply isUnit_of_dvd_one
  apply seriesDvd
  rw [show (1 : Series K).val = 1 from rfl, orderTop_one]
  exact le_of_not_gt (fun hh => h ((orderStrict x).mp hh))

noncomputable def monoS (K : Type) [Field K] (r : ℚ) (hr : 0 ≤ r) : Series K :=
  ⟨single r 1, by
    change 0 ≤ (single r (1 : K)).orderTop
    rw [orderTop_single one_ne_zero]
    exact WithTop.coe_le_coe.mpr hr⟩

@[simp] lemma monoOrder (r : ℚ) (hr : 0 ≤ r) :
    (monoS K r hr).val.orderTop = ↑r := orderTop_single one_ne_zero

lemma monoNe (r : ℚ) (hr : 0 ≤ r) : monoS K r hr ≠ 0 := by
  intro h
  have hh := monoOrder (K := K) r hr
  rw [h] at hh
  change (0 : HahnSeries ℚ K).orderTop = _ at hh
  simp at hh

lemma monoRes (r : ℚ) (hr : 0 < r) : residue K (monoS K r hr.le) = 0 := by
  apply (orderStrict (monoS K r hr.le)).mp
  rw [monoOrder]
  exact WithTop.coe_lt_coe.mpr hr

lemma divPos {x y : Series K} (h : x.val.orderTop < y.val.orderTop) :
    ∃ z : Series K, residue K z = 0 ∧ x*z = y := by
  obtain ⟨z,rfl⟩ := seriesDvd h.le
  refine ⟨z, (orderStrict z).mp ?_, rfl⟩
  change x.val.orderTop < (x.val * z.val).orderTop at h
  rw [orderTop_mul] at h
  by_contra! hz
  exact h.not_ge (by simpa using add_le_add_right hz x.val.orderTop)

def epsS (n : ℕ) : ℚ := 1 / ((n : ℚ) + 1)

lemma epsPos (n : ℕ) : 0 < epsS n := by unfold epsS; positivity

lemma epsLt (n : ℕ) : epsS (n+1) < epsS n := by
  unfold epsS
  apply one_div_lt_one_div_of_lt (by positivity)
  push_cast
  linarith

lemma tiny (x y : Series K) (hx : residue K x = 0) (hy : residue K y = 0) :
    ∃ n, (epsS n : WithTop ℚ) < x.val.orderTop ∧ (epsS n : WithTop ℚ) < y.val.orderTop := by
  have h := lt_min ((orderStrict x).mpr hx) ((orderStrict y).mpr hy)
  suffices ∃ n, (epsS n : WithTop ℚ) < min x.val.orderTop y.val.orderTop by
    simpa only [lt_min_iff] using this
  generalize min x.val.orderTop y.val.orderTop = k at *
  cases k with
  | top => exact ⟨0, WithTop.coe_lt_top _⟩
  | coe r =>
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (show 0 < r from WithTop.coe_lt_coe.mp h)
    exact ⟨n, WithTop.coe_lt_coe.mpr hn⟩

end
end MO327031

/-! ## Pairs of series with equal constant terms in D -/

namespace MO327031

open CategoryTheory

section
variable (D K : Type) [CommRing D] [IsDomain D] [Field K] [Algebra D K] [IsFractionRing D K]

noncomputable def pairRing : Subring (Series K × Series K) where
  carrier := {x | ∃ d : D, residue K x.1 = algebraMap D K d ∧ residue K x.2 = algebraMap D K d}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨1, by simp⟩
  add_mem' := by
    rintro x y ⟨a,h₁,h₂⟩ ⟨b,h₃,h₄⟩
    exact ⟨a+b, by simp [h₁,h₂,h₃,h₄]⟩
  neg_mem' := by
    rintro x ⟨a,h₁,h₂⟩
    exact ⟨-a, by simp [h₁,h₂]⟩
  mul_mem' := by
    rintro x y ⟨a,h₁,h₂⟩ ⟨b,h₃,h₄⟩
    exact ⟨a*b, by simp [h₁,h₂,h₃,h₄]⟩

abbrev PairR := ↥(pairRing D K)

noncomputable def inc : D →+* PairR D K :=
  let i := (constS K).comp (algebraMap D K)
  (i.prod i).codRestrict (pairRing D K) fun d => ⟨d, by simp [i]⟩

lemma residuePair (x : PairR D K) :
    ∃ d : D, residue K x.val.1 = algebraMap D K d ∧ residue K x.val.2 = algebraMap D K d :=
  x.property

noncomputable def red : PairR D K →+* D where
  toFun x := (residuePair D K x).choose
  map_zero' := IsFractionRing.injective D K (by
    rw [← (residuePair D K 0).choose_spec.1]; simp)
  map_one' := IsFractionRing.injective D K (by
    rw [← (residuePair D K 1).choose_spec.1]; simp)
  map_mul' x y := IsFractionRing.injective D K (by
    rw [← (residuePair D K (x*y)).choose_spec.1, map_mul,
      ← (residuePair D K x).choose_spec.1, ← (residuePair D K y).choose_spec.1]
    exact map_mul (residue K) x.val.1 y.val.1)
  map_add' x y := IsFractionRing.injective D K (by
    rw [← (residuePair D K (x+y)).choose_spec.1, map_add,
      ← (residuePair D K x).choose_spec.1, ← (residuePair D K y).choose_spec.1]
    exact map_add (residue K) x.val.1 y.val.1)

lemma redFst (x : PairR D K) : residue K x.val.1 = algebraMap D K (red D K x) :=
  (residuePair D K x).choose_spec.1

lemma redSnd (x : PairR D K) : residue K x.val.2 = algebraMap D K (red D K x) :=
  (residuePair D K x).choose_spec.2

@[simp] lemma redInc (d : D) : red D K (inc D K d) = d := by
  apply IsFractionRing.injective D K
  rw [← redFst]
  exact resConst _

lemma pairPos {x y : Series K} (hx : residue K x = 0) (hy : residue K y = 0) :
    (x,y) ∈ pairRing D K := ⟨0, by simpa using And.intro hx hy⟩

lemma redZero (x : PairR D K) : red D K x = 0 ↔ residue K x.val.1 = 0 := by
  rw [redFst, map_eq_zero_iff _ (IsFractionRing.injective D K)]

noncomputable def up (n : ℕ) : PairR D K :=
  let u := monoS K (epsS n) (epsPos n).le
  ⟨(u,u), pairPos D K (monoRes _ (epsPos n)) (monoRes _ (epsPos n))⟩

lemma upKer (n : ℕ) : up D K n ∈ RingHom.ker (red D K) :=
  (redZero D K _).mpr (monoRes _ (epsPos n))

lemma upRegular (n : ℕ) (a : PairR D K) (h : a * up D K n = 0) : a = 0 := by
  let u := monoS K (epsS n) (epsPos n).le
  have hn : u ≠ 0 := monoNe _ _
  have hf : a.val.1 * u = 0 := congrArg (fun t : PairR D K => t.val.1) h
  have hs : a.val.2 * u = 0 := congrArg (fun t : PairR D K => t.val.2) h
  exact Subtype.ext (Prod.ext ((mul_eq_zero.mp hf).resolve_right hn) ((mul_eq_zero.mp hs).resolve_right hn))

lemma upStep (n : ℕ) : ∃ a : PairR D K, a * up D K (n+1) = up D K n := by
  obtain ⟨z,hz,he⟩ := divPos (x := monoS K (epsS (n+1)) (epsPos _).le)
    (y := monoS K (epsS n) (epsPos _).le) (by rw [monoOrder, monoOrder]; exact WithTop.coe_lt_coe.mpr (epsLt n))
  exact ⟨⟨(z,z),pairPos D K hz hz⟩, by rw [mul_comm]; exact Subtype.ext (Prod.ext he he)⟩

lemma upCover (x : PairR D K) (hx : red D K x = 0) :
    ∃ (n : ℕ) (a : PairR D K), a * up D K n = x := by
  obtain ⟨n,hf,hs⟩ := tiny x.val.1 x.val.2 (by rw [redFst, hx, map_zero]) (by rw [redSnd, hx, map_zero])
  let u := monoS K (epsS n) (epsPos n).le
  obtain ⟨z,hz,he⟩ := divPos (x := u) (y := x.val.1) (by rw [monoOrder]; exact hf)
  obtain ⟨w,hw,he'⟩ := divPos (x := u) (y := x.val.2) (by rw [monoOrder]; exact hs)
  exact ⟨n, ⟨(z,w),pairPos D K hz hw⟩, by rw [mul_comm]; exact Subtype.ext (Prod.ext he he')⟩

lemma kerBound : Bound (PairR D K) ↥(RingHom.ker (red D K)) 1 := by
  let u (n : ℕ) : RingHom.ker (red D K) := ⟨up D K n, upKer D K n⟩
  choose a ha using upStep D K
  apply telescope u a
  · exact fun n => Subtype.ext (ha n)
  · exact fun n c h => upRegular D K n c (congrArg Subtype.val h)
  · intro x
    obtain ⟨n,c,h⟩ := upCover D K x.val x.property
    exact ⟨n,c,Subtype.ext h⟩

lemma residueBound :
    letI := Module.compHom D (red D K)
    Bound (PairR D K) D 2 := by
  let _ := Module.compHom D (red D K)
  let f : PairR D K →ₗ[PairR D K] D :=
    { toFun := red D K, map_add' := map_add _, map_smul' := map_mul _ }
  have h : Function.Surjective f := fun d => ⟨inc D K d, redInc D K d⟩
  have hk : Bound (PairR D K) ↥f.ker 1 := kerBound D K
  exact (LinearMap.shortExact_shortComplexKer h).hasProjectiveDimensionLT_X₃ 2 hk
    (boundFree (PairR D K) (PairR D K) 2)

end

section
variable (D K : Type) [CommRing D] [IsDomain D] [Field K] [Algebra D K] [IsFractionRing D K]

theorem pairBound [Countable D] :
    letI := Module.compHom (PairR D K) (inc D K)
    Bound D (PairR D K) 1 := by
  let _ := Module.compHom (PairR D K) (inc D K)
  let _ := Module.compHom (Series K) (constS K)
  let H : Submodule K (Series K) :=
    { carrier := {x | residue K x = 0}
      zero_mem' := map_zero _
      add_mem' := by
        intro x y hx hy
        change residue K x = 0 at hx
        change residue K y = 0 at hy
        change residue K (x+y) = 0
        rw [map_add,hx,hy,zero_add]
      smul_mem' := by
        intro c x hx
        change residue K x = 0 at hx
        change residue K (constS K c * x) = 0
        rw [map_mul, hx, mul_zero] }
  let _ := Module.compHom ↥H (algebraMap D K)
  let _ : IsScalarTower D K ↥H := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have hh : Bound D ↥H 1 := vectorBound D K ↥H
  let f : (↥H × ↥H) →ₗ[D] PairR D K :=
    { toFun := fun x => ⟨(x.1.val,x.2.val), pairPos D K x.1.property x.2.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let g : PairR D K →ₗ[D] D :=
    { toFun := red D K
      map_add' := map_add _
      map_smul' := fun c x => by
        change red D K (inc D K c * x) = c * red D K x
        rw [map_mul,redInc] }
  apply boundMid f g _ (fun a => ⟨inc D K a, redInc D K a⟩) _ (boundProd hh hh) (boundFree D D 1)
  · intro x y h
    exact Prod.ext (Subtype.ext (congrArg (fun a : PairR D K => a.val.1) h))
      (Subtype.ext (congrArg (fun a : PairR D K => a.val.2) h))
  intro x
  change red D K x = 0 ↔ _
  constructor
  · intro h
    have h1 : x.val.1 ∈ H := (redZero D K x).mp h
    have h2 : x.val.2 ∈ H := by
      change residue K x.val.2 = 0
      rw [redSnd, h, map_zero]
    exact ⟨(⟨_,h1⟩,⟨_,h2⟩), rfl⟩
  · rintro ⟨y,rfl⟩
    exact (redZero D K _).mpr y.1.property

end
end MO327031

/-! ## Passing to the module of constant terms -/

namespace MO327031
open CategoryTheory

section
variable {R M N ι : Type} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

lemma boundMap (f : M →ₗ[R] N) (hf : Function.Injective f)
    (p : Submodule R M) (n : ℕ) : Bound R ↥(p.map f) n ↔ Bound R ↥p n := by
  let e := LinearEquiv.ofBijective (f.submoduleMap p)
    ⟨LinearMap.submoduleMap_injective hf p, f.submoduleMap_surjective p⟩
  exact ⟨boundEquiv e.symm, boundEquiv e⟩

lemma boundSpan (f : M →ₗ[R] N) (hf : Function.Injective f)
    (x : ι → M) (y : ι → N) (he : ∀ i, f (x i) = y i) (n : ℕ) :
    Bound R ↥(Submodule.span R (Set.range y)) n ↔
    Bound R ↥(Submodule.span R (Set.range x)) n := by
  have h : f '' Set.range x = Set.range y := by
    rw [← Set.range_comp, show (f ∘ x) = y from funext he]
  rw [← boundMap f hf, Submodule.map_span, h]

end

section
variable (D K : Type) [CommRing D] [IsDomain D] [Field K] [Algebra D K] [IsFractionRing D K]

noncomputable def valPair : PairR D K →ₗ[PairR D K] Series K × Series K where
  toFun := Subtype.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def resPair : (Series K × Series K) →ₛₗ[red D K] (K × K) where
  toFun x := (residue K x.1, residue K x.2)
  map_add' _ _ := Prod.ext (map_add _ _ _) (map_add _ _ _)
  map_smul' r x := by
    change (residue K (r.val.1*x.1), residue K (r.val.2*x.2)) =
      (red D K r • x.1.val.coeff 0, red D K r • x.2.val.coeff 0)
    rw [map_mul, map_mul, redFst, redSnd, Algebra.smul_def, Algebra.smul_def]
    rfl

lemma liftKernel (L : Submodule (PairR D K) (Series K × Series K))
    (w : Series K × Series K)
    (hw : ∀ x : RingHom.ker (red D K), x.val.val * w ∈ L)
    (hs : ∀ x ∈ L, x * w = x) (n : ℕ)
    [RingHomSurjective (red D K)] (hn : Bound D ↥(L.map (resPair D K)) n) :
    Bound (PairR D K) ↥L (2+n) := by
  let A := L.map (resPair D K)
  let h := (resPair D K).submoduleMap L
  let _ := Module.compHom ↥A (red D K)
  let g : ↥L →ₗ[PairR D K] ↥A :=
    { toFun := fun x => h x
      map_add' := map_add h
      map_smul' := map_smulₛₗ h }
  have hg : Function.Surjective g := (resPair D K).submoduleMap_surjective L
  have hk (x : ↥L) : x ∈ g.ker ↔
      residue K x.val.1 = 0 ∧ residue K x.val.2 = 0 := by
    rw [LinearMap.mem_ker, Subtype.ext_iff]
    exact Prod.mk.injEq .. |>.to_iff
  let i : ↥g.ker →ₗ[PairR D K] ↥(RingHom.ker (red D K)) :=
    { toFun := fun x => ⟨⟨x.val.val, pairPos D K ((hk _).mp x.property).1
        ((hk _).mp x.property).2⟩, (redZero D K _).mpr ((hk _).mp x.property).1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let j : ↥(RingHom.ker (red D K)) →ₗ[PairR D K] ↥g.ker :=
    { toFun := fun x => ⟨⟨_, hw x⟩, (hk _).mpr (by
        have hx : red D K x.val = 0 := x.property
        change residue K (x.val.val.1 * w.1) = 0 ∧ residue K (x.val.val.2 * w.2) = 0
        rw [map_mul, map_mul, redFst, redSnd, hx, map_zero, zero_mul, zero_mul]
        exact ⟨rfl,rfl⟩)⟩
      map_add' := fun x y => Subtype.ext (Subtype.ext (add_mul x.val.val y.val.val w))
      map_smul' := fun r x => Subtype.ext (Subtype.ext (mul_assoc r.val x.val.val w)) }
  have hb : Bound (PairR D K) ↥g.ker 1 := by
    apply boundRetract i j _ (kerBound D K)
    exact fun x => Subtype.ext (Subtype.ext (hs _ x.val.property))
  have ha : Bound (PairR D K) ↥A (2+n) := restrictBound (red D K) (residueBound D K) hn
  exact boundMid g.ker.subtype g g.ker.injective_subtype hg
    (fun x => (LinearMap.mem_ker.symm.trans (by simp [LinearMap.mem_range]))) (boundRaise hb (by omega)) ha

end
end MO327031

/-! ## All finitely generated ideals of the pair ring -/

namespace MO327031

section
variable {ι : Type} {K : Type} [Field K]

def Normal (x : ι → Series K) := (∃ i, IsUnit (x i)) ∨ ∀ i, x i = 0

lemma normalize [Finite ι] (x : ι → Series K) :
    ∃ (u : Series K) (y : ι → Series K), u ≠ 0 ∧ Normal y ∧ ∀ i, u * y i = x i := by
  by_cases h : ∀ i, x i = 0
  · exact ⟨1,x,one_ne_zero,Or.inr h,fun i => one_mul _⟩
  push Not at h
  obtain ⟨j,hj⟩ := h
  haveI : Nonempty ι := ⟨j⟩
  obtain ⟨k,hk⟩ := Finite.exists_min (fun i => (x i).val.orderTop)
  choose y hy using (fun i => seriesDvd (x := x k) (y := x i) (hk i))
  have hn : x k ≠ 0 := fun h => hj ((hy j).trans (by rw [h, zero_mul]))
  have ho : y k = 1 := mul_left_cancel₀ hn ((hy k).symm.trans (mul_one _).symm)
  exact ⟨x k,y,hn,Or.inl ⟨k,ho.symm ▸ isUnit_one⟩,fun i => (hy i).symm⟩

variable (D : Type) [CommRing D] [IsDomain D] [Algebra D K] [IsFractionRing D K]
  (y : ι → Series K × Series K)

lemma normalizedSpan (h1 : Normal (fun i => (y i).1)) (h2 : Normal (fun i => (y i).2))
    (n : ℕ) (hn : Bound D ↥(Submodule.span D (Set.range (resPair D K ∘ y))) n) :
    Bound (PairR D K) ↥(Submodule.span (PairR D K) (Set.range y)) (2+n) := by
  let L := Submodule.span (PairR D K) (Set.range y)
  have hy (i : ι) : y i ∈ L := Submodule.subset_span (Set.mem_range_self i)
  have hf : ∃ a : Series K, (∀ i, (y i).1 * a = (y i).1) ∧
      ∀ z : Series K, residue K z = 0 → (z*a,0) ∈ L := by
    rcases h1 with ⟨i,hi⟩ | h
    · obtain ⟨u,hu⟩ := hi.exists_left_inv
      refine ⟨1,fun _ => mul_one _,fun z hz => ?_⟩
      let r : PairR D K := ⟨(z*u,0), pairPos D K (by rw [map_mul,hz,zero_mul]) (map_zero _)⟩
      have hr := L.smul_mem r (hy i)
      change (z*u*(y i).1, 0*(y i).2) ∈ L at hr
      rwa [mul_assoc,hu,zero_mul] at hr
    · exact ⟨0,fun i => by simp [h i],fun z _ => by rw [mul_zero]; exact L.zero_mem⟩
  have hs : ∃ b : Series K, (∀ i, (y i).2 * b = (y i).2) ∧
      ∀ z : Series K, residue K z = 0 → (0,z*b) ∈ L := by
    rcases h2 with ⟨i,hi⟩ | h
    · obtain ⟨u,hu⟩ := hi.exists_left_inv
      refine ⟨1,fun _ => mul_one _,fun z hz => ?_⟩
      let r : PairR D K := ⟨(0,z*u), pairPos D K (map_zero _) (by rw [map_mul,hz,zero_mul])⟩
      have hr := L.smul_mem r (hy i)
      change (0*(y i).1, z*u*(y i).2) ∈ L at hr
      rwa [mul_assoc,hu,zero_mul] at hr
    · exact ⟨0,fun i => by simp [h i],fun z _ => by rw [mul_zero]; exact L.zero_mem⟩
  obtain ⟨a,ha,hza⟩ := hf
  obtain ⟨b,hb,hzb⟩ := hs
  letI : RingHomSurjective (red D K) := ⟨fun d => ⟨inc D K d,redInc D K d⟩⟩
  apply liftKernel D K L (a,b) _ _ n
  · unfold L
    rw [Submodule.map_span,← Set.range_comp]
    exact hn
  · intro x
    have hx : red D K x.val = 0 := x.property
    have h := L.add_mem (hza x.val.val.1 (by rw [redFst,hx,map_zero]))
      (hzb x.val.val.2 (by rw [redSnd,hx,map_zero]))
    change (x.val.val.1*a,x.val.val.2*b) ∈ L
    simpa only [Prod.mk_add_mk,add_zero,zero_add] using h
  · intro x hx
    induction hx using Submodule.span_induction with
    | mem x h => obtain ⟨i,rfl⟩ := h; exact Prod.ext (ha i) (hb i)
    | zero => exact zero_mul _
    | add x y _ _ h k => rw [add_mul,h,k]
    | smul r x _ h => exact (mul_assoc r.val x (a,b)).trans (congrArg (r.val * ·) h)

set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 600000 in
lemma scaledSpan (x : ι → PairR D K) (u v : Series K) (hu : u ≠ 0) (hv : v ≠ 0)
    (he : ∀ i, (u,v) * y i = (x i).val) (n : ℕ) :
    Bound (PairR D K) ↥(Submodule.span (PairR D K) (Set.range x)) n ↔
    Bound (PairR D K) ↥(Submodule.span (PairR D K) (Set.range y)) n := by
  let f := LinearMap.mul (PairR D K) (Series K × Series K) (u,v)
  have hf : Function.Injective f := by
    intro a b h
    exact Prod.ext (mul_left_cancel₀ hu (congrArg Prod.fst h))
      (mul_left_cancel₀ hv (congrArg Prod.snd h))
  exact (boundSpan (M := PairR D K) (N := Series K × Series K) (R := PairR D K) (valPair D K) Subtype.val_injective x (fun i => (x i).val) (fun _ => rfl) n).symm.trans
    (boundSpan (M := Series K × Series K) (N := Series K × Series K) (R := PairR D K) f hf y (fun i => (x i).val) he n)

lemma fgBound (n : ℕ) (hd : ∀ A : Submodule D (K × K), Bound D ↥A n)
    (I : Ideal (PairR D K)) (hI : I.FG) : Bound (PairR D K) ↥I (2+n) := by
  obtain ⟨m,x,rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hI
  obtain ⟨u,y,hu,hy,he⟩ := normalize (fun i => (x i).val.1)
  obtain ⟨v,z,hv,hz,hf⟩ := normalize (fun i => (x i).val.2)
  exact (scaledSpan D (fun i => (y i,z i)) x u v hu hv
    (fun i => Prod.ext (he i) (hf i)) _).mpr (normalizedSpan D _ hy hz n (hd _))

end
end MO327031

/-! ## Recovering the normalized constant columns as a retract -/

namespace MO327031

section
variable {R S M N ι : Type} [CommRing R] [CommRing S] [AddCommGroup M] [AddCommGroup N]
  [Module R M] [Module S N] {u : R →+* S} {v : S →+* R}

lemma spanMapTo (f : M →ₛₗ[u] N) (x : ι → M) (L : Submodule S N)
    (hx : ∀ i, f (x i) ∈ L) :
    ∀ z ∈ Submodule.span R (Set.range x), f z ∈ L := by
  exact fun _ hz => (show Submodule.span R (Set.range x) ≤ L.comap f from
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hx i)) hz

lemma boundSpanDown (f : M →ₛₗ[u] N) (g : N →ₛₗ[v] M)
    (hu : ∀ r, v (u r) = r) (hg : ∀ x, g (f x) = x) (x : ι → M) {d n : ℕ}
    (hs : letI := Module.compHom S u; Bound R S d)
    (h : Bound S ↥(Submodule.span S (Set.range (f ∘ x))) n) :
    Bound R ↥(Submodule.span R (Set.range x)) (d+n) := by
  let A := Submodule.span R (Set.range x)
  let L := Submodule.span S (Set.range (f ∘ x))
  have hf := spanMapTo f x L (fun i => Submodule.subset_span (Set.mem_range_self i))
  have hh := spanMapTo g (f ∘ x) A (fun i => by
    rw [Function.comp_apply,hg]; exact Submodule.subset_span (Set.mem_range_self i))
  let _ := Module.compHom ↥L u
  let j : ↥A →ₗ[R] ↥L :=
    { toFun := fun x => ⟨_,hf _ x.property⟩
      map_add' := fun _ _ => Subtype.ext (map_add f _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smulₛₗ f _ _) }
  let k : ↥L →ₗ[R] ↥A :=
    { toFun := fun x => ⟨_,hh _ x.property⟩
      map_add' := fun _ _ => Subtype.ext (map_add g _ _)
      map_smul' := fun r x => Subtype.ext (by
        change g (u r • x.val) = r • g x.val
        rw [map_smulₛₗ,hu]) }
  exact boundRetract j k (fun x => Subtype.ext (hg _)) (restrictBound u hs h)

end

section
variable (D K : Type) [CommRing D] [IsDomain D] [Field K] [Algebra D K] [IsFractionRing D K]

noncomputable def addField : D × D →ₗ[D] K × K where
  toFun z := (algebraMap D K z.1,algebraMap D K z.2)
  map_add' _ _ := Prod.ext (map_add _ _ _) (map_add _ _ _)
  map_smul' r z := by
    change (algebraMap D K (r*z.1),algebraMap D K (r*z.2)) =
      (r • algebraMap D K z.1, r • algebraMap D K z.2)
    rw [map_mul,map_mul,Algebra.smul_def,Algebra.smul_def]

lemma addFieldInj : Function.Injective (addField D K) := by
  intro a b h
  exact Prod.ext (IsFractionRing.injective D K (congrArg Prod.fst h))
    (IsFractionRing.injective D K (congrArg Prod.snd h))

noncomputable def inclSeries : (K × K) →ₛₗ[inc D K] (Series K × Series K) where
  toFun z := (constS K z.1,constS K z.2)
  map_add' _ _ := Prod.ext (map_add _ _ _) (map_add _ _ _)
  map_smul' r z := by
    change (constS K (r • z.1),constS K (r • z.2)) =
      (constS K (algebraMap D K r)*constS K z.1, constS K (algebraMap D K r)*constS K z.2)
    rw [Algebra.smul_def,Algebra.smul_def,map_mul,map_mul]

noncomputable def tS (K : Type) [Field K] : Series K := monoS K 1 zero_le_one
lemma tNe : tS K ≠ 0 := monoNe _ _
@[simp] lemma tRes : residue K (tS K) = 0 := monoRes _ zero_lt_one

noncomputable def tagged (z : D × D) : PairR D K :=
  ⟨(tS K,tS K)*inclSeries D K (addField D K z),
    pairPos D K (by rw [map_mul,tRes,zero_mul]) (by rw [map_mul,tRes,zero_mul])⟩

variable {ι κ : Type}

set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 800000 in
lemma tagDown [Countable D] (x : ι → κ → D × D) (n : ℕ)
    (h : Bound (PairR D K) ↥(Submodule.span (PairR D K)
      (Set.range fun i j => tagged D K (x i j))) n) :
    Bound D ↥(Submodule.span D (Set.range x)) (1+n) := by
  let e : (κ → D × D) →ₗ[D] (κ → K × K) :=
    { toFun := fun z j => addField D K (z j)
      map_add' := fun _ _ => funext fun _ => map_add _ _ _
      map_smul' := fun _ _ => funext fun _ => map_smul (addField D K) _ _ }
  have he : Function.Injective e := fun _ _ h => funext fun j => addFieldInj D K (congrFun h j)
  apply (boundSpan e he x (e ∘ x) (fun _ => rfl) _).mp
  let f : (κ → K × K) →ₛₗ[inc D K] (κ → Series K × Series K) :=
    { toFun := fun z j => inclSeries D K (z j)
      map_add' := fun _ _ => funext fun _ => map_add _ _ _
      map_smul' := fun _ _ => funext fun _ => map_smulₛₗ (inclSeries D K) _ _ }
  let g : (κ → Series K × Series K) →ₛₗ[red D K] (κ → K × K) :=
    { toFun := fun z j => resPair D K (z j)
      map_add' := fun _ _ => funext fun _ => map_add _ _ _
      map_smul' := fun _ _ => funext fun _ => map_smulₛₗ (resPair D K) _ _ }
  apply boundSpanDown f g (redInc D K) (fun _ => funext fun _ => Prod.ext (resConst _) (resConst _))
    (e ∘ x) (pairBound D K)
  let m := LinearMap.mul (PairR D K) (Series K × Series K) (tS K,tS K)
  let a : (κ → Series K × Series K) →ₗ[PairR D K] (κ → Series K × Series K) :=
    { toFun := fun z j => m (z j)
      map_add' := fun _ _ => funext fun _ => map_add m _ _
      map_smul' := fun _ _ => funext fun _ => map_smul m _ _ }
  have ha : Function.Injective a := by
    intro z w hz
    exact funext fun j => Prod.ext (mul_left_cancel₀ (tNe K) (congrArg Prod.fst (congrFun hz j)))
      (mul_left_cancel₀ (tNe K) (congrArg Prod.snd (congrFun hz j)))
  let b : (κ → PairR D K) →ₗ[PairR D K] (κ → Series K × Series K) :=
    { toFun := fun z j => (z j).val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hb : Function.Injective b := fun _ _ h => funext fun j => Subtype.ext (congrFun h j)
  let w := fun i j => tagged D K (x i j)
  exact (boundSpan a ha (f ∘ (e ∘ x)) (b ∘ w) (fun _ => rfl) n).mp
    ((boundSpan b hb w (b ∘ w) (fun _ => rfl) n).mpr h)

end
end MO327031

/-! ## Extracting the high-dimensional ideal by a row operation -/

namespace MO327031

abbrev Pos := Fin 2 × Fin 5
abbrev Col := Fin 2 ⊕ Fin 5

section
variable {D : Type} [CommRing D]

def mix (u : D) (a b : Fin 5 → D) (ij : Pos) : D :=
  if ij.1 = 0 then a ij.2 + u * b ij.2 else b ij.2

def columns (c w : Pos → D) (s : D) : Col → Fin 2 → D × D
  | .inl k, i => if i = k then (1,1) else (0,0)
  | .inr j, i => (c (i,j),c (i,j) + s*w (i,j))

def strip (u : D) : (Fin 2 → D × D) →ₗ[D] D where
  toFun z := (z 0).2 - (z 0).1 - u*((z 1).2 - (z 1).1)
  map_add' x y := by simp only [Pi.add_apply,Prod.fst_add,Prod.snd_add]; ring
  map_smul' r x := by
    simp only [Pi.smul_apply,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,RingHom.id_apply]; ring

def embedRow (D : Type) [CommRing D] : D →ₗ[D] (Fin 2 → D × D) where
  toFun d i := (0,if i = 0 then d else 0)
  map_add' x y := by ext i <;> by_cases h : i = 0 <;> simp [h]
  map_smul' r x := by ext i <;> by_cases h : i = 0 <;> simp [h]

lemma stripEmbed (u d : D) : strip u (embedRow D d) = d := by
  simp [strip,embedRow]

set_option maxHeartbeats 550000 in
lemma spanMatrix (c : Pos → D) (u s : D) (a b : Fin 5 → D)
    (ha3 : a 3 = 0) (ha4 : a 4 = 0)
    (hb : ∀ j, ∃ p q : D, b j = p*b 3 + q*b 4) (j : Fin 5) :
    embedRow D (s*a j) ∈ Submodule.span D (Set.range (columns c (mix u a b) s)) := by
  let C := columns c (mix u a b) s
  let L := Submodule.span D (Set.range C)
  have hc (i : Col) : C i ∈ L := Submodule.subset_span (Set.mem_range_self i)
  let v (k : Fin 5) := C (.inr k) - c (0,k) • C (.inl 0) - c (1,k) • C (.inl 1)
  have hv (k : Fin 5) : v k ∈ L :=
    L.sub_mem (L.sub_mem (hc _) (L.smul_mem _ (hc _))) (L.smul_mem _ (hc _))
  obtain ⟨p,q,hpq⟩ := hb j
  have he : embedRow D (s*a j) = v j - p • v 3 - q • v 4 := by
    ext i <;> fin_cases i <;>
      simp [embedRow, v, C, columns, mix,ha3,ha4,hpq] <;> ring
  rw [he]
  exact L.sub_mem (L.sub_mem (hv _) (L.smul_mem _ (hv _))) (L.smul_mem _ (hv _))

lemma matrixDown [IsDomain D] (c : Pos → D) (u s : D) (a b : Fin 5 → D) (hs : s ≠ 0)
    (ha3 : a 3 = 0) (ha4 : a 4 = 0)
    (hb : ∀ j, ∃ p q : D, b j = p*b 3 + q*b 4) (n : ℕ)
    (h : Bound D ↥(Submodule.span D (Set.range (columns c (mix u a b) s))) n) :
    Bound D ↥(Submodule.span D (Set.range a)) n := by
  let C := columns c (mix u a b) s
  let L := Submodule.span D (Set.range C)
  let y := fun j => s*a j
  let J := Submodule.span D (Set.range y)
  have hJ : ∀ i, strip u (C i) ∈ J := by
    rintro (i | j)
    · fin_cases i <;> simp [strip,C,columns]
    · have he : strip u (C (.inr j)) = y j := by
        simp [strip,C,columns,mix,y]; ring
      rw [he]
      exact Submodule.subset_span (Set.mem_range_self j)
  have he := spanMapTo (embedRow D) y L (spanMatrix c u s a b ha3 ha4 hb)
  have hf := spanMapTo (strip u) C J hJ
  let i : ↥J →ₗ[D] ↥L := ((embedRow D).comp J.subtype).codRestrict L (fun z => he _ z.property)
  let r : ↥L →ₗ[D] ↥J := ((strip u).comp L.subtype).codRestrict J (fun z => hf _ z.property)
  have hk : Bound D ↥J n := boundRetract i r (fun _ => Subtype.ext (stripEmbed _ _)) h
  exact (boundSpan (LinearMap.mul D D s) (fun _ _ h => mul_left_cancel₀ hs h)
    a y (fun _ => rfl) _).mp hk

def highRow (n : ℕ) (x y : D) (z : Fin (n+1) → D) : Fin 5 → D :=
  ![blockH n x y z, x^(n+3),y^(n+3),0,0]

lemma highRowSpan (n : ℕ) (x y : D) (z : Fin (n+1) → D) :
    Submodule.span D (Set.range (highRow n x y z)) = blockI n x y z := by
  let a := highRow n x y z
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact Ideal.subset_span (by simp [highRow])
    · exact Ideal.subset_span (by simp [highRow])
    · exact Ideal.subset_span (by simp [highRow])
    · exact (blockI n x y z).zero_mem
    · exact (blockI n x y z).zero_mem
  · apply Ideal.span_le.mpr
    intro t ht
    have h (j : Fin 5) : a j ∈ Submodule.span D (Set.range a) :=
      Submodule.subset_span (Set.mem_range_self j)
    rcases ht with rfl | rfl | rfl
    · exact h 0
    · exact h 1
    · exact h 2

end
end MO327031

/-! ## A generic rank-one difference detects nonconstant ratios -/

namespace MO327031
open MvPolynomial

abbrev Params := Pos ⊕ Option (Fin 5)
abbrev Gen := MvPolynomial Params ℚ
abbrev Coef := MvPolynomial Pos ℚ

noncomputable def centre (ij : Pos) : Gen := X (.inl ij)
noncomputable def slope : Gen := X (.inr none)
noncomputable def baseV (j : Fin 5) : Gen := X (.inr (some j))
noncomputable def shift (ij : Pos) : Gen :=
  centre ij + if ij.1 = 0 then slope * baseV ij.2 else baseV ij.2

noncomputable def gL : Coef →+* Gen := eval₂Hom C centre
noncomputable def gR : Coef →+* Gen := eval₂Hom C shift

def assign (p : Pos → ℚ) (u : ℚ) (v : Fin 5 → ℚ) : Params → ℚ
  | .inl ij => p ij
  | .inr none => u
  | .inr (some j) => v j

def step (p : Pos → ℚ) (u : ℚ) (v : Fin 5 → ℚ) (ij : Pos) : ℚ :=
  p ij + if ij.1 = 0 then u*v ij.2 else v ij.2

lemma eval_comp_C {σ : Type} (a : σ → ℚ) : (eval a).comp C = RingHom.id ℚ :=
  RingHom.ext fun _ => eval_C _

lemma gL_eval (p : Pos → ℚ) (u : ℚ) (v : Fin 5 → ℚ) (f : Coef) :
    eval (assign p u v) (gL f) = eval p f := by
  unfold gL
  rw [map_eval₂Hom,eval_comp_C]
  simp only [centre, eval_X,assign]
  rfl

lemma gR_eval (p : Pos → ℚ) (u : ℚ) (v : Fin 5 → ℚ) (f : Coef) :
    eval (assign p u v) (gR f) = eval (step p u v) f := by
  unfold gR
  rw [map_eval₂Hom,eval_comp_C]
  simp only [shift, centre, slope, baseV, map_add, apply_ite (eval _),map_mul,eval_X,assign]
  rfl

lemma gL_ne {f : Coef} (hf : f ≠ 0) : gL f ≠ 0 := by
  intro h
  apply hf
  apply MvPolynomial.funext
  intro p
  rw [← gL_eval p 0 0,h,map_zero,map_zero]

lemma gR_ne {f : Coef} (hf : f ≠ 0) : gR f ≠ 0 := by
  intro h
  apply hf
  apply MvPolynomial.funext
  intro p
  have he : step p 0 0 = p := by funext ij; simp [step]
  rw [← he,← gR_eval,h,map_zero,map_zero]

lemma ratio_step {f g : Coef} (h : gL f * gR g - gL g * gR f = 0)
    (p : Pos → ℚ) (u : ℚ) (v : Fin 5 → ℚ) :
    eval p f * eval (step p u v) g - eval p g * eval (step p u v) f = 0 := by
  have he := congrArg (eval (assign p u v)) h
  rwa [map_sub, map_mul, map_mul, gL_eval, gL_eval, gR_eval, gR_eval,map_zero] at he

/-- A rank-one displacement detects every nonconstant rational function.
    Use a vertical move followed by a move along the diagonal. -/
lemma ratio_const {f g : Coef} (hf : f ≠ 0) (h : gL f * gR g - gL g * gR f = 0) :
    ∃ r : ℚ, g = C r * f := by
  obtain ⟨p,hp⟩ : ∃ p : Pos → ℚ, eval p f ≠ 0 := by
    by_contra! hz
    exact hf (MvPolynomial.funext fun p => by rw [hz,map_zero])
  let v (q : Pos → ℚ) (j : Fin 5) := q (0,j) - p (0,j)
  let w (q : Pos → ℚ) (j : Fin 5) := q (1,j) - p (1,j) - v q j
  let mid (q : Pos → ℚ) := step p 0 (w q)
  have hs (q : Pos → ℚ) : step (mid q) 1 (v q) = q := by
    funext ij
    obtain ⟨i,j⟩ := ij
    fin_cases i <;> simp [step,mid,v,w] <;> ring
  let m : Pos → Coef := fun ij => if ij.1 = 0 then C (p ij) else
    X ij - (X (0,ij.2) - C (p (0,ij.2)))
  let F := eval₂Hom C m f
  have hm (q : Pos → ℚ) : eval q F = eval (mid q) f := by
    unfold F
    rw [map_eval₂Hom,eval_comp_C]
    have he : (fun i => eval q (m i)) = mid q := by
      funext ij
      obtain ⟨i,j⟩ := ij
      fin_cases i <;> simp [m,mid,step,v,w] <;> ring
    rw [he]; rfl
  have hF : F ≠ 0 := by
    intro h0
    have he : mid p = p := by funext ij; simp [mid,step,w,v]
    exact hp (by rw [← he,← hm,h0,map_zero])
  have hd : F * (C (eval p f)*g - C (eval p g)*f) = 0 := by
    apply MvPolynomial.funext
    intro q
    rw [map_mul, hm, map_sub,map_mul,map_mul,eval_C,eval_C,map_zero]
    have h1 := ratio_step h p 0 (w q)
    change eval p f * eval (mid q) g - eval p g * eval (mid q) f = 0 at h1
    have h2 := ratio_step h (mid q) 1 (v q)
    rw [hs] at h2
    linear_combination eval q f * h1 + eval p f * h2
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left hF)
  refine ⟨(eval p f)⁻¹ * eval p g,?_⟩
  rw [map_mul,mul_assoc,← he,← mul_assoc,← map_mul,inv_mul_cancel₀ hp,map_one,one_mul]

end MO327031

/-! ## A deformed scalar minor is either zero or a unit -/

namespace MO327031
section
variable {D ι : Type} [CommRing D]

def minor (x : ι → D × D) (k : ι) (i : ι) := (x k).1*(x i).2 - (x k).2*(x i).1

lemma minorPD (x : ι → D × D) (k : ι) (hk : IsUnit (x k).1)
    (h : Bound D ↥(Ideal.span (Set.range (minor x k))) 0) :
    Bound D ↥(Submodule.span D (Set.range x)) 0 := by
  let L := Submodule.span D (Set.range x)
  let J := Ideal.span (Set.range (minor x k))
  let d : D × D →ₗ[D] D :=
    { toFun := fun z => (x k).1*z.2 - (x k).2*z.1
      map_add' := by intros; simp only [Prod.snd_add, Prod.fst_add]; ring
      map_smul' := by intros; simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,RingHom.id_apply]; ring }
  have hr : L.map d = J := by
    unfold L
    rw [Submodule.map_span,← Set.range_comp]
    rfl
  let f : D →ₗ[D] ↥L :=
    { toFun := fun a => ⟨a • x k, L.smul_mem a (Submodule.subset_span (Set.mem_range_self k))⟩
      map_add' := fun _ _ => Subtype.ext (add_smul ..)
      map_smul' := fun _ _ => Subtype.ext (mul_smul ..) }
  have hf : Function.Injective f := by
    intro a b he
    exact hk.mul_left_inj.mp (congrArg (fun z : ↥L => z.val.1) he)
  change Bound D ↥J 0 at h
  rw [← hr] at h
  apply boundMid f (d.submoduleMap L) hf (d.submoduleMap_surjective L) _ (boundFree D D 0) h
  intro z
  rw [Subtype.ext_iff]
  change (x k).1*z.val.2 - (x k).2*z.val.1 = 0 ↔ ∃ a, f a = z
  constructor
  · intro hz
    obtain ⟨u,hu⟩ := hk.exists_left_inv
    refine ⟨u*z.val.1,Subtype.ext (Prod.ext ?_ ?_)⟩
    · change u*z.val.1*(x k).1 = z.val.1
      linear_combination z.val.1 * hu
    · change u*z.val.1*(x k).2 = z.val.2
      linear_combination z.val.2 * hu - u * hz
  · rintro ⟨a,rfl⟩
    change (x k).1*(a*(x k).2) - (x k).2*(a*(x k).1) = 0
    ring

end

open MvPolynomial
section
variable {D ι : Type} [CommRing D] [IsLocalRing D]
  (j : Gen →+* D) (a : Fin 5 → D)

noncomputable def partL : Coef →+* D := j.comp gL
noncomputable def partR : Coef →+* D :=
  eval₂Hom (j.comp C) (fun ij => j (centre ij) + mix (j slope) a (fun k => j (baseV k)) ij)

noncomputable def parts : Coef →+* D × D := (partL j).prod (partR j a)

lemma partR_red (ha : ∀ k, a k ∈ IsLocalRing.maximalIdeal D) (f : Coef) :
    IsLocalRing.residue D (partR j a f) = IsLocalRing.residue D (j (gR f)) := by
  let r := IsLocalRing.residue D
  have he : r.comp (partR j a) = r.comp (j.comp gR) := by
    apply MvPolynomial.ringHom_ext
    · intro t
      simp only [partR,gR,RingHom.comp_apply,eval₂Hom_C]
    intro ij
    have hz : r (a ij.2) = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr (ha _)
    simp only [partR,gR,RingHom.comp_apply,eval₂Hom_X',shift,mix]
    split <;> simp only [map_add,map_mul,hz,zero_add]
  exact DFunLike.congr_fun he f

lemma partUnits (hj : ∀ z : Gen, z ≠ 0 → IsUnit (j z))
    (ha : ∀ k, a k ∈ IsLocalRing.maximalIdeal D) (f : Coef) (hf : f ≠ 0) :
    IsUnit (partL j f) ∧ IsUnit (partR j a f) := by
  refine ⟨hj _ (gL_ne hf), (IsLocalRing.residue_ne_zero_iff_isUnit _).mp ?_⟩
  rw [partR_red j a ha]
  exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (hj _ (gR_ne hf))

lemma detDichotomy (hj : ∀ z : Gen, z ≠ 0 → IsUnit (j z))
    (ha : ∀ k, a k ∈ IsLocalRing.maximalIdeal D) (f g : Coef) (hf : f ≠ 0) :
    let t := partL j f * partR j a g - partR j a f * partL j g
    t = 0 ∨ IsUnit t := by
  by_cases h : gL f * gR g - gL g * gR f = 0
  · obtain ⟨r,rfl⟩ := ratio_const hf h
    left
    rw [map_mul,map_mul]
    have he : partR j a (C r) = partL j (C r) := by
      simp only [partR,partL,gL,RingHom.comp_apply,eval₂Hom_C]
    rw [he]
    ring
  · right
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    have hn := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr (hj _ h)
    simp only [map_sub,map_mul] at hn
    rw [map_sub,map_mul,map_mul,partR_red j a ha,partR_red j a ha,mul_comm _ (IsLocalRing.residue D (partL j g))]
    exact hn

lemma scalarFree (hj : ∀ z : Gen, z ≠ 0 → IsUnit (j z))
    (ha : ∀ k, a k ∈ IsLocalRing.maximalIdeal D) (f : ι → Coef) (k : ι) (hk : f k ≠ 0) :
    Bound D ↥(Submodule.span D (Set.range (parts j a ∘ f))) 0 := by
  let x := parts j a ∘ f
  apply minorPD x k (partUnits j a hj ha _ hk).1
  let J := Ideal.span (Set.range (minor x k))
  have h (i : ι) : minor x k i = 0 ∨ IsUnit (minor x k i) := detDichotomy j a hj ha _ _ hk
  change Bound D ↥J 0
  by_cases hz : ∀ i, minor x k i = 0
  · have he : J = ⊥ := bot_unique (Ideal.span_le.mpr (by
      rintro _ ⟨i,rfl⟩; rw [hz]; exact Ideal.zero_mem _))
    rw [he]
    exact boundFree D _ _
  push Not at hz
  obtain ⟨i,hi⟩ := hz
  have he : J = ⊤ := Ideal.eq_top_of_isUnit_mem J (Ideal.subset_span (Set.mem_range_self i))
    ((h i).resolve_left hi)
  rw [he]
  exact boundEquiv (Submodule.topEquiv (R := D) (M := D)).symm (boundFree D D 0)

end
end MO327031

/-! ## Dividing a family by its common initial power -/

namespace MO327031
open Polynomial

section
variable {ι : Type}

lemma peel (f : ι → Coef[X]) (h : ∃ i, f i ≠ 0) :
    ∃ (n : ℕ) (g : ι → Coef[X]) (k : ι), (g k).coeff 0 ≠ 0 ∧ ∀ i, f i = X^n * g i := by
  classical
  have he : ∃ n, ∃ i, (f i).coeff n ≠ 0 := by
    obtain ⟨i,hi⟩ := h
    exact ⟨(f i).natTrailingDegree,i,coeff_natTrailingDegree_ne_zero.mpr hi⟩
  let n := Nat.find he
  have hd : ∀ i, X^n ∣ f i := by
    intro i
    rw [X_pow_dvd_iff]
    exact fun d h => by_contra fun hn => Nat.find_min he h ⟨i,hn⟩
  choose g hg using hd
  obtain ⟨k,hk⟩ := Nat.find_spec he
  refine ⟨n,g,k,?_,hg⟩
  change (f k).coeff n ≠ 0 at hk
  rw [hg,coeff_X_pow_mul',if_pos (le_refl _),Nat.sub_self] at hk
  exact hk

end
section
variable {D : Type} [CommRing D] [IsLocalRing D] [IsDomain D]
  (K : Type) [Field K] [Algebra D K] [IsFractionRing D K]
  (j : Gen →+* D) (a : Fin 5 → D)

noncomputable def insertD : D × D →+* Series K × Series K where
  toFun z := inclSeries D K (addField D K z)
  map_zero' := by rw [map_zero,map_zero]
  map_add' := by intros; rw [map_add,map_add]
  map_one' := by
    change (constS K (algebraMap D K 1),constS K (algebraMap D K 1)) = (1,1)
    simp
  map_mul' x y := by
    change (constS K (algebraMap D K (x.1*y.1)),constS K (algebraMap D K (x.2*y.2))) =
      (constS K (algebraMap D K x.1)*constS K (algebraMap D K y.1),
        constS K (algebraMap D K x.2)*constS K (algebraMap D K y.2))
    simp only [map_mul]

noncomputable def seriesEval : Coef[X] →+* Series K × Series K :=
  eval₂RingHom ((insertD K).comp (parts j a)) (tS K,tS K)

lemma seriesEvalC (z : Coef) :
    seriesEval K j a (C z) = insertD K (parts j a z) := by
  rw [seriesEval,coe_eval₂RingHom,eval₂_C]; rfl

lemma seriesEvalX : seriesEval K j a X = (tS K,tS K) := by
  rw [seriesEval,coe_eval₂RingHom,eval₂_X]

lemma takeRes (f : Coef[X]) :
    resPair D K (seriesEval K j a f) = addField D K (parts j a (f.coeff 0)) := by
  obtain ⟨q,hq⟩ := X_dvd_iff.mpr (show (f - C (f.coeff 0)).coeff 0 = 0 by simp)
  have he := sub_eq_iff_eq_add.mp hq
  conv => lhs; rw [he,map_add,map_mul,seriesEvalX,seriesEvalC,map_add]
  have hz (z : Series K × Series K) : resPair D K ((tS K,tS K)*z) = 0 := by
    change (residue K (tS K*z.1),residue K (tS K*z.2)) = (0,0)
    simp
  rw [hz,zero_add]
  exact Prod.ext (resConst _) (resConst _)

variable {ι : Type}

lemma seriesNormalized (hj : ∀ z : Gen, z ≠ 0 → IsUnit (j z))
    (ha : ∀ k, a k ∈ IsLocalRing.maximalIdeal D)
    (f : ι → Coef[X]) (k : ι) (hk : (f k).coeff 0 ≠ 0) :
    Bound (PairR D K) ↥(Submodule.span (PairR D K) (Set.range (seriesEval K j a ∘ f))) 2 := by
  let g := fun i => (f i).coeff 0
  let x := seriesEval K j a ∘ f
  have he (i : ι) : resPair D K (x i) = addField D K (parts j a (g i)) := takeRes K j a _
  obtain ⟨hL,hR⟩ := partUnits j a hj ha _ hk
  have h1 : residue K (x k).1 = algebraMap D K (partL j (g k)) := congrArg Prod.fst (he k)
  have h2 : residue K (x k).2 = algebraMap D K (partR j a (g k)) := congrArg Prod.snd (he k)
  apply normalizedSpan D x _ _ 0
  · exact (boundSpan (addField D K) (addFieldInj D K) (parts j a ∘ g)
      (resPair D K ∘ x) (fun i => (he i).symm) _).mpr (scalarFree j a hj ha g k hk)
  · exact Or.inl ⟨k, unitSeries _ (h1.symm ▸ (hL.map (algebraMap D K)).ne_zero)⟩
  · exact Or.inl ⟨k, unitSeries _ (h2.symm ▸ (hR.map (algebraMap D K)).ne_zero)⟩

lemma bottomFree (R : Type) [CommRing R] : Bound R ↥(⊥ : Submodule R R) 2 :=
  boundFree R _ 2

lemma seriesBound (hj : ∀ z : Gen, z ≠ 0 → IsUnit (j z))
    (ha : ∀ k, a k ∈ IsLocalRing.maximalIdeal D)
    (f : ι → Coef[X]) (x : ι → PairR D K)
    (hx : ∀ i, (x i).val = seriesEval K j a (f i)) :
    Bound (PairR D K) ↥(Submodule.span (PairR D K) (Set.range x)) 2 := by
  by_cases h : ∃ i, f i ≠ 0
  · obtain ⟨n,g,k,hk,hg⟩ := peel f h
    have hn : tS K ^ n ≠ 0 := pow_ne_zero _ (tNe K)
    apply (scaledSpan D (seriesEval K j a ∘ g) x _ _ hn hn _ 2).mpr
    · exact seriesNormalized K j a hj ha g k hk
    · intro i
      rw [hx,hg,map_mul,map_pow,seriesEvalX]
      rfl
  push Not at h
  have he : Submodule.span (PairR D K) (Set.range x) = ⊥ := by
    apply bot_unique
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change x i = 0
    exact Subtype.ext ((hx i).trans (by rw [h,map_zero]; rfl))
  rw [he]
  exact bottomFree (PairR D K)

end
end MO327031

/-! ## The specialization of the ground polynomial ring -/

namespace MO327031
open MvPolynomial

abbrev Ground := MvPolynomial (Option Pos) ℚ

noncomputable def entry : Option Pos → Coef
  | none => 1
  | some ij => X ij

noncomputable def graded : Ground →+* Polynomial Coef :=
  eval₂Hom (Polynomial.C.comp C) (fun ij => Polynomial.X * Polynomial.C (entry ij))

noncomputable def groundCol : Col → Fin 2 → Ground
  | .inl k, i => if i = k then X none else 0
  | .inr k, i => X (some (i,k))

section
variable {D : Type} [CommRing D] [IsDomain D] [IsLocalRing D]
  (K : Type) [Field K] [Algebra D K] [IsFractionRing D K]
  (j : Gen →+* D) (a : Fin 5 → D)

noncomputable def specialize : Ground →+* PairR D K :=
  eval₂Hom ((inc D K).comp (j.comp C)) (fun ij => tagged D K (parts j a (entry ij)))

lemma specVal (z : Ground) :
    (specialize K j a z).val = seriesEval K j a (graded z) := by
  have he : (pairRing D K).subtype.comp (specialize K j a) = (seriesEval K j a).comp graded := by
    apply MvPolynomial.ringHom_ext
    · intro t
      rw [RingHom.comp_apply, RingHom.comp_apply, specialize, eval₂Hom_C, graded, eval₂Hom_C,
        RingHom.comp_apply,RingHom.comp_apply,RingHom.comp_apply,seriesEvalC]
      have hc : parts j a (C t) = (j (C t),j (C t)) := by
        simp only [parts,partL,partR,gL,RingHom.prod_apply,RingHom.comp_apply,eval₂Hom_C]
      rw [hc]
      rfl
    · intro ij
      rw [RingHom.comp_apply,RingHom.comp_apply,specialize,eval₂Hom_X',graded,eval₂Hom_X',
        map_mul,seriesEvalX,seriesEvalC]
      rfl
  exact DFunLike.congr_fun he z

lemma specIdeal (hj : ∀ z : Gen, z ≠ 0 → IsUnit (j z))
    (ha : ∀ k, a k ∈ IsLocalRing.maximalIdeal D) (I : Ideal Ground) (hi : I.FG) :
    Bound (PairR D K) ↥(Ideal.map (specialize K j a) I) 2 := by
  obtain ⟨n,x,hx⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hi
  change Ideal.span (Set.range x) = I at hx
  rw [← hx,Ideal.map_span,← Set.range_comp]
  exact seriesBound K j a hj ha (graded ∘ x) (specialize K j a ∘ x) (fun i => specVal K j a (x i))

lemma specCol (k : Col) (i : Fin 2) :
    specialize K j a (groundCol k i) =
      tagged D K (columns (fun ij => j (centre ij))
        (mix (j slope) a (fun l => j (baseV l))) 1 k i) := by
  cases k with
  | inl l =>
    by_cases h : i = l
    · rw [groundCol,if_pos h,columns,if_pos h,specialize,eval₂Hom_X',entry,map_one]
      rfl
    · rw [groundCol,if_neg h,columns,if_neg h,map_zero]
      change 0 = tagged D K 0
      apply Subtype.ext
      change 0 = (tS K,tS K)*inclSeries D K (addField D K 0)
      rw [map_zero,map_zero,mul_zero]
  | inr l =>
    rw [groundCol,columns,one_mul,specialize,eval₂Hom_X',entry,parts,RingHom.prod_apply,
      partL,partR,RingHom.comp_apply,gL,eval₂Hom_X',eval₂Hom_X']

lemma swapFamily {S ι κ : Type} [CommRing S] (x y : ι → κ → S) (n : ℕ)
    (h : Bound S ↥(Submodule.span S (Set.range x)) n) (he : ∀ i k, x i k = y i k) :
    Bound S ↥(Submodule.span S (Set.range y)) n := by
  rwa [← show x = y from funext (fun i => funext (he i))]

set_option maxHeartbeats 550000 in
lemma specMatrix [Countable D] (hj : ∀ z : Gen, z ≠ 0 → IsUnit (j z))
    (ha3 : a 3 = 0) (ha4 : a 4 = 0) (n : ℕ)
    (h : Bound (PairR D K) ↥(Submodule.span (PairR D K)
      (Set.range fun k i => specialize K j a (groundCol k i))) n) :
    Bound D ↥(Submodule.span D (Set.range a)) (n+1) := by
  let C := columns (fun ij => j (centre ij)) (mix (j slope) a (fun k => j (baseV k))) 1
  have hh := swapFamily (S := PairR D K) (ι := Col) (κ := Fin 2)
    (fun k i => specialize K j a (groundCol k i)) (fun k i => tagged D K (C k i)) n h (specCol K j a)
  have hd := tagDown D K C n hh
  have hv : IsUnit (j (baseV 3)) := hj _ (X_ne_zero _)
  obtain ⟨z,hz⟩ := hv.exists_left_inv
  rw [Nat.add_comm]
  apply matrixDown (fun ij => j (centre ij)) (j slope) 1 a (fun k => j (baseV k))
    one_ne_zero ha3 ha4 _ _ hd
  exact fun l => ⟨j (baseV l)*z,0, by rw [mul_assoc,hz,mul_one,zero_mul,add_zero]⟩
end
end MO327031

/-! ## Arbitrarily large projective dimension with one fixed matrix size -/

namespace MO327031
open CategoryTheory MvPolynomial

def Stage (n : ℕ) :=
  ∃ (S : CommRingCat.{0}) (f : Ground →+* S),
    (∀ I : Ideal S, I.FG → projectiveDimension (ModuleCat.of S ↥I) < ⊤) ∧
    (∀ J : Ideal Ground, J.FG → Bound S ↥(Ideal.map f J) 2) ∧
    ¬ Bound S ↥(Submodule.span S (Set.range fun k i => f (groundCol k i))) n

lemma buildStage {D : Type} [CommRing D] [IsDomain D] [IsLocalRing D] [Countable D]
    (d : ℕ) (hD : ∀ M : ModuleCat.{0} D, HasProjectiveDimensionLE M d)
    (j : Gen →+* D) (hj : ∀ z : Gen, z ≠ 0 → IsUnit (j z)) (a : Fin 5 → D)
    (ha : ∀ k, a k ∈ IsLocalRing.maximalIdeal D)
    (ha3 : a 3 = 0) (ha4 : a 4 = 0) (n : ℕ)
    (hn : ¬ Bound D ↥(Submodule.span D (Set.range a)) (n+1)) : Stage n := by
  let K := FractionRing D
  refine ⟨CommRingCat.of (PairR D K), specialize K j a, ?_, specIdeal K j a hj ha, ?_⟩
  · intro I hI
    exact lt_top_iff_ne_top.mpr ((projectiveDimension_ne_top_iff _).mpr
      ⟨2+d,fgBound D (K := K) d (fun L => hD (ModuleCat.of D ↥L)) I hI⟩)
  · exact fun h => hn (specMatrix K j a hj ha3 ha4 n h)

lemma countPoly (R σ : Type) [CommRing R] [Countable R] [Countable σ] :
    Countable (MvPolynomial σ R) :=
  (show Function.Injective (AddMonoidAlgebra.coeff : MvPolynomial σ R → (σ →₀ ℕ) →₀ R) from
    AddMonoidAlgebra.coeff_injective).countable

lemma highRowRad {D : Type} [CommRing D] [IsLocalRing D] (n : ℕ) (x y : D) (z : Fin (n+1) → D)
    (hx : x ∈ IsLocalRing.maximalIdeal D) (hy : y ∈ IsLocalRing.maximalIdeal D)
    (hz : ∀ i, z i ∈ IsLocalRing.maximalIdeal D) (k : Fin 5) :
    highRow n x y z k ∈ IsLocalRing.maximalIdeal D := by
  let m := IsLocalRing.maximalIdeal D
  fin_cases k
  · change blockH n x y z ∈ m
    unfold blockH
    exact m.sum_mem fun i _ => m.mul_mem_right _ (m.mul_mem_right _ (hz i))
  · exact m.pow_mem_of_mem hx (n+3) (by omega)
  · exact m.pow_mem_of_mem hy (n+3) (by omega)
  · exact m.zero_mem
  · exact m.zero_mem

lemma localStage (K : Type) [Field K] [Countable K]
    (i : Gen →+* K) (hi : Function.Injective i) (n : ℕ) : Stage n := by
  let R := MvPolynomial (Var n) K
  let D := LocalVars K n
  let r := algebraMap R D
  let x := r (X none)
  let y := r (X (some none))
  let z := fun l : Fin (n+1) => r (X (some (some l)))
  let a := highRow n x y z
  let j : Gen →+* D := r.comp (C.comp i)
  have hj (p : Gen) (hp : p ≠ 0) : IsUnit (j p) := by
    apply (IsLocalization.AtPrime.isUnit_to_map_iff D (origin K (Var n)) (C (i p))).mpr
    change constantCoeff (C (i p) : R) ≠ 0
    rwa [constantCoeff_C,map_ne_zero_iff _ hi]
  have hv (l : Var n) : r (X l) ∈ IsLocalRing.maximalIdeal D := by
    apply (IsLocalization.AtPrime.to_map_mem_maximal_iff D (origin K (Var n)) (X l)).mpr
    exact constantCoeff_X K l
  have : Countable R := countPoly K (Var n)
  have : Countable D := (IsLocalization.mk'_surjective (S := D) (origin K (Var n)).primeCompl).countable
  apply buildStage (Fintype.card (Var n)) (globalVars (origin K (Var n)).primeCompl D) j hj a
    (highRowRad n x y z (hv _) (hv _) (fun l => hv _)) rfl rfl n
  unfold a
  rw [highRowSpan]
  exact unboundedTriple K n

theorem stages (n : ℕ) : Stage n := by
  have : Countable Gen := countPoly ℚ Params
  have : Countable (FractionRing Gen) :=
    (IsLocalization.mk'_surjective (S := FractionRing Gen) (nonZeroDivisors Gen)).countable
  exact localStage (FractionRing Gen) (algebraMap Gen (FractionRing Gen))
    (IsFractionRing.injective _ _) n

end MO327031

/-! ## The ring of eventually specialized sequences and its finitely presented module -/

namespace MO327031.Assembly

open CategoryTheory Filter

universe u v

section

private theorem sumStep {R : Type} [CommRing R] {K F M : ℕ → Type}
    [∀ i, AddCommGroup (K i)] [∀ i, Module R (K i)]
    [∀ i, AddCommGroup (F i)] [∀ i, Module R (F i)]
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (a : ∀ i, K i →ₗ[R] F i) (b : ∀ i, F i →ₗ[R] M i)
    (ha : ∀ i, Function.Injective (a i)) (hb : ∀ i, Function.Surjective (b i))
    (he : ∀ i, (a i).range = (b i).ker)
    (hp : ∀ i, Module.Projective R (F i)) (n : ℕ)
    (hk : HasProjectiveDimensionLE (ModuleCat.of R (Π₀ i, K i)) n) :
    HasProjectiveDimensionLE (ModuleCat.of R (Π₀ i, M i)) (n+1) := by
  let g : (Π₀ i, F i) →ₗ[R] (Π₀ i, M i) := DFinsupp.mapRange.linearMap b
  let j : (Π₀ i, K i) →ₗ[R] (Π₀ i, F i) := DFinsupp.mapRange.linearMap a
  have hg : Function.Surjective g :=
    (DFinsupp.mapRange_surjective (fun i => ⇑(b i)) (fun i => map_zero (b i))).mpr hb
  have hj : Function.Injective j :=
    (DFinsupp.mapRange_injective (fun i => ⇑(a i)) (fun i => map_zero (a i))).mpr ha
  have hx : Function.Exact j g := by
    rw [LinearMap.exact_iff]
    unfold j g
    rw [DFinsupp.range_mapRangeLinearMap, DFinsupp.ker_mapRangeLinearMap]
    simp only [he]
  let C := ModuleCat.shortComplexOfCompEqZero j g (LinearMap.ext fun x =>
    (hx (j x)).mpr ⟨x, rfl⟩)
  have hs : C.ShortExact := ModuleCat.shortComplex_shortExact C hx hj hg
  have hh : Projective (ModuleCat.of R (Π₀ i, F i)) :=
    (IsProjective.iff_projective _).mp (Module.Projective.directSum_iff.mpr hp)
  exact (hs.hasProjectiveDimensionLT_X₃_iff n hh).mpr hk

private theorem sumBound {R : Type} [CommRing R] (M : ℕ → Type)
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] (n : ℕ)
    (h : ∀ i, HasProjectiveDimensionLE (ModuleCat.of R (M i)) n) :
    HasProjectiveDimensionLE (ModuleCat.of R (Π₀ i, M i)) n := by
  induction n generalizing M with
  | zero =>
    rw [← projective_iff_hasProjectiveDimensionLE_zero, ← IsProjective.iff_projective]
    have hp (i : ℕ) : Module.Projective R (M i) :=
      (IsProjective.iff_projective _).mpr (projective_iff_hasProjectiveDimensionLT_one.mpr (h i))
    exact Module.Projective.directSum_iff.mpr hp
  | succ n ih =>
    let f (i : ℕ) := Finsupp.linearCombination R (id : M i → M i)
    have hf (i) : Function.Surjective (f i) :=
      Finsupp.linearCombination_surjective R Function.surjective_id
    have hk (i) : HasProjectiveDimensionLE (ModuleCat.of R ↥(f i).ker) n :=
      ((LinearMap.shortExact_shortComplexKer (hf i)).hasProjectiveDimensionLT_X₃_iff n
        (by infer_instance)).mp (h i)
    exact sumStep (K := fun i => ↥(f i).ker) (F := fun i => M i →₀ R)
      (fun i => (f i).ker.subtype) f (fun i => (f i).ker.injective_subtype) hf
      (fun i => Submodule.range_subtype _) (fun i => by infer_instance) n
      (ih (fun i => ↥(f i).ker) hk)

private theorem orthogonalBound :
  ∀ (R : Type) [CommRing R] (M : Type) [AddCommGroup M] [Module R M] (e : ℕ → R),
    (∀ i, e i * e i = e i) → (∀ i j, i ≠ j → e i * e j = 0) →
    (∀ x : M, ∀ᶠ i in atTop, e i • x = 0) →
    (∀ x : M, (∀ i, e i • x = 0) → x = 0) →
    ∀ n : ℕ, (∀ i, HasProjectiveDimensionLE
      (ModuleCat.of R ↥(LinearMap.range (e i • (LinearMap.id : M →ₗ[R] M)))) n) →
    HasProjectiveDimensionLE (ModuleCat.of R M) n := by
  intro R _ M _ _ e hid ho hfin hsep n h
  let P (i : ℕ) := e i • (LinearMap.id : M →ₗ[R] M)
  let L (i : ℕ) := (P i).range
  let u : (Π₀ i, ↥(L i)) →ₗ[R] M := DFinsupp.lsum ℕ fun i => (L i).subtype
  have he (i : ℕ) : (P i).comp u = (L i).subtype.comp (DFinsupp.lapply i) := by
    apply DFinsupp.lhom_ext
    intro j y
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    unfold u
    rw [DFinsupp.lsum_single]
    change e i • y.val = ((DFinsupp.single j y : Π₀ k, ↥(L k)) i).val
    rcases y with ⟨_, z, rfl⟩
    by_cases hij : i = j
    · subst i
      rw [DFinsupp.single_eq_same]
      change e j • e j • z = e j • z
      rw [← mul_smul, hid]
    · rw [DFinsupp.single_eq_of_ne hij]
      change e i • e j • z = 0
      rw [← mul_smul, ho _ _ hij, zero_smul]
  have hu : Function.Bijective u := by
    constructor
    · intro x y hxy
      apply DFinsupp.ext
      intro i
      apply (L i).injective_subtype
      exact (DFunLike.congr_fun (he i) x).symm.trans
        ((congrArg (P i) hxy).trans (DFunLike.congr_fun (he i) y))
    · intro y
      obtain ⟨k, hk⟩ := eventually_atTop.mp (hfin y)
      let x : Π₀ i, ↥(L i) :=
        DFinsupp.mk (Finset.range k) fun i => ⟨P i y, y, rfl⟩
      refine ⟨x, sub_eq_zero.mp (hsep _ ?_)⟩
      intro i
      rw [smul_sub, sub_eq_zero]
      apply (DFunLike.congr_fun (he i) x).trans
      change (x i).val = e i • y
      unfold x
      rw [DFinsupp.mk_apply]
      split
      · rfl
      · rename_i hnot
        exact (hk i (le_of_not_gt (mt Finset.mem_range.mpr hnot))).symm
  rw [← projectiveDimension_le_iff, ← ModuleCat.projectiveDimension_eq_of_linearEquiv
    (M := ModuleCat.of R (Π₀ i, ↥(L i))) (N := ModuleCat.of R M)
    (LinearEquiv.ofBijective u hu), projectiveDimension_le_iff]
  exact sumBound (fun i => ↥(L i)) n h

end

section
variable {R S : Type} [CommRing R] [CommRing S]

private theorem projectiveFinsupp (ι P : Type) [AddCommGroup P] [Module R P]
    (h : Module.Projective R P) : Module.Projective R (ι →₀ P) := by
  classical
  exact Module.Projective.of_equiv' (finsuppLequivDFinsupp R).symm

private theorem freeQuotientBound (q : R →+* S) (hq : Function.Surjective q)
    (hk : Module.Projective R ↥(RingHom.ker q)) (ι : Type) :
    letI := Module.compHom (ι →₀ S) q
    HasProjectiveDimensionLE (ModuleCat.of R (ι →₀ S)) 1 := by
  let _ := Module.compHom S q
  let l : R →ₗ[R] S :=
    { toFun := q
      map_add' := map_add q
      map_smul' := map_mul q }
  let d : (ι →₀ R) →ₗ[R] (ι →₀ S) := Finsupp.mapRange.linearMap l
  have hd : Function.Surjective d := Finsupp.mapRange_surjective l (map_zero l) hq
  let j : (ι →₀ ↥l.ker) →ₗ[R] (ι →₀ R) := Finsupp.mapRange.linearMap l.ker.subtype
  have hj : Function.Injective j :=
    Finsupp.mapRange_injective _ (map_zero l.ker.subtype) l.ker.injective_subtype
  have he : j.range = d.ker := by
    rw [show j = Finsupp.mapRange.linearMap l.ker.subtype from rfl,
      Finsupp.range_mapRange_linearMap _ l.ker.ker_subtype, Submodule.range_subtype,
      show d = Finsupp.mapRange.linearMap l from rfl, Finsupp.ker_mapRange]
  have : Module.Projective R (ι →₀ ↥l.ker) := projectiveFinsupp ι _ hk
  have h : Module.Projective R ↥d.ker := by
    rw [← he]
    exact Module.Projective.of_equiv' (LinearEquiv.ofInjective j hj)
  have ht := LinearMap.shortExact_shortComplexKer hd
  exact ht.hasProjectiveDimensionLT_X₃ 1
    (projective_iff_hasProjectiveDimensionLT_one.mp ((IsProjective.iff_projective _).mp h))
    (by infer_instance)

private theorem quotientLift (q : R →+* S) (hq : Function.Surjective q)
    (hk : Module.Projective R ↥(RingHom.ker q)) (N : Type) [AddCommGroup N] [Module S N]
    (h : projectiveDimension (ModuleCat.of S N) < ⊤) :
    letI := Module.compHom N q
    projectiveDimension (ModuleCat.of R N) < ⊤ := by
  let _ := Module.compHom N q
  obtain ⟨n, hn⟩ := (projectiveDimension_ne_top_iff _).mp h.ne
  exact lt_top_iff_ne_top.mpr ((projectiveDimension_ne_top_iff _).mpr
    ⟨1+n, transferBound q 1 (freeQuotientBound q hq hk) N n hn⟩)

private theorem projFactor (p : R →+* S) (e : R) (hp : Function.Surjective p)
    (he : p e = 1) (hk : ∀ x, p x = 0 → e * x = 0) :
    letI := Module.compHom S p
    Module.Projective R S := by
  let _ := Module.compHom S p
  let u : R →ₗ[R] S :=
    { toFun := p
      map_add' := map_add p
      map_smul' := map_mul p }
  let v := e • (LinearMap.id : R →ₗ[R] R)
  have hker : u.ker ≤ v.ker := fun x hx => hk x hx
  let s := (u.ker.liftQ v hker).comp (u.quotKerEquivOfSurjective hp).symm.toLinearMap
  apply Module.Projective.of_split s u
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := hp y
  change u (u.ker.liftQ v hker ((u.quotKerEquivOfSurjective hp).symm
    (u.quotKerEquivOfSurjective hp (u.ker.mkQ x)))) = p x
  rw [LinearEquiv.symm_apply_apply]
  change p (e * x) = p x
  rw [map_mul, he, one_mul]

private theorem descentBound (p : R →+* S) (hp : Function.Surjective p)
    (hP : letI := Module.compHom S p; Module.Projective R S)
    (N : Type) [AddCommGroup N] [Module S N] (n : ℕ)
    (h : letI := Module.compHom N p; HasProjectiveDimensionLE (ModuleCat.of R N) n) :
    HasProjectiveDimensionLE (ModuleCat.of S N) n := by
  induction n generalizing N with
  | zero =>
    let _ := Module.compHom N p
    have h' : Module.Projective R N :=
      (IsProjective.iff_projective N).mpr (projective_iff_hasProjectiveDimensionLT_one.mpr h)
    rw [← projective_iff_hasProjectiveDimensionLE_zero, ← IsProjective.iff_projective]
    apply Module.Projective.of_lifting_property
    intro M X _ _ _ _ f g hf
    let _ := Module.compHom M p
    let _ := Module.compHom X p
    let fr : M →ₗ[R] X :=
      { toFun := f
        map_add' := map_add f
        map_smul' := fun a x => map_smul f (p a) x }
    let gr : N →ₗ[R] X :=
      { toFun := g
        map_add' := map_add g
        map_smul' := fun a x => map_smul g (p a) x }
    obtain ⟨w, hw⟩ := Module.projective_lifting_property fr gr hf
    let l : N →ₗ[S] M :=
      { toFun := w
        map_add' := map_add w
        map_smul' := by
          intro a x
          obtain ⟨b, rfl⟩ := hp a
          exact map_smul w b x }
    exact ⟨l, LinearMap.ext fun x => DFunLike.congr_fun hw x⟩
  | succ n ih =>
    let _ := Module.compHom S p
    let _ := Module.compHom N p
    let _ := Module.compHom (N →₀ S) p
    let f := Finsupp.linearCombination S (id : N → N)
    have fs : Function.Surjective f := Finsupp.linearCombination_surjective S Function.surjective_id
    let g : (N →₀ S) →ₗ[R] N :=
      { toFun := f
        map_add' := map_add f
        map_smul' := fun r x => map_smul f (p r) x }
    have hpr : Projective (ModuleCat.of R (N →₀ S)) :=
      (IsProjective.iff_projective _).mp (projectiveFinsupp N S hP)
    have hx : HasProjectiveDimensionLE (ModuleCat.of R ↥g.ker) n :=
      ((LinearMap.shortExact_shortComplexKer (f := g) fs).hasProjectiveDimensionLT_X₃_iff n hpr).mp h
    exact ((LinearMap.shortExact_shortComplexKer fs).hasProjectiveDimensionLT_X₃_iff
      n (by infer_instance)).mpr (ih ↥f.ker hx)

private theorem factorBound (p : R →+* S) (e : R) (hp : Function.Surjective p)
    (he : p e = 1) (hk : ∀ x, p x = 0 → e * x = 0)
    (M : Type) [AddCommGroup M] [Module R M] (N : Type) [AddCommGroup N] [Module S N]
    (g : M →ₛₗ[p] N) (hg : Function.Surjective g) (hz : ∀ x, g x = 0 ↔ e • x = 0) (n : ℕ) :
    HasProjectiveDimensionLE
      (ModuleCat.of R ↥(LinearMap.range (e • (LinearMap.id : M →ₗ[R] M)))) n ↔
    HasProjectiveDimensionLE (ModuleCat.of S N) n := by
  let _ := Module.compHom S p
  let _ := Module.compHom N p
  let L := LinearMap.range (e • (LinearMap.id : M →ₗ[R] M))
  let u : L →ₗ[R] N :=
    { toFun := fun x => g x
      map_add' := fun x y => map_add g x.val y.val
      map_smul' := fun a x => map_smulₛₗ g a x.val }
  have hb : Function.Bijective u := by
    constructor
    · apply (injective_iff_map_eq_zero u).mpr
      rintro ⟨_, x, rfl⟩ hx
      change g (e • x) = 0 at hx
      rw [map_smulₛₗ, he, one_smul] at hx
      exact Subtype.ext ((hz x).mp hx)
    · intro y
      obtain ⟨x, rfl⟩ := hg y
      refine ⟨⟨e • x, x, rfl⟩, ?_⟩
      change g (e • x) = g x
      rw [map_smulₛₗ, he, one_smul]
  have hd := ModuleCat.projectiveDimension_eq_of_linearEquiv
    (M := ModuleCat.of R ↥L) (N := ModuleCat.of R N) (LinearEquiv.ofBijective u hb)
  rw [← projectiveDimension_le_iff, hd, projectiveDimension_le_iff]
  have hs := projFactor p e hp he hk
  refine ⟨descentBound p hp hs N n, fun h => ?_⟩
  have hf (ι : Type) : letI := Module.compHom (ι →₀ S) p;
      HasProjectiveDimensionLE (ModuleCat.of R (ι →₀ S)) 0 :=
    projective_iff_hasProjectiveDimensionLT_one.mp
      ((IsProjective.iff_projective _).mp (projectiveFinsupp ι S hs))
  have h' := transferBound p 0 hf N n h
  rw [zero_add] at h'
  exact h'

end

section

private theorem rangeBound {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (e : R) (he : e * e = e) (n : ℕ)
    (h : HasProjectiveDimensionLE (ModuleCat.of R M) n) :
    HasProjectiveDimensionLE
      (ModuleCat.of R ↥(LinearMap.range (e • (LinearMap.id : M →ₗ[R] M)))) n := by
  let p := e • (LinearMap.id : M →ₗ[R] M)
  let t : Retract (ModuleCat.of R ↥p.range) (ModuleCat.of R M) :=
    { i := ModuleCat.ofHom p.range.subtype
      r := ModuleCat.ofHom p.rangeRestrict
      retract := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        rintro ⟨x, y, rfl⟩
        apply Subtype.ext
        change e • e • y = e • y
        rw [← mul_smul, he] }
  exact t.hasProjectiveDimensionLT (n+1)

private theorem pdQuotient {R : Type} [CommRing R] {r : ℕ}
    (P : Submodule R (Fin r → R)) (hp : projectiveDimension (ModuleCat.of R ↥P) = ⊤) :
    projectiveDimension (ModuleCat.of R ((Fin r → R) ⧸ P)) = ⊤ := by
  by_contra h
  obtain ⟨n, h⟩ := (projectiveDimension_ne_top_iff _).mp h
  have H := LinearMap.shortExact_shortComplexKer P.mkQ_surjective
  have h₀ : HasProjectiveDimensionLT (ModuleCat.of R (Fin r → R)) 1 :=
    projective_iff_hasProjectiveDimensionLT_one.mp (by infer_instance)
  have h₁ := hasProjectiveDimensionLT_of_ge (ModuleCat.of R (Fin r → R)) 1 (n+1) (by omega)
  have h₂ := hasProjectiveDimensionLT_of_ge (ModuleCat.of R ((Fin r → R) ⧸ P)) (n+1)
    (n+1+1) (by omega)
  have hk : HasProjectiveDimensionLE (ModuleCat.of R ↥(LinearMap.ker P.mkQ)) n :=
    H.hasProjectiveDimensionLT_X₁ (n+1) h₁ h₂
  rw [Submodule.ker_mkQ] at hk
  exact (projectiveDimension_ne_top_iff _).mpr ⟨n, hk⟩ hp

-- Universe transport adapted from the rank-two case by @para1lel,
-- https://github.com/lefttosolve2/open-math-agents/pull/257569
private theorem liftSequence (R : Type) [CommRing R] {r : ℕ}
    (L : Submodule R (Fin r → R)) (hL : L.FG)
    (hIdeals : ∀ I : Ideal R, I.FG → projectiveDimension (ModuleCat.of R ↥I) < ⊤)
    (hCoker : projectiveDimension (ModuleCat.of R ((Fin r → R) ⧸ L)) = ⊤) :

    ∃ R : CommRingCat.{u},
      (∀ I : Ideal R, I.FG → projectiveDimension (ModuleCat.of R ↥I) < ⊤) ∧
      ∃ M : ModuleCat.{v} R, Module.FinitePresentation R M ∧ projectiveDimension M = ⊤ := by
  let S := CommRingCat.of (ULift.{u} R)
  let e : R ≃+* S := ULift.ringEquiv.symm
  let _ : RingHomInvPair e.toRingHom e.symm.toRingHom := RingHomInvPair.of_ringEquiv e
  let _ : RingHomInvPair e.symm.toRingHom e.toRingHom := RingHomInvPair.of_ringEquiv e.symm
  let _ : RingHomSurjective e.symm.toRingHom := ⟨e.symm.surjective⟩
  let e₂ : (Fin r → R) ≃ₛₗ[e.toRingHom] (Fin r → S) :=
    { toEquiv := Equiv.piCongrRight fun _ => e.toEquiv
      map_add' x y := funext fun i => e.map_add (x i) (y i)
      map_smul' a x := funext fun i => e.map_mul a (x i) }
  let P : Submodule S (Fin r → S) := L.map e₂.toLinearMap
  let q := Submodule.Quotient.equiv L P e₂ rfl
  let _ : Small.{v} S := small_of_injective e.symm.injective
  let _ : Small.{v} ((Fin r → S) ⧸ P) := small_of_injective q.symm.injective
  let M := ModuleCat.of S (Shrink.{v} ((Fin r → S) ⧸ P))
  refine ⟨S, ?_, M, ?_, ?_⟩
  · intro I hI
    let e₁ : S ≃ₛₗ[e.symm.toRingHom] R := { e.symm with map_smul' := e.symm.map_mul }
    let J : Ideal R := Submodule.map e₁.toLinearMap (I : Submodule S S)
    have hJ : J.FG := Submodule.FG.map e₁.toLinearMap hI
    let iso := e₁.submoduleMap I
    have hDim := ModuleCat.projectiveDimension_eq_of_semiLinearEquiv
      (M := ModuleCat.of S ↥I) (N := ModuleCat.of R ↥J) e.symm iso
    exact hDim.trans_lt (hIdeals J hJ)
  · have : Module.FinitePresentation S ((Fin r → S) ⧸ P) := by
      apply Module.finitePresentation_of_free_of_surjective P.mkQ P.mkQ_surjective
      rw [Submodule.ker_mkQ]
      exact hL.map e₂.toLinearMap
    exact Module.FinitePresentation.of_equiv (Shrink.linearEquiv S _).symm
  · let q' := q.trans (Shrink.linearEquiv S _).symm
    exact (ModuleCat.projectiveDimension_eq_of_semiLinearEquiv
      (M := ModuleCat.of R ((Fin r → R) ⧸ L)) (N := M) e q').symm.trans hCoker

section

variable {R A : Type} [CommRing R] [CommRing A] {B : ℕ → CommRingCat.{0}}
    (q : R →+* A) (p : ∀ i, R →+* B i) (e : ℕ → R)
    (hq : Function.Surjective q) (hp : ∀ i, Function.Surjective (p i))
    (hqe : ∀ i, q (e i) = 0) (hpe : ∀ i, p i (e i) = 1)
    (hkill : ∀ i x, p i x = 0 → e i * x = 0)
    (hid : ∀ i, e i * e i = e i) (horth : ∀ i j, i ≠ j → e i * e j = 0)
    (hsep : ∀ x, q x = 0 → (∀ i, p i x = 0) → x = 0)
    (hfin : ∀ x, q x = 0 → ∀ᶠ i in atTop, p i x = 0)

include hp hpe hkill hid horth hsep hfin in
private theorem supported (J : Ideal R)
    (hj : ∀ x ∈ J, q x = 0) (n : ℕ)
    (hb : ∀ i, HasProjectiveDimensionLE (ModuleCat.of (B i) ↥(Ideal.map (p i) J)) n) :
    HasProjectiveDimensionLE (ModuleCat.of R ↥J) n := by
  have hiff (i : ℕ) (x : J) : p i x = 0 ↔ e i • x = 0 := by
    constructor
    · intro h
      exact Subtype.ext (hkill i x h)
    · intro h
      have h' : e i * (x : R) = 0 := congrArg Subtype.val h
      simpa only [map_mul, hpe i, one_mul, map_zero] using congrArg (p i) h'
  apply orthogonalBound R J e hid horth
  · intro x
    filter_upwards [hfin x (hj x x.property)] with i hi using (hiff i x).mp hi
  · intro x hx
    exact Subtype.ext (hsep x (hj x x.property) (fun i => (hiff i x).mpr (hx i)))
  intro i
  let g : J →ₛₗ[p i] ↥(Ideal.map (p i) J) :=
    { toFun := fun x => ⟨p i x, Ideal.mem_map_of_mem (p i) x.property⟩
      map_add' := fun x y => Subtype.ext (map_add (p i) (x : R) (y : R))
      map_smul' := fun a x => Subtype.ext (map_mul (p i) a (x : R)) }
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨x, hx, h⟩ := (Ideal.mem_map_iff_of_surjective (p i) (hp i)).mp y.property
    exact ⟨⟨x, hx⟩, Subtype.ext h⟩
  have hz (x : J) : g x = 0 ↔ e i • x = 0 := by
    rw [← hiff]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  exact (factorBound (p i) (e i) (hp i) (hpe i) (hkill i) J _ g hg hz n).mpr (hb i)

include hp hpe hkill hid horth hsep hfin hqe in
private theorem projKer : Module.Projective R ↥(RingHom.ker q) := by
  rw [IsProjective.iff_projective, projective_iff_hasProjectiveDimensionLE_zero]
  apply supported q p e hp hpe hkill hid horth hsep hfin _ (fun _ hx => hx)
  intro i
  have ht : Ideal.map (p i) (RingHom.ker q) = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    exact (Ideal.mem_map_iff_of_surjective (p i) (hp i)).mpr ⟨e i, hqe i, hpe i⟩
  rw [ht, ← projective_iff_hasProjectiveDimensionLE_zero, ← IsProjective.iff_projective]
  exact Module.Projective.of_equiv (Submodule.topEquiv (R := B i) (M := B i)).symm

include hp hpe hkill hid horth hsep hfin hqe hq in
private theorem liftIdeal
    (I : Ideal R) (ha : projectiveDimension (ModuleCat.of A ↥(Ideal.map q I)) < ⊤)
    (n : ℕ) (hb : ∀ i, HasProjectiveDimensionLE
      (ModuleCat.of (B i) ↥(Ideal.map (p i) I)) n) :
    projectiveDimension (ModuleCat.of R ↥I) < ⊤ := by
  let := Module.compHom ↥(Ideal.map q I) q
  let u : I →ₗ[R] ↥(Ideal.map q I) :=
    { toFun := fun x => ⟨q x, Ideal.mem_map_of_mem q x.property⟩
      map_add' := fun x y => Subtype.ext (map_add q (x : R) (y : R))
      map_smul' := fun a x => Subtype.ext (map_mul q a (x : R)) }
  have hu : Function.Surjective u := by
    intro y
    obtain ⟨x, hx, h⟩ := (Ideal.mem_map_iff_of_surjective q hq).mp y.property
    exact ⟨⟨x, hx⟩, Subtype.ext h⟩
  let J := I ⊓ RingHom.ker q
  have hj : ∀ x ∈ J, q x = 0 := fun _ hx => hx.2
  have heq (i : ℕ) : Ideal.map (p i) J = Ideal.map (p i) I := by
    apply le_antisymm (Ideal.map_mono (show J ≤ I from inf_le_left))
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    exact (Ideal.mem_map_iff_of_surjective (p i) (hp i)).mpr
      ⟨e i * x, ⟨I.mul_mem_left _ hx, show q (e i * x) = 0 by rw [map_mul, hqe, zero_mul]⟩,
        by rw [map_mul, hpe, one_mul]⟩
  have hjn := supported q p e hp hpe hkill hid horth hsep hfin J hj n
    (fun i => by rw [heq i]; exact hb i)
  let f : J →ₗ[R] I := Submodule.inclusion (show J ≤ I from inf_le_left)
  have hf : u.comp f = 0 := by
    ext x
    exact hj x x.property
  let C := ModuleCat.shortComplexOfCompEqZero f u hf
  have hs : C.ShortExact := by
    apply ModuleCat.shortComplex_shortExact
    · intro x
      change u x = 0 ↔ ∃ y, f y = x
      constructor
      · intro hx
        have hx' : q (x : R) = 0 := congrArg Subtype.val hx
        exact ⟨⟨x, x.property, hx'⟩, rfl⟩
      · rintro ⟨y, rfl⟩
        exact Subtype.ext (hj y y.property)
    · exact Submodule.inclusion_injective (show J ≤ I from inf_le_left)
    · exact hu
  have hk := projKer q p e hp hqe hpe hkill hid horth hsep hfin
  have hqa := quotientLift q hq hk _ ha
  obtain ⟨m, hm⟩ := (projectiveDimension_ne_top_iff _).mp hqa.ne
  apply lt_top_iff_ne_top.mpr
  apply (projectiveDimension_ne_top_iff _).mpr
  refine ⟨max n m, hs.hasProjectiveDimensionLT_X₂ _ ?_ ?_⟩
  · exact hasProjectiveDimensionLT_of_ge (ModuleCat.of R ↥J) (n+1) (max n m+1) (by omega)
  · exact hasProjectiveDimensionLT_of_ge (ModuleCat.of R ↥(Ideal.map q I))
      (m+1) (max n m+1) (by omega)

include hp hpe hkill hid in
private theorem vectorBound {r : ℕ} {ι : Type} (w : ι → Fin r → R) (n : ℕ)
    (hb : HasProjectiveDimensionLE
      (ModuleCat.of R ↥(Submodule.span R (Set.range w))) n) (i : ℕ) :
    HasProjectiveDimensionLE (ModuleCat.of (B i)
      ↥(Submodule.span (B i) (Set.range fun j k => p i (w j k)))) n := by
  let _ : RingHomSurjective (p i) := ⟨hp i⟩
  let d : (Fin r → R) →ₛₗ[p i] (Fin r → B i) :=
    { toFun := fun x k => p i (x k)
      map_add' := fun x y => funext fun k => map_add (p i) (x k) (y k)
      map_smul' := fun a x => funext fun k => map_mul (p i) a (x k) }
  let L := Submodule.span R (Set.range w)
  let N := Submodule.map d L
  have hn : N = Submodule.span (B i) (Set.range fun j k => p i (w j k)) := by
    unfold N L
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  let g : L →ₛₗ[p i] N :=
    { toFun := fun x => ⟨d x, Submodule.mem_map.mpr ⟨x, x.property, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (map_add d x.val y.val)
      map_smul' := fun a x => Subtype.ext (map_smulₛₗ d a x.val) }
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨x, hx, h⟩ := Submodule.mem_map.mp y.property
    exact ⟨⟨x, hx⟩, Subtype.ext h⟩
  have hz (x : L) : g x = 0 ↔ e i • x = 0 := by
    constructor
    · intro h
      have h' : d x.val = 0 := congrArg Subtype.val h
      exact Subtype.ext (funext fun k => hkill i (x.val k) (congrFun h' k))
    · intro h
      have h' : e i • x.val = 0 := congrArg Subtype.val h
      apply Subtype.ext
      funext k
      have hk : e i * x.val k = 0 := congrFun h' k
      change p i (x.val k) = 0
      simpa only [map_mul, hpe i, one_mul, map_zero] using congrArg (p i) hk
  rw [← hn, ← factorBound (p i) (e i) (hp i) (hpe i) (hkill i) L N g hg hz n]
  exact rangeBound (e i) (hid i) n hb

end

private theorem allBound {C : ℕ → Type 1} [∀ i, Category.{0} (C i)] [∀ i, Abelian (C i)]
    (X : ∀ i, C i) (h : ∀ i, projectiveDimension (X i) < ⊤)
    (k : ℕ) (hk : ∀ᶠ i in atTop, HasProjectiveDimensionLE (X i) k) :
    ∃ n : ℕ, ∀ i, HasProjectiveDimensionLE (X i) n := by
  choose b hb using fun i => (projectiveDimension_ne_top_iff _).mp (h i).ne
  obtain ⟨a, ha⟩ := eventually_atTop.mp hk
  let n := max k ((Finset.range a).sup b)
  refine ⟨n, fun i => ?_⟩
  by_cases hi : a ≤ i
  · have := ha i hi
    exact hasProjectiveDimensionLT_of_ge (X i) (k+1) (n+1)
      (Nat.succ_le_succ (le_max_left _ _))
  · have := hb i
    have hbi : b i ≤ n := le_trans (Finset.le_sup (f := b)
      (Finset.mem_range.mpr (lt_of_not_ge hi))) (le_max_right _ _)
    exact hasProjectiveDimensionLT_of_ge (X i) (b i+1) (n+1) (Nat.succ_le_succ hbi)

end

/- The ring consists of a value at infinity and a sequence agreeing eventually
with its specializations. A finite set of generators admits a common cutoff. -/
set_option maxHeartbeats 1600000 in
theorem ofSequence (A : CommRingCat.{0})
    (r : ℕ) (ι : Type) [Finite ι] (w : ι → Fin r → A)
    (ha : ∀ J : Ideal A, J.FG → projectiveDimension (ModuleCat.of A ↥J) < ⊤)
    (htests : ∀ n : ℕ, ∃ (S : CommRingCat.{0}) (f : A →+* S),
      (∀ I : Ideal S, I.FG → projectiveDimension (ModuleCat.of S ↥I) < ⊤) ∧
      (∀ J : Ideal A, J.FG → Bound S ↥(Ideal.map f J) 2) ∧
      ¬ HasProjectiveDimensionLE (ModuleCat.of S
        ↥(Submodule.span S (Set.range fun j k => f (w j k)))) n) :

    ∃ R : CommRingCat.{u},
      (∀ I : Ideal R, I.FG → projectiveDimension (ModuleCat.of R ↥I) < ⊤) ∧
      ∃ M : ModuleCat.{v} R, Module.FinitePresentation R M ∧ projectiveDimension M = ⊤ := by
  choose B f hB using htests
  let R : Subring (A × (∀ i, B i)) :=
    { carrier := {x | ∀ᶠ i in atTop, x.2 i = f i x.1}
      zero_mem' := Eventually.of_forall fun i => (map_zero (f i)).symm
      one_mem' := Eventually.of_forall fun i => (map_one (f i)).symm
      add_mem' := by
        intro x y hx hy
        filter_upwards [hx, hy] with i hi hj
        change x.2 i + y.2 i = f i (x.1 + y.1)
        rw [hi, hj, map_add]
      neg_mem' := by
        intro x hx
        filter_upwards [hx] with i hi
        change -x.2 i = f i (-x.1)
        rw [hi, map_neg]
      mul_mem' := by
        intro x y hx hy
        filter_upwards [hx, hy] with i hi hj
        change x.2 i * y.2 i = f i (x.1 * y.1)
        rw [hi, hj, map_mul] }
  let q : R →+* A := (RingHom.fst _ _).comp R.subtype
  let p : ∀ i, R →+* B i := fun i =>
    (Pi.evalRingHom (fun j => ↥(B j)) i).comp ((RingHom.snd _ _).comp R.subtype)
  let diag : A → R := fun a => ⟨(a, fun i => f i a), Eventually.of_forall fun _ => rfl⟩
  let spike : ∀ i, B i → R := fun i b =>
    ⟨(0, Pi.single i b), by
      change ∀ᶠ j in atTop, (Pi.single i b : ∀ k, B k) j = f j 0
      filter_upwards [eventually_ne_atTop i] with j hj
      rw [Pi.single_eq_of_ne hj, map_zero]⟩
  let e : ℕ → R := fun i => spike i 1
  have hq : Function.Surjective q := fun a => ⟨diag a, rfl⟩
  have hp : ∀ i, Function.Surjective (p i) :=
    fun i b => ⟨spike i b, by change (Pi.single i b : ∀ k, B k) i = b; rw [Pi.single_eq_same]⟩
  have hqe (i) : q (e i) = 0 := rfl
  have hpe (i) : p i (e i) = 1 := Pi.single_eq_same i 1
  have hpe' (i j : ℕ) (h : i ≠ j) : p i (e j) = 0 := Pi.single_eq_of_ne h 1
  have hsep (x : R) (h : q x = 0) (g : ∀ i, p i x = 0) : x = 0 :=
    Subtype.ext (Prod.ext h (funext g))
  have hkill (i : ℕ) (x : R) (h : p i x = 0) : e i * x = 0 := by
    apply hsep
    · rw [map_mul, hqe, zero_mul]
    intro j
    rw [map_mul]
    by_cases hj : j = i
    · rw [hj, h, mul_zero]
    · rw [hpe' _ _ hj, zero_mul]
  have hid (i) : e i * e i = e i := by
    have t := hkill i (e i - 1) (by rw [map_sub, hpe, map_one, sub_self])
    rwa [mul_sub, mul_one, sub_eq_zero] at t
  have horth (i j) (h : i ≠ j) : e i * e j = 0 := hkill i _ (hpe' i j h)
  have hevent (x : R) : ∀ᶠ i in atTop, p i x = f i (q x) := x.property
  have hfin (x : R) (h : q x = 0) : ∀ᶠ i in atTop, p i x = 0 := by
    filter_upwards [hevent x] with i hi
    rw [hi, h, map_zero]
  let z : ι → Fin r → R := fun j k => diag (w j k)
  let L := Submodule.span R (Set.range z)
  have hL : L.FG := Submodule.fg_span (Set.finite_range z)
  have htop : projectiveDimension (ModuleCat.of R ↥L) = ⊤ := by
    by_contra h
    obtain ⟨n, hn⟩ := (projectiveDimension_ne_top_iff _).mp h
    exact (hB n).2.2 (vectorBound p e hp hpe hkill hid z n hn n)
  refine liftSequence R L hL ?_ (pdQuotient L htop)
  intro I hI
  have heq : ∀ᶠ i in atTop, Ideal.map (p i) I = Ideal.map (f i) (Ideal.map q I) := by
    obtain ⟨s, hs, hspan⟩ := Submodule.fg_def.mp hI
    have hs' : Ideal.span s = I := hspan
    have hall : ∀ᶠ i in atTop, ∀ x ∈ s, p i x = f i (q x) :=
      (eventually_all_finite hs).mpr fun x _ => hevent x
    filter_upwards [hall] with i hi
    rw [Ideal.map_map, ← hs', Ideal.map_span, Ideal.map_span]
    exact congrArg Ideal.span (Set.EqOn.image_eq hi)
  obtain ⟨k, hk⟩ := allBound (C := fun i => ModuleCat.{0} (B i))
    (fun i => ModuleCat.of (B i) ↥(Ideal.map (p i) I))
    (fun i => (hB i).1 _ (hI.map (p i))) 2 (by
      filter_upwards [heq] with i hi
      rw [hi]
      exact (hB i).2.1 _ (hI.map q))
  exact liftIdeal q p e hq hp hqe hpe hkill hid horth hsep hfin I
    (ha _ (hI.map q)) k hk

lemma groundBound (I : Ideal Ground) :
    projectiveDimension (ModuleCat.of Ground ↥I) < ⊤ := by
  let e := MvPolynomial.renameEquiv ℚ (Fintype.equivFin (Option Pos))
  exact lt_top_iff_ne_top.mpr ((projectiveDimension_ne_top_iff _).mpr
    ⟨Fintype.card (Option Pos),pd_all_of_ringEquiv e.toRingEquiv _ (globalPoly _) _⟩)

theorem result :
    ∃ R : CommRingCat.{u},
      (∀ I : Ideal R, I.FG → projectiveDimension (ModuleCat.of R ↥I) < ⊤) ∧
      ∃ M : ModuleCat.{v} R, Module.FinitePresentation R M ∧ projectiveDimension M = ⊤ := by
  exact ofSequence (CommRingCat.of Ground) 2 Col groundCol (fun I _ => groundBound I) stages

end MO327031.Assembly

-- The following is the full statement, with no assumptions on the construction.
open CategoryTheory
universe u v
theorem solution327031 :
    ∃ R : CommRingCat.{u},
      (∀ I : Ideal R, I.FG → projectiveDimension (ModuleCat.of R ↥I) < ⊤) ∧
      ∃ M : ModuleCat.{v} R, Module.FinitePresentation R M ∧ projectiveDimension M = ⊤ := by
  exact MO327031.Assembly.result

#print axioms solution327031
