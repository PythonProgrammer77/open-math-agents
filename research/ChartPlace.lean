import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.FieldTheory.RatFunc.Valuation
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Zeros of derivations on rational function fields

A derivation of a rational function field over a finite field of characteristic 3
vanishes at a place. For nonconstant numerator of D(X), choose a place at a
factor of that numerator. Otherwise use the coordinate 1/X at infinity.
The final criterion applies to residue fields without a given algebra structure.
-/
open IsLocalRing Polynomial IntermediateField
noncomputable section
namespace ZeroPlace

section
variable {K : Type*} [Field K]

lemma zero (D : K → K) (add : ∀ x y, D (x+y) = D x + D y) : D 0 = 0 :=
  add_left_cancel (by simpa only [add_zero] using (add 0 0).symm :
    D 0 + D 0 = D 0 + 0)

lemma one (D : K → K) (mul : ∀ x y, D (x*y) = x*D y+y*D x) : D 1 = 0 := by
  have e := mul 1 1
  rw [one_mul,one_mul] at e
  exact add_left_cancel (e.symm.trans (add_zero _).symm)

lemma inverse (D : K → K) (mul : ∀ x y, D (x*y) = x*D y+y*D x)
    (x : K) (hx : x ≠ 0) : D (x⁻¹) = -(x⁻¹)^2 * D x := by
  have e := mul x x⁻¹
  rw [mul_inv_cancel₀ hx,one D mul] at e
  apply mul_left_cancel₀ hx
  rw [← mul_assoc x,mul_neg,neg_mul, sq,← mul_assoc,mul_inv_cancel₀ hx,one_mul]
  linear_combination -e

lemma annihilate {F : Type*} [Field F] [Fintype F] (f : F →+* K)
    (D : K → K) (mul : ∀ x y, D (x*y) = x*D y+y*D x)
    (h3 : (3:F) = 0) (x : F) : D (f x) = 0 := by
  have : CharP F 3 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 3)).mpr
    (by simpa only [Nat.cast_ofNat] using h3)
  obtain ⟨z,rfl⟩ := surjective_frobenius F 3 x
  have h : (3:K) = 0 := by simpa only [map_ofNat,map_zero] using congrArg f h3
  change D (f (z^3)) = _
  rw [map_pow,pow_succ,pow_two,mul,mul]
  linear_combination (f z)^2*D (f z)*h

lemma times (V : ValuationSubring K) {x y : K} (hx : x ∈ V) (hy : y ∈ V.nonunits) :
    x*y ∈ V.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff] at hy ⊢
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).mpr hx)) hy

lemma cancelUnit (V : ValuationSubring K) {x y : K} (_hx : x ∈ V)
    (hn : x ∉ V.nonunits) (h : x*y ∈ V.nonunits) : y ∈ V.nonunits := by
  have hz := mt ((V.mem_nonunits_iff_or (x := x)).mpr) hn
  have hi := not_or.mp hz
  have hm := times V (not_not.mp hi.2) h
  rwa [inv_mul_cancel_left₀ hi.1] at hm
end

section
variable {F K : Type*} [Field F] [Field K]
lemma notBad (V : ValuationSubring K) : (1:K) ∉ V.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff]
  simp

/-- A fraction in lowest terms in an integral coordinate has unit denominator. -/
lemma unitDen (V : ValuationSubring K) (e : F[X] →+* K) (hp : ∀ a, e a ∈ V)
    (a b : F[X]) (hab : IsCoprime a b) (x : K) (hx : x ∈ V) (he : x * e b = e a) :
    e b ∉ V.nonunits := by
  intro h
  have hn : e a ∈ V.nonunits := he ▸ times V hx h
  obtain ⟨u,v,huv⟩ := hab
  have hz := V.nonunits.add_mem (times V (hp u) hn) (times V (hp v) h)
  rw [← map_mul,← map_mul,← map_add,huv,map_one] at hz
  exact notBad V hz

lemma polynomials (V : ValuationSubring K) (e : F[X] →+* K)
    (D : K → K) (add : ∀ x y, D (x+y) = D x + D y)
    (mul : ∀ x y, D (x*y) = x*D y+y*D x) (hc : ∀ c, e (C c) ∈ V ∧ D (e (C c)) = 0)
    (ht : e X ∈ V) (hdt : D (e X) ∈ V.nonunits) :
    ∀ p, e p ∈ V ∧ D (e p) ∈ V.nonunits := by
  have prod (a b : K) (ha : a ∈ V ∧ D a ∈ V.nonunits) (hb : b ∈ V ∧ D b ∈ V.nonunits) :
      a*b ∈ V ∧ D (a*b) ∈ V.nonunits := by
    rw [mul]
    exact ⟨V.toSubring.mul_mem ha.1 hb.1,V.nonunits.add_mem (times V ha.1 hb.2) (times V hb.1 ha.2)⟩
  intro p
  induction p using Polynomial.induction_on with
  | C c => exact ⟨(hc c).1,by rw [(hc c).2];exact V.nonunits.zero_mem⟩
  | add p q a b =>
    rw [map_add,add]
    exact ⟨V.toSubring.add_mem a.1 b.1,V.nonunits.add_mem a.2 b.2⟩
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,map_mul]
    exact prod _ _ ih ⟨ht,hdt⟩

lemma inCoordinate (V : ValuationSubring K) (e : RatFunc F →+* K) (hs : Function.Surjective e)
    (D : K → K) (add : ∀ x y, D (x+y) = D x + D y)
    (mul : ∀ x y, D (x*y) = x*D y+y*D x)
    (hc : ∀ c, e (RatFunc.C c) ∈ V ∧ D (e (RatFunc.C c)) = 0)
    (ht : e RatFunc.X ∈ V) (hdt : D (e RatFunc.X) ∈ V.nonunits) :
    ∀ x ∈ V, D x ∈ V.nonunits := by
  let f := e.comp (algebraMap F[X] (RatFunc F))
  have hC (c : F) : f (C c) ∈ V ∧ D (f (C c)) = 0 := by
    simpa only [f,RingHom.comp_apply,RatFunc.algebraMap_C] using hc c
  have hX : f X = e RatFunc.X := by simp [f]
  have H := polynomials V f D add mul hC (hX.symm ▸ ht) (hX.symm ▸ hdt)
  intro x hx
  obtain ⟨z,rfl⟩ := hs x
  have e' : e z * f z.denom = f z.num := by
    have he := z.num_div_denom
    rw [div_eq_iff (RatFunc.algebraMap_ne_zero z.denom_ne_zero)] at he
    have h := congrArg e he.symm
    rw [map_mul] at h
    exact h
  have h := unitDen V f (fun p => (H p).1) _ _ z.isCoprime_num_denom _ hx e'
  apply cancelUnit V (H z.denom).1 h
  have he' := congrArg D e'
  rw [mul] at he'
  rw [eq_sub_of_add_eq' he']
  exact V.nonunits.sub_mem (H z.num).2 (times V hx (H z.denom).2)
end

section
variable {F : Type*} [Field F]

lemma finitePlace (g : RatFunc F) (hd : g.num.natDegree ≠ 0) :
    ∃ V : ValuationSubring (RatFunc F), (∀ a, RatFunc.C a ∈ V) ∧ RatFunc.X ∈ V ∧
      g ∈ V.nonunits := by
  let i := algebraMap F[X] (RatFunc F)
  let A := i.range
  let x : A := i.rangeRestrict g.num
  have h : Ideal.span {x} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    intro hx
    obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp hx
    obtain ⟨a,rfl⟩ := i.rangeRestrict_surjective b
    apply hd
    apply natDegree_eq_zero_of_isUnit
    apply isUnit_iff_exists_inv.mpr
    refine ⟨a, RatFunc.algebraMap_injective F ?_⟩
    rw [map_mul,map_one]
    exact congrArg A.subtype hb
  obtain ⟨V,hV,hm⟩ := Ideal.image_subset_nonunits_valuationSubring _ h
  have hp (a : F[X]) : i a ∈ V := hV (show i a ∈ A from ⟨a,rfl⟩)
  refine ⟨V,fun a => by simpa only [i,RatFunc.algebraMap_C] using hp (C a),
    by simpa only [i,RatFunc.algebraMap_X] using hp X,?_⟩
  have hn : i g.num ∈ V.nonunits := hm ⟨x,Ideal.subset_span (Set.mem_singleton x),rfl⟩
  have hu : i g.denom ∉ V.nonunits := by
    intro hz
    obtain ⟨u,v,huv⟩ := g.isCoprime_num_denom
    have h1 := V.nonunits.add_mem (times V (hp u) hn) (times V (hp v) hz)
    rw [← map_mul,← map_mul,← map_add,huv,map_one] at h1
    exact notBad V h1
  apply cancelUnit V (hp g.denom) hu
  have he : i g.num = g * i g.denom :=
    (div_eq_iff (RatFunc.algebraMap_ne_zero g.denom_ne_zero)).mp g.num_div_denom
  rwa [mul_comm,← he]

lemma inverted (F : Type*) [Field F] :
    ∃ e : RatFunc F ≃ₐ[F] RatFunc F, e RatFunc.X = (RatFunc.X)⁻¹ := by
  let t := (RatFunc.X : RatFunc F)⁻¹
  have ht : Transcendental F t := fun h => RatFunc.transcendental_X (IsAlgebraic.inv_iff.mp h)
  have h : F⟮t⟯ = ⊤ := by
    apply top_unique
    rw [← RatFunc.adjoin_X,adjoin_simple_le_iff]
    simpa only [t,inv_inv] using (F⟮t⟯).inv_mem (mem_adjoin_simple_self F t)
  exact ⟨(RatFunc.algEquivOfTranscendental t ht).trans
    ((IntermediateField.equivOfEq h).trans IntermediateField.topEquiv),
    RatFunc.algEquivOfTranscendental_X t ht⟩
end

section
lemma rationalZero (F : Type*) [Field F] [Fintype F] [CharP F 3]
    (D : RatFunc F → RatFunc F) (add : ∀ x y, D (x+y) = D x + D y)
    (mul : ∀ x y, D (x*y) = x*D y+y*D x) :
    ∃ V : ValuationSubring (RatFunc F), ∀ x ∈ V, D x ∈ V.nonunits := by
  classical
  have h3 : (3:F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 3
  have hC := annihilate RatFunc.C D mul h3
  let g := D RatFunc.X
  by_cases hd : g.num.natDegree = 0
  · let V := (RatFunc.inftyValuation F).valuationSubring
    have hg : g ∈ V := by
      by_cases hn : g = 0
      · rw [hn]; exact V.toSubring.zero_mem
      apply (Valuation.mem_valuationSubring_iff _ _).mpr
      change RatFunc.inftyValuationDef F g ≤ WithZero.exp (0:ℤ)
      rw [RatFunc.inftyValuation_of_nonzero F hn,WithZero.exp_le_exp,RatFunc.intDegree,hd]
      simp
    have hx : (RatFunc.X : RatFunc F)⁻¹ ∈ V.nonunits := by
      apply V.inv_mem_nonunits_iff.mpr
      right
      rw [show V = _ from rfl,Valuation.mem_valuationSubring_iff,RatFunc.inftyValuation.X]
      change ¬ WithZero.exp (1:ℤ) ≤ WithZero.exp (0:ℤ)
      rw [WithZero.exp_le_exp]
      decide
    obtain ⟨e,he⟩ := inverted F
    refine ⟨V,inCoordinate V e.toRingEquiv.toRingHom e.surjective D add mul ?_ ?_ ?_⟩
    · intro c
      change e (algebraMap F (RatFunc F) c) ∈ V ∧ D (e (algebraMap F (RatFunc F) c)) = 0
      rw [e.commutes]
      refine ⟨?_,hC c⟩
      by_cases hz : c = 0
      · rw [hz,map_zero]; exact V.toSubring.zero_mem
      exact (Valuation.mem_valuationSubring_iff _ _).mpr (RatFunc.inftyValuation.C F hz).le
    · change e RatFunc.X ∈ V
      rw [he]
      exact ValuationSubring.nonunits_le hx
    · change D (e RatFunc.X) ∈ V.nonunits
      rw [he,inverse D mul _ RatFunc.X_ne_zero,sq,mul_comm]
      exact times V hg (V.nonunits.neg_mem (V.nonunits.mul_mem hx hx))
  · obtain ⟨V,hc,hx,hg⟩ := finitePlace g hd
    exact ⟨V,inCoordinate V (RingHom.id _) Function.surjective_id D add mul
      (fun c => ⟨hc c,hC c⟩) hx hg⟩
end

section
variable {K : Type*} [Field K]

lemma rationalZeroOfEquiv {F : Type*} [Field F] [Fintype F] [CharP F 3]
    (e : K ≃+* RatFunc F) (D : K → K) (add : ∀ x y, D (x+y) = D x + D y)
    (mul : ∀ x y, D (x*y) = x*D y+y*D x) :
    ∃ V : ValuationSubring K, ∀ x ∈ V, D x ∈ V.nonunits := by
  let d (x : RatFunc F) := e (D (e.symm x))
  obtain ⟨V,hV⟩ := rationalZero F d (by intros; simp only [d,map_add,add])
    (by intros; simp only [d,map_mul,mul,map_add,RingEquiv.apply_symm_apply])
  refine ⟨V.comap e.toRingHom,fun x hx => ?_⟩
  have h := hV (e x) hx
  rw [show d (e x) = e (D x) by simp [d], V.mem_nonunits_iff_or, map_eq_zero,
    ← map_inv₀] at h
  exact (ValuationSubring.mem_nonunits_iff_or _).mpr h

lemma algebraicZero [CharP K 3] (D : K → K)
    (mul : ∀ x y, D (x*y) = x*D y+y*D x)
    (x : K) (p : ℤ[X]) (hp : ∃ i : ℕ, ¬ (3:ℤ) ∣ p.coeff i)
    (he : eval₂ (Int.castRingHom K) x p = 0) : D x = 0 := by
  classical
  let := ZMod.algebra K 3
  have h : IsAlgebraic (ZMod 3) x := by
    refine ⟨p.map (Int.castRingHom (ZMod 3)),?_,?_⟩
    · obtain ⟨i,hi⟩ := hp
      intro hz
      have eq := congrArg (fun q : (ZMod 3)[X] => q.coeff i) hz
      simp only [coeff_map,coeff_zero,Int.coe_castRingHom,ZMod.intCast_zmod_eq_zero_iff_dvd] at eq
      exact hi (by exact_mod_cast eq)
    · rw [aeval_def,eval₂_map,show (algebraMap (ZMod 3) K).comp (Int.castRingHom (ZMod 3)) =
        Int.castRingHom K by ext z;simp]
      exact he
  let E := (ZMod 3)⟮x⟯
  have : FiniteDimensional (ZMod 3) E := adjoin.finiteDimensional h.isIntegral
  have : Finite E := Module.finite_of_finite (ZMod 3)
  let := Fintype.ofFinite E
  have h3 : (3:E) = 0 := by exact_mod_cast CharP.cast_eq_zero E 3
  exact annihilate E.val.toRingHom D mul h3 ⟨x,mem_adjoin_simple_self (ZMod 3) x⟩

theorem obstruction [CharP K 3] (D : K → K) (add : ∀ x y, D (x+y) = D x + D y)
    (mul : ∀ x y, D (x*y) = x*D y+y*D x)
    (noZero : ∀ V : ValuationSubring K, ∃ x ∈ V, D x ∉ V.nonunits) :
    (∃ x : K, ∀ p : ℤ[X], (∃ i : ℕ, ¬ (3:ℤ) ∣ p.coeff i) →
      eval₂ (Int.castRingHom K) x p ≠ 0) ∧
    (∀ (F : Type) [Field F] [Fintype F], CharP F 3 → IsEmpty (K ≃+* RatFunc F)) := by
  constructor
  · obtain ⟨x,_,hx⟩ := noZero ⊤
    refine ⟨x,fun p hp he => hx ?_⟩
    rw [algebraicZero D mul x p hp he]
    exact NonUnitalSubring.zero_mem _
  · intro F _ _ h
    refine ⟨fun e => ?_⟩
    obtain ⟨V,hV⟩ := rationalZeroOfEquiv e D add mul
    obtain ⟨x,hx,hn⟩ := noZero V
    exact hn (hV x hx)
end
end ZeroPlace
end

/-!
# A scaling criterion at the special fibre

If a finite collection of Noetherian rings covers the valuations over three,
one can normalize a derivation simultaneously on these charts. A place
detecting nondivisibility on a chart gives a residue field derivation
which cannot have a zero, by lifting each place of the residue field.
-/
open IsLocalRing ZeroPlace
noncomputable section
namespace SpecialPlace
variable {K : Type*} [Field K]

lemma compose (R : ValuationSubring K) (W : ValuationSubring (ResidueField R)) :
    ∃ V : ValuationSubring K, V ≤ R ∧ ∀ x : K, x ∈ V →
      ∃ hx : x ∈ R, residue R ⟨x,hx⟩ ∈ W := by
  let A := (W.toSubring.comap (residue R)).map R.subtype
  have hzero (x : K) (hx : x ∈ R.nonunits) : x ∈ A := by
    obtain ⟨h,m⟩ := R.mem_nonunits_iff_exists_mem_maximalIdeal.mp hx
    refine ⟨⟨x,h⟩,?_,rfl⟩
    change residue R ⟨x,h⟩ ∈ W
    rw [(residue_eq_zero_iff _).mpr m]
    exact W.toSubring.zero_mem
  have h (x : K) : x ∈ A ∨ x⁻¹ ∈ A := by
    by_cases hx : x ∈ R
    · by_cases hi : x⁻¹ ∈ R
      · by_cases hz : x = 0
        · exact .inl (hz.symm ▸ A.zero_mem)
        let a : R := ⟨x,hx⟩
        let b : R := ⟨x⁻¹,hi⟩
        have he : a*b = 1 := Subtype.ext (mul_inv_cancel₀ hz)
        have e : (residue R a)⁻¹ = residue R b := inv_eq_of_mul_eq_one_right (by
          rw [← map_mul,he,map_one])
        rcases W.mem_or_inv_mem (residue R a) with ha | hb
        · exact .inl ⟨a,ha,rfl⟩
        · rw [e] at hb
          exact .inr ⟨b,hb,rfl⟩
      · exact .inl (hzero _ (R.mem_nonunits_iff_or.mpr (.inr hi)))
    · exact .inr (hzero _ (R.inv_mem_nonunits_iff.mpr (.inr hx)))
  refine ⟨ValuationSubring.ofSubring A h,?_,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact x.property
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨x.property,hx⟩

lemma descend (R : ValuationSubring K) (hm : maximalIdeal R = Ideal.span {(3:R)})
    (D : K → K) (add : ∀ x y, D (x+y) = D x + D y)
    (mul : ∀ x y, D (x*y) = x*D y+y*D x) (hD : ∀ x : R, D x ∈ R) :
    ∃ d : ResidueField R → ResidueField R,
      (∀ x y, d (x+y) = d x + d y) ∧ (∀ x y, d (x*y) = x*d y+y*d x) ∧
      (∀ x : R, d (residue R x) = residue R ⟨D x,hD x⟩) := by
  let f : R → R := fun x => ⟨D x,hD x⟩
  have hf (x y : R) : f (x+y) = f x + f y := Subtype.ext (add x y)
  have hg (x y : R) : f (x*y) = x*f y+y*f x := Subtype.ext (mul x y)
  have h3 : f 3 = 0 := by
    rw [show (3:R) = 1+1+1 by ring,hf,hf,show f 1 = 0 from Subtype.ext (one D mul),add_zero,add_zero]
  choose lift hl using (residue_surjective (R := R))
  let d := fun y => residue R (f (lift y))
  have he (x : R) : d (residue R x) = residue R (f x) := by
    have h : residue R (lift (residue R x) - x) = 0 := by rw [map_sub,hl,sub_self]
    rw [residue_eq_zero_iff,hm,Ideal.mem_span_singleton] at h
    obtain ⟨y,hy⟩ := h
    have h0 : residue R 3 = 0 := (residue_eq_zero_iff _).mpr
      (hm.symm ▸ Ideal.subset_span (Set.mem_singleton _))
    change residue R (f (lift (residue R x))) = _
    rw [sub_eq_iff_eq_add.mp hy,hf,hg,h3,mul_zero,add_zero,map_add,map_mul,h0,zero_mul,zero_add]
  refine ⟨d,?_,?_,he⟩
  · intro x y
    obtain ⟨u,rfl⟩ := residue_surjective x
    obtain ⟨v,rfl⟩ := residue_surjective y
    rw [← map_add,he,he,he,hf,map_add]
  · intro x y
    obtain ⟨u,rfl⟩ := residue_surjective x
    obtain ⟨v,rfl⟩ := residue_surjective y
    rw [← map_mul,he,he,he,hg,map_add,map_mul,map_mul]

lemma special [CharZero K] (R : ValuationSubring K) (hm : maximalIdeal R = Ideal.span {(3:R)})
    (D : K → K) (add : ∀ x y, D (x+y) = D x + D y)
    (mul : ∀ x y, D (x*y) = x*D y+y*D x) (hD : ∀ x : R, D x ∈ R)
    (good : ∀ V : ValuationSubring K, (3:K)⁻¹ ∉ V →
      ∃ x ∈ V, ∃ y ∈ V, y * D x = 1) :
    (∃ x : ResidueField R, ∀ p : Polynomial ℤ, (∃ i : ℕ, ¬ (3:ℤ) ∣ p.coeff i) →
      Polynomial.eval₂ (Int.castRingHom (ResidueField R)) x p ≠ 0) ∧
    (∀ (F : Type) [Field F] [Fintype F], CharP F 3 →
      IsEmpty (ResidueField R ≃+* RatFunc F)) := by
  have h3 : (3:R) ∈ maximalIdeal R := hm.symm ▸ Ideal.subset_span (Set.mem_singleton _)
  have hchar : CharP (ResidueField R) 3 :=
    (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 3)).mpr (by
      simpa only [map_ofNat,Nat.cast_ofNat] using (residue_eq_zero_iff _).mpr h3)
  obtain ⟨d,hd,hd',he⟩ := descend R hm D add mul hD
  apply obstruction d hd hd'
  intro W
  obtain ⟨V,hV,hW⟩ := compose R W
  have h : (3:K) ∈ R.nonunits := R.coe_mem_nonunits_iff.mpr h3
  obtain ⟨x,hx,y,hy,hxy⟩ := good V (fun h' =>
    (R.mem_nonunits_iff_or.mp h).elim (by norm_num) (fun hn => hn (hV h')))
  obtain ⟨hx',hxw⟩ := hW x hx
  obtain ⟨hy',hyw⟩ := hW y hy
  let a : R := ⟨x,hx'⟩
  let b : R := ⟨y,hy'⟩
  have e : b * (⟨D a,hD a⟩ : R) = 1 := Subtype.ext hxy
  refine ⟨residue R a,hxw,fun hn => notBad W ?_⟩
  have hb : residue R b ∈ W := hyw
  have hc := times W hb hn
  rwa [he,← map_mul,e,map_one] at hc

lemma overThree (K : Type*) [Field K] [CharZero K] :
    ∃ V : ValuationSubring K, (3:K)⁻¹ ∉ V := by
  let i := Int.castRingHom K
  let A := i.range
  have h : Ideal.span {(3:A)} ≠ ⊤ := by
    rw [Ne,Ideal.span_singleton_eq_top]
    intro h
    obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp h
    obtain ⟨a,rfl⟩ := i.rangeRestrict_surjective b
    apply Int.prime_three.not_isUnit
    apply isUnit_iff_exists_inv.mpr
    refine ⟨a,Int.cast_injective (α := K) ?_⟩
    rw [Int.cast_mul,Int.cast_ofNat,Int.cast_one]
    exact congrArg A.subtype hb
  obtain ⟨V,_,hv⟩ := Ideal.image_subset_nonunits_valuationSubring _ h
  have hv' : (3:K) ∈ V.nonunits := hv ⟨3,Ideal.subset_span (Set.mem_singleton _),rfl⟩
  exact ⟨V,(V.mem_nonunits_iff_or.mp hv').resolve_left (by norm_num)⟩

lemma bounded [CharZero K] (A : Subring K) [IsNoetherianRing A]
    (h : (3:K)⁻¹ ∉ A) {x : K} (hx : x ≠ 0) : ∃ n : ℕ, x/3^n ∉ A := by
  by_contra! h'
  have hx' : x ∈ A := by simpa using h' 0
  have he : Ideal.span {(3:A)} ≠ ⊤ := by
    rw [Ne,Ideal.span_singleton_eq_top,isUnit_iff_exists_inv]
    rintro ⟨y,hy⟩
    have hg : (3:K) * y.val = 1 := congrArg A.subtype hy
    exact h ((inv_eq_of_mul_eq_one_right hg).symm ▸ y.property)
  have hz : (⟨x,hx'⟩ : A) ∈ (⊥ : Ideal A) := by
    rw [← Ideal.iInf_pow_eq_bot_of_isDomain _ he,Ideal.mem_iInf]
    intro n
    rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    refine ⟨⟨_,h' n⟩,Subtype.ext ?_⟩
    change x = (3:K)^n * (x/3^n)
    rw [mul_div_cancel₀ _ (pow_ne_zero n (by norm_num : (3:K) ≠ 0))]
  exact hx (congrArg A.subtype (Ideal.mem_bot.mp hz))

lemma scale [CharZero K] {ι : Type*} [Finite ι] (A : ι → Subring K)
    [∀ i, IsNoetherianRing (A i)] (u : ι → K) (hu : ∀ i, u i ≠ 0)
    (cover : ∀ V : ValuationSubring K, (3:K)⁻¹ ∉ V → ∃ i, A i ≤ V.toSubring)
    (clear : ∀ i, ∃ n : ℕ, (3:K)^n / u i ∈ A i) :
    ∃ s : K, s ≠ 0 ∧ (∀ i, s / u i ∈ A i) ∧ ∃ i, (s / u i) / 3 ∉ A i := by
  classical
  choose m hm using clear
  obtain ⟨M,hM⟩ := Finite.bddAbove_range m
  have h0 (i : ι) : (3:K)^M / u i ∈ A i := by
    have h := (A i).mul_mem ((A i).pow_mem (show (3:K) ∈ A i from (3:A i).property)
      (M - m i)) (hm i)
    rwa [← mul_div_assoc, ← pow_add,Nat.sub_add_cancel (hM (Set.mem_range_self i))] at h
  let S (n : ℕ) := (3:K)^M/3^n
  have hs (n : ℕ) : S n ≠ 0 := div_ne_zero (pow_ne_zero M (by norm_num)) (pow_ne_zero n (by norm_num))
  let P (n : ℕ) := ∃ i, S n / u i ∉ A i
  have hp : ∃ n, P n := by
    obtain ⟨V,hV⟩ := overThree K
    obtain ⟨j,hj⟩ := cover V hV
    obtain ⟨n,hn⟩ := bounded (A j) (fun h => hV (hj h))
      (div_ne_zero (pow_ne_zero M (by norm_num : (3:K) ≠ 0)) (hu j))
    exact ⟨n,j,by rwa [div_right_comm] at hn⟩
  have hp0 : ¬ P 0 := by
    rintro ⟨i,hi⟩
    exact hi (by simpa only [S,pow_zero,div_one] using h0 i)
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (show Nat.find hp ≠ 0 from fun he => hp0 (he ▸ Nat.find_spec hp))
  refine ⟨S n,hs n,fun i => by_contra fun h => Nat.find_min hp
    (by omega : n < Nat.find hp) ⟨i,h⟩,?_⟩
  obtain ⟨i,hi⟩ := hn ▸ Nat.find_spec hp
  refine ⟨i,?_⟩
  rw [div_right_comm]
  rw [show S n / 3 = S (n+1) from by simp only [S,pow_succ,div_div]]
  exact hi

theorem criterion [CharZero K] {ι : Type*} [Finite ι] (A : ι → Subring K)
    [∀ i, IsNoetherianRing (A i)] (t : ι → K) (ht : ∀ i, t i ∈ A i)
    (D : K → K) (add : ∀ x y, D (x+y) = D x + D y)
    (mul : ∀ x y, D (x*y) = x*D y+y*D x) (hne : ∀ i, D (t i) ≠ 0)
    (cover : ∀ V : ValuationSubring K, (3:K)⁻¹ ∉ V → ∃ i, A i ≤ V.toSubring)
    (clear : ∀ i, ∃ n : ℕ, (3:K)^n / D (t i) ∈ A i)
    (vertical : ∀ i, ∀ x ∈ A i, x / 3 ∉ A i → ∃ R : ValuationSubring K,
      IsDiscreteValuationRing R ∧ maximalIdeal R = Ideal.span {(3:R)} ∧
      x⁻¹ ∈ R ∧ ∀ z : R, D z / D (t i) ∈ R) :
    ∃ R : ValuationSubring K, IsDiscreteValuationRing R ∧
      (∃ h3 : (3:K) ∈ R, maximalIdeal R = Ideal.span {⟨3,h3⟩}) ∧
      (∃ x : ResidueField R, ∀ p : Polynomial ℤ, (∃ i : ℕ, ¬ (3:ℤ) ∣ p.coeff i) →
        Polynomial.eval₂ (Int.castRingHom (ResidueField R)) x p ≠ 0) ∧
      (∀ (F : Type) [Field F] [Fintype F], CharP F 3 →
        IsEmpty (ResidueField R ≃+* RatFunc F)) := by
  obtain ⟨s,hs,hi,j,hj⟩ := scale A (fun i => D (t i)) hne cover clear
  obtain ⟨R,hR,hm,hx,hz⟩ := vertical j _ (hi j) hj
  refine ⟨R,hR,⟨(3:R).property,hm⟩,special R hm (fun x => D x / s) ?_ ?_ ?_ ?_⟩
  · intros; rw [add,add_div]
  · intros; rw [mul,add_div,mul_div_assoc,mul_div_assoc]
  · intro z
    have e : D z / s = D z / D (t j) * (s / D (t j))⁻¹ := by
      have := hne j
      field_simp
    rw [e]
    exact R.toSubring.mul_mem (hz z) hx
  · intro V hv
    obtain ⟨i,hiv⟩ := cover V hv
    exact ⟨t i,hiv (ht i),_,hiv (hi i),by
      have := hne i
      change s / D (t i) * (D (t i) / s) = 1
      field_simp⟩
end SpecialPlace
end

/-!
# Étale charts suffice

Localize at a prime containing a denominator ideal. In the horizontal case
the localized polynomial ring is a local PID. In the vertical case flatness
ensures we can take a prime lying over (3), using the denominator ideal
of x/3 when x is not divisible by 3. Formal unramifiedness gives the
maximal ideal equality and also controls derivatives via the quotient
by the submodule generated by the derivative of the parameter.
-/
open IsLocalRing
noncomputable section
namespace ChartPlace
variable {K : Type*} [Field K]

lemma atPrime (A : Subring K) [IsFractionRing A K] [IsNoetherianRing A]
    (p : Ideal A) [p.IsPrime] (hp : (maximalIdeal (Localization.AtPrime p)).IsPrincipal) :
    ∃ V : ValuationSubring K, A ≤ V.toSubring ∧
      (∀ b : A, b ∉ p → (b:K)⁻¹ ∈ V) ∧
      (∀ z ∈ V, ∃ a b : A, b ∉ p ∧ z * b = a) ∧
      (maximalIdeal (Localization.AtPrime p) = Ideal.span {(3:Localization.AtPrime p)} →
        maximalIdeal V = Ideal.span {(3:V)} ∧ IsNoetherianRing V) := by
  let B := Localization.subalgebra.ofField K p.primeCompl p.primeCompl_le_nonZeroDivisors
  have : IsLocalRing B := IsLocalization.AtPrime.isLocalRing B p
  have : IsNoetherianRing B := IsLocalization.isNoetherianRing p.primeCompl B inferInstance
  let e := (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) B).toRingEquiv
  have he : Ideal.map e (maximalIdeal (Localization.AtPrime p)) = maximalIdeal B :=
    map_ringEquiv_maximalIdeal e
  have hpr : (maximalIdeal B).IsPrincipal := by
    rw [← he]
    obtain ⟨x,hx⟩ := hp.principal
    rw [hx]
    have hx' : Ideal.map e (Ideal.span {x}) = Ideal.span {e x} := by
      rw [Ideal.map_span, Set.image_singleton]
    rw [hx']
    infer_instance
  have : ValuationRing B :=
    ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain B).out 4 1).mp hpr
  have hv (x : K) : x ∈ B.toSubring ∨ x⁻¹ ∈ B.toSubring := by
    rcases ValuationRing.isInteger_or_isInteger B x with ⟨b,rfl⟩|⟨b,hb⟩
    · exact .inl b.property
    · exact .inr (hb ▸ (show algebraMap B K b ∈ B.toSubring from b.property))
  let V := ValuationSubring.ofSubring B.toSubring hv
  refine ⟨V,?_,?_,?_,?_⟩
  · intro x hx
    exact B.algebraMap_mem (⟨x,hx⟩ : A)
  · intro b hb
    exact ⟨1,b,hb,by rw [map_one,one_mul];rfl⟩
  · rintro _ ⟨a,b,hb,rfl⟩
    have hb' : (b:K) ≠ 0 := fun h => hb (show b ∈ p from
      (show b = 0 from Subtype.ext h).symm ▸ p.zero_mem)
    exact ⟨a,b,hb,inv_mul_cancel_right₀ hb' a.val⟩
  · intro h3
    refine ⟨?_,(inferInstance : IsNoetherianRing B)⟩
    change maximalIdeal B = Ideal.span {(3:B)}
    rw [← he,h3,Ideal.map_span,Set.image_singleton,map_ofNat]

lemma denominators (A : Subring K) (x : K) (S : Submonoid A)
    (h : ∀ b ∈ S, (b:K) * x ∉ A) :
    ∃ p : Ideal A, p.IsPrime ∧ (∀ b ∈ S, b ∉ p) ∧
      ∀ b : A, (b:K) * x ∈ A → b ∈ p := by
  let I : Ideal A := {
    carrier := {a | (a:K) * x ∈ A}
    zero_mem' := by change (0:K) * x ∈ A;rw [zero_mul];exact A.zero_mem
    add_mem' := by
      intro a b ha hb
      change ((a:K)+b)*x ∈ A
      rw [add_mul]
      exact A.add_mem ha hb
    smul_mem' := by
      intro a b hb
      change (a:K)*b*x ∈ A
      rw [mul_assoc]
      exact A.mul_mem a.property hb }
  obtain ⟨p,hp,hle,hd⟩ := Ideal.exists_le_prime_disjoint I S
    (Set.disjoint_left.mpr (fun {b} hb hs => h b hs hb))
  exact ⟨p,hp,fun b hb h' => Set.disjoint_left.mp hd h' hb,fun _ hb => hle hb⟩

lemma localFailure (A : Subring K) (x : K) {p : Ideal A}
    (h : ∀ b : A, (b:K) * x ∈ A → b ∈ p)
    (V : ValuationSubring K) (hf : ∀ z ∈ V, ∃ a b : A, b ∉ p ∧ z * b = a) :
    x ∉ V := by
  intro hx
  obtain ⟨a,b,hb,he⟩ := hf x hx
  exact hb (h _ (by rw [mul_comm,he];exact a.property))

lemma localD (A : Subring K) (D : K → K) (mul : ∀ x y, D (x*y) = x*D y+y*D x)
    (u : K) (hu : ∀ a : A, D a / u ∈ A) {p : Ideal A}
    (V : ValuationSubring K) (hV : A ≤ V.toSubring)
    (hinv : ∀ b : A, b ∉ p → (b:K)⁻¹ ∈ V)
    (hf : ∀ z ∈ V, ∃ a b : A, b ∉ p ∧ z * b = a) :
    ∀ z : V, D z / u ∈ V := by
  intro z
  obtain ⟨a,b,hb,he⟩ := hf z z.property
  have hb' : (b:K) ≠ 0 := fun h => hb ((show b = 0 from Subtype.ext h).symm ▸ p.zero_mem)
  have ha := hV (hu a)
  rw [← he,mul,add_div,mul_div_assoc,mul_div_assoc] at ha
  have hc := V.toSubring.sub_mem ha (V.toSubring.mul_mem z.property (hV (hu b)))
  rw [add_sub_cancel_left] at hc
  simpa only [inv_mul_cancel_left₀ hb'] using! V.toSubring.mul_mem (hinv b hb) hc

lemma flatCancellation (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [Module.Flat R A] (p : Ideal R) [p.IsPrime] (r : R) (hr : r ∉ p)
    (x : A) (h : algebraMap R A r * x ∈ p.map (algebraMap R A)) :
    x ∈ p.map (algebraMap R A) := by
  let I := p.map (algebraMap R A)
  have : Module.Flat (R ⧸ p) (A ⧸ I) :=
    Module.Flat.of_linearEquiv (Algebra.TensorProduct.quotIdealMapEquivQuotTensor A p).toLinearEquiv
  have he : (Ideal.Quotient.mk p r) • (Ideal.Quotient.mk I x) = 0 := by
    rw [Algebra.smul_def,Ideal.Quotient.algebraMap_quotient_map_quotient,← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h
  exact Ideal.Quotient.eq_zero_iff_mem.mp ((smul_eq_zero.mp he).resolve_left
    (fun he' => hr (Ideal.Quotient.eq_zero_iff_mem.mp he')))

lemma unramified (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]
    [Algebra.FormallyUnramified R A] [Algebra.EssFiniteType R A]
    (q : Ideal R) [q.IsPrime] (p : Ideal A) [p.IsPrime] [p.LiesOver q] :
    letI := Localization.AtPrime.algebraOfLiesOver q p
    (maximalIdeal (Localization.AtPrime q)).map
      (algebraMap (Localization.AtPrime q) (Localization.AtPrime p)) =
        maximalIdeal (Localization.AtPrime p) := by
  let := Localization.AtPrime.algebraOfLiesOver q p
  have := Algebra.FormallyUnramified.of_isLocalization
    (Rₘ := Localization.AtPrime p) p.primeCompl
  have := Algebra.EssFiniteType.of_isLocalization (Localization.AtPrime p) p.primeCompl
  have := Algebra.FormallyUnramified.comp R A (Localization.AtPrime p)
  have := Algebra.EssFiniteType.comp R A (Localization.AtPrime p)
  have := Algebra.FormallyUnramified.of_restrictScalars R (Localization.AtPrime q) (Localization.AtPrime p)
  have := Algebra.EssFiniteType.of_comp R (Localization.AtPrime q) (Localization.AtPrime p)
  exact Algebra.FormallyUnramified.map_maximalIdeal

lemma third_mem [CharZero K] (A : Subring K) (z : A) :
    (z:K) / 3 ∈ A ↔ z ∈ Ideal.span {(3:A)} := by
  rw [Ideal.mem_span_singleton]
  constructor
  · intro hz
    refine ⟨⟨_,hz⟩,Subtype.ext ?_⟩
    change (z:K) = 3 * (z.val/3)
    rw [mul_div_cancel₀ _ (by norm_num : (3:K) ≠ 0)]
  · rintro ⟨w,rfl⟩
    change (3:K)*w / 3 ∈ A
    rw [mul_div_cancel_left₀ _ (by norm_num : (3:K) ≠ 0)]
    exact w.property

lemma verticalPrime [CharZero K] (A : Subring K) (R : Type*) [CommRing R] [Algebra R A]
    [Module.Flat R A] [Algebra.FormallyUnramified R A] [Algebra.EssFiniteType R A]
    (hR : (Ideal.span {(3:R)}).IsPrime)
    (x : A) (hx : (x:K) / 3 ∉ A) :
    ∃ (p : Ideal A) (_ : p.IsPrime),
      maximalIdeal (Localization.AtPrime p) = Ideal.span {(3:Localization.AtPrime p)} ∧
      ∀ b : A, (b:K) * ((x:K)/3) ∈ A → b ∈ p := by
  let q := Ideal.span {(3:R)}
  have : q.IsPrime := hR
  have eq : q.map (algebraMap R A) = Ideal.span {(3:A)} := by
    rw [show q = Ideal.span {(3:R)} from rfl,Ideal.map_span,Set.image_singleton,map_ofNat]
  let S := q.primeCompl.map (algebraMap R A)
  have h (b : A) (hb : b ∈ S) : (b:K) * ((x:K)/3) ∉ A := by
    obtain ⟨r,hr,rfl⟩ := hb
    intro h'
    have hg := flatCancellation R A q r hr x (eq.symm ▸ (third_mem A _).mp
      (by rwa [← mul_div_assoc] at h'))
    exact hx ((third_mem A x).mpr (eq ▸ hg))
  obtain ⟨p,hp,hs,hb⟩ := denominators A (x.val/3) S h
  have h3 : (3:A) ∈ p := by
    apply hb
    change (3:K) * (x.val/3) ∈ A
    rw [mul_div_cancel₀ _ (by norm_num : (3:K) ≠ 0)]
    exact x.property
  have hq : p.LiesOver q := by
    constructor
    apply le_antisymm
    · rw [show q = Ideal.span {(3:R)} from rfl,Ideal.span_singleton_le_iff_mem]
      change algebraMap R A 3 ∈ p
      rwa [map_ofNat]
    · intro r hr
      by_contra hn
      exact hs _ ⟨r,hn,rfl⟩ hr
  let := Localization.AtPrime.algebraOfLiesOver q p
  refine ⟨p,hp,?_,hb⟩
  have hq' : maximalIdeal (Localization.AtPrime q) = Ideal.span {(3:Localization.AtPrime q)} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal q]
    unfold q
    rw [Ideal.map_span,Set.image_singleton,map_ofNat]
  rw [← unramified R A q p,hq',Ideal.map_span,Set.image_singleton,map_ofNat]

lemma vertical [CharZero K] (A : Subring K) [IsFractionRing A K] [IsNoetherianRing A]
    (R : Type*) [CommRing R] [Algebra R A] [Module.Flat R A]
    [Algebra.FormallyUnramified R A] [Algebra.EssFiniteType R A]
    (hR : (Ideal.span {(3:R)}).IsPrime)
    (D : K → K) (mul : ∀ x y, D (x*y) = x*D y+y*D x)
    (u : K) (hu : ∀ a : A, D a / u ∈ A) (x : K) (hx : x ∈ A) (hx' : x/3 ∉ A) :
    ∃ V : ValuationSubring K, IsDiscreteValuationRing V ∧
      maximalIdeal V = Ideal.span {(3:V)} ∧ x⁻¹ ∈ V ∧ ∀ z : V, D z / u ∈ V := by
  obtain ⟨p,hp,hm,hh⟩ := verticalPrime A R hR ⟨x,hx⟩ hx'
  obtain ⟨V,hV,hb,hf,hm'⟩ := atPrime A p (by rw [hm];infer_instance)
  obtain ⟨h3,hn⟩ := hm' hm
  have hnf : ¬ IsField V := by
    rw [isField_iff_maximalIdeal_eq,h3,Ideal.span_singleton_eq_bot]
    exact fun h => (by norm_num : (3:K) ≠ 0) (congrArg V.subtype h)
  have hdvr : IsDiscreteValuationRing V :=
    ((IsDiscreteValuationRing.TFAE V hnf).out 4 0).mp (by rw [h3];infer_instance)
  refine ⟨V,hdvr,h3,?_,localD A D mul u hu V hV hb hf⟩
  by_contra hxinv
  have hn' := V.mem_nonunits_iff_or.mpr (.inr hxinv)
  have ha := (V.coe_mem_nonunits_iff (a := ⟨x,hV hx⟩)).mp hn'
  rw [h3] at ha
  exact localFailure A _ hh V hf ((third_mem V.toSubring _).mpr ha)

open Polynomial

lemma invertThree {R S : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] (f : R →+* S) (h : Prime (3:R)) (h3 : IsUnit (3:S))
    {a : R} (ha : a ≠ 0) : IsUnit (f a) := by
  obtain ⟨n,hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible ha h.irreducible
  exact (hn.map f).symm.isUnit (by rw [map_pow,map_ofNat]; exact h3.pow n)

lemma polynomialPrincipal (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (h : Prime (3:R)) (q : Ideal R[X]) [q.IsPrime] (hq : (3:R[X]) ∉ q) :
    (maximalIdeal (Localization.AtPrime q)).IsPrincipal := by
  let B := Localization.AtPrime q
  let i := algebraMap R[X] B
  have h3 : IsUnit (3:B) := by
    simpa only [map_ofNat] using (IsLocalization.AtPrime.isUnit_to_map_iff B q 3).mpr hq
  let f := i.comp C
  have hu (s : nonZeroDivisors R) : IsUnit (f s) :=
    invertThree f h h3 (mem_nonZeroDivisors_iff_ne_zero.mp s.property)
  let g : FractionRing R →+* B := IsLocalization.lift hu
  let j := eval₂RingHom g (i X)
  let φ := mapRingHom (algebraMap R (FractionRing R))
  have hi : j.comp φ = i := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [j,φ,RingHom.comp_apply,coe_mapRingHom,map_C,coe_eval₂RingHom,eval₂_C]
      exact IsLocalization.lift_eq hu a
    · simp [j,φ]
  let m := maximalIdeal B
  have hm : m = Ideal.map j (Ideal.map φ q) := by
    rw [Ideal.map_map,hi]
    exact (IsLocalization.AtPrime.map_eq_maximalIdeal q B).symm
  change m.IsPrincipal
  rw [hm]
  infer_instance

lemma horizontalPrime (A : Subring K) (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra R[X] A]
    [Algebra.FormallyUnramified R[X] A] [Algebra.EssFiniteType R[X] A]
    (hR : Prime (3:R)) (p : Ideal A) [p.IsPrime] (h3 : (3:A) ∉ p) :
    (maximalIdeal (Localization.AtPrime p)).IsPrincipal := by
  let q := p.under R[X]
  have hq : (3:R[X]) ∉ q := by
    change algebraMap R[X] A 3 ∉ p
    rwa [map_ofNat]
  let := Localization.AtPrime.algebraOfLiesOver q p
  rw [← unramified R[X] A q p]
  have := polynomialPrincipal R hR q hq
  infer_instance

open Polynomial
lemma rationals [CharZero K] (V : ValuationSubring K) {R : Type*}
    [CommRing R] [IsDomain R] [CharZero R] [IsDiscreteValuationRing R]
    (f : R →+* V) (h : Prime (3:R)) (hv : (3:K)⁻¹ ∈ V) (q : ℚ) : (q:K) ∈ V := by
  have h3 : IsUnit (3:V) := isUnit_iff_exists_inv.mpr ⟨⟨_,hv⟩,Subtype.ext
    (mul_inv_cancel₀ (by norm_num : (3:K) ≠ 0))⟩
  have hd : IsUnit (q.den:V) := by
    simpa only [map_natCast] using invertThree f h h3
      (Nat.cast_ne_zero.mpr q.den_ne_zero)
  obtain ⟨a,ha⟩ := isUnit_iff_exists_inv.mp hd
  have e : (q.den:K) * a.val = 1 := congrArg V.subtype ha
  rw [Rat.cast_def,div_eq_mul_inv,inv_eq_of_mul_eq_one_right e]
  exact V.toSubring.mul_mem (show (q.num:K) ∈ V from (q.num:V).property) a.property

lemma horizontal [CharZero K] (A : Subring K) [IsFractionRing A K] [IsNoetherianRing A]
    (R : Type*) [CommRing R] [IsDomain R] [CharZero R] [IsDiscreteValuationRing R]
    [Algebra R[X] A] [Algebra.FormallyUnramified R[X] A] [Algebra.EssFiniteType R[X] A]
    (hR : Prime (3:R)) (D : K → K) (mul : ∀ x y, D (x*y) = x*D y+y*D x)
    (u : K) (hu : ∀ a : A, D a / u ∈ A)
    (good : ∀ V : ValuationSubring K, (∀ q : ℚ, (q:K) ∈ V) →
      ∃ x ∈ V, ∃ y ∈ V, y * D x = 1) :
    ∃ n : ℕ, (3:K)^n / u ∈ A := by
  by_contra! h
  have hs (b : A) (hb : b ∈ Submonoid.powers (3:A)) : (b:K) * (1/u) ∉ A := by
    obtain ⟨n,rfl⟩ := hb
    rw [← mul_div_assoc,mul_one]
    exact h n
  obtain ⟨p,hp,hn,hx⟩ := denominators A _ _ hs
  have h3 : (3:A) ∉ p := hn _ (Submonoid.mem_powers _)
  obtain ⟨V,hV,hb,hf,_⟩ := atPrime A p (horizontalPrime A R hR p h3)
  let f := (Subring.inclusion (show A ≤ V.toSubring from hV)).comp ((algebraMap R[X] A).comp C)
  obtain ⟨x,hx',y,hy,he⟩ := good V (rationals V f hR (hb 3 h3))
  have h' := localD A D mul u hu V hV hb hf ⟨x,hx'⟩
  have hg : y * (D x / u) ∈ V := V.toSubring.mul_mem hy h'
  rw [← mul_div_assoc,he] at hg
  exact localFailure A _ hx V hf hg

lemma constrain (A : Subring K) (R : Type*) [CommRing R] [Algebra R A]
    [Algebra.FormallyUnramified R A]
    (D : K → K) (add : ∀ x y, D (x+y) = D x + D y)
    (mul : ∀ x y, D (x*y) = x*D y+y*D x)
    (M : Submodule A K) (h : ∀ a : R, D (algebraMap R A a) ∈ M) :
    ∀ b : A, D b ∈ M := by
  let : Algebra R K := ((algebraMap A K).comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A K := IsScalarTower.of_algebraMap_eq' rfl
  let f : A →ₗ[R] K ⧸ M := {
    toFun := fun a => M.mkQ (D a)
    map_add' := by
      intro a b
      change M.mkQ (D ((a:K)+b)) = _
      rw [add,map_add]
    map_smul' := by
      intro r a
      rw [Algebra.smul_def]
      change M.mkQ (D ((algebraMap R A r:K) * a)) = (algebraMap R A r) • M.mkQ (D a)
      have hz : M.mkQ (D (algebraMap R A r)) = 0 := (Submodule.Quotient.mk_eq_zero M).mpr (h r)
      rw [mul,map_add]
      change M.mkQ ((algebraMap R A r) • D a) + M.mkQ (a • D (algebraMap R A r)) = _
      rw [map_smul,map_smul,hz,smul_zero,add_zero] }
  let d : Derivation R A (K ⧸ M) := Derivation.mk' f (by
    intro a b
    change M.mkQ (D ((a:K)*b)) = a • M.mkQ (D b) + b • M.mkQ (D a)
    rw [mul,map_add]
    change M.mkQ (a • D b) + M.mkQ (b • D a) = _
    rw [map_smul,map_smul])
  intro b
  have he : d b = 0 := by
    rw [← d.liftKaehlerDifferential_comp_D,Subsingleton.elim (KaehlerDifferential.D R A b) 0,map_zero]
  exact (Submodule.Quotient.mk_eq_zero M).mp he

lemma nonzero (A : Subring K) [IsFractionRing A K]
    (D : K → K) (mul : ∀ x y, D (x*y) = x*D y+y*D x)
    (hne : ∃ x, D x ≠ 0) (u : K)
    (h : ∀ a : A, D a ∈ Submodule.span A {u}) :
    u ≠ 0 ∧ ∀ a : A, D a / u ∈ A := by
  have hu : u ≠ 0 := by
    rintro rfl
    have hz (a : A) : D a = 0 := by
      obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp (h a)
      exact hb.symm.trans (smul_zero _)
    obtain ⟨x,hx⟩ := hne
    obtain ⟨a,b,hb,e⟩ := IsFractionRing.div_surjective A x
    have hb' : (b:K) ≠ 0 := fun hh => (mem_nonZeroDivisors_iff_ne_zero.mp hb) (Subtype.ext hh)
    apply hx
    have he := congrArg D ((div_eq_iff hb').mp e)
    change D a = D (x * b) at he
    rwa [hz,mul,hz,mul_zero,zero_add,eq_comm,mul_eq_zero,or_iff_right hb'] at he
  refine ⟨hu,fun a => ?_⟩
  obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp (h a)
  rw [show D a = (b:K) * u from hb.symm,mul_div_cancel_right₀ _ hu]
  exact b.property


open Polynomial

lemma constants [CharZero K] {R : Type*} [CommRing R]
    (S : Submonoid ℤ) [IsLocalization S R] (f : R →+* K)
    (D : K → K) (add : ∀ x y, D (x+y) = D x + D y)
    (mul : ∀ x y, D (x*y) = x*D y+y*D x) (r : R) : D (f r) = 0 := by
  let d : K →+ K := ⟨⟨D,ZeroPlace.zero D add⟩,add⟩
  have hi (n : ℤ) : D (n:K) = 0 := by
    change d (n:K) = _
    rw [← zsmul_one,map_zsmul,show d 1 = 0 from ZeroPlace.one D mul,smul_zero]
  obtain ⟨⟨a,b⟩,he⟩ := IsLocalization.surj S r
  have he' := congrArg f he
  have hb := (IsLocalization.map_units R b).map f
  simp only [algebraMap_int_eq,Int.coe_castRingHom,map_mul,map_intCast] at he' hb
  have h := congrArg D he'
  rw [mul,hi,hi,mul_zero,zero_add] at h
  exact (mul_eq_zero.mp h).resolve_left hb.ne_zero

lemma parameter [CharZero K] (A : Subring K) [IsFractionRing A K]
    (R : Type*) [CommRing R] (S : Submonoid ℤ) [IsLocalization S R]
    [Algebra R[X] A] [Algebra.FormallyUnramified R[X] A]
    (D : K → K) (add : ∀ x y, D (x+y) = D x + D y)
    (mul : ∀ x y, D (x*y) = x*D y+y*D x) (hne : ∃ x, D x ≠ 0) :
    ∃ t ∈ A, D t ≠ 0 ∧ ∀ a : A, D a / D t ∈ A := by
  let f := algebraMap R[X] A
  let M := Submodule.span A {D (f X)}
  refine ⟨_,(f X).property,nonzero A D mul hne _ (constrain A R[X] D add mul M ?_)⟩
  intro p
  change D (f p) ∈ M
  induction p using Polynomial.induction_on with
  | C c =>
    have h := constants S (A.subtype.comp (f.comp C)) D add mul c
    change D (f (C c)) = 0 at h
    rw [h]
    exact M.zero_mem
  | add p q hp hq =>
    rw [map_add]
    change D ((f p:K)+f q) ∈ M
    rw [add]
    exact M.add_mem hp hq
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,map_mul]
    change D ((f (C a * X ^ n):K)*f X) ∈ M
    rw [mul]
    exact M.add_mem (M.smul_mem (f (C a * X ^ n)) (Submodule.subset_span
      (Set.mem_singleton (D (f X))))) (M.smul_mem (f X) ih)

open Polynomial

/-- The algebraic part of the smooth model argument. A finite cover by
étale coordinates suffices to detect a special component whose function
field is neither algebraic nor rational over a finite field. -/
theorem charts [CharZero K] (R : Type*) [CommRing R] [IsDomain R] [CharZero R]
    [IsDiscreteValuationRing R] (hR : Prime (3:R)) (S : Submonoid ℤ) [IsLocalization S R]
    {ι : Type*} [Finite ι] (A : ι → Subring K) [∀ i, IsFractionRing (A i) K]
    [∀ i, IsNoetherianRing (A i)] [∀ i, Algebra R[X] (A i)]
    [∀ i, Module.Flat R[X] (A i)] [∀ i, Algebra.FormallyUnramified R[X] (A i)]
    [∀ i, Algebra.EssFiniteType R[X] (A i)]
    (cover : ∀ V : ValuationSubring K, (3:K)⁻¹ ∉ V → ∃ i, A i ≤ V.toSubring)
    (D : K → K) (add : ∀ x y, D (x+y) = D x + D y)
    (mul : ∀ x y, D (x*y) = x*D y+y*D x)
    (good : ∀ V : ValuationSubring K, (∀ q : ℚ, (q:K) ∈ V) →
      ∃ x ∈ V, ∃ y ∈ V, y * D x = 1) :
    ∃ V : ValuationSubring K, IsDiscreteValuationRing V ∧
      (∃ h3 : (3:K) ∈ V, maximalIdeal V = Ideal.span {⟨3,h3⟩}) ∧
      (∃ x : ResidueField V, ∀ p : ℤ[X], (∃ i : ℕ, ¬ (3:ℤ) ∣ p.coeff i) →
        eval₂ (Int.castRingHom (ResidueField V)) x p ≠ 0) ∧
      (∀ (F : Type) [Field F] [Fintype F], CharP F 3 →
        IsEmpty (ResidueField V ≃+* RatFunc F)) := by
  obtain ⟨x,_,y,_,hy⟩ := good ⊤ (fun _ => ValuationSubring.mem_top _)
  have hn : ∃ z, D z ≠ 0 := ⟨x,fun h => zero_ne_one (by rwa [h,mul_zero] at hy)⟩
  choose t ht hne hdt using fun i => parameter (A i) R S D add mul hn
  have h3 : (Ideal.span {(3:R[X])}).IsPrime := by
    have h : Prime (3:R[X]) := by simpa only [map_ofNat] using prime_C_iff.mpr hR
    exact (Ideal.span_singleton_prime h.ne_zero).mpr h
  exact SpecialPlace.criterion A t ht D add mul hne cover
    (fun i => horizontal (A i) R hR D mul _ (hdt i) good)
    (fun i => vertical (A i) R[X] h3 D mul _ (hdt i))
end ChartPlace
end
