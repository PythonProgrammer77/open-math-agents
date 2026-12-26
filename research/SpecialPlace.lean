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
