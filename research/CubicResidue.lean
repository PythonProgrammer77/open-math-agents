import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-!
# Residues of a pure cubic extension at an unramified prime over three

For MathOverflow 244299 by @PythonProgrammer77 and Codex.
Motivated by @Harry-Jing's valuation argument and @csjune's reduction.
Use a direct Newton estimate when the residue of the normalized cubic
generator is in the base. Otherwise the residues of the three basis
elements are independent and no cancellation of negative orders occurs.
-/
open Polynomial IsLocalRing IsDiscreteValuationRing
noncomputable section
namespace CubicPlace
section
/-- A root of X³-c over a field of characteristic 3 satisfies no
quadratic relation over the field unless the root itself lies there. -/
lemma independent {k l : Type*} [Field k] [Field l] (f : k →+* l)
    (h3 : (3:l) = 0) (u : l) (hc : u^3 ∈ Set.range f) (hu : u ∉ Set.range f)
    (a b c : k) (e : f a + f b * u + f c * u^2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  obtain ⟨d,hd⟩ := hc
  have lin (x y : k) (h : f x + f y*u = 0) : x = 0 ∧ y = 0 := by
    by_cases hy : y = 0
    · subst y
      simp at h
      exact ⟨f.injective (by simpa using h),rfl⟩
    have hn : f y ≠ 0 := (map_ne_zero_iff f f.injective).mpr hy
    exact (hu ⟨-x/y,by rw [map_div₀,map_neg,div_eq_iff hn,mul_comm u];linear_combination -h⟩).elim
  by_cases he : c = 0
  · subst c
    have h := lin a b (by simpa using e)
    exact ⟨h.1,h.2,rfl⟩
  have h := lin (c^2*d-b*a) (c*a-b^2) (by
    simp only [map_sub,map_mul,map_pow,hd]
    linear_combination (f c*u-f b)*e)
  have heq : f c*f a = (f b)^2 := by rw [← map_mul,← map_pow,sub_eq_zero.mp h.2]
  have hz : (f c*u-f b)^2 = 0 := by
    linear_combination f c*e - heq - f c*f b*u*h3
  have hn : f c ≠ 0 := (map_ne_zero_iff f f.injective).mpr he
  exact (hu ⟨b/c,by rw [map_div₀,div_eq_iff hn,mul_comm u]
                    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hz)).symm⟩).elim
end

section
variable {A : Type*} [CommRing A] [IsDomain A] [IsLocalRing A]

omit [IsDomain A] [IsLocalRing A] in
lemma threeMem (B : Subring A) : (3:A) ∈ B := by
  rw [show (3:A) = 1+1+1 by ring]
  exact B.add_mem (B.add_mem B.one_mem B.one_mem) B.one_mem

omit [IsDomain A] in
lemma threeResidue (hm : maximalIdeal A = Ideal.span {(3:A)}) :
    (3 : ResidueField A) = 0 := by
  have h : (3:A) ∈ maximalIdeal A := hm.symm ▸ Ideal.subset_span (Set.mem_singleton _)
  simpa only [map_ofNat] using (residue_eq_zero_iff _).mpr h

omit [IsDomain A] in
lemma divide (hm : maximalIdeal A = Ideal.span {(3:A)}) (a : A) (ha : residue A a = 0) :
    ∃ b, a = 3*b := by
  rw [residue_eq_zero_iff,hm,Ideal.mem_span_singleton] at ha
  exact ha

/-- Hensel approximation even though the derivative vanishes in the residue
field. A first approximation modulo 3 makes the quadratic error small enough. -/
lemma refineUnit (hm : maximalIdeal A = Ideal.span {(3:A)}) (h3 : (3:A) ≠ 0)
    (B : Subring A) (sat : ∀ x y : A, x ∈ B → x ≠ 0 → x*y ∈ B → y ∈ B)
    (u : A) (hu : IsUnit u) (hc : u^3 ∈ B)
    (h : ∃ a ∈ B, residue A a = residue A u) (n : ℕ) :
    ∃ a ∈ B, ∃ b, u = a + 3^(n+1)*b := by
  induction n with
  | zero =>
    obtain ⟨a,ha,e⟩ := h
    obtain ⟨b,hb⟩ := divide hm (u-a) (by rw [map_sub,e,sub_self])
    exact ⟨a,ha,b,by rw [pow_one,← hb];ring⟩
  | succ n ih =>
    obtain ⟨a,ha,b,hb⟩ := ih
    have hua : IsUnit a := by
      apply (residue_ne_zero_iff_isUnit _).mp
      have hz := (residue_ne_zero_iff_isUnit _).mpr hu
      rw [hb,map_add,map_mul,map_pow,map_ofNat,threeResidue hm,zero_pow (by omega),
        zero_mul,add_zero] at hz
      exact hz
    obtain ⟨c,he⟩ : a^2 ∣ (3:A)^n*b^2*(a+3^n*b) := (hua.pow 2).dvd
    refine ⟨u + 3^(n+1+1)*c,?_, -c,by ring⟩
    apply sat (3*a^2) _ (B.mul_mem (threeMem B) (B.pow_mem ha _))
      (mul_ne_zero h3 (pow_ne_zero _ hua.ne_zero))
    have eq : 3*a^2*(u + 3^(n+1+1)*c) = u^3 + (a^3+a^3) := by
      rw [hb]
      simp only [pow_succ (3:A)]
      linear_combination -27*(3:A)^n*he
    rw [eq]
    exact B.add_mem hc (B.add_mem (B.pow_mem ha _) (B.pow_mem ha _))
end

section
variable {A : Type*} [CommRing A] [IsDomain A] [IsLocalRing A]
  {k : Type*} [Field k]

omit [IsDomain A] [IsLocalRing A] in
lemma cubeAdd {E : Type*} [Field E] (h : (3:E) = 0) (x y : E) :
    (x+y)^3 = x^3 + y^3 := by
  linear_combination (x*y*(x+y))*h

/-- Reduce a fraction with numerator quadratic in the cubic generator.
The proof works inside the given local domain, prior to choosing a
description of its fraction field. -/
lemma cubeResidue (hm : maximalIdeal A = Ideal.span {(3:A)}) (h3 : (3:A) ≠ 0)
    (B : Subring A) (sat : ∀ x y : A, x ∈ B → x ≠ 0 → x*y ∈ B → y ∈ B)
    (f : k →+* ResidueField A) (range : ∀ x, residue A x ∈ Set.range f ↔ ∃ a ∈ B, residue A a = residue A x)
    (u : A) (hu : IsUnit u) (hc : u^3 ∈ B)
    (x : A) (n : ℕ) (a b c : A) (ha : a ∈ B) (hb : b ∈ B) (hd : c ∈ B)
    (h : 3^n*x = a + b*u + c*u^2) :
    (residue A x)^3 ∈ Set.range f := by
  have ret (r : A) (hr : r ∈ B) := (range r).mpr ⟨r,hr,rfl⟩
  by_cases he : residue A u ∈ Set.range f
  · obtain ⟨v,hv,t,ht⟩ := refineUnit hm h3 B sat u hu hc ((range u).mp he) n
    let w := t * (b+c*(u+v))
    have hw : x - 3*w ∈ B := by
      apply sat (3^n) _ (B.pow_mem (threeMem B) _) (pow_ne_zero _ h3)
      have e : 3^n*(x-3*w) = a + b*v + c*v^2 := by
        unfold w
        linear_combination h + (b+c*(u+v))*ht
      rw [e]
      exact B.add_mem (B.add_mem ha (B.mul_mem hb hv)) (B.mul_mem hd (B.pow_mem hv _))
    have ex := ret _ hw
    rw [map_sub,map_mul,map_ofNat,threeResidue hm,zero_mul,sub_zero] at ex
    obtain ⟨r,hr⟩ := ex
    exact ⟨r^3,by rw [map_pow,hr]⟩
  have hc' := ret _ hc
  rw [map_pow] at hc'
  obtain ⟨d,hd'⟩ := hc'
  induction n generalizing a b c with
  | zero =>
    rw [pow_zero,one_mul] at h
    obtain ⟨r,hr⟩ := ret a ha
    obtain ⟨s,hs⟩ := ret b hb
    obtain ⟨t,ht⟩ := ret c hd
    refine ⟨r^3+s^3*d+t^3*d^2,?_⟩
    rw [h,map_add,map_add,map_mul,map_mul,map_pow,map_pow,map_pow,map_pow,hd',hr,hs,ht,
      map_add,map_add,map_mul,map_mul,map_pow,cubeAdd (threeResidue hm),cubeAdd (threeResidue hm)]
    ring
  | succ n ih =>
    obtain ⟨r,hr⟩ := ret a ha
    obtain ⟨s,hs⟩ := ret b hb
    obtain ⟨t,ht⟩ := ret c hd
    have hh := congrArg (residue A) h
    rw [map_mul,map_pow,map_ofNat,threeResidue hm,zero_pow (by omega),zero_mul,map_add,
      map_add,map_mul,map_mul,map_pow,← hr,← hs,← ht] at hh
    obtain ⟨rfl,rfl,rfl⟩ := independent f (threeResidue hm) _ ⟨d,hd'⟩ he r s t hh.symm
    obtain ⟨a',ha'⟩ := divide hm a (hr.symm.trans (map_zero f))
    obtain ⟨b',hb'⟩ := divide hm b (hs.symm.trans (map_zero f))
    obtain ⟨c',hc'⟩ := divide hm c (ht.symm.trans (map_zero f))
    subst a b c
    refine ih a' b' c' (sat _ _ (threeMem B) h3 ha) (sat _ _ (threeMem B) h3 hb)
      (sat _ _ (threeMem B) h3 hd) (mul_left_cancel₀ h3 ?_)
    rw [pow_succ] at h
    linear_combination h
end

section
variable {F K : Type*} [Field F] [Field K]

def restrictMap (R : ValuationSubring K) (f : F →+* K) : R.comap f →+* R :=
  (f.comp (R.comap f).subtype).codRestrict R (fun x => x.property)

instance restrictLocal (R : ValuationSubring K) (f : F →+* K) :
    IsLocalHom (restrictMap R f) where
  map_nonunit a ha := by
    obtain ⟨b,hb⟩ := ha.exists_right_inv
    have hh : f a * (b:K) = 1 := congrArg (fun x : R => x.val) hb
    have inv : f (a.val⁻¹) = (b:K) := by
      rw [map_inv₀]
      exact inv_eq_of_mul_eq_one_right hh
    refine isUnit_iff_exists_inv.mpr ⟨⟨a.val⁻¹,ValuationSubring.mem_comap.mpr
      (inv.symm ▸ b.property)⟩,Subtype.ext ?_⟩
    change a.val*a.val⁻¹ = 1
    apply f.injective
    rw [map_mul,inv,map_one,hh]

lemma restrictResidue (R : ValuationSubring K) (f : F →+* K) (x : R) :
    residue R x ∈ Set.range (ResidueField.map (restrictMap R f)) ↔
    ∃ a ∈ f.fieldRange.toSubring.comap R.subtype, residue R a = residue R x := by
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨t,rfl⟩ := residue_surjective y
    rw [ResidueField.map_residue] at hy
    exact ⟨restrictMap R f t,show f t ∈ f.fieldRange from ⟨_,rfl⟩,hy⟩
  · rintro ⟨a,ha,he⟩
    obtain ⟨t,ht⟩ := RingHom.mem_fieldRange.mp (show a.val ∈ f.fieldRange from ha)
    let y : R.comap f := ⟨t,ValuationSubring.mem_comap.mpr (ht.symm ▸ a.property)⟩
    have hy : restrictMap R f y = a := Subtype.ext ht
    exact ⟨residue _ y,by rw [ResidueField.map_residue,hy,he]⟩

lemma saturated (R : ValuationSubring K) (E : Subfield K) (x y : R)
    (hx : x ∈ E.toSubring.comap R.subtype) (h : x ≠ 0) (hxy : x*y ∈ E.toSubring.comap R.subtype) :
    y ∈ E.toSubring.comap R.subtype := by
  have hn : R.subtype x ≠ 0 := fun e => h (Subtype.ext e)
  have hm : R.subtype (x*y) / R.subtype x ∈ E := E.div_mem hxy hx
  rw [map_mul,mul_div_cancel_left₀ _ hn] at hm
  exact hm
end

section
variable {K : Type*} [Field K] (R : ValuationSubring K) [IsDiscreteValuationRing R]

lemma clearThree (hm : maximalIdeal R = Ideal.span {(3:R)}) (x : K) :
    ∃ n : ℕ, (3:K)^n*x ∈ R := by
  obtain ⟨a,b,hb,h⟩ := IsFractionRing.div_surjective R x
  have hirr := (irreducible_iff_uniformizer _).mpr hm
  obtain ⟨n,u,rfl⟩ := eq_unit_mul_pow_irreducible (nonZeroDivisors.ne_zero hb) hirr
  have hz : R.subtype (u.val*3^n) ≠ 0 := fun e => nonZeroDivisors.ne_zero hb (Subtype.ext e)
  refine ⟨n,?_⟩
  change R.subtype a / R.subtype (u.val*3^n) = x at h
  have e : (3:K)^n*x = R.subtype (a * (↑(u⁻¹) : R)) := by
    rw [← h,← mul_div_assoc,div_eq_iff hz,← map_mul]
    rw [show a * (↑(u⁻¹) : R) * (u.val*3^n) = 3^n*a by
      rw [← mul_assoc, mul_assoc a,Units.inv_mul, mul_one,mul_comm]]
    rw [map_mul,map_pow,map_ofNat]
  rw [e]
  exact (a * (↑(u⁻¹) : R)).property

lemma normalize (hm : maximalIdeal R = Ideal.span {(3:R)}) (h3 : (3:K) ≠ 0)
    (E : Subfield K) (y : K) (hy : y^3 ∈ E) :
    ∃ u : R, IsUnit u ∧ R.subtype u ^ 3 ∈ E ∧ ∃ c ∈ E, y = c*R.subtype u := by
  by_cases hz : y = 0
  · exact ⟨1,isUnit_one,by simp,0,E.zero_mem,by simp [hz]⟩
  obtain ⟨n,hn⟩ := clearThree R hm y
  let v : R := ⟨_,hn⟩
  have hv : v ≠ 0 := fun e => mul_ne_zero (pow_ne_zero n h3) hz (congrArg R.subtype e)
  obtain ⟨m,u,hu⟩ := eq_unit_mul_pow_irreducible hv ((irreducible_iff_uniformizer _).mpr hm)
  have e : (3:K)^n*y = R.subtype u.val*3^m := by
    change R.subtype v = _
    rw [hu,map_mul,map_pow,map_ofNat]
  have hE : (3:K) ∈ E := threeMem E.toSubring
  refine ⟨u.val,u.isUnit,?_,3^m/3^n,E.div_mem (E.pow_mem hE _) (E.pow_mem hE _),?_⟩
  · have he : R.subtype u.val = 3^n*y/3^m := (eq_div_iff (pow_ne_zero _ h3)).mpr e.symm
    rw [he,div_pow,mul_pow]
    exact E.div_mem (E.mul_mem (E.pow_mem (E.pow_mem hE _) _) hy) (E.pow_mem (E.pow_mem hE _) _)
  · rw [div_mul_eq_mul_div,eq_div_iff (pow_ne_zero _ h3),mul_comm y,e,mul_comm]
end

section
variable {F K : Type*} [Field F] [Field K] (R : ValuationSubring K) [IsDiscreteValuationRing R]

lemma clearAll (hm : maximalIdeal R = Ideal.span {(3:R)}) (E : Subfield K)
    (a b c : K) (ha : a ∈ E) (hb : b ∈ E) (hc : c ∈ E) :
    ∃ n : ℕ, ∀ x ∈ ({a,b,c} : Set K), ∃ y : R, R.subtype y ∈ E ∧ R.subtype y = 3^n*x := by
  obtain ⟨i,hi⟩ := clearThree R hm a
  obtain ⟨j,hj⟩ := clearThree R hm b
  obtain ⟨k,hk⟩ := clearThree R hm c
  let n := i+j+k
  have lift (x : K) (hx : x ∈ E) (l : ℕ) (hl : l ≤ n) (h : 3^l*x ∈ R) :
      ∃ y : R, R.subtype y ∈ E ∧ R.subtype y = 3^n*x := by
    have h' : 3^n*x ∈ R := by
      have ht : (3:K) ∈ R := threeMem R.toSubring
      rw [← Nat.sub_add_cancel hl,pow_add,mul_assoc]
      exact R.toSubring.mul_mem (R.toSubring.pow_mem ht _) h
    exact ⟨⟨_,h'⟩,E.mul_mem (E.pow_mem (show (3:K) ∈ E from threeMem E.toSubring) n) hx,rfl⟩
  refine ⟨n,?_⟩
  intro x hx
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with rfl|rfl|rfl
  · exact lift x ha i (by unfold n;omega) hi
  · exact lift x hb j (by unfold n;omega) hj
  · exact lift x hc k (by unfold n;omega) hk

/-- At any DVR with uniformizer 3, the residue field of a pure
cubic field extension is purely inseparable of exponent at most one. -/
theorem pureCubic (f : F →+* K)
    (hm : maximalIdeal R = Ideal.span {(3:R)})
    (y : K) (hy : y^3 ∈ f.fieldRange)
    (gen : ∀ x : K, ∃ a ∈ f.fieldRange, ∃ b ∈ f.fieldRange, ∃ c ∈ f.fieldRange,
      x = a + b*y + c*y^2) :
    ∀ z : ResidueField R, z^3 ∈ Set.range (ResidueField.map (restrictMap R f)) := by
  have h3 := ((irreducible_iff_uniformizer _).mpr hm).ne_zero
  have hn : (3:K) ≠ 0 := by
    intro e
    apply h3
    apply Subtype.ext
    change R.subtype 3 = R.subtype 0
    rw [map_ofNat,e,map_zero]
  obtain ⟨u,hu,hc,d,hd,rfl⟩ := normalize R hm hn _ y hy
  intro z
  obtain ⟨x,rfl⟩ := residue_surjective z
  obtain ⟨a,ha,b,hb,c,hc',he⟩ := gen (R.subtype x)
  let E := f.fieldRange
  obtain ⟨n,h⟩ := clearAll R hm E a (b*d) (c*d^2) ha (E.mul_mem hb hd)
    (E.mul_mem hc' (E.pow_mem hd _))
  obtain ⟨r,hr,er⟩ := h a (by simp)
  obtain ⟨s,hs,es⟩ := h (b*d) (by simp)
  obtain ⟨t,ht,et⟩ := h (c*d^2) (by simp)
  refine cubeResidue hm h3 _ (saturated R E) _ (restrictResidue R f) u hu ?_ x n r s t hr hs ht ?_
  · change R.subtype (u^3) ∈ E
    rw [map_pow]
    exact hc
  · apply Subtype.ext
    change R.subtype (3^n*x) = R.subtype (r+s*u+t*u^2)
    simp only [map_mul,map_pow,map_ofNat,map_add,er,es,et,he]
    ring
end

section
lemma cubicRep {K : Type*} [Field K] (E : Subfield K) (y : K) (hy : y^3 ∈ E)
    (x : K) (hx : x ∈ Algebra.adjoin E ({y} : Set K)) :
    ∃ a ∈ E, ∃ b ∈ E, ∃ c ∈ E, x = a + b*y + c*y^2 := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨p,rfl⟩ := hx
  induction p using Polynomial.induction_on with
  | C a =>
    exact ⟨a.val,a.property,0,E.zero_mem,0,E.zero_mem,by simp;rfl⟩
  | add p q hp hq =>
    obtain ⟨a,ha,b,hb,c,hc,h⟩ := hp
    obtain ⟨d,hd,e,he,f,hf,h'⟩ := hq
    refine ⟨a+d,E.add_mem ha hd,b+e,E.add_mem hb he,c+f,E.add_mem hc hf,?_⟩
    rw [map_add,h,h']
    ring
  | monomial n a ih =>
    obtain ⟨b,hb,c,hc,d,hd,h⟩ := ih
    refine ⟨d*y^3,E.mul_mem hd hy,b,hb,c,hc,?_⟩
    rw [pow_succ,← mul_assoc,map_mul,h,show (aeval y : E[X] →ₐ[E] K).toRingHom X = y from aeval_X y]
    ring

/-- Pass from the polynomial presentation to a cubic field over the
rational function field. The domain condition suffices here. -/
lemma cubicEmbedding {D F K : Type*} [CommRing D] [IsDomain D]
    [Field F] [Algebra D F] [IsFractionRing D F] (g : D)
    [IsDomain (AdjoinRoot (X^3 - C g))] [Field K]
    [Algebra (AdjoinRoot (X^3 - C g)) K] [IsFractionRing (AdjoinRoot (X^3 - C g)) K] :
    ∃ (f : F →+* K) (y : K), y^3 ∈ f.fieldRange ∧
      ∀ x : K, ∃ a ∈ f.fieldRange, ∃ b ∈ f.fieldRange, ∃ c ∈ f.fieldRange,
        x = a + b*y + c*y^2 := by
  let p := X^3 - C g
  let i := algebraMap (AdjoinRoot p) K
  let j := i.comp (AdjoinRoot.of p)
  have hinj : Function.Injective j := (IsFractionRing.injective _ K).comp
    (AdjoinRoot.of.injective_of_degree_ne_zero (f := p) (by
      rw [show p = _ from rfl,degree_X_pow_sub_C (by decide : 0 < 3)]
      norm_num))
  let f : F →+* K := IsFractionRing.lift hinj
  let E := f.fieldRange
  let y := i (AdjoinRoot.root p)
  have hj (a : D) : i (AdjoinRoot.of p a) ∈ E := RingHom.mem_fieldRange.mpr
    ⟨algebraMap D F a,IsFractionRing.lift_algebraMap hinj a⟩
  have hy : y^3 ∈ E := by
    have eq := AdjoinRoot.mk_self (f := p)
    change AdjoinRoot.mk p (X^3 - C g) = 0 at eq
    rw [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,sub_eq_zero] at eq
    unfold y
    rw [← map_pow,eq]
    exact hj g
  let S := Algebra.adjoin E ({y} : Set K)
  have hS (x : AdjoinRoot p) : i x ∈ S := by
    induction x using AdjoinRoot.induction_on with
    | ih q =>
      induction q using Polynomial.induction_on with
      | C a =>
        rw [AdjoinRoot.mk_C]
        exact S.algebraMap_mem (⟨_,hj a⟩ : E)
      | add q r hq hr =>
        rw [map_add,map_add]
        exact S.add_mem hq hr
      | monomial n a h =>
        rw [pow_succ (X : D[X]) n,← mul_assoc,map_mul,map_mul,AdjoinRoot.mk_X]
        exact S.mul_mem h (Algebra.subset_adjoin (Set.mem_singleton y))
  have hi : IsIntegral E y := IsIntegral.of_pow (by decide : 0 < 3)
    (show IsIntegral E (algebraMap E K (⟨_,hy⟩ : E)) from isIntegral_algebraMap)
  refine ⟨f,y,hy,fun x => cubicRep E y hy x ?_⟩
  obtain ⟨a,b,_,rfl⟩ := IsFractionRing.div_surjective (AdjoinRoot p) x
  rw [div_eq_mul_inv]
  exact S.mul_mem (hS a) ((IsIntegral.of_mem_of_fg S hi.fg_adjoin_singleton _ (hS b)).inv_mem (hS b))
end

section
/-- Specialization to the exact cubic equation of MO 244299. -/
theorem cubicPlace (f : ℚ[X]) [IsDomain (AdjoinRoot (X^3 - C f))] {K : Type*}
    [Field K] [Algebra (AdjoinRoot (X^3 - C f)) K] [IsFractionRing (AdjoinRoot (X^3 - C f)) K]
    (R : ValuationSubring K) [IsDiscreteValuationRing R]
    (h : ∃ h3 : (3:K) ∈ R, maximalIdeal R = Ideal.span {⟨3,h3⟩}) :
    ∃ (V : ValuationSubring (RatFunc ℚ)), (3 : RatFunc ℚ) ∈ V ∧ (3 : RatFunc ℚ)⁻¹ ∉ V ∧
      ∃ φ : ResidueField V →+* ResidueField R, ∀ z : ResidueField R, z ^ 3 ∈ Set.range φ := by
  obtain ⟨h3,hm⟩ := h
  have hc : (⟨3,h3⟩ : R) = 3 := Subtype.ext (show (3:K) = R.subtype 3 from (map_ofNat _ _).symm)
  rw [hc] at hm
  obtain ⟨g,y,hy,hgen⟩ := cubicEmbedding (F := RatFunc ℚ) (K := K) f
  refine ⟨R.comap g,ValuationSubring.mem_comap.mpr (by rw [map_ofNat];exact h3),?_,
    ResidueField.map (restrictMap R g),pureCubic R g hm y hy hgen⟩
  rw [ValuationSubring.mem_comap,map_inv₀,map_ofNat]
  intro hdis
  have hne := (irreducible_iff_uniformizer _).mpr hm
  apply hne.not_isUnit
  refine isUnit_iff_exists_inv.mpr ⟨⟨_,hdis⟩,Subtype.ext ?_⟩
  have hn : (3:K) ≠ 0 := by
    intro hz
    apply hne.ne_zero
    rw [← hc]
    exact Subtype.ext hz
  change R.subtype (3*⟨_,hdis⟩) = R.subtype 1
  rw [map_mul,map_ofNat,map_one]
  exact mul_inv_cancel₀ hn
end

end CubicPlace
end
