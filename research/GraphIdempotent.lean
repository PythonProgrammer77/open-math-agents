import OMAStatements.S_mo_230432
/-!
# Existence of the universal henselization, in the universe of the given ring

The construction uses finite terms evaluated on henselian pairs, a method also
mentioned by Ethant35 in the Left to Solve discussion of MO 230432.
Take the subring of *natural* families admitting such an encoding. Naturality
gives uniqueness of the universal map by evaluation at the resulting object.
Encoding ensures smallness, even though the product of all models is large.
-/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.S_mo_230432
noncomputable section
namespace GraphTower

namespace Hull
open Polynomial
variable {R : Type*} [CommRing R] {J : Ideal R}

lemma local_quot (h : J ≤ Ideal.jacobson ⊥) {a : R}
    (ha : IsUnit (Ideal.Quotient.mk J a)) : IsUnit a := by
  let : IsLocalHom (Ideal.Quotient.mk J) := isLocalHom_of_le_jacobson_bot _ h
  exact IsLocalHom.map_nonunit _ ha

lemma unit_factor {S : Type*} [CommRing S] (v : R →+* S) (K : Ideal S)
    (hj : K ≤ Ideal.jacobson ⊥) (q : Polynomial R) (a b x : R)
    (hb : v b - v a ∈ K) (hx : v x - v a ∈ K)
    (hd : IsUnit (v (eval a (derivative ((X-C b)*q))))) : IsUnit (v (eval x q)) := by
  let w := (Ideal.Quotient.mk K).comp v
  have H : w b = w a := Ideal.Quotient.eq.mpr hb
  have G : w x = w a := Ideal.Quotient.eq.mpr hx
  have h : IsUnit (w (eval a (derivative ((X-C b)*q)))) := hd.map (Ideal.Quotient.mk K)
  apply local_quot hj
  change IsUnit (w (eval x q))
  rw [← eval_map_apply, G, eval_map_apply]
  rw [derivative_mul,derivative_X_sub_C] at h
  simpa only [one_mul,eval_add,eval_mul,eval_sub,
    eval_X,eval_C,map_add,map_mul,map_sub,H,sub_self,zero_mul,add_zero] using h

lemma unique (hj : J ≤ Ideal.jacobson ⊥) {p : Polynomial R} {a b x : R}
    (hd : IsUnit (eval a (derivative p))) (hb : p.IsRoot b) (hba : b-a ∈ J)
    (hx : p.IsRoot x) (hxa : x-a ∈ J) : x = b := by
  obtain ⟨q,rfl⟩ := dvd_iff_isRoot.mpr hb
  have hu : IsUnit (eval x q) := unit_factor (RingHom.id R) J hj q a b x hba hxa hd
  apply sub_eq_zero.mp
  apply hu.mul_right_cancel
  simpa only [IsRoot.def,eval_mul,eval_sub,eval_X,eval_C,zero_mul] using hx
end Hull

namespace Hull
open Polynomial
open scoped Classical
universe u
variable {A : Type u} [CommRing A]

structure Model (I : Ideal A) where
  B : Type u
  [comm : CommRing B]
  J : Ideal B
  hen : HenselianRing B J
  f : A →+* B
  le : I.map f ≤ J

instance modelRing {I : Ideal A} (M : Model I) : CommRing M.B := M.comm

inductive Term (A : Type u) : Type u
  | base (a : A)
  | add (x y : Term A)
  | mul (x y : Term A)
  | neg (x : Term A)
  | inv (x : Term A)
  | lift (n : ℕ) (c : Fin n → Term A) (x : Term A)

variable {I : Ideal A}

def selectRoot (M : Model I) (p : Polynomial M.B) (a : M.B) : M.B :=
  if h : ∃ b, p.IsRoot b ∧ b-a ∈ M.J then h.choose else 0

lemma selected (M : Model I) (p : Polynomial M.B) (a : M.B) (hm : p.Monic)
    (h : p.eval a ∈ M.J) (hd : IsUnit (p.derivative.eval a)) :
    p.IsRoot (selectRoot M p a) ∧ selectRoot M p a - a ∈ M.J := by
  have H := M.hen.is_henselian p hm a h (hd.map (Ideal.Quotient.mk _))
  rw [selectRoot,dif_pos H]
  exact H.choose_spec

def run (M : Model I) : Term A → M.B
  | .base a => M.f a
  | .add x y => run M x + run M y
  | .mul x y => run M x * run M y
  | .neg x => - run M x
  | .inv x => Ring.inverse (run M x)
  | .lift n c x =>
    selectRoot M (∑ i : Fin n, C (run M (c i)) * X ^ (i : ℕ)) (run M x)

abbrev Family (I : Ideal A) := ∀ M : Model I, M.B

def Natural (x : Family I) : Prop :=
  ∀ (M N : Model I) (g : M.B →+* N.B), g.comp M.f = N.f →
    M.J.map g ≤ N.J → g (x M) = x N

def Encoded (x : Family I) : Prop := ∃ t : Term A, ∀ M, run M t = x M

variable (I)

def diagonal : A →+* Family I := RingHom.pi (fun M : Model I => M.f)

lemma base_ok (a : A) : Natural (diagonal I a) ∧ Encoded (diagonal I a) :=
  ⟨fun _ _ _ h _ => DFunLike.congr_fun h a, .intro (.base a) fun _ => rfl⟩

def families : Subring (Family I) where
  carrier := {x | Natural x ∧ Encoded x}
  zero_mem' := by simpa using base_ok I 0
  one_mem' := by simpa using base_ok I 1
  add_mem' := by
    rintro x y ⟨hx,t,ht⟩ ⟨hy,s,hs⟩
    refine ⟨fun M N g h l => ?_,Term.add t s,fun M => ?_⟩
    · exact (map_add g _ _).trans (congrArg₂ (· + ·) (hx M N g h l) (hy M N g h l))
    · rw [run,ht,hs];rfl
  mul_mem' := by
    rintro x y ⟨hx,t,ht⟩ ⟨hy,s,hs⟩
    refine ⟨fun M N g h l => ?_,Term.mul t s,fun M => ?_⟩
    · exact (map_mul g _ _).trans (congrArg₂ (· * ·) (hx M N g h l) (hy M N g h l))
    · rw [run,ht,hs];rfl
  neg_mem' := by
    rintro x ⟨hx,t,ht⟩
    refine ⟨fun M N g h l => ?_,Term.neg t,fun M => ?_⟩
    · exact (map_neg g _).trans (congrArg Neg.neg (hx M N g h l))
    · rw [run,ht];rfl

instance small : Small.{u} (families I) := by
  have e (x : families I) : Encoded x.val := x.property.2
  apply small_of_injective (f := fun x => (e x).choose)
  intro x y h
  apply Subtype.ext
  funext M
  rw [← (e x).choose_spec M,← (e y).choose_spec M]
  exact congrArg (run M) h

end Hull

namespace Hull
open Polynomial
universe u
variable {A : Type u} [CommRing A] (I : Ideal A)

abbrev H := Shrink.{u} (families I)
def presentation : H I ≃+* families I := Shrink.ringEquiv _
def unit : A →+* H I :=
  (presentation I).symm.toRingHom.comp ((diagonal I).codRestrict (families I) (base_ok I))

variable {I}
def pr (M : Model I) : H I →+* M.B :=
  (Pi.evalRingHom Model.B M).comp ((families I).subtype.comp (presentation I).toRingHom)

lemma project (M : Model I) : (pr M).comp (unit I) = M.f := by
  ext a
  change (presentation I ((presentation I).symm _)).val M = _
  rw [RingEquiv.apply_symm_apply]
  rfl

lemma image (M : Model I) : (I.map (unit I)).map (pr M) ≤ M.J := by
  rw [Ideal.map_map,project]
  exact M.le

lemma pr_mem (M : Model I) {x : H I} (hx : x ∈ I.map (unit I)) : pr M x ∈ M.J :=
  image M (Ideal.mem_map_of_mem _ hx)

lemma ext {x y : H I} (e : ∀ M : Model I, pr M x = pr M y) : x = y :=
  (presentation I).injective (Subtype.ext (funext e))

lemma term (x : H I) : ∃ t : Term A, ∀ M : Model I, run M t = pr M x :=
  (presentation I x).property.2

lemma natural (x : H I) (M N : Model I) (g : M.B →+* N.B)
    (h : g.comp M.f = N.f) (l : M.J.map g ≤ N.J) : g (pr M x) = pr N x :=
  (presentation I x).property.1 M N g h l

lemma pack (x : Family I) (hn : Natural x) (he : Encoded x) :
    ∃ y : H I, ∀ M : Model I, pr M y = x M := by
  refine ⟨(presentation I).symm ⟨x,hn,he⟩,fun M => ?_⟩
  change (presentation I ((presentation I).symm _)).val M = _
  rw [RingEquiv.apply_symm_apply]

lemma unit_of_pr {x : H I} (h : ∀ M : Model I, IsUnit (pr M x)) : IsUnit x := by
  let y : Family I := fun M => Ring.inverse (pr M x)
  have he : Encoded y := by
    obtain ⟨t,ht⟩ := term x
    refine ⟨.inv t,fun M => ?_⟩
    rw [run,ht]
  have hh (M : Model I) : pr M x * y M = 1 := Ring.mul_inverse_cancel _ (h M)
  have hn : Natural y := by
    intro M N g eq le
    apply (h N).mul_left_cancel
    rw [hh,← natural x M N g eq le,← map_mul,hh,map_one]
  obtain ⟨z,hz⟩ := pack y hn he
  refine isUnit_iff_exists_inv.mpr ⟨z,ext fun M => ?_⟩
  rw [map_mul,hz,hh,map_one]

lemma jac (I : Ideal A) : I.map (unit I) ≤ Ideal.jacobson ⊥ := by
  intro x hx
  refine Ideal.mem_jacobson_bot.mpr fun y => unit_of_pr fun M => ?_
  rw [map_add,map_mul,map_one]
  exact Ideal.mem_jacobson_bot.mp (M.hen.jac (pr_mem M hx)) (pr M y)

end Hull

namespace Hull
open Polynomial
universe u
variable {A : Type u} [CommRing A] {I : Ideal A}

def liftFn (p : Polynomial (H I)) (a : H I) : Family I :=
  fun M => selectRoot M (p.map (pr M)) (pr M a)

lemma present_poly (p : Polynomial (H I)) :
    ∃ (n : ℕ) (c : Fin n → Term A), ∀ M : Model I,
      (∑ i : Fin n, C (run M (c i)) * X ^ (i : ℕ)) = p.map (pr M) := by
  let n := p.natDegree + 1
  choose t ht using fun i : Fin n => term (p.coeff i)
  refine ⟨n,t,fun M => ?_⟩
  have he : p = ∑ i : Fin n, C (p.coeff i) * X ^ (i : ℕ) :=
    p.as_sum_range_C_mul_X_pow.trans
      (Fin.sum_univ_eq_sum_range (fun i => C (p.coeff i) * X ^ i) n).symm
  conv_rhs => rw [he,Polynomial.map_sum]
  simp only [ht,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X]

lemma encoded_lift (p : Polynomial (H I)) (a : H I) : Encoded (liftFn p a) := by
  obtain ⟨n,c,hc⟩ := present_poly p
  obtain ⟨t,ht⟩ := term a
  refine ⟨.lift n c t,fun M => ?_⟩
  rw [run,hc,ht]
  rfl

variable {p : Polynomial (H I)} {a : H I}
    (hm : p.Monic) (h : p.eval a ∈ I.map (unit I)) (hd : IsUnit (p.derivative.eval a))
include hm h hd

lemma liftFn_spec (M : Model I) :
    (p.map (pr M)).IsRoot (liftFn p a M) ∧ liftFn p a M - pr M a ∈ M.J := by
  apply selected _ _ _ (hm.map _)
  · rw [eval_map_apply]
    exact pr_mem _ h
  · rw [derivative_map,eval_map_apply]
    exact hd.map _

lemma natural_lift : Natural (liftFn p a) := by
  intro M N g eq le
  obtain ⟨hr,hs⟩ := liftFn_spec hm h hd M
  obtain ⟨hR,hS⟩ := liftFn_spec hm h hd N
  refine unique N.hen.jac (a := pr N a) ?_ hR hS ?_ ?_
  · rw [derivative_map,eval_map_apply]
    exact hd.map _
  · have he : g.comp (pr M) = pr N := RingHom.ext fun x => natural x M N g eq le
    rw [IsRoot.def,← he,← Polynomial.map_map,eval_map_apply,show _ = _ from hr,map_zero]
  · rw [← natural a M N g eq le,← map_sub]
    exact le (Ideal.mem_map_of_mem _ hs)

end Hull

namespace Hull
open Polynomial
universe u
variable {A : Type u} [CommRing A] (I : Ideal A)

theorem henselian : HenselianRing (H I) (I.map (unit I)) := by
  refine ⟨jac I,?_⟩
  intro p hm a h hu
  have hd := local_quot (jac I) hu
  obtain ⟨b,hb⟩ := pack (liftFn p a) (natural_lift hm h hd) (encoded_lift p a)
  have hr : p.IsRoot b := by
    apply ext
    intro M
    rw [← eval_map_apply,hb,map_zero]
    exact (liftFn_spec hm h hd M).1
  have he (M : Model I) : pr M b - pr M a ∈ M.J := by
    rw [hb]
    exact (liftFn_spec hm h hd M).2
  refine ⟨b,hr,?_⟩
  obtain ⟨q,rfl⟩ := dvd_iff_isRoot.mpr hr
  have hq : IsUnit (eval a q) := by
    apply unit_of_pr
    intro M
    exact unit_factor (pr M) M.J M.hen.jac q a b a (he M)
      (by rw [sub_self];exact M.J.zero_mem) (hd.map _)
  rw [eval_mul,eval_sub,eval_X,eval_C,Ideal.mul_unit_mem_iff_mem _ hq] at h
  rw [← neg_sub]
  exact (I.map (unit I)).neg_mem h

def self : Model I where
  B := H I
  J := I.map (unit I)
  hen := henselian I
  f := unit I
  le := le_rfl

theorem identity (x : H I) : pr (self I) x = x := by
  apply ext
  intro M
  exact natural x (self I) M (pr M) (project M) (image M)

theorem universal : IsHenselization I (unit I) := by
  refine ⟨henselian I,?_⟩
  intro B i J h f l
  let M : Model I := { B := B, J := J, hen := h, f := f, le := l }
  refine ⟨pr M,⟨project M,image M⟩,?_⟩
  rintro g ⟨e,gJ⟩
  apply RingHom.ext
  intro x
  have hh : g (pr (self I) x) = pr M x := natural x (self I) M g e gJ
  rw [identity] at hh
  exact hh

lemma trivial (B : Type u) [CommRing B] : HenselianRing B (⊥ : Ideal B) := by
  refine ⟨bot_le,fun p _ a h _ => ⟨a,?_,?_⟩⟩
  · exact Ideal.mem_bot.mp h
  · rw [sub_self]
    exact Ideal.zero_mem _

theorem closed : ∃! r : H I →+* A ⧸ I, r.comp (unit I) = Ideal.Quotient.mk I := by
  have h : I.map (Ideal.Quotient.mk I) ≤ ⊥ := by
    rw [Ideal.map_le_iff_le_comap]
    exact fun _ hx => Ideal.mem_bot.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr hx)
  obtain ⟨r,hr,e⟩ := (universal I).2 (A ⧸ I) ⊥ (trivial _) (Ideal.Quotient.mk I) h
  refine ⟨r,hr.1,fun g hg => e g ⟨hg,?_⟩⟩
  rw [Ideal.map_map,hg]
  exact h

def reduction := (closed I).choose
theorem reduction_comp : (reduction I).comp (unit I) = Ideal.Quotient.mk I :=
  (closed I).choose_spec.1

end Hull

namespace Hull
universe u
variable {A B : Type u} [CommRing A] [CommRing B] {I : Ideal A} {v : A →+* B}

lemma section_quotient (hv : IsHenselization I v) (r : B →+* A ⧸ I)
    (hr : r.comp v = Ideal.Quotient.mk I) :
    ∃ w : A ⧸ I →+* B ⧸ I.map v, w.comp r = Ideal.Quotient.mk (I.map v) := by
  let q := Ideal.Quotient.mk (I.map v)
  let f := q.comp v
  have h : I.map f ≤ ⊥ := by
    rw [Ideal.map_le_iff_le_comap]
    exact fun _ hx => Ideal.mem_bot.mpr
      (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem v hx))
  let w := Ideal.Quotient.lift I f (fun x hx =>
    Ideal.mem_bot.mp (Ideal.map_le_iff_le_comap.mp h hx))
  refine ⟨w,?_⟩
  have hw : (w.comp r).comp v = f := by rw [RingHom.comp_assoc,hr];rfl
  have he (g : B →+* B ⧸ I.map v) (hg : g.comp v = f) :
      g.comp v = f ∧ (I.map v).map g ≤ ⊥ := by
    refine ⟨hg,?_⟩
    rw [Ideal.map_map,hg]
    exact h
  exact (hv.2 _ ⊥ (trivial _) f h).unique (he _ hw) (he q rfl)

theorem kernel (hv : IsHenselization I v) (r : B →+* A ⧸ I)
    (hr : r.comp v = Ideal.Quotient.mk I) : RingHom.ker r = I.map v := by
  obtain ⟨w,hw⟩ := section_quotient hv r hr
  apply le_antisymm
  · intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [← hw,RingHom.comp_apply,RingHom.mem_ker.mp hx,map_zero]
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    change v x ∈ RingHom.ker r
    rw [RingHom.mem_ker,← RingHom.comp_apply,hr]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx

lemma onto (r : B →+* A ⧸ I) (hr : r.comp v = Ideal.Quotient.mk I) :
    Function.Surjective r := by
  intro x
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨v a,DFunLike.congr_fun hr a⟩

end Hull
end GraphTower
end

/-! # The Henselian criterion by simple roots implies lifting of idempotents
The proof follows the route of Stacks 09XI, using the universal factorization ring.
For the rank-one summand use a matrix on a generating family and the adjugate identity. -/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.S_mo_230432
noncomputable section
namespace GraphTower

namespace Split
open Polynomial
variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
  {I : Ideal R} {n : Type} [Fintype n]
abbrev extended (I : Ideal R) (B : Type) [CommRing B] [Algebra R B] :=
  I.map (algebraMap R B)

lemma coordinates (v : n → B) (hv : Submodule.span R (Set.range v) = ⊤)
    {z : B} (h : z ∈ extended I B) :
    ∃ a : n → R, (∀ i, a i ∈ I) ∧ ∑ i, a i • v i = z := by
  have h' : z ∈ I • (⊤ : Submodule R B) := by rw [Ideal.smul_top_eq_map]; exact h
  clear h
  induction h' using Submodule.smul_induction_on' with
  | smul x hx y _ =>
    obtain ⟨a,ha⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp
      (show y ∈ Submodule.span R (Set.range v) by rw [hv]; trivial)
    refine ⟨fun i => x * a i,fun _ => I.mul_mem_right _ hx,?_⟩
    simp only [mul_smul,← Finset.smul_sum,ha]
  | add _ _ _ _ ha hb =>
    obtain ⟨a,ha,rfl⟩ := ha
    obtain ⟨b,hb,rfl⟩ := hb
    exact ⟨fun i => a i + b i,fun i => I.add_mem (ha i) (hb i),
      by simp only [add_smul,Finset.sum_add_distrib]⟩

open Matrix
lemma annihilates [DecidableEq n] (v : n → B) (hv : Submodule.span R (Set.range v) = ⊤)
    (b : B) (M : Matrix n n R) (h : M.map (algebraMap R B) *ᵥ v = b • v) :
    aeval b M.charpoly = 0 := by
  rw [aeval_def,← Polynomial.eval_map,← Matrix.charpoly_map,Matrix.eval_charpoly]
  let N := Matrix.scalar n b - M.map (algebraMap R B)
  have hN : N *ᵥ v = 0 := by
    unfold N
    rw [scalar_apply,← smul_one_eq_diagonal,
      sub_mulVec,smul_mulVec,one_mulVec,h,sub_self]
  have he := congrArg (N.adjugate.mulVec) hN
  rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,mulVec_zero] at he
  have hd (z : B) (hz : z ∈ Submodule.span R (Set.range v)) : N.det * z = 0 := by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i,rfl⟩ := hz
      exact congrFun he i
    | zero => rw [mul_zero]
    | add _ _ _ _ ha hb => rw [mul_add,ha,hb,add_zero]
    | smul a y _ h' => rw [mul_smul_comm,h',smul_zero]
  exact (mul_one N.det).symm.trans (hd 1 (by rw [hv];trivial))

end Split

namespace Split
open Polynomial Matrix
variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B] {I : Ideal R}
  {n : Type} [Fintype n] [DecidableEq n]

lemma det_trick (v : n → B) (hv : Submodule.span R (Set.range v) = ⊤)
    (b : B) (d : n → R) (h : ∀ i, b * v i - d i • v i ∈ extended I B) :
    ∃ p : R[X], p.Monic ∧ aeval b p = 0 ∧
      p.map (Ideal.Quotient.mk I) = ∏ i, (X - C (Ideal.Quotient.mk I (d i))) := by
  choose a ha he using fun i => coordinates v hv (h i)
  let M := Matrix.of a + diagonal d
  refine ⟨M.charpoly,M.charpoly_monic,annihilates v hv b M ?_,?_⟩
  · ext i
    change (∑ j, algebraMap R B (a i j + diagonal d i j) * v j) = b * v i
    simp only [map_add,add_mul,Finset.sum_add_distrib,← Algebra.smul_def,he,diagonal_apply,
      ite_smul,zero_smul,Finset.sum_ite_eq,Finset.mem_univ,if_true,sub_add_cancel]
  · have hm : M.map (Ideal.Quotient.mk I) = diagonal (fun i => Ideal.Quotient.mk I (d i)) := by
      ext i j
      simp only [M,Matrix.map_apply,Matrix.add_apply,Matrix.of_apply,map_add,
        Ideal.Quotient.eq_zero_iff_mem.mpr (ha i j),zero_add,diagonal_apply,apply_ite,map_zero]
      split <;> grind
    rw [← Matrix.charpoly_map,hm,Matrix.charpoly_diagonal]

lemma prepare [Module.Finite R B] (hj : I ≤ Ideal.jacobson ⊥)
    (b : B) (hb : b*b-b ∈ extended I B)
    (h : ∀ y : B, ∃ r : R, b*y-r • b ∈ extended I B) :
    ∃ (p : R[X]) (m : ℕ), p.Monic ∧ aeval b p = 0 ∧
      p.map (Ideal.Quotient.mk I) = (X-1) * X^m := by
  obtain ⟨m,w,hw⟩ := Module.Finite.exists_fin (R := R) (M := B)
  let v : Option (Fin m) → B
    | none => b
    | some i => (1-b)*w i
  let d : Option (Fin m) → R
    | none => 1
    | some _ => 0
  have hv : Submodule.span R (Set.range v) = ⊤ := by
    apply top_unique
    apply Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top hj
    conv_lhs => rw [← hw]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [Ideal.smul_top_eq_map]
    obtain ⟨r,hr⟩ := h (w i)
    refine Submodule.mem_sup.mpr ⟨r • b + (1-b)*w i,?_,_,hr,?_⟩
    · exact Submodule.add_mem _ (Submodule.smul_mem _ r (Submodule.subset_span ⟨none,rfl⟩))
        (Submodule.subset_span ⟨some i,rfl⟩)
    · ring
  have he (i) : b * v i - d i • v i ∈ extended I B := by
    cases i with
    | none => simpa only [v,d,one_smul] using hb
    | some i =>
      simp only [v,d,zero_smul,sub_zero]
      rw [show b*((1-b)*w i) = (b*b-b) * (-w i) by ring]
      exact (extended I B).mul_mem_right _ hb
  obtain ⟨p,hp,hz,hm⟩ := det_trick v hv b d he
  exact ⟨p,m,hp,hz,by rw [hm,Fintype.prod_option];simp [d]⟩

end Split

namespace Split
open Polynomial
variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B] {I : Ideal R}

lemma linear_factor (h : HenselianRing R I) (p : R[X]) (m : ℕ) (hp : p.Monic)
    (hm : p.map (Ideal.Quotient.mk I) = (X-1) * X^m) :
    ∃ (a : R) (q : R[X]), p = (X-C a) * q ∧ Ideal.Quotient.mk I a = 1 ∧
      q.map (Ideal.Quotient.mk I) = X^m := by
  let f := Ideal.Quotient.mk I
  have h₁ : p.eval 1 ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [← eval_map_apply,hm]
    simp
  have h₂ : IsUnit (f (p.derivative.eval 1)) := by
    rw [← eval_map_apply,← derivative_map,show p.map f = _ from hm,derivative_mul]
    simp
  obtain ⟨a,ha,hb⟩ := h.is_henselian p hp 1 h₁ h₂
  have he : f a = 1 := (Ideal.Quotient.eq.mpr hb).trans (map_one f)
  obtain ⟨q,rfl⟩ := dvd_iff_isRoot.mpr ha
  refine ⟨a,q,rfl,he,?_⟩
  change Polynomial.map f _ = _ at hm
  rw [Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,he,map_one] at hm
  have H : (X-1 : (R ⧸ I)[X]).Monic := by simpa using (monic_X_sub_C (1 : R ⧸ I))
  exact H.isRegular.left hm

lemma scale_eval {a : R} {b t : B} (h : b * t = algebraMap R B a * t)
    (q : R[X]) : aeval b q * t = algebraMap R B (q.eval a) * t := by
  induction q using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add,eval_add,map_add,add_mul,add_mul,hf,hg]
  | monomial n r =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_C,aeval_X,eval_mul,eval_C,
      eval_pow,eval_X,map_mul,map_pow,mul_assoc,mul_assoc]
    congr 1
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',pow_succ',mul_assoc,ih,mul_left_comm b,h,mul_left_comm,mul_assoc]

lemma mod_eval (I : Ideal R) (b : B) (q : R[X]) (m : ℕ)
    (h : q.map (Ideal.Quotient.mk I) = X^m) :
    Ideal.Quotient.mk (extended I B) (aeval b q) =
      (Ideal.Quotient.mk (extended I B) b)^m := by
  let g := Ideal.Quotient.mk (extended I B)
  let f := g.comp (algebraMap R B)
  let w : R ⧸ I →+* B ⧸ extended I B := Ideal.Quotient.lift I f
    (fun _ hz => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hz))
  have hh : q.map f = X^m := by
    change q.map (w.comp (Ideal.Quotient.mk I)) = _
    rw [← Polynomial.map_map,h,Polynomial.map_pow,Polynomial.map_X]
  rw [aeval_def,hom_eval₂,← Polynomial.eval_map,show q.map _ = _ from hh,eval_pow,eval_X]

end Split

namespace Split
open Polynomial
variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B] {I : Ideal R}

lemma lift_one [Module.Finite R B] (hh : HenselianRing R I)
    (b : B) (hb : b*b-b ∈ extended I B)
    (h : ∀ y : B, ∃ r : R, b*y-r • b ∈ extended I B) :
    ∃ e : B, IsIdempotentElem e ∧ e-b ∈ extended I B := by
  obtain ⟨p,m,hp,hz,hm⟩ := prepare hh.jac b hb h
  obtain ⟨a,q,rfl,ha,hq⟩ := linear_factor hh p m hp hm
  let t := aeval b q
  let g := algebraMap R B
  let f := Ideal.Quotient.mk I
  let l := Ideal.Quotient.mk (extended I B)
  have ha' : f a = 1 := ha
  have ht : b * t = g a * t := by
    apply sub_eq_zero.mp
    rw [← sub_mul]
    simpa only [map_mul,map_sub,aeval_C,aeval_X] using hz
  have hv : f (a*q.eval a) = 1 := by
    rw [map_mul,ha',← eval_map_apply,ha',show q.map f = X^m from hq,eval_pow,eval_X]
    simp
  have hu : IsUnit (a*q.eval a) :=
    Hull.local_quot hh.jac (show IsUnit (f _) from hv.symm ▸ isUnit_one)
  obtain ⟨d,hd⟩ := isUnit_iff_exists_inv.mp hu
  have hfd : f d = 1 := by
    simpa only [map_mul,hv,one_mul,map_one] using congrArg f hd
  let e := g d * (b*t)
  have he : t * t = g (eval a q) * t := scale_eval ht q
  refine ⟨e,?_,?_⟩
  · change e * e = e
    have hw : g a * g (q.eval a) * g d = 1 := by rw [← map_mul,← map_mul,hd,map_one]
    unfold e
    calc
      _ = g d * (b * (g d * (b * (t*t)))) := by ring
      _ = g d * (b * (g d * (g (q.eval a) * (g a * t)))) := by rw [he,mul_left_comm b (g (q.eval a)) t,ht]
      _ = g d * (b * ((g a * g (q.eval a) * g d) * t)) := by ring
      _ = _ := by rw [hw,one_mul]
  · have hd₁ : l (g d) = 1 := by
      rw [← map_one l,← map_one g]
      apply Ideal.Quotient.eq.mpr
      rw [← map_sub]
      exact Ideal.mem_map_of_mem _ (Ideal.Quotient.eq.mp (hfd.trans (map_one f).symm))
    have h₁ : IsIdempotentElem (l b) := by
      change l b * l b = l b
      rw [← map_mul]
      exact Ideal.Quotient.eq.mpr hb
    have h₂ : l t = (l b)^m := mod_eval I b q m hq
    apply Ideal.Quotient.eq.mp
    change l (g d * (b*t)) = l b
    rw [map_mul,map_mul,hd₁,h₂,one_mul,← pow_succ',h₁.pow_succ_eq]

end Split

namespace Split
variable {R B D : Type} [CommRing R] [CommRing B] [CommRing D] [Algebra R B] [Algebra R D]

lemma localize_equal (w : B) [Algebra.FormallyUnramified R (Localization.Away w)]
    (J : Ideal D) (hj : IsNilpotent J) (f g : B →ₐ[R] D)
    (h : ∀ x, f x - g x ∈ J) (hu : IsUnit (g w)) : f = g := by
  have hf : IsUnit (f w) := by
    obtain ⟨m,hm⟩ := hj
    have hh : IsNilpotent (f w - g w) := by
      refine ⟨m,Ideal.mem_bot.mp ?_⟩
      rw [← show J^m = ⊥ from hm]
      exact Ideal.pow_mem_pow (h w) m
    simpa using hh.isUnit_add_right_of_commute hu (Commute.all _ _)
  let F : Localization.Away w →ₐ[R] D := IsLocalization.Away.liftAlgHom w hf
  let G : Localization.Away w →ₐ[R] D := IsLocalization.Away.liftAlgHom w hu
  let a := algebraMap B (Localization.Away w)
  have he (x : B) : F (a x) = f x := IsLocalization.Away.lift_eq (g := f.toRingHom) w hf x
  have hd (x : B) : G (a x) = g x := IsLocalization.Away.lift_eq (g := g.toRingHom) w hu x
  have eq : (Ideal.Quotient.mk J).comp F.toRingHom = (Ideal.Quotient.mk J).comp G.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers w)
    ext x
    change Ideal.Quotient.mk J (F (a x)) = Ideal.Quotient.mk J (G (a x))
    rw [he,hd]
    exact Ideal.Quotient.eq.mpr (h _)
  have hh : F = G := Algebra.FormallyUnramified.ext J hj (fun x => DFunLike.congr_fun eq x)
  exact AlgHom.ext fun x => (he x).symm.trans ((DFunLike.congr_fun hh _).trans (hd x))

variable {I : Ideal R} (σ : B →ₐ[R] R ⧸ I)
lemma ker_contains : extended I B ≤ RingHom.ker σ.toRingHom := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro a ha
  change σ (algebraMap R B a) = 0
  rw [σ.commutes,Ideal.Quotient.algebraMap_eq]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ha

lemma mod_surj : Function.Surjective σ := by
  intro x
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨_,σ.commutes r⟩

lemma ker_square (w : B) (hu : IsUnit (σ w))
    [Algebra.FormallyUnramified R (Localization.Away w)] :
    RingHom.ker σ.toRingHom ≤ extended I B ⊔ RingHom.ker σ.toRingHom * RingHom.ker σ.toRingHom := by
  let K := RingHom.ker σ.toRingHom
  let N := extended I B ⊔ K * K
  let f := Ideal.Quotient.mkₐ R N
  let l : R ⧸ I →ₐ[R] B ⧸ N := Ideal.Quotient.liftₐ I (Algebra.ofId R (B ⧸ N)) (by
    intro r hr
    change Ideal.Quotient.mk N (algebraMap R B r) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      ((show extended I B ≤ N from le_sup_left) (Ideal.mem_map_of_mem _ hr)))
  let g := l.comp σ
  let J := K.map (Ideal.Quotient.mk N)
  have hj : IsNilpotent J := by
    refine ⟨2,?_⟩
    unfold J
    rw [pow_two,← Ideal.map_mul]
    apply bot_unique
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    exact Ideal.mem_bot.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr
      ((show K*K ≤ N from le_sup_right) ha))
  have h (x : B) : f x - g x ∈ J := by
    obtain ⟨r,hr⟩ := Ideal.Quotient.mk_surjective (σ x)
    have hx : x - algebraMap R B r ∈ K := by
      change σ (x-algebraMap R B r) = 0
      rw [map_sub,σ.commutes,Ideal.Quotient.algebraMap_eq,hr,sub_self]
    change f x - l (σ x) ∈ J
    rw [← hr]
    change f x - f (algebraMap R B r) ∈ J
    rw [← map_sub]
    exact Ideal.mem_map_of_mem _ hx
  have eq := localize_equal w J hj f g h (hu.map l)
  intro x hx
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change f x = 0
  rw [eq]
  exact (congrArg l (show σ x = 0 from hx)).trans (map_zero _)

end Split

namespace Split
variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B] {I : Ideal R}
open scoped Pointwise

lemma scalar_mod (σ : B →ₐ[R] R ⧸ I) (x : B) :
    ∃ a : R, σ (x - algebraMap R B a) = 0 := by
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (σ x)
  exact ⟨a,by rw [map_sub,σ.commutes,Ideal.Quotient.algebraMap_eq,ha,sub_self]⟩

lemma projector [Module.Finite R B] [Algebra.FinitePresentation R B]
    (hh : HenselianRing R I) (hf : I.FG)
    (σ : B →ₐ[R] R ⧸ I) (w : B) (hu : IsUnit (σ w))
    [Algebra.FormallyUnramified R (Localization.Away w)] :
    ∃ e : B, IsIdempotentElem e ∧ σ e = 1 ∧ ∀ x : B, σ x = 0 → e*x ∈ extended I B := by
  let _ : Algebra.FinitePresentation R (R ⧸ I) := Algebra.FinitePresentation.quotient hf
  let K := RingHom.ker σ.toRingHom
  have hfg : K.FG := Algebra.FinitePresentation.ker_fG_of_surjective σ (mod_surj σ)
  obtain ⟨b,hb,hK⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (I := K) (N := (extended I B : Submodule B B)) hfg le_rfl (ker_square σ w hu)
  have hs (x : B) (hx : x ∈ K) : b*x ∈ extended I B :=
    hK (Submodule.smul_mem_pointwise_smul x b K hx)
  have h : b*b-b ∈ extended I B := by simpa [mul_sub] using hs _ hb
  have hy (y : B) : ∃ r : R, b*y-r • b ∈ extended I B := by
    obtain ⟨a,ha⟩ := scalar_mod σ y
    refine ⟨a,?_⟩
    simpa only [mul_sub,Algebra.smul_def,mul_comm b (algebraMap R B a)]
      using hs _ ha
  obtain ⟨e,he,hb'⟩ := lift_one hh b h hy
  refine ⟨e,he,?_,fun x hx => ?_⟩
  · have hk : e - 1 ∈ K := by
      rw [← sub_add_sub_cancel e b 1]
      exact K.add_mem (ker_contains σ hb') hb
    exact sub_eq_zero.mp ((map_sub σ e 1).symm.trans (show σ (e-1) = 0 from hk)) |>.trans
      (map_one _)
  · rw [← sub_add_cancel e b,add_mul]
    exact (extended I B).add_mem ((extended I B).mul_mem_right _ hb') (hs x hx)

lemma etale_piece (R : Type) [CommRing R] {B E : Type} [CommRing B] [CommRing E]
    [Algebra R B] [Algebra B E] [Algebra R E] [IsScalarTower R B E]
    (e w : B) [IsLocalization.Away e E] (hw : IsUnit (algebraMap B E w))
    [Algebra.Etale R (Localization.Away w)] : Algebra.Etale R E := by
  let D := Localization.Away w
  let F := Localization.Away (algebraMap B D e)
  let _ : IsLocalization.Away (w * e) E := IsLocalization.Away.mul_of_isUnit' w e hw
  let _ : IsLocalization.Away (w * e) F := IsLocalization.Away.mul' D F w e
  let _ : Algebra.Etale D F := Algebra.Etale.of_isLocalizationAway (algebraMap B D e)
  let _ : Algebra.Etale R F := Algebra.Etale.comp R D F
  exact Algebra.Etale.of_equiv ((IsLocalization.algEquiv (Submonoid.powers (w*e)) F E).restrictScalars R)

end Split

namespace Split
variable {R B E : Type} [CommRing R] [CommRing B] [CommRing E]
  [Algebra R B] [Algebra R E] {I : Ideal R}

lemma onto [Module.Finite R E] (hj : I ≤ Ideal.jacobson ⊥)
    (h : ∀ y : E, ∃ a : R, y - algebraMap R E a ∈ extended I E) :
    Function.Surjective (algebraMap R E) := by
  change Function.Surjective (Algebra.linearMap R E)
  apply LinearMap.range_eq_top.mp
  apply top_unique
  apply Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top hj
  rw [Ideal.smul_top_eq_map]
  intro y _
  obtain ⟨a,ha⟩ := h y
  exact Submodule.mem_sup.mpr ⟨_,⟨a,rfl⟩,_,ha,add_sub_cancel _ _⟩

lemma injective [Algebra.Etale R E] (hj : I ≤ Ideal.jacobson ⊥)
    (ρ : E →ₐ[R] R ⧸ I) (h : Function.Surjective (algebraMap R E)) :
    Function.Injective (algebraMap R E) := by
  rw [RingHom.injective_iff_ker_eq_bot]
  let K := RingHom.ker (algebraMap R E)
  have he : K.FG := Algebra.FinitePresentation.ker_fG_of_surjective (Algebra.ofId R E) h
  have hk : K ≤ I := by
    intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change algebraMap R (R ⧸ I) x = 0
    rw [← ρ.commutes,RingHom.mem_ker.mp hx,map_zero]
  have hd : IsIdempotentElem K := (Algebra.FormallyEtale.iff_of_surjective h).mp inferInstance
  exact Submodule.eq_bot_of_le_smul_of_le_jacobson_bot K K he hd.eq.ge (hk.trans hj)

lemma section_of_factor (hh : HenselianRing R I) (σ : B →ₐ[R] R ⧸ I)
    (e w : B) (hw : IsUnit (σ w)) [Algebra.Etale R (Localization.Away w)]
    (he : IsIdempotentElem e) (hσ : σ e = 1) (k : ∀ x : B, σ x = 0 → e*x ∈ extended I B)
    [Module.Finite R B] : ∃ f : B →ₐ[R] R, ∀ x, Ideal.Quotient.mk I (f x) = σ x := by
  let N := Ideal.span {1-e}
  let S := B ⧸ N
  let π : B →ₐ[R] S := Ideal.Quotient.mkₐ _ _
  have hp : Function.Surjective π := Ideal.Quotient.mkₐ_surjective _ _
  have hn : N ≤ RingHom.ker σ.toRingHom := by
    rw [Ideal.span_singleton_le_iff_mem]
    change σ (1-e) = 0
    rw [map_sub,map_one,hσ,sub_self]
  let ρ : S →ₐ[R] R ⧸ I := Ideal.Quotient.liftₐ N σ (fun _ h => hn h)
  have hi : π e = 1 := by
    have h : π (1-e) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_singleton _))
    rw [map_sub,map_one] at h
    exact (sub_eq_zero.mp h).symm
  have hl : Function.Surjective (algebraMap R S) := by
    let _ : Module.Finite R S := Module.Finite.of_surjective π.toLinearMap hp
    apply onto hh.jac
    intro y
    obtain ⟨x,rfl⟩ := hp y
    obtain ⟨a,ha⟩ := scalar_mod σ x
    have le : extended I B ≤ (extended I S).comap π.toRingHom := by
      rw [← Ideal.map_le_iff_le_comap,extended,Ideal.map_map]
      exact le_of_eq (congrArg (fun f : R →+* S => I.map f) π.comp_algebraMap)
    have hv : π (e * (x - algebraMap R B a)) ∈ extended I S := le (k _ ha)
    rw [map_mul,hi,one_mul,map_sub,π.commutes] at hv
    exact ⟨a,hv⟩
  have hw' : IsUnit (algebraMap B S w) := by
    obtain ⟨a,ha⟩ := hl (π w)
    have h₀ : IsUnit (Ideal.Quotient.mk I a) := by
      change IsUnit (algebraMap R (R ⧸ I) a)
      rw [← ρ.commutes,ha]
      exact hw
    exact ha ▸ (Hull.local_quot hh.jac h₀).map (algebraMap R S)
  let _ : IsLocalization.Away e S := IsLocalization.away_of_isIdempotentElem he
    Ideal.mk_ker hp
  let _ : Algebra.Etale R S := etale_piece R e w hw'
  let α : R ≃ₐ[R] S := AlgEquiv.ofBijective (Algebra.ofId R S) ⟨injective hh.jac ρ hl,hl⟩
  refine ⟨α.symm.toAlgHom.comp π,fun x => ?_⟩
  change algebraMap R (R ⧸ I) (α.symm (π x)) = σ x
  rw [← ρ.commutes]
  exact congrArg ρ (α.apply_symm_apply _)

end Split

namespace Split
variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B] {I : Ideal R}

/-- Henselian lifting for a section through the étale locus of a finite algebra. -/
theorem lift_on_open [Module.Finite R B] [Algebra.FinitePresentation R B]
    (hh : HenselianRing R I) (hf : I.FG)
    (σ : B →ₐ[R] R ⧸ I) (w : B) (hu : IsUnit (σ w))
    [Algebra.Etale R (Localization.Away w)] :
    ∃ f : B →ₐ[R] R, ∀ x, Ideal.Quotient.mk I (f x) = σ x := by
  obtain ⟨e,he,hσ,hk⟩ := projector hh hf σ w hu
  exact section_of_factor hh σ e w hu he hσ hk

theorem lift_localization [Module.Finite R B] [Algebra.FinitePresentation R B]
    (hh : HenselianRing R I) (hf : I.FG) (w : B)
    [Algebra.Etale R (Localization.Away w)]
    (τ : Localization.Away w →ₐ[R] R ⧸ I) :
    ∃ f : Localization.Away w →ₐ[R] R, (Ideal.Quotient.mkₐ R I).comp f = τ := by
  let D := Localization.Away w
  let σ := τ.comp (IsScalarTower.toAlgHom R B D)
  have hu : IsUnit (σ w) := (IsLocalization.Away.algebraMap_isUnit (S := D) w).map τ
  obtain ⟨f,hf⟩ := lift_on_open hh hf σ w hu
  have hfw : IsUnit (f w) := Hull.local_quot hh.jac (by rw [hf];exact hu)
  let F : D →ₐ[R] R := IsLocalization.Away.liftAlgHom w hfw
  refine ⟨F,?_⟩
  have he : ((Ideal.Quotient.mkₐ R I).comp F).toRingHom = τ.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers w)
    ext x
    change Ideal.Quotient.mk I (F (algebraMap B D x)) = σ x
    have h : F (algebraMap B D x) = f x := IsLocalization.Away.lift_eq (g := f.toRingHom) w hfw x
    rw [h,hf]
  exact AlgHom.ext fun x => DFunLike.congr_fun he x

end Split

namespace Split
open Polynomial UniversalCoprimeFactorizationRing
variable {R : Type} [CommRing R] {I : Ideal R}

theorem factor {n m k : ℕ} (hn : n = m+k) (p : MonicDegreeEq R n)
    (hh : HenselianRing R I) (hf : I.FG)
    (a : MonicDegreeEq (R ⧸ I) m) (b : MonicDegreeEq (R ⧸ I) k)
    (he : a.val * b.val = p.val.map (Ideal.Quotient.mk I)) (hc : IsCoprime a.val b.val) :
    ∃ A B : R[X], A*B = p.val ∧ IsCoprime A B ∧
      A.map (Ideal.Quotient.mk I) = a.val ∧ B.map (Ideal.Quotient.mk I) = b.val := by
  let w := (UniversalFactorizationRing.presentation m k hn p).jacobian
  let y := (homEquiv (R ⧸ I) m k hn p).symm ⟨(a,b),he,hc⟩
  let _ : Algebra.Etale R (Localization.Away w) :=
    inferInstanceAs (Algebra.Etale R (UniversalCoprimeFactorizationRing m k hn p))
  obtain ⟨f,h⟩ := lift_localization hh hf w y
  let z := homEquiv R m k hn p f
  have hx : homEquiv (R ⧸ I) m k hn p ((Ideal.Quotient.mkₐ R I).comp f) = ⟨(a,b),he,hc⟩ := by
    rw [h]
    exact Equiv.apply_symm_apply _ _
  refine ⟨z.val.1.val,z.val.2.val,?_,z.property.2,?_,?_⟩
  · simpa using z.property.1
  · have hv := homEquiv_comp_fst R m k hn p f (Ideal.Quotient.mkₐ R I)
    rw [hx] at hv
    exact congrArg Subtype.val hv.symm
  · have hv := homEquiv_comp_snd R m k hn p f (Ideal.Quotient.mkₐ R I)
    rw [hx] at hv
    exact congrArg Subtype.val hv.symm

end Split

namespace Split
open Polynomial
variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B] {I : Ideal R}

lemma aux_poly [Algebra.IsIntegral R B] [Nontrivial R] (b : B)
    (hb : b*b-b ∈ extended I B) :
    ∃ (p : R[X]) (m : ℕ), p.Monic ∧ aeval b p = 0 ∧
      p.map (Ideal.Quotient.mk I) = X^(m+1) * (X-1)^(m+1) := by
  obtain ⟨q,hq,hz,hc⟩ := exists_monic_aeval_eq_zero_forall_mem_of_mem_map hb
  have hm : q.map (Ideal.Quotient.mk I) = X^q.natDegree := by
    ext i
    rw [coeff_map,coeff_X_pow]
    split
    · subst i
      rw [hq.coeff_natDegree,map_one]
    · exact Ideal.Quotient.eq_zero_iff_mem.mpr (hc _ ‹_›)
  let f : R[X] := X * (X-1)
  have h₁ : (X-1 : R[X]).Monic := by simpa using (monic_X_sub_C (1 : R))
  have hd : f.natDegree ≠ 0 := by rw [monic_X.natDegree_mul h₁,natDegree_X];omega
  have hf : f.Monic := monic_X.mul h₁
  refine ⟨q.comp f * f,q.natDegree,(hq.comp hf hd).mul hf,?_,?_⟩
  · have e : aeval b f = b*b-b := by simp [f,mul_sub]
    rw [map_mul,aeval_comp,e,hz,zero_mul]
  · rw [Polynomial.map_mul,Polynomial.map_comp,hm,pow_comp,X_comp,← pow_succ]
    simp only [f,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_X,
      Polynomial.map_one,mul_pow]

lemma separate [Algebra.IsIntegral R B] [Nontrivial R] [Nontrivial (R ⧸ I)]
    (hh : HenselianRing R I) (hf : I.FG) (b : B) (hb : b*b-b ∈ extended I B) :
    ∃ (A D : R[X]) (m : ℕ), aeval b A * aeval b D = 0 ∧ IsCoprime A D ∧
      A.map (Ideal.Quotient.mk I) = X^(m+1) ∧
      D.map (Ideal.Quotient.mk I) = (X-1)^(m+1) := by
  obtain ⟨p,m,hp,hz,hm⟩ := aux_poly b hb
  have h : (X-1 : (R ⧸ I)[X]).Monic := by simpa using (monic_X_sub_C (1 : R ⧸ I))
  have hd : (X-1 : (R ⧸ I)[X]).natDegree = 1 := by
    simpa using (natDegree_X_sub_C (1 : R ⧸ I))
  let u : MonicDegreeEq (R ⧸ I) (m+1) :=
    .mk _ (monic_X_pow _) (by rw [monic_X.natDegree_pow,natDegree_X,mul_one])
  let v : MonicDegreeEq (R ⧸ I) (m+1) :=
    .mk _ (h.pow _) (by rw [h.natDegree_pow,hd,mul_one])
  have hn : p.natDegree = m+1+(m+1) := by
    rw [← hp.natDegree_map (Ideal.Quotient.mk I),hm,
      (monic_X_pow _).natDegree_mul (h.pow _),monic_X.natDegree_pow,h.natDegree_pow,
      hd,natDegree_X,mul_one]
  have hc : IsCoprime (X : (R ⧸ I)[X]) (X-1) := ⟨1,-1,by ring⟩
  obtain ⟨A,D,he,hc',ha,hd'⟩ := factor hn (.mk p hp rfl) hh hf u v hm.symm hc.pow
  refine ⟨A,D,m,?_,hc',ha,hd'⟩
  rw [← map_mul,he]
  exact hz

end Split

namespace Split
open Polynomial
variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B] {I : Ideal R}

lemma mod_other (I : Ideal R) (b : B) (q : R[X]) (m : ℕ)
    (h : q.map (Ideal.Quotient.mk I) = (X-1)^m) :
    Ideal.Quotient.mk (extended I B) (aeval b q) =
      (Ideal.Quotient.mk (extended I B) b - 1)^m := by
  let g := Ideal.Quotient.mk (extended I B)
  let f := g.comp (algebraMap R B)
  let w : R ⧸ I →+* B ⧸ extended I B := Ideal.Quotient.lift I f
    (fun _ hz => Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hz))
  have hh : q.map f = (X-1)^m := by
    change q.map (w.comp (Ideal.Quotient.mk I)) = _
    rw [← Polynomial.map_map,h,Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,
      Polynomial.map_one]
  rw [aeval_def,hom_eval₂,← Polynomial.eval_map,show q.map _ = _ from hh,eval_pow,eval_sub,
    eval_X,eval_one]

theorem lift_idempotent [Algebra.IsIntegral R B]
    (hh : HenselianRing R I) (hf : I.FG) (b : B) (hb : b*b-b ∈ extended I B) :
    ∃ e : B, IsIdempotentElem e ∧ e-b ∈ extended I B := by
  by_cases hi : I = ⊤
  · exact ⟨0,by simp [IsIdempotentElem],by rw [extended,hi,Ideal.map_top];trivial⟩
  let _ := Ideal.Quotient.nontrivial_iff.mpr hi
  let _ := (Ideal.Quotient.mk I).domain_nontrivial
  obtain ⟨A,D,m,hz,hc,ha,hd⟩ := separate hh hf b hb
  obtain ⟨u,v,h⟩ := hc.map (aeval b).toRingHom
  let x := aeval b A
  let y := aeval b D
  change u*x + v*y = 1 at h
  change x*y = 0 at hz
  refine ⟨u*x,?_,?_⟩
  · change u*x * (u*x) = u*x
    calc
      _ = u*x * (u*x + v*y) - (u*v)*(x*y) := by ring
      _ = u*x := by rw [h,hz,mul_zero,sub_zero,mul_one]
  · let f := Ideal.Quotient.mk (extended I B)
    have h₀ : IsIdempotentElem (f b) := by
      change f b * f b = f b
      rw [← map_mul]
      exact Ideal.Quotient.eq.mpr hb
    have hx : f x = f b := (mod_eval I b A _ ha).trans (h₀.pow_succ_eq _)
    have hy : f y = (f b - 1)^(m+1) := mod_other I b D _ hd
    have hz' : f y * f b = 0 := by
      rw [hy,pow_succ,mul_assoc,sub_mul,h₀.eq,one_mul,sub_self,mul_zero]
    have e := congrArg (fun z => f z * f b) h
    simp only [map_add,add_mul,map_mul,map_one,one_mul,mul_assoc,hx,h₀.eq,hz',
      mul_zero,add_zero] at e
    apply Ideal.Quotient.eq.mp
    change f (u*x) = f b
    rw [map_mul,hx,e]

theorem lift_quotient [Algebra.IsIntegral R B] (hh : HenselianRing R I)
    (hf : I.FG) (x : B ⧸ extended I B) (hx : IsIdempotentElem x) :
    ∃ e : B, IsIdempotentElem e ∧ Ideal.Quotient.mk (extended I B) e = x := by
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨e,he,hh'⟩ := lift_idempotent hh hf b
    (Ideal.Quotient.eq.mp (by rw [map_mul];exact hx))
  exact ⟨e,he,Ideal.Quotient.eq.mpr hh'⟩

end Split
end GraphTower
end
