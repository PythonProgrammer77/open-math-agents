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
