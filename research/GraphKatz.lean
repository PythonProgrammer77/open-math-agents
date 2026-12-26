import OMAStatements.S_mo_230432
/-!
# Transport of bases in arbitrary countable towers of finite étale schemes

Along a specialization of geometric points, enlarge the common test scheme to
realize finitely many sections at a time. Equality is detected by a clopen diagonal.
Generalizing and specializing lifts show that these partial choices give bijections.
A recursive refinement transports the operations and the whole compatible basis.
-/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.S_mo_230432
noncomputable section
namespace GraphTower

namespace Path
variable {X Y T : Scheme.{0}} {K L : Type} [Field K] [Field L]


lemma through [IsAlgClosed K] (f : Y ⟶ T) [IsFinite f] (t : Base K ⟶ T) (o : Base K)
    (y : Y) (h : f y = t o) : ∃ z : Base K ⟶ Y, z ≫ f = t ∧ z o = y := by
  obtain ⟨x,hx,_⟩ := Scheme.Pullback.exists_preimage_pullback y o h
  let p := pullback.snd f t
  have hD : _root_.IsDiscrete (Set.univ : Set (pullback f t : Scheme)) := by
    simpa using p.isDiscrete_preimage (isDiscrete_univ_iff.mpr inferInstance)
  let : DiscreteTopology (pullback f t : Scheme) := isDiscrete_univ_iff.mp hD
  have hc : IsClosed {x} := isClosed_singleton
  refine ⟨pointOfClosedPoint p x hc ≫ pullback.fst _ _,?_,?_⟩
  · rw [Category.assoc,pullback.condition,← Category.assoc,pointOfClosedPoint_comp,
      Category.id_comp]
  · rw [Scheme.Hom.comp_apply,pointOfClosedPoint_apply,hx]

lemma diag_iff (f : Y ⟶ X) [Etale f] (a b : T ⟶ Y) (h : a ≫ f = b ≫ f)
    (t : Base K ⟶ T) (o : Base K) :
    t ≫ a = t ≫ b ↔ pullback.lift a b h (t o) ∈ Set.range (pullback.diagonal f) := by
  constructor
  · intro e
    have H : (t ≫ a) ≫ pullback.diagonal f = t ≫ pullback.lift a b h := by
      apply pullback.hom_ext
      · erw [Category.assoc,pullback.diagonal_fst,Category.comp_id,Category.assoc,pullback.lift_fst]
      · erw [Category.assoc,pullback.diagonal_snd,Category.comp_id,Category.assoc,pullback.lift_snd,e]
    exact ⟨(t ≫ a) o,by rw [← Scheme.Hom.comp_apply,H,Scheme.Hom.comp_apply]⟩
  · intro e
    let w := t ≫ pullback.lift a b h
    have hx : Set.range w ⊆ Set.range (pullback.diagonal f) := by
      rintro _ ⟨z,rfl⟩
      rw [Subsingleton.elim z o]
      exact e
    obtain ⟨g,hg⟩ : ∃ g : Base K ⟶ Y, g ≫ pullback.diagonal f = t ≫ pullback.lift a b h :=
      ⟨_,IsOpenImmersion.lift_fac _ _ hx⟩
    have e₁ := congrArg (· ≫ pullback.fst f f) hg
    have e₂ := congrArg (· ≫ pullback.snd f f) hg
    simp only [Category.assoc,pullback.diagonal_fst,pullback.diagonal_snd,Category.comp_id,
      pullback.lift_fst,pullback.lift_snd] at e₁ e₂
    exact e₁.symm.trans e₂

lemma agree (f : Y ⟶ X) [Etale f] [IsFinite f] (a b : T ⟶ Y) (h : a ≫ f = b ≫ f)
    (s : Base L ⟶ T) (t : Base K ⟶ T) {i : Base L} {o : Base K} (h₀ : t o ⤳ s i) :
    s ≫ a = s ≫ b ↔ t ≫ a = t ≫ b := by
  rw [diag_iff f a b h s i,diag_iff f a b h t o]
  have H := h₀.map (pullback.lift a b h).continuous
  exact ⟨H.mem_open (IsOpenImmersion.isOpen_range _),
    H.mem_closed (pullback.diagonal f).isClosedMap.isClosed_range⟩

end Path

namespace Path
variable {X : Scheme.{0}} {K L : Type} [Field K] [Field L]
def pt (K : Type) [Field K] : Base K := Classical.arbitrary _

/-- A common test scheme carrying lifts of the two geometric points, with the first
underlying point a specialization of the second. -/
structure Span (s : Base L ⟶ X) (t : Base K ⟶ X) where
  T : Scheme.{0}
  b : T ⟶ X
  u : Base L ⟶ T
  v : Base K ⟶ T
  hu : u ≫ b = s
  hv : v ≫ b = t
  sp : v (pt K) ⤳ u (pt L)

namespace Span
variable {s : Base L ⟶ X} {t : Base K ⟶ X} (A : Span s t)

def here {V : Over X} (z : Sections V A.b) : Sections V s :=
  ⟨A.u ≫ z.val,by rw [Category.assoc,z.property,A.hu]⟩

def there {V : Over X} (z : Sections V A.b) : Sections V t :=
  ⟨A.v ≫ z.val,by rw [Category.assoc,z.property,A.hv]⟩

lemma eq_iff {V : Over X} [Etale V.hom] [IsFinite V.hom] (z w : Sections V A.b) :
    A.here z = A.here w ↔ A.there z = A.there w := by
  rw [Subtype.ext_iff,Subtype.ext_iff]
  exact agree V.hom _ _ (z.property.trans w.property.symm) _ _ A.sp

def Refines (B : Span s t) : Prop :=
  ∃ p : B.T ⟶ A.T, p ≫ A.b = B.b ∧ B.u ≫ p = A.u ∧ B.v ≫ p = A.v

lemma trans {B C : Span s t} (h : A.Refines B) (k : B.Refines C) : A.Refines C := by
  obtain ⟨p,e,u,v⟩ := h
  obtain ⟨q,d,a,b⟩ := k
  exact ⟨q ≫ p,by rw [Category.assoc,e,d],by rw [← Category.assoc,a,u],
    by rw [← Category.assoc,b,v]⟩

lemma persist {B : Span s t} (h : A.Refines B) {V : Over X} (z : Sections V A.b) :
    ∃ w : Sections V B.b, B.here w = A.here z ∧ B.there w = A.there z := by
  obtain ⟨p,e,u,v⟩ := h
  refine ⟨⟨p ≫ z.val,by rw [Category.assoc,z.property,e]⟩,Subtype.ext ?_,Subtype.ext ?_⟩
  · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ z.val) u)
  · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ z.val) v)

def Realizes (V : Over X) : Prop := Function.Surjective (A.here (V := V))

variable [IsAlgClosed K] [IsAlgClosed L]
omit [IsAlgClosed L] in
lemma add {V : Over X} [Etale V.hom] [IsFinite V.hom] (x : Sections V s) :
    ∃ B : Span s t, A.Refines B ∧ ∃ z : Sections V B.b, B.here z = x := by
  let p := pullback.fst A.b V.hom
  let q := pullback.snd A.b V.hom
  let u := pullback.lift A.u x.val (A.hu.trans x.property.symm)
  have hu : u ≫ p = A.u := pullback.lift_fst _ _ _
  have hh : A.v (pt K) ⤳ p (u (pt L)) := by rw [← Scheme.Hom.comp_apply,hu]; exact A.sp
  obtain ⟨y,hsp,hy⟩ := Flat.generalizingMap p hh
  obtain ⟨v,hv,he⟩ := through p A.v (pt K) y hy
  have hp : v (pt K) ⤳ u (pt L) := he.symm ▸ hsp
  let B : Span s t := ⟨_,p ≫ A.b,u,v,by rw [← Category.assoc,hu,A.hu],
    by rw [← Category.assoc,hv,A.hv],hp⟩
  exact ⟨B,⟨p,rfl,hu,hv⟩,⟨q,pullback.condition.symm⟩,Subtype.ext (pullback.lift_snd _ _ _)⟩

end Span
end Path

namespace Path.Span
variable {X : Scheme.{0}} {K L : Type} [Field K] [Field L]
variable {s : Base L ⟶ X} {t : Base K ⟶ X} (A : Span s t)

lemma back [IsAlgClosed L] {V : Over X} [IsFinite V.hom] (x : Sections V t) :
    ∃ B : Span s t, A.Refines B ∧ ∃ z : Sections V B.b, B.there z = x := by
  let p := pullback.fst A.b V.hom
  let q := pullback.snd A.b V.hom
  let v := pullback.lift A.v x.val (A.hv.trans x.property.symm)
  have hv : v ≫ p = A.v := pullback.lift_fst _ _ _
  have hh : p (v (pt K)) ⤳ A.u (pt L) := by rw [← Scheme.Hom.comp_apply,hv]; exact A.sp
  obtain ⟨y,hsp,hy⟩ := p.isClosedMap.specializingMap hh
  obtain ⟨u,hu,he⟩ := through p A.u (pt L) y hy
  have hp : v (pt K) ⤳ u (pt L) := by rw [he]; exact hsp
  let B : Span s t := ⟨_,p ≫ A.b,u,v,by rw [← Category.assoc,hu,A.hu],
    by rw [← Category.assoc,hv,A.hv],hp⟩
  exact ⟨B,⟨p,rfl,hu,hv⟩,⟨q,pullback.condition.symm⟩,Subtype.ext (pullback.lift_snd _ _ _)⟩

lemma finite [IsAlgClosed K] (V : Over X) [Etale V.hom] [IsFinite V.hom]
    [Finite (Sections V s)] : ∃ B : Span s t, A.Refines B ∧ B.Realizes V := by
  suffices h : ∀ S : Set (Sections V s), S.Finite → ∃ B : Span s t, A.Refines B ∧
      ∀ x ∈ S, ∃ z : Sections V B.b, B.here z = x by
    obtain ⟨B,hB,h⟩ := h _ Set.finite_univ
    exact ⟨B,hB,fun x => h x trivial⟩
  intro S hS
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨A,⟨𝟙 _,Category.id_comp _,Category.comp_id _,Category.comp_id _⟩,
      fun _ hx => hx.elim⟩
  | @insert x S _ _ ih =>
    obtain ⟨B,hB,f⟩ := ih
    obtain ⟨C,hC,k⟩ := B.add x
    refine ⟨C,A.trans hB hC,?_⟩
    rintro y (rfl|hy)
    · exact k
    · obtain ⟨z,rfl⟩ := f y hy
      obtain ⟨w,hw,_⟩ := B.persist hC z
      exact ⟨w,hw⟩

variable {V : Over X} [Etale V.hom] [IsFinite V.hom]

def move (h : A.Realizes V) (x : Sections V s) : Sections V t :=
  A.there (h x).choose

lemma move_here (h : A.Realizes V) (z : Sections V A.b) :
    A.move h (A.here z) = A.there z :=
  (A.eq_iff _ _).mp (h _).choose_spec

lemma move_refine (h : A.Realizes V) {B : Span s t} (r : A.Refines B) (z : Sections V B.b) :
    A.move h (B.here z) = B.there z := by
  obtain ⟨w,hw,he⟩ := A.persist r (h (B.here z)).choose
  exact he.symm.trans ((B.eq_iff _ _).mp (hw.trans (h _).choose_spec))

def equiv [IsAlgClosed L] (h : A.Realizes V) : Sections V s ≃ Sections V t :=
  Equiv.ofBijective (A.move h) (by
    constructor
    · intro x y e
      exact (h x).choose_spec.symm.trans (((A.eq_iff _ _).mpr e).trans (h y).choose_spec)
    · intro y
      obtain ⟨B,r,z,rfl⟩ := A.back y
      exact ⟨_,A.move_refine h r z⟩)

end Path.Span

namespace Path
variable {X : Scheme.{0}} {K L : Type} [Field K] [Field L]

def Based (ℓ : ℕ) (F : Tower X) {T : Scheme.{0}} (t : T ⟶ X) : Prop :=
  ∃ r : ℕ, ∃ b : ∀ i, Sections (F.cover i) t ≃ (Fin r → ZMod (ℓ^(i+1))),
    ∀ i, (∀ x y, b i (F.sum i t x y) = b i x + b i y) ∧
      ∀ x j, b i (F.down i t x) j = ((b (i+1) x j).val : ZMod (ℓ^(i+1)))

def Natural (F : Tower X) : Prop :=
  ∀ i {T T' : Scheme.{0}} (t : T ⟶ X) (a : T' ⟶ T),
    (∀ x y, restrict a (F.sum i t x y) =
      F.sum i (a ≫ t) (restrict a x) (restrict a y)) ∧
    (∀ x, restrict a (F.down i t x) = F.down i (a ≫ t) (restrict a x))

def Covers (F : Tower X) : Prop := ∀ i, IsFinite (F.cover i).hom ∧ Etale (F.cover i).hom

variable {F : Tower X}

def pull {V : Over X} {T T' : Scheme.{0}} {f : T ⟶ X} {g : T' ⟶ X}
    (a : T' ⟶ T) (e : a ≫ f = g) (z : Sections V f) : Sections V g :=
  ⟨a ≫ z.val,by rw [Category.assoc,z.property,e]⟩

lemma pull_sum (hF : Natural F) {T T' : Scheme.{0}} {f : T ⟶ X} {g : T' ⟶ X}
    (a : T' ⟶ T) (e : a ≫ f = g) (n : ℕ) (x y : Sections (F.cover n) f) :
    F.sum n g (pull a e x) (pull a e y) = pull a e (F.sum n f x y) := by
  subst g
  exact ((hF n f a).1 x y).symm

lemma pull_down (hF : Natural F) {T T' : Scheme.{0}} {f : T ⟶ X} {g : T' ⟶ X}
    (a : T' ⟶ T) (e : a ≫ f = g) (n : ℕ) (x : Sections (F.cover (n+1)) f) :
    F.down n g (pull a e x) = pull a e (F.down n f x) := by
  subst g
  exact ((hF n f a).2 x).symm

namespace Span
variable {s : Base L ⟶ X} {t : Base K ⟶ X} (A : Span s t)

lemma move_sum (hF : Natural F) (n : ℕ)
    [IsFinite (F.cover n).hom] [Etale (F.cover n).hom] (h : A.Realizes (F.cover n))
    (x y : Sections (F.cover n) s) :
    A.move h (F.sum n s x y) = F.sum n t (A.move h x) (A.move h y) := by
  obtain ⟨x,rfl⟩ := h x
  obtain ⟨y,rfl⟩ := h y
  have he : F.sum n s (A.here x) (A.here y) = A.here (F.sum n A.b x y) :=
    pull_sum hF _ A.hu n x y
  rw [he,A.move_here,A.move_here,A.move_here]
  exact (pull_sum hF _ A.hv n x y).symm

lemma move_down (hF : Natural F) (n : ℕ) {B : Span s t} (r : A.Refines B)
    [IsFinite (F.cover n).hom] [Etale (F.cover n).hom]
    [IsFinite (F.cover (n+1)).hom] [Etale (F.cover (n+1)).hom]
    (h : A.Realizes (F.cover n)) (h' : B.Realizes (F.cover (n+1)))
    (x : Sections (F.cover (n+1)) s) :
    A.move h (F.down n s x) = F.down n t (B.move h' x) := by
  obtain ⟨x,rfl⟩ := h' x
  have he : F.down n s (B.here x) = B.here (F.down n B.b x) :=
    pull_down hF _ B.hu n x
  rw [he,A.move_refine h r,B.move_here]
  exact (pull_down hF _ B.hv n x).symm

end Span
end Path

namespace Path
variable {X : Scheme.{0}} {K L : Type} [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]
variable {s : Base L ⟶ X} {t : Base K ⟶ X} {F : Tower X}
variable {ℓ : ℕ}

def Equivalent (F : Tower X) {T U : Scheme.{0}} (s : T ⟶ X) (t : U ⟶ X) : Prop :=
  ∃ e : ∀ n, Sections (F.cover n) s ≃ Sections (F.cover n) t, ∀ n,
    (∀ x y, e n (F.sum n s x y) = F.sum n t (e n x) (e n y)) ∧
    ∀ x, e n (F.down n s x) = F.down n t (e (n+1) x)

theorem transport (hc : Covers F) (hf : Natural F) (sp : t (pt K) ⤳ s (pt L))
    (fin : ∀ n, Finite (Sections (F.cover n) s)) : Equivalent F s t := by
  let fi (i : ℕ) := (hc i).1
  let et (i : ℕ) := (hc i).2
  let fs (i : ℕ) := fin i
  let A : Span s t := ⟨X,𝟙 X,s,t,Category.comp_id _,Category.comp_id _,sp⟩
  let B (n : ℕ) (a : Span s t) := (a.finite (F.cover n)).choose
  have ref (n : ℕ) (a : Span s t) : a.Refines (B n a) := (a.finite (F.cover n)).choose_spec.1
  have rea (n : ℕ) (a : Span s t) : (B n a).Realizes (F.cover n) :=
    (a.finite (F.cover n)).choose_spec.2
  let D (n : ℕ) : Span s t := Nat.rec A B n
  refine ⟨fun n => (B n (D n)).equiv (rea n (D n)),fun n => ⟨?_,?_⟩⟩
  · exact (B n (D n)).move_sum hf n (rea n (D n))
  · exact (B n (D n)).move_down hf n (ref (n+1) (D (n+1))) (rea n (D n)) (rea _ _)

lemma transport_basis {T U : Scheme.{0}} {a : T ⟶ X} {b : U ⟶ X}
    (he : Equivalent F a b) (h : Based ℓ F a) : Based ℓ F b := by
  obtain ⟨e,he⟩ := he
  obtain ⟨r,c,hc⟩ := h
  refine ⟨r,fun n => (e n).symm.trans (c n),fun n => ⟨?_,?_⟩⟩
  · intro x y
    obtain ⟨x,rfl⟩ := (e n).surjective x
    obtain ⟨y,rfl⟩ := (e n).surjective y
    simp only [← (he n).1,Equiv.trans_apply,Equiv.symm_apply_apply,(hc n).1]
  · intro x j
    obtain ⟨x,rfl⟩ := (e (n+1)).surjective x
    simp only [← (he n).2,Equiv.trans_apply,Equiv.symm_apply_apply,(hc n).2]

theorem generalize [NeZero ℓ] (hc : Covers F) (hf : Natural F)
    (sp : t (pt K) ⤳ s (pt L)) (h : Based ℓ F s) : Based ℓ F t := by
  apply transport_basis (transport hc hf sp _) h
  obtain ⟨r,b,_⟩ := h
  exact fun n => Finite.of_injective _ (b n).injective

end Path

namespace Path
variable {B C : Type} [CommRing B] [CommRing C] {r : B →+* C}

def Meets {S X : Scheme.{0}} (j : S ⟶ X) : Prop :=
  ∀ x : X, ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (s : Base L ⟶ S),
    x ⤳ (s ≫ j) (pt L)

lemma meets_of_jacobson (hs : Function.Surjective r)
    (hj : RingHom.ker r ≤ Ideal.jacobson ⊥) : Meets (Spec.map (CommRingCat.ofHom r)) := by
  intro x
  let z : PrimeSpectrum B := x
  obtain ⟨M,hM,h⟩ := Ideal.exists_le_maximal z.asIdeal z.isPrime.ne_top
  let _ : M.IsMaximal := hM
  let _ : Field (B ⧸ M) := Ideal.Quotient.field M
  let L := AlgebraicClosure (B ⧸ M)
  let g : B →+* L := (algebraMap (B ⧸ M) L).comp (Ideal.Quotient.mk M)
  have he : M ≤ RingHom.ker g := by
    intro a ha
    rw [RingHom.mem_ker]
    simp only [g,RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem.mpr ha,map_zero]
  have hM' : Ideal.jacobson (⊥ : Ideal B) ≤ M :=
    sInf_le (s := {P : Ideal B | ⊥ ≤ P ∧ P.IsMaximal}) ⟨bot_le,hM⟩
  let f := r.liftOfSurjective hs ⟨g,hj.trans (hM'.trans he)⟩
  have hf : f.comp r = g := RingHom.liftOfSurjective_comp _ _ _
  refine ⟨L,inferInstance,inferInstance,Spec.map (CommRingCat.ofHom f),?_⟩
  rw [← Spec.map_comp,← CommRingCat.ofHom_comp,hf]
  apply (PrimeSpectrum.le_iff_specializes z (PrimeSpectrum.comap g (pt L))).mp
  apply (PrimeSpectrum.asIdeal_le_asIdeal _ _).mp
  intro a ha
  change g a ∈ (pt L : PrimeSpectrum L).asIdeal
  rw [RingHom.mem_ker.mp (he (h ha))]
  exact Ideal.zero_mem _

variable {S X : Scheme.{0}} {F : Tower S} {G : Tower X} {j : S ⟶ X} {ℓ : ℕ}

lemma base_change (h : ComesFrom j F G) {T : Scheme.{0}} (s : T ⟶ S)
    (hf : Based ℓ F s) : Based ℓ G (s ≫ j) := by
  obtain ⟨b,hb⟩ := h
  obtain ⟨r,c,hc⟩ := hf
  refine ⟨r,fun n => (b n s).symm.trans (c n),fun n => ⟨?_,?_⟩⟩
  · intro x y
    obtain ⟨x,rfl⟩ := (b n s).surjective x
    obtain ⟨y,rfl⟩ := (b n s).surjective y
    simp only [← (hb n s).1,Equiv.trans_apply,Equiv.symm_apply_apply,(hc n).1]
  · intro x k
    obtain ⟨x,rfl⟩ := (b (n+1) s).surjective x
    simp only [← (hb n s).2.1,Equiv.trans_apply,Equiv.symm_apply_apply,(hc n).2]

theorem lift_localSystem [NeZero ℓ] (hm : Meets j) (h : ComesFrom j F G)
    (hc : Covers G) (hn : Natural G) (hl : LocalSystem ℓ F) : LocalSystem ℓ G := by
  refine ⟨hc,hn,?_⟩
  intro K _ _ t
  obtain ⟨L,i,l,s,hs⟩ := hm (t (pt K))
  exact generalize hc hn hs (base_change h s (hl.2.2 L s))

end Path
end GraphTower
end

/-! # Lifting towers by comparison of individual finite étale covers -/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.S_mo_230432
noncomputable section
namespace GraphTower

namespace Comparison
variable {S X T : Scheme.{0}} {j : S ⟶ X}

def Essential (j : S ⟶ X) : Prop :=
  ∀ (V : Over S), IsFinite V.hom → Etale V.hom →
    ∃ (W : Over X) (i : V.left ⟶ W.left), IsFinite W.hom ∧ Etale W.hom ∧
      IsPullback i V.hom W.hom j

def Full (j : S ⟶ X) : Prop :=
  ∀ {Y Z : Scheme.{0}} (f : Y ⟶ X) (g : Z ⟶ X),
    IsFinite f → Etale f → IsFinite g → Etale g →
    ∀ q : pullback j f ⟶ Z, q ≫ g = pullback.fst j f ≫ j →
      ∃ p : Y ⟶ Z, p ≫ g = f ∧ pullback.snd j f ≫ p = q

/-- An individual finite étale lift, with the specified pullback isomorphism. -/
structure Lift (j : S ⟶ X) (V : Over S) where
  W : Over X
  i : V.left ⟶ W.left
  fin : IsFinite W.hom
  et : Etale W.hom
  cart : IsPullback i V.hom W.hom j

def pick (h : Essential j) (V : Over S) (a : IsFinite V.hom) (b : Etale V.hom) :
    Lift j V := by
  let p := (h V a b).choose_spec
  exact ⟨_,p.choose,p.choose_spec.1,p.choose_spec.2.1,p.choose_spec.2.2⟩

namespace Lift
variable {V : Over S} (D : Lift j V)

def compare (t : T ⟶ S) : Sections V t ≃ Sections D.W (t ≫ j) where
  toFun x := ⟨x.val ≫ D.i,by rw [Category.assoc,D.cart.w,← Category.assoc,x.property]⟩
  invFun y := ⟨D.cart.lift y.val t y.property,D.cart.lift_snd _ _ _⟩
  left_inv x := Subtype.ext (D.cart.hom_ext (D.cart.lift_fst _ _ _)
    ((D.cart.lift_snd _ _ _).trans x.property.symm))
  right_inv y := Subtype.ext (D.cart.lift_fst _ _ _)

lemma compare_val (t : T ⟶ S) (x : Sections V t) : (D.compare t x).val = x.val ≫ D.i := rfl

lemma compare_pull (t : T ⟶ S) {T' : Scheme.{0}} (a : T' ⟶ T) (x : Sections V t) :
    (D.compare (a ≫ t) (restrict a x)).val = a ≫ (D.compare t x).val :=
  Category.assoc _ _ _

end Lift

structure Binary {S : Scheme.{0}} (V P : Over S) where
  op : ∀ {T : Scheme.{0}} (t : T ⟶ S), Sections V t → Sections V t → Sections P t
  nat : ∀ {T T' : Scheme.{0}} (t : T ⟶ S) (a : T' ⟶ T) (x y : Sections V t),
    restrict a (op t x y) = op (a ≫ t) (restrict a x) (restrict a y)

namespace Pair
variable (V : Over X)
abbrev obj := pullback V.hom V.hom
abbrev fst : obj V ⟶ V.left := pullback.fst V.hom V.hom
abbrev snd : obj V ⟶ V.left := pullback.snd V.hom V.hom
abbrev proj := fst V ≫ V.hom

def tuple {t : T ⟶ X} (x y : Sections V t) : T ⟶ obj V :=
  pullback.lift x.val y.val (x.property.trans y.property.symm)

lemma left {t : T ⟶ X} (x y : Sections V t) : tuple V x y ≫ fst V = x.val :=
  pullback.lift_fst _ _ _

lemma right {t : T ⟶ X} (x y : Sections V t) : tuple V x y ≫ snd V = y.val :=
  pullback.lift_snd _ _ _

lemma to_base {t : T ⟶ X} (x y : Sections V t) : tuple V x y ≫ proj V = t :=
  (Category.assoc _ _ _).symm.trans (by rw [left,x.property])

def from_map (W : Over X) (p : obj V ⟶ W.left) (h : p ≫ W.hom = proj V) :
    Binary V W where
  op _ x y := ⟨tuple V x y ≫ p,by rw [Category.assoc,h,to_base]⟩
  nat t a x y := by
    apply Subtype.ext
    change a ≫ tuple V x y ≫ p = tuple V (restrict a x) (restrict a y) ≫ p
    rw [← Category.assoc]
    congr 1
    apply pullback.hom_ext
    · rw [Category.assoc,left,left];rfl
    · rw [Category.assoc,right,right];rfl

end Pair
end Comparison

namespace Comparison
variable {S X T : Scheme.{0}} {j : S ⟶ X} {V P : Over S}
open Pair

lemma recovers (D : Lift j V) {T U : Scheme.{0}} (t : T ⟶ S) (u : U ⟶ S)
    (m : U ⟶ T) (e : m ≫ t = u) (x : Sections V t) (a : Sections V u)
    (he : m ≫ (D.compare t x).val = (D.compare u a).val) :
    Path.pull m e x = a := by
  subst u
  apply (D.compare _).injective
  exact Subtype.ext ((D.compare_pull t m x).trans he)

lemma op_pull (F : Binary V P) {T U : Scheme.{0}} (t : T ⟶ S) (u : U ⟶ S)
    (m : U ⟶ T) (e : m ≫ t = u) (x y : Sections V t) :
    Path.pull m e (F.op t x y) = F.op u (Path.pull m e x) (Path.pull m e y) := by
  subst u
  exact F.nat t m x y

theorem operation (full : Full j) (D : Lift j V) (E : Lift j P) (F : Binary V P) :
    ∃ G : Binary D.W E.W, ∀ {T : Scheme.{0}} (t : T ⟶ S) (x y : Sections V t),
      E.compare t (F.op t x y) = G.op (t ≫ j) (D.compare t x) (D.compare t y) := by
  let W := D.W
  let t := pullback.fst j (proj W)
  let m := pullback.snd j (proj W)
  have h : m ≫ proj W = t ≫ j := pullback.condition.symm
  have h₁ : (m ≫ fst W) ≫ W.hom = t ≫ j := (Category.assoc _ _ _).trans h
  have h₂ : (m ≫ snd W) ≫ W.hom = t ≫ j := by
    rw [Category.assoc]
    exact (congrArg (m ≫ ·) (pullback.condition (f := W.hom) (g := W.hom)).symm).trans h
  let a := (D.compare t).symm ⟨m ≫ fst W,h₁⟩
  let b := (D.compare t).symm ⟨m ≫ snd W,h₂⟩
  let r := E.compare t (F.op t a b)
  let _ : IsFinite W.hom := D.fin
  let _ : Etale W.hom := D.et
  obtain ⟨p,hp,hq⟩ := full (proj W) E.W.hom inferInstance inferInstance E.fin E.et r.val r.property
  refine ⟨from_map W E.W p hp,?_⟩
  intro T u x y
  let z := tuple W (D.compare u x) (D.compare u y)
  let d := pullback.lift u z (to_base W (D.compare u x) (D.compare u y)).symm
  have e : d ≫ t = u := pullback.lift_fst _ _ _
  have ed : d ≫ m = z := pullback.lift_snd _ _ _
  have ex : Path.pull d e a = x := by
    refine recovers D t u d e a x ?_
    unfold a
    rw [Equiv.apply_symm_apply]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ fst W) ed).trans (left W _ _))
  have ey : Path.pull d e b = y := by
    refine recovers D t u d e b y ?_
    unfold b
    rw [Equiv.apply_symm_apply]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ snd W) ed).trans (right W _ _))
  have ee := op_pull F t u d e a b
  rw [ex,ey] at ee
  apply Subtype.ext
  change (E.compare u (F.op u x y)).val = z ≫ p
  rw [← ee,E.compare_val]
  change (d ≫ (F.op t a b).val) ≫ E.i = z ≫ p
  rw [Category.assoc,← ed,Category.assoc]
  exact congrArg (d ≫ ·) hq.symm

end Comparison

namespace Comparison
variable {S X : Scheme.{0}} {j : S ⟶ X} {F : Tower S} {ℓ : ℕ}

def add (n : ℕ) (h : Path.Natural F) : Binary (F.cover n) (F.cover n) where
  op := F.sum n
  nat t a := (h n t a).1

def forget (n : ℕ) (h : Path.Natural F) : Binary (F.cover (n+1)) (F.cover n) where
  op t x _ := F.down n t x
  nat t a x _ := (h n t a).2 x

theorem tower [NeZero ℓ] (ess : Essential j) (full : Full j) (hm : Path.Meets j)
    (hl : LocalSystem ℓ F) : ∃ G : Tower X, LocalSystem ℓ G ∧ ComesFrom j F G := by
  let D (n : ℕ) := pick ess (F.cover n) (hl.1 n).1 (hl.1 n).2
  choose plus hp using fun n => operation full (D n) (D n) (add n hl.2.1)
  choose red hr using fun n => operation full (D (n+1)) (D n) (forget n hl.2.1)
  let G : Tower X := {
    cover := fun n => (D n).W
    sum := fun n _ => (plus n).op
    down := fun n _ t x => (red n).op t x x }
  have hc : Path.Covers G := fun n => ⟨(D n).fin,(D n).et⟩
  have hn : Path.Natural G := by
    intro n T T' t a
    exact ⟨(plus n).nat t a,fun x => (red n).nat t a x x⟩
  have he : ComesFrom j F G := by
    refine ⟨fun n _ => (D n).compare,?_⟩
    intro n T t
    exact ⟨hp n t,fun x => hr n t x x,fun b x => (D n).compare_pull _ b x⟩
  exact ⟨G,Path.lift_localSystem hm he hc hn hl,he⟩

theorem affine {B C : Type} [CommRing B] [CommRing C] (r : B →+* C)
    (hs : Function.Surjective r) (hj : RingHom.ker r ≤ Ideal.jacobson ⊥)
    (ess : Essential (Spec.map (CommRingCat.ofHom r)))
    (full : Full (Spec.map (CommRingCat.ofHom r)))
    [NeZero ℓ] {D : Tower (Base C)} (h : LocalSystem ℓ D) :
    ∃ G : Tower (Base B), LocalSystem ℓ G ∧ ComesFrom (Spec.map (CommRingCat.ofHom r)) D G :=
  tower ess full (Path.meets_of_jacobson hs hj) h

end Comparison
end GraphTower
end

/-! # Natural paths between geometric fiber functors and the induced map of groups -/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.S_mo_230432
noncomputable section
namespace GraphTower

namespace Monodromy
open Comparison
variable {X T U R : Scheme.{0}} {K L : Type} [Field K] [Field L]

structure Cover (X : Scheme.{0}) where
  V : Over X
  fin : IsFinite V.hom
  et : Etale V.hom

abbrev Fib (s : T ⟶ X) (Y : Cover X) := Sections Y.V s

instance finite [IsAlgClosed K] (s : Base K ⟶ X) (Y : Cover X) :
    Finite (Fib s Y) := by
  let _ := Y.fin
  let p := pullback.fst s Y.V.hom
  have h : (Set.univ : Set (pullback s Y.V.hom : Scheme)).Finite := by
    simpa using p.finite_preimage Set.finite_univ
  let _ := Set.finite_univ_iff.mp h
  let g : Fib s Y → {a : Base K ⟶ pullback s Y.V.hom // a ≫ p = 𝟙 _} :=
    fun x => ⟨pullback.lift (𝟙 _) x.val ((Category.id_comp _).trans x.property.symm),
      pullback.lift_fst _ _ _⟩
  apply Finite.of_injective (fun x => (pointEquivClosedPoint p) (g x))
  intro x y e
  have he := congrArg Subtype.val ((pointEquivClosedPoint p).injective e)
  apply Subtype.ext
  have d := congrArg (· ≫ pullback.snd s Y.V.hom) he
  exact (pullback.lift_snd _ _ _).symm.trans (d.trans (pullback.lift_snd _ _ _))

/-- Naturality for operations represented on finite étale covers. Unary maps are
included as operations ignoring the second argument. -/
def Compatible {s : T ⟶ X} {t : U ⟶ X}
    (e : ∀ Y : Cover X, Fib s Y ≃ Fib t Y) : Prop :=
  ∀ (Y Z : Cover X) (f : Binary Y.V Z.V) (x y : Fib s Y),
    e Z (f.op s x y) = f.op t (e Y x) (e Y y)

lemma Compatible.trans {s : T ⟶ X} {t : U ⟶ X} {u : R ⟶ X}
    {e : ∀ Y : Cover X, Fib s Y ≃ Fib t Y} {d : ∀ Y : Cover X, Fib t Y ≃ Fib u Y}
    (he : Compatible e) (hd : Compatible d) : Compatible (fun Y => (e Y).trans (d Y)) := by
  intro Y Z f x y
  simp only [Equiv.trans_apply,he Y Z,hd Y Z]

lemma Compatible.symm {s : T ⟶ X} {t : U ⟶ X} {e : ∀ Y : Cover X, Fib s Y ≃ Fib t Y}
    (he : Compatible e) : Compatible (fun Y => (e Y).symm) := by
  intro Y Z f x y
  apply (e Z).injective
  rw [Equiv.apply_symm_apply,he Y Z,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

def group (s : T ⟶ X) : Subgroup (∀ Y : Cover X, Equiv.Perm (Fib s Y)) where
  carrier := {e | Compatible e}
  one_mem' := fun _ _ _ _ _ => rfl
  mul_mem' {a b} h k := Compatible.trans (e := b) (d := a) k h
  inv_mem' {a} h := Compatible.symm (e := a) h

abbrev Aut (s : T ⟶ X) := ↥(group s)
lemma natural {s : T ⟶ X} (g : Aut s) : Compatible g.val := g.property

end Monodromy

namespace Monodromy
open Comparison GraphTower.Path Filter
open scoped Classical
variable {X : Scheme.{0}} {K L : Type} [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]
variable {s : Base L ⟶ X} {t : Base K ⟶ X}

lemma refine_finset (A : Span s t) (J : Finset (Cover X)) :
    ∃ B : Span s t, ∀ Y ∈ J, B.Realizes Y.V := by
  induction J using Finset.induction_on with
  | empty => exact ⟨A,by simp⟩
  | @insert Y J _ ih =>
    obtain ⟨B,h⟩ := ih
    let _ := Y.fin
    let _ := Y.et
    obtain ⟨C,hC,e⟩ := B.finite Y.V
    refine ⟨C,?_⟩
    intro Z hZ
    rcases Finset.mem_insert.mp hZ with rfl|hm
    · exact e
    · intro x
      obtain ⟨z,rfl⟩ := h Z hm x
      obtain ⟨w,hw,_⟩ := B.persist hC z
      exact ⟨w,hw⟩

def systems (sp : t (pt K) ⤳ s (pt L)) (J : Finset (Cover X)) : Span s t :=
  (refine_finset ⟨X,𝟙 X,s,t,Category.comp_id _,Category.comp_id _,sp⟩ J).choose

def filterOf (X : Scheme.{0}) := Ultrafilter.of (atTop : Filter (Finset (Cover X)))

def Shares (A : Span s t) {Y : Cover X} (x : Fib s Y) (y : Fib t Y) : Prop :=
  ∃ z : Sections Y.V A.b, A.here z = x ∧ A.there z = y

variable (sp : t (pt K) ⤳ s (pt L))

lemma realizes_eventually (Y : Cover X) :
    ∀ᶠ J in (filterOf X : Filter (Finset (Cover X))), (systems sp J).Realizes Y.V := by
  apply Filter.Eventually.filter_mono (Ultrafilter.of_le atTop)
  filter_upwards [eventually_ge_atTop ({Y} : Finset (Cover X))] with J hJ
  exact (refine_finset ⟨X,𝟙 X,s,t,Category.comp_id _,Category.comp_id _,sp⟩ J).choose_spec
    Y (hJ (Finset.mem_singleton_self Y))

def Together {Y : Cover X} (x : Fib s Y) (y : Fib t Y) : Prop :=
  ∀ᶠ J in (filterOf X : Filter (Finset (Cover X))), Shares (systems sp J) x y

lemma pair_right {Y : Cover X} (x : Fib s Y) : ∃ y : Fib t Y, Together sp x y := by
  apply (Ultrafilter.eventually_exists_iff (f := filterOf X)
    (P := fun y J => Shares (systems sp J) x y)).mp
  filter_upwards [realizes_eventually sp Y] with J hJ
  obtain ⟨z,e⟩ := hJ x
  exact ⟨_,z,e,rfl⟩

lemma pair_left {Y : Cover X} (y : Fib t Y) : ∃ x : Fib s Y, Together sp x y := by
  let _ := Y.fin
  let _ := Y.et
  apply (Ultrafilter.eventually_exists_iff (f := filterOf X)
    (P := fun x J => Shares (systems sp J) x y)).mp
  filter_upwards [realizes_eventually sp Y] with J hJ
  let A := systems sp J
  obtain ⟨x,rfl⟩ := (A.equiv hJ).surjective y
  exact ⟨x,(hJ x).choose,(hJ x).choose_spec,rfl⟩

lemma eq_iff {Y : Cover X} {x x' : Fib s Y} {y y' : Fib t Y}
    (h : Together sp x y) (h' : Together sp x' y') : x = x' ↔ y = y' := by
  let _ := Y.fin
  let _ := Y.et
  obtain ⟨J,⟨z,rfl,rfl⟩,w,rfl,rfl⟩ := (Filter.Eventually.and h h').exists
  exact (systems sp J).eq_iff _ _

def path (Y : Cover X) : Fib s Y ≃ Fib t Y :=
  Equiv.ofBijective (fun x => (pair_right sp x).choose) (by
    constructor
    · exact fun x y e => (eq_iff sp (pair_right sp x).choose_spec
        (pair_right sp y).choose_spec).mpr e
    · intro y
      obtain ⟨x,h⟩ := pair_left sp y
      exact ⟨x,(eq_iff sp (pair_right sp x).choose_spec h).mp rfl⟩)

lemma together (Y : Cover X) (x : Fib s Y) : Together sp x (path sp Y x) :=
  (pair_right sp x).choose_spec

end Monodromy

namespace Monodromy
open Comparison GraphTower.Path Filter
variable {X : Scheme.{0}} {K L : Type} [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]
variable {s : Base L ⟶ X} {t : Base K ⟶ X}

theorem path_compatible (sp : t (pt K) ⤳ s (pt L)) : Compatible (path sp) := by
  intro Y Z f x y
  let z := f.op s x y
  have h : Together sp z (f.op t (path sp Y x) (path sp Y y)) := by
    unfold Together
    filter_upwards [together sp Y x,together sp Y y] with J hx hy
    obtain ⟨a,ha,ea⟩ := hx
    obtain ⟨b,hb,eb⟩ := hy
    let A := systems sp J
    refine ⟨f.op A.b a b,?_,?_⟩
    · exact (op_pull f _ _ _ A.hu a b).trans (congrArg₂ (f.op s) ha hb)
    · exact (op_pull f _ _ _ A.hv a b).trans (congrArg₂ (f.op t) ea eb)
  exact (eq_iff sp (together sp Z z) h).mp rfl

variable {M N : Type} [Field M] [Field N] [IsAlgClosed M] [IsAlgClosed N]
    {a : Base M ⟶ X} {b : Base N ⟶ X}

def loop (h : t (pt K) ⤳ s (pt L)) (ha : t (pt K) ⤳ a (pt M))
    (hb : b (pt N) ⤳ a (pt M)) (hs : b (pt N) ⤳ s (pt L)) : Aut s :=
  ⟨fun Y => (((path h Y).trans (path ha Y).symm).trans (path hb Y)).trans (path hs Y).symm,
    (((path_compatible h).trans (path_compatible ha).symm).trans (path_compatible hb)).trans
      (path_compatible hs).symm⟩

lemma loop_apply (h : t (pt K) ⤳ s (pt L)) (ha : t (pt K) ⤳ a (pt M))
    (hb : b (pt N) ⤳ a (pt M)) (hs : b (pt N) ⤳ s (pt L)) (Y : Cover X) (x : Fib s Y) :
    (loop h ha hb hs).val Y x =
      (path hs Y).symm (path hb Y ((path ha Y).symm (path h Y x))) := rfl

end Monodromy

namespace Monodromy
open Comparison GraphTower.Path
variable {S X T : Scheme.{0}} (j : S ⟶ X) (Y Z : Cover X)

def change : Cover S := by
  let _ := Y.fin
  let _ := Y.et
  refine ⟨Over.mk (pullback.snd Y.V.hom j),?_,?_⟩
  · change IsFinite (pullback.snd Y.V.hom j)
    infer_instance
  · change Etale (pullback.snd Y.V.hom j)
    infer_instance

def cartesian : Lift j (change j Y).V :=
  ⟨Y.V,pullback.fst _ _,Y.fin,Y.et,IsPullback.of_hasPullback _ _⟩

def fiberMap (s : T ⟶ S) : Fib s (change j Y) ≃ Fib (s ≫ j) Y :=
  (cartesian j Y).compare s

def changeOp (f : Binary Y.V Z.V) : Binary (change j Y).V (change j Z).V where
  op t x y := (fiberMap j Z t).symm
    (f.op (t ≫ j) (fiberMap j Y t x) (fiberMap j Y t y))
  nat t a x y := by
    apply (fiberMap j Z _).injective
    rw [Equiv.apply_symm_apply]
    have hh (W : Cover X) (z : Fib t (change j W)) :
        fiberMap j W (a ≫ t) (restrict a z) =
          pull a (Category.assoc a t j).symm (fiberMap j W t z) :=
      Subtype.ext ((cartesian j W).compare_pull t a z)
    rw [hh,Equiv.apply_symm_apply,hh,hh,op_pull]

variable {Y Z} (s : T ⟶ S)
def act (g : Aut s) (Y : Cover X) : Equiv.Perm (Fib (s ≫ j) Y) :=
  ((fiberMap j Y s).symm.trans (g.val (change j Y))).trans (fiberMap j Y s)

lemma act_eq (g : Aut s) (x : Fib s (change j Y)) :
    act j s g Y (fiberMap j Y s x) = fiberMap j Y s (g.val (change j Y) x) := by
  simp only [act,Equiv.trans_apply,Equiv.symm_apply_apply]

lemma act_compatible (g : Aut s) : Compatible (act j s g) := by
  intro Y Z f x y
  obtain ⟨x,rfl⟩ := (fiberMap j Y s).surjective x
  obtain ⟨y,rfl⟩ := (fiberMap j Y s).surjective y
  have hh (a b : Fib s (change j Y)) :
      f.op (s ≫ j) (fiberMap j Y s a) (fiberMap j Y s b) =
        fiberMap j Z s ((changeOp j Y Z f).op s a b) :=
    ((fiberMap j Z s).apply_symm_apply _).symm
  rw [hh,act_eq,act_eq,act_eq,hh,natural g _ _ (changeOp j Y Z f)]

def push : Aut s →* Aut (s ≫ j) where
  toFun g := ⟨act j s g,act_compatible j s g⟩
  map_one' := by
    apply Subtype.ext
    funext Y
    apply Equiv.ext
    intro x
    exact (fiberMap j Y s).apply_symm_apply x
  map_mul' a b := by
    apply Subtype.ext
    funext Y
    apply Equiv.ext
    intro x
    obtain ⟨x,rfl⟩ := (fiberMap j Y s).surjective x
    change act j s (a*b) Y _ = act j s a Y (act j s b Y _)
    rw [act_eq,act_eq,act_eq]
    rfl

end Monodromy

namespace Monodromy
open Comparison
variable {S X T U : Scheme.{0}} {j : S ⟶ X} {V : Cover S} {W : Cover X}

theorem intertwines
    (e : ∀ {T : Scheme.{0}} (t : T ⟶ S), Fib t V ≃ Fib (t ≫ j) W)
    (he : ∀ {T T' : Scheme.{0}} (t : T ⟶ S) (a : T' ⟶ T) (x : Fib t V),
      (e (a ≫ t) (restrict a x)).val = a ≫ (e t x).val)
    (s : U ⟶ S) (g : Aut s) (x : Fib s V) :
    (push j s g).val W (e s x) = e s (g.val V x) := by
  let f : Binary V.V (change j W).V := {
    op := fun t a _ => (fiberMap j W t).symm (e t a)
    nat := by
      intro T T' t b a _
      apply (fiberMap j W _).injective
      rw [Equiv.apply_symm_apply]
      apply Subtype.ext
      exact ((cartesian j W).compare_pull t b _).trans
        ((congrArg (fun z => b ≫ z.val) ((fiberMap j W t).apply_symm_apply
          (e t a))).trans (he t b a).symm) }
  have eq := natural g _ _ f x x
  exact (congrArg (fiberMap j W s) eq).trans ((fiberMap j W s).apply_symm_apply _)

def changeBase {V : Over X} {a b : T ⟶ X} (h : a = b) : Sections V a ≃ Sections V b where
  toFun x := ⟨x.val,x.property.trans h⟩
  invFun y := ⟨y.val,y.property.trans h.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma change_sum (G : Tower X) (n : ℕ) {a b : T ⟶ X} (h : a = b)
    (x y : Sections (G.cover n) a) :
    changeBase h (G.sum n a x y) = G.sum n b (changeBase h x) (changeBase h y) := by
  subst b
  rfl

lemma change_down (G : Tower X) (n : ℕ) {a b : T ⟶ X} (h : a = b)
    (x : Sections (G.cover (n+1)) a) :
    changeBase h (G.down n a x) = G.down n b (changeBase h x) := by
  subst b
  rfl

theorem compose {a : X ⟶ U} {F : Tower S} {G : Tower X} {H : Tower U}
    (h : ComesFrom j F G) (k : ComesFrom a G H) : ComesFrom (j ≫ a) F H := by
  obtain ⟨e,he⟩ := h
  obtain ⟨d,hd⟩ := k
  refine ⟨fun n _ t => ((e n t).trans (d n (t ≫ j))).trans
    (changeBase (Category.assoc t j a)),?_⟩
  intro n T t
  refine ⟨?_,?_,?_⟩
  · intro x y
    simp only [Equiv.trans_apply,(he n t).1,(hd n _).1,change_sum]
  · intro x
    simp only [Equiv.trans_apply,(he n t).2.1,(hd n _).2.1,change_down]
  · intro R b x
    have k₀ {w z : R ⟶ X} (y : Sections (G.cover n) w) (y' : Sections (G.cover n) z)
        (h : y.val = y'.val) : (d n w y).val = (d n z y').val := by
      have he : w = z := y.property.symm.trans
        ((congrArg (· ≫ (G.cover n).hom) h).trans y'.property)
      subst z
      rw [show y = y' from Subtype.ext h]
    exact (k₀ _ _ ((he n t).2.2 b x)).trans ((hd n (t ≫ j)).2.2 b _)

end Monodromy
end GraphTower
end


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

/-! # Compute the action of an explicit loop on the graph tower -/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.S_mo_230432
noncomputable section
namespace GraphTower

namespace Monodromy
open GraphTower.Path
variable {X : Scheme.{0}} {K L : Type} [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]
variable (B : Bridge X) {s : Base L ⟶ X} {t : Base K ⟶ X}

def level (n : ℕ) : Cover X :=
  ⟨(B.atlas n).object,B.finite n,(B.atlas n).etale⟩

def read (s : Base L ⟶ X) (n : ℕ) : Fib s (level B n) ≃ Level n :=
  Equiv.ofBijective _ (B.bij_value s (pt L) n)

lemma read_path (sp : t (pt K) ⤳ s (pt L)) (i : Bool) (hi : s (pt L) ∈ B.V i)
    (n : ℕ) (x : Fib s (level B n)) (c : Level n)
    (hc : read B s n x = B.changeLabel i (s (pt L)) c) :
    read B t n (path sp (level B n) x) = B.changeLabel i (t (pt K)) c := by
  obtain ⟨J,z,hx,hy⟩ := (together sp (level B n) x).exists
  let A := systems sp J
  let a := A.u (pt L)
  let b := A.v (pt K)
  have ha : A.b a = s (pt L) := by
    unfold a
    rw [← Scheme.Hom.comp_apply,A.hu]
  have hb : A.b b = t (pt K) := by
    unfold b
    rw [← Scheme.Hom.comp_apply,A.hv]
  have hv : B.value z a = B.changeLabel i (s (pt L)) c := by
    rw [← hx] at hc
    exact hc
  have hr : A.b a ∈ B.V i := by rw [ha]; exact hi
  obtain ⟨d,W,hw,hd⟩ := B.in_frame (((B.atlas n).sections A.b) z).2 hr
  have hd' : B.value z a = B.changeLabel i (s (pt L)) d := ha ▸ (hd a hw).2
  have he : d = c := (B.bij n i _).1 (hd'.symm.trans hv)
  rw [← hy]
  change B.value z b = _
  rw [← hb,← he]
  exact (hd b (A.sp.mem_open W.isOpen hw)).2

end Monodromy

namespace Monodromy
open GraphTower.Path
variable {X : Scheme.{0}} {K L M N : Type} [Field K] [Field L] [Field M] [Field N]
  [IsAlgClosed K] [IsAlgClosed L] [IsAlgClosed M] [IsAlgClosed N]
  {s : Base L ⟶ X} {a : Base M ⟶ X} {p : Base K ⟶ X} {q : Base N ⟶ X}

lemma cycle (B : Bridge X) (hs : s (pt L) ∈ B.V false) (ha : a (pt M) ∈ B.V true)
    (hn : a (pt M) ∉ B.twist) (hp : p (pt K) ∈ B.plain) (hq : q (pt N) ∈ B.twist)
    (hps : p (pt K) ⤳ s (pt L)) (hpa : p (pt K) ⤳ a (pt M))
    (hqa : q (pt N) ⤳ a (pt M)) (hqs : q (pt N) ⤳ s (pt L))
    (n : ℕ) (x : Fib s (level B n)) :
    read B s n ((loop hps hpa hqa hqs).val _ x) = 4 ^ B.exponent * read B s n x := by
  let Y := level B n
  let y := (path hpa Y).symm (path hps Y x)
  let z := (path hqs Y).symm (path hqa Y y)
  have eq₁ := read_path B hps false hs n x (read B s n x) (by simp [Bridge.changeLabel])
  have eq₂ := read_path B hpa true ha n y (read B a n y) (by simp [Bridge.changeLabel,hn])
  have eq₃ := read_path B hqa true ha n y (read B a n y) (by simp [Bridge.changeLabel,hn])
  have eq₄ := read_path B hqs false hs n z (read B s n z) (by simp [Bridge.changeLabel])
  have e : path hpa Y y = path hps Y x := Equiv.apply_symm_apply _ _
  have d : path hqs Y z = path hqa Y y := Equiv.apply_symm_apply _ _
  simp [Bridge.changeLabel,B.apart _ hp,hq] at eq₁ eq₂ eq₃ eq₄
  have hh : read B a n y = read B s n x :=
    eq₂.symm.trans ((congrArg (read B p n) e).trans eq₁)
  exact eq₄.symm.trans ((congrArg (read B q n) d).trans
    (eq₃.trans (congrArg (4 ^ B.exponent * ·) hh)))

end Monodromy

namespace Plane
open GraphTower.Path Polynomial
variable (k : Type) [Field k]

lemma spec_ker {B K : Type} [CommRing B] [Field K] (f : B →+* K) :
    (Spec.map (CommRingCat.ofHom f)) (pt K) =
      (⟨RingHom.ker f,RingHom.ker_isPrime _⟩ : PrimeSpectrum B) := by
  apply PrimeSpectrum.ext
  change Ideal.comap f (pt K : PrimeSpectrum K).asIdeal = RingHom.ker f
  exact congrArg (Ideal.comap f) (@Ideal.eq_bot_of_prime K _ _ (pt K : PrimeSpectrum K).isPrime)

def corner (a : k) : Base k ⟶ Base (Coord k) :=
  Spec.map (CommRingCat.ofHom ((evalRingHom a).comp (graph k 0 (Or.inl rfl))))

lemma corner_pt (a : k) : corner k a (pt k) = node k a := spec_ker _

abbrev Geo := AlgebraicClosure (RatFunc k)
def embed : Polynomial k →+* Geo k :=
  (algebraMap (RatFunc k) (Geo k)).comp (algebraMap (Polynomial k) (RatFunc k))

def branch (u : Polynomial k) (hu : u = 0 ∨ u = gap k) : Base (Geo k) ⟶ Base (Coord k) :=
  Spec.map (CommRingCat.ofHom ((embed k).comp (graph k u hu)))

lemma branch_pt {u : Polynomial k} (hu : u = 0 ∨ u = gap k) :
    branch k u hu (pt (Geo k)) = generic k u hu := by
  rw [branch,spec_ker]
  apply PrimeSpectrum.ext
  have hi : Function.Injective (embed k) :=
    (algebraMap (RatFunc k) (Geo k)).injective.comp (RatFunc.algebraMap_injective k)
  exact RingHom.ker_comp_of_injective _ hi

lemma edge {u : Polynomial k} {a : k} (hu : u = 0 ∨ u = gap k) (ha : a = 0 ∨ a = 1) :
    branch k u hu (pt (Geo k)) ⤳ corner k a (pt k) := by
  rw [branch_pt,corner_pt]
  exact (PrimeSpectrum.le_iff_specializes _ _).mp (generic_le k hu (node_ht k ha hu))

variable [IsAlgClosed k]

def circuit : Monodromy.Aut (corner k 1) :=
  Monodromy.loop (edge k (Or.inl rfl) (Or.inr rfl)) (edge k (Or.inl rfl) (Or.inl rfl))
    (edge k (Or.inr rfl) (Or.inl rfl)) (edge k (Or.inr rfl) (Or.inr rfl))

theorem action (m n : ℕ) (x : Monodromy.Fib (corner k 1) (Monodromy.level (bridge k m) n)) :
    Monodromy.read (bridge k m) (corner k 1) n ((circuit k).val _ x) =
    4 ^ m * Monodromy.read (bridge k m) (corner k 1) n x := by
  refine Monodromy.cycle (bridge k m) ?_ ?_ ?_ ?_ ?_
    (edge k (Or.inl rfl) (Or.inr rfl)) (edge k (Or.inl rfl) (Or.inl rfl))
    (edge k (Or.inr rfl) (Or.inl rfl)) (edge k (Or.inr rfl) (Or.inr rfl)) n x
  · rw [corner_pt]
    exact fun h => one_ne_zero ((node_along k 1 0).mp h)
  · rw [corner_pt]
    exact fun h => zero_ne_one ((node_along k 0 1).mp h)
  · rw [corner_pt]
    exact fun h => h (node_ht k (Or.inl rfl) (Or.inl rfl))
  · rw [branch_pt]
    exact (loop k m).hp
  · rw [branch_pt]
    exact (loop k m).hq

end Plane
end GraphTower
end

/-! # The character of a rank-one system and the obstruction from Frobenius -/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.S_mo_230432
noncomputable section
namespace GraphTower

namespace Monodromy
variable {X T : Scheme.{0}} {s : T ⟶ X}

structure Character (s : T ⟶ X) where
  atLevel : ∀ n, Aut s →* (Level n)ˣ
  down : ∀ n g, reduce n (atLevel (n+1) g) = (atLevel n g : Level n)
  cont : ∀ n, ∃ Y : Cover X, ∀ g h : Aut s,
    g.val Y = h.val Y → atLevel n g = atLevel n h

structure Basis (s : T ⟶ X) (F : Tower X) where
  finite : GraphTower.Path.Covers F
  natural : GraphTower.Path.Natural F
  b : ∀ n, Sections (F.cover n) s ≃ Level n
  add : ∀ n x y, b n (F.sum n s x y) = b n x + b n y
  down : ∀ n x, b n (F.down n s x) = reduce n (b (n+1) x)

variable {F : Tower X}
namespace Basis
variable (D : Basis s F)

def Y (n : ℕ) : Cover X := ⟨F.cover n,(D.finite n).1,(D.finite n).2⟩

def action (n : ℕ) (g : Aut s) : Equiv.Perm (Sections (F.cover n) s) := g.val (D.Y n)

def perm (n : ℕ) (g : Aut s) : Equiv.Perm (Level n) :=
  ((D.b n).symm.trans (D.action n g)).trans (D.b n)

lemma on_section (n : ℕ) (g : Aut s) (x : Sections (F.cover n) s) :
    D.perm n g (D.b n x) = D.b n (D.action n g x) := by
  simp only [perm,Equiv.trans_apply,Equiv.symm_apply_apply]

lemma preserves_add (n : ℕ) (g : Aut s) (x y : Level n) :
    D.perm n g (x+y) = D.perm n g x + D.perm n g y := by
  obtain ⟨x,rfl⟩ := (D.b n).surjective x
  obtain ⟨y,rfl⟩ := (D.b n).surjective y
  rw [← D.add,D.on_section,D.on_section,D.on_section,← D.add]
  exact congrArg (D.b n) (Monodromy.natural g (D.Y n) (D.Y n)
    (Comparison.add n D.natural) x y)

lemma preserves_down (n : ℕ) (g : Aut s) (x : Level (n+1)) :
    D.perm n g (reduce n x) = reduce n (D.perm (n+1) g x) := by
  obtain ⟨x,rfl⟩ := (D.b (n+1)).surjective x
  rw [← D.down,D.on_section,D.on_section,← D.down]
  exact congrArg (D.b n) (Monodromy.natural g (D.Y (n+1)) (D.Y n)
    (Comparison.forget n D.natural) x x)

lemma scalar (n : ℕ) (g : Aut s) (x : Level n) :
    D.perm n g x = D.perm n g 1 * x := by
  let a := AddMonoidHom.mk' (D.perm n g) (D.preserves_add n g)
  have h := map_nsmul a x.val 1
  rw [nsmul_eq_mul,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val,mul_comm] at h
  exact h

lemma invertible (n : ℕ) (g : Aut s) : IsUnit (D.perm n g 1) := by
  obtain ⟨x,hx⟩ := (D.perm n g).surjective 1
  exact isUnit_iff_exists_inv.mpr ⟨x,(D.scalar n g x).symm.trans hx⟩

def character : Character s where
  atLevel n := {
    toFun := fun g => (D.invertible n g).unit
    map_one' := Units.ext ((D.b n).apply_symm_apply 1)
    map_mul' := fun g h => Units.ext (by
      change D.perm n (g*h) 1 = D.perm n g 1 * D.perm n h 1
      rw [← D.scalar n g (D.perm n h 1)]
      simp only [perm,Equiv.trans_apply,Equiv.symm_apply_apply]
      rfl) }
  down n g := by
    change reduce n (D.perm (n+1) g 1) = D.perm n g 1
    rw [← D.preserves_down,map_one]
  cont n := by
    refine ⟨D.Y n,fun g h e => Units.ext ?_⟩
    change D.perm n g 1 = D.perm n h 1
    rw [perm,perm,action,action,e]

end Basis
end Monodromy

namespace Monodromy
variable {S X T : Scheme.{0}} {j : S ⟶ X} {s : T ⟶ S}
  {F : Tower S} {G : Tower X} {ℓ : ℕ}

theorem character_extension (D : Basis s F) (hG : LocalSystem ℓ G) (h : ComesFrom j F G) :
    ∃ c : Character (s ≫ j), ∀ n (g : Aut s),
      c.atLevel n (push j s g) = D.character.atLevel n g := by
  obtain ⟨e,he⟩ := h
  let b (n : ℕ) := (e n s).symm.trans (D.b n)
  have ha (n : ℕ) (x y : Sections (G.cover n) (s ≫ j)) :
      b n (G.sum n (s ≫ j) x y) = b n x + b n y := by
    obtain ⟨x,rfl⟩ := (e n s).surjective x
    obtain ⟨y,rfl⟩ := (e n s).surjective y
    simp only [b,← (he n s).1,Equiv.trans_apply,Equiv.symm_apply_apply,D.add]
  have hd (n : ℕ) (x : Sections (G.cover (n+1)) (s ≫ j)) :
      b n (G.down n (s ≫ j) x) = reduce n (b (n+1) x) := by
    obtain ⟨x,rfl⟩ := (e (n+1) s).surjective x
    simp only [b,← (he n s).2.1,Equiv.trans_apply,Equiv.symm_apply_apply,D.down]
  let E : Basis (s ≫ j) G := ⟨hG.1,hG.2.1,b,ha,hd⟩
  refine ⟨E.character,fun n g => Units.ext ?_⟩
  change E.perm n (push j s g) 1 = D.perm n g 1
  let x := (D.b n).symm 1
  have eq : E.action n (push j s g) (e n s x) = e n s (D.action n g x) :=
    intertwines (V := D.Y n) (W := E.Y n) (j := j)
      (fun t => e n t) (fun t a y => (he n t).2.2 a y) s g x
  change b n (E.action n (push j s g) (e n s x)) = D.b n (D.action n g x)
  rw [eq]
  exact congrArg (D.b n) ((e n s).symm_apply_apply _)

variable {k : Type} [Field k]
def graphBasis (B : Bridge X) (z : Base k ⟶ X) : Basis z B.tower where
  finite := B.localSystem.1
  natural := B.localSystem.2.1
  b n := read B z n
  add _ x y := B.value_sum x y (GraphTower.Path.pt k)
  down _ x := B.value_down x (GraphTower.Path.pt k)

end Monodromy

namespace Plane
variable (k : Type) [Field k] [IsAlgClosed k]

def system := (bridge k 1).tower
def basis : Monodromy.Basis (corner k 1) (system k) :=
  Monodromy.graphBasis (bridge k 1) (corner k 1)

lemma circuit_value (n : ℕ) :
    ((basis k).character.atLevel n (circuit k) : Level n) = 4 := by
  let x := (Monodromy.read (bridge k 1) (corner k 1) n).symm 1
  change Monodromy.read _ _ n ((circuit k).val (Monodromy.level (bridge k 1) n) x) = 4
  rw [action]
  unfold x
  rw [Equiv.apply_symm_apply,pow_one,mul_one]

theorem forced {U : Scheme.{0}} {i : Base (Coord k) ⟶ U} {G : Tower U}
    (hG : LocalSystem 3 G) (h : ComesFrom i (system k) G) :
    ∃ c : Monodromy.Character (corner k 1 ≫ i), ∀ n,
      (c.atLevel n (Monodromy.push i (corner k 1) (circuit k)) : Level n) = 4 := by
  obtain ⟨c,hc⟩ := Monodromy.character_extension (basis k) hG h
  exact ⟨c,fun n => by rw [hc,circuit_value]⟩

end Plane

namespace Monodromy
open Comparison GraphTower.Path
variable {S X Y T U W : Scheme.{0}} {s : T ⟶ S} {t : U ⟶ X} {u : W ⟶ Y}

/-- Equivariance of a path action on every morphism of covers over a given map. -/
def Related (g : Aut s) (h : Aut t) (i : S ⟶ X) (r : T ⟶ U) : Prop :=
  ∀ (A : Cover S) (B : Cover X) (f : A.V.left ⟶ B.V.left),
    f ≫ B.V.hom = A.V.hom ≫ i → ∀ (x : Fib s A) (y : Fib t B),
      x.val ≫ f = r ≫ y.val →
        (g.val A x).val ≫ f = r ≫ (h.val B y).val

lemma Related.trans {g : Aut s} {h : Aut t} {k : Aut u}
    {i : S ⟶ X} {j : X ⟶ Y} {r : T ⟶ U} {q : U ⟶ W}
    (e₀ : s ≫ i = r ≫ t) (e : t ≫ j = q ≫ u) (hg : Related g h i r) (hh : Related h k j q) :
    Related g k (i ≫ j) (r ≫ q) := by
  intro A C f hf x z he
  let B := change j C
  let D := cartesian j C
  let p := D.cart.lift f (A.V.hom ≫ i) (by erw [Category.assoc];exact hf)
  have a : p ≫ B.V.hom = A.V.hom ≫ i := D.cart.lift_snd _ _ _
  have b : p ≫ D.i = f := D.cart.lift_fst _ _ _
  let y : Fib t B := ⟨D.cart.lift (q ≫ z.val) t
    (by erw [Category.assoc,z.property,e]),D.cart.lift_snd _ _ _⟩
  have c : y.val ≫ D.i = q ≫ z.val := D.cart.lift_fst _ _ _
  have d : x.val ≫ p = r ≫ y.val := by
    apply D.cart.hom_ext
    · erw [Category.assoc,b,he,Category.assoc,Category.assoc,c];rfl
    · erw [Category.assoc,a,← Category.assoc,x.property,Category.assoc,y.property]
      exact e₀
  erw [← b,← Category.assoc,hg A B p a x y d,Category.assoc,hh B C D.i D.cart.w y z c,
    Category.assoc]

lemma Related.unique {g : Aut s} {h k : Aut t} {i : S ⟶ X} {r : T ⟶ U} [Epi r]
    (e : s ≫ i = r ≫ t) (hg : Related g h i r) (hk : Related g k i r) : h = k := by
  apply Subtype.ext
  funext B
  apply Equiv.ext
  intro y
  let D := cartesian i B
  let x : Fib s (change i B) := ⟨D.cart.lift (r ≫ y.val) s
    (by erw [Category.assoc,y.property,e]),D.cart.lift_snd _ _ _⟩
  have a : x.val ≫ D.i = r ≫ y.val := D.cart.lift_fst _ _ _
  exact Subtype.ext ((cancel_epi r).mp ((hg _ _ D.i D.cart.w x y a).symm.trans
    (hk _ _ D.i D.cart.w x y a)))

end Monodromy

namespace Monodromy
open Comparison GraphTower.Path
variable {S X T U : Scheme.{0}} {s : T ⟶ S} {t : U ⟶ X}

lemma natural_map {A B : Cover S} (f : A.V.left ⟶ B.V.left)
    (hf : f ≫ B.V.hom = A.V.hom) (g : Aut s) (x : Fib s A) (y : Fib s B)
    (he : x.val ≫ f = y.val) : (g.val A x).val ≫ f = (g.val B y).val := by
  let F : Binary A.V B.V := {
    op := fun _ a _ => ⟨a.val ≫ f,by rw [Category.assoc,hf,a.property]⟩
    nat := fun _ b a _ => Subtype.ext (Category.assoc b a.val f).symm }
  have a : F.op s x x = y := Subtype.ext he
  rw [← a,natural g _ _ F]

lemma push_related (i : S ⟶ X) (g : Aut s) : Related g (push i s g) i (𝟙 T) := by
  intro A B f hf x y he
  rw [Category.id_comp] at he ⊢
  let D := cartesian i B
  let p := D.cart.lift f A.V.hom hf
  have a : p ≫ (change i B).V.hom = A.V.hom := D.cart.lift_snd _ _ _
  have b : p ≫ D.i = f := D.cart.lift_fst _ _ _
  let z := (fiberMap i B s).symm y
  have hz : z.val ≫ D.i = y.val :=
    congrArg Subtype.val ((fiberMap i B s).apply_symm_apply _)
  have e : x.val ≫ p = z.val := by
    apply D.cart.hom_ext
    · erw [Category.assoc,b,he,hz]
    · erw [Category.assoc,a,x.property,z.property]
  erw [← b,← Category.assoc,natural_map p a g x z e]
  rfl

variable {p : T ⟶ X} (r : T ≅ U) (e : p = r.hom ≫ t)

def atPoint (A : Cover X) : Fib t A ≃ Fib p A where
  toFun x := pull r.hom e.symm x
  invFun y := pull r.inv (by rw [e,Iso.inv_hom_id_assoc]) y
  left_inv x := Subtype.ext (r.inv_hom_id_assoc _)
  right_inv y := Subtype.ext (r.hom_inv_id_assoc _)

lemma atPoint_op (A B : Cover X) (f : Binary A.V B.V) (x y : Fib t A) :
    atPoint r e B (f.op t x y) = f.op p (atPoint r e A x) (atPoint r e A y) :=
  op_pull f _ _ _ e.symm x y

def reindex (h : Aut p) : Aut t :=
  ⟨fun A => ((atPoint r e A).trans (h.val A)).trans (atPoint r e A).symm, by
    intro A B f x y
    simp only [Equiv.trans_apply,atPoint_op,natural h _ _ f]
    apply (atPoint r e B).injective
    rw [Equiv.apply_symm_apply,atPoint_op,Equiv.apply_symm_apply,Equiv.apply_symm_apply]⟩

lemma reindex_eq (h : Aut p) (A : Cover X) (x : Fib t A) :
    r.hom ≫ ((reindex r e h).val A x).val = (h.val A (atPoint r e A x)).val :=
  congrArg Subtype.val ((atPoint r e A).apply_symm_apply _)

end Monodromy

namespace Monodromy
variable {S X T U : Scheme.{0}} {s : T ⟶ S} {t : U ⟶ X}

def route (i : S ⟶ X) (r : T ≅ U) (e : s ≫ i = r.hom ≫ t) (g : Aut s) : Aut t :=
  reindex r e (push i s g)

lemma route_related (i : S ⟶ X) (r : T ≅ U) (e : s ≫ i = r.hom ≫ t) (g : Aut s) :
    Related g (route i r e g) i r.hom := by
  intro A B f hf x y he
  have hz : x.val ≫ f = 𝟙 _ ≫ (atPoint r e B y).val := by rw [he,Category.id_comp];rfl
  exact (push_related i g A B f hf x _ hz).trans
    ((Category.id_comp _).trans (reindex_eq r e _ _ _).symm)

variable {i : S ⟶ X} {a : S ⟶ S} {b : X ⟶ X} {r : T ≅ T}

lemma square (e : s ≫ a = r.hom ≫ s) (h : a ≫ i = i ≫ b) :
    (s ≫ i) ≫ b = r.hom ≫ s ≫ i := by
  rw [Category.assoc,← h,← Category.assoc,e,Category.assoc]

lemma natural_route (e : s ≫ a = r.hom ≫ s) (h : a ≫ i = i ≫ b) (g : Aut s) :
    route b r (square e h) (push i s g) = push i s (route a r e g) := by
  have h₀ : s ≫ i = 𝟙 _ ≫ s ≫ i := (Category.id_comp _).symm
  have x := Related.trans h₀ (square e h) (push_related i g)
    (route_related b r (square e h) (push i s g))
  have y := Related.trans e h₀ (route_related a r e g) (push_related i _)
  rw [Category.id_comp] at x
  rw [Category.comp_id,h] at y
  exact Related.unique ((Category.assoc _ _ _).symm.trans (square e h)) x y

lemma iterate_route (e : s ≫ a = r.hom ≫ s) (h : a ≫ i = i ≫ b) (g : Aut s) (m : ℕ) :
    (route b r (square e h))^[m] (push i s g) = push i s ((route a r e)^[m] g) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply',ih,natural_route e h,Function.iterate_succ_apply']

end Monodromy

namespace Bridge
open Monodromy GraphTower.Path
variable {X : Scheme.{0}} (B : Bridge X) (a : X ⟶ X)

/-- Stability of both charts and the part with nontrivial gluing under a map. -/
def Preserves : Prop :=
  (∀ i (x : X), x ∈ B.V i → a x ∈ B.V i) ∧ ∀ x, a x ∈ B.twist ↔ x ∈ B.twist

lemma read_over (n : ℕ) (ha : B.Preserves a) :
    ∃ f : (B.atlas n).space ⟶ (B.atlas n).space, f ≫ (B.atlas n).proj = (B.atlas n).proj ≫ a ∧
      ∀ z, (B.atlas n).read (f z) = (B.atlas n).read z := by
  let D := B.atlas n
  have h : D.Presented (D.proj ≫ a) D.read := by
    have hz := D.present_map (f := 𝟙 _) (Category.id_comp D.proj)
    intro x
    obtain ⟨⟨b,c⟩,V,hV,hc⟩ := hz x
    refine ⟨(b,c),V,hV,fun z h => ⟨ha.1 b _ (hc z h).1,?_⟩⟩
    have e : D.read z = B.changeLabel b (D.proj z) c := (hc z h).2
    change D.read z = B.changeLabel b (a (D.proj z)) c
    rw [e]
    unfold changeLabel
    split <;> split <;> first | rfl | grind [Preserves]
  let f := (D.sections _).symm ⟨_,h⟩
  refine ⟨f.val,f.property,fun z => ?_⟩
  exact congrFun (congrArg Subtype.val ((D.sections _).apply_symm_apply ⟨_,h⟩)) z

variable {a} {k : Type} [Field k] {s : Base k ⟶ X} {r : Base k ≅ Base k}
theorem fixed_action (ha : B.Preserves a) (e : s ≫ a = r.hom ≫ s)
    (g : Monodromy.Aut s) (n : ℕ) :
    (route a r e g).val (level B n) = g.val (level B n) := by
  obtain ⟨f,hf,hr⟩ := B.read_over a n ha
  let Y := level B n
  have h (x : Fib s Y) : x.val ≫ f = r.hom ≫ x.val := by
    apply (B.atlas n).ext_hom
    · erw [Category.assoc,hf,← Category.assoc,x.property,e,Category.assoc,x.property]
    · intro z
      erw [Scheme.Hom.comp_apply,hr,Scheme.Hom.comp_apply]
      rw [Subsingleton.elim (r.hom z) z];rfl
  apply Equiv.ext
  intro x
  have he := route_related a r e g Y Y f hf x x (h x)
  exact Subtype.ext ((cancel_epi r.hom).mp (he.symm.trans (h _)))

end Bridge

namespace Plane
open Monodromy
variable {k : Type} [Field k] [IsAlgClosed k] {S : Scheme.{0}}
  {a : Base (Coord k) ⟶ Base (Coord k)} {r : Base k ≅ Base k}

omit [IsAlgClosed k] in
lemma invariant (ha : (bridge k 1).Preserves a)
    (e : corner k 1 ≫ a = r.hom ≫ corner k 1) (g : Monodromy.Aut (corner k 1)) (n : ℕ) :
    (basis k).character.atLevel n (route a r e g) = (basis k).character.atLevel n g := by
  apply Units.ext
  change (basis k).perm n (route a r e g) 1 = (basis k).perm n g 1
  have he : (basis k).action n (route a r e g) = (basis k).action n g :=
    (bridge k 1).fixed_action ha e g n
  rw [Monodromy.Basis.perm,Monodromy.Basis.perm,he]

lemma fixed_circuit (ha : (bridge k 1).Preserves a)
    (e : corner k 1 ≫ a = r.hom ≫ corner k 1) (m n : ℕ) :
    ((basis k).character.atLevel n ((route a r e)^[m] (circuit k)) : Level n) = 4 := by
  induction m with
  | zero => exact circuit_value _ _
  | succ m ih => rw [Function.iterate_succ_apply',invariant ha,ih]

lemma forced_orbit {i : Base (Coord k) ⟶ S} {b : S ⟶ S} {G : Tower S}
    (ha : (bridge k 1).Preserves a) (e : corner k 1 ≫ a = r.hom ≫ corner k 1)
    (h : a ≫ i = i ≫ b) (hG : LocalSystem 3 G) (he : ComesFrom i (system k) G) :
    ∃ c : Character (corner k 1 ≫ i), ∀ (m n : ℕ),
      (c.atLevel n ((route b r (square e h))^[m] (push i (corner k 1) (circuit k))) :
        Level n) = 4 := by
  obtain ⟨c,hc⟩ := character_extension (basis k) hG he
  exact ⟨c,fun m n => by rw [iterate_route e h,hc,fixed_circuit ha]⟩

end Plane

namespace Monodromy
variable {X T : Scheme.{0}} {s : T ⟶ X}

/-- A polynomial annihilates the Frobenius action on the character, while
its value at 1 is nonzero. Use the positive and negative parts separately. -/
def Recurrence (φ : Aut s → Aut s) (c : Character s) : Prop :=
  ∃ (d : ℕ) (p q : Fin d → ℕ), (∑ i, p i) ≠ ∑ i, q i ∧
    ∀ (g : Aut s) (n : ℕ),
    (∏ i, c.atLevel n (φ^[i.val] g) ^ p i) = ∏ i, c.atLevel n (φ^[i.val] g) ^ q i

lemma distinguish (a b : ℕ) (e : ∀ n : ℕ, (4 : Level n)^a = 4^b) : a = b := by
  obtain ⟨n,h⟩ := pow_unbounded_of_one_lt (max (4^a) (4^b)) (by decide : 1 < (3 : ℕ))
  have h' := h.trans (pow_lt_pow_right₀ (by decide : 1 < (3 : ℕ)) (Nat.lt_succ_self n))
  have he : ((4^a : ℕ) : Level n) = ((4^b : ℕ) : Level n) := by
    simp only [Nat.cast_pow,Nat.cast_ofNat,e]
  have d := congrArg ZMod.val he
  rw [ZMod.val_natCast_of_lt ((le_max_left _ _).trans_lt h'),
    ZMod.val_natCast_of_lt ((le_max_right _ _).trans_lt h')] at d
  exact (pow_right_strictMono₀ (by decide : 1 < (4 : ℕ))).injective d

lemma no_fixed_four (φ : Aut s → Aut s) (c : Character s) (h : Recurrence φ c)
    (g : Aut s) (e : ∀ m n, (c.atLevel n (φ^[m] g) : Level n) = 4) : False := by
  obtain ⟨d,p,q,hpq,h⟩ := h
  apply hpq
  apply distinguish
  intro n
  have hd := congrArg (fun z : (Level n)ˣ => z.val) (h g n)
  simpa only [Units.coe_prod,Units.val_pow_eq_pow_val,e,Finset.prod_pow_eq_pow_sum] using hd

end Monodromy

namespace Plane
open Monodromy
variable {k : Type} [Field k] [IsAlgClosed k] {S : Scheme.{0}}

/-- The data used from a finite-field model and the weight bound.
The ambient endomorphism acts on characters. The curve map need
only preserve the explicit gluing data. -/
def WeightData (i : Base (Coord k) ⟶ S) : Prop :=
  ∃ (a : Base (Coord k) ⟶ Base (Coord k)) (b : S ⟶ S) (r : Base k ≅ Base k)
    (e : corner k 1 ≫ a = r.hom ≫ corner k 1) (h : a ≫ i = i ≫ b),
    (bridge k 1).Preserves a ∧ ∀ c, Recurrence (route b r (square e h)) c

theorem excludes {i : Base (Coord k) ⟶ S} (h : WeightData i)
    {G : Tower S} (hG : LocalSystem 3 G) (he : ComesFrom i (system k) G) : False := by
  obtain ⟨a,b,r,e,h,ha,hw⟩ := h
  obtain ⟨c,hc⟩ := forced_orbit ha e h hG he
  exact no_fixed_four _ c (hw c) _ hc

end Plane
end GraphTower
end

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

/-! # Conditional disproof of the statement of MO 230432 -/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.S_mo_230432
noncomputable section
namespace GraphTower

namespace Monodromy
open Comparison GraphTower.Path
variable {X S : Scheme.{0}} {G : Tower X} {ℓ : ℕ}

def changeTower (i : S ⟶ X) (hl : LocalSystem ℓ G) : Tower S :=
  let Y := fun n => (⟨G.cover n,(hl.1 n).1,(hl.1 n).2⟩ : Cover X)
  { cover := fun n => (change i (Y n)).V
    sum := fun n _ => (changeOp i (Y n) (Y n) (Comparison.add n hl.2.1)).op
    down := fun n _ t x => (changeOp i (Y (n+1)) (Y n)
      (Comparison.forget n hl.2.1)).op t x x }

lemma changeTower_spec (i : S ⟶ X) (hl : LocalSystem ℓ G) :
    LocalSystem ℓ (changeTower i hl) ∧ ComesFrom i (changeTower i hl) G := by
  let Y := fun n => (⟨G.cover n,(hl.1 n).1,(hl.1 n).2⟩ : Cover X)
  let V n := change i (Y n)
  have e : ComesFrom i (changeTower i hl) G := by
    refine ⟨fun n _ => fiberMap i (Y n),?_⟩
    intro n T t
    refine ⟨fun x y => (fiberMap i (Y n) t).apply_symm_apply _,
      fun x => (fiberMap i (Y n) t).apply_symm_apply _,?_⟩
    intro T' a x
    exact (cartesian i (Y n)).compare_pull _ _ _
  refine ⟨⟨fun n => ⟨(V n).fin,(V n).et⟩,?_,?_⟩,e⟩
  · intro n T T' t a
    exact ⟨(changeOp i (Y n) (Y n) (Comparison.add n hl.2.1)).nat t a,
      fun x => (changeOp i (Y (n+1)) (Y n) (Comparison.forget n hl.2.1)).nat t a x x⟩
  · intro K _ _ t
    obtain ⟨d,b,hb⟩ := hl.2.2 K (t ≫ i)
    obtain ⟨f,hf⟩ := e
    refine ⟨d,fun n => (f n t).trans (b n),fun n => ⟨?_,?_⟩⟩
    · intro x y
      simp only [Equiv.trans_apply,(hf n t).1,(hb n).1]
    · intro x j
      simp only [Equiv.trans_apply,(hf n t).2.1,(hb n).2]

end Monodromy

namespace Monodromy
variable {S U X : Scheme.{0}} {i : S ⟶ U} {j : U ⟶ X}
    {F : Tower S} {G : Tower U} {H : Tower X}

theorem cancel (he : ComesFrom (i ≫ j) F H) (hd : ComesFrom j G H) : ComesFrom i F G := by
  obtain ⟨e,he⟩ := he
  obtain ⟨d,hd⟩ := hd
  let b (n : ℕ) {T : Scheme.{0}} (t : T ⟶ S) :=
    ((e n t).trans (changeBase (Category.assoc t i j).symm)).trans (d n (t ≫ i)).symm
  have hb (n : ℕ) {T : Scheme.{0}} (t : T ⟶ S) (x : Sections (F.cover n) t) :
      d n (t ≫ i) (b n t x) = changeBase (Category.assoc t i j).symm (e n t x) :=
    (d n _).apply_symm_apply _
  have hv (n : ℕ) {T : Scheme.{0}} (t : T ⟶ S) (x : Sections (F.cover n) t) :
      (d n (t ≫ i) (b n t x)).val = (e n t x).val := congrArg Subtype.val (hb n t x)
  refine ⟨fun n _ t => b n t,?_⟩
  intro n T t
  refine ⟨?_,?_,?_⟩
  · intro x y
    apply (d n (t ≫ i)).injective
    rw [hb,(hd n _).1,hb,hb,(he n t).1,change_sum]
  · intro x
    apply (d n (t ≫ i)).injective
    rw [hb,(hd n _).2.1,hb,(he n t).2.1,change_down]
  · intro T' a x
    let z := GraphTower.Path.pull a (Category.assoc a t i).symm (b n t x)
    have hn {p q : T' ⟶ U} (y : Sections (G.cover n) p) (y' : Sections (G.cover n) q)
        (h : y.val = y'.val) : (d n p y).val = (d n q y').val := by
      have he : p = q := y.property.symm.trans
        ((congrArg (· ≫ (G.cover n).hom) h).trans y'.property)
      subst q
      rw [show y = y' from Subtype.ext h]
    suffices b n (a ≫ t) (restrict a x) = z from congrArg Subtype.val this
    apply (d n _).injective
    apply Subtype.ext
    rw [hv,(he n t).2.2,← hv,← (hd n (t ≫ i)).2.2]
    exact hn _ _ rfl

theorem compact_neighbourhood [CompactSpace S] (f : S ⟶ X) :
    ∃ (U : Scheme.{0}) (v : U ⟶ X) (a : S ⟶ U), CompactSpace U ∧ IsOpenImmersion v ∧ a ≫ v = f := by
  obtain ⟨W,hW,ho,hw,_⟩ := PrespectralSpace.exists_isCompact_and_isOpen_between
    (isCompact_range f.continuous) isOpen_univ (Set.subset_univ _)
  let V : X.Opens := ⟨W,ho⟩
  have hs : Set.range f ⊆ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    exact hw
  exact ⟨_,V.ι,IsOpenImmersion.lift _ _ hs,isCompact_iff_compactSpace.mp hW,
    inferInstance,IsOpenImmersion.lift_fac _ _ _⟩

end Monodromy

namespace Hull
variable {A : Type} [CommRing A] (I : Ideal A)
def closed_map : Base (A ⧸ I) ⟶ Base (H I) := Spec.map (CommRingCat.ofHom (reduction I))

lemma lift_system (ess : Comparison.Essential (closed_map I))
    (full : Comparison.Full (closed_map I)) (D : Tower (Base (A ⧸ I))) (h : LocalSystem 3 D) :
    ∃ F : Tower (Base (H I)), LocalSystem 3 F ∧ ComesFrom (closed_map I) D F :=
  Comparison.affine (reduction I) (onto _ (reduction_comp I))
    ((kernel (universal I) _ (reduction_comp I)).le.trans (jac I)) ess full h
end Hull

namespace Hull
variable {A : Type} [CommRing A] (I : Ideal A)

lemma under_main {k : Type} [Field k] [IsAlgClosed k]
    (f : k →+* A) (hf : f.FiniteType) (hc : 3 ≠ ringChar k)
    (ess : Comparison.Essential (closed_map I)) (full : Comparison.Full (closed_map I))
    (D : Tower (Base (A ⧸ I))) (hd : LocalSystem 3 D)
    (h : type_of% @OMA.S_mo_230432.main.{0}) :
    ∃ (U : Scheme.{0}) (p : U ⟶ Base A) (i : Base (A ⧸ I) ⟶ U),
      Etale p ∧ i ≫ p = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ∧
      ∃ G : Tower U, LocalSystem 3 G ∧ ComesFrom i D G := by
  obtain ⟨F,hF,he⟩ := lift_system I ess full D hd
  obtain ⟨U,p,a,hp,_,hcart,G,hG,hg⟩ := h k 3 (by decide) hc A f hf I (H I) (unit I)
    (universal I) (reduction I) (reduction_comp I) F hF
  exact ⟨U,p,closed_map I ≫ a,hp,hcart.w.trans (Category.id_comp _),G,hG,
    Monodromy.compose he hg⟩

end Hull

namespace Plane
open Comparison Monodromy

variable (k : Type) [Field k]

abbrev j := Hull.closed_map (ideal k)
def incl : Base (Coord k) ⟶ Base (Ring k) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (ideal k)))

def Weights : Prop :=
  ∀ (V : Scheme.{0}) (_ : CompactSpace V) (p : V ⟶ Base (Ring k)), Etale p →
  ∀ i : Base (Coord k) ⟶ V, i ≫ p = incl k → WeightData i

variable [IsAlgClosed k]

theorem excludes_all (hw : Weights k) (U : Scheme.{0}) (p : U ⟶ Base (Ring k))
    (hp : Etale p) (i : Base (Coord k) ⟶ U) (hi : i ≫ p = incl k)
    {G : Tower U} (hG : LocalSystem 3 G) (he : ComesFrom i (system k) G) : False := by
  obtain ⟨V,v,a,hV,hv,rfl⟩ := compact_neighbourhood i
  have h : WeightData a := hw V hV (v ≫ p) inferInstance a ((Category.assoc _ _ _).symm.trans hi)
  obtain ⟨hl,hd⟩ := changeTower_spec v hG
  exact excludes h hl (Monodromy.cancel he hd)

/-- Conditional refutation for any field satisfying the indicated hypotheses. -/
theorem refutation (hc : 3 ≠ ringChar k) (ess : Essential (j k)) (full : Full (j k))
    (hw : Weights k) : ¬ (type_of% @OMA.S_mo_230432.main.{0}) := by
  intro h
  obtain ⟨U,p,i,hp,hi,G,hG,hg⟩ := Hull.under_main (ideal k)
    (algebraMap k (Ring k)) (finite_type k) hc ess full (system k) (bridge k 1).localSystem h
  exact excludes_all k hw U p hp i hi hG hg

abbrev Ground := AlgebraicClosure (ZMod 2)

theorem conditional (ess : Essential (j Ground)) (full : Full (j Ground))
    (hw : Weights Ground) : ¬ (type_of% @OMA.S_mo_230432.main.{0}) :=
  refutation Ground (by rw [ringChar.eq _ 2];decide) ess full hw

end Plane
end GraphTower
end

/-! # Lifting idempotents and maps of finite étale covers over henselian pairs
Idempotent lifting follows Stacks 09XI. We then lift the graph and detect its
bijective projection using specializations and the clopen diagonal. -/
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

namespace ClopenLift

def Extends {X : Type} [TopologicalSpace X] (D : Set X) : Prop :=
  ∀ (C O : Set X), IsClosed C → IsOpen O → (∀ x ∈ D, x ∈ C ↔ x ∈ O) →
    ∃ W : Set X, IsClopen W ∧ ∀ x ∈ D, x ∈ W ↔ x ∈ O

lemma pull {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y)
    (hf : Continuous f) {C O : Set Y} (hc : IsClosed C) (ho : IsOpen O)
    (h : ∀ x ∈ Set.range f, x ∈ C ↔ x ∈ O) : IsClopen (f ⁻¹' O) := by
  have he : f ⁻¹' O = f ⁻¹' C := Set.ext fun x => (h (f x) ⟨x,rfl⟩).symm
  exact ⟨he.symm ▸ hc.preimage hf,ho.preimage hf⟩

lemma transfer {X Y : Scheme.{0}} (e : X ≅ Y) {D : Set Y} (h : Extends (e.hom ⁻¹' D)) :
    Extends D := by
  intro C O hc ho he
  obtain ⟨W,hw,hW⟩ := h _ _ (hc.preimage e.hom.continuous) (ho.preimage e.hom.continuous)
    (fun x hx => he (e.hom x) hx)
  refine ⟨e.inv ⁻¹' W,hw.preimage e.inv.continuous,fun y hy => ?_⟩
  have h₀ : e.hom (e.inv y) = y := by rw [← Scheme.Hom.comp_apply,e.inv_hom_id];rfl
  exact (hW _ (show e.hom (e.inv y) ∈ D by rwa [h₀])).trans (by
    change e.hom (e.inv y) ∈ O ↔ y ∈ O
    rw [h₀])

open PrimeSpectrum Split
variable {R B C : Type} [CommRing R] [CommRing B] [CommRing C] {I : Ideal R}

lemma quotient [Algebra R B] [Algebra.IsIntegral R B]
    (hh : HenselianRing R I) (hf : I.FG) :
    Extends (Set.range (comap (Ideal.Quotient.mk (extended I B)))) := by
  let g := Ideal.Quotient.mk (extended I B)
  intro C O hc ho h
  obtain ⟨x,hx,hO⟩ := exists_idempotent_basicOpen_eq_of_isClopen
    (pull (comap g) (continuous_comap g) hc ho h)
  obtain ⟨e,he,he'⟩ := lift_quotient hh hf x hx
  refine ⟨basicOpen e,isClopen_basicOpen_of_mul_add e (1-e)
    (by rw [mul_sub,mul_one,he.eq,sub_self]) (by abel),?_⟩
  rintro _ ⟨z,rfl⟩
  change g e ∉ z.asIdeal ↔ z ∈ comap g ⁻¹' O
  rw [hO,show g e = x from he']
  rfl

lemma algebra (r : R →+* C) (hs : Function.Surjective r) (hr : RingHom.ker r = I)
    (hh : HenselianRing R I) (hf : I.FG) (f : R →+* B) (h : f.Finite) :
    Extends (comap f ⁻¹' Set.range (comap r)) := by
  let _ := f.toAlgebra
  let _ : Module.Finite R B := RingHom.finite_algebraMap.mp h
  have eq : comap f ⁻¹' Set.range (comap r) =
      Set.range (comap (Ideal.Quotient.mk (extended I B))) := by
    rw [range_comap_of_surjective _ _ hs,hr,preimage_comap_zeroLocus,
      range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,Ideal.mk_ker]
    exact (zeroLocus_span _).symm
  rw [eq]
  exact quotient hh hf

end ClopenLift

namespace ClopenLift
variable {S X Y Z : Scheme.{0}}

def Along (j : S ⟶ X) : Prop :=
  ∀ {Y : Scheme.{0}} (f : Y ⟶ X), IsFinite f → Extends (f ⁻¹' Set.range j)

lemma affine {R C : Type} [CommRing R] [CommRing C] {I : Ideal R}
    (r : R →+* C) (hs : Function.Surjective r) (hr : RingHom.ker r = I)
    (hh : HenselianRing R I) (hf : I.FG) : Along (Spec.map (CommRingCat.ofHom r)) := by
  intro Y f h
  let _ : IsAffine Y := isAffine_of_isAffineHom f
  apply transfer Y.isoSpec.symm
  change Extends ((Y.isoSpec.inv ≫ f) ⁻¹' Set.range (Spec.map (CommRingCat.ofHom r)))
  have hm : IsFinite (Y.isoSpec.inv ≫ f) := inferInstance
  generalize Y.isoSpec.inv ≫ f = g at hm ⊢
  obtain ⟨φ,rfl⟩ := Spec.map_surjective g
  exact algebra r hs hr hh hf φ.hom ((IsFinite.SpecMap_iff φ).mp hm)

lemma adapt (k : Z ⟶ Y) [IsClosedImmersion k] (h : Extends (Set.range k))
    {W : Set Z} (hw : IsClopen W) : ∃ K : Set Y, IsClopen K ∧ k ⁻¹' K = W := by
  obtain ⟨C,hc,ec⟩ := k.isClosedEmbedding.isInducing.isClosed_iff.mp hw.1
  obtain ⟨O,ho,eo⟩ := k.isClosedEmbedding.isInducing.isOpen_iff.mp hw.2
  obtain ⟨K,hk,e⟩ := h C O hc ho (by
    rintro _ ⟨x,rfl⟩
    exact Set.ext_iff.mp (ec.trans eo.symm) x)
  exact ⟨K,hk,(Set.ext fun x => e (k x) ⟨x,rfl⟩).trans eo⟩

lemma over_range (j : S ⟶ X) (d : Y ⟶ X) :
    Set.range (pullback.snd j d) = d ⁻¹' Set.range j := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨pullback.fst j d x,show (pullback.fst j d ≫ j) x = (pullback.snd j d ≫ d) x by
      rw [pullback.condition]⟩
  · rintro ⟨s,hs⟩
    obtain ⟨x,_,hx⟩ := Scheme.Pullback.exists_preimage_pullback s y hs
    exact ⟨x,hx⟩

end ClopenLift

namespace ClopenLift
variable {S X Y Z T : Scheme.{0}}

lemma eq_locus (f : Y ⟶ X) [Etale f] [IsFinite f] (a b : T ⟶ Y) (h : a ≫ f = b ≫ f) :
    ∃ W : Set T, IsClopen W ∧ ∀ {D : Scheme.{0}} (t : D ⟶ T),
      Set.range t ⊆ W ↔ t ≫ a = t ≫ b := by
  have hc : IsClopen (Set.range (pullback.diagonal f)) :=
    ⟨(pullback.diagonal f).isClosedMap.isClosed_range, IsOpenImmersion.isOpen_range _⟩
  refine ⟨_,hc.preimage (pullback.lift a b h).continuous,?_⟩
  intro D t
  constructor
  · intro e
    have hx : Set.range (t ≫ pullback.lift a b h) ⊆ Set.range (pullback.diagonal f) := by
      rintro _ ⟨z,rfl⟩
      exact e ⟨z,rfl⟩
    obtain ⟨g,hg⟩ : ∃ g : D ⟶ Y, g ≫ pullback.diagonal f = t ≫ pullback.lift a b h :=
      ⟨_,IsOpenImmersion.lift_fac _ _ hx⟩
    have e₁ := congrArg (· ≫ pullback.fst f f) hg
    have e₂ := congrArg (· ≫ pullback.snd f f) hg
    simp only [Category.assoc,pullback.diagonal_fst,pullback.diagonal_snd,Category.comp_id,
      pullback.lift_fst,pullback.lift_snd] at e₁ e₂
    exact e₁.symm.trans e₂
  · intro e
    have H : (t ≫ a) ≫ pullback.diagonal f = t ≫ pullback.lift a b h := by
      apply pullback.hom_ext
      · erw [Category.assoc,pullback.diagonal_fst,Category.comp_id,Category.assoc,pullback.lift_fst]
      · erw [Category.assoc,pullback.diagonal_snd,Category.comp_id,Category.assoc,pullback.lift_snd,e]
    rintro _ ⟨z,rfl⟩
    exact ⟨(t ≫ a) z,show ((t ≫ a) ≫ pullback.diagonal f) z = _ by rw [H];rfl⟩

end ClopenLift

namespace ClopenLift
variable {S X Y Z T : Scheme.{0}} {j : S ⟶ X}

lemma detect (hm : Path.Meets j) (f : Y ⟶ X) [IsFinite f] (O : Set Y) (ho : IsOpen O)
    (h : ∀ y : Y, f y ∈ Set.range j → y ∈ O) (y : Y) : y ∈ O := by
  by_contra hn
  obtain ⟨L,hL,ha,s,hs⟩ := hm (f y)
  obtain ⟨z,hz,he⟩ := hs.mem_closed (f.isClosedMap Oᶜ ho.isClosed_compl)
    (Set.mem_image_of_mem f (show y ∈ Oᶜ from hn))
  exact hz (h z ⟨_,he.symm⟩)

/-- The graph above the closed subscheme lifts to a clopen subset of the product. -/
lemma graph [IsClosedImmersion j] (he : Along j)
    (f : Y ⟶ X) (g : Z ⟶ X) [IsFinite f] [IsFinite g] [Etale g]
    (q : pullback j f ⟶ Z) (hq : q ≫ g = pullback.fst j f ≫ j) :
    ∃ K : Set (pullback f g : Scheme), IsClopen K ∧
      ∀ {D : Scheme.{0}} (a : D ⟶ S) (z : D ⟶ pullback f g)
        (e : a ≫ j = (z ≫ pullback.fst f g) ≫ f),
        Set.range z ⊆ K ↔ z ≫ pullback.snd f g = pullback.lift a (z ≫ pullback.fst f g) e ≫ q := by
  let r := pullback.fst f g
  let b := pullback.snd f g
  let d := r ≫ f
  let k := pullback.snd j d
  let s := pullback.fst j d
  have H : s ≫ j = k ≫ d := pullback.condition
  let m := pullback.lift s (k ≫ r) (show s ≫ j = (k ≫ r) ≫ f from H.trans (Category.assoc _ _ _).symm)
  have eq : (k ≫ b) ≫ g = (m ≫ q) ≫ g := by
    rw [Category.assoc,Category.assoc,hq,← Category.assoc m]
    erw [pullback.lift_fst,H]
    exact congrArg (k ≫ ·) pullback.condition.symm
  obtain ⟨W,hw,hW⟩ := eq_locus g (k ≫ b) (m ≫ q) eq
  have hx : Extends (Set.range k) := by
    rw [show Set.range k = _ from over_range j d]
    exact he d inferInstance
  obtain ⟨K,hk,hK⟩ := adapt k hx hw
  refine ⟨K,hk,?_⟩
  intro D a z e
  let t := pullback.lift a z (show a ≫ j = z ≫ d from e.trans (Category.assoc _ _ _))
  have ht : t ≫ k = z := pullback.lift_snd _ _ _
  have ht' : t ≫ m = pullback.lift a (z ≫ r) e := by
    apply pullback.hom_ext
    · erw [Category.assoc,pullback.lift_fst,pullback.lift_fst,pullback.lift_fst]
    · erw [Category.assoc,pullback.lift_snd,← Category.assoc,ht,pullback.lift_snd]
  have ht'' : Set.range z ⊆ K ↔ Set.range t ⊆ W := by
    rw [← hK,← Set.image_subset_iff,← Set.range_comp]
    have hcomp : k ∘ t = z := by
      funext x
      exact congrArg (fun u : D ⟶ pullback f g => u x) ht
    rw [hcomp]
  rw [ht'',hW,← Category.assoc,ht,← Category.assoc,ht']

end ClopenLift

namespace ClopenLift
variable {S X Y Z T : Scheme.{0}} {j : S ⟶ X}

/-- A finite étale map with a unique section over the closed part after all base changes
is an isomorphism if every point specializes to the closed part. -/
lemma iso (hm : Path.Meets j) (f : Y ⟶ X) [IsFinite f]
    (v : T ⟶ Y) [IsFinite v] [Etale v]
    (l : pullback j f ⟶ T) (hl : l ≫ v = pullback.snd j f)
    (hu : ∀ {D : Scheme.{0}} (a : D ⟶ S) (u w : D ⟶ T),
      a ≫ j = (u ≫ v) ≫ f → u ≫ v = w ≫ v → u = w) : IsIso v := by
  have hv : Surjective v := by
    constructor
    apply detect hm f _ v.isOpenMap.isOpen_range
    intro y hy
    obtain ⟨x,rfl⟩ := (show y ∈ Set.range (pullback.snd j f) by rw [over_range];exact hy)
    exact ⟨l x,show (l ≫ v) x = _ by rw [hl]⟩
  let p := pullback.fst v v
  let q := pullback.snd v v
  let d := (p ≫ v) ≫ f
  obtain ⟨W,hw,hW⟩ := eq_locus v p q pullback.condition
  have H : ∀ x, x ∈ W := by
    apply detect hm d W hw.2
    intro x hx
    obtain ⟨s,hs⟩ := hx
    obtain ⟨z,_,hz⟩ := Scheme.Pullback.exists_preimage_pullback s x hs
    let t := (pullback j d : Scheme).fromSpecResidueField z
    let b := t ≫ pullback.snd j d
    have hb : b ≫ p = b ≫ q := by
      apply hu (t ≫ pullback.fst j d)
      · rw [Category.assoc,pullback.condition]
        simp only [b,d,Category.assoc]
      · rw [Category.assoc,Category.assoc]
        exact congrArg (b ≫ ·) pullback.condition
    apply (hW b).mpr hb
    refine ⟨Path.pt ((pullback j d : Scheme).residueField z),?_⟩
    unfold b t
    rw [Scheme.Hom.comp_apply,Scheme.fromSpecResidueField_apply,hz]
  have hm' : Mono v := by
    constructor
    intro D u w e
    have h := (hW (pullback.lift u w e)).mp (fun x _ => H x)
    erw [pullback.lift_fst,pullback.lift_snd] at h
    exact h
  exact Flat.isIso_of_surjective_of_mono v

end ClopenLift

namespace ClopenLift
variable {S X Y Z T : Scheme.{0}} {j : S ⟶ X}

theorem full [IsClosedImmersion j] (hm : Path.Meets j) (he : Along j) :
    Comparison.Full j := by
  intro Y Z f g hf _ hg eg q hq
  obtain ⟨K,hk,hK⟩ := graph he f g q hq
  let r := pullback.fst f g
  let b := pullback.snd f g
  let L : (pullback f g : Scheme).Opens := ⟨K,hk.2⟩
  let v := L.ι ≫ r
  have hL : IsClosedImmersion L.ι :=
    .of_isPreimmersion _ (by rw [L.range_ι];exact hk.1)
  let a := pullback.fst j f
  let y := pullback.snd j f
  have h : y ≫ f = q ≫ g := pullback.condition.symm.trans hq.symm
  let z := pullback.lift y q h
  have hz : z ≫ r = y := pullback.lift_fst _ _ _
  have hb : z ≫ b = q := pullback.lift_snd _ _ _
  have h₀ : a ≫ j = (z ≫ r) ≫ f := by rw [hz];exact pullback.condition
  have h₁ : pullback.lift a (z ≫ r) h₀ = 𝟙 _ := by
    apply pullback.hom_ext
    · erw [pullback.lift_fst,Category.id_comp]
    · erw [pullback.lift_snd,Category.id_comp,hz]
  have h₂ : Set.range z ⊆ Set.range L.ι := by
    rw [L.range_ι]
    exact (hK a z h₀).mpr (by rw [h₁,Category.id_comp];exact hb)
  let l := IsOpenImmersion.lift L.ι z h₂
  have hl : l ≫ L.ι = z := IsOpenImmersion.lift_fac _ _ _
  have hv : l ≫ v = y := by unfold v;rw [← Category.assoc,hl,hz]
  have hu {D : Scheme.{0}} (s : D ⟶ S) (u : D ⟶ L.toScheme) (e : s ≫ j = (u ≫ v) ≫ f) :
      (u ≫ L.ι) ≫ b = pullback.lift s (u ≫ v) e ≫ q := by
    have e' : s ≫ j = ((u ≫ L.ι) ≫ r) ≫ f := by rw [Category.assoc u];exact e
    have eq : pullback.lift s ((u ≫ L.ι) ≫ r) e' = pullback.lift s (u ≫ v) e := by
      apply pullback.hom_ext
      · erw [pullback.lift_fst]
      · erw [pullback.lift_snd]
    rw [← eq]
    apply (hK s (u ≫ L.ι) e').mp
    rintro _ ⟨x,rfl⟩
    exact (u x).property
  have hi : IsIso v := by
    apply iso hm f v l hv
    intro D s u w e ew
    apply (cancel_mono L.ι).mp
    apply pullback.hom_ext
    · rw [Category.assoc,Category.assoc]
      exact ew
    · have e' : s ≫ j = (w ≫ v) ≫ f := by rw [← ew];exact e
      have eq : pullback.lift s (u ≫ v) e = pullback.lift s (w ≫ v) e' := by
        apply pullback.hom_ext
        · erw [pullback.lift_fst,pullback.lift_fst]
        · erw [pullback.lift_snd,pullback.lift_snd,ew]
      exact (hu s u e).trans (by rw [eq];exact (hu s w e').symm)
  refine ⟨inv v ≫ L.ι ≫ b,?_,?_⟩
  · have heq : L.ι ≫ b ≫ g = v ≫ f := by
      rw [show b ≫ g = r ≫ f from pullback.condition.symm,← Category.assoc]
    rw [Category.assoc,Category.assoc L.ι,heq,IsIso.inv_hom_id_assoc]
  · change y ≫ inv v ≫ L.ι ≫ b = q
    rw [← hv,Category.assoc,IsIso.hom_inv_id_assoc,← Category.assoc,hl,hb]

end ClopenLift

namespace Hull
variable {A : Type} [CommRing A] (I : Ideal A)

theorem full (hf : I.FG) : Comparison.Full (closed_map I) := by
  have hs := onto _ (reduction_comp I)
  have hr := kernel (universal I) _ (reduction_comp I)
  have hc : IsClosedImmersion (Spec.map (CommRingCat.ofHom (reduction I))) :=
    IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (reduction I)) hs
  intro Y Z
  exact ClopenLift.full (Path.meets_of_jacobson hs (hr.le.trans (jac I)))
    (ClopenLift.affine _ hs hr (henselian I) (hf.map _))

end Hull

namespace Plane
open Comparison

theorem full (k : Type) [Field k] : Full (j k) :=
  Hull.full _ (Submodule.fg_span_singleton _)

theorem two_inputs (ess : Essential (j Ground)) (hw : Weights Ground) :
    ¬ (type_of% @OMA.S_mo_230432.main.{0}) :=
  conditional ess (full _) hw

end Plane
end GraphTower
end

/-! # Embedding finite étale covers in characteristic two
A set of module generators v also has its squares spanning. Write v² = Av and v = B v².
For arbitrary coefficient lifts use the equations x² = Ax+y, y² = x−B(Ax+y).
The right side is invertible linear, so square-zero lifting is explicit.
Squarefree monomials span the quotient. Specializing to (v,0) gives a closed immersion. -/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.S_mo_230432
noncomputable section
namespace GraphTower

namespace Squaring
open scoped TensorProduct
variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]

lemma map_two (f : A →+* B) (h : (2:A) = 0) : (2:B) = 0 := by
  simpa only [← one_add_one_eq_two,map_add,map_one,map_zero] using congrArg f h

lemma square_add (h : (2:B) = 0) (x y : B) : (x+y)^2 = x^2+y^2 := by
  rw [add_sq,h,zero_mul,zero_mul,add_zero]

lemma square_sub (h : (2:B) = 0) (x y : B) : (x-y)^2 = x^2+y^2 := by
  rw [sub_sq,h,zero_mul,zero_mul,sub_zero]

lemma onto [Algebra A B] [Module.Finite A B] [Algebra.FormallyUnramified A B]
    (h : (2:B) = 0) (hs : ∀ b : B, ∃ a : A, algebraMap A B a = b^2) :
    Function.Surjective (algebraMap A B) := by
  apply Algebra.isEpi_iff_surjective_algebraMap_of_finite.mp
  apply (Algebra.isEpi_iff_forall_one_tmul_eq A B).mpr
  have h₂ := map_two (algebraMap B (B ⊗[A] B)) h
  have hz (z : B ⊗[A] B) (hz : z ∈ KaehlerDifferential.ideal A B) : z^2 = 0 := by
    rw [← KaehlerDifferential.span_range_eq_ideal] at hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨y,rfl⟩ := hz
      obtain ⟨a,ha⟩ := hs y
      rw [square_sub h₂,pow_two,pow_two,Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul,one_mul,← pow_two,← ha,Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul,← two_mul,h₂,zero_mul]
    | zero => simp
    | add x y _ _ hx hy => rw [square_add h₂,hx,hy,add_zero]
    | smul a x _ hx => rw [smul_eq_mul,mul_pow,hx,mul_zero]
  obtain ⟨e, he, hsp⟩ : ∃ e, IsIdempotentElem e ∧
      KaehlerDifferential.ideal A B = (B ⊗[A] B) ∙ e :=
    (Ideal.isIdempotentElem_iff_of_fg _ (KaehlerDifferential.ideal_fg A B)).mp <|
      (Ideal.cotangent_subsingleton_iff _).mp <|
        inferInstanceAs (Subsingleton (KaehlerDifferential A B))
  have he' : e = 0 := by
    have h' := hz e (by rw [hsp];exact Submodule.mem_span_singleton_self _)
    rwa [pow_two,he.eq] at h'
  intro y
  have H := KaehlerDifferential.one_smul_sub_smul_one_mem_ideal A y
  rw [hsp,he',Submodule.mem_span_singleton] at H
  obtain ⟨z,hz⟩ := H
  rw [smul_zero,eq_comm,sub_eq_zero] at hz
  exact hz

end Squaring

namespace Squaring
variable {R B n : Type} [CommRing R] [CommRing B] [Algebra R B]

def squares (R B : Type) [CommRing R] [CommRing B] [Algebra R B] : Subalgebra R B where
  carrier := Submodule.span R (Set.range fun b : B => b^2)
  mul_mem' := by
    intro a b ha hb
    exact Submodule.span_induction₂
      (p := fun x y _ _ => x*y ∈ Submodule.span R (Set.range fun b : B => b^2))
      (by rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩;exact Submodule.subset_span ⟨x*y,mul_pow x y 2⟩)
      (by intros;rw [zero_mul];exact zero_mem _)
      (by intros;rw [mul_zero];exact zero_mem _)
      (by intros;rw [add_mul];apply add_mem <;> assumption)
      (by intros;rw [mul_add];apply add_mem <;> assumption)
      (by intro r x y _ _ h;rw [smul_mul_assoc];exact Submodule.smul_mem _ r h)
      (by intro r x y _ _ h;rw [mul_smul_comm];exact Submodule.smul_mem _ r h) ha hb
  one_mem' := Submodule.subset_span ⟨1,one_pow _⟩
  add_mem' := by intros;apply add_mem <;> assumption
  zero_mem' := zero_mem _
  algebraMap_mem' := by
    intro r
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨1,one_pow _⟩)

lemma span_sq [Module.Finite R B] [Algebra.FormallyUnramified R B]
    (h : (2:B) = 0) (v : n → B) (hv : Submodule.span R (Set.range v) = ⊤) :
    Submodule.span R (Set.range fun i => (v i)^2) = ⊤ := by
  let A := squares R B
  let _ : Module.Finite A B := Module.Finite.of_restrictScalars_finite R A B
  let _ : Algebra.FormallyUnramified A B := Algebra.FormallyUnramified.of_restrictScalars R A B
  have hs : Function.Surjective (algebraMap A B) :=
    onto h (fun b => ⟨⟨b^2,Submodule.subset_span ⟨b,rfl⟩⟩,rfl⟩)
  apply top_unique
  intro x _
  obtain ⟨a,rfl⟩ := hs x
  have ha : algebraMap A B a ∈ Submodule.span R (Set.range fun b : B => b^2) := a.property
  refine Submodule.span_le.mpr ?_ ha
  rintro _ ⟨b,rfl⟩
  have hb : b ∈ Submodule.span R (Set.range v) := by rw [hv];trivial
  induction hb using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact Submodule.subset_span ⟨i,rfl⟩
  | zero => simp
  | add x y _ _ hx hy => dsimp only;rw [square_add h];exact add_mem hx hy
  | smul r x _ hx => dsimp only;rw [smul_pow];exact Submodule.smul_mem _ _ hx

end Squaring

namespace Squaring
variable {R B n : Type} [CommRing R] [CommRing B] [Algebra R B]

lemma fg_square [Finite n] (x : n → B)
    (hs : ∀ i, x i ^ 2 ∈ Submodule.span R (Set.range x))
    (hg : Algebra.adjoin R (Set.range x) = ⊤) : Module.Finite R B := by
  classical
  let m (s : Finset n) := ∏ i ∈ s, x i
  let E := Submodule.span R (Set.range m)
  have hm (s : Finset n) : m s ∈ E := Submodule.subset_span ⟨s,rfl⟩
  have h (s : Finset n) (i : n) : x i * m s ∈ E := by
    induction s using Finset.strongInductionOn generalizing i with
    | _ s ih =>
      by_cases hi : i ∈ s
      · rw [show m s = x i * m (s.erase i) from (Finset.mul_prod_erase _ _ hi).symm,
          ← mul_assoc,← pow_two]
        have hl (y : B) (hy : y ∈ Submodule.span R (Set.range x)) : y * m (s.erase i) ∈ E := by
          induction hy using Submodule.span_induction with
          | mem y hy =>
            obtain ⟨j,rfl⟩ := hy
            exact ih _ (Finset.erase_ssubset hi) j
          | zero => rw [zero_mul];exact E.zero_mem
          | add y z _ _ hy hz => rw [add_mul];exact E.add_mem hy hz
          | smul a y _ hy => rw [smul_mul_assoc];exact E.smul_mem a hy
        exact hl _ (hs i)
      · have hi' := hm (insert i s)
        unfold m at *
        rwa [Finset.prod_insert hi] at hi'
  have he (z : B) (hz : z ∈ Algebra.adjoin R (Set.range x)) :
      ∀ y : B, y ∈ E → z*y ∈ E := by
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      obtain ⟨i,rfl⟩ := hz
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy => obtain ⟨s,rfl⟩ := hy;exact h s i
      | zero => rw [mul_zero];exact E.zero_mem
      | add y z _ _ hy hz => rw [mul_add];exact E.add_mem hy hz
      | smul a y _ hy => rw [mul_smul_comm];exact E.smul_mem a hy
    | algebraMap r => intro y hy;rw [← Algebra.smul_def];exact E.smul_mem _ hy
    | add z w _ _ hz hw => intro y hy;rw [add_mul];exact E.add_mem (hz y hy) (hw y hy)
    | mul z w _ _ hz hw => intro y hy;rw [mul_assoc];exact hz _ (hw y hy)
  have eq : E = ⊤ := by
    apply top_unique
    intro z _
    simpa only [mul_one] using he z (by rw [hg];trivial) 1 (by simpa [m] using hm ∅)
  exact ⟨eq ▸ (show E.FG from Submodule.fg_span (Set.finite_range _))⟩

end Squaring

namespace Squaring
variable {R B C n : Type} [CommRing R] [CommRing B] [CommRing C]
  [Algebra R B] [Algebra R C] [Fintype n]

def dot (a : n → n → R) (x : n → B) (i : n) : B := ∑ j, a i j • x j

def shear (a : n → n → R) (x : n ⊕ n → B) : n → B :=
  fun i => dot a (x ∘ Sum.inl) i + x (.inr i)

def forward (a b : n → n → R) (x : n ⊕ n → B) : n ⊕ n → B :=
  Sum.elim (shear a x) (fun i => x (.inl i) - dot b (shear a x) i)

def back (a b : n → n → R) (x : n ⊕ n → B) : n ⊕ n → B :=
  Sum.elim (shear b x) (fun i => x (.inl i) - dot a (shear b x) i)

lemma cancel (a b : n → n → R) (x : n ⊕ n → B) :
    back a b (forward a b x) = x := by
  have e : shear b (forward a b x) = x ∘ Sum.inl := by
    funext i
    change dot b (shear a x) i + (x (.inl i) - dot b (shear a x) i) = _
    rw [add_sub_cancel]
    rfl
  unfold back
  rw [e]
  funext i
  cases i with
  | inl i => rfl
  | inr i =>
    change (dot a (x ∘ Sum.inl) i + x (.inr i)) - dot a (x ∘ Sum.inl) i = _
    rw [add_sub_cancel_left]

lemma dot_map (a : n → n → R) (x : n → B) (f : B →ₐ[R] C) (i : n) :
    f (dot a x i) = dot a (f ∘ x) i := by
  simp only [dot,map_sum,map_smul,Function.comp_apply]

lemma natural (a b : n → n → R) (x : n ⊕ n → B) (f : B →ₐ[R] C) :
    f ∘ forward a b x = forward a b (f ∘ x) := by
  have h : f ∘ shear a x = shear a (f ∘ x) := by
    funext i
    simp only [shear,Function.comp_apply,map_add,dot_map,Function.comp_assoc]
  funext i
  cases i with
  | inl i => exact congrFun h i
  | inr i =>
    change f (x _ - _) = _ - _
    rw [map_sub,dot_map,h]
    rfl

lemma lin_mem (a : n → n → R) (x : n → B) {M : Submodule R B} (h : ∀ i, x i ∈ M) (i : n) :
    dot a x i ∈ M := M.sum_mem fun j _ => M.smul_mem _ (h j)

lemma forward_mem (a b : n → n → R) (x : n ⊕ n → B) (i : n ⊕ n) :
    forward a b x i ∈ Submodule.span R (Set.range x) := by
  let M := Submodule.span R (Set.range x)
  have hm (j) : x j ∈ M := Submodule.subset_span ⟨j,rfl⟩
  have h (j) : shear a x j ∈ M :=
    M.add_mem (lin_mem a (x ∘ Sum.inl) (fun t => hm _) j) (hm _)
  cases i with
  | inl i => exact h i
  | inr i => exact M.sub_mem (hm _) (lin_mem b _ h i)

end Squaring

namespace Squaring
open MvPolynomial
variable {R B n : Type} [CommRing R] [CommRing B] [Algebra R B] [Fintype n]
    (a b : n → n → R)

def rel (i : n ⊕ n) : MvPolynomial (n ⊕ n) R := X i ^ 2 - forward a b X i
def equations := Ideal.span (Set.range (rel a b))
abbrev Sol := MvPolynomial (n ⊕ n) R ⧸ equations a b

def point (i : n ⊕ n) : Sol a b := Ideal.Quotient.mkₐ R (equations a b) (X i)

lemma equation (i) : (point a b i)^2 = forward a b (point a b) i := by
  let q := Ideal.Quotient.mkₐ R (equations a b)
  have he : q (rel a b i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,rfl⟩)
  have h := congrFun (natural a b X q) i
  rw [rel,map_sub,map_pow,sub_eq_zero] at he
  exact he.trans h

lemma image (f : Sol a b →ₐ[R] B) (i) :
    f (point a b i)^2 = forward a b (f ∘ point a b) i := by
  rw [← map_pow,equation]
  exact congrFun (natural _ _ _ _) i

lemma determined {f g : Sol a b →ₐ[R] B} (h : ∀ i, f (point a b i) = g (point a b i)) :
    f = g :=
  Ideal.Quotient.algHom_ext R (MvPolynomial.algHom_ext h)

lemma represent (x : n ⊕ n → B) (h : ∀ i, x i ^ 2 = forward a b x i) :
    ∃ f : Sol a b →ₐ[R] B, ∀ i, f (point a b i) = x i := by
  let g : MvPolynomial (n ⊕ n) R →ₐ[R] B := aeval x
  have e : g ∘ X = x := funext (aeval_X x)
  have he : equations a b ≤ RingHom.ker g.toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change g (rel a b i) = 0
    rw [rel,map_sub,map_pow,sub_eq_zero]
    have H := natural a b X g
    rw [e] at H
    exact ((congrArg (· ^ 2) (congrFun e i)).trans (h i)).trans (congrFun H i).symm
  refine ⟨Ideal.Quotient.liftₐ _ g (fun _ hz => he hz),?_⟩
  intro i
  exact congrFun e i

lemma finite : Module.Finite R (Sol a b) := by
  apply fg_square (point a b)
  · intro i
    rw [equation];exact forward_mem _ _ _ _
  · let q := Ideal.Quotient.mkₐ R (equations a b)
    change Algebra.adjoin R (Set.range (q ∘ X)) = ⊤
    rw [Set.range_comp,← AlgHom.map_adjoin,adjoin_range_X]
    apply top_unique
    intro z _
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective R (equations a b) z
    exact ⟨p,trivial,rfl⟩

end Squaring

namespace Squaring
variable {R B n : Type} [CommRing R] [CommRing B] [Algebra R B] [Fintype n]
    (a b : n → n → R)

lemma unique_square (h : (2:B) = 0) {I : Ideal B} (hi : I^2 = ⊥)
    {x y : B} (hxy : Ideal.Quotient.mk I x = Ideal.Quotient.mk I y) :
    x^2 = y^2 := by
  have hz := Ideal.pow_mem_pow (Ideal.Quotient.eq.mp hxy) 2
  rw [hi,Ideal.mem_bot,square_sub h] at hz
  exact add_right_cancel (hz.trans (by rw [← two_mul,h,zero_mul] : (0:B) = y^2+y^2))

lemma cancel' (x : n ⊕ n → B) : forward a b (forward b a x) = x := cancel b a x

lemma etale (h : (2:R) = 0) : Algebra.Etale R (Sol a b) := by
  refine ⟨Algebra.FormallyEtale.iff_comp_bijective.mpr ?_,
    Algebra.FinitePresentation.quotient (Submodule.fg_span (Set.finite_range _))⟩
  intro B _ _ I hi
  let q := Ideal.Quotient.mkₐ R I
  have h₂ := map_two (algebraMap R B) h
  constructor
  · intro f g he
    have eq : forward a b (f ∘ point a b) = forward a b (g ∘ point a b) := by
      funext i
      rw [← image,← image]
      exact unique_square h₂ hi (AlgHom.congr_fun he (point a b i))
    have e := congrArg (forward b a) eq
    rw [cancel',cancel'] at e
    exact determined a b (fun i => congrFun e i)
  · intro f
    choose z hz using fun i => Ideal.Quotient.mkₐ_surjective R I (f (point a b i))
    let y := fun i => z i ^ 2
    let x := forward b a y
    have hq : q ∘ y = forward a b (f ∘ point a b) := by
      funext i
      change q (z i ^ 2) = _
      rw [map_pow,show q (z i) = _ from hz i,image]
    have hx : q ∘ x = f ∘ point a b := by
      unfold x
      rw [natural,hq,cancel']
    have he (i) : x i ^ 2 = forward a b x i := by
      have h' : q (x i) = q (z i) := (congrFun hx i).trans (hz i).symm
      rw [unique_square h₂ hi h']
      unfold x
      rw [cancel']
    obtain ⟨g,hg⟩ := represent a b x he
    refine ⟨g,determined a b ?_⟩
    intro i
    change q (g (point a b i)) = _
    rw [hg]
    exact congrFun hx i

end Squaring

namespace Squaring
variable {R A B n : Type} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B] [Fintype n]

lemma coefficients (hr : Function.Surjective (algebraMap R A))
    (v : n → B) (hv : Submodule.span A (Set.range v) = ⊤) (w : n → B) :
    ∃ a : n → n → R, dot a v = w := by
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun A).mp
    (show w i ∈ Submodule.span A (Set.range v) by rw [hv];trivial)
  choose a ha using fun i j => hr (c i j)
  refine ⟨a,?_⟩
  funext i
  rw [← hc i]
  exact Finset.sum_congr rfl fun j _ => by rw [← ha i j,algebraMap_smul]

theorem envelope [Module.Finite A B] [Algebra.FormallyUnramified A B]
    (hr : Function.Surjective (algebraMap R A)) (h : (2:R) = 0) :
    ∃ (D : Type) (_ : CommRing D) (_ : Algebra R D) (g : D →ₐ[R] B),
      Algebra.Etale R D ∧ Module.Finite R D ∧ Function.Surjective g := by
  obtain ⟨m,v,hv⟩ := Module.Finite.exists_fin (R := A) (M := B)
  let w := fun i => v i ^ 2
  have hw := span_sq (map_two (algebraMap R B) h) v hv
  obtain ⟨a,ha⟩ := coefficients hr v hv w
  obtain ⟨b,hb⟩ := coefficients hr w hw v
  let x : Fin m ⊕ Fin m → B := Sum.elim v (fun _ => 0)
  have hx : shear a x = w := by
    funext i
    change dot a v i + 0 = w i
    rw [ha,add_zero]
  have he (i) : x i ^ 2 = forward a b x i := by
    unfold forward
    rw [hx]
    cases i with
    | inl i => rfl
    | inr i => change (0:B) ^ 2 = v i - dot b w i;rw [hb,sub_self,zero_pow (by decide)]
  obtain ⟨f,hf⟩ := represent a b x he
  refine ⟨Sol a b,inferInstance,inferInstance,f,etale a b h,finite a b,?_⟩
  intro z
  have hz : z ∈ Submodule.span A (Set.range v) := by rw [hv];trivial
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i,rfl⟩ := hz
    exact ⟨_,hf (.inl i)⟩
  | zero => exact ⟨0,map_zero _⟩
  | add z t _ _ hz ht =>
    obtain ⟨u,rfl⟩ := hz
    obtain ⟨r,rfl⟩ := ht
    exact ⟨_,map_add f u r⟩
  | smul c z _ hz =>
    obtain ⟨d,rfl⟩ := hr c
    obtain ⟨u,rfl⟩ := hz
    rw [algebraMap_smul]
    exact ⟨_,map_smul f d u⟩

end Squaring

namespace Squaring
variable {R A : Type} [CommRing R] [CommRing A]

theorem embeds (r : R →+* A) (hr : Function.Surjective r) (h : (2:R) = 0)
    {Y : Scheme.{0}} (f : Y ⟶ Base A) [Etale f] [IsFinite f] :
    ∃ (Z : Scheme.{0}) (g : Z ⟶ Base R) (u : Y ⟶ Z),
      Etale g ∧ IsFinite g ∧ IsClosedImmersion u ∧
      u ≫ g = f ≫ Spec.map (CommRingCat.ofHom r) := by
  let _ : IsAffine Y := isAffine_of_isAffineHom f
  suffices H : ∀ {B : CommRingCat.{0}} (w : Spec B ⟶ Base A), Etale w → IsFinite w →
      ∃ (Z : Scheme.{0}) (g : Z ⟶ Base R) (u : Spec B ⟶ Z),
        Etale g ∧ IsFinite g ∧ IsClosedImmersion u ∧
        u ≫ g = w ≫ Spec.map (CommRingCat.ofHom r) by
    obtain ⟨Z,g,u,hg,hg',hu,he⟩ := H (Y.isoSpec.inv ≫ f) inferInstance inferInstance
    exact ⟨Z,g,Y.isoSpec.hom ≫ u,hg,hg',inferInstance,by
      rw [Category.assoc,he,← Category.assoc,← Category.assoc,Y.isoSpec.hom_inv_id,Category.id_comp]⟩
  intro B w hw hw'
  obtain ⟨φ,rfl⟩ := Spec.map_surjective w
  let _ : Algebra R A := r.toAlgebra
  let _ : Algebra A B := φ.hom.toAlgebra
  let _ : Algebra R B := (φ.hom.comp r).toAlgebra
  let _ : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Algebra.Etale A B := RingHom.etale_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Etale)).mp hw)
  let _ : Module.Finite A B := RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff φ).mp hw')
  obtain ⟨D,hD,aD,g,hg,hg',hs⟩ := envelope (B := B) (R := R) (A := A) hr h
  refine ⟨Base D,Spec.map (CommRingCat.ofHom (algebraMap R D)),
    Spec.map (CommRingCat.ofHom g.toRingHom),?_,?_,IsClosedImmersion.spec_of_surjective _ hs,?_⟩
  · exact (HasRingHomProperty.Spec_iff (P := @Etale)).mpr (RingHom.etale_algebraMap.mpr hg)
  · exact (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr hg')
  · rw [← Spec.map_comp,← Spec.map_comp,← CommRingCat.ofHom_comp]
    erw [g.comp_algebraMap]
    try rfl

end Squaring
end GraphTower
end

/-! # Essential surjectivity and the reduction to the weight input -/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.S_mo_230432
noncomputable section
namespace GraphTower

namespace ClopenLift
variable {S X Y Z : Scheme.{0}} {j : S ⟶ X}

/-- Cut out the required component once the special fibre embeds in a finite étale scheme. -/
lemma extract [IsClosedImmersion j] (he : Along j)
    (f : Y ⟶ S) [Etale f] (g : Z ⟶ X) [Etale g] [IsFinite g]
    (u : Y ⟶ Z) [IsClosedImmersion u] (e : u ≫ g = f ≫ j) :
    ∃ (W : Over X) (i : Y ⟶ W.left), IsFinite W.hom ∧ Etale W.hom ∧
      IsPullback i f W.hom j := by
  let k := pullback.snd j g
  let s := pullback.fst j g
  let m := pullback.lift f u e.symm
  have hmk : m ≫ k = u := pullback.lift_snd _ _ _
  have hms : m ≫ s = f := pullback.lift_fst _ _ _
  have hmc : IsClosedImmersion m := by
    have hm : IsClosedImmersion (m ≫ k) := by rw [hmk];infer_instance
    exact .of_comp m k
  have hme : Etale m := by
    have hm : Etale (m ≫ s) := by rw [hms];infer_instance
    exact .of_comp m s
  have hmo := IsOpenImmersion.of_flat_of_mono m
  have hw : IsClopen (Set.range m) :=
    ⟨m.isClosedMap.isClosed_range,IsOpenImmersion.isOpen_range _⟩
  have hx : Extends (Set.range k) := by
    rw [show Set.range k = _ from over_range j g]
    exact he g inferInstance
  obtain ⟨K,hk,hK⟩ := adapt k hx hw
  let L : Z.Opens := ⟨K,hk.2⟩
  have hL : IsClosedImmersion L.ι := .of_isPreimmersion _ (by rw [L.range_ι];exact hk.1)
  have hu : Set.range u ⊆ Set.range L.ι := by
    rw [L.range_ι,← hmk]
    rintro _ ⟨x,rfl⟩
    exact (show m x ∈ k ⁻¹' K by rw [hK];exact ⟨x,rfl⟩)
  let i := IsOpenImmersion.lift L.ι u hu
  have hi : i ≫ L.ι = u := IsOpenImmersion.lift_fac _ _ _
  refine ⟨Over.mk (L.ι ≫ g),i,show IsFinite (L.ι ≫ g) from inferInstance,
    show Etale (L.ι ≫ g) from inferInstance,?_⟩
  change IsPullback i f (L.ι ≫ g) j
  apply IsPullback.mk' (by rw [← Category.assoc,hi,e])
  · intro T a b hab _
    apply (cancel_mono u).mp
    rw [← hi,← Category.assoc,← Category.assoc,hab]
  · intro T a b hab
    let z := pullback.lift b (a ≫ L.ι) (show b ≫ j = (a ≫ L.ι) ≫ g by rw [Category.assoc,hab])
    have hs : z ≫ s = b := pullback.lift_fst _ _ _
    have hz : z ≫ k = a ≫ L.ι := pullback.lift_snd _ _ _
    have h : Set.range z ⊆ Set.range m := by
      rw [← hK]
      rintro _ ⟨x,rfl⟩
      change (z ≫ k) x ∈ K
      rw [hz]
      exact (a x).property
    obtain ⟨l,hl⟩ : ∃ l : T ⟶ Y, l ≫ m = z := ⟨_,IsOpenImmersion.lift_fac _ _ h⟩
    refine ⟨l,?_,?_⟩
    · apply (cancel_mono L.ι).mp
      rw [Category.assoc,hi,← hmk,← Category.assoc,hl,hz]
    · rw [← hms,← Category.assoc,hl,hs]

end ClopenLift

namespace ClopenLift

theorem essential {R A : Type} [CommRing R] [CommRing A] {I : Ideal R} (r : R →+* A)
    (hs : Function.Surjective r) (hr : RingHom.ker r = I)
    (hh : HenselianRing R I) (hf : I.FG) (h : (2:R) = 0) :
    Comparison.Essential (Spec.map (CommRingCat.ofHom r)) := by
  have hc := IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom r) hs
  intro V hv ev
  obtain ⟨Z,g,u,hg,hg',hu,he⟩ := Squaring.embeds r hs h V.hom
  exact extract (affine r hs hr hh hf) V.hom g u he

end ClopenLift

namespace Hull
variable {A : Type} [CommRing A] (I : Ideal A)

theorem essential (hf : I.FG) (h : (2:A) = 0) : Comparison.Essential (closed_map I) :=
  ClopenLift.essential (reduction I) (onto _ (reduction_comp I))
    (kernel (universal I) _ (reduction_comp I)) (henselian I) (hf.map _)
    (Squaring.map_two (unit I) h)

end Hull

namespace Plane

theorem essential : Comparison.Essential (j Ground) :=
  Hull.essential _ (Submodule.fg_span_singleton _)
    (Squaring.map_two (algebraMap Ground (Ring Ground))
      (by simpa only [Nat.cast_ofNat] using CharP.cast_eq_zero Ground 2))

/-- Only the Frobenius weight input for the ambient neighbourhood remains. -/
theorem one_input (hw : Weights Ground) :
    ¬ (type_of% @OMA.S_mo_230432.main.{0}) :=
  two_inputs essential hw

end Plane
end GraphTower
end

/-! # A finite-group obstruction via bounded coinvariants
Take all Frobenius translates of a squared finite character at once. The image
of the circuit is fixed by the shift. Fixed points and coinvariants of the
finite image have the same size, so bounded coinvariants give a contradiction. -/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.S_mo_230432
noncomputable section
namespace GraphTower

namespace Coins

variable {A : Type} [CommGroup A] [Finite A]

/-- The number of fixed points equals the size of the coinvariants. -/
theorem count (d : A →* A) : Nat.card d.ker = Nat.card (A ⧸ d.range) := by
  have H : d.ker.index = Nat.card d.range :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange d).toEquiv
  have h := d.ker.card_mul_index
  rw [H,mul_comm] at h
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (h.trans d.range.card_mul_index.symm)

lemma pow_bound {a : A} (N : ℕ) (hN : Nat.card A ≤ N) : a ^ N.factorial = 1 := by
  obtain ⟨m,hm⟩ := Nat.dvd_factorial (orderOf_pos a) (orderOf_le_card.trans hN)
  rw [hm,pow_mul,pow_orderOf_eq_one,one_pow]

variable {G : Type 1} [Group G]

def difference (τ : A →* A) : A →* A :=
  MonoidHom.mk' (fun x => x⁻¹ * τ x) (by intros;rw [map_mul,mul_inv];ac_rfl)

lemma fixed (φ : G → G) (f : G →* A) (τ : A →* A) (h : ∀ g, f (φ g) = τ (f g))
    (x : G) (hx : f (φ x) = f x) (N : ℕ)
    (hn : ∀ (B : Type) [CommGroup B] (π : A →* B), Function.Surjective π →
      (∀ g, π (f (φ g)) = π (f g)) → Nat.card B ≤ N) :
    f x ^ N.factorial = 1 := by
  let d := difference τ
  have hcard : Nat.card d.ker ≤ N := by
    rw [count]
    apply hn _ (QuotientGroup.mk' d.range) (QuotientGroup.mk'_surjective _)
    intro g
    symm
    rw [h]
    exact QuotientGroup.eq.mpr ⟨f g,rfl⟩
  have hm : f x ∈ d.ker := by
    rw [MonoidHom.mem_ker]
    change (f x)⁻¹ * τ (f x) = 1
    rw [← h,hx,inv_mul_cancel]
  exact congrArg Subtype.val (pow_bound (a := (⟨f x,hm⟩ : d.ker)) N hcard)

end Coins

namespace Monodromy
variable {X T : Scheme.{0}} {s : T ⟶ X}

/-- Continuous into a discrete finite group, in the fibre functor topology. -/
def Disc {A : Type} (f : Aut s → A) : Prop :=
  ∃ L : Finset (Cover X), ∀ g h : Aut s, (∀ Y ∈ L, g.val Y = h.val Y) → f g = f h

def MonoOrbits (φ : Aut s → Aut s) : Prop :=
  ∀ Y : Cover X, ∃ L : Finset (Cover X), ∀ g h : Aut s,
    (∀ Z ∈ L, g.val Z = h.val Z) → ∀ m : ℕ, (φ^[m] g).val Y = (φ^[m] h).val Y

/-- Uniform finiteness in the prime-to-characteristic part of geometric class field theory,
only at the prime 3. -/
def Bound (φ : Aut s → Aut s) : Prop :=
  ∃ N : ℕ, ∀ (A : Type) [CommGroup A] [Finite A] (f : Aut s →* A),
    Function.Surjective f → Disc (s := s) f → (∃ n : ℕ, ∀ a : A, a^(3^n) = 1) →
    (∀ g, f (φ g) = f g) → Nat.card A ≤ N

lemma Disc.finite {k : Type} [Field k] [IsAlgClosed k] {t : Base k ⟶ X} {A : Type} [Group A]
    {f : Aut t →* A} (h : Disc (s := t) f) : Finite f.range := by
  classical
  obtain ⟨L,hL⟩ := h
  let a (g : Aut t) : ∀ i : L, Equiv.Perm (Fib t i.val) := fun i => g.val i.val
  let b (x : f.range) := (f.rangeRestrict_surjective x).choose
  apply Finite.of_injective (fun x => a (b x))
  intro x y he
  have e : f.rangeRestrict (b x) = f.rangeRestrict (b y) := by
    apply Subtype.ext
    exact hL _ _ fun Z hZ => congrFun he ⟨Z,hZ⟩
  exact (f.rangeRestrict_surjective x).choose_spec.symm.trans
    (e.trans (f.rangeRestrict_surjective y).choose_spec)

def via (j : X ⟶ X) (r : T ≅ T) (e : s ≫ j = r.hom ≫ s) : Aut s →* Aut s :=
  MonoidHom.mk' (route j r e) (by
    intro g h
    unfold route
    rw [map_mul]
    apply Subtype.ext
    funext Y
    apply Equiv.ext
    intro x
    change (atPoint r e Y).symm (((push j s g).val Y) (((push j s h).val Y) (atPoint r e Y x))) =
      (atPoint r e Y).symm (((push j s g).val Y)
        (atPoint r e Y ((atPoint r e Y).symm (((push j s h).val Y) (atPoint r e Y x)))))
    rw [Equiv.apply_symm_apply])

end Monodromy

namespace Monodromy
variable {X T : Scheme.{0}} {s : T ⟶ X}

lemma pow_three (n : ℕ) (z : (Level n)ˣ) : (z^2)^(3^n) = 1 := by
  have h : Fintype.card (Level n)ˣ = 2 * 3 ^ n := by
    rw [ZMod.card_units_eq_totient,Nat.totient_prime_pow Nat.prime_three (by omega)]
    exact mul_comm _ _
  rw [← pow_mul,← h]
  exact pow_card_eq_one

variable (φ : Aut s →* Aut s) (c : Character s) (n : ℕ)

def sequence : Aut s →* (ℕ → (Level n)ˣ) :=
  MonoidHom.mk' (fun g m => (c.atLevel n (φ^[m] g))^2) (by
    intro g h
    funext m
    have e : φ^[m] (g*h) = φ^[m] g * φ^[m] h := by
      induction m with
      | zero => rfl
      | succ m hm => simp only [Function.iterate_succ_apply',hm,map_mul]
    rw [e,map_mul,mul_pow]
    rfl)

lemma sequence_cont (h : MonoOrbits φ) : Disc (s := s) (sequence φ c n) := by
  obtain ⟨Y,hY⟩ := c.cont n
  obtain ⟨L,hL⟩ := h Y
  refine ⟨L,fun g t he => ?_⟩
  funext m
  exact congrArg (· ^ 2) (hY _ _ (hL g t he m))

def shift : (sequence φ c n).range →* (sequence φ c n).range :=
  MonoidHom.mk' (fun x => ⟨fun m => x.val (m+1),by
    obtain ⟨x,⟨g,rfl⟩⟩ := x
    exact ⟨φ g,rfl⟩⟩) (fun _ _ => rfl)

lemma exponent (x : (sequence φ c n).range) : x ^ (3^n) = 1 := by
  obtain ⟨x,⟨g,rfl⟩⟩ := x
  apply Subtype.ext
  funext m
  exact pow_three _ (c.atLevel n (φ^[m] g))

end Monodromy

namespace Monodromy
variable {X : Scheme.{0}} {k : Type} [Field k] [IsAlgClosed k] {s : Base k ⟶ X}

theorem no_four (φ : Aut s →* Aut s) (hf : MonoOrbits φ) (hb : Bound φ) (c : Character s)
    (g : Aut s) (h : ∀ m n, (c.atLevel n (φ^[m] g) : Level n) = 4) : False := by
  obtain ⟨N,hN⟩ := hb
  suffices 2 * N.factorial = 0 by have := Nat.factorial_pos N;omega
  apply distinguish
  intro n
  let f := sequence φ c n
  have hd : Disc (s := s) f := sequence_cont φ c n hf
  have hfin : Finite f.range := hd.finite
  have he : f.rangeRestrict (φ g) = f.rangeRestrict g := by
    apply Subtype.ext
    funext m
    change (c.atLevel n (φ^[m+1] g))^2 = (c.atLevel n (φ^[m] g))^2
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val,h]
  have hb' (B : Type) [CommGroup B] (π : f.range →* B) (hπ : Function.Surjective π)
      (hw : ∀ x, π (f.rangeRestrict (φ x)) = π (f.rangeRestrict x)) : Nat.card B ≤ N := by
    let _ := Finite.of_surjective π hπ
    refine hN B (π.comp f.rangeRestrict) (hπ.comp f.rangeRestrict_surjective) ?_ ⟨n,?_⟩ hw
    · obtain ⟨L,hL⟩ := hd
      exact ⟨L,fun x y e => congrArg π (show f.rangeRestrict x = f.rangeRestrict y from
        Subtype.ext (hL x y e))⟩
    · intro z
      obtain ⟨x,rfl⟩ := hπ z
      rw [← map_pow,exponent φ c n,map_one]
  have e := Coins.fixed φ f.rangeRestrict (shift φ c n) (fun _ => rfl) g he N hb'
  have hh := congrArg (fun x : f.range => (x.val 0).val) e
  change (((c.atLevel n (φ^[0] g))^2)^N.factorial : (Level n)ˣ).val = 1 at hh
  rw [pow_zero,pow_mul]
  simpa only [Units.val_pow_eq_pow_val,h] using hh

end Monodromy

namespace Plane
open Monodromy
variable {k : Type} [Field k] [IsAlgClosed k] {V : Scheme.{0}}

def FiniteData (i : Base (Coord k) ⟶ V) : Prop :=
  ∃ (a : Base (Coord k) ⟶ Base (Coord k)) (b : V ⟶ V) (r : Base k ≅ Base k)
    (e : corner k 1 ≫ a = r.hom ≫ corner k 1) (h : a ≫ i = i ≫ b),
    (bridge k 1).Preserves a ∧ MonoOrbits (route b r (square e h)) ∧
    Bound (route b r (square e h))

theorem excludes_finite {i : Base (Coord k) ⟶ V} (h : FiniteData i)
    {G : Tower V} (hG : LocalSystem 3 G) (he : ComesFrom i (system k) G) : False := by
  obtain ⟨a,b,r,e,h,ha,hf,hb⟩ := h
  obtain ⟨c,hc⟩ := forced_orbit ha e h hG he
  exact no_four (via b r (square e h)) hf hb c _ hc

def Finiteness (k : Type) [Field k] : Prop :=
  ∀ (V : Scheme.{0}) (_ : CompactSpace V) (p : V ⟶ Base (Ring k)), Etale p →
  ∀ i : Base (Coord k) ⟶ V, i ≫ p = incl k → FiniteData i

theorem from_finiteness (hf : Finiteness Ground) :
    ¬ (type_of% @OMA.S_mo_230432.main.{0}) := by
  let k := Ground
  intro h
  obtain ⟨U,p,i,hp,hi,G,hG,hg⟩ := Hull.under_main (ideal k)
    (algebraMap k (Ring k)) (finite_type k) (by rw [ringChar.eq _ 2];decide)
    essential (full _) (system k) (bridge k 1).localSystem h
  obtain ⟨V,v,a,hV,hv,rfl⟩ := compact_neighbourhood i
  obtain ⟨hl,hd⟩ := changeTower_spec v hG
  exact excludes_finite (hf V hV (v ≫ p) inferInstance a ((Category.assoc _ _ _).symm.trans hi))
    hl (Monodromy.cancel hg hd)

end Plane
end GraphTower
end

/-! # Simultaneous finite-field descent through periodic coefficient automorphisms
Build periodic semilinear endomorphisms on finite affine covers. Choose common powers
using finite affine covers of the overlaps. Any morphism between such schemes commutes
after suitable powers. As a result, every finite étale cover has periodic monodromy. -/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.S_mo_230432
noncomputable section
namespace GraphTower

namespace Descent

def Often (P : ℕ → Prop) : Prop := ∃ d : ℕ, 0 < d ∧ ∀ m : ℕ, d ∣ m → P m

lemma Often.true : Often (fun _ => True) := ⟨1,by decide,fun _ _ => trivial⟩
lemma Often.choose {P : ℕ → Prop} (h : Often P) : ∃ d, 0 < d ∧ P d := by
  obtain ⟨d,hd,h⟩ := h
  exact ⟨d,hd,h d dvd_rfl⟩
lemma Often.and {P Q : ℕ → Prop} (hp : Often P) (hq : Often Q) :
    Often (fun m => P m ∧ Q m) := by
  obtain ⟨p,hp,P⟩ := hp
  obtain ⟨q,hq,Q⟩ := hq
  exact ⟨p*q,Nat.mul_pos hp hq,fun m hm =>
    ⟨P m ((dvd_mul_right p q).trans hm),Q m ((dvd_mul_left q p).trans hm)⟩⟩
lemma Often.mono {P Q : ℕ → Prop} (hp : Often P) (h : ∀ m, P m → Q m) : Often Q := by
  obtain ⟨p,hp,P⟩ := hp
  exact ⟨p,hp,fun m hm => h m (P m hm)⟩
lemma Often.all {ι : Type*} [Finite ι] {P : ι → ℕ → Prop} (h : ∀ i, Often (P i)) :
    Often (fun m => ∀ i, P i m) := by
  classical
  let _ := Fintype.ofFinite ι
  choose d hd he using h
  exact ⟨∏ i,d i,Finset.prod_pos (fun i _ => hd i),fun m hm i =>
    he i m ((Finset.dvd_prod_of_mem d (Finset.mem_univ i)).trans hm)⟩

end Descent

namespace Descent
variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B]

def Cycles (σ : R →+* R) := ∀ x : R, Often fun m => (σ^m) x = x

lemma cyclic {σ : R →+* R} {x : R} {d : ℕ} (hd : 0 < d) (h : (σ^d) x = x) :
    Often fun m => (σ^m) x = x := by
  rw [RingHom.coe_pow] at h
  refine ⟨d,hd,?_⟩
  rintro _ ⟨m,rfl⟩
  rw [RingHom.coe_pow]
  exact (show Function.IsPeriodicPt σ d x from h).mul_const m

lemma Cycles.pow {σ : R →+* R} (h : Cycles σ) (d : ℕ) : Cycles (σ^d) := by
  intro x
  obtain ⟨p,hp,he⟩ := h x
  apply cyclic hp
  rw [← pow_mul]
  exact he _ (dvd_mul_left _ _)

lemma Cycles.bijective {σ : R →+* R} (h : Cycles σ) : Function.Bijective σ := by
  constructor
  · intro x y he
    obtain ⟨_|m,hm,hx,hy⟩ := ((h x).and (h y)).choose
    · omega
    rw [pow_succ] at hx hy
    exact hx.symm.trans ((congrArg (σ^m) he).trans hy)
  · intro x
    obtain ⟨_|m,hm,hx⟩ := (h x).choose
    · omega
    rw [pow_succ'] at hx
    exact ⟨(σ^m) x,hx⟩

lemma powers {σ : A →+* A} {τ : B →+* B} {f : A →+* B}
    (h : ∀ x, τ (f x) = f (σ x)) (n : ℕ) (x) : (τ^n) (f x) = f ((σ^n) x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',pow_succ']
    change τ ((τ^n) (f x)) = f (σ ((σ^n) x))
    rw [ih,h]

open Plane

abbrev sigma := (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) Ground).toRingEquiv.toRingHom

lemma base_cycles : Cycles sigma := by
  intro x
  let p := minpoly (ZMod 2) x
  have h : (Set.range fun m : ℕ => (sigma^m) x).Finite := by
    classical
    apply (p.aroots Ground).toFinset.finite_toSet.subset
    rintro _ ⟨m,rfl⟩
    rw [Finset.mem_coe,Multiset.mem_toFinset,Polynomial.mem_aroots]
    refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral x),?_⟩
    let f := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) Ground
    have e : (sigma^m) x = (f^m) x := by rw [RingHom.coe_pow,AlgEquiv.coe_pow];rfl
    dsimp only [p]
    rw [e,Polynomial.aeval_algHom_apply,minpoly.aeval,map_zero]
  obtain ⟨m,n,he,hn⟩ := Function.not_injective_iff.mp (fun hi => Set.infinite_range_of_injective hi h)
  have H (a b : ℕ) (hab : a < b) (eq : (sigma^a) x = (sigma^b) x) :
      Often fun m => (sigma^m) x = x := by
    apply cyclic (Nat.sub_pos_of_lt hab)
    apply (sigma^a).injective
    change (sigma^a * sigma^(b-a)) x = _
    rw [← pow_add,Nat.add_sub_of_le hab.le,eq]
  rcases lt_or_gt_of_ne hn with h|h
  · exact H m n h he
  · exact H n m h he.symm

end Descent

namespace Descent
variable {k A B : Type} [Field k] [CommRing A] [CommRing B] {σ : k →+* k}

def Lies (σ : k →+* k) (α : k →+* A) (τ : A →+* A) : Prop :=
  Cycles τ ∧ ∀ x, τ (α x) = α (σ x)

lemma Lies.pow {α : k →+* A} {τ : A →+* A} (h : Lies σ α τ) (m : ℕ) :
    Lies (σ^m) α (τ^m) := ⟨h.1.pow m,powers h.2 m⟩

lemma poly_cycles {ι : Type} (h : Cycles σ) : Cycles (MvPolynomial.map (σ := ι) σ) := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C x =>
    exact (h x).mono fun m hm =>
      (powers (f := MvPolynomial.C) (MvPolynomial.map_C σ) m x).trans (congrArg _ hm)
  | add p q hp hq =>
    exact (hp.and hq).mono fun m hm => by rw [map_add,hm.1,hm.2]
  | mul_X p i hp =>
    apply hp.mono
    intro m hm
    rw [map_mul,hm]
    congr 1
    rw [RingHom.coe_pow]
    exact (show Function.IsFixedPt (MvPolynomial.map σ) (MvPolynomial.X i) from
      MvPolynomial.map_X σ i).iterate m

lemma lift (h : Cycles σ) (α : k →+* A) (ha : α.FiniteType) :
    Often fun m => ∃ τ, Lies (σ^m) α τ := by
  let _ := α.toAlgebra
  obtain ⟨s,g,hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial.mp
    (RingHom.finiteType_algebraMap.mp ha)
  let f := g.toRingHom
  let τ := MvPolynomial.map (σ := ↥s) σ
  have ht : Cycles τ := poly_cycles h
  obtain ⟨u,hu⟩ := Ideal.fg_of_isNoetherianRing (RingHom.ker f)
  apply (Often.all fun p : ↥u => ht p.val).mono
  intro m hm
  have hker : RingHom.ker f ≤ RingHom.ker (f.comp (τ^m)) := by
    rw [← hu]
    apply Ideal.span_le.mpr
    intro x hx
    rw [SetLike.mem_coe,RingHom.mem_ker,RingHom.comp_apply,hm ⟨x,hx⟩]
    exact RingHom.mem_ker.mp (show x ∈ RingHom.ker f by rw [← hu];exact Ideal.subset_span hx)
  let v := f.liftOfSurjective hg ⟨_,hker⟩
  have hv : v.comp f = f.comp (τ^m) := RingHom.liftOfSurjective_comp _ _ _
  have he (y) : v (f y) = f ((τ^m) y) := DFunLike.congr_fun hv y
  refine ⟨v,?_,?_⟩
  · intro a
    obtain ⟨p,rfl⟩ := (show Function.Surjective f from hg) a
    exact (ht.pow m p).mono fun n hn => (powers he n p).trans (congrArg f hn)
  · intro x
    have hc (a : k) : f (MvPolynomial.C a) = α a := g.commutes a
    rw [← hc,he,powers (f := MvPolynomial.C) (MvPolynomial.map_C σ),hc]

end Descent

namespace Descent
variable {k A B : Type} [Field k] [CommRing A] [CommRing B] {σ : k →+* k}
  {α : k →+* A} {β : k →+* B} {a : A →+* A} {b : B →+* B}

lemma commute (ha : Lies σ α a) (hb : Lies σ β b) (hf : α.FiniteType)
    (f : A →+* B) (h : ∀ x, f (α x) = β x) :
    Often fun m => ∀ x, (b^m) (f x) = f ((a^m) x) := by
  let _ := α.toAlgebra
  obtain ⟨s,hs⟩ := (RingHom.finiteType_algebraMap.mp hf).out
  apply (Often.all fun i : ↥s => (ha.1 i.val).and (hb.1 (f i.val))).mono
  intro m hm x
  have hx : x ∈ Algebra.adjoin k (s : Set A) := by rw [hs];trivial
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨e,t⟩ := hm ⟨y,hy⟩
    exact t.trans (congrArg f e.symm)
  | algebraMap y =>
    change (b^m) (f (α y)) = f ((a^m) (α y))
    rw [h,(hb.pow m).2,(ha.pow m).2,h]
  | add x y _ _ hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | mul x y _ _ hx hy => rw [map_mul,map_mul,map_mul,map_mul,hx,hy]

variable {X Y : Scheme.{0}}

abbrev spec {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) : Base B ⟶ Base A :=
  Spec.map (CommRingCat.ofHom f)

def action (a : A →+* A) : End (Base A) := spec a

lemma spec_pow (a : A →+* A) (n : ℕ) :
    action a ^ n = spec (a^n) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero,End.one_def]
    exact (Spec.map_id _).symm
  | succ n ih =>
    rw [pow_succ,End.mul_def,ih,pow_succ']
    exact (Spec.map_comp _ _).symm

lemma intertwine {a : End X} {b : End Y} {f : X ⟶ Y}
    (h : a ≫ f = f ≫ b) (m : ℕ) : (a^m) ≫ f = f ≫ (b^m) := by
  induction m with
  | zero => simp [End.one_def]
  | succ m ih =>
    rw [pow_succ,pow_succ,End.mul_def,End.mul_def,Category.assoc,ih,← Category.assoc,h,Category.assoc]

end Descent

namespace Descent
variable {k : Type} [Field k] {σ : k →+* k}
    {X Y : Scheme.{0}} {p : X ⟶ Base k} {q : Y ⟶ Base k} {a : End X} {b : End Y}

/-- Affine chart with an endomorphism lifting a field action, periodic on functions. -/
def Chart (σ : k →+* k) (p : X ⟶ Base k) (a : End X) : Prop :=
  ∃ (A : CommRingCat.{0}) (i : X ≅ Spec A) (α : k →+* A) (τ : A →+* A),
    α.FiniteType ∧ Lies σ α τ ∧ p = i.hom ≫ spec α ∧ a ≫ i.hom = i.hom ≫ action τ

lemma charts (h : Cycles σ) [IsAffine X] (p : X ⟶ Base k) [LocallyOfFiniteType p] :
    Often fun n => ∃ a : End X, Chart (σ^n) p a := by
  obtain ⟨α,he⟩ := Spec.map_surjective (X.isoSpec.inv ≫ p)
  have hf : α.hom.FiniteType := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
    (by rw [he];infer_instance)
  apply (lift h α.hom hf).mono
  intro n hn
  obtain ⟨τ,hτ⟩ := hn
  refine ⟨X.isoSpec.hom ≫ action τ ≫ X.isoSpec.inv,_,X.isoSpec,α.hom,τ,hf,hτ,?_,?_⟩
  · change p = X.isoSpec.hom ≫ Spec.map α
    rw [he,Iso.hom_inv_id_assoc]
  · rw [Category.assoc,Category.assoc,X.isoSpec.inv_hom_id,Category.comp_id]

lemma Chart.pow (ha : Chart σ p a) (m : ℕ) : Chart (σ^m) p (a^m) := by
  obtain ⟨A,i,α,τ,hf,ht,hp,e⟩ := ha
  refine ⟨A,i,α,τ^m,hf,ht.pow _,hp,?_⟩
  exact (intertwine e m).trans (by rw [spec_pow];rfl)

lemma Chart.natural (ha : Chart σ p a) (hb : Chart σ q b) (f : X ⟶ Y) (h : f ≫ q = p) :
    Often fun m => (a^m) ≫ f = f ≫ (b^m) := by
  obtain ⟨A,i,α,τ,_,hτ,rfl,ea⟩ := ha
  obtain ⟨B,j,β,υ,hf,hυ,rfl,eb⟩ := hb
  obtain ⟨w,hw⟩ := Spec.map_surjective (i.inv ≫ f ≫ j.hom)
  have he : ∀ x, w.hom (β x) = α x := by
    have hg : Spec.map w ≫ Spec.map (CommRingCat.ofHom β) = Spec.map (CommRingCat.ofHom α) := by
      rw [hw,Category.assoc,Category.assoc]
      change i.inv ≫ f ≫ j.hom ≫ spec β = spec α
      rw [h,i.inv_hom_id_assoc]
    rw [← Spec.map_comp] at hg
    exact fun x => ConcreteCategory.congr_hom (Spec.map_injective hg) x
  apply (commute hυ hτ hf w.hom he).mono
  intro m hm
  have eq : (action τ ^ m) ≫ Spec.map w = Spec.map w ≫ (action υ ^ m) := by
    rw [spec_pow,spec_pow]
    unfold spec
    rw [← Spec.map_comp,← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext hm))
  have H : f ≫ j.hom = i.hom ≫ Spec.map w := by rw [hw,i.hom_inv_id_assoc]
  apply (cancel_mono j.hom).mp
  rw [Category.assoc,Category.assoc,intertwine eb,H,← Category.assoc,intertwine ea,
    Category.assoc,eq,← Category.assoc,← H,Category.assoc]

end Descent

namespace Descent
variable {k : Type} [Field k] {σ : k →+* k}
    {X Y Z T : Scheme.{0}} {p : X ⟶ Base k} {q : Y ⟶ Base k} {a : End X} {b : End Y}

lemma Often.scale {P : ℕ → Prop} {d : ℕ} (hd : 0 < d) (h : Often fun m => P (d*m)) :
    Often P := by
  obtain ⟨m,hm,h⟩ := h
  refine ⟨d*m,Nat.mul_pos hd hm,?_⟩
  rintro _ ⟨n,rfl⟩
  rw [mul_assoc]
  exact h _ (dvd_mul_right m n)

lemma Chart.finite_type (ha : Chart σ p a) : LocallyOfFiniteType p := by
  obtain ⟨A,i,α,_,hf,_,rfl,_⟩ := ha
  have h : LocallyOfFiniteType (spec α) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr hf
  infer_instance

lemma Chart.compact (ha : Chart σ p a) : CompactSpace X := by
  obtain ⟨A,i,_⟩ := ha
  exact QuasiCompact.compactSpace_of_compactSpace i.hom

lemma compare (hc : Cycles σ) (ha : Chart σ p a) (hb : Chart σ q b)
    [CompactSpace T] (f : T ⟶ X) (g : T ⟶ Y) [LocallyOfFiniteType f]
    (e : f ≫ p = g ≫ q) (t : X ⟶ Z) (u : Y ⟶ Z) (h : f ≫ t = g ≫ u) :
    Often fun m => f ≫ (a^m) ≫ t = g ≫ (b^m) ≫ u := by
  have hp := ha.finite_type
  let U := T.affineCover.finiteSubcover
  have h' (i : U.I₀) : Often fun m => U.f i ≫ f ≫ (a^m) ≫ t = U.f i ≫ g ≫ (b^m) ≫ u := by
    have hU : IsAffine (U.X i) := by
      rw [show U.X i = _ from T.affineCover.finiteSubcover_X i]
      apply Scheme.isAffine_affineCover
    obtain ⟨d,hd,w,hw⟩ := (charts hc (U.f i ≫ f ≫ p)).choose
    apply Often.scale hd
    apply ((hw.natural (ha.pow d) (U.f i ≫ f) (Category.assoc _ _ _)).and
      (hw.natural (hb.pow d) (U.f i ≫ g) (by rw [Category.assoc,e]))).mono
    rintro m ⟨hf,hg⟩
    have e₁ := congrArg (· ≫ t) hf
    have e₂ := congrArg (· ≫ u) hg
    simp only [Category.assoc] at e₁ e₂
    rw [pow_mul,pow_mul,← e₁,← e₂,h]
  exact (Often.all h').mono fun m hm => U.hom_ext _ _ hm

end Descent

namespace Descent
variable {k : Type} [Field k] {σ : k →+* k}
    {X Y : Scheme.{0}} {p : X ⟶ Base k} {q : Y ⟶ Base k} {a : End X} {b : End Y}

def Model (σ : k →+* k) (p : X ⟶ Base k) (a : End X) : Prop :=
  ∃ U : X.OpenCover.{0}, Finite U.I₀ ∧ ∀ i : U.I₀, ∃ t : End (U.X i),
    Chart σ (U.f i ≫ p) t ∧ t ≫ U.f i = U.f i ≫ a

lemma Model.pow (ha : Model σ p a) (m : ℕ) : Model (σ^m) p (a^m) := by
  obtain ⟨U,hU,e⟩ := ha
  refine ⟨U,hU,fun i => ?_⟩
  obtain ⟨t,ht,et⟩ := e i
  exact ⟨t^m,ht.pow m,intertwine et m⟩

lemma noeth (p : X ⟶ Base k) [LocallyOfFiniteType p] [CompactSpace X] :
    AlgebraicGeometry.IsNoetherian X :=
  (isNoetherian_iff X).mpr ⟨LocallyOfFiniteType.isLocallyNoetherian p,inferInstance⟩

lemma models (hc : Cycles σ) [CompactSpace X] (p : X ⟶ Base k) [LocallyOfFiniteType p] :
    Often fun n => ∃ b : End X, Model (σ^n) p b := by
  let U := X.affineCover.finiteSubcover
  have hC (i : U.I₀) : Often fun m => ∃ a, Chart (σ^m) (U.f i ≫ p) a := by
    have : IsAffine (U.X i) := by
      rw [show U.X i = _ from X.affineCover.finiteSubcover_X i]
      apply Scheme.isAffine_affineCover
    exact charts hc _
  obtain ⟨d,hd,h⟩ := (Often.all hC).choose
  choose a ha using h
  have hq (i : U.I₀) : QuasiCompact (U.f i) := by
    have hc' := (ha i).compact
    have hn := noeth (U.f i ≫ p)
    infer_instance
  have hm (i j : U.I₀) : Often fun m =>
      pullback.fst (U.f i) (U.f j) ≫ (a i ^ m) ≫ U.f i =
      pullback.snd (U.f i) (U.f j) ≫ (a j ^ m) ≫ U.f j := by
    have hi := (ha i).compact
    have hj := hq j
    exact compare (hc.pow d) (ha i) (ha j) _ _ (pullback.condition_assoc p)
      (U.f i) (U.f j) pullback.condition
  apply Often.scale hd
  apply (Often.all fun i => Often.all (hm i)).mono
  intro m H
  let b : End X := U.glueMorphisms (fun i => (a i ^ m) ≫ U.f i) H
  refine ⟨b,U,inferInstance,fun i => ⟨a i ^ m,?_,?_⟩⟩
  · rw [pow_mul];exact (ha i).pow _
  · exact (U.ι_glueMorphisms _ H i).symm

end Descent

namespace Descent
variable {k : Type} [Field k] {σ : k →+* k}
    {X Y : Scheme.{0}} {p : X ⟶ Base k} {q : Y ⟶ Base k} {a : End X} {b : End Y}

lemma Model.natural (ha : Model σ p a) (hb : Model σ q b) (hc : Cycles σ)
    (f : X ⟶ Y) (h : f ≫ q = p) : Often fun m => (a^m) ≫ f = f ≫ (b^m) := by
  obtain ⟨U,hU,eU⟩ := ha
  obtain ⟨V,hV,eV⟩ := hb
  choose u hu eu using eU
  choose v hv ev using eV
  have hm (i : U.I₀) (j : V.I₀) : Often fun m =>
      pullback.fst (U.f i ≫ f) (V.f j) ≫ (u i ^ m) ≫ (U.f i ≫ f) =
        pullback.snd (U.f i ≫ f) (V.f j) ≫ (v j ^ m) ≫ V.f j := by
    have hi := (hu i).compact
    have hj := (hv j).compact
    have hft := (hv j).finite_type
    have hn := noeth (V.f j ≫ q)
    have : QuasiCompact (V.f j) := inferInstance
    apply compare hc (hu i) (hv j) _ _ _ _ _ pullback.condition
    rw [← h,← Category.assoc (U.f i),pullback.condition_assoc]
  apply (Often.all fun i => Often.all (hm i)).mono
  intro m H
  apply U.hom_ext
  intro i
  rw [← Category.assoc,← intertwine (eu i),Category.assoc]
  apply (V.pullback₁ (U.f i ≫ f)).hom_ext
  intro j
  have e := H i j
  rw [intertwine (ev j),← pullback.condition_assoc,Category.assoc (U.f i)] at e
  exact e

end Descent

namespace Descent
variable {k : Type} [Field k] {σ : k →+* k}
    {X : Scheme.{0}} {p : X ⟶ Base k} {a : End X}

lemma Chart.model (ha : Chart σ p a) : Model σ p a := by
  let U : X.OpenCover.{0} := Scheme.coverOfIsIso (𝟙 X)
  refine ⟨U,show Finite PUnit.{1} from inferInstance,fun i => ⟨a,?_,?_⟩⟩
  · change Chart σ (𝟙 X ≫ p) a
    rwa [Category.id_comp]
  · change a ≫ 𝟙 X = 𝟙 X ≫ a
    rw [Category.id_comp,Category.comp_id]

lemma base_chart (hc : Cycles σ) : Chart σ (𝟙 (Base k)) (action σ) := by
  refine ⟨CommRingCat.of k,Iso.refl _,RingHom.id k,σ,?_,⟨hc,fun _ => rfl⟩,?_,?_⟩
  · exact RingHom.FiniteType.id _
  · rw [Iso.refl_hom,Category.id_comp]
    exact (Spec.map_id _).symm
  · simp

lemma iso_of_cycles {A : Type} [CommRing A] {τ : A →+* A} (ht : Cycles τ) :
    IsIso (spec τ) := by
  let i := RingEquiv.ofBijective τ ht.bijective
  refine ⟨spec i.symm.toRingHom,?_,?_⟩
  · unfold spec
    rw [← Spec.map_comp,← CommRingCat.ofHom_comp]
    have he : τ.comp i.symm.toRingHom = RingHom.id A := RingHom.ext i.apply_symm_apply
    rw [he];exact Spec.map_id _
  · unfold spec
    rw [← Spec.map_comp,← CommRingCat.ofHom_comp]
    have he : i.symm.toRingHom.comp τ = RingHom.id A := RingHom.ext i.symm_apply_apply
    rw [he];exact Spec.map_id _

end Descent

namespace Descent
open Monodromy
variable {k : Type} [Field k] [IsAlgClosed k] {σ : k →+* k}
    {X : Scheme.{0}} {p : X ⟶ Base k} {s : Base k ⟶ X} {b : End X}

lemma Model.cover (hb : Model σ p b) (hc : Cycles σ) (hs : s ≫ p = 𝟙 _)
    [LocallyOfFiniteType p] [CompactSpace X] (Y : Cover X) :
    ∃ (m : ℕ) (_ : 0 < m) (a : Y.V.left ⟶ Y.V.left),
      a ≫ Y.V.hom = Y.V.hom ≫ (b^m) ∧
      ∀ y : Fib s Y, y.val ≫ a = (action σ ^ m) ≫ y.val := by
  have hY := Y.fin
  let q := Y.V.hom ≫ p
  have hq := QuasiCompact.compactSpace_of_compactSpace Y.V.hom
  obtain ⟨d,hd,u,hu⟩ := (models hc q).choose
  have h₀ := hu.natural (hb.pow d) (hc.pow d) Y.V.hom rfl
  have h₁ (y : Fib s Y) := (base_chart (hc.pow d)).model.natural hu (hc.pow d) y.val
    (by unfold q;rw [← Category.assoc,y.property,hs])
  obtain ⟨m,hm,e₀,e₁⟩ := (h₀.and (Often.all h₁)).choose
  refine ⟨d*m,Nat.mul_pos hd hm,u^m,?_,?_⟩
  · rw [pow_mul];exact e₀
  · intro y
    rw [pow_mul, spec_pow]
    exact (e₁ y).symm

end Descent

namespace Descent
open Monodromy
variable {X T : Scheme.{0}} {s : T ⟶ X} {b : End X} {r : End T} [IsIso r]
    (e : s ≫ b = r ≫ s)

include e

lemma one_step (Y : Cover X) (g h : Monodromy.Aut s)
    (he : g.val (Monodromy.change b Y) = h.val (Monodromy.change b Y)) :
    (route b (asIso r) e g).val Y = (route b (asIso r) e h).val Y := by
  have h₀ : (push b s g).val Y = (push b s h).val Y := by
    change act b s g Y = act b s h Y
    rw [act,act,he]
  unfold route reindex
  dsimp only
  rw [h₀]

lemma dependence (m : ℕ) (Y : Cover X) : ∃ Z : Cover X, ∀ g h : Monodromy.Aut s,
    g.val Z = h.val Z → ((route b (asIso r) e)^[m] g).val Y =
      ((route b (asIso r) e)^[m] h).val Y := by
  induction m generalizing Y with
  | zero => exact ⟨Y,fun _ _ h => h⟩
  | succ m ih =>
    obtain ⟨Z,hZ⟩ := ih (Monodromy.change b Y)
    refine ⟨Z,fun g h he => ?_⟩
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact one_step e Y _ _ (hZ g h he)

lemma related (g : Monodromy.Aut s) (m : ℕ) :
    Related g ((route b (asIso r) e)^[m] g) (b^m) (r^m) := by
  induction m with
  | zero =>
    rw [pow_zero,pow_zero,End.one_def,End.one_def,Function.iterate_zero_apply]
    intro A B f hf x y he
    rw [Category.comp_id] at hf
    rw [Category.id_comp] at he ⊢
    exact natural_map _ hf g x y he
  | succ m ih =>
    rw [pow_succ',pow_succ',End.mul_def,End.mul_def,Function.iterate_succ_apply']
    have he : s ≫ (b^m) = (r^m) ≫ s := (intertwine e.symm m).symm
    exact Related.trans he e ih (route_related b (asIso r) e _)

lemma orbits (hp : ∀ Y : Cover X, ∃ m : ℕ, 0 < m ∧ ∀ g : Monodromy.Aut s,
    ((route b (asIso r) e)^[m] g).val Y = g.val Y) : MonoOrbits (route b (asIso r) e) := by
  classical
  intro Y
  let φ := route b (asIso r) e
  obtain ⟨d,hd,h⟩ := hp Y
  choose Z hZ using fun i : Fin d => dependence e i.val Y
  refine ⟨Finset.univ.image Z,?_⟩
  intro g w he m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m < d
    · exact hZ ⟨m,hm⟩ g w (he _ (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩))
    · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hm)
      rw [Function.iterate_add_apply,Function.iterate_add_apply,h,h]
      exact ih a (by omega)

end Descent

namespace Descent
open Monodromy
variable {k : Type} [Field k] [IsAlgClosed k] {σ : k →+* k}
    {X : Scheme.{0}} {p : X ⟶ Base k} {s : Base k ⟶ X} {b : End X}

lemma Model.orbits (hb : Model σ p b) (hc : Cycles σ) (hs : s ≫ p = 𝟙 _)
    [LocallyOfFiniteType p] [CompactSpace X] (r : Base k ≅ Base k) (hr : r.hom = action σ)
    (e : s ≫ b = r.hom ≫ s) : MonoOrbits (route b r e) := by
  have H : IsIso (action σ) := iso_of_cycles hc
  have he : r = asIso (action σ) := Iso.ext hr
  subst r
  apply Descent.orbits (r := action σ) e
  intro Y
  obtain ⟨m,hm,a,ha,hy⟩ := hb.cover hc hs Y
  refine ⟨m,hm,?_⟩
  intro g
  apply Equiv.ext
  intro x
  have h := related (r := action σ) e g m Y Y a ha x x (hy x)
  rw [hy] at h
  have hi : IsIso (action σ ^ m) := by
    rw [spec_pow];exact iso_of_cycles (hc.pow _)
  exact Subtype.ext ((cancel_epi _).mp h.symm)

end Descent
end GraphTower
end

/-! # Reduction to geometric class field finiteness on smooth schemes -/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.S_mo_230432
noncomputable section
namespace GraphTower

namespace Plane
open Descent Polynomial
variable (k : Type) [Field k]

def structureMap : Base (Ring k) ⟶ Base k := spec (algebraMap k (Ring k))
def coeff : k →+* Coord k := (mk k).comp (algebraMap k (Ring k))

lemma quotient_type {R : Type} [CommRing R] (α : k →+* R) (hf : α.FiniteType) (I : Ideal R) :
    ((Ideal.Quotient.mk I).comp α).FiniteType :=
  (RingHom.FiniteType.of_surjective _ Ideal.Quotient.mk_surjective).comp hf

lemma coeff_type : RingHom.FiniteType (A := k) (B := Coord k) (coeff k) :=
  quotient_type k _ (finite_type k) (ideal k)

lemma over_coeff : incl k ≫ structureMap k = spec (coeff k) := by
  unfold structureMap coeff incl spec
  rw [← Spec.map_comp,CommRingCat.ofHom_comp]
  rfl

lemma rational : corner k 1 ≫ spec (coeff k) = 𝟙 _ := by
  unfold corner spec
  rw [← Spec.map_comp,← CommRingCat.ofHom_comp]
  have he : ((evalRingHom 1).comp (graph k 0 (Or.inl rfl))).comp (coeff k) = RingHom.id k := by
    ext x
    change eval 1 (graph k 0 (Or.inl rfl) (mk k (C (C x)))) = x
    rw [graph_mk,eval_C,eval_C]
  rw [he]
  exact Spec.map_id _

lemma keep {τ : Coord k →+* Coord k} (hc : Cycles (R := Coord k) τ) :
    Often fun m => (bridge k 1).Preserves (Descent.action τ ^ m) := by
  apply (((hc (along k 0)).and (hc (along k 1))).and (hc (ht k 0))).mono
  rintro m ⟨⟨e₀,e₁⟩,e₂⟩
  rw [spec_pow]
  constructor
  · intro i x h
    change (τ^m) (along k (if i then 1 else 0)) ∉ (x : Point k).asIdeal
    cases i
    · change (τ^m) (along k 0) ∉ (x : Point k).asIdeal
      rw [e₀];exact h
    · change (τ^m) (along k 1) ∉ (x : Point k).asIdeal
      rw [e₁];exact h
  · intro x
    change (τ^m) (ht k 0) ∉ (x : Point k).asIdeal ↔ ht k 0 ∉ (x : Point k).asIdeal
    rw [e₂]

end Plane

namespace Descent
open Monodromy Plane
variable {k A : Type} [Field k] [CommRing A] {σ : k →+* k}

lemma chart (α : k →+* A) (ha : α.FiniteType) {τ : A →+* A} (h : Lies σ α τ) :
    Chart σ (spec α) (action τ) := by
  refine ⟨CommRingCat.of A,Iso.refl _,α,τ,ha,h,?_,?_⟩ <;> simp

lemma smooth_plane (k : Type) [Field k] : Smooth (structureMap k) := by
  have h (R : Type) [CommRing R] : Algebra.Smooth R (Polynomial R) := ⟨inferInstance,inferInstance⟩
  exact
    (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
      (RingHom.smooth_algebraMap.mpr (Algebra.Smooth.comp k (Polynomial k) (Plane.Ring k)))

/-- Prime-to-characteristic geometric class field finiteness, restricted to 3-groups
and a rational basepoint. Each model chart carries a lift of the given Frobenius
power periodic on functions. -/
def Lang : Prop :=
  ∀ (V : Scheme.{0}) (_ : CompactSpace V) (p : V ⟶ Base Ground), Smooth p →
  ∀ (d : ℕ) (_ : 0 < d) (b : End V), Model (sigma^d) p b →
  ∀ (s : Base Ground ⟶ V), s ≫ p = 𝟙 _ → ∀ (r : Base Ground ≅ Base Ground),
    r.hom = action (sigma^d) → ∀ e : s ≫ b = r.hom ≫ s, Bound (route b r e)

end Descent

namespace Descent
open Plane Monodromy
variable {k A : Type} [Field k] [CommRing A] {σ : k →+* k}

lemma diagrams (hc : Cycles σ) (α : k →+* A) (hf : α.FiniteType) (x : Base k ⟶ Base A)
    (hx : x ≫ spec α = 𝟙 _) {V : Scheme.{0}} [CompactSpace V]
    (p : V ⟶ Base k) [LocallyOfFiniteType p] (i : Base A ⟶ V) (hi : i ≫ p = spec α)
    (P : End (Base A) → Prop) (hP : ∀ τ : A →+* A, Cycles τ → Often fun m => P (action τ ^ m)) :
    ∃ (n : ℕ) (_ : 0 < n) (a : End (Base A)) (b : End V),
      Model (σ^n) p b ∧ x ≫ a = action (σ^n) ≫ x ∧ a ≫ i = i ≫ b ∧ P a := by
  obtain ⟨d,hd,⟨τ,hτ⟩,b,hb⟩ := ((lift hc α hf).and (models hc p)).choose
  have hc' := hc.pow d
  have ha := (chart α hf hτ).model
  have h₀ := (base_chart hc').model.natural ha hc' x hx
  have h₁ := ha.natural hb hc' i hi
  obtain ⟨m,hm,⟨h₀,h₁⟩,h₂⟩ := ((h₀.and h₁).and (hP τ hτ.1)).choose
  refine ⟨d*m,Nat.mul_pos hd hm,action τ ^ m,b^m,?_,?_,h₁,h₂⟩
  · rw [pow_mul];exact hb.pow m
  · rw [pow_mul]
    rw [spec_pow] at h₀
    exact h₀.symm

def Bounds (σ : k →+* k) {V : Scheme.{0}} (p : V ⟶ Base k) : Prop :=
  ∀ (d : ℕ) (_ : 0 < d) (b : End V), Model (σ^d) p b →
    ∀ (s : Base k ⟶ V), s ≫ p = 𝟙 _ → ∀ (r : Base k ≅ Base k),
    r.hom = action (σ^d) → ∀ e : s ≫ b = r.hom ≫ s, Bound (route b r e)

lemma get_data [IsAlgClosed k] {V : Scheme.{0}} [CompactSpace V] (q : V ⟶ Base k)
    [LocallyOfFiniteType q] (i : Base (Coord k) ⟶ V) (e : i ≫ q = spec (coeff k))
    (hc : Cycles σ) (h : Bounds σ q) : FiniteData i := by
  obtain ⟨n,hn,a,b,hb,hx,he,hP⟩ := diagrams (k := k) (A := Coord k) (V := V) hc
    (coeff k) (coeff_type k) (corner k 1) (by exact rational k) q i (by exact e)
    (fun t => (bridge k 1).Preserves t) (fun _ ht => keep k ht)
  have hr : IsIso (action (σ^n)) := iso_of_cycles (hc.pow n)
  let r := asIso (action (σ^n))
  have hy : (corner k 1 ≫ i) ≫ q = 𝟙 _ := by rw [Category.assoc,e,rational]
  have h₀ : corner k 1 ≫ a = r.hom ≫ corner k 1 := hx
  have h₁ := square h₀ he
  exact ⟨a,b,r,h₀,he,hP,hb.orbits (hc.pow n) hy r rfl h₁,h n hn b hb _ hy r rfl h₁⟩

theorem reduce_lang (h : Lang) : Finiteness Ground := by
  intro V hv p hp i hi
  have hs := smooth_plane Ground
  let q := p ≫ structureMap Ground
  have hq : Smooth q := inferInstance
  have e : i ≫ q = spec (coeff Ground) := by
    unfold q
    rw [← Category.assoc,hi,over_coeff]
  exact get_data q i e base_cycles (h V hv q hq)

theorem via_lang (h : Lang) : ¬ (type_of% @OMA.S_mo_230432.main.{0}) :=
  from_finiteness (reduce_lang h)

end Descent
end GraphTower
end

/-! # Restriction of finite monodromy to one open chart
For an étale scheme over a factorial affine base, each point has a unique
irreducible component locally. Use standard étale coordinates, choose a prime
factor and use the derivative to exclude all other branches. Refine transport
along specializations through a prescribed common cover. -/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.S_mo_230432
noncomputable section
namespace GraphTower

namespace Branch
open PrimeSpectrum Polynomial
variable {R : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]

omit [IsDomain R] in
lemma factor (P : Ideal R) [hp : P.IsPrime] (x : R) (hx : x ≠ 0) (h : x ∈ P) :
    ∃ q, Prime q ∧ q ∈ P ∧ q ∣ x := by
  induction x using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hx rfl).elim
  | h₂ x hu => exact (hp.ne_top (P.eq_top_of_isUnit_mem h hu)).elim
  | h₃ a p ha hpr ih =>
    rcases hp.mem_or_mem h with h|h
    · exact ⟨p,hpr,h,dvd_mul_right _ _⟩
    · obtain ⟨q,hq,e,h⟩ := ih ha h
      exact ⟨q,hq,e,h.trans (dvd_mul_left _ _)⟩

lemma minimal (P : StandardEtalePair R) (x : PrimeSpectrum (Polynomial R))
    (hx : P.f ∈ x.asIdeal) (hg : P.g ∉ x.asIdeal) :
    ∃ z : PrimeSpectrum (Polynomial R), P.f ∈ z.asIdeal ∧ P.g ∉ z.asIdeal ∧
      ∀ y : PrimeSpectrum (Polynomial R), y ≤ x → P.f ∈ y.asIdeal → z ≤ y := by
  obtain ⟨q,hq,hqx,d,hd⟩ := factor x.asIdeal P.f P.monic_f.ne_zero hx
  have hdx : d ∉ x.asIdeal := by
    intro h
    obtain ⟨a,b,n,e⟩ := P.cond
    apply hg
    apply x.isPrime.mem_of_pow_mem n
    rw [← e]
    apply Ideal.add_mem _ _ (Ideal.mul_mem_right _ _ hx)
    apply Ideal.mul_mem_right
    rw [hd,derivative_mul]
    exact x.asIdeal.add_mem (x.asIdeal.mul_mem_left _ h) (x.asIdeal.mul_mem_right _ hqx)
  refine ⟨⟨Ideal.span {q},(Ideal.span_singleton_prime hq.ne_zero).mpr hq⟩,
    Ideal.mem_span_singleton.mpr ⟨d,hd⟩,fun e => hg ((Ideal.span_singleton_le_iff_mem x.asIdeal).mpr hqx e),?_⟩
  intro y hy e
  rw [hd] at e
  apply (PrimeSpectrum.asIdeal_le_asIdeal _ _).mp
  exact (Ideal.span_singleton_le_iff_mem y.asIdeal).mpr ((y.isPrime.mem_or_mem e).resolve_right
    (fun h => hdx ((PrimeSpectrum.asIdeal_le_asIdeal _ _).mpr hy h)))

end Branch

namespace Branch
open PrimeSpectrum Polynomial
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def Rooted (x : X) : Prop := ∃ z : X, ∀ y : X, y ⤳ x → z ⤳ y

lemma transport (f : Y → X) (hf : Topology.IsOpenEmbedding f) {y : Y} (hy : Rooted y) :
    Rooted (f y) := by
  obtain ⟨u,hu⟩ := hy
  refine ⟨f u,?_⟩
  intro x h
  obtain ⟨z,rfl⟩ := h.mem_open hf.isOpen_range (Set.mem_range_self y)
  exact (hu z (hf.isInducing.specializes_iff.mp h)).map hf.continuous

variable {R S : Type} [CommRing R] [CommRing S] [IsDomain R] [UniqueFactorizationMonoid R]

lemma via_embedding (P : StandardEtalePair R) (f : X → PrimeSpectrum (Polynomial R))
    (hf : Topology.IsInducing f)
    (hr : ∀ z : PrimeSpectrum (Polynomial R), z ∈ Set.range f ↔
      P.f ∈ z.asIdeal ∧ P.g ∉ z.asIdeal) (x : X) : Rooted x := by
  obtain ⟨hx,hg⟩ := (hr _).mp (Set.mem_range_self x)
  obtain ⟨z,hz,hz',he⟩ := minimal P (f x) hx hg
  obtain ⟨w,rfl⟩ := (hr z).mpr ⟨hz,hz'⟩
  refine ⟨w,fun y hy => hf.specializes_iff.mp ((le_iff_specializes _ _).mp ?_)⟩
  exact he _ ((le_iff_specializes _ _).mpr (hy.map hf.continuous))
    ((hr _).mp (Set.mem_range_self y)).1

lemma pair (P : StandardEtalePair R) (x : PrimeSpectrum P.Ring) : Rooted x := by
  let a := AdjoinRoot.mk P.f
  let r := a P.g
  let L := Localization.Away r
  let b := algebraMap (AdjoinRoot P.f) L
  let h := homeomorphOfRingEquiv P.equivAwayAdjoinRoot.toRingEquiv
  suffices H : Rooted (h x) from by
    simpa only [Homeomorph.symm_apply_apply] using transport _ h.symm.isOpenEmbedding H
  apply via_embedding P (comap a ∘ comap b)
    ((isClosedEmbedding_comap_of_surjective _ a AdjoinRoot.mk_surjective).isInducing.comp
      (localization_away_isOpenEmbedding L r).isInducing)
  intro z
  rw [Set.range_comp,show Set.range (comap b) = _ from localization_away_comap_range L r]
  constructor
  · rintro ⟨w,hw,rfl⟩
    refine ⟨?_,hw⟩
    change AdjoinRoot.mk P.f P.f ∈ w.asIdeal
    rw [AdjoinRoot.mk_self];exact w.asIdeal.zero_mem
  · rintro ⟨hf,hg⟩
    have hz : z ∈ Set.range (comap a) := by
      rw [range_comap_of_surjective _ _ AdjoinRoot.mk_surjective,mem_zeroLocus]
      intro v hv
      exact z.asIdeal.mem_of_dvd (AdjoinRoot.mk_eq_zero.mp (RingHom.mem_ker.mp hv)) hf
    obtain ⟨w,rfl⟩ := hz
    exact ⟨w,hg,rfl⟩

end Branch

namespace Branch
open PrimeSpectrum
variable {R S : Type} [CommRing R] [CommRing S] [IsDomain R] [UniqueFactorizationMonoid R]

lemma standard (R : Type) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [Algebra R S] [Algebra.IsStandardEtale R S] (x : PrimeSpectrum S) : Rooted x := by
  obtain ⟨P⟩ := (inferInstance : Nonempty (StandardEtalePresentation R S))
  let e := homeomorphOfRingEquiv P.equivRing.toRingEquiv
  simpa only [Homeomorph.symm_apply_apply] using
    transport _ e.symm.isOpenEmbedding (pair P.P (e x))

lemma etale (R : Type) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [Algebra R S] [Algebra.Etale R S] (x : PrimeSpectrum S) : Rooted x := by
  obtain ⟨f,hf,h⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := R) x.asIdeal
  let L := Localization.Away f
  have hx : x ∈ Set.range (comap (algebraMap S L)) := by
    rw [localization_away_comap_range L f];exact hf
  obtain ⟨y,rfl⟩ := hx
  exact transport _ (localization_away_isOpenEmbedding L f) (standard R y)

lemma spec_case {A : CommRingCat.{0}} (g : Spec A ⟶ Base R) [hg : Etale g] (x : Spec A) :
    Rooted x := by
  obtain ⟨φ,rfl⟩ := Spec.map_surjective g
  let _ : Algebra R A := φ.hom.toAlgebra
  let _ : Algebra.Etale R A := RingHom.etale_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Etale)).mp hg)
  exact etale R (show PrimeSpectrum A from x)

theorem scheme {X : Scheme.{0}} (p : X ⟶ Base R) [Etale p] (x : X) : Rooted x := by
  obtain ⟨i,y,rfl⟩ := X.affineCover.exists_eq x
  have h : Etale (X.affineCover.f i ≫ p) := inferInstance
  exact transport _ (X.affineCover.f i).isOpenEmbedding (@spec_case R _ _ _ _ _ h y)

end Branch

namespace Branch
open TopologicalSpace
variable {X : Type} [TopologicalSpace X] [QuasiSober X] [T0Space X] [NoetherianSpace X]

lemma neighbourhood (h : ∀ x : X, Rooted x) (x : X) :
    ∃ z : X, z ⤳ x ∧ IsClopen (closure {z}) := by
  obtain ⟨z,hz⟩ := h x
  have hx : z ⤳ x := hz x (by rfl)
  refine ⟨z,hx,isClosed_closure,?_⟩
  have H (a b : X) (ha : z ⤳ b) (hb : a ⤳ b) : z ⤳ a := by
    obtain ⟨q,hq⟩ := h b
    exact (hz q ((hq z ha).trans hx)).trans (hq a hb)
  have hf : (genericPoints X).Finite :=
    genericPoints.finite NoetherianSpace.finite_irreducibleComponents
  let S := genericPoints X \ closure {z}
  have e : (closure {z})ᶜ = ⋃ a ∈ S, closure {a} := by
    ext y
    constructor
    · intro hy
      have hc : y ∈ closure (⋃ a ∈ genericPoints X, ({a} : Set X)) := by
        simpa only [Set.biUnion_of_singleton, genericPoints.closure] using Set.mem_univ y
      rw [hf.closure_biUnion] at hc
      obtain ⟨a,ha,h⟩ := Set.mem_iUnion₂.mp hc
      exact Set.mem_iUnion₂.mpr ⟨a,⟨ha,fun e => hy (closure_minimal
        (Set.singleton_subset_iff.mpr e) isClosed_closure h)⟩,h⟩
    · intro hy
      obtain ⟨a,ha,h⟩ := Set.mem_iUnion₂.mp hy
      exact fun e => ha.2 (specializes_iff_mem_closure.mp
        (H a y (specializes_iff_mem_closure.mpr e) (specializes_iff_mem_closure.mpr h)))
  rw [← isClosed_compl_iff,e]
  exact (hf.sdiff (t := closure {z})).isClosed_biUnion (fun _ _ => isClosed_closure)

end Branch

namespace Monodromy.WithSpan
open Comparison GraphTower.Path Filter
open scoped Classical
variable {X : Scheme.{0}} {K L : Type} [Field K] [Field L] [IsAlgClosed K] [IsAlgClosed L]
variable {s : Base L ⟶ X} {t : Base K ⟶ X}

lemma refine (A : Span s t) (J : Finset (Cover X)) :
    ∃ B : Span s t, A.Refines B ∧ ∀ Y ∈ J, B.Realizes Y.V := by
  induction J using Finset.induction_on with
  | empty => exact ⟨A,⟨𝟙 _,Category.id_comp _,Category.comp_id _,Category.comp_id _⟩,by simp⟩
  | @insert Y J _ ih =>
    obtain ⟨B,hB,h⟩ := ih
    let _ := Y.fin
    let _ := Y.et
    obtain ⟨C,hC,e⟩ := B.finite Y.V
    refine ⟨C,A.trans hB hC,?_⟩
    intro Z hZ
    rcases Finset.mem_insert.mp hZ with rfl|hm
    · exact e
    · intro x
      obtain ⟨z,rfl⟩ := h Z hm x
      obtain ⟨w,hw,_⟩ := B.persist hC z
      exact ⟨w,hw⟩

variable (sp : Span s t)
def systems (J : Finset (Cover X)) : Span s t := (refine sp J).choose

lemma realizes_eventually (Y : Cover X) :
    ∀ᶠ J in (filterOf X : Filter (Finset (Cover X))), (systems sp J).Realizes Y.V := by
  apply Filter.Eventually.filter_mono (Ultrafilter.of_le atTop)
  filter_upwards [eventually_ge_atTop ({Y} : Finset (Cover X))] with J hJ
  exact (refine sp J).choose_spec.2 Y (hJ (Finset.mem_singleton_self Y))
def Together {Y : Cover X} (x : Fib s Y) (y : Fib t Y) : Prop :=
  ∀ᶠ J in (filterOf X : Filter (Finset (Cover X))), Shares (systems sp J) x y

lemma pair_right {Y : Cover X} (x : Fib s Y) : ∃ y : Fib t Y, Together sp x y := by
  apply (Ultrafilter.eventually_exists_iff (f := filterOf X)
    (P := fun y J => Shares (systems sp J) x y)).mp
  filter_upwards [realizes_eventually sp Y] with J hJ
  obtain ⟨z,e⟩ := hJ x
  exact ⟨_,z,e,rfl⟩

lemma pair_left {Y : Cover X} (y : Fib t Y) : ∃ x : Fib s Y, Together sp x y := by
  let _ := Y.fin
  let _ := Y.et
  apply (Ultrafilter.eventually_exists_iff (f := filterOf X)
    (P := fun x J => Shares (systems sp J) x y)).mp
  filter_upwards [realizes_eventually sp Y] with J hJ
  let A := systems sp J
  obtain ⟨x,rfl⟩ := (A.equiv hJ).surjective y
  exact ⟨x,(hJ x).choose,(hJ x).choose_spec,rfl⟩

lemma eq_iff {Y : Cover X} {x x' : Fib s Y} {y y' : Fib t Y}
    (h : Together sp x y) (h' : Together sp x' y') : x = x' ↔ y = y' := by
  let _ := Y.fin
  let _ := Y.et
  obtain ⟨J,⟨z,rfl,rfl⟩,w,rfl,rfl⟩ := (Filter.Eventually.and h h').exists
  exact (systems sp J).eq_iff _ _

def path (Y : Cover X) : Fib s Y ≃ Fib t Y :=
  Equiv.ofBijective (fun x => (pair_right sp x).choose) (by
    constructor
    · exact fun x y e => (eq_iff sp (pair_right sp x).choose_spec
        (pair_right sp y).choose_spec).mpr e
    · intro y
      obtain ⟨x,h⟩ := pair_left sp y
      exact ⟨x,(eq_iff sp (pair_right sp x).choose_spec h).mp rfl⟩)

lemma together (Y : Cover X) (x : Fib s Y) : Together sp x (path sp Y x) :=
  (pair_right sp x).choose_spec

theorem path_compatible : Compatible (path sp) := by
  intro Y Z f x y
  let z := f.op s x y
  have h : Together sp z (f.op t (path sp Y x) (path sp Y y)) := by
    unfold Together
    filter_upwards [together sp Y x,together sp Y y] with J hx hy
    obtain ⟨a,ha,ea⟩ := hx
    obtain ⟨b,hb,eb⟩ := hy
    let A := systems sp J
    refine ⟨f.op A.b a b,?_,?_⟩
    · exact (op_pull f _ _ _ A.hu a b).trans (congrArg₂ (f.op s) ha hb)
    · exact (op_pull f _ _ _ A.hv a b).trans (congrArg₂ (f.op t) ea eb)
  exact (eq_iff sp (together sp Z z) h).mp rfl

lemma carries (Y : Cover X) (z : Sections Y.V sp.b) :
    path sp Y (sp.here z) = sp.there z := by
  have he : Together sp (sp.here z) (sp.there z) := by
    filter_upwards with J
    exact sp.persist (refine sp J).choose_spec.1 z
  exact (eq_iff sp (together sp _ _) he).mp rfl

end Monodromy.WithSpan

namespace Monodromy
open GraphTower.Path
variable {X : Scheme.{0}} {K : Type} [Field K] [IsAlgClosed K] {s : Base K ⟶ X}

theorem reach (D : Cover X) (x y : Fib s D) (z : D.V.left)
    (hx : z ⤳ x.val (pt K)) (hy : z ⤳ y.val (pt K)) :
    ∃ g : Aut s, g.val D x = y := by
  let k := D.V.left.residueField z
  let L := AlgebraicClosure k
  let w : Base L ⟶ D.V.left := Spec.map (CommRingCat.ofHom (algebraMap k L)) ≫
    D.V.left.fromSpecResidueField z
  have hw : w (pt L) = z := by
    unfold w
    rw [Scheme.Hom.comp_apply,Scheme.fromSpecResidueField_apply]
  let t := w ≫ D.V.hom
  let A : Span s t := ⟨_,D.V.hom,x.val,w,x.property,rfl,by rw [hw];exact hx⟩
  let B : Span s t := ⟨_,D.V.hom,y.val,w,y.property,rfl,by rw [hw];exact hy⟩
  let a := WithSpan.path A
  let b := WithSpan.path B
  refine ⟨⟨fun Y => (a Y).trans (b Y).symm,
    (WithSpan.path_compatible A).trans (WithSpan.path_compatible B).symm⟩,?_⟩
  apply (b D).injective
  change b D ((b D).symm (a D x)) = b D y
  rw [Equiv.apply_symm_apply]
  let f : Sections D.V D.V.hom := ⟨𝟙 _,Category.id_comp _⟩
  have e₁ : A.here f = x := Subtype.ext (Category.comp_id _)
  have e₂ : B.here f = y := Subtype.ext (Category.comp_id _)
  exact ((congrArg (a D) e₁.symm).trans (WithSpan.carries A D f)).trans
    ((WithSpan.carries B D f).symm.trans (congrArg (b D) e₂))

omit [IsAlgClosed K] in
lemma keeps (D : Cover X) (x : Fib s D) (g : Aut s) {W : Set D.V.left} (hw : IsClopen W)
    (hx : x.val (pt K) ∈ W) : (g.val D x).val (pt K) ∈ W := by
  let L : D.V.left.Opens := ⟨W,hw.2⟩
  have hL : IsClosedImmersion L.ι := .of_isPreimmersion _ (by rw [L.range_ι];exact hw.1)
  have hd := D.fin
  have hd' := D.et
  let E : Cover X := ⟨Over.mk (L.ι ≫ D.V.hom),show IsFinite (L.ι ≫ D.V.hom) from inferInstance,
    show Etale (L.ι ≫ D.V.hom) from inferInstance⟩
  have hx' : Set.range x.val ⊆ Set.range L.ι := by
    rw [L.range_ι]
    rintro _ ⟨a,rfl⟩
    rw [Subsingleton.elim a (pt K)]
    exact hx
  obtain ⟨y,hy⟩ : ∃ y : Base K ⟶ L.toScheme, y ≫ L.ι = x.val :=
    ⟨_,IsOpenImmersion.lift_fac _ _ hx'⟩
  let t : Fib s E := ⟨y,show y ≫ L.ι ≫ D.V.hom = s by rw [← Category.assoc,hy,x.property]⟩
  rw [← natural_map L.ι rfl g t x hy]
  exact ((g.val E t).val (pt K)).property

end Monodromy

namespace Monodromy
variable {X T : Scheme.{0}} (s : T ⟶ X)

def Tested (P : Aut s → Aut s → Prop) : Prop :=
  ∃ (D : Cover X) (x : Fib s D), ∀ g h : Aut s, g.val D x = h.val D x → P g h

lemma merge {P Q : Aut s → Aut s → Prop} (a : Tested s P) (b : Tested s Q) :
    Tested s fun g h => P g h ∧ Q g h := by
  obtain ⟨A,x,hx⟩ := a
  obtain ⟨B,y,hy⟩ := b
  let _ := A.fin
  let _ := A.et
  let _ := B.fin
  let _ := B.et
  let p := pullback.fst A.V.hom B.V.hom
  let q := pullback.snd A.V.hom B.V.hom
  let r := p ≫ A.V.hom
  let D : Cover X := ⟨Over.mk r,show IsFinite r from inferInstance,show Etale r from inferInstance⟩
  let t := pullback.lift x.val y.val (x.property.trans y.property.symm)
  have hp : t ≫ p = x.val := pullback.lift_fst _ _ _
  have hq : t ≫ q = y.val := pullback.lift_snd _ _ _
  let z : Fib s D := ⟨t,show t ≫ p ≫ A.V.hom = s by rw [← Category.assoc,hp,x.property]⟩
  refine ⟨D,z,fun g h e => ⟨hx _ _ (Subtype.ext ?_),hy _ _ (Subtype.ext ?_)⟩⟩
  · rw [← natural_map p rfl g z x hp,← natural_map p rfl h z x hp,e]
  · rw [← natural_map q pullback.condition.symm g z y hq,
      ← natural_map q pullback.condition.symm h z y hq,e]

lemma all_tests {ι : Type*} [Finite ι] {P : ι → Aut s → Aut s → Prop}
    (h : ∀ i, Tested s (P i)) : Tested s fun g w => ∀ i, P i g w := by
  classical
  suffices H : ∀ L : Set ι, L.Finite → Tested s fun g w => ∀ i ∈ L, P i g w by
    simpa only [Set.mem_univ,forall_true_left] using H _ Set.finite_univ
  intro L hL
  induction L, hL using Set.Finite.induction_on with
  | empty =>
    let D : Cover X := ⟨Over.mk (𝟙 X),show IsFinite (𝟙 X) from inferInstance,
      show Etale (𝟙 X) from inferInstance⟩
    exact ⟨D,⟨s,Category.comp_id _⟩,by simp⟩
  | @insert i S hi hs ih =>
    obtain ⟨D,x,hx⟩ := merge s (h i) ih
    refine ⟨D,x,fun g w e j hj => ?_⟩
    rcases Set.mem_insert_iff.mp hj with rfl|h'
    · exact (hx g w e).1
    · exact (hx g w e).2 j h'

lemma test_set (L : Finset (Cover X)) [∀ Y : Cover X, Finite (Fib s Y)] :
    Tested s fun g w => ∀ Y ∈ L, g.val Y = w.val Y := by
  have h : Tested s fun g w => ∀ Y : ↥L, ∀ x : Fib s Y.val, g.val Y.val x = w.val Y.val x :=
    all_tests s (fun Y => all_tests s fun x => ⟨Y.val,x,fun _ _ e => e⟩)
  obtain ⟨D,x,hx⟩ := h
  exact ⟨D,x,fun g w e Y hy => Equiv.ext (hx g w e ⟨Y,hy⟩)⟩

end Monodromy

namespace Monodromy
open GraphTower.Path Branch
variable {X U : Scheme.{0}} {K : Type} [Field K] [IsAlgClosed K] (j : U ⟶ X) [IsOpenImmersion j]
    (s : Base K ⟶ U)

lemma on_fibre (D : Cover X) (x y : Fib (s ≫ j) D) (z : D.V.left)
    (hx : z ⤳ x.val (pt K)) (hy : z ⤳ y.val (pt K)) :
    ∃ g : Aut s, (push j s g).val D x = y := by
  let E := Monodromy.change j D
  let p := (cartesian j D).i
  have hi : IsOpenImmersion p := show IsOpenImmersion (pullback.fst D.V.hom j) from inferInstance
  let a := (fiberMap j D s).symm x
  let b := (fiberMap j D s).symm y
  have ea : a.val ≫ p = x.val := congrArg Subtype.val ((fiberMap j D s).apply_symm_apply x)
  have eb : b.val ≫ p = y.val := congrArg Subtype.val ((fiberMap j D s).apply_symm_apply y)
  rw [← ea] at hx
  change z ⤳ p (a.val (pt K)) at hx
  rw [← eb] at hy
  change z ⤳ p (b.val (pt K)) at hy
  obtain ⟨t,rfl⟩ := hx.mem_open p.isOpenEmbedding.isOpen_range (Set.mem_range_self _)
  obtain ⟨g,hg⟩ := reach E a b t (p.isOpenEmbedding.isInducing.specializes_iff.mp hx)
    (p.isOpenEmbedding.isInducing.specializes_iff.mp hy)
  refine ⟨g,?_⟩
  change fiberMap j D s (g.val E a) = _
  rw [hg];exact (fiberMap j D s).apply_symm_apply y

variable {R : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]

lemma dense_at [CompactSpace X] [IsNoetherianRing R]
    (p : X ⟶ Base R) [Etale p] (D : Cover X) (x : Fib (s ≫ j) D) (g : Aut (s ≫ j)) :
    ∃ w : Aut s, (push j s w).val D x = g.val D x := by
  have hd := D.fin
  have hd' := D.et
  let q := D.V.hom ≫ p
  have hN : AlgebraicGeometry.IsNoetherian D.V.left :=
    (isNoetherian_iff _).mpr ⟨LocallyOfFiniteType.isLocallyNoetherian q,
      QuasiCompact.compactSpace_of_compactSpace D.V.hom⟩
  obtain ⟨z,hz,hc⟩ := neighbourhood (scheme q) (x.val (pt K))
  exact on_fibre j s D x _ z hz (specializes_iff_mem_closure.mpr
    (keeps D x g hc (specializes_iff_mem_closure.mp hz)))

end Monodromy

namespace Monodromy
variable {X U : Scheme.{0}} {K : Type} [Field K] [IsAlgClosed K] (j : U ⟶ X) [IsOpenImmersion j]
    (s : Base K ⟶ U) {R : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [IsNoetherianRing R] [CompactSpace X]

omit [IsAlgClosed K] [IsOpenImmersion j] [CompactSpace X] in
lemma disc_push {A : Type} (f : Aut (s ≫ j) → A) (hf : Disc (s := s ≫ j) f) :
    Disc (s := s) (fun g => f (push j s g)) := by
  classical
  obtain ⟨L,hL⟩ := hf
  refine ⟨L.image (Monodromy.change j),fun g h e => hL _ _ ?_⟩
  intro Y hY
  have H := e (Monodromy.change j Y) (Finset.mem_image.mpr ⟨_,hY,rfl⟩)
  change act j s g Y = act j s h Y
  rw [act,act,H]

lemma onto_discrete (p : X ⟶ Base R) [Etale p] {A : Type} (f : Aut (s ≫ j) → A)
    (hf : Disc (s := s ≫ j) f) (hg : Function.Surjective f) :
    Function.Surjective (fun g => f (push j s g)) := by
  obtain ⟨L,hL⟩ := hf
  obtain ⟨D,x,hx⟩ := test_set (s ≫ j) L
  intro z
  obtain ⟨g,rfl⟩ := hg z
  obtain ⟨w,hw⟩ := dense_at j s p D x g
  exact ⟨w,hL _ _ (hx _ _ hw)⟩

theorem bound_open (p : X ⟶ Base R) [Etale p] {a : U ⟶ U} {b : X ⟶ X} {r : Base K ≅ Base K}
    (e : s ≫ a = r.hom ≫ s) (h : a ≫ j = j ≫ b) (ha : Bound (route a r e)) :
    Bound (route b r (square e h)) := by
  obtain ⟨N,hN⟩ := ha
  refine ⟨N,?_⟩
  intro A _ _ f hs hd ht he
  refine hN A (f.comp (push j s)) (onto_discrete j s p f hd hs) (disc_push _ _ f hd) ht ?_
  intro g
  exact (congrArg f (natural_route e h g).symm).trans (he _)

end Monodromy

namespace Descent
open Monodromy Plane
variable {k : Type} [Field k] [IsAlgClosed k] {σ : k →+* k}

def AffineBound (σ : k →+* k) : Prop :=
  ∀ (V : Scheme.{0}) (p : V ⟶ Base (Plane.Ring k)), Etale p →
  ∀ (d : ℕ) (_ : 0 < d) (b : End V), Chart (σ^d) (p ≫ structureMap k) b →
  ∀ (s : Base k ⟶ V), s ≫ p ≫ structureMap k = 𝟙 _ → ∀ (r : Base k ≅ Base k),
    r.hom = action (σ^d) → ∀ e : s ≫ b = r.hom ≫ s, Bound (route b r e)

lemma from_chart (h : AffineBound σ) {V U : Scheme.{0}} [CompactSpace V]
    (p : V ⟶ Base (Plane.Ring k)) [Etale p] {s : Base k ⟶ V}
    (hs : s ≫ p ≫ structureMap k = 𝟙 _) (d : ℕ) (hd : 0 < d)
    (r : Base k ≅ Base k) (hr : r.hom = action (σ^d))
    {b : End V} (e : s ≫ b = r.hom ≫ s)
    (j : U ⟶ V) [IsOpenImmersion j] {a : End U} (ha : Chart (σ^d) (j ≫ p ≫ structureMap k) a)
    (he : a ≫ j = j ≫ b) (t : Base k ⟶ U) (ht : t ≫ j = s) :
    Bound (route b r e) := by
  subst s
  have h₀ : t ≫ a = r.hom ≫ t := by
    apply (cancel_mono j).mp
    rw [Category.assoc,he,← Category.assoc,e,Category.assoc]
  have hc : Chart (σ^d) ((j ≫ p) ≫ structureMap k) a := by rw [Category.assoc];exact ha
  have ht' : t ≫ (j ≫ p) ≫ structureMap k = 𝟙 _ := by rw [Category.assoc,← Category.assoc];exact hs
  have hb := h _ (j ≫ p) inferInstance d hd a hc t ht' r hr h₀
  exact bound_open j t p h₀ he hb

lemma affine_suffices (h : AffineBound σ) {V : Scheme.{0}} [CompactSpace V]
    (p : V ⟶ Base (Plane.Ring k)) [Etale p] : Bounds σ (p ≫ structureMap k) := by
  intro d hd b hb s hs r hr e
  obtain ⟨U,hU,hb⟩ := hb
  obtain ⟨i,y,hy⟩ := U.exists_eq (s (GraphTower.Path.pt k))
  obtain ⟨a,ha,he⟩ := hb i
  have hx : Set.range s ⊆ Set.range (U.f i) := by
    rintro _ ⟨x,rfl⟩
    rw [Subsingleton.elim x (GraphTower.Path.pt k)]
    exact ⟨y,hy⟩
  exact from_chart h p hs d hd r hr e (U.f i) ha he _ (IsOpenImmersion.lift_fac _ _ hx)

lemma finite_of_affine (hc : Cycles σ) (h : AffineBound σ) : Finiteness k := by
  intro V hv p hp i hi
  have hs := smooth_plane k
  have e : i ≫ p ≫ structureMap k = spec (coeff k) := by rw [← Category.assoc,hi,over_coeff]
  exact get_data _ i e hc (affine_suffices h p)

theorem via_affine (h : AffineBound sigma) : ¬ (type_of% @OMA.S_mo_230432.main.{0}) :=
  from_finiteness (finite_of_affine base_cycles h)

end Descent
end GraphTower
end

/-! # Passage to the irreducible component through the chosen point -/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.S_mo_230432
noncomputable section
namespace GraphTower

namespace Descent
variable {k : Type} [Field k] {σ : k →+* k}
    {X U : Scheme.{0}} {p : X ⟶ Base k} {a : End U} {b : End X}

lemma Chart.restrict (hb : Chart σ p b) (j : U ⟶ X) [IsClosedImmersion j]
    (h : a ≫ j = j ≫ b) : Chart σ (j ≫ p) a := by
  obtain ⟨A,i,α,τ,hf,ht,rfl,eb⟩ := hb
  obtain ⟨I,e,H⟩ := IsClosedImmersion.Spec_iff.mp (show IsClosedImmersion (j ≫ i.hom) from
    inferInstance)
  let B := CommRingCat.of (A ⧸ I)
  let q : A →+* B := Ideal.Quotient.mk I
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  obtain ⟨φ,hφ⟩ := Spec.map_surjective (e.inv ≫ a ≫ e.hom)
  have he : a ≫ e.hom = e.hom ≫ Spec.map φ := by rw [hφ,e.hom_inv_id_assoc]
  have e' : Spec.map φ ≫ spec q = spec q ≫ action τ := by
    apply (cancel_epi e.hom).mp
    rw [← Category.assoc,← he,Category.assoc,← Category.assoc e.hom]
    change a ≫ e.hom ≫ spec q = (e.hom ≫ spec q) ≫ action τ
    change j ≫ i.hom = e.hom ≫ spec q at H
    rw [← H,← Category.assoc,h,Category.assoc,eb,Category.assoc]
  have Hφ (x) : φ.hom (q x) = q (τ x) := by
    unfold action spec at e'
    rw [← Spec.map_comp,← Spec.map_comp] at e'
    exact ConcreteCategory.congr_hom (Spec.map_injective e') x
  refine ⟨B,e,q.comp α,φ.hom,(RingHom.FiniteType.of_surjective q hq).comp hf,⟨?_,?_⟩,?_,he⟩
  · intro y
    obtain ⟨x,rfl⟩ := hq y
    exact (ht.1 x).mono fun m hm => (powers Hφ m x).trans (congrArg q hm)
  · intro x
    exact (Hφ (α x)).trans (congrArg q (ht.2 x))
  · rw [← Category.assoc,H,Category.assoc]
    unfold spec
    rw [← Spec.map_comp,CommRingCat.ofHom_comp]

end Descent

namespace Branch
variable {X : Scheme.{0}} {K : Type} [Field K] {s : Base K ⟶ X}
   {a : X ⟶ X} {r : Base K ≅ Base K}

lemma stable {z : X} (hz : z ⤳ s (GraphTower.Path.pt K)) (hc : IsClopen (closure {z}))
    (e : s ≫ a = r.hom ≫ s) : ∀ x ∈ closure {z}, a x ∈ closure {z} := by
  have he : a (s (GraphTower.Path.pt K)) = s (GraphTower.Path.pt K) := by
    rw [← Scheme.Hom.comp_apply,e,Scheme.Hom.comp_apply,Subsingleton.elim (r.hom _) _]
  have h : a z ∈ closure {z} :=
    (hz.map a.continuous).mem_open hc.2 (by rw [he];exact specializes_iff_mem_closure.mp hz)
  exact fun _ hx => ((specializes_iff_mem_closure.mpr hx).map a.continuous).mem_closed hc.1 h

lemma part (h : ∀ x : X, Rooted x) [TopologicalSpace.NoetherianSpace X] (e : s ≫ a = r.hom ≫ s) :
    ∃ (U : Scheme.{0}) (j : U ⟶ X) (b : End U) (t : Base K ⟶ U),
      IrreducibleSpace U ∧ IsOpenImmersion j ∧ IsClosedImmersion j ∧
      b ≫ j = j ≫ a ∧ t ≫ j = s := by
  obtain ⟨z,hz,hc⟩ := neighbourhood h (s (GraphTower.Path.pt K))
  let L : X.Opens := ⟨_,hc.2⟩
  have hc' : IsClosedImmersion L.ι := .of_isPreimmersion _ (by rw [L.range_ι];exact hc.1)
  have hm : Set.range (L.ι ≫ a) ⊆ Set.range L.ι := by
    rw [L.range_ι]
    rintro _ ⟨x,rfl⟩
    exact stable hz hc e _ x.property
  have hs : Set.range s ⊆ Set.range L.ι := by
    rw [L.range_ι]
    rintro _ ⟨x,rfl⟩
    rw [Subsingleton.elim x (GraphTower.Path.pt K)]
    exact specializes_iff_mem_closure.mp hz
  refine ⟨_,L.ι,IsOpenImmersion.lift _ _ hm,IsOpenImmersion.lift _ _ hs,?_,
    inferInstance,hc',IsOpenImmersion.lift_fac _ _ hm,IsOpenImmersion.lift_fac _ _ hs⟩
  exact isIrreducible_iff_irreducibleSpace.mp (IsIrreducible.closure (isIrreducible_singleton (x := z)))

end Branch

namespace Descent
open Monodromy Plane
variable {k : Type} [Field k] [IsAlgClosed k] {σ : k →+* k}

/-- The remaining finiteness input, now only on smooth irreducible affines. -/
def IntegralBound (σ : k →+* k) : Prop :=
  ∀ (V : Scheme.{0}) (_ : IrreducibleSpace V) (p : V ⟶ Base (Plane.Ring k)), Etale p →
  ∀ (d : ℕ) (_ : 0 < d) (b : End V), Chart (σ^d) (p ≫ structureMap k) b →
  ∀ (s : Base k ⟶ V), s ≫ p ≫ structureMap k = 𝟙 _ → ∀ (r : Base k ≅ Base k),
    r.hom = action (σ^d) → ∀ e : s ≫ b = r.hom ≫ s, Bound (route b r e)

lemma affine_of_integral (h : IntegralBound σ) : AffineBound σ := by
  intro V p hp d hd b hb s hs r hr e
  have hc := hb.compact
  have hft := hb.finite_type
  have hn := noeth (p ≫ structureMap k)
  obtain ⟨U,j,a,t,hi,hj,hc',he,ht⟩ := Branch.part (Branch.scheme p) e
  subst s
  have ha : Chart (σ^d) ((j ≫ p) ≫ structureMap k) a := by
    rw [Category.assoc]
    exact hb.restrict j he
  have h₀ : t ≫ a = r.hom ≫ t := by
    apply (cancel_mono j).mp
    rw [Category.assoc,he,← Category.assoc,e,Category.assoc]
  have ht' : t ≫ (j ≫ p) ≫ structureMap k = 𝟙 _ := by rw [Category.assoc,← Category.assoc];exact hs
  exact bound_open j t p h₀ he (h U hi _ inferInstance d hd a ha t ht' r hr h₀)

theorem via_integral (h : IntegralBound sigma) : ¬ (type_of% @OMA.S_mo_230432.main.{0}) :=
  via_affine (affine_of_integral h)

end Descent
end GraphTower
end

/-! # Reduction to the finite-field arithmetic theorem in standard affine coordinates
Take a power of Frobenius fixing a finite set of algebra generators.
The only remaining input concerns continuous invariant finite abelian 3-quotients
for the spectrum of a smooth algebra over the algebraic closure of F₂. -/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.S_mo_230432
noncomputable section
namespace GraphTower

namespace Descent
open Monodromy
variable {k A : Type} [Field k] [CommRing A] {σ : k →+* k}

/-- A finite set of algebra generators fixed individually by the field action. -/
def FixedGenerators (α : k →+* A) (τ : A →+* A) : Prop :=
  let _ := α.toAlgebra
  ∃ S : Finset A, Algebra.adjoin k (S : Set A) = ⊤ ∧ ∀ x ∈ S, τ x = x

lemma generators {α : k →+* A} (hf : α.FiniteType) {τ : A →+* A} (h : Cycles τ) :
    ∃ d : ℕ, 0 < d ∧ FixedGenerators α (τ^d) := by
  let _ := α.toAlgebra
  obtain ⟨S,hS⟩ := (RingHom.finiteType_algebraMap.mp hf).out
  obtain ⟨d,hd,h⟩ := (Often.all fun i : ↥S => h i.val).choose
  exact ⟨d,hd,S,hS,fun x hx => h ⟨x,hx⟩⟩

variable {X : Scheme.{0}} {s : Base k ⟶ X} (b : End X) (r : End (Base k)) [IsIso r]
  (e : s ≫ b = r ≫ s)

include e in
lemma pass_power (m : ℕ) (v : Base k ≅ Base k) (hv : v.hom = r ^ m)
    (he : s ≫ (b^m) = v.hom ≫ s) (h : Bound (route (b^m) v he)) :
    Bound (route b (asIso r) e) := by
  have eq (g : Monodromy.Aut s) :
      route (b^m) v he g = (route b (asIso r) e)^[m] g := by
    have hu := related (r := r) (b := b) e g m
    rw [← hv] at hu
    exact Related.unique he (route_related _ _ _ _) hu
  obtain ⟨N,hN⟩ := h
  refine ⟨N,?_⟩
  intro A _ _ f hf ht hg h
  apply hN A f hf ht hg
  intro g
  rw [eq]
  suffices ∀ n : ℕ, f ((route b (asIso r) e)^[n] g) = f g from this m
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',h,ih]

end Descent

namespace Descent
open Monodromy Plane
variable {k A : Type} [Field k] [CommRing A] {σ : k →+* k}

/-- The arithmetic input on a smooth affine algebra. No descent, gluing, infinite
local systems, or choice of a subscheme is involved in this statement. -/
def Arithmetic (σ : k →+* k) : Prop :=
  ∀ (A : Type) [CommRing A] [IrreducibleSpace (PrimeSpectrum A)] (α : k →+* A),
    α.Smooth → ∀ (d : ℕ), 0 < d → ∀ (τ : A →+* A), FixedGenerators α τ →
    (∀ x, τ (α x) = α ((σ^d) x)) → ∀ (s : Base k ⟶ Base A), s ≫ spec α = 𝟙 _ →
    ∀ (r : Base k ≅ Base k), r.hom = action (σ^d) →
    ∀ e : s ≫ action τ = r.hom ≫ s, Bound (route (action τ) r e)

lemma apply_arithmetic (h : Arithmetic σ) (hc : Cycles σ)
    [IrreducibleSpace (PrimeSpectrum A)] {α : k →+* A} (hf : α.FiniteType) (ha : α.Smooth)
    (d : ℕ) (hd : 0 < d) {τ : A →+* A} (ht : Lies (σ^d) α τ) (s : Base k ⟶ Base A)
    (hs : s ≫ spec α = 𝟙 _) (r : Base k ≅ Base k) (hr : r.hom = action (σ^d))
    (e : s ≫ action τ = r.hom ≫ s) : Bound (route (action τ) r e) := by
  obtain ⟨m,hm,hm'⟩ := generators hf ht.1
  have hr' : IsIso (action (σ^d)) := iso_of_cycles (hc.pow d)
  have he : r = asIso (action (σ^d)) := Iso.ext hr
  subst r
  have hq : IsIso (action (σ^(d*m))) := iso_of_cycles (hc.pow _)
  let v := asIso (action (σ^(d*m)))
  have hv : v.hom = action (σ^d) ^ m := by
    change action (σ^(d*m)) = _
    rw [pow_mul,spec_pow]
    rfl
  have he' : s ≫ (action τ ^ m) = v.hom ≫ s := by
    rw [hv]
    exact (intertwine (a := action (σ^d)) (b := action τ) e.symm m).symm
  apply pass_power (action τ) (action (σ^d)) e m v hv he'
  have ht' : ∀ x, (τ^m) (α x) = α ((σ^(d*m)) x) := by rw [pow_mul];exact (ht.pow m).2
  revert he'
  rw [spec_pow]
  exact h A α ha (d*m) (Nat.mul_pos hd hm) (τ^m) hm' ht' s hs v rfl

end Descent

namespace Descent
open Plane Monodromy
variable {k : Type} [Field k] [IsAlgClosed k] {σ : k →+* k}

lemma integral_of_arithmetic (h : Arithmetic σ) (hc : Cycles σ) : IntegralBound σ := by
  intro V hi p hp d hd b hb s hs r hr e
  have hV := hb.compact
  obtain ⟨A,i,α,τ,hf,hτ,hi',eb⟩ := hb
  have ha : IrreducibleSpace (PrimeSpectrum A) :=
    i.hom.homeomorph.irreducibleSpace_iff.mp hi
  have H : i.inv ≫ p ≫ structureMap k = spec α := by rw [hi',i.inv_hom_id_assoc]
  have ht := smooth_plane k
  have hα : α.Smooth := (HasRingHomProperty.Spec_iff (P := @Smooth)
      (φ := CommRingCat.ofHom α)).mp (by
    change Smooth (spec α)
    rw [← H]
    infer_instance)
  have he : action τ ≫ i.inv = i.inv ≫ b := by
    apply (cancel_mono i.hom).mp
    erw [Category.assoc,Category.assoc,eb,i.inv_hom_id_assoc,i.inv_hom_id,Category.comp_id]
  let t := s ≫ i.hom
  have hts : t ≫ i.inv = s := by unfold t;rw [Category.assoc,i.hom_inv_id,Category.comp_id]
  have h₀ : t ≫ spec α = 𝟙 _ := by rw [← H,← Category.assoc,hts,hs]
  have h₁ : t ≫ action τ = r.hom ≫ t := by
    unfold t
    rw [Category.assoc,← eb,← Category.assoc,e,Category.assoc]
  have ht' := apply_arithmetic h hc hf hα d hd hτ t h₀ r hr h₁
  have hb := bound_open i.inv t p h₁ he ht'
  revert e
  rw [← hts]
  exact fun _ => hb

theorem via_arithmetic (h : Arithmetic sigma) : ¬ (type_of% @OMA.S_mo_230432.main.{0}) :=
  via_integral (integral_of_arithmetic h base_cycles)

end Descent
end GraphTower
end

/-! # Fixed equations for a finite field model and the Katz–Lang input
The final implication disproof_of_katz is conditional. The arithmetic
assertion KatzLang has not been proved here. -/
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.S_mo_230432
noncomputable section
namespace GraphTower

namespace Descent
open Monodromy
variable {k A : Type} [Field k] [CommRing A] {σ : k →+* k} {α : k →+* A} {τ : A →+* A}

/-- Equations for the model, with linear coordinates chosen so the rational point is
the origin. The relations are fixed coefficient by coefficient. -/
def Equations (ρ : k →+* k) (α : k →+* A) (τ : A →+* A) (x : A →+* k) : Prop :=
  let _ := α.toAlgebra
  ∃ (n : ℕ) (f : MvPolynomial (Fin n) k →ₐ[k] A) (S : Finset (MvPolynomial (Fin n) k)),
    Function.Surjective f ∧ Ideal.span (S : Set _) = RingHom.ker f.toRingHom ∧
    (∀ p ∈ S, MvPolynomial.map ρ p = p) ∧
    (∀ p, τ (f p) = f (MvPolynomial.map ρ p)) ∧ (∀ i, x (f (MvPolynomial.X i)) = 0)

lemma map_coeff {n : ℕ} (ρ : k →+* k) (m : ℕ) (p : MvPolynomial (Fin n) k) :
    MvPolynomial.map (ρ ^ m) p = ((MvPolynomial.map ρ)^m) p := by
  induction m with
  | zero => rw [pow_zero,pow_zero];exact MvPolynomial.map_id _
  | succ m ih =>
    rw [pow_succ',pow_succ']
    change MvPolynomial.map (ρ.comp _) p = MvPolynomial.map ρ _
    rw [← MvPolynomial.map_map,ih]

lemma equations (hc : Cycles σ) (h : FixedGenerators α τ) (e : ∀ c, τ (α c) = α (σ c))
    (x : A →+* k) (hx : ∀ c, x (α c) = c) (hr : ∀ z, x (τ z) = σ (x z)) :
    ∃ m : ℕ, 0 < m ∧ Equations (σ^m) α (τ^m) x := by
  classical
  let _ := α.toAlgebra
  obtain ⟨S,hS,hτ⟩ := h
  let n := Fintype.card ↥S
  let v : Fin n → A := fun i => ((Fintype.equivFin ↥S).symm i).val
  let w : Fin n → A := fun i => v i - α (x (v i))
  have hv (i) : τ (v i) = v i := hτ _ ((Fintype.equivFin ↥S).symm i).property
  have hw (i) : τ (w i) = w i := by
    unfold w
    rw [map_sub,e,← hr,hv]
  let f : MvPolynomial (Fin n) k →ₐ[k] A := MvPolynomial.aeval w
  have hf (i) : f (MvPolynomial.X i) = w i := MvPolynomial.aeval_X w i
  have hs : Function.Surjective f := by
    apply f.range_eq_top.mp
    apply top_unique
    rw [← hS]
    apply Algebra.adjoin_le
    intro y hy
    let i := Fintype.equivFin ↥S ⟨y,hy⟩
    have hi : v i = y := congrArg Subtype.val ((Fintype.equivFin ↥S).symm_apply_apply ⟨y,hy⟩)
    refine ⟨MvPolynomial.X i + MvPolynomial.C (x y),?_⟩
    have ha : f (MvPolynomial.C (x y)) = α (x y) := f.commutes _
    erw [map_add,hf,ha,show w i = y - α (x y) by unfold w;rw [hi],sub_add_cancel]
  have ht (p : MvPolynomial (Fin n) k) : τ (f p) = f (MvPolynomial.map σ p) := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.map_C]
      have hh (a : k) : f (MvPolynomial.C a) = α a := f.commutes _
      rw [hh,hh,e]
    | add p q hp hq => simp only [map_add,hp,hq]
    | mul_X p i hp => rw [map_mul,map_mul,hp,map_mul,MvPolynomial.map_X,map_mul,hf,hw]
  obtain ⟨Z,hZ⟩ := Ideal.fg_of_isNoetherianRing (RingHom.ker f.toRingHom)
  obtain ⟨m,hm,hg⟩ := (Often.all fun p : ↥Z => poly_cycles hc p.val).choose
  refine ⟨m,hm,n,f,Z,hs,hZ,fun p hp => (map_coeff _ _ _).trans (hg ⟨p,hp⟩),?_,?_⟩
  · intro p
    rw [map_coeff]
    exact powers (f := f.toRingHom) ht m p
  · intro i
    rw [hf]
    unfold w
    rw [map_sub,hx,sub_self]

end Descent

namespace Descent
open Monodromy Plane
variable {k A : Type} [Field k] [CommRing A] {σ : k →+* k}

def fieldIso (ρ : k →+* k) (h : Cycles ρ) : Base k ≅ Base k :=
  let _ : IsIso (action ρ) := iso_of_cycles h
  asIso (action ρ)

lemma commutes {x : A →+* k} {τ : A →+* A} (h : Cycles σ)
    (e : ∀ z, x (τ z) = σ (x z)) :
    spec x ≫ action τ = (fieldIso σ h).hom ≫ spec x := by
  change spec x ≫ spec τ = spec σ ≫ spec x
  unfold spec
  rw [← Spec.map_comp,← Spec.map_comp,← CommRingCat.ofHom_comp,← CommRingCat.ofHom_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) (RingHom.ext e)

/-- Special case of Katz–Lang, Theorem 1, via the split exact sequence. The equations
and geometric point descend to the fixed field. -/
def KatzLang : Prop :=
  ∀ (A : Type) [CommRing A] [IrreducibleSpace (PrimeSpectrum A)] (α : Ground →+* A),
    α.Smooth → ∀ (d : ℕ), 0 < d → ∀ (τ : A →+* A) (x : A →+* Ground),
      Equations (sigma^d) α τ x → (∀ c, x (α c) = c) →
      ∀ e : ∀ z, x (τ z) = (sigma^d) (x z),
        Bound (route (action τ) (fieldIso (sigma^d) (base_cycles.pow d))
          (commutes (base_cycles.pow d) e))

lemma arithmetic_of_katz (h : KatzLang) : Arithmetic sigma := by
  intro A _ _ α hα d hd τ hf he s hs r hr e
  obtain ⟨φ,rfl⟩ := Spec.map_surjective s
  let x := φ.hom
  have hx (c) : x (α c) = c := by
    unfold spec at hs
    rw [← Spec.map_comp] at hs
    exact ConcreteCategory.congr_hom (Spec.map_injective (hs.trans (Spec.map_id _).symm)) c
  have hi : IsIso (action (sigma^d)) := iso_of_cycles (base_cycles.pow d)
  have hri : r = asIso (action (sigma^d)) := Iso.ext hr
  subst r
  have ht (z) : x (τ z) = (sigma^d) (x z) := by
    have eq : spec x ≫ spec τ = spec (sigma^d) ≫ spec x := e
    unfold spec at eq
    rw [← Spec.map_comp,← Spec.map_comp] at eq
    exact ConcreteCategory.congr_hom (Spec.map_injective eq) z
  obtain ⟨m,hm,hE⟩ := equations (base_cycles.pow d) hf he x hx ht
  rw [← pow_mul] at hE
  let v := fieldIso (sigma^(d*m)) (base_cycles.pow _)
  have hv : v.hom = action (sigma^d) ^ m := by
    change action (sigma^(d*m)) = _
    rw [pow_mul,spec_pow]
    rfl
  have he' : spec x ≫ (action τ ^ m) = v.hom ≫ spec x := by
    rw [hv]
    exact (intertwine (a := action (sigma^d)) (b := action τ) (f := spec x) e.symm m).symm
  have H (z) : x ((τ^m) z) = (sigma^(d*m)) (x z) := by
    rw [pow_mul]
    exact (powers (f := x) (fun y => (ht y).symm) m z).symm
  apply pass_power (action τ) (action (sigma^d)) (s := spec x) e m v hv he'
  revert he'
  rw [spec_pow]
  exact fun _ => h A α hα (d*m) (Nat.mul_pos hd hm) _ x hE hx H

theorem disproof_of_katz (h : KatzLang) : ¬ (type_of% @OMA.S_mo_230432.main.{0}) :=
  via_arithmetic (arithmetic_of_katz h)

end Descent
end GraphTower
end
