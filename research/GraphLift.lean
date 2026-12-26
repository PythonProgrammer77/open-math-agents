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
