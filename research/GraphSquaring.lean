import OMAStatements.S_mo_230432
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
