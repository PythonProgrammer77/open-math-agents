import Mathlib
noncomputable section
namespace CutBound
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
/-!
# Height of primes minimal over regular sequences
For MathOverflow 243113, by @PythonProgrammer77 and Codex.
We use the long exact sequence argument in Mathlib.RingTheory.Depth.Rees.
We assume only a finite cover of the zero divisors modulo each regular
sequence by minimal primes over that sequence. No Noetherian assumption
is needed, even locally, for the resulting height bound.
-/
section Saturation
variable {A B : Type} [CommRing A] [CommRing B]

lemma saturation (f : A →+* B) (Q : Ideal A) [Q.IsPrime] :
    ∃ cl : Ideal B → Ideal B, ∀ I b, b ∈ cl I ↔ ∃ d ∉ Q, f d * b ∈ I := by
  refine ⟨fun I => {
    carrier := {b | ∃ d ∉ Q, f d * b ∈ I}
    zero_mem' := ⟨1,Ideal.IsPrime.one_notMem ‹Q.IsPrime›, by simp⟩
    add_mem' := ?_
    smul_mem' := ?_ },fun I b => Iff.rfl⟩
  · rintro x y ⟨d,hd,hx⟩ ⟨e,he,hy⟩
    refine ⟨d*e,‹Q.IsPrime›.mul_notMem hd he,?_⟩
    rw [map_mul, mul_add, mul_right_comm, mul_assoc _ _ y]
    exact I.add_mem (I.mul_mem_right _ hx) (I.mul_mem_left _ hy)
  · rintro r x ⟨d,hd,hx⟩
    exact ⟨d,hd,by rw [smul_eq_mul,mul_left_comm];exact I.mul_mem_left _ hx⟩
end Saturation
section
variable {A : Type} [CommRing A]

lemma smul_mk (I : Ideal A) (a b : A) :
    a • Ideal.Quotient.mk I b = Ideal.Quotient.mk I (a*b) := by
  rw [Algebra.smul_def,Ideal.Quotient.algebraMap_eq,map_mul]

lemma cutSeq (I J : Ideal A) (a : A) (he : J = I ⊔ Ideal.span {a})
    (ha : ∀ b, a*b ∈ I → b ∈ I) :
    ∃ f : ModuleCat.of A (A ⧸ I) ⟶ ModuleCat.of A (A ⧸ J),
      ∃ h : (a • 𝟙 _) ≫ f = 0, (ShortComplex.mk (a • 𝟙 _) f h).ShortExact := by
  have inc : I ≤ J := he.symm ▸ le_sup_left
  have aj : a ∈ J := (Ideal.span_singleton_le_iff_mem J).mp (he.symm ▸ le_sup_right)
  let f := ModuleCat.ofHom (Ideal.Quotient.factorₐ A inc).toLinearMap
  have e : (a • 𝟙 _) ≫ f = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.factor inc (a • Ideal.Quotient.mk I b) = 0
    rw [smul_mk,Ideal.Quotient.factor_mk,Ideal.Quotient.eq_zero_iff_mem]
    exact J.mul_mem_right b aj
  refine ⟨f,e,?_⟩
  refine {exact := ?_,mono_f := ?_,epi_g := ?_}
  · rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk J b = 0 at hx
    rw [Ideal.Quotient.eq_zero_iff_mem,he] at hx
    obtain ⟨c,hc,d,hd,ed⟩ := Submodule.mem_sup.mp hx
    obtain ⟨w,rfl⟩ := Ideal.mem_span_singleton.mp hd
    refine ⟨Ideal.Quotient.mk I w,?_⟩
    change a • Ideal.Quotient.mk I w = Ideal.Quotient.mk I b
    rw [smul_mk,← ed,map_add,Ideal.Quotient.eq_zero_iff_mem.mpr hc,zero_add]
  · rw [ModuleCat.mono_iff_injective]
    intro x y h
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨c,rfl⟩ := Ideal.Quotient.mk_surjective y
    change a • Ideal.Quotient.mk I b = a • Ideal.Quotient.mk I c at h
    rw [smul_mk,smul_mk,Ideal.Quotient.mk_eq_mk_iff_sub_mem,← mul_sub] at h
    exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr (ha _ h)
  · rw [ModuleCat.epi_iff_surjective]
    exact Ideal.Quotient.factor_surjective inc
end
section
variable {A : Type} [CommRing A]

/-!
We use the Ext argument from Mathlib.RingTheory.Depth.Rees without the
Noetherian hypothesis. All regularity and annihilation data are explicit.
-/
lemma extStep (I J : Ideal A) (a : A) (he : J = I ⊔ Ideal.span {a})
    (ha : ∀ b, a*b ∈ I → b ∈ I) (N : ModuleCat.{0} A)
    (han : a ∈ Module.annihilator A N) (n : ℕ)
    (h : ∀ i < n, Subsingleton (Ext N (ModuleCat.of A (A ⧸ J)) i)) :
    ∀ i < n+1, Subsingleton (Ext N (ModuleCat.of A (A ⧸ I)) i) := by
  obtain ⟨f,e,hs⟩ := cutSeq I J a he ha
  let M := ModuleCat.of A (A ⧸ I)
  rintro (_|i) hi
  · have : Subsingleton (N →ₗ[A] M) := by
      refine ⟨fun g l => LinearMap.ext fun v => ?_⟩
      have hi' : Function.Injective (fun z : M => a • z) :=
        (ModuleCat.mono_iff_injective _).mp hs.mono_f
      apply hi'
      change a • g v = a • l v
      rw [← g.map_smul,← l.map_smul,Module.mem_annihilator.mp han v,map_zero,map_zero]
    exact (Ext.addEquiv₀.trans ModuleCat.homAddEquiv).subsingleton
  let g := AddCommGrpCat.ofHom ((Ext.mk₀ (a • 𝟙 M)).postcomp N (add_zero (i+1)))
  have : Mono g := by
    apply (Ext.covariant_sequence_exact₁' N hs i (i+1) rfl).mono_g
    exact (AddCommGrpCat.isZero_of_iff_subsingleton.mpr (h i (by omega))).eq_zero_of_src _
  have hg : g = 0 := Ext.postcomp_smul_id_eq_zero_of_mem_annihilator han (i+1)
  exact AddCommGrpCat.subsingleton_of_isZero (IsZero.of_mono_eq_zero _ hg)

lemma extLower (I J : Ideal A) (a : A) (he : J = I ⊔ Ideal.span {a})
    (ha : ∀ b, a*b ∈ I → b ∈ I) (N : ModuleCat.{0} A)
    (i : ℕ) (h₁ : Subsingleton (Ext N (ModuleCat.of A (A ⧸ I)) i))
    (h₂ : Subsingleton (Ext N (ModuleCat.of A (A ⧸ I)) (i+1))) :
    Subsingleton (Ext N (ModuleCat.of A (A ⧸ J)) i) := by
  obtain ⟨f,e,hs⟩ := cutSeq I J a he ha
  exact AddCommGrpCat.subsingleton_of_isZero <| ShortComplex.Exact.isZero_of_both_zeros
    (Ext.covariant_sequence_exact₃' N hs i (i+1) rfl)
    ((AddCommGrpCat.isZero_of_iff_subsingleton.mpr h₁).eq_zero_of_src _)
    ((AddCommGrpCat.isZero_of_iff_subsingleton.mpr h₂).eq_zero_of_tgt _)
end
section
variable {A : Type} [CommRing A]

/-- An element surviving at a minimal prime, killed modulo J by any
specified finite subideal of that prime. -/
lemma finiteSocle (J P : Ideal A) (hp : P ∈ J.minimalPrimes)
    (I : Ideal A) (hf : I.FG) (hIP : I ≤ P) :
    ∃ z ∉ J, ∀ a ∈ I, a*z ∈ J := by
  classical
  have hP := hp.isPrime
  obtain ⟨cl,hcl⟩ := saturation (RingHom.id A) P
  have e (x : A) : x ∈ cl J ↔ ∃ d ∉ P, d*x ∈ J := hcl J x
  have sub : J ≤ cl J := fun x hx => (e x).mpr ⟨1,hP.one_notMem,by simpa using hx⟩
  have hstep (w : A) (hw : w ∉ cl J) (x : A) (hx : x ∈ P) :
      ∃ b : A, b*w ∉ cl J ∧ x*(b*w) ∈ J := by
    let L := (cl J).colon (Ideal.span {w})
    have hL (r : A) : r ∈ L ↔ r*w ∈ cl J := Ideal.mem_colon_span_singleton
    have hle : J ≤ L := fun r hr => (hL r).mpr (sub (J.mul_mem_right w hr))
    have hLP : L ≤ P := by
      intro r hr
      by_contra h
      obtain ⟨d,hd,he⟩ := (e _).mp ((hL r).mp hr)
      exact hw ((e _).mpr ⟨d*r,hP.mul_notMem hd h,by rwa [mul_assoc]⟩)
    have hm : P ∈ L.minimalPrimes :=
      ⟨⟨hP,hLP⟩,fun Q hQ hQP => hp.2 ⟨hQ.1,hle.trans hQ.2⟩ hQP⟩
    obtain ⟨y,hy,hy'⟩ := Ideal.exists_mul_mem_of_mem_minimalPrimes hm hx
    obtain ⟨d,hd,he⟩ := (e _).mp ((hL _).mp hy')
    refine ⟨d*y,?_,by convert he using 1;ring⟩
    intro hn
    obtain ⟨u,hu,he⟩ := (e _).mp hn
    exact hy ((hL y).mpr ((e _).mpr ⟨u*d,hP.mul_notMem hu hd,by simpa [mul_assoc] using he⟩))
  have aux (s : Finset A) (hs : ∀ x ∈ s, x ∈ P) :
      ∃ z ∉ cl J, ∀ x ∈ s, x*z ∈ J := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨1,?_,by simp⟩
      intro h
      obtain ⟨d,hd,hd'⟩ := (e _).mp h
      exact hd (hp.le (by simpa using hd'))
    | @insert x s _ ih =>
      obtain ⟨w,hw,hw'⟩ := ih (fun a ha => hs a (Finset.mem_insert_of_mem ha))
      obtain ⟨b,hb,hb'⟩ := hstep w hw x (hs x (Finset.mem_insert_self _ _))
      refine ⟨b*w,hb,fun a ha => ?_⟩
      rcases Finset.mem_insert.mp ha with rfl|h
      · exact hb'
      · rw [mul_left_comm]
        exact J.mul_mem_left _ (hw' a h)
  obtain ⟨s,hs⟩ := hf
  subst I
  obtain ⟨z,hz,hz'⟩ := aux s (fun a ha => hIP (Ideal.subset_span ha))
  have inc : Ideal.span (s : Set A) ≤ J.colon (Ideal.span {z}) :=
    Ideal.span_le.mpr fun a ha => Ideal.mem_colon_span_singleton.mpr (hz' a ha)
  exact ⟨z,fun h => hz (sub h),fun a ha => Ideal.mem_colon_span_singleton.mp (inc ha)⟩

lemma noHom (J I : Ideal A)
    (h : Subsingleton (Ext (ModuleCat.of A (A ⧸ I)) (ModuleCat.of A (A ⧸ J)) 0))
    (z : A) (hz : ∀ x ∈ I, x*z ∈ J) : z ∈ J := by
  have hh : Subsingleton (ModuleCat.of A (A ⧸ I) ⟶ ModuleCat.of A (A ⧸ J)) :=
    Ext.addEquiv₀.subsingleton_congr.mp h
  have : Subsingleton ((A ⧸ I) →ₗ[A] (A ⧸ J)) := ModuleCat.homAddEquiv.subsingleton_congr.mp hh
  let v := LinearMap.toSpanSingleton A (A ⧸ J) (Ideal.Quotient.mk J z)
  have hv : I ≤ v.ker := by
    intro a ha
    rw [LinearMap.mem_ker,LinearMap.toSpanSingleton_apply,smul_mk,Ideal.Quotient.eq_zero_iff_mem]
    exact hz a ha
  have eq : I.liftQ v hv = 0 := Subsingleton.elim _ _
  have he := LinearMap.congr_fun eq (Submodule.Quotient.mk (1 : A))
  rw [Submodule.liftQ_apply,LinearMap.toSpanSingleton_apply,one_smul,LinearMap.zero_apply,
    Ideal.Quotient.eq_zero_iff_mem] at he
  exact he
end
section
variable {A : Type} [CommRing A]

lemma extVanish (n : ℕ) (K : ℕ → Ideal A)
    (steps : ∀ i < n, ∃ a, K (i+1) = K i ⊔ Ideal.span {a} ∧ ∀ b, a*b ∈ K i → b ∈ K i) :
    ∀ i < n, Subsingleton (Ext (ModuleCat.of A (A ⧸ K n)) (ModuleCat.of A (A ⧸ K 0)) i) := by
  let N := ModuleCat.of A (A ⧸ K n)
  have inc {k m : ℕ} (hkm : k ≤ m) (hm : m ≤ n) : K k ≤ K m := by
    induction m, hkm using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih =>
      obtain ⟨a,ha,_⟩ := steps m hm
      rw [ha]
      exact (ih (by omega)).trans le_sup_left
  have go (m : ℕ) (hm : m ≤ n) :
      ∀ i < n-m, Subsingleton (Ext N (ModuleCat.of A (A ⧸ K m)) i) := by
    induction hm using Nat.decreasingInduction with
    | self => simp
    | of_succ m hm ih =>
      obtain ⟨a,ha,h⟩ := steps m hm
      have am : a ∈ K n := inc hm le_rfl
        ((Ideal.span_singleton_le_iff_mem (K (m+1))).mp (by rw [ha];exact le_sup_right))
      have ann : a ∈ Module.annihilator A N := by
        rw [Module.mem_annihilator]
        intro x
        obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective x
        rw [smul_mk,Ideal.Quotient.eq_zero_iff_mem]
        exact (K n).mul_mem_right _ am
      rw [show n-m = n-(m+1)+1 by omega]
      exact extStep _ _ a ha h N ann _ ih
  exact fun i hi => go 0 (Nat.zero_le _) i (by omega)

lemma lengthBound (n : ℕ) (J : ℕ → Ideal A) (hJ : J 0 = ⊥)
    (sJ : ∀ i < n, ∃ a, J (i+1) = J i ⊔ Ideal.span {a} ∧ ∀ b, a*b ∈ J i → b ∈ J i)
    (P : Ideal A) (hp : P ∈ (J n).minimalPrimes)
    (K : ℕ → Ideal A) (hK : K 0 = ⊥) (hkp : K (n+1) ≤ P)
    (sK : ∀ i < n+1, ∃ a, K (i+1) = K i ⊔ Ideal.span {a} ∧ ∀ b, a*b ∈ K i → b ∈ K i) :
    False := by
  let N := ModuleCat.of A (A ⧸ K (n+1))
  have fg (i : ℕ) (hi : i ≤ n+1) : (K i).FG := by
    induction i with
    | zero => rw [hK];exact Submodule.fg_bot
    | succ i ih =>
      obtain ⟨a,e,_⟩ := sK i hi
      rw [e]
      exact Submodule.FG.sup (ih (by omega)) (Submodule.fg_span_singleton _)
  have go (m : ℕ) (hm : m ≤ n) :
      ∀ i < n+1-m, Subsingleton (Ext N (ModuleCat.of A (A ⧸ J m)) i) := by
    induction m with
    | zero =>
      rw [hJ,← hK,Nat.sub_zero]
      exact extVanish _ K sK
    | succ m ih =>
      obtain ⟨a,ha,h⟩ := sJ m hm
      intro i hi
      exact extLower _ _ a ha h N i (ih (by omega) i (by omega))
        (ih (by omega) (i+1) (by omega))
  obtain ⟨z,hz,hd⟩ := finiteSocle _ _ hp _ (fg _ le_rfl) hkp
  exact hz (noHom _ _ (go n le_rfl 0 (by omega)) z hd)
end
section
variable {A : Type} [CommRing A]

lemma belowPrime (P : Ideal A) [P.IsPrime] (n : ℕ) (h : (n : ℕ∞) < P.height) :
    ∃ p : Ideal A, p.IsPrime ∧ p < P ∧ (n : ℕ∞) ≤ p.height := by
  let u : PrimeSpectrum A := ⟨P,inferInstance⟩
  have hh : ¬ Order.height u ≤ (n : ℕ∞) := by
    rw [← PrimeSpectrum.height_eq_orderHeight]
    exact h.not_ge
  rw [Order.height_le_coe_iff] at hh
  push Not at hh
  obtain ⟨p,hp,hpn⟩ := hh
  refine ⟨p.asIdeal,p.isPrime,hp,?_⟩
  rwa [PrimeSpectrum.height_eq_orderHeight]

/-- A finite cover by minimal primes for the zero divisors after each
regular cut suffices for a sharp height theorem at all such cuts. -/
theorem heightBound
    (cover : ∀ (n : ℕ) (J : ℕ → Ideal A), J 0 = ⊥ → J n ≠ ⊤ →
      (∀ i < n, ∃ a, J (i+1) = J i ⊔ Ideal.span {a} ∧
        ∀ b, a*b ∈ J i → b ∈ J i) →
      ∃ U : Finset (Ideal A), (∀ P ∈ U, P ∈ (J n).minimalPrimes) ∧
        ∀ a b, a*b ∈ J n → b ∉ J n → ∃ P ∈ U, a ∈ P)
    (n : ℕ) (J : ℕ → Ideal A) (hJ : J 0 = ⊥)
    (sJ : ∀ i < n, ∃ a, J (i+1) = J i ⊔ Ideal.span {a} ∧ ∀ b, a*b ∈ J i → b ∈ J i)
    (P : Ideal A) (hp : P ∈ (J n).minimalPrimes) : P.height ≤ n := by
  classical
  have build (s : ℕ) (p : Ideal A) (h : p.IsPrime) (hs : (s : ℕ∞) ≤ p.height) :
      ∃ K : ℕ → Ideal A, K 0 = ⊥ ∧ K s ≤ p ∧
        ∀ i < s, ∃ a, K (i+1) = K i ⊔ Ideal.span {a} ∧ ∀ b, a*b ∈ K i → b ∈ K i := by
    induction s generalizing p with
    | zero => exact ⟨fun _ => ⊥,rfl,bot_le,by simp⟩
    | succ s ih =>
      obtain ⟨q,hq,hqp,hqs⟩ := belowPrime p s
        (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self s) hs)
      obtain ⟨K,h0,hK,hstep⟩ := ih q hq hqs
      obtain ⟨U,hU,hcov⟩ := cover s K h0 (ne_top_of_le_ne_top hq.ne_top hK) hstep
      have hex : ∃ a ∈ p, ∀ Q ∈ U, a ∉ Q := by
        by_contra! hm
        obtain ⟨Q,hQ,hle⟩ := (Ideal.subset_union_prime (I := p) (s := U)
          (f := fun Q => Q) ⊥ ⊥ (fun Q hQ _ _ => (hU Q hQ).isPrime)).mp (by
            intro x hx
            obtain ⟨Q,hQ,e⟩ := hm x hx
            exact Set.mem_iUnion.mpr ⟨Q,Set.mem_iUnion.mpr ⟨hQ,e⟩⟩)
        exact hqp.not_ge (hle.trans ((hU Q hQ).2 ⟨hq,hK⟩ (hqp.le.trans hle)))
      obtain ⟨a,ha,avoid⟩ := hex
      have reg (b : A) (hb : a*b ∈ K s) : b ∈ K s := by
        by_contra he
        obtain ⟨Q,hQ,hm⟩ := hcov _ _ hb he
        exact avoid Q hQ hm
      let L := K s ⊔ Ideal.span {a}
      let K' (i : ℕ) := if i ≤ s then K i else L
      have hl : L ≤ p := sup_le (hK.trans hqp.le) ((Ideal.span_singleton_le_iff_mem _).mpr ha)
      refine ⟨K',by simp [K',h0],by simpa [K'] using hl,?_⟩
      intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h'|rfl
      · simpa [K',if_pos (Nat.le_of_lt h'),if_pos (show i+1 ≤ s from h')] using hstep i h'
      · exact ⟨a,by simp [K',L],by simpa [K'] using reg⟩
  by_contra! h
  have := hp.isPrime
  obtain ⟨p,hp',hle,hn⟩ := belowPrime P n h
  have hh : ((n+1 : ℕ) : ℕ∞) ≤ P.height := by
    rw [Nat.cast_succ]
    exact (add_le_add_left hn 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime hle)
  obtain ⟨K,hK,hkp,sK⟩ := build (n+1) P hp.isPrime hh
  exact lengthBound n J hJ sJ P hp K hK hkp sK
end

end CutBound
end
