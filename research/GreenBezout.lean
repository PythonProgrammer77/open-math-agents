import FormalConjectures.GreensOpenProblems.«68»

/-!
# Plane intersections and a threshold for geometric irreducibility

Credit: @PythonProgrammer77 (Codex, GPT-6).
Context: bounded line intersections in Ben Green's Problem 68.

We prove the affine Bézout inequality for a finite set over any field.
The space of bivariate polynomials of degree at most m has dimension
(m+1)(m+2)/2. At a high enough degree interpolation onto the given
points is surjective. The image of the map (U,V) ↦ FU+GV lies in
the kernel. All relations of the two relatively prime equations
come from pairs (HG,-HF), giving the bound by rank-nullity.

Let F be irreducible over K and let L/K be any Galois extension.
A nonunit proper factor of F over L moves up to associates under some
automorphism. Otherwise normalize one coefficient to 1, descend both
factors and contradict irreducibility. Every K-rational point belongs
to every component over L, as seen by taking a maximal divisor which
does not vanish there. If F splits, choose an irreducible component
of degree at most half the original degree and a distinct conjugate.
Bézout bounds the number of K-rational points by deg(F)²/4.
-/

namespace PlaneSections
noncomputable section
open Green68 MvPolynomial Finset Module
open scoped Classical
variable {K : Type} [Field K]
local notation "R" => MvPolynomial (Fin 2) K
local notation "V" => (Fin 2 → K)

abbrev W (K : Type) [Field K] (n : ℕ) := restrictTotalDegree (Fin 2) K n

lemma dim (K : Type) [Field K] (n : ℕ) :
    finrank K (W K n) * 2 = (n+1)*(n+2) := by
  let S := {m : Fin 2 →₀ ℕ | m.sum (fun _ e => e) ≤ n}
  have hS (m : Fin 2 →₀ ℕ) : m ∈ S ↔ m 0+m 1 ≤ n := by
    change m.sum (fun _ e => e) ≤ n ↔ _
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_two]
  let I := Σ i : Fin (n+1), Fin (i.val+1)
  let f : I → S := fun ⟨i,j⟩ =>
    ⟨Finsupp.single 0 j.val + Finsupp.single 1 (i.val-j.val),
      (hS _).mpr (by simp;omega)⟩
  have h0 (i : I) : (f i).val 0 = i.2.val := by cases i; simp [f]
  have h1 (i : I) : (f i).val 1 = i.1.val-i.2.val := by cases i; simp [f]
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨i,j⟩ ⟨k,l⟩ he
      have hx := congrArg (fun v : S => v.val 0) he
      have hy := congrArg (fun v : S => v.val 1) he
      simp only [h0,h1] at hx hy
      have : i = k := Fin.ext (by omega)
      subst k
      rw [show j = l from Fin.ext hx]
    · rintro ⟨m,hm⟩
      have ht := (hS m).mp hm
      let i : I := ⟨⟨m 0+m 1,by omega⟩,⟨m 0,by simp⟩⟩
      refine ⟨i,Subtype.ext ?_⟩
      ext j
      fin_cases j
      · exact h0 i
      · simpa [i] using h1 i
  let b : Basis I K (W K n) := (basisRestrictSupport K S).reindex
    (Equiv.ofBijective f hf).symm
  rw [finrank_eq_card_basis b]
  change Fintype.card (Σ i : Fin (n+1), Fin (i.val+1)) * 2 = _
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun i => i+1),sum_add_distrib,sum_const,
    smul_eq_mul,mul_one,card_range,add_mul,sum_range_id_mul_two,Nat.add_sub_cancel]
  ring

end
end PlaneSections

namespace PlaneSections
noncomputable section
open Green68 MvPolynomial Finset Module
open scoped Classical
variable {K : Type} [Field K]
local notation "R" => MvPolynomial (Fin 2) K
local notation "V" => (Fin 2 → K)

lemma separator (a b : V) (h : a ≠ b) :
    ∃ F : R, F.totalDegree ≤ 1 ∧ eval a F = 1 ∧ eval b F = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  refine ⟨C (a i-b i)⁻¹ * (X i - C (b i)),?_,?_,?_⟩
  · apply (totalDegree_mul _ _).trans
    rw [totalDegree_C,zero_add]
    exact (totalDegree_sub _ _).trans (by simp)
  · simp only [map_mul,eval_C,map_sub,eval_X,inv_mul_cancel₀ (sub_ne_zero.mpr hi)]
  simp

lemma indicator (A : Finset V) (a : A) :
    ∃ F : R, F.totalDegree ≤ A.card ∧
      ∀ b : A, eval b.val F = if a = b then (1:K) else 0 := by
  have h (b : V) (hb : b ∈ A.erase a.val) := separator a.val b (Ne.symm (mem_erase.mp hb).1)
  choose! G hG using h
  refine ⟨∏ b ∈ A.erase a.val, G b,?_,?_⟩
  · apply (totalDegree_finsetProd _ _).trans
    apply le_trans (sum_le_sum (fun b hb => (hG b hb).1))
    simp
  intro b
  rw [map_prod]
  split
  · rename_i e
    subst b
    exact prod_eq_one (fun x hx => (hG x hx).2.1)
  · rename_i ne
    have hm : b.val ∈ A.erase a.val :=
      mem_erase.mpr ⟨fun e => ne (Subtype.ext e.symm),b.property⟩
    exact prod_eq_zero hm (hG _ hm).2.2

def values (A : Finset V) (n : ℕ) : W K n →ₗ[K] (A → K) :=
  LinearMap.pi fun a => (aeval a.val).toLinearMap.comp (W K n).subtype

lemma values_apply (A : Finset V) (n : ℕ) (F : W K n) (a : A) :
    values A n F a = eval a.val F.val := by
  change aeval a.val F.val = _
  rw [aeval_eq_eval]

lemma value_surj (A : Finset V) (n : ℕ) (hn : A.card ≤ n) :
    Function.Surjective (values A n) := by
  intro f
  choose G hG he using indicator A
  let F := ∑ a : A, f a • G a
  have hf : F.totalDegree ≤ n := totalDegree_finsetSum_le fun a _ =>
    ((totalDegree_smul_le _ _).trans (hG a)).trans hn
  refine ⟨⟨F,(mem_restrictTotalDegree _ _ _).mpr hf⟩,?_⟩
  ext b
  rw [values_apply]
  simp only [F,map_sum,Algebra.smul_def,algebraMap_eq,map_mul,eval_C,he,mul_ite,mul_zero,
    mul_one,sum_ite_eq',mem_univ,ite_true]

end
end PlaneSections

namespace PlaneSections
noncomputable section
open Green68 MvPolynomial Finset Module
open scoped Classical
variable {K : Type} [Field K]
local notation "R" => MvPolynomial (Fin 2) K
local notation "V" => (Fin 2 → K)

def combine (F G : R) (n : ℕ) :
    (W K (n+G.totalDegree) × W K (n+F.totalDegree)) →ₗ[K]
      W K (n+F.totalDegree+G.totalDegree) where
  toFun a := ⟨F*a.1.val + G*a.2.val,by
    apply (mem_restrictTotalDegree _ _ _).mpr
    apply (totalDegree_add _ _).trans
    have h := (mem_restrictTotalDegree _ _ _).mp a.1.property
    have h' := (mem_restrictTotalDegree _ _ _).mp a.2.property
    exact max_le ((totalDegree_mul _ _).trans (by omega))
      ((totalDegree_mul _ _).trans (by omega))⟩
  map_add' a b := by
    apply Subtype.ext
    simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,mul_add]
    ring
  map_smul' c a := by
    apply Subtype.ext
    simp [smul_add]

def relations (F G : R) (n : ℕ) :
    W K n →ₗ[K] (W K (n+G.totalDegree) × W K (n+F.totalDegree)) where
  toFun H := (⟨H.val * G,(mem_restrictTotalDegree _ _ _).mpr
      ((totalDegree_mul _ _).trans (Nat.add_le_add
        ((mem_restrictTotalDegree _ _ _).mp H.property) le_rfl))⟩,
    ⟨-(H.val * F),(mem_restrictTotalDegree _ _ _).mpr (by
      rw [totalDegree_neg]
      exact (totalDegree_mul _ _).trans
        (Nat.add_le_add ((mem_restrictTotalDegree _ _ _).mp H.property) le_rfl))⟩)
  map_add' a b := by
    apply Prod.ext <;> apply Subtype.ext <;> simp [add_mul]
    exact add_comm _ _
  map_smul' c a := by
    apply Prod.ext <;> apply Subtype.ext <;> simp

lemma relations_cover {F G : R} (hF : F ≠ 0) (h : IsRelPrime F G) (n : ℕ) :
    LinearMap.ker (combine F G n) ≤ LinearMap.range (relations F G n) := by
  rintro ⟨a,b⟩ he
  have he' : F*a.val + G*b.val = 0 :=
    congrArg Subtype.val (LinearMap.mem_ker.mp he)
  have hd : F ∣ G * (-b.val) := ⟨a.val,by rw [mul_neg];exact (eq_neg_of_add_eq_zero_left he').symm⟩
  obtain ⟨c,hc⟩ := h.dvd_of_dvd_mul_left hd
  have hb : b.val = -(c*F) := by rw [mul_comm,← hc,neg_neg]
  have ha : a.val = c*G := by
    apply mul_left_cancel₀ hF
    rw [eq_neg_of_add_eq_zero_left he',hb]
    ring
  have hdeg : c.totalDegree ≤ n := by
    by_cases hz : c = 0
    · simp [hz]
    have hc' := (mem_restrictTotalDegree _ _ _).mp b.property
    rw [hb,totalDegree_neg,totalDegree_mul_of_isDomain hz hF] at hc'
    omega
  exact ⟨⟨c,(mem_restrictTotalDegree _ _ _).mpr hdeg⟩,
    Prod.ext (Subtype.ext ha.symm) (Subtype.ext hb.symm)⟩

end
end PlaneSections

namespace PlaneSections
noncomputable section
open Green68 MvPolynomial Finset Module
open scoped Classical
variable {K : Type} [Field K]
local notation "R" => MvPolynomial (Fin 2) K
local notation "V" => (Fin 2 → K)

lemma image_vanish {F G : R} {A : Finset V} (n : ℕ)
    (hz : ∀ x ∈ A, eval x F = 0 ∧ eval x G = 0) :
    LinearMap.range (combine F G n) ≤ LinearMap.ker (values A (n+F.totalDegree+G.totalDegree)) := by
  rintro _ ⟨v,rfl⟩
  rw [LinearMap.mem_ker]
  ext x
  rw [values_apply]
  obtain ⟨hf,hg⟩ := hz x.val x.property
  change eval x.val (F*v.1.val + G*v.2.val) = 0
  rw [map_add,map_mul,map_mul,hf,hg,zero_mul,zero_mul,zero_add]

lemma bezout {F G : R} (hF : F ≠ 0) (h : IsRelPrime F G)
    {A : Finset V} (hz : ∀ x ∈ A, eval x F = 0 ∧ eval x G = 0) :
    A.card ≤ F.totalDegree*G.totalDegree := by
  let n := A.card
  let a := F.totalDegree
  let b := G.totalDegree
  have he := (values A (n+a+b)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (value_surj A _ (by unfold n;omega)),finrank_top,
    Module.finrank_pi,Fintype.card_coe] at he
  have hc := (combine F G n).finrank_range_add_finrank_ker
  rw [Module.finrank_prod] at hc
  have hk := (Submodule.finrank_mono (relations_cover hF h n)).trans
    (relations F G n).finrank_range_le
  have hr := Submodule.finrank_mono (image_vanish n hz)
  have hdim : finrank K (W K (n+a+b)) + finrank K (W K n) =
      finrank K (W K (n+b)) + finrank K (W K (n+a)) + a*b := by
    apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
    rw [add_mul,add_mul,add_mul,dim,dim,dim,dim]
    ring
  change A.card ≤ a*b
  change finrank K _ + _ = finrank K (W K (n+b)) + finrank K (W K (n+a)) at hc
  unfold a b at *
  omega

lemma distinct_bound {F G : R} (hF : Irreducible F) (hG : Irreducible G)
    (h : ¬Associated F G) {A : Finset V} (hz : ∀ x ∈ A, eval x F = 0 ∧ eval x G = 0) :
    A.card ≤ F.totalDegree*G.totalDegree := by
  apply bezout hF.ne_zero _ hz
  exact hF.isRelPrime_iff_not_dvd.mpr fun he => h (associated_of_dvd_dvd he (hF.dvd_symm hG he))

end
end PlaneSections

namespace PlaneSections
noncomputable section
open Green68 MvPolynomial Finset Module
open scoped Classical
variable {K : Type} [Field K]
local notation "R" => MvPolynomial (Fin 2) K
local notation "V" => (Fin 2 → K)

variable {L : Type} [Field L] [Algebra K L]
local notation "S" => MvPolynomial (Fin 2) L
local notation "ι" => algebraMap K L

def act (σ : L ≃ₐ[K] L) : S ≃+* S := mapEquiv (Fin 2) σ.toRingEquiv

lemma act_coeff (σ : L ≃ₐ[K] L) (F : S) (i : Fin 2 →₀ ℕ) :
    coeff i (act σ F) = σ (coeff i F) := by
  rw [act,mapEquiv_apply,coeff_map]
  rfl

lemma act_base (σ : L ≃ₐ[K] L) (F : R) : act σ (MvPolynomial.map ι F) = MvPolynomial.map ι F := by
  ext i
  rw [act_coeff,coeff_map,σ.commutes]

lemma act_value (σ : L ≃ₐ[K] L) (F : S) (x : V) :
    eval (ι ∘ x) (act σ F) = σ (eval (ι ∘ x) F) := by
  have he : (σ.toRingEquiv.toRingHom ∘ (ι ∘ x)) = ι ∘ x := funext fun i => σ.commutes _
  have h := map_eval σ.toRingEquiv.toRingHom (ι ∘ x) F
  rw [he] at h
  exact h.symm

lemma fixed_poly [IsGalois K L] {F : S} (h : ∀ σ : L ≃ₐ[K] L, act σ F = F) :
    ∃ G : R, MvPolynomial.map ι G = F := by
  apply mem_range_map_iff_coeffs_subset.mpr
  intro c hc
  obtain ⟨i,_,rfl⟩ := mem_coeffs_iff.mp hc
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro σ
  rw [← act_coeff,h]

omit [Algebra K L] in
lemma degree_map (f : K →+* L) (F : R) : (MvPolynomial.map f F).totalDegree = F.totalDegree := by
  unfold totalDegree
  rw [support_map_of_injective F f.injective]

lemma degree_pos {F : R} (hF : F ≠ 0) (h : ¬ IsUnit F) : 0 < F.totalDegree := by
  by_contra! he
  have hh := totalDegree_eq_zero_iff_eq_C.mp (by omega : F.totalDegree = 0)
  have hn : coeff 0 F ≠ 0 := C_ne_zero.mp (hh ▸ hF)
  exact h (hh.symm ▸ (isUnit_iff_ne_zero.mpr hn).map C)

lemma act_degree (σ : L ≃ₐ[K] L) (F : S) : (act σ F).totalDegree = F.totalDegree := by
  exact degree_map σ.toRingEquiv.toRingHom F

lemma fixed_normalized (σ : L ≃ₐ[K] L) {F : S} (i : Fin 2 →₀ ℕ)
    (hi : coeff i F = 1) (hd : F ∣ act σ F) : act σ F = F := by
  have hn : F ≠ 0 := by intro e; simp [e] at hi
  have hb : act σ F ≠ 0 := (map_ne_zero_iff _ (act σ).injective).mpr hn
  obtain ⟨G,hG⟩ := hd
  have h := act_degree σ F
  rw [hG] at hb h
  rw [totalDegree_mul_of_isDomain hn (mul_ne_zero_iff.mp hb).2] at h
  have hg : G.totalDegree = 0 := by omega
  have he := act_coeff σ F i
  rw [hi,map_one,hG,mul_comm,totalDegree_eq_zero_iff_eq_C.mp hg,coeff_C_mul,hi,mul_one] at he
  rw [hG,totalDegree_eq_zero_iff_eq_C.mp hg,he,map_one,mul_one]

end
end PlaneSections

namespace PlaneSections
noncomputable section
open Green68 MvPolynomial Finset Module
open scoped Classical
variable {K : Type} [Field K]
local notation "R" => MvPolynomial (Fin 2) K
local notation "V" => (Fin 2 → K)

variable {L : Type} [Field L] [Algebra K L]
local notation "S" => MvPolynomial (Fin 2) L
local notation "ι" => algebraMap K L

variable [IsGalois K L]

lemma moving_factor {F : R} (hF : Irreducible F) {H J : S} (he : MvPolynomial.map ι F = H*J)
    (hh : ¬ IsUnit H) (hj : ¬ IsUnit J) :
    ∃ σ : L ≃ₐ[K] L, ¬ H ∣ act σ H := by
  have hn : MvPolynomial.map ι F ≠ 0 :=
    (map_ne_zero_iff _ (MvPolynomial.map_injective ι (ι).injective)).mpr hF.ne_zero
  rw [he] at hn
  obtain ⟨i,hi⟩ := support_nonempty.mpr (mul_ne_zero_iff.mp hn).1
  let c := coeff i H
  have hc : c ≠ 0 := mem_support_iff.mp hi
  let Q := C c⁻¹ * H
  let T := C c * J
  have hq : coeff i Q = 1 := by rw [coeff_C_mul];exact inv_mul_cancel₀ hc
  have hQT : MvPolynomial.map ι F = Q*T := by
    rw [he]
    unfold Q T
    rw [mul_mul_mul_comm,← map_mul,inv_mul_cancel₀ hc,map_one,one_mul]
  by_contra! h
  have hs (σ : L ≃ₐ[K] L) : act σ Q = Q := by
    apply fixed_normalized σ i hq
    have hd : Q ∣ H := by
      refine ⟨C c,?_⟩
      unfold Q
      rw [mul_right_comm,← map_mul,inv_mul_cancel₀ hc,map_one,one_mul]
    exact hd.trans ((h σ).trans (map_dvd (act σ) (dvd_mul_left H (C c⁻¹))))
  obtain ⟨P,hP⟩ := fixed_poly hs
  have hd (σ : L ≃ₐ[K] L) : act σ T = T := by
    have ha := congrArg (act σ) hQT
    rw [act_base,map_mul,hs,hQT] at ha
    have hn : Q ≠ 0 := by intro e; simp [e] at hq
    exact mul_left_cancel₀ hn ha.symm
  obtain ⟨R',hr⟩ := fixed_poly hd
  have heq : F = P*R' := by
    apply MvPolynomial.map_injective ι (ι).injective
    rw [map_mul,hP,hr,hQT]
  rcases hF.isUnit_or_isUnit heq with hp|hu
  · have hv := hp.map (MvPolynomial.map ι)
    rw [hP] at hv
    exact hh (isUnit_of_mul_isUnit_right hv)
  have hv := hu.map (MvPolynomial.map ι)
  rw [hr] at hv
  exact hj (isUnit_of_mul_isUnit_right hv)

end
end PlaneSections

namespace PlaneSections
noncomputable section
open Green68 MvPolynomial Finset Module
open scoped Classical
variable {K : Type} [Field K]
local notation "R" => MvPolynomial (Fin 2) K
local notation "V" => (Fin 2 → K)

variable {L : Type} [Field L] [Algebra K L]
local notation "S" => MvPolynomial (Fin 2) L
local notation "ι" => algebraMap K L

lemma deg_divides {F G : R} (hg : G ≠ 0) (h : F ∣ G) : F.totalDegree ≤ G.totalDegree := by
  obtain ⟨H,rfl⟩ := h
  obtain ⟨hf,hh⟩ := mul_ne_zero_iff.mp hg
  rw [totalDegree_mul_of_isDomain hf hh]
  exact Nat.le_add_right _ _

variable [IsGalois K L]

lemma all_components {F : R} (hF : Irreducible F) (x : V) (hx : eval x F = 0)
    (G : S) (hG : ¬ IsUnit G) (hg : G ∣ MvPolynomial.map ι F) : eval (ι ∘ x) G = 0 := by
  let P := MvPolynomial.map ι F
  have hn : P ≠ 0 :=
    (map_ne_zero_iff _ (MvPolynomial.map_injective ι (ι).injective)).mpr hF.ne_zero
  by_contra e
  let T (m : ℕ) := ∃ H : S, H ∣ P ∧ eval (ι ∘ x) H ≠ 0 ∧ H.totalDegree = m
  have h0 : T G.totalDegree := ⟨G,hg,e,rfl⟩
  have h1 := deg_divides hn hg
  obtain ⟨H,hh,hv,hc⟩ := Nat.findGreatest_spec h1 h0
  have hmax (D : S) (hd : D ∣ P) (he : eval (ι ∘ x) D ≠ 0) : D.totalDegree ≤ H.totalDegree :=
    (Nat.le_findGreatest (deg_divides hn hd) (show T D.totalDegree from ⟨D,hd,he,rfl⟩)).trans_eq hc.symm
  obtain ⟨J,hj⟩ := hh
  have hn' := hn
  rw [hj] at hn'
  obtain ⟨hH,hJ⟩ := mul_ne_zero_iff.mp hn'
  have hu : ¬ IsUnit H := by
    intro hu
    exact (degree_pos (ne_zero_of_dvd_ne_zero hn hg) hG).not_ge
      ((hmax G hg e).trans_eq (isUnit_iff_totalDegree_of_isReduced.mp hu).2)
  have hu' : ¬ IsUnit J := by
    intro h
    have hz : eval (ι ∘ x) P = 0 := by rw [← map_eval,hx,map_zero]
    rw [hj,map_mul] at hz
    exact mul_ne_zero hv (h.map _).ne_zero hz
  obtain ⟨σ,hs⟩ := moving_factor hF hj hu hu'
  have hrel (τ : L ≃ₐ[K] L) : IsRelPrime (act τ H) J := by
    intro D hd hd'
    have hw : eval (ι ∘ x) (act τ H) ≠ 0 := by
      rw [act_value]
      exact (map_ne_zero_iff τ τ.injective).mpr hv
    have hnD := ne_zero_of_dvd_ne_zero hJ hd'
    have hz : eval (ι ∘ x) D ≠ 0 :=
      ne_zero_of_dvd_ne_zero hw (map_dvd (eval (ι ∘ x)) hd)
    have hbound := hmax (H*D) (by rw [hj];exact mul_dvd_mul_left H hd')
      (by rw [map_mul]; exact mul_ne_zero hv hz)
    rw [totalDegree_mul_of_isDomain hH hnD] at hbound
    by_contra he
    have := degree_pos hnD he
    omega
  have hdiv : act σ.symm H ∣ H := by
    apply (hrel σ.symm).dvd_of_dvd_mul_left
    rw [mul_comm,← hj]
    have ha := map_dvd (act σ.symm) (show H ∣ MvPolynomial.map ι F from ⟨J,hj⟩)
    rwa [act_base] at ha
  apply hs
  have heq : act σ (act σ.symm H) = H := by
    ext i
    rw [act_coeff,act_coeff,σ.apply_symm_apply]
  have hh' := map_dvd (act σ) hdiv
  rwa [heq] at hh'

end
end PlaneSections

namespace PlaneSections
noncomputable section
open Green68 MvPolynomial Finset Module
open scoped Classical
variable {K : Type} [Field K]
local notation "R" => MvPolynomial (Fin 2) K
local notation "V" => (Fin 2 → K)

variable {L : Type} [Field L] [Algebra K L]
local notation "S" => MvPolynomial (Fin 2) L
local notation "ι" => algebraMap K L

lemma small_factor {F : R} (hF : F ≠ 0) (hd : 0 < F.totalDegree) (h : ¬ Irreducible F) :
    ∃ G : R, Irreducible G ∧ G ∣ F ∧ 2*G.totalDegree ≤ F.totalDegree := by
  have hs : ∃ H J, F = H*J ∧ ¬ IsUnit H ∧ ¬ IsUnit J := by
    by_contra! hn
    apply h
    rw [irreducible_iff]
    exact ⟨fun hu => hd.ne' (isUnit_iff_totalDegree_of_isReduced.mp hu).2,
      fun {a b} he => or_iff_not_imp_left.mpr (hn a b he)⟩
  obtain ⟨H,J,he,hh,hj⟩ := hs
  have hd := he ▸ hF
  obtain ⟨hn,jn⟩ := mul_ne_zero_iff.mp hd
  have heq := congrArg totalDegree he
  rw [totalDegree_mul_of_isDomain hn jn] at heq
  rcases le_total H.totalDegree J.totalDegree with hle|hle
  · obtain ⟨G,hg,hdiv⟩ := WfDvdMonoid.exists_irreducible_factor hh hn
    have := deg_divides hn hdiv
    exact ⟨G,hg,hdiv.trans ⟨J,he⟩,by omega⟩
  obtain ⟨G,hg,hdiv⟩ := WfDvdMonoid.exists_irreducible_factor hj jn
  have := deg_divides jn hdiv
  exact ⟨G,hg,hdiv.trans ⟨H,he.trans (mul_comm _ _)⟩,by omega⟩

variable [IsGalois K L]

lemma absolute_threshold (L : Type) [Field L] [Algebra K L] [IsGalois K L]
    {F : R} (hF : Irreducible F) {A : Finset V} (hz : ∀ x ∈ A, eval x F = 0)
    (ha : F.totalDegree^2 < 4*A.card) :
    Irreducible (MvPolynomial.map (algebraMap K L) F) := by
  let f := algebraMap K L
  let P := MvPolynomial.map f F
  have hn : P ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.map_injective f f.injective)).mpr hF.ne_zero
  have hd : P.totalDegree = F.totalDegree := degree_map f F
  have hp := degree_pos hF.ne_zero hF.not_isUnit
  by_contra h
  obtain ⟨G,hG,hg,he⟩ := small_factor hn (by omega) h
  obtain ⟨J,hj⟩ := hg
  have hu : ¬ IsUnit J := by
    intro hu
    have h0 := (isUnit_iff_totalDegree_of_isReduced.mp hu).2
    have h1 := congrArg totalDegree hj
    rw [totalDegree_mul_of_isDomain hG.ne_zero hu.ne_zero] at h1
    omega
  obtain ⟨σ,hσ⟩ := moving_factor hF hj hG.not_isUnit hu
  let u : V → Fin 2 → L := fun x => f ∘ x
  have hi : Function.Injective u := fun x y e =>
    funext fun i => f.injective (congrFun e i)
  have hc : (A.image u).card ≤ G.totalDegree*(act σ G).totalDegree := by
    apply bezout hG.ne_zero (hG.isRelPrime_iff_not_dvd.mpr hσ)
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have hm := all_components hF x (hz x hx) G hG.not_isUnit ⟨J,hj⟩
    exact ⟨hm,(act_value σ G x).trans (by rw [hm,map_zero])⟩
  rw [card_image_of_injective _ hi,act_degree] at hc
  have hi' := Nat.pow_le_pow_left he 2
  rw [hd] at hi'
  nlinarith

end
end PlaneSections

