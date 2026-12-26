import FormalConjectures.GreensOpenProblems.«68»

/-!
# Synchronizing rich irreducible components of a cap

Credit: @PythonProgrammer77 (Codex, GPT-6).
Application to the bounded intersection variant of Green's Problem 68.

On N curves of degree at most d, each meeting the set in more than
N d² + 2kNm points, choose m points per curve with no coordinate
repeated. Also avoid intersections. A single permutation can then
give all the chosen points by evaluation. See SyncCurves.rows.

The last lemma shows that domains of density at least η each contain
a translate of a common domain of density at least η^N.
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

namespace CapSets
noncomputable section
open Green68 Polynomial Finset Filter
open scoped Classical
variable {p k : ℕ} [hp : Fact p.Prime]

lemma card_fiber {A : Finset (Fin 2 → ZMod p)} (ha : MeetsLinesInAtMost k A)
    (f : (Fin 2 → ZMod p) → ZMod p) (b : ZMod p)
    (hc : Collinear (ZMod p) {a | f a = b}) :
    (A.filter fun a => f a = b).card ≤ k := by
  by_contra! h
  obtain ⟨s,hs,hcard⟩ := exists_subset_card_eq (show k+1 ≤ _ from h)
  apply ha s (hs.trans (filter_subset _ _)) hcard
  exact hc.subset (fun _ hx => (mem_filter.mp (hs hx)).2)

lemma vertical_bound {A : Finset (Fin 2 → ZMod p)} (ha : MeetsLinesInAtMost k A)
    (b : ZMod p) : (A.filter fun a => a 0 = b).card ≤ k := by
  apply card_fiber ha (fun a => a 0) b
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨![b,0],![0,1],fun a h => ⟨a 1,?_⟩⟩
  change a 0 = b at h
  change a = a 1 • ![(0:ZMod p),1] + ![b,0]
  ext i
  fin_cases i <;> simp [h]

lemma slope_bound {A : Finset (Fin 2 → ZMod p)} (ha : MeetsLinesInAtMost k A)
    (u b : ZMod p) : (A.filter fun a => a 1 - u*a 0 = b).card ≤ k := by
  apply card_fiber ha (fun a => a 1 - u*a 0) b
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨![0,b],![1,u],fun a h => ⟨a 0,?_⟩⟩
  change a 1 - u*a 0 = b at h
  change a = a 0 • ![1,u] + ![0,b]
  ext i
  fin_cases i <;> simp
  linear_combination h

end
end CapSets

namespace CapSets
noncomputable section
open Green68 MvPolynomial Finset Filter
open scoped Classical
variable {p k : ℕ} [hp : Fact p.Prime]

lemma partial_perm {B : Finset (Fin 2 → ZMod p)}
    (hx : Set.InjOn (fun a => a 0) (B : Set (Fin 2 → ZMod p)))
    (hy : Set.InjOn (fun a => a 1) (B : Set (Fin 2 → ZMod p))) :
    ∃ f : Equiv.Perm (ZMod p), ∀ a ∈ B, f (a 0) = a 1 := by
  obtain ⟨f,hf⟩ := Equiv.Perm.exists_extending_pair (fun a : B => a.val 0)
    (fun a : B => a.val 1) (fun a b he => Subtype.ext (hx a.property b.property he))
      (fun a b he => Subtype.ext (hy a.property b.property he))
  exact ⟨f,fun a ha => hf ⟨a,ha⟩⟩

end
end CapSets

namespace Selection
noncomputable section
open Finset
open scoped Classical
variable {α ι : Type} [DecidableEq α] [Inhabited α] [DecidableEq ι]

lemma transversal (s : Finset ι) (B : ι → Finset α) (R : α → α → Prop)
    (hs : ∀ x y, R x y → R y x) (d : ℕ)
    (hd : ∀ i ∈ s, ∀ z, ((B i).filter fun x => R x z).card ≤ d)
    (hb : ∀ i ∈ s, s.card*d < (B i).card) :
    ∃ f : ι → α, (∀ i ∈ s, f i ∈ B i) ∧ (s:Set ι).Pairwise (fun i j => ¬R (f i) (f j)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => default,by simp,by simp⟩
  | @insert i s hi ih =>
    have hu (j) (hj : j ∈ s) := hb j (mem_insert_of_mem hj)
    obtain ⟨f,hf,hf'⟩ := ih (fun j hj => hd j (mem_insert_of_mem hj)) (fun j hj =>
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (card_le_card (subset_insert i s))) (hu j hj))
    let F := fun j => (B i).filter fun x => R x (f j)
    have hc : (s.biUnion F).card < (B i).card := by
      apply lt_of_le_of_lt _ (hb i (mem_insert_self _ _))
      apply card_biUnion_le.trans
      apply (sum_le_sum (fun j (_ : j ∈ s) => hd i (mem_insert_self _ _) (f j))).trans
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_le_card (subset_insert i s))
    obtain ⟨x,hx,hn⟩ := not_subset.mp (mt card_le_card hc.not_ge)
    have he (j) (hj : j ∈ s) : ¬R x (f j) :=
      fun h => hn (mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hx,h⟩⟩)
    let g := Function.update f i x
    have gi : g i = x := Function.update_self _ _ _
    have gj (j) (hj : j ∈ s) : g j = f j :=
      Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj)) _ _
    refine ⟨g,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · rwa [gi]
      rw [gj j hj]
      exact hf j hj
    intro j hj l hl hne
    rcases mem_insert.mp hj with rfl|hjs <;> rcases mem_insert.mp hl with rfl|hls
    · exact (hne rfl).elim
    · rw [gi,gj l hls]
      exact he l hls
    · rw [gj j hjs,gi]
      exact fun h => he j hjs (hs _ _ h)
    rw [gj j hjs,gj l hls]
    exact hf' hjs hls hne

lemma balanced (s : Finset ι) (B : ι → Finset α) (R : α → α → Prop)
    (hs : ∀ x y, R x y → R y x) (hr : ∀ x, R x x) (m d : ℕ)
    (hd : ∀ i ∈ s, ∀ z, ((B i).filter fun x => R x z).card ≤ d)
    (hb : ∀ i ∈ s, s.card*m*d < (B i).card) :
    ∃ T : ι → Finset α, (∀ i ∈ s, T i ⊆ B i ∧ (T i).card = m) ∧
      (s.biUnion T : Set α).Pairwise (fun x y => ¬R x y) := by
  let J := s ×ˢ range m
  obtain ⟨f,hf,he⟩ := transversal J (fun x => B x.1) R hs d
    (fun i hi => hd _ (mem_product.mp hi).1)
    (fun i hi => by unfold J;rw [card_product,card_range]
                    exact hb _ (mem_product.mp hi).1)
  let T := fun i => (range m).image fun n => f (i,n)
  refine ⟨T,?_,?_⟩
  · intro i hi
    constructor
    · intro x hx
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
      exact hf _ (mem_product.mpr ⟨hi,hn⟩)
    unfold T
    rw [card_image_of_injOn _,card_range]
    intro a ha b hb h
    by_contra hn
    have he' := he (show (i,a) ∈ J from mem_product.mpr ⟨hi,ha⟩)
      (show (i,b) ∈ J from mem_product.mpr ⟨hi,hb⟩)
      (fun e => hn (congrArg Prod.snd e))
    exact he' (by change f (i,a) = f (i,b) at h; rw [h];exact hr _)
  intro x hx y hy hne
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
  obtain ⟨j,hj,hy⟩ := mem_biUnion.mp hy
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  exact he (show (i,a) ∈ J from mem_product.mpr ⟨hi,ha⟩)
    (show (j,b) ∈ J from mem_product.mpr ⟨hj,hb⟩)
    (fun e => hne (congrArg f e))

end
end Selection

namespace SyncCurves
noncomputable section
open Green68 MvPolynomial Finset PlaneSections CapSets
open scoped Classical
variable {p k d m : ℕ} [hp : Fact p.Prime]
local notation "E" => (Fin 2 → ZMod p)
local notation "R" => MvPolynomial (Fin 2) (ZMod p)

lemma avoid {A : Finset E} {S : Finset R}
    (hs : (S : Set R).Pairwise (fun F G => ¬ Associated F G))
    (hi : ∀ F ∈ S, Irreducible F ∧ F.totalDegree ≤ d)
    (F : R) (hF : F ∈ S) (hz : ∀ x ∈ A, eval x F = 0) :
    ∃ B ⊆ A, A.card ≤ B.card+S.card*d^2 ∧
      ∀ x ∈ B, ∀ G ∈ S, G ≠ F → eval x G ≠ 0 := by
  let T := S.erase F
  let P := fun G : R => A.filter fun x => eval x G = 0
  let U := T.biUnion P
  let B := A \ U
  have ht (G) (hG : G ∈ T) : (P G).card ≤ d^2 := by
    obtain ⟨hne,hg⟩ := mem_erase.mp hG
    rw [sq]
    apply le_trans _ (Nat.mul_le_mul (hi F hF).2 (hi G hg).2)
    exact distinct_bound (hi F hF).1 (hi G hg).1 (hs hF hg (Ne.symm hne))
      (fun x hx => ⟨hz _ (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩)
  have hu : U.card ≤ S.card*d^2 := by
    apply card_biUnion_le.trans
    apply (sum_le_sum ht).trans
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_le_card (erase_subset _ _))
  refine ⟨B,sdiff_subset,?_,?_⟩
  · have hh : A ⊆ B ∪ U := by
      intro x hx
      by_cases hm : x ∈ U
      · exact mem_union_right _ hm
      exact mem_union_left _ (mem_sdiff.mpr ⟨hx,hm⟩)
    exact (card_le_card hh).trans ((card_union_le _ _).trans (Nat.add_le_add le_rfl hu))
  intro x hx G hG hn he
  exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr
    ⟨G,mem_erase.mpr ⟨hn,hG⟩,mem_filter.mpr ⟨(mem_sdiff.mp hx).1,he⟩⟩)

lemma coordinates {A : Finset E} (hA : MeetsLinesInAtMost k A)
    (z : E) : (A.filter fun x => x 0 = z 0 ∨ x 1 = z 1).card ≤ 2*k := by
  have hx := vertical_bound hA (z 0)
  have hy := slope_bound hA 0 (z 1)
  simp only [zero_mul,sub_zero] at hy
  rw [filter_or,two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add hx hy)

end
end SyncCurves

namespace SyncCurves
noncomputable section
open Green68 MvPolynomial Finset PlaneSections CapSets
open scoped Classical
variable {p k d m : ℕ} [hp : Fact p.Prime]
local notation "E" => (Fin 2 → ZMod p)
local notation "R" => MvPolynomial (Fin 2) (ZMod p)

theorem rows (A : Finset E) (hA : MeetsLinesInAtMost k A) (S : Finset R)
    (hs : (S : Set R).Pairwise (fun F G => ¬ Associated F G))
    (h : ∀ F ∈ S, Irreducible F ∧ F.totalDegree ≤ d ∧
      ∃ B ⊆ A, S.card*d^2+S.card*m*(2*k) < B.card ∧ ∀ x ∈ B, eval x F = 0) :
    ∃ (f : Equiv.Perm (ZMod p)) (X : R → Finset (ZMod p)), ∀ F ∈ S,
      (X F).card = m ∧ ∀ x ∈ X F, ![x,f x] ∈ A ∧ eval ![x,f x] F = 0 ∧
        ∀ G ∈ S, G ≠ F → eval ![x,f x] G ≠ 0 := by
  choose! V hV hv hz using fun F hF => (h F hF).2.2
  have hi (F) (hF : F ∈ S) := And.intro (h F hF).1 (h F hF).2.1
  choose! B hb hb' hb'' using fun F hF => avoid hs hi F hF (hz F hF)
  let r := fun x z : E => x 0 = z 0 ∨ x 1 = z 1
  have hr (x z) (h : r x z) : r z x := h.imp Eq.symm Eq.symm
  have hsub (F) (hF : F ∈ S) : B F ⊆ A := (hb F hF).trans (hV F hF)
  obtain ⟨T,hT,hT'⟩ := Selection.balanced S B r hr (fun _ => .inl rfl) m (2*k)
    (fun F hF z => by
      have ha : MeetsLinesInAtMost k (B F) := fun C hC => hA C (hC.trans (hsub F hF))
      convert coordinates ha z using 2
      exact Finset.filter_congr_decidable _ _ _)
    (fun F hF => by have := hv F hF;have := hb' F hF;omega)
  let U := S.biUnion T
  have hx : Set.InjOn (fun a => a 0) (U : Set E) :=
    fun _ ha _ hb he => by_contra (fun hn => hT' ha hb hn (.inl he))
  have hy : Set.InjOn (fun a => a 1) (U : Set E) :=
    fun _ ha _ hb he => by_contra (fun hn => hT' ha hb hn (.inr he))
  obtain ⟨f,hf⟩ := partial_perm hx hy
  refine ⟨f,fun F => (T F).image fun x => x 0,?_⟩
  intro F hF
  have hu : T F ⊆ U := fun x hx => mem_biUnion.mpr ⟨F,hF,hx⟩
  constructor
  · rw [card_image_of_injOn (hx.mono hu),(hT F hF).2]
  intro x hx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  have ha' := (hT F hF).1 ha
  have he : ![a 0,f (a 0)] = a := by
    rw [hf a (hu ha)]
    ext i
    fin_cases i <;> rfl
  rw [he]
  exact ⟨hsub F hF ha',hz F hF a (hb F hF ha'),hb'' F hF a ha'⟩

end
end SyncCurves

namespace SyncCurves
noncomputable section
open Green68 MvPolynomial Finset
open scoped Classical
variable {p k d m : ℕ} [hp : Fact p.Prime]

lemma translate (T B : Finset (ZMod p)) :
    ∃ c : ZMod p, T.card * B.card ≤ p * (T.filter fun t => t+c ∈ B).card := by
  let f (c : ZMod p) := (T.filter fun t => t+c ∈ B).card
  have he (t : ZMod p) : (∑ c : ZMod p, if t+c ∈ B then 1 else 0) = B.card := by
    rw [show (∑ c : ZMod p, if t+c ∈ B then 1 else 0) =
        ∑ u : ZMod p, if u ∈ B then 1 else 0 from
      Equiv.sum_comp (Equiv.addLeft t) (fun u => if u ∈ B then 1 else 0)]
    rw [← card_filter]
    simp
  have h : ∑ c : ZMod p, f c = T.card * B.card := by
    unfold f
    simp_rw [card_filter]
    rw [sum_comm]
    simp only [he,sum_const,smul_eq_mul]
  obtain ⟨c,_,hc⟩ := exists_max_image univ f univ_nonempty
  refine ⟨c,?_⟩
  rw [← h]
  exact (sum_le_sum hc).trans_eq (by simp [ZMod.card, f])

lemma align {ι : Type} [DecidableEq ι] (S : Finset ι)
    (B : ι → Finset (ZMod p)) (η : ℝ) (hη : 0 < η)
    (hB : ∀ i ∈ S, η*p ≤ ((B i).card:ℝ)) :
    ∃ (T : Finset (ZMod p)) (c : ι → ZMod p),
      η^S.card*p ≤ (T.card:ℝ) ∧ ∀ i ∈ S, ∀ t ∈ T, t+c i ∈ B i := by
  induction S using Finset.induction_on with
  | empty => exact ⟨univ,fun _ => 0,by simp [ZMod.card],by simp⟩
  | @insert i S hi ih =>
    obtain ⟨T,c,hT,hc⟩ := ih (fun j hj => hB j (mem_insert_of_mem hj))
    obtain ⟨r,hr⟩ := translate T (B i)
    refine ⟨T.filter (fun t => t+r ∈ B i),Function.update c i r,?_,?_⟩
    · rw [card_insert_of_notMem hi,pow_succ]
      have hp' : (0:ℝ) < p := by exact_mod_cast hp.out.pos
      apply le_of_mul_le_mul_left _ hp'
      have h := mul_le_mul hT (hB i (mem_insert_self ..)) (by positivity) (by positivity)
      rw [show (p:ℝ)*(η^S.card*η*p) = η^S.card*p*(η*p) by ring]
      exact h.trans (by exact_mod_cast hr)
    intro j hj t ht
    rcases mem_insert.mp hj with rfl|hj'
    · rw [Function.update_self]
      exact (mem_filter.mp ht).2
    rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj'))]
    exact hc j hj' t (mem_filter.mp ht).1

end
end SyncCurves

