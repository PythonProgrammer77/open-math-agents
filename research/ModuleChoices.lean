import Mathlib

/-!
# Faithfully flat descent of projectivity, and fpqc descent for differentials

Credit: @PythonProgrammer77, Codex (GPT-6).
Source: MO 134596, prochet, 2013. The projectivity theorem is classical
(Raynaud and Gruson, see also Alexander Perry, arXiv 1011.0038).
Thanks to @alecdibble for pointing to Perry and the exact sequence.

Here is a direct proof using the tensor presentation of the elements,
finite systems of linear equations, and Zorn's lemma. No finiteness
on the module or on the algebra is required.

First prove lifting through a surjection whose domain has S-scalars.
A splitting over S gives a finite expansion σ for each element of M.
A set J is closed if these expansions stay inside J. Preserve the values
of a lift on J while adding the closure of any single new element.

To do this, solve finite systems by faithful flatness. A second use of σ
in finite_tensor expresses the desired tensor values in terms of actual
linear maps vanishing on J. To fix the previous values on a finite set
we solve one step ahead on its supports. The resulting sequence
stabilizes pointwise on the closure. The same finite expansions allow
patching compatible lifts on chains of closed sets.

Finally apply this lifting property to the tensor of any surjection,
including a quotient coordinate to force values back into the original
module. For the application to differentials use Jacobi-Zariski and
split the resulting short exact sequence after tensoring.
-/

namespace ProjectiveDescent
open TensorProduct
universe u
variable {R S M P Q : Type u} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P] [Module S P]
  [IsScalarTower R S P] [AddCommGroup Q] [Module R Q]

section
variable (σ : M →ₗ[R] M →₀ S)
variable (hσ : ∀ x : M, ∑ i ∈ (σ x).support, σ x i ⊗ₜ[R] i = (1 : S) ⊗ₜ[R] x)
include hσ

lemma reproduce (f : M →ₗ[R] P) (x : M) :
    ∑ i ∈ (σ x).support, σ x i • f i = f x := by
  simpa only [map_sum,LinearMap.liftBaseChange_tmul,one_smul] using
    congrArg (f.liftBaseChange S) (hσ x)

omit hσ in
lemma splitting [Module.Projective S (S ⊗[R] M)] :
    ∃ σ : M →ₗ[R] M →₀ S, ∀ x : M, ∑ i ∈ (σ x).support, σ x i ⊗ₜ[R] i =
      (1 : S) ⊗ₜ[R] x := by
  let a := TensorProduct.mk R S M (1 : S)
  let f := Finsupp.linearCombination S a
  have hs : Function.Surjective f := by
    intro z
    induction z with
    | zero => exact ⟨0,map_zero _⟩
    | tmul s m =>
      refine ⟨Finsupp.single m s,?_⟩
      simp [f,a,Finsupp.linearCombination_single,smul_tmul']
    | add _ _ hx hy =>
      obtain ⟨x,rfl⟩ := hx
      obtain ⟨y,rfl⟩ := hy
      exact ⟨x+y,map_add f x y⟩
  obtain ⟨g,hg⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  refine ⟨(g.restrictScalars R).comp a,fun x => ?_⟩
  have h : f (g (a x)) = a x := DFunLike.congr_fun hg (a x)
  simpa only [f,Finsupp.linearCombination_apply,Finsupp.sum, a, LinearMap.comp_apply,
    LinearMap.coe_restrictScalars,TensorProduct.mk_apply,smul_tmul',smul_eq_mul,mul_one] using h

end

section
lemma descend [Module.FaithfullyFlat R S]
    (f : M →ₗ[R] Q) (q : Q) (t : S ⊗[R] M)
    (ht : f.lTensor S t = 1 ⊗ₜ[R] q) : ∃ m, f m = q := by
  apply LinearMap.mem_range.mp
  apply (Submodule.Quotient.mk_eq_zero f.range).mp
  apply (Module.FaithfullyFlat.one_tmul_eq_zero_iff R _ (A := S) _).mp
  have h : f.range.mkQ.comp f = 0 := LinearMap.range_le_ker_iff.mp (by simp)
  change (1 : S) ⊗ₜ[R] f.range.mkQ q = 0
  rw [← LinearMap.lTensor_tmul,← ht,← LinearMap.lTensor_comp_apply,h,LinearMap.lTensor_zero,
    LinearMap.zero_apply]

lemma pi_tensor {ι : Type u} [Finite ι] (g : ι → M →ₗ[R] Q) (q : ι → Q)
    (t : S ⊗[R] M) (h : ∀ i, (g i).lTensor S t = 1 ⊗ₜ[R] q i) :
    (LinearMap.pi g).lTensor S t = 1 ⊗ₜ[R] q := by
  classical
  let _ := Fintype.ofFinite ι
  apply (TensorProduct.piRight R R S (fun _ : ι => Q)).injective
  rw [piRight_apply,piRight_apply,piRightHom_tmul]
  funext i
  refine Eq.trans ?_ (h i)
  clear h
  induction t with
  | zero => simp
  | tmul s m => simp
  | add _ _ hx hy => simp only [map_add,Pi.add_apply,hx,hy]

omit [Module S P] [IsScalarTower R S P] in
lemma constraints [Module.FaithfullyFlat R S] {ι κ : Type u} [Finite ι] [Finite κ]
    (g : ι → M →ₗ[R] Q) (a : κ → M →ₗ[R] P)
    (q : ι → Q) (t : S ⊗[R] M) (h : ∀ i, (g i).lTensor S t = 1 ⊗ₜ[R] q i)
    (hz : ∀ i, (a i).lTensor S t = 0) :
    ∃ x, (∀ i, g i x = q i) ∧ (∀ i, a i x = 0) := by
  let L := (LinearMap.pi g).prod (LinearMap.pi a)
  have hu : L.lTensor S t = 1 ⊗ₜ[R] (q,(0 : κ → P)) := by
    apply (TensorProduct.prodRight R R S (ι → Q) (κ → P)).injective
    rw [prodRight_tmul]
    have h₀ := pi_tensor a 0 t (by simpa using hz)
    change _ = (1 ⊗ₜ[R] q, (1 : S) ⊗ₜ[R] (0 : κ → P))
    rw [← pi_tensor g q t h,← h₀]
    clear h hz h₀
    induction t with
    | zero => simp;rfl
    | tmul s m => simp [L]
    | add _ _ hx hy => rw [map_add,map_add,hx,hy,map_add,map_add];rfl
  obtain ⟨x,hx⟩ := descend L _ t hu
  exact ⟨x,congrFun (congrArg Prod.fst hx),congrFun (congrArg Prod.snd hx)⟩

end

section
variable (σ : M →ₗ[R] M →₀ S)
variable (hσ : ∀ x : M, ∑ i ∈ (σ x).support, σ x i ⊗ₜ[R] i = (1 : S) ⊗ₜ[R] x)
include hσ

lemma finite_tensor {J : Set M} (hj : ∀ x ∈ J, ∀ i ∈ (σ x).support, i ∈ J)
    (Z : Submodule R (M →ₗ[R] P)) (hz : ∀ f, f ∈ Z ↔ ∀ i ∈ J, f i = 0)
    (E : M → Z →ₗ[R] P) (he : ∀ x f, E x f = f.val x)
    (D : M →ₗ[R] S ⊗[R] P) (hd : ∀ x ∈ J, D x = 0) (G : Finset M) :
    ∃ W : S ⊗[R] Z, ∀ x ∈ G, (E x).lTensor S W = D x := by
  classical
  let U := G.biUnion fun x => (σ x).support
  let A (j : M) : P →ₗ[R] Z := by
    by_cases h : j ∈ J
    · exact 0
    let a : P →ₗ[R] M →ₗ[R] P := LinearMap.mk₂ R (fun p x => σ x j • p)
      (by intros;simp [smul_add]) (by intros;exact smul_comm .. )
      (by intros;simp [add_smul]) (by intros;simp [smul_assoc])
    refine a.codRestrict Z fun p => (hz _).mpr ?_
    intro x hx
    have e : σ x j = 0 := by
      by_contra hn
      exact h (hj x hx j (Finsupp.mem_support_iff.mpr hn))
    change σ x j • p = 0
    rw [e,zero_smul]
  let c := TensorProduct.comm R S P
  have ht (x j : M) :
      c ((E x).lTensor S ((A j).lTensor S (D j))) = σ x j • c (D j) := by
    by_cases h : j ∈ J
    · simp [hd j h]
    have ha (p : P) : E x (A j p) = σ x j • p := by
      rw [he]
      simp only [A,dif_neg h]
      rfl
    generalize D j = t
    induction t with
    | zero => simp
    | tmul s p => simp [c,ha,smul_tmul']
    | add _ _ ih₁ ih₂ => rw [map_add,map_add,map_add,ih₁,ih₂,map_add,smul_add]
  refine ⟨∑ j ∈ U, (A j).lTensor S (D j),fun x hx => c.injective ?_⟩
  rw [map_sum,map_sum]
  simp_rw [ht]
  have hs : (σ x).support ⊆ U := Finset.subset_biUnion_of_mem (fun x => (σ x).support) hx
  rw [← Finset.sum_subset hs (fun j _ hn => by
    rw [Finsupp.notMem_support_iff.mp hn,zero_smul])]
  exact reproduce σ hσ (c.toLinearMap.comp D) x

end

section
variable (σ : M →ₗ[R] M →₀ S)
variable (hσ : ∀ x : M, ∑ i ∈ (σ x).support, σ x i ⊗ₜ[R] i = (1 : S) ⊗ₜ[R] x)
include hσ

lemma approximate [Module.FaithfullyFlat R S]
    {J : Set M} (hj : ∀ x ∈ J, ∀ i ∈ (σ x).support, i ∈ J)
    (e : P →ₗ[R] Q) (he : Function.Surjective e) (δ : M →ₗ[R] Q)
    (hd : ∀ x ∈ J, δ x = 0) (F G : Finset M) (hfg : F ⊆ G)
    (hf : ∀ x ∈ F, ∀ j ∈ (σ x).support, δ j = 0) :
    ∃ f : M →ₗ[R] P, (∀ x ∈ J, f x = 0) ∧ (∀ x ∈ F, f x = 0) ∧
      ∀ x ∈ G, e (f x) = δ x := by
  classical
  choose t ht using he
  let p := fun x => t (δ x) - t 0
  let D := ((Finsupp.linearCombination S (fun x => (1 : S) ⊗ₜ[R] p x)).restrictScalars R).comp σ
  have hd' (x : M) : D x = ∑ i ∈ (σ x).support, σ x i ⊗ₜ[R] p i := by
    simp only [D,LinearMap.comp_apply,LinearMap.coe_restrictScalars,
      Finsupp.linearCombination_apply,Finsupp.sum,smul_tmul',smul_eq_mul,mul_one]
  have zero (x : M) (h : ∀ j ∈ (σ x).support, δ j = 0) : D x = 0 := by
    rw [hd']
    exact Finset.sum_eq_zero fun j hj' => by simp [p,h j hj']
  have lift (x : M) : e.lTensor S (D x) = 1 ⊗ₜ[R] δ x := by
    rw [hd',map_sum]
    simpa only [LinearMap.lTensor_tmul,p,map_sub,ht,sub_zero,map_sum] using
      congrArg (δ.lTensor S) (hσ x)
  let Z : Submodule R (M →ₗ[R] P) :=
    { carrier := {f | ∀ x ∈ J, f x = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun {a b} ha hb x hx => by rw [LinearMap.add_apply,ha x hx,hb x hx,add_zero]
      smul_mem' := fun r a ha x hx => by rw [LinearMap.smul_apply,ha x hx,smul_zero] }
  let E (x : M) : Z →ₗ[R] P := (LinearMap.applyₗ x).comp Z.subtype
  obtain ⟨w,hw⟩ := finite_tensor σ hσ hj Z (fun _ => Iff.rfl) E (fun _ _ => rfl)
    D (fun x hx => zero x (fun j h => hd j (hj x hx j h))) G
  obtain ⟨y,hy,hy'⟩ := constraints (fun x : G => e.comp (E x.val)) (fun x : F => E x.val)
    (fun x => δ x.val) w
    (fun x => by rw [LinearMap.lTensor_comp_apply,hw _ x.property,lift])
    (fun x => by rw [hw _ (hfg x.property),zero _ (hf x.val x.property)])
  exact ⟨y.val,y.property,fun x hx => hy' ⟨x,hx⟩,fun x hx => hy ⟨x,hx⟩⟩

end

section
variable (σ : M →ₗ[R] M →₀ S)
variable (hσ : ∀ x : M, ∑ i ∈ (σ x).support, σ x i ⊗ₜ[R] i = (1 : S) ⊗ₜ[R] x)
include hσ
variable [Module.FaithfullyFlat R S]
variable {J : Set M} (hj : ∀ x ∈ J, ∀ i ∈ (σ x).support, i ∈ J)
  (e : P →ₗ[R] Q) (he : Function.Surjective e) (d : M →ₗ[R] Q)
  (a : M →ₗ[R] P) (ha : ∀ x ∈ J, e (a x) = d x)
include hj he ha

lemma refine_step (F G : Finset M) (hfg : F ⊆ G)
    (hf : ∀ x ∈ F, ∀ j ∈ (σ x).support, e (a j) = d j) :
    ∃ b : M →ₗ[R] P, (∀ x ∈ J, b x = a x) ∧ (∀ x ∈ F, b x = a x) ∧
      ∀ x ∈ G, e (b x) = d x := by
  obtain ⟨f,hf,h₁,h₂⟩ := approximate σ hσ hj e he (d - e.comp a)
    (fun x hx => sub_eq_zero.mpr (ha x hx).symm) F G hfg
    (fun x hx j jh => sub_eq_zero.mpr (hf x hx j jh).symm)
  refine ⟨f+a,fun x hx => by simp [hf x hx],fun x hx => by simp [h₁ x hx],?_⟩
  intro x hx
  rw [LinearMap.add_apply,map_add,h₂ x hx,LinearMap.sub_apply,LinearMap.comp_apply,sub_add_cancel]

lemma successive (U : ℕ → Finset M) (h₀ : U 0 = ∅)
    (hU : Monotone U) (hS : ∀ n, ∀ x ∈ U n, (σ x).support ⊆ U (n+1)) :
    ∃ b : ℕ → M →ₗ[R] P, (∀ n, ∀ x ∈ J, b n x = a x) ∧
      (∀ n, ∀ x ∈ U (n+1), e (b n x) = d x) ∧
      (∀ n m, n ≤ m → ∀ x ∈ U n, b m x = b n x) := by
  let V (n : ℕ) := {f : M →ₗ[R] P // (∀ x ∈ J, f x = a x) ∧
    ∀ x ∈ U (n+1), e (f x) = d x}
  obtain ⟨g,hg,_,hg'⟩ := refine_step σ hσ hj e he d a ha (U 0) (U (0+1))
    (hU (by omega)) (by simp [h₀])
  have nextV (n : ℕ) (f : V n) :
      ∃ b : V (n+1), ∀ x ∈ U n, b.val x = f.val x := by
    obtain ⟨b,hb,hb',hc⟩ := refine_step σ hσ hj e he d f.val
      (fun x hx => by rw [f.property.1 x hx,ha x hx]) (U n) (U (n+1+1))
      (hU (by omega)) (fun x hx j jh => f.property.2 j (hS n x hx jh))
    exact ⟨⟨b,fun x hx => (hb x hx).trans (f.property.1 x hx),hc⟩,hb'⟩
  choose step hs using nextV
  let v : ∀ n, V n := Nat.rec ⟨g,hg,hg'⟩ step
  refine ⟨fun n => (v n).val,fun n => (v n).property.1,fun n => (v n).property.2,?_⟩
  intro n m hnm x hx
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hm ih => exact (hs m (v m) x (hU hm hx)).trans ih

end

section
variable (σ : M →ₗ[R] M →₀ S)
variable (hσ : ∀ x : M, ∑ i ∈ (σ x).support, σ x i ⊗ₜ[R] i = (1 : S) ⊗ₜ[R] x)
include hσ

lemma assemble (J : Set M) (v : M → P)
    (h : ∀ x ∈ J, ∃ f : M →ₗ[R] P, f x = v x ∧
      ∀ j ∈ (σ x).support, f j = v j) :
    ∃ f : M →ₗ[R] P, ∀ x ∈ J, f x = v x := by
  refine ⟨((Finsupp.linearCombination S v).restrictScalars R).comp σ,?_⟩
  intro x hx
  obtain ⟨f,hx',hf⟩ := h x hx
  simp only [LinearMap.comp_apply,LinearMap.coe_restrictScalars,
    Finsupp.linearCombination_apply,Finsupp.sum]
  refine Eq.trans (Finset.sum_congr rfl ?_) ((reproduce σ hσ f x).trans hx')
  exact fun i hi => by rw [hf i hi]

variable [Module.FaithfullyFlat R S]
variable {J : Set M} (hj : ∀ x ∈ J, ∀ i ∈ (σ x).support, i ∈ J)
  (e : P →ₗ[R] Q) (he : Function.Surjective e) (d : M →ₗ[R] Q)
  (a : M →ₗ[R] P) (ha : ∀ x ∈ J, e (a x) = d x)
include hj he ha

lemma enlarge (x : M) : ∃ K : Set M, J ⊆ K ∧ x ∈ K ∧
    (∀ y ∈ K, ∀ j ∈ (σ y).support, j ∈ K) ∧
    ∃ b : M →ₗ[R] P, (∀ y ∈ J, b y = a y) ∧ ∀ y ∈ K, e (b y) = d y := by
  classical
  let U : ℕ → Finset M := Nat.rec (motive := fun _ => Finset M) ∅ (fun _ s => insert x
    (s ∪ s.biUnion (fun y => (σ y).support)))
  have hU : Monotone U := monotone_nat_of_le_succ fun n => by
    intro y hy
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hy)
  have hS (n) (y) (hy : y ∈ U n) : (σ y).support ⊆ U (n+1) := by
    intro j hj'
    exact Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨y,hy,hj'⟩))
  obtain ⟨b,hb,hb',hc⟩ := successive σ hσ hj e he d a ha U rfl hU hS
  let K := {y | y ∈ J ∨ ∃ n, y ∈ U n}
  have wk (y) (hy : y ∈ K) (j) (h : j ∈ (σ y).support) : j ∈ K := by
    rcases hy with h'|⟨n,h'⟩
    · exact Or.inl (hj y h' j h)
    exact Or.inr ⟨n+1,hS n y h' h⟩
  have hv (y : M) : ∃ z, (∀ n, y ∈ U n → b n y = z) ∧ (y ∈ J → a y = z) := by
    rcases Classical.em (∃ n : ℕ, y ∈ U n) with h|h
    · obtain ⟨n,hn⟩ := h
      refine ⟨b n y,fun m hm => ?_,fun h => (hb n y h).symm⟩
      rcases le_total n m with h|h
      · exact hc n m h y hn
      exact (hc m n h y hm).symm
    · exact ⟨a y,fun n hn => (h ⟨n,hn⟩).elim,fun _ => rfl⟩
  choose v hv using hv
  obtain ⟨f,hf⟩ := assemble σ hσ K v (by
    intro y hy
    rcases hy with h|⟨n,h⟩
    · exact ⟨a,(hv y).2 h,fun j h' => (hv j).2 (hj y h j h')⟩
    exact ⟨b (n+1),(hv y).1 _ (hU (Nat.le_succ n) h),
      fun j hj' => (hv j).1 _ (hS n y h hj')⟩)
  refine ⟨K,fun _ h => Or.inl h,Or.inr ⟨1,Finset.mem_insert_self ..⟩,wk,f,
    fun y h => (hf y (Or.inl h)).trans ((hv y).2 h).symm,?_⟩
  intro y hy
  rw [hf y hy]
  rcases hy with h|⟨n,h⟩
  · rw [← (hv y).2 h,ha y h]
  rw [← (hv y).1 n h,hb' n y (hU (Nat.le_succ n) h)]

end

section
variable (σ : M →ₗ[R] M →₀ S)
variable (hσ : ∀ x : M, ∑ i ∈ (σ x).support, σ x i ⊗ₜ[R] i = (1 : S) ⊗ₜ[R] x)
include hσ

theorem lift_over_module [Module.FaithfullyFlat R S]
    (e : P →ₗ[R] Q) (he : Function.Surjective e) (d : M →ₗ[R] Q) :
    ∃ f : M →ₗ[R] P, e.comp f = d := by
  classical
  let T : Set (Set (M × P)) := {s | ∃ f : M →ₗ[R] P,
    ∀ x y, (x,y) ∈ s → f x = y ∧ e y = d x ∧
      ∀ j ∈ (σ x).support, (j,f j) ∈ s}
  have upper (c : Set (Set (M × P))) (hc : c ⊆ T) (h : IsChain (· ⊆ ·) c) :
      ⋃₀ c ∈ T := by
    let J := {x | ∃ y, (x,y) ∈ ⋃₀ c}
    have unique {x : M} {y z : P} (hy : (x,y) ∈ ⋃₀ c) (hz : (x,z) ∈ ⋃₀ c) : y = z := by
      obtain ⟨s,hs,hys⟩ := Set.mem_sUnion.mp hy
      obtain ⟨t,ht,hzt⟩ := Set.mem_sUnion.mp hz
      rcases h.total hs ht with h'|h'
      · obtain ⟨f,hf⟩ := hc ht
        exact (hf x y (h' hys)).1.symm.trans (hf x z hzt).1
      · obtain ⟨f,hf⟩ := hc hs
        exact (hf x y hys).1.symm.trans (hf x z (h' hzt)).1
    have hv (x : M) : ∃ z, ∀ y, (x,y) ∈ ⋃₀ c → y = z := by
      by_cases hx : x ∈ J
      · obtain ⟨z,hz⟩ := hx
        exact ⟨z,fun _ hy => unique hy hz⟩
      exact ⟨0,fun y hy => (hx ⟨y,hy⟩).elim⟩
    choose v hv using hv
    obtain ⟨b,hb⟩ := assemble σ hσ J v (by
      intro x hx
      obtain ⟨y,hy⟩ := hx
      obtain ⟨s,hs,hys⟩ := Set.mem_sUnion.mp hy
      obtain ⟨f,hf⟩ := hc hs
      obtain ⟨h₁,_,h₂⟩ := hf x y hys
      exact ⟨f,h₁.trans (hv x y hy),fun j hj =>
        hv j _ (Set.mem_sUnion.mpr ⟨s,hs,h₂ j hj⟩)⟩)
    have hb' (x y) (hy : (x,y) ∈ ⋃₀ c) : b x = y := (hb x ⟨y,hy⟩).trans (hv x y hy).symm
    refine ⟨b,fun x y hy => ⟨hb' x y hy,?_⟩⟩
    obtain ⟨s,hs,hys⟩ := Set.mem_sUnion.mp hy
    obtain ⟨f,hf⟩ := hc hs
    obtain ⟨_,h₁,h₂⟩ := hf x y hys
    refine ⟨h₁,fun j hj => ?_⟩
    have hm : (j,f j) ∈ ⋃₀ c := Set.mem_sUnion.mpr ⟨s,hs,h₂ j hj⟩
    rwa [hb' j _ hm]
  obtain ⟨s,⟨f,hf⟩,hmax⟩ := zorn_subset T
    (fun c hc h => ⟨_,upper c hc h,fun t ht => Set.subset_sUnion_of_mem ht⟩)
  let J := {x | (x,f x) ∈ s}
  have hj (x) (hx : x ∈ J) (i) (hi : i ∈ (σ x).support) : i ∈ J :=
    (hf x _ hx).2.2 i hi
  have ha (x) (hx : x ∈ J) : e (f x) = d x := (hf x _ hx).2.1
  refine ⟨f,LinearMap.ext fun x => ha x ?_⟩
  obtain ⟨K,hk,hx,hs,b,hb,hd⟩ := enlarge σ hσ hj e he d f ha x
  let t := {p : M × P | p.1 ∈ K ∧ b p.1 = p.2}
  have ht : t ∈ T := by
    refine ⟨b,fun y z hz => ?_⟩
    obtain ⟨hy,hz⟩ := hz
    change b y = z at hz
    exact ⟨hz,hz ▸ hd y hy,fun j hj' => ⟨hs y hy j hj',rfl⟩⟩
  have hst : s ⊆ t := by
    rintro ⟨y,z⟩ hy
    obtain rfl := (hf y z hy).1
    exact ⟨hk hy,hb y hy⟩
  have hxs : (x,b x) ∈ s := hmax ht hst (show (x,b x) ∈ t from ⟨hx,rfl⟩)
  exact show (x,f x) ∈ s by rwa [(hf x _ hxs).1]

end

section
lemma unit_injection [Module.FaithfullyFlat R S] :
    Function.Injective (TensorProduct.mk R S M (1 : S)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  exact fun m => (Module.FaithfullyFlat.one_tmul_eq_zero_iff R M (A := S) m).mp

theorem projective (R S M : Type u) [CommRing R] [CommRing S] [Algebra R S]
    [Module.FaithfullyFlat R S] [AddCommGroup M] [Module R M]
    [Module.Projective S (S ⊗[R] M)] : Module.Projective R M := by
  obtain ⟨σ,hσ⟩ := splitting (R := R) (S := S) (M := M)
  apply Module.Projective.of_lifting_property
  intro N Q _ _ _ _ e d he
  let j := TensorProduct.mk R S N (1 : S)
  let k := TensorProduct.mk R S Q (1 : S)
  let L := (e.lTensor S).prod j.range.mkQ
  let g := (k.comp d).prod (0 : M →ₗ[R] (S ⊗[R] N) ⧸ j.range)
  have hg (x : M) : g x ∈ L.range := by
    obtain ⟨y,hy⟩ := he (d x)
    refine ⟨j y,Prod.ext ?_ ?_⟩
    · change e.lTensor S (1 ⊗ₜ[R] y) = 1 ⊗ₜ[R] d x
      rw [LinearMap.lTensor_tmul,hy]
    exact (Submodule.Quotient.mk_eq_zero j.range).mpr ⟨y,rfl⟩
  obtain ⟨t,ht⟩ := lift_over_module (P := S ⊗[R] N) (Q := ↥L.range) σ hσ L.rangeRestrict
    (LinearMap.range_eq_top.mp (LinearMap.range_rangeRestrict L)) (g.codRestrict L.range hg)
  have hv (x : M) : L (t x) = g x :=
    congrArg Subtype.val (DFunLike.congr_fun ht x)
  have hm (x : M) : t x ∈ j.range :=
    (Submodule.Quotient.mk_eq_zero j.range).mp (congrArg Prod.snd (hv x))
  let h := t.codRestrict j.range hm
  let a := LinearEquiv.ofInjective j (unit_injection (R := R) (S := S))
  refine ⟨a.symm.toLinearMap.comp h,LinearMap.ext fun x => ?_⟩
  apply unit_injection (R := R) (S := S) (M := Q)
  change (1 : S) ⊗ₜ[R] e (a.symm (h x)) = 1 ⊗ₜ[R] d x
  rw [← LinearMap.lTensor_tmul]
  have h₀ : j (a.symm (h x)) = t x := LinearEquiv.ofInjective_symm_apply _ _
  change e.lTensor S (j (a.symm (h x))) = _
  rw [h₀]
  exact congrArg Prod.fst (hv x)

end

section
open KaehlerDifferential

theorem differential_base_change (A B C : Type u) [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    [Algebra.FormallySmooth B C] [Algebra.FormallySmooth A C] :
    Module.Projective C (C ⊗[B] Ω[B⁄A]) := by
  have hi : Function.Injective (mapBaseChange A B C) := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨z,rfl⟩ := (Algebra.H1Cotangent.exact_δ_mapBaseChange A B C x).mp hx
    rw [Subsingleton.elim z 0,map_zero]
  have h := exact_mapBaseChange_map A B C
  have hs := map_surjective A B C
  obtain ⟨t,ht⟩ := LinearMap.exists_rightInverse_of_surjective _ (LinearMap.range_eq_top.mpr hs)
  obtain ⟨r,hr⟩ := (h.splitInjectiveEquiv hs).symm ((h.splitSurjectiveEquiv hi) ⟨t,ht⟩)
  exact Module.Projective.of_split _ r hr

theorem differential (A B C : Type u) [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    [Module.FaithfullyFlat B C] [Algebra.FormallySmooth B C] [Algebra.FormallySmooth A C] :
    Module.Projective B Ω[B⁄A] := by
  have := differential_base_change A B C
  exact projective B C Ω[B⁄A]

theorem smooth_iff (A B C : Type u) [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    [Module.FaithfullyFlat B C] [Algebra.FormallySmooth B C] [Algebra.FormallySmooth A C] :
    Algebra.FormallySmooth A B ↔ Subsingleton (Algebra.H1Cotangent A B) :=
  ⟨fun _ => inferInstance, fun h => ⟨differential A B C,h⟩⟩

end

end ProjectiveDescent

/-!
# Descent of lifting properties for functors on modules

Credit: @PythonProgrammer77, Codex (GPT-6), for MO 134596.
Requires my ProjectiveDescent theorem.

Let A be faithfully flat over R. Consider a covariant functor T on
R-modules, with values in sets. Suppose its restriction to A-modules
is naturally represented by a projective module P. If T preserves
the equalizer M → A ⊗ M ⇉ A ⊗ A ⊗ M, then it sends surjections
to surjections. This is useful for gluing infinitesimal lifts.

Read the descent map of P from the value of T on the unit of scalar
extension at P. The two coalgebra equations give an explicit
isomorphism from the base change of the invariant module to P.
Descent of projectivity then lifts compatible elements.
-/

namespace DescentModule
open TensorProduct
universe u
variable {R A P M N : Type u} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup P] [Module R P] [Module A P] [IsScalarTower R A P]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

section
variable (c : P →ₗ[A] A ⊗[R] P)
variable (hc : ∀ p, (LinearMap.id (R := R) (M := P)).liftBaseChange A (c p) = p)
  (hd : ∀ p, (c.restrictScalars R).lTensor A (c p) =
    (TensorProduct.mk R A P 1).lTensor A (c p))
include hc hd

lemma effective [Module.Flat R A] :
    let E := LinearMap.ker (c.restrictScalars R - TensorProduct.mk R A P 1)
    Function.Bijective (E.subtype.liftBaseChange A) := by
  intro E
  have hs (x : A ⊗[R] E) : c (E.subtype.liftBaseChange A x) = E.subtype.lTensor A x := by
    induction x with
    | zero => simp
    | tmul a p =>
      have h : c p.val = (1 : A) ⊗ₜ[R] p.val := sub_eq_zero.mp p.property
      simp only [LinearMap.liftBaseChange_tmul,map_smul,LinearMap.lTensor_tmul,
        Submodule.subtype_apply,h,smul_tmul',smul_eq_mul,mul_one]
    | add _ _ hx hy => rw [map_add,map_add,hx,hy,map_add]
  constructor
  · intro x y hxy
    apply Module.Flat.lTensor_preserves_injective_linearMap E.subtype E.subtype_injective
    rw [← hs,← hs,hxy]
  intro p
  let v := c.restrictScalars R - TensorProduct.mk R A P 1
  have hz : v.lTensor A (c p) = 0 := by
    exact (by unfold v;rw [LinearMap.lTensor_sub,LinearMap.sub_apply,hd,sub_self])
  obtain ⟨x,hx⟩ := (Module.Flat.lTensor_exact A v.exact_subtype_ker_map (c p)).mp hz
  refine ⟨x,?_⟩
  have he : c (E.subtype.liftBaseChange A x) = c p := (hs x).trans hx
  rw [← hc (E.subtype.liftBaseChange A x),he,hc]

end

section
lemma equalizer [Module.FaithfullyFlat R A] (t : A ⊗[R] M)
    (h : (TensorProduct.mk R A M 1).lTensor A t = 1 ⊗ₜ[R] t) :
    t ∈ LinearMap.range (TensorProduct.mk R A M (1 : A)) := by
  let j := TensorProduct.mk R A M 1
  apply (Submodule.Quotient.mk_eq_zero j.range).mp
  apply (Module.FaithfullyFlat.one_tmul_eq_zero_iff R _ (A := A) _).mp
  have hv : j.range.mkQ.comp j = 0 := LinearMap.range_le_ker_iff.mp (by simp)
  change (1 : A) ⊗ₜ[R] j.range.mkQ t = 0
  rw [← LinearMap.lTensor_tmul,← h,← LinearMap.lTensor_comp_apply,hv,LinearMap.lTensor_zero,
    LinearMap.zero_apply]

lemma tensor_injective [Module.FaithfullyFlat R A] :
    Function.Injective (TensorProduct.mk R A M (1 : A)) :=
  ProjectiveDescent.unit_injection

end

section
variable (c : P →ₗ[A] A ⊗[R] P)
variable (hc : ∀ p, (LinearMap.id (R := R) (M := P)).liftBaseChange A (c p) = p)
  (hd : ∀ p, (c.restrictScalars R).lTensor A (c p) =
    (TensorProduct.mk R A P 1).lTensor A (c p))
include hc hd

theorem invariant_lift [Module.FaithfullyFlat R A] [Module.Projective A P]
    (e : M →ₗ[R] N) (he : Function.Surjective e)
    (h : P →ₗ[A] A ⊗[R] N)
    (hh : ∀ p, (h.restrictScalars R).lTensor A (c p) =
      (TensorProduct.mk R A N 1).lTensor A (h p)) :
    ∃ g : P →ₗ[A] A ⊗[R] M, (∀ p, e.lTensor A (g p) = h p) ∧
        ∀ p, (g.restrictScalars R).lTensor A (c p) =
          (TensorProduct.mk R A M 1).lTensor A (g p) := by
  let E := LinearMap.ker (c.restrictScalars R - TensorProduct.mk R A P 1)
  let θ := LinearEquiv.ofBijective (E.subtype.liftBaseChange A) (effective c hc hd)
  have : Module.Projective A (A ⊗[R] E) := Module.Projective.of_equiv θ.symm
  have := ProjectiveDescent.projective R A E
  let j := TensorProduct.mk R A N 1
  let u := (h.restrictScalars R).comp E.subtype
  have hu (x : E) : u x ∈ j.range := by
    apply equalizer
    have eq : c x.val = 1 ⊗ₜ[R] x.val := sub_eq_zero.mp x.property
    have hf := hh x.val
    rw [eq,LinearMap.lTensor_tmul] at hf
    exact hf.symm
  let a := LinearEquiv.ofInjective j (tensor_injective (M := N) (A := A) (R := R))
  let v := a.symm.toLinearMap.comp (u.codRestrict j.range hu)
  obtain ⟨w,hw⟩ := Module.projective_lifting_property e v he
  let g := (w.baseChange A).comp θ.symm.toLinearMap
  have hl (x : E) : g x.val = 1 ⊗ₜ[R] w x := by
    have hx : θ (1 ⊗ₜ[R] x) = x.val := by simp [θ]
    change w.baseChange A (θ.symm x.val) = _
    rw [← hx,θ.symm_apply_apply,LinearMap.baseChange_tmul]
  have hval {U : Type u} [AddCommGroup U] [Module R U] [Module A U] [IsScalarTower R A U]
      (f₁ f₂ : P →ₗ[A] U) (hx : ∀ x : E, f₁ x.val = f₂ x.val) (p : P) : f₁ p = f₂ p := by
    obtain ⟨x,rfl⟩ := θ.surjective p
    induction x with
    | zero => simp
    | tmul s x =>
      change f₁ (E.subtype.liftBaseChange A _) = f₂ (E.subtype.liftBaseChange A _)
      rw [LinearMap.liftBaseChange_tmul,map_smul,map_smul,Submodule.subtype_apply,hx]
    | add _ _ hx hy => rw [map_add,map_add,map_add,hx,hy]
  refine ⟨g,?_,?_⟩
  · apply hval ((e.baseChange A).comp g) h
    intro x
    rw [LinearMap.comp_apply,hl,LinearMap.baseChange_tmul,
      show e (w x) = v x from DFunLike.congr_fun hw x]
    exact (show j (a.symm (u.codRestrict j.range hu x)) = u x from
      LinearEquiv.ofInjective_symm_apply j (h := tensor_injective) (u.codRestrict j.range hu x))
  apply hval (((g.restrictScalars R).baseChange A).comp c)
    (((TensorProduct.mk R A M 1).baseChange A).comp g)
  intro x
  have eq : c x.val = 1 ⊗ₜ[R] x.val := sub_eq_zero.mp x.property
  rw [LinearMap.comp_apply,LinearMap.comp_apply,eq,hl,LinearMap.baseChange_tmul,
    LinearMap.baseChange_tmul]
  change (1 : A) ⊗ₜ[R] g x.val = _
  rw [hl]
  rfl

end

section
structure Choices (R : Type u) [CommRing R] where
  obj (X : Type u) [AddCommGroup X] [Module R X] : Type u
  map {X Y : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] :
    (X →ₗ[R] Y) → obj X → obj Y
  id {X : Type u} [AddCommGroup X] [Module R X] (x : obj X) : map LinearMap.id x = x
  comp {X Y Z : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    [AddCommGroup Z] [Module R Z] (f : X →ₗ[R] Y) (g : Y →ₗ[R] Z) (x : obj X) :
    map g (map f x) = map (g.comp f) x

structure Coordinates (T : Choices R) (A P : Type u)
    [CommRing A] [Algebra R A] [AddCommGroup P] [Module R P] [Module A P] [IsScalarTower R A P] where
  rep {X : Type u} [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower R A X] :
    (P →ₗ[A] X) ≃ T.obj X
  natural {X Y : Type u} [AddCommGroup X] [Module R X] [Module A X] [IsScalarTower R A X]
    [AddCommGroup Y] [Module R Y] [Module A Y] [IsScalarTower R A Y]
    (f : P →ₗ[A] X) (g : X →ₗ[A] Y) :
    T.map (g.restrictScalars R) (rep f) = rep (g.comp f)

structure Gluable (T : Choices R) (A : Type u) [CommRing A] [Algebra R A] : Prop where
  inj {X : Type u} [AddCommGroup X] [Module R X] :
    Function.Injective (T.map (TensorProduct.mk R A X (1 : A)))
  glue {X : Type u} [AddCommGroup X] [Module R X] (x : T.obj (A ⊗[R] X)) :
    T.map (TensorProduct.mk R A (A ⊗[R] X) 1) x =
      T.map ((TensorProduct.mk R A X 1).lTensor A) x →
        ∃ y, T.map (TensorProduct.mk R A X 1) y = x

end

section
variable {T : Choices R} (C : Coordinates T A P)

noncomputable def coaction : P →ₗ[A] A ⊗[R] P :=
  C.rep.symm (T.map (TensorProduct.mk R A P 1) (C.rep LinearMap.id))

lemma coact_map [Module A M] [IsScalarTower R A M] (f : P →ₗ[A] M) :
    T.map (TensorProduct.mk R A M 1) (C.rep f) =
      C.rep (((f.restrictScalars R).baseChange A).comp (coaction C)) := by
  have h : ((f.restrictScalars R).baseChange A).restrictScalars R ∘ₗ
      (TensorProduct.mk R A P 1) = (TensorProduct.mk R A M 1) ∘ₗ (f.restrictScalars R) := by
    ext x
    rfl
  have he : C.rep f = T.map (f.restrictScalars R) (C.rep LinearMap.id) :=
    (C.natural LinearMap.id f).symm
  rw [← C.natural,coaction,Equiv.apply_symm_apply,he,T.comp,T.comp,h]

lemma counit (p : P) : (LinearMap.id (R := R) (M := P)).liftBaseChange A (coaction C p) = p := by
  let g := (LinearMap.id (R := R) (M := P)).liftBaseChange A
  have eh : g.restrictScalars R ∘ₗ (TensorProduct.mk R A P 1) = LinearMap.id := by
    ext x
    simp [g]
  have e : g.comp (coaction C) = LinearMap.id := by
    apply C.rep.injective
    rw [← C.natural,coaction,Equiv.apply_symm_apply,T.comp,eh,T.id]
  exact DFunLike.congr_fun e p

lemma coassoc (p : P) : ((coaction C).restrictScalars R).lTensor A (coaction C p) =
    (TensorProduct.mk R A P 1).lTensor A (coaction C p) := by
  let j := TensorProduct.mk R A P (1 : A)
  have eh : (TensorProduct.mk R A (A ⊗[R] P) 1).comp j =
      ((j.baseChange A).restrictScalars R).comp j := by
    ext x
    rfl
  have e : (((coaction C).restrictScalars R).baseChange A).comp (coaction C) =
      (j.baseChange A).comp (coaction C) := by
    apply C.rep.injective
    rw [← coact_map C,← C.natural]
    have h : C.rep (coaction C) = T.map j (C.rep LinearMap.id) := Equiv.apply_symm_apply ..
    rw [h,T.comp,T.comp,eh]
  exact DFunLike.congr_fun e p

end

section
variable {T : Choices R} (C : Coordinates T A P)

lemma compatible (h : P →ₗ[A] A ⊗[R] N) :
    T.map (TensorProduct.mk R A (A ⊗[R] N) 1) (C.rep h) =
        T.map ((TensorProduct.mk R A N 1).lTensor A) (C.rep h) ↔
    ∀ p, (h.restrictScalars R).lTensor A (coaction C p) =
        (TensorProduct.mk R A N 1).lTensor A (h p) := by
  rw [coact_map C]
  let j := TensorProduct.mk R A N (1 : A)
  change _ = T.map ((j.baseChange A).restrictScalars R) (C.rep h) ↔ _
  rw [C.natural,Equiv.apply_eq_iff_eq]
  exact ⟨fun e p => DFunLike.congr_fun e p,fun e => LinearMap.ext e⟩

include C in
theorem lift_choices [Module.FaithfullyFlat R A] [Module.Projective A P]
    (ht : Gluable T A) (e : M →ₗ[R] N) (he : Function.Surjective e) :
    Function.Surjective (T.map e) := by
  intro x
  let j := TensorProduct.mk R A N (1 : A)
  obtain ⟨h,hh⟩ := C.rep.surjective (T.map j x)
  have hi : ∀ p, (h.restrictScalars R).lTensor A (coaction C p) =
      j.lTensor A (h p) := by
    apply (compatible C h).mp
    rw [hh,T.comp,T.comp]
    rfl
  obtain ⟨g,hg,hg'⟩ := invariant_lift (coaction C) (counit C) (coassoc C) e he h hi
  obtain ⟨y,hy⟩ := ht.glue (C.rep g) ((compatible C g).mpr hg')
  refine ⟨y,ht.inj ?_⟩
  have hh' : (e.baseChange A).comp g = h := LinearMap.ext hg
  have hw : j.comp e = ((e.baseChange A).restrictScalars R).comp (TensorProduct.mk R A M 1) := by
    ext m
    rfl
  change T.map j (T.map e y) = T.map j x
  rw [T.comp,hw,← T.comp,hy,C.natural,hh',hh]

end

end DescentModule
