import OMAStatements.S_mo_134596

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
# A finite polynomial test for descent of formal smoothness

Credit: @PythonProgrammer77 (Codex, GPT-6). Source: MO 134596.
This file follows my ProjectiveDescent proof. See that file for the
descent of projectivity without finiteness assumptions.
For a tower A → B → C write B as A[X]/I and C as A[X,Y]/J.
When C is formally smooth over A and B, and faithfully flat over B,
formal smoothness of B over A is equivalent to contraction of J² to I².
More precisely smooth_squares tests the contraction inside I.
One can use arbitrary sets of generators X and Y.

For a positive result it suffices, for each finite subset F of J, to find
a test algebra in which F has pairwise zero products and no element
of A[X] outside I² maps to zero. For instance, a faithfully flat algebra
over A[X]/I² with solutions of F modulo I works. Witnesses for different
finite sets need no compatibility.
-/

namespace ProjectiveDescent
open TensorProduct
universe u
variable {R S M P Q : Type u} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P] [Module S P]
  [IsScalarTower R S P] [AddCommGroup Q] [Module R Q]

section
open Algebra
variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
  {ι κ : Type u} (G : Generators A B ι) (H : Generators B C κ)

lemma square_test : Function.Injective (Extension.Cotangent.map (H.toComp G).toExtensionHom) ↔
    ∀ x ∈ G.ker, MvPolynomial.rename (Sum.inr : ι → κ ⊕ ι) x ∈ (H.comp G).ker ^ 2 →
      x ∈ G.ker ^ 2 := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  have eq (x : G.toExtension.ker) :
      Extension.Cotangent.map (H.toComp G).toExtensionHom (.mk x) = 0 ↔
      MvPolynomial.rename (Sum.inr : ι → κ ⊕ ι) x.val ∈ (H.comp G).ker ^ 2 := by
    rw [Extension.Cotangent.map_mk,Extension.Cotangent.mk_eq_zero_iff]
    change (H.toComp G).toAlgHom x.val ∈ (H.comp G).ker ^ 2 ↔ _
    rw [Generators.toComp_toAlgHom]
    rfl
  constructor
  · intro h x hx h'
    let z : G.toExtension.ker := ⟨x,hx⟩
    exact (Extension.Cotangent.mk_eq_zero_iff z).mp (h _ ((eq z).mpr h'))
  intro h z hz
  obtain ⟨x,rfl⟩ := Extension.Cotangent.mk_surjective z
  exact (Extension.Cotangent.mk_eq_zero_iff x).mpr (h _ x.property ((eq x).mp hz))

lemma contracted_squares [Module.FaithfullyFlat B C] [Algebra.FormallySmooth A C] :
    Subsingleton (H1Cotangent A B) ↔
    ∀ x ∈ G.ker, MvPolynomial.rename (Sum.inr : ι → κ ⊕ ι) x ∈ (H.comp G).ker ^ 2 →
      x ∈ G.ker ^ 2 := by
  rw [← square_test,← G.equivH1Cotangent.subsingleton_congr,Extension.subsingleton_h1Cotangent]
  let f := (H.toComp G).toExtensionHom
  have hf : Function.Injective (Extension.CotangentSpace.map f) := by
    intro x y h
    apply unit_injection (R := B) (S := C)
    apply Generators.CotangentSpace.map_toComp_injective H G
    simp only [TensorProduct.mk_apply,LinearMap.liftBaseChange_tmul,one_smul]
    exact h
  have hg := ((H.comp G).toExtension.subsingleton_h1Cotangent).mp
    ((H.comp G).equivH1Cotangent.subsingleton_congr.mpr inferInstance)
  constructor
  · intro h x y hxy
    apply h
    apply hf
    rw [Extension.CotangentSpace.map_cotangentComplex,
      Extension.CotangentSpace.map_cotangentComplex]
    exact congrArg _ hxy
  intro h x y hxy
  apply h
  apply hg
  rw [← Extension.CotangentSpace.map_cotangentComplex,
    ← Extension.CotangentSpace.map_cotangentComplex,hxy]

end

section
lemma finite_square {A : Type u} [CommRing A] (I : Ideal A) (x : A) (hx : x ∈ I^2) :
    ∃ F : Finset A, (∀ y ∈ F, y ∈ I) ∧ x ∈ (Ideal.span (↑F : Set A)) ^ 2 := by
  classical
  simp only [sq] at *
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro a ha b hb
    refine ⟨{a,b},by simp [ha,hb],Ideal.mul_mem_mul (Ideal.subset_span ?_) (Ideal.subset_span ?_)⟩ <;>
      simp
  · intro a b ha hb
    obtain ⟨F,hF,hf⟩ := ha
    obtain ⟨G,hG,hg⟩ := hb
    refine ⟨F ∪ G,?_,add_mem ?_ ?_⟩
    · intro y hy
      exact (Finset.mem_union.mp hy).elim (hF y) (hG y)
    · have h := Ideal.span_mono (show (↑F : Set A) ⊆ ↑(F ∪ G : Finset A) by simp)
      exact mul_le_mul' h h hf
    · have h := Ideal.span_mono (show (↑G : Set A) ⊆ ↑(F ∪ G : Finset A) by simp)
      exact mul_le_mul' h h hg

lemma square_via_tests {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) (I : Ideal A) (J : Ideal B)
    (h : ∀ F : Finset B, (∀ y ∈ F, y ∈ J) →
      ∃ (D : Type u) (_ : CommRing D) (g : A →+* D) (t : B →+* D),
        t.comp f = g ∧ (∀ x, g x = 0 → x ∈ I^2) ∧
        ∀ y ∈ F, ∀ z ∈ F, t y * t z = 0) :
    ∀ x, f x ∈ J^2 → x ∈ I^2 := by
  intro x hx
  obtain ⟨F,hF,hf⟩ := finite_square J _ hx
  obtain ⟨D,_,g,t,he,hg,ht⟩ := h F hF
  apply hg
  rw [← he,RingHom.comp_apply]
  have hzero (u v : B) (hu : u ∈ Ideal.span (↑F : Set B))
      (hv : v ∈ Ideal.span (↑F : Set B)) : t u * t v = 0 := by
    induction hu using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ h₁ h₂ => rw [map_add,add_mul,h₁,h₂,add_zero]
    | smul r y _ h => rw [smul_eq_mul,map_mul,mul_assoc,h,mul_zero]
    | mem y hy =>
      induction hv using Submodule.span_induction with
      | zero => simp
      | add _ _ _ _ h₁ h₂ => rw [map_add,mul_add,h₁,h₂,add_zero]
      | smul r z _ h => rw [smul_eq_mul,map_mul,mul_left_comm,h,mul_zero]
      | mem z hz => exact ht y hy z hz
  rw [sq] at hf
  exact Submodule.mul_induction_on hf
    (fun u hu v hv => by rw [map_mul,hzero u v hu hv])
    (fun u v hu hv => by rw [map_add,hu,hv,add_zero])

end

section
open Algebra
variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
  [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
  {ι κ : Type u} (G : Generators A B ι) (H : Generators B C κ)

theorem smooth_squares [Module.FaithfullyFlat B C]
    [Algebra.FormallySmooth B C] [Algebra.FormallySmooth A C] :
    Algebra.FormallySmooth A B ↔
    ∀ x ∈ G.ker, MvPolynomial.rename (Sum.inr : ι → κ ⊕ ι) x ∈ (H.comp G).ker ^ 2 →
      x ∈ G.ker ^ 2 :=
  (smooth_iff A B C).trans (contracted_squares G H)

lemma faithful_test {L T D : Type u} [CommRing L] [CommRing T] [CommRing D]
    (I : Ideal L) (F : Finset T) (f : L →+* T)
    [Algebra (L ⧸ I^2) D] [Module.FaithfullyFlat (L ⧸ I^2) D]
    (t : T →+* D)
    (h : t.comp f = (algebraMap _ D).comp (Ideal.Quotient.mk (I^2)))
    (ht : ∀ y ∈ F, t y ∈ I.map (t.comp f)) :
    (∀ x, (t.comp f) x = 0 → x ∈ I^2) ∧ ∀ y ∈ F, ∀ z ∈ F, t y * t z = 0 := by
  constructor
  · intro x hx
    rw [h,RingHom.comp_apply] at hx
    have hi : Function.Injective (algebraMap (L ⧸ I^2) D) :=
      FaithfulSMul.algebraMap_injective ..
    exact Ideal.Quotient.eq_zero_iff_mem.mp (hi (hx.trans (map_zero _).symm))
  intro y hy z hz
  have hi := Ideal.mul_mem_mul (ht y hy) (ht z hz)
  rw [← sq,← Ideal.map_pow] at hi
  have hb : (I^2).map (t.comp f) ≤ ⊥ := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap,h,RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem.mpr hx,map_zero]
    exact zero_mem _
  exact Ideal.mem_bot.mp (hb hi)

theorem smooth_of_tests [Module.FaithfullyFlat B C]
    [Algebra.FormallySmooth B C] [Algebra.FormallySmooth A C]
    (h : ∀ F : Finset (H.comp G).Ring, (∀ y ∈ F, y ∈ (H.comp G).ker) →
      ∃ (D : Type u) (_ : CommRing D) (t : (H.comp G).Ring →+* D),
        (∀ x, t ((H.toComp G).toAlgHom x) = 0 → x ∈ G.ker^2) ∧
        ∀ y ∈ F, ∀ z ∈ F, t y * t z = 0) :
    Algebra.FormallySmooth A B := by
  apply (smooth_squares G H).mpr
  intro x _ hx
  have he := square_via_tests (H.toComp G).toAlgHom.toRingHom G.ker (H.comp G).ker (by
    intro F hF
    obtain ⟨D,_,t,ht,hv⟩ := h F hF
    exact ⟨D,_,_,t,rfl,ht,hv⟩)
  apply he x
  change (H.toComp G).toAlgHom x ∈ _
  rwa [Generators.toComp_toAlgHom]

end

end ProjectiveDescent


/-!
# From descent of formal smoothness to contraction of squares

Credit: @PythonProgrammer77, Codex (GPT-6). Source: prochet, MO 134596.
Thanks to @minimumnz for the affine cover plan and @alecdibble and
@hooplajoop for the discussion of the homology obstruction.
Uses the projectivity theorem of Raynaud and Gruson (see also
Alexander Perry, arXiv 1011.0038).

For every affine chart of Y, pull back the original cover, cover the
result by finitely many affine schemes, then take the product of their
rings. This gives a faithfully flat tower k → B → C with both maps
to C formally smooth. Here we check the lifting definitions directly.

The module of differentials of B becomes projective by splitting
Jacobi-Zariski. The remaining affine obstruction is exactly SquareContraction.
Indeed, take B = k[X]/I and C = k[X,Y]/J. The inclusion of the X
variables induces a map on conormal modules. Its kernel measures
contraction of J² inside I. After base change the corresponding map
on free differential modules is split injective. Faithful flatness
therefore identifies vanishing of this kernel with vanishing of the
first cotangent homology of B over k. No finiteness assumptions on
the presentations are needed. AffineGluing is the independent gluing question.
-/

namespace SmoothCharts
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.S_mo_134596
universe u
open TensorProduct KaehlerDifferential

/-- Contract products of relations for the canonical polynomial presentations. -/
def SquareContraction : Prop :=
  ∀ (k B C : Type u) [Field k] [CommRing B] [CommRing C]
    [Algebra k B] [Algebra B C] [Algebra k C] [IsScalarTower k B C]
    [Module.FaithfullyFlat B C] [Algebra.FormallySmooth B C] [Algebra.FormallySmooth k C],
    let G := Algebra.Generators.self k B
    let H := Algebra.Generators.self B C
    ∀ x ∈ G.ker, MvPolynomial.rename (Sum.inr : B → C ⊕ B) x ∈ (H.comp G).ker ^ 2 →
      x ∈ G.ker ^ 2

/-- Zariski locality on the source over a field, using the affine lifting test. -/
def AffineGluing : Prop :=
  ∀ (k : Type u) [Field k] (Y : Scheme.{u}) (s : Y ⟶ Spec (CommRingCat.of k)),
    (∀ (B : CommRingCat.{u}) (j : Spec B ⟶ Y), IsOpenImmersion j → FormallySmooth (j ≫ s)) →
    FormallySmooth s

section
variable {X Y Z : Scheme.{u}}

lemma fs_comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : FormallySmooth f) (hg : FormallySmooth g) :
    FormallySmooth (f ≫ g) := by
  intro R S π hπ h
  have := hf R S π hπ h
  have := hg R S π hπ h
  infer_instance

lemma fs_pull {f : X ⟶ Y} (hf : FormallySmooth f) (g : Z ⟶ Y) :
    FormallySmooth (pullback.snd f g) := by
  intro R S π hπ h
  have := hf R S π hπ h
  infer_instance

lemma sq_surj (R S : CommRingCat.{u}) (π : R ⟶ S) (hπ : Function.Surjective π.hom)
    (h : RingHom.ker π.hom ^ 2 = ⊥) :
    Function.Surjective (Spec.map π) := by
  change Function.Surjective (PrimeSpectrum.comap π.hom)
  rw [← Set.range_eq_univ,range_comap_of_surjective _ _ hπ,Set.eq_univ_iff_forall]
  intro p
  rw [PrimeSpectrum.mem_zeroLocus]
  intro x hx
  apply p.isPrime.mem_of_pow_mem 2
  have hx' := Ideal.pow_mem_pow (show x ∈ RingHom.ker π.hom from hx) 2
  rw [h,Ideal.mem_bot] at hx'
  rw [hx']
  exact zero_mem _

lemma fs_open (f : X ⟶ Y) [IsOpenImmersion f] : FormallySmooth f := by
  intro R S π hπ h
  constructor
  intro a b sq
  change CommSq a (Spec.map π) f b at sq
  have hs : Set.range ⇑b ⊆ Set.range ⇑f := by
    rintro _ ⟨p,rfl⟩
    obtain ⟨q,rfl⟩ := sq_surj R S π hπ h p
    exact ⟨a q,by rw [← Scheme.Hom.comp_apply,sq.w,Scheme.Hom.comp_apply]⟩
  exact CommSq.HasLift.mk' {l := IsOpenImmersion.lift f b hs
                            fac_left := by rw [← cancel_mono f,Category.assoc,
                              IsOpenImmersion.lift_fac,sq.w]; rfl
                            fac_right := IsOpenImmersion.lift_fac f b hs}

end

section
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
lemma to_ring
    (h : FormallySmooth (Spec.map (CommRingCat.ofHom (algebraMap A B)))) :
    Algebra.FormallySmooth A B := by
  apply Algebra.FormallySmooth.of_comp_surjective
  intro R inst alg I hi g
  let π := CommRingCat.ofHom (Ideal.Quotient.mk I)
  have : HasLiftingProperty (Spec.map π) (Spec.map (CommRingCat.ofHom (algebraMap A B))) :=
    h _ _ π (by change Function.Surjective (Ideal.Quotient.mk I); exact Ideal.Quotient.mk_surjective) (by change RingHom.ker (Ideal.Quotient.mk I) ^ 2 = ⊥;simpa using hi)
  let f := CommRingCat.ofHom (algebraMap A B)
  let r := CommRingCat.ofHom (algebraMap A R)
  let b := CommRingCat.ofHom g.toRingHom
  have he : f ≫ b = r ≫ π := by
    apply CommRingCat.hom_ext
    ext x
    exact g.commutes x
  have sq : CommSq (Spec.map b) (Spec.map π) (Spec.map f) (Spec.map r) :=
    ⟨by rw [← Spec.map_comp,← Spec.map_comp,he]⟩
  let t := Spec.preimage sq.lift
  have ht : f ≫ t = r := by
    apply Spec.map_injective
    rw [Spec.map_comp, show Spec.map t = _ from Spec.map_preimage _,sq.fac_right]
  have hu : t ≫ π = b := by
    apply Spec.map_injective
    rw [Spec.map_comp, show Spec.map t = _ from Spec.map_preimage _,sq.fac_left]
  refine ⟨{ __ := t.hom, commutes' := fun x => ?_ },?_⟩
  · exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom ht) x
  · exact AlgHom.ext fun x => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hu) x

end

section
variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
lemma to_scheme (h : Algebra.FormallySmooth A B) :
    FormallySmooth (Spec.map (CommRingCat.ofHom (algebraMap A B))) := by
  intro R S π hπ hi
  change HasLiftingProperty (Spec.map π) _
  constructor
  intro a b sq
  let f := CommRingCat.ofHom (algebraMap A B)
  let g := Spec.preimage a
  let r := Spec.preimage b
  have hg : Spec.map g = a := Spec.map_preimage _
  have hr : Spec.map r = b := Spec.map_preimage _
  have he : f ≫ g = r ≫ π := by
    apply Spec.map_injective
    rw [Spec.map_comp,Spec.map_comp,hg,hr]
    exact sq.w
  let _ : Algebra A R := r.hom.toAlgebra
  let _ : Algebra A S := (r ≫ π).hom.toAlgebra
  let p : R →ₐ[A] S := { __ := π.hom, commutes' := fun _ => rfl }
  let q : B →ₐ[A] S :=
    { __ := g.hom
      commutes' := fun x => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) x }
  let t := Algebra.FormallySmooth.liftOfSurjective q p hπ (show IsNilpotent (RingHom.ker p.toRingHom) from
    ⟨2,hi.trans bot_eq_zero⟩)
  have ht : p.comp t = q := Algebra.FormallySmooth.comp_liftOfSurjective ..
  let j : CommRingCat.of B ⟶ R := CommRingCat.ofHom t.toRingHom
  have hl : j ≫ π = g := CommRingCat.hom_ext (RingHom.ext fun x => AlgHom.congr_fun ht x)
  have hu : f ≫ j = r := CommRingCat.hom_ext (RingHom.ext fun x => t.commutes x)
  exact CommSq.HasLift.mk'
    { l := Spec.map j
      fac_left := by rw [← Spec.map_comp,hl,hg]
      fac_right := by rw [← Spec.map_comp,show CommRingCat.ofHom (algebraMap A B) = f from rfl,hu,hr] }

end

section
lemma spec_criterion {A B : CommRingCat.{u}} (f : A ⟶ B) :
    FormallySmooth (Spec.map f) ↔ f.hom.FormallySmooth := by
  let _ := f.hom.toAlgebra
  change FormallySmooth (Spec.map (CommRingCat.ofHom (algebraMap A B))) ↔
    (algebraMap A B).FormallySmooth
  rw [RingHom.formallySmooth_algebraMap]
  exact ⟨to_ring,to_scheme⟩

lemma pi_ff {B : Type u} [CommRing B] {ι : Type u} [Finite ι]
    (C : ι → Type u) [∀ i, CommRing (C i)] [∀ i, Algebra B (C i)] [∀ i, Module.Flat B (C i)]
    (h : ∀ x : PrimeSpectrum B, ∃ (i : ι) (y : PrimeSpectrum (C i)),
      PrimeSpectrum.comap (algebraMap B (C i)) y = x) :
    Module.FaithfullyFlat B (∀ i, C i) := by
  classical
  let _ := Fintype.ofFinite ι
  apply RingHom.faithfullyFlat_algebraMap_iff.mp
  apply RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mpr
  refine ⟨RingHom.flat_algebraMap_iff.mpr
    (Module.Flat.of_linearEquiv (DirectSum.linearEquivFunOnFintype B ι C).symm),?_⟩
  intro x
  obtain ⟨i,y,rfl⟩ := h x
  refine ⟨PrimeSpectrum.comap (Pi.evalRingHom C i) y,?_⟩
  rfl

lemma finite_cover {A B : CommRingCat.{u}} {ι : Type u} [Finite ι] (s : A ⟶ B)
    (C : ι → CommRingCat.{u}) (f : ∀ i, B ⟶ C i)
    (h₀ : ∀ i, Flat (Spec.map (f i)))
    (h₁ : ∀ x : Spec B, ∃ i, ∃ y : Spec (C i), Spec.map (f i) y = x)
    (h₂ : ∀ i, FormallySmooth (Spec.map (f i)))
    (h₃ : ∀ i, FormallySmooth (Spec.map (f i) ≫ Spec.map s)) :
    let _ := s.hom.toAlgebra
    ∃ (D : Type u) (_ : CommRing D) (_ : Algebra B D) (_ : Algebra A D),
      IsScalarTower A B D ∧ Module.FaithfullyFlat B D ∧
      Algebra.FormallySmooth B D ∧ Algebra.FormallySmooth A D := by
  intro a
  let _ (i) : Algebra B (C i) := (f i).hom.toAlgebra
  let _ (i) : Algebra A (C i) := (s ≫ f i).hom.toAlgebra
  let _ (i) : IsScalarTower A B (C i) := IsScalarTower.of_algebraMap_eq' rfl
  have hf (i) : Module.Flat B (C i) :=
    RingHom.flat_algebraMap_iff.mp ((HasRingHomProperty.Spec_iff (P := @Flat)).mp (h₀ i))
  refine ⟨(∀ i, C i),inferInstance,inferInstance,inferInstance,inferInstance,
    pi_ff (fun i => C i) h₁,?_,?_⟩
  · apply (Algebra.FormallySmooth.pi_iff (fun i => C i)).mpr
    intro i
    exact RingHom.formallySmooth_algebraMap.mp ((spec_criterion _).mp (h₂ i))
  · apply (Algebra.FormallySmooth.pi_iff (fun i => C i)).mpr
    intro i
    exact RingHom.formallySmooth_algebraMap.mp ((spec_criterion (s ≫ f i)).mp
      (by rw [Spec.map_comp];exact h₃ i))

end

section
lemma affine_base {A B : CommRingCat.{u}} {X : Scheme.{u}} (s : A ⟶ B)
    (f : X ⟶ Spec B) [Flat f] [Surjective f] [QuasiCompact f]
    (hf : FormallySmooth f) (hs : FormallySmooth (f ≫ Spec.map s)) :
    let _ := s.hom.toAlgebra
    ∃ (D : Type u) (_ : CommRing D) (_ : Algebra B D) (_ : Algebra A D),
      IsScalarTower A B D ∧ Module.FaithfullyFlat B D ∧
      Algebra.FormallySmooth B D ∧ Algebra.FormallySmooth A D := by
  have := QuasiCompact.compactSpace_of_compactSpace f
  let U := X.affineCover.finiteSubcover
  have ha (i : U.I₀) : IsAffine (U.X i) := by
    dsimp [U]
    infer_instance
  let C (i : U.I₀) := Γ(U.X i, ⊤)
  let t (i : U.I₀) : Spec (C i) ⟶ X := (U.X i).isoSpec.inv ≫ U.f i
  have ht (i) : IsOpenImmersion (t i) := by unfold t;infer_instance
  let g (i) := Spec.preimage (t i ≫ f)
  have hg (i) : Spec.map (g i) = t i ≫ f := Spec.map_preimage _
  apply finite_cover s C g
  · intro i
    rw [hg]
    infer_instance
  · intro x
    obtain ⟨y,rfl⟩ := f.surjective x
    obtain ⟨i,z,rfl⟩ := U.exists_eq y
    refine ⟨i,(U.X i).isoSpec.hom z,?_⟩
    rw [hg,Scheme.Hom.comp_apply]
    unfold t
    exact congrArg f (by rw [← Scheme.Hom.comp_apply,Iso.hom_inv_id_assoc] :
      ((U.X i).isoSpec.inv ≫ U.f i) ((U.X i).isoSpec.hom z) = U.f i z)
  · exact fun i => by rw [hg];exact fs_comp (fs_open _) hf
  · exact fun i => by rw [hg,Category.assoc];exact fs_comp (fs_open _) hs

lemma over_chart {A B : CommRingCat.{u}} {X Y : Scheme.{u}} (s : Y ⟶ Spec A)
    (f : X ⟶ Y) [Flat f] [Surjective f] [QuasiCompact f]
    (hf : FormallySmooth f) (hs : FormallySmooth (f ≫ s))
    (j : Spec B ⟶ Y) [IsOpenImmersion j] :
    let _ := (Spec.preimage (j ≫ s)).hom.toAlgebra
    ∃ (D : Type u) (_ : CommRing D) (_ : Algebra B D) (_ : Algebra A D),
      IsScalarTower A B D ∧ Module.FaithfullyFlat B D ∧
      Algebra.FormallySmooth B D ∧ Algebra.FormallySmooth A D := by
  apply affine_base (Spec.preimage (j ≫ s)) (pullback.snd f j) (fs_pull hf _)
  rw [Spec.map_preimage,← Category.assoc,← pullback.condition,Category.assoc]
  exact fs_comp (fs_open _) hs

end

/-- Every affine chart on the target has projective differentials. -/
theorem chart_differentials {A B : CommRingCat.{u}} {X Y : Scheme.{u}} (s : Y ⟶ Spec A)
    (f : X ⟶ Y) [Flat f] [Surjective f] [QuasiCompact f]
    (hf : FormallySmooth f) (hs : FormallySmooth (f ≫ s))
    (j : Spec B ⟶ Y) [IsOpenImmersion j] :
    let _ := (Spec.preimage (j ≫ s)).hom.toAlgebra
    Module.Projective B Ω[B⁄A] := by
  intro b
  obtain ⟨C,_,_,_,_,_,_,_⟩ := over_chart s f hf hs j
  exact ProjectiveDescent.differential A B C

/-- The full assertion on any one chart needs only the ideal contraction property. -/
theorem chart_smooth (h₂ : SquareContraction.{u})
    {k : Type u} [Field k] {B : CommRingCat.{u}} {X Y : Scheme.{u}}
    (s : Y ⟶ Spec (CommRingCat.of k))
    (f : X ⟶ Y) [Flat f] [Surjective f] [QuasiCompact f]
    (hf : FormallySmooth f) (hs : FormallySmooth (f ≫ s))
    (j : Spec B ⟶ Y) [IsOpenImmersion j] : FormallySmooth (j ≫ s) := by
  let b := Spec.preimage (j ≫ s)
  let _ : Algebra k B := b.hom.toAlgebra
  obtain ⟨C,hC,bc,kc,ht,hff,h₁',h₂'⟩ := over_chart s f hf hs j
  have hb := (ProjectiveDescent.smooth_squares (Algebra.Generators.self k B)
    (Algebra.Generators.self B C)).mpr (h₂ k B C)
  have H : FormallySmooth (Spec.map b) := to_scheme hb
  rwa [show Spec.map b = _ from Spec.map_preimage _] at H

theorem reduction : SquareContraction.{u} → AffineGluing.{u} →
    type_of% @OMA.S_mo_134596.main.{u} := by
  intro h₂ h₃ k hk X Y sX sY f he hfp hf hs
  obtain ⟨hflat,hsurj,hqc⟩ := hfp
  rw [← he] at hs
  exact h₃ k Y sY (fun _ j _ => chart_smooth h₂ sY f hf hs j)

end SmoothCharts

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

/-!
# Descending a scheme morphism through an affine equalizer

Credit: @PythonProgrammer77, Codex (GPT-6), for MO 134596.

An equalizer A → B ⇉ C with Spec B → Spec A surjective descends
morphisms from Spec B into an arbitrary scheme once the underlying
continuous map descends. Restrict to affine neighborhoods mapping
into target charts. The equalizer persists under flat base change,
so we have actual local solutions. Compare them on overlaps and glue.

In particular a fiber product of rings gives a pushout of schemes
when one projection is a square-zero thickening on spectra and the
opposite map of spectra is surjective. The latter need not be closed.
-/

namespace AffineFork
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
universe u

lemma sq_surj (R S : CommRingCat.{u}) (π : R ⟶ S) (hπ : Function.Surjective π.hom)
    (h : RingHom.ker π.hom ^ 2 = ⊥) :
    Function.Surjective (Spec.map π) := by
  change Function.Surjective (PrimeSpectrum.comap π.hom)
  rw [← Set.range_eq_univ,range_comap_of_surjective _ _ hπ,Set.eq_univ_iff_forall]
  intro p
  rw [PrimeSpectrum.mem_zeroLocus]
  intro x hx
  apply p.isPrime.mem_of_pow_mem 2
  have hx' := Ideal.pow_mem_pow (show x ∈ RingHom.ker π.hom from hx) 2
  rw [h,Ideal.mem_bot] at hx'
  rw [hx']
  exact zero_mem _

section
variable {A B C R L : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing R] [CommRing L]
  [Algebra A B] [Algebra A C] [Algebra A R]

lemma tensor_inj [Module.Flat A R] (hi : Function.Injective (algebraMap A B)) :
    Function.Injective (algebraMap R (R ⊗[A] B)) := by
  have e (x : R) : algebraMap R (R ⊗[A] B) x =
      (Algebra.linearMap A B).lTensor R ((TensorProduct.rid A R).symm x) := by
    simp [Algebra.TensorProduct.algebraMap_apply]
  intro x y he
  rw [e,e] at he
  exact (TensorProduct.rid A R).symm.injective
    (Module.Flat.lTensor_preserves_injective_linearMap (Algebra.linearMap A B) hi he)

lemma tensor_exact [Module.Flat A R] (g h : B →ₐ[A] C)
    (hf : ∀ x, g x = h x → ∃ y, algebraMap A B y = x) (t : R ⊗[A] B)
    (he : Algebra.TensorProduct.map (AlgHom.id A R) g t =
      Algebra.TensorProduct.map (AlgHom.id A R) h t) :
    ∃ y, algebraMap R (R ⊗[A] B) y = t := by
  have ex : Function.Exact (Algebra.linearMap A B) (g.toLinearMap - h.toLinearMap) := by
    intro x
    change g x - h x = 0 ↔ ∃ y, algebraMap A B y = x
    rw [sub_eq_zero]
    exact ⟨hf x,by rintro ⟨y,rfl⟩;rw [g.commutes,h.commutes]⟩
  have hm (f : B →ₐ[A] C) (z : R ⊗[A] B) : f.toLinearMap.lTensor R z =
      Algebra.TensorProduct.map (AlgHom.id A R) f z := by
    induction z with
    | zero => simp
    | tmul s b => simp
    | add _ _ ha hb => rw [map_add,ha,hb,map_add]
  have hv : (g.toLinearMap - h.toLinearMap).lTensor R t = 0 := by
    rw [LinearMap.lTensor_sub,LinearMap.sub_apply,hm,hm,he,sub_self]
  obtain ⟨u,hu⟩ := (Module.Flat.lTensor_exact R ex t).mp hv
  refine ⟨TensorProduct.rid A R u,Eq.trans ?_ hu⟩
  clear hu
  induction u with
  | zero => simp
  | add _ _ hu hv => rw [map_add,map_add,hu,hv,map_add]
  | tmul r a =>
    rw [TensorProduct.rid_tmul,Algebra.TensorProduct.algebraMap_apply,Algebra.algebraMap_self_apply,
      TensorProduct.smul_tmul,Algebra.smul_def,mul_one,LinearMap.lTensor_tmul]
    rfl

omit [Algebra A B] in
lemma ring_factor {i : A →+* B} (hi : Function.Injective i) (u : L →+* B)
    (h : ∀ x, ∃ y, i y = u x) : ∃ v : L →+* A, i.comp v = u := by
  choose v hv using h
  exact ⟨{ toFun := v
           map_one' := hi (by simp [hv])
           map_zero' := hi (by simp [hv])
           map_add' := fun x y => hi (by simp [hv])
           map_mul' := fun x y => hi (by simp [hv]) }, RingHom.ext hv⟩

end

section
variable {A B C R L : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing R] [CommRing L]
  [Algebra A B] [Algebra A C] [Algebra A R]

variable {U V W Y Z : Scheme.{u}}

def Compatible (p : V ⟶ U) (q : V ⟶ Y) (j : W ⟶ U) (r : W ⟶ Y) : Prop :=
  ∀ ⦃Z : Scheme.{u}⦄ (a : Z ⟶ W) (b : Z ⟶ V), a ≫ j = b ≫ p → a ≫ r = b ≫ q

lemma Compatible.pre {p : V ⟶ U} {q : V ⟶ Y} {j : W ⟶ U} {r : W ⟶ Y}
    (h : Compatible p q j r) (i : Z ⟶ W) : Compatible p q (i ≫ j) (i ≫ r) := by
  intro _ a b e
  rw [← Category.assoc]
  exact h _ _ (by rw [Category.assoc,e])

lemma Compatible.points {p : V ⟶ U} [Surjective p] {q : V ⟶ Y} {j : W ⟶ U} {r : W ⟶ Y}
    (h : Compatible p q j r) (m : U → Y) (hm : ∀ x, q x = m (p x)) (x : W) : r x = m (j x) := by
  obtain ⟨z,rfl⟩ := (pullback.fst j p).surjective x
  rw [← Scheme.Hom.comp_apply,h _ _ pullback.condition,Scheme.Hom.comp_apply,hm,
    ← Scheme.Hom.comp_apply,← pullback.condition,Scheme.Hom.comp_apply]

lemma compatible_of_isPullback {p : V ⟶ U} {q : V ⟶ Y} {j : W ⟶ U} {r : W ⟶ Y}
    {a : Z ⟶ W} {b : Z ⟶ V} (h : IsPullback a b j p) (he : a ≫ r = b ≫ q) :
    Compatible p q j r := by
  intro _ i k hik
  rw [← h.lift_fst i k hik,Category.assoc,he,← Category.assoc,h.lift_snd]

lemma tensor_pb (A R B : Type u) [CommRing A] [CommRing R] [CommRing B] [Algebra A R] [Algebra A B] :
    IsPullback (Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[A] B))))
      (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := A) (A := R)
        (B := B)).toRingHom)) (Spec.map (CommRingCat.ofHom (algebraMap A R)))
      (Spec.map (CommRingCat.ofHom (algebraMap A B))) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct A R B)

lemma spec_cancel {R S L : CommRingCat.{u}} (i : R ⟶ S) (hi : Function.Injective i.hom)
    (f g : Spec R ⟶ Spec L) (h : Spec.map i ≫ f = Spec.map i ≫ g) : f = g := by
  rw [← Spec.map_preimage f,← Spec.map_preimage g] at h ⊢
  rw [← Spec.map_comp,← Spec.map_comp] at h
  exact congrArg Spec.map (CommRingCat.hom_ext
    (RingHom.ext fun x => hi (DFunLike.congr_fun
      (congrArg CommRingCat.Hom.hom (Spec.map_injective h)) x)))

end

section
variable {A B C R L : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing R] [CommRing L]
  [Algebra A B] [Algebra A C] [Algebra A R]

variable {U V W Y Z : Scheme.{u}}

lemma compare_affine {A B R L : CommRingCat.{u}} {p : A ⟶ B} (hi : Function.Injective p.hom)
    {q : Spec B ⟶ Y} {j : Spec R ⟶ Spec A} [Flat j] {r t : Spec R ⟶ Y}
    (h : Compatible (Spec.map p) q j r) (h' : Compatible (Spec.map p) q j t)
    (k : Spec L ⟶ Y) [IsOpenImmersion k] (hr : Set.range ⇑r ⊆ Set.range ⇑k)
    (ht : Set.range ⇑t ⊆ Set.range ⇑k) : r = t := by
  let _ := p.hom.toAlgebra
  let _ := (Spec.preimage j).hom.toAlgebra
  have : Module.Flat A R := RingHom.flat_algebraMap_iff.mp
    ((HasRingHomProperty.Spec_iff (P := @Flat) (φ := Spec.preimage j)).mp
      (by rw [Spec.map_preimage];infer_instance))
  have pb := (tensor_pb A R B).w
  have eq : Spec.map (CommRingCat.ofHom (algebraMap A R)) = j := Spec.map_preimage _
  rw [eq] at pb
  let i := CommRingCat.ofHom (algebraMap R (R ⊗[A] B))
  have hh : Spec.map i ≫ r = Spec.map i ≫ t := (h _ _ pb).trans (h' _ _ pb).symm
  have h₀ := spec_cancel i (tensor_inj (A := A) (R := R) (B := B) hi)
    (IsOpenImmersion.lift k r hr) (IsOpenImmersion.lift k t ht) (by
      rw [← cancel_mono k,Category.assoc,Category.assoc,IsOpenImmersion.lift_fac,
        IsOpenImmersion.lift_fac,hh])
  exact (IsOpenImmersion.lift_fac k r hr).symm.trans ((congrArg (· ≫ k) h₀).trans
    (IsOpenImmersion.lift_fac k t ht))

lemma compatible_unique {A B : CommRingCat.{u}} {p : A ⟶ B} (hi : Function.Injective p.hom)
    [Surjective (Spec.map p)] {q : Spec B ⟶ Y} (m : Spec A → Y)
    (hm : ∀ x, q x = m (Spec.map p x)) {j : W ⟶ Spec A} [Flat j] {r t : W ⟶ Y}
    (h : Compatible (Spec.map p) q j r) (h' : Compatible (Spec.map p) q j t) :
    r = t := by
  have he (x : W) : r x = t x := (h.points m hm x).trans (h'.points m hm x).symm
  apply Scheme.hom_ext_of_forall
  intro x
  obtain ⟨K,hK,hx,_⟩ := exists_isAffineOpen_mem_and_subset
    (show r x ∈ (⊤ : Y.Opens) from trivial)
  obtain ⟨U,hU,hux,hs⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ r ⁻¹ᵁ K from hx)
  refine ⟨U,hux,?_⟩
  have eq : hU.fromSpec ≫ r = hU.fromSpec ≫ t := by
    apply compare_affine hi (h.pre _) (h'.pre _) hK.fromSpec
    · rw [hK.range_fromSpec]
      rintro _ ⟨z,rfl⟩
      rw [Scheme.Hom.comp_apply]
      exact hs (show hU.fromSpec z ∈ (↑U : Set W) by rw [← hU.range_fromSpec];exact ⟨_,rfl⟩)
    rw [hK.range_fromSpec]
    rintro _ ⟨z,rfl⟩
    rw [Scheme.Hom.comp_apply,← he]
    exact hs (show hU.fromSpec z ∈ (↑U : Set W) by rw [← hU.range_fromSpec];exact ⟨_,rfl⟩)
  rw [← cancel_epi hU.isoSpec.inv,← Category.assoc,← Category.assoc]
  exact eq

end

section
variable {A B C R L : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing R] [CommRing L]
  [Algebra A B] [Algebra A C] [Algebra A R]

variable {U V W Y Z : Scheme.{u}}

lemma chart_descent [Module.Flat A R] (hi : Function.Injective (algebraMap A B))
    (g h : B →ₐ[A] C) (hf : ∀ x, g x = h x → ∃ y, algebraMap A B y = x)
    (q : Spec (CommRingCat.of B) ⟶ Y)
    (hq : Spec.map (CommRingCat.ofHom g.toRingHom) ≫ q =
      Spec.map (CommRingCat.ofHom h.toRingHom) ≫ q)
    {L : CommRingCat.{u}} (k : Spec L ⟶ Y) [IsOpenImmersion k]
    (hk : Set.range ⇑(Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight
      (R := A) (A := R) (B := B)).toRingHom) ≫ q) ⊆ Set.range ⇑k) :
    ∃ r : Spec (CommRingCat.of R) ⟶ Y,
      Compatible (Spec.map (CommRingCat.ofHom (algebraMap A B))) q
        (Spec.map (CommRingCat.ofHom (algebraMap A R))) r := by
  let i := CommRingCat.ofHom (Algebra.TensorProduct.includeRight
    (R := A) (A := R) (B := B)).toRingHom
  let j := CommRingCat.ofHom (Algebra.TensorProduct.includeRight
    (R := A) (A := R) (B := C)).toRingHom
  let a (f : B →ₐ[A] C) := CommRingCat.ofHom f.toRingHom
  let b (f : B →ₐ[A] C) := CommRingCat.ofHom (Algebra.TensorProduct.map
    (AlgHom.id A R) f).toRingHom
  have nat (f : B →ₐ[A] C) : i ≫ b f = a f ≫ j := by
    apply CommRingCat.hom_ext
    ext x
    change Algebra.TensorProduct.map (AlgHom.id A R) f ((1 : R) ⊗ₜ[A] x) = 1 ⊗ₜ[A] f x
    simp
  let t := IsOpenImmersion.lift k (Spec.map i ≫ q) hk
  have ht : t ≫ k = Spec.map i ≫ q := IsOpenImmersion.lift_fac _ _ _
  let l := Spec.preimage t
  have hl : l ≫ b g = l ≫ b h := by
    apply Spec.map_injective
    rw [Spec.map_comp,Spec.map_comp,← cancel_mono k,Category.assoc,Category.assoc,
      show Spec.map l = t from Spec.map_preimage _,ht,← Category.assoc,← Spec.map_comp,nat,
      ← Category.assoc,← Spec.map_comp,nat,Spec.map_comp,Spec.map_comp,Category.assoc,Category.assoc]
    exact congrArg (Spec.map j ≫ ·) hq
  obtain ⟨d,hd⟩ := ring_factor (tensor_inj (R := R) hi) l.hom
    (fun x => tensor_exact g h hf _ (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hl) x))
  refine ⟨Spec.map (CommRingCat.ofHom d) ≫ k,compatible_of_isPullback (tensor_pb A R B) ?_⟩
  have hv : CommRingCat.ofHom d ≫ CommRingCat.ofHom (algebraMap R (R ⊗[A] B)) = l :=
    CommRingCat.hom_ext hd
  rw [← Category.assoc,← Spec.map_comp,hv,show Spec.map l = t from Spec.map_preimage _,ht]

end

section
variable {A B C R L : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing R] [CommRing L]
  [Algebra A B] [Algebra A C] [Algebra A R]

variable {U V W Y Z : Scheme.{u}}

lemma patch {A B : CommRingCat.{u}} {p : A ⟶ B} (hi : Function.Injective p.hom)
    [Surjective (Spec.map p)] {q : Spec B ⟶ Y} (m : Spec A → Y)
    (hm : ∀ x, q x = m (Spec.map p x))
    (U : (Spec A).OpenCover)
    (r : ∀ i, U.X i ⟶ Y) (hr : ∀ i, Compatible (Spec.map p) q (U.f i) (r i)) :
    ∃ t : Spec A ⟶ Y, Spec.map p ≫ t = q := by
  have hv (i j : U.I₀) :
      pullback.fst (U.f i) (U.f j) ≫ r i = pullback.snd (U.f i) (U.f j) ≫ r j := by
    apply compatible_unique hi m hm ((hr i).pre _)
    rw [pullback.condition]
    exact (hr j).pre _
  refine ⟨U.glueMorphisms r hv,?_⟩
  apply Scheme.Cover.hom_ext (U.pullback₁ (Spec.map p))
  intro i
  rw [← U.pullbackHom_map_assoc (Spec.map p) i (U.glueMorphisms r hv),U.ι_glueMorphisms r hv i]
  exact hr i _ _ (U.pullbackHom_map (Spec.map p) i)

lemma neighborhoods (p : U → Y) (hp : Continuous p) (x : U) :
    ∃ (R : CommRingCat.{u}) (j : Spec R ⟶ U), IsOpenImmersion j ∧ x ∈ Set.range ⇑j ∧
      ∃ (L : CommRingCat.{u}) (k : Spec L ⟶ Y), IsOpenImmersion k ∧
        ∀ y, p (j y) ∈ Set.range ⇑k := by
  obtain ⟨K,hK,hx,_⟩ := exists_isAffineOpen_mem_and_subset
    (show p x ∈ (⊤ : Y.Opens) from trivial)
  let V : U.Opens := ⟨p ⁻¹' (K : Set Y),hp.isOpen_preimage _ K.isOpen⟩
  obtain ⟨W,hW,hw,hs⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ V from hx)
  refine ⟨_,hW.fromSpec,inferInstance,?_,_,hK.fromSpec,inferInstance,?_⟩
  · rwa [hW.range_fromSpec]
  intro y
  rw [hK.range_fromSpec]
  exact hs (show hW.fromSpec y ∈ (↑W : Set U) by rw [← hW.range_fromSpec];exact ⟨_,rfl⟩)

end

section
variable {A B C R L : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing R] [CommRing L]
  [Algebra A B] [Algebra A C] [Algebra A R]

variable {U V W Y Z : Scheme.{u}}

theorem from_equalizer (hi : Function.Injective (algebraMap A B))
    (hs : Function.Surjective (PrimeSpectrum.comap (algebraMap A B)))
    (g h : B →ₐ[A] C) (hf : ∀ x, g x = h x → ∃ y, algebraMap A B y = x)
    (q : Spec (CommRingCat.of B) ⟶ Y)
    (hq : Spec.map (CommRingCat.ofHom g.toRingHom) ≫ q =
      Spec.map (CommRingCat.ofHom h.toRingHom) ≫ q)
    (m : Spec (CommRingCat.of A) → Y) (hm : Continuous m)
    (he : ∀ x, q x = m (Spec.map (CommRingCat.ofHom (algebraMap A B)) x)) :
    ∃ t : Spec (CommRingCat.of A) ⟶ Y, Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ t = q := by
  let i := CommRingCat.ofHom (algebraMap A B)
  have : Surjective (Spec.map i) := ⟨hs⟩
  choose R j hj hx L k hk hmem using neighborhoods m hm
  let U : (Spec (CommRingCat.of A)).OpenCover :=
    { I₀ := Spec (CommRingCat.of A)
      X := fun x => Spec (R x)
      f := j
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        exact ⟨fun x => ⟨x,hx x⟩,hj⟩ }
  have hr (x : Spec (CommRingCat.of A)) : ∃ r : Spec (R x) ⟶ Y,
      Compatible (Spec.map i) q (j x) r := by
    let _ : Algebra A (R x) := (Spec.preimage (j x)).hom.toAlgebra
    have : Module.Flat A (R x) := RingHom.flat_algebraMap_iff.mp
      ((HasRingHomProperty.Spec_iff (P := @Flat) (φ := Spec.preimage (j x))).mp
        (by rw [Spec.map_preimage];infer_instance))
    have e : Spec.map (CommRingCat.ofHom (algebraMap A (R x))) = j x := Spec.map_preimage _
    rw [← e]
    apply chart_descent hi g h hf q hq (k x)
    rintro _ ⟨z,rfl⟩
    rw [Scheme.Hom.comp_apply,he,← Scheme.Hom.comp_apply,← (tensor_pb A (R x) B).w,
      e,Scheme.Hom.comp_apply]
    exact hmem x _
  choose r hr using hr
  exact patch (p := i) hi m he U r hr

end

section
variable {A B C R L : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing R] [CommRing L]
  [Algebra A B] [Algebra A C] [Algebra A R]

variable {Y : Scheme.{u}}

omit [Algebra A B] in
lemma cancel {i : A →+* B}
    (hi : Function.Injective i) (hs : Function.Surjective (PrimeSpectrum.comap i))
    {r t : Spec (.of A) ⟶ Y}
    (h : Spec.map (CommRingCat.ofHom i) ≫ r = Spec.map (CommRingCat.ofHom i) ≫ t) :
    r = t := by
  let p := Spec.map (CommRingCat.ofHom i)
  have : Surjective p := ⟨hs⟩
  apply compatible_unique (p := CommRingCat.ofHom i) hi (q := p ≫ r) (⇑r)
    (fun _ => rfl) (j := 𝟙 _)
  · intro _ a b e
    rw [Category.comp_id] at e
    rw [e,Category.assoc]
  intro _ a b e
  rw [Category.comp_id] at e
  rw [e,Category.assoc,show p ≫ t = p ≫ r from h.symm]

omit [Algebra A B] [Algebra A C] in
theorem fork {i : A →+* B} (hi : Function.Injective i)
    (hs : Function.Surjective (PrimeSpectrum.comap i)) (g h : B →+* C)
    (ew : g.comp i = h.comp i) (hf : ∀ x, g x = h x → ∃ y, i y = x)
    (q : Spec (.of B) ⟶ Y)
    (hq : Spec.map (CommRingCat.ofHom g) ≫ q = Spec.map (CommRingCat.ofHom h) ≫ q)
    (m : Spec (.of A) → Y) (hm : Continuous m)
    (he : ∀ x, q x = m (Spec.map (CommRingCat.ofHom i) x)) :
    ∃ t : Spec (.of A) ⟶ Y, Spec.map (CommRingCat.ofHom i) ≫ t = q := by
  let _ := i.toAlgebra
  let _ := (g.comp i).toAlgebra
  let g' : B →ₐ[A] C := { __ := g, commutes' := fun _ => rfl }
  let h' : B →ₐ[A] C := { __ := h, commutes' := fun a => DFunLike.congr_fun ew.symm a }
  exact from_equalizer hi hs g' h' hf q hq m hm he

omit [Algebra A B] in
lemma scheme_prod (a : Spec (.of A) ⟶ Y) (b : Spec (.of B) ⟶ Y) :
    ∃ r : Spec (.of (A × B)) ⟶ Y,
      Spec.map (CommRingCat.ofHom (RingHom.fst A B)) ≫ r = a ∧
      Spec.map (CommRingCat.ofHom (RingHom.snd A B)) ≫ r = b := by
  refine ⟨inv (coprodSpec A B) ≫ coprod.desc a b,?_,?_⟩
  · rw [← coprodSpec_inl,Category.assoc,IsIso.hom_inv_id_assoc,coprod.inl_desc]
  rw [← coprodSpec_inr,Category.assoc,IsIso.hom_inv_id_assoc,coprod.inr_desc]

omit [Algebra A B] in
lemma prod_points (x : Spec (.of (A × B))) :
    x ∈ Set.range ⇑(Spec.map (CommRingCat.ofHom (RingHom.fst A B))) ∨
    x ∈ Set.range ⇑(Spec.map (CommRingCat.ofHom (RingHom.snd A B))) := by
  obtain ⟨y,rfl⟩ := (coprodSpec A B).surjective x
  obtain ⟨z|z,rfl⟩ := (coprodMk _ _).surjective y
  · exact Or.inl ⟨z,by rw [coprodMk_inl,← Scheme.Hom.comp_apply,coprodSpec_inl]⟩
  exact Or.inr ⟨z,by rw [coprodMk_inr,← Scheme.Hom.comp_apply,coprodSpec_inr]⟩

end

section
variable {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
  {Y : Scheme.{u}}

noncomputable abbrev sp (A : Type u) [CommRing A] := Spec (CommRingCat.of A)
noncomputable abbrev sm (i : A →+* B) : sp B ⟶ sp A := Spec.map (CommRingCat.ofHom i)

lemma sm_comp (f : A →+* B) (g : B →+* C) : sm g ≫ sm f = sm (g.comp f) :=
  (Spec.map_comp (CommRingCat.ofHom f) (CommRingCat.ofHom g)).symm

lemma sq_inverse (i : A →+* B) (hs : Function.Surjective i) (hi : RingHom.ker i ^ 2 = ⊥) :
    ∃ r : sp A → sp B, Continuous r ∧ (∀ x, r (sm i x) = x) ∧ ∀ y, sm i (r y) = y := by
  have hi' : Topology.IsClosedEmbedding ⇑(sm i) :=
    PrimeSpectrum.isClosedEmbedding_comap_of_surjective B i hs
  have h : Function.Surjective (sm i) :=
    sq_surj _ _ (CommRingCat.ofHom i) hs hi
  obtain ⟨r,hr⟩ := h.hasRightInverse
  refine ⟨r,hi'.toIsEmbedding.continuous_iff.mpr ?_,fun x => hi'.injective (hr _),hr⟩
  rw [show ⇑(sm i) ∘ r = id from funext hr]
  exact continuous_id

lemma duo_cancel (a : A →+* B) (b : A →+* C) (hi : Function.Injective (a.prod b))
    (hs : Function.Surjective (sm a)) {r t : sp A ⟶ Y}
    (ha : sm a ≫ r = sm a ≫ t) (hb : sm b ≫ r = sm b ≫ t) : r = t := by
  have h₁ : sm (RingHom.fst B C) ≫ sm (a.prod b) = sm a := by rw [sm_comp]; rfl
  have h₂ : sm (RingHom.snd B C) ≫ sm (a.prod b) = sm b := by rw [sm_comp]; rfl
  have hu : Function.Surjective (sm (a.prod b)) := by
    intro x
    obtain ⟨y,rfl⟩ := hs x
    exact ⟨sm (RingHom.fst B C) y,by rw [← Scheme.Hom.comp_apply,h₁]⟩
  apply cancel hi hu
  change sm (a.prod b) ≫ r = sm (a.prod b) ≫ t
  rw [← cancel_epi (coprodSpec B C)]
  apply coprod.hom_ext
  · rw [← Category.assoc,← Category.assoc,coprodSpec_inl,
      ← Category.assoc,← Category.assoc,coprodSpec_inl,h₁,ha]
  rw [← Category.assoc,← Category.assoc,coprodSpec_inr,
    ← Category.assoc,← Category.assoc,coprodSpec_inr,h₂,hb]

end

section
variable {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
  {Y : Scheme.{u}}

theorem paste (a : A →+* B) (b : A →+* C) (g : B →+* D) (h : C →+* D)
    (ew : g.comp a = h.comp b) (hi : Function.Injective (a.prod b))
    (hf : ∀ x y, g x = h y → ∃ z, a z = x ∧ b z = y)
    (hs : Function.Surjective a) (ha : RingHom.ker a ^ 2 = ⊥)
    (ht : Function.Surjective (sm h))
    {r : sp B ⟶ Y} {t : sp C ⟶ Y} (he : sm g ≫ r = sm h ≫ t) :
    ∃ v : sp A ⟶ Y, sm a ≫ v = r ∧ sm b ≫ v = t := by
  obtain ⟨q,hq,hq'⟩ := scheme_prod r t
  let u := RingHom.fst B C
  let w := RingHom.snd B C
  change sm u ≫ q = r at hq
  change sm w ≫ q = t at hq'
  have h₁ : sm u ≫ sm (a.prod b) = sm a := by rw [sm_comp];rfl
  have h₂ : sm w ≫ sm (a.prod b) = sm b := by rw [sm_comp];rfl
  obtain ⟨l,hl,hl',hl''⟩ := sq_inverse a hs ha
  have hu : Function.Surjective (sm (a.prod b)) := by
    intro x
    exact ⟨sm u (l x),by rw [← Scheme.Hom.comp_apply,h₁,hl'']⟩
  have hx : (g.comp u).comp (a.prod b) = (h.comp w).comp (a.prod b) := ew
  have hy (x : B × C) (e : (g.comp u) x = (h.comp w) x) : ∃ z, (a.prod b) z = x := by
    obtain ⟨z,hz,hz'⟩ := hf x.1 x.2 e
    exact ⟨z,Prod.ext hz hz'⟩
  have hq₀ : sm (g.comp u) ≫ q = sm (h.comp w) ≫ q := by
    rw [← sm_comp,← sm_comp,Category.assoc,Category.assoc,hq,hq',he]
  have hq₁ (x : sp (B × C)) : q x = (⇑r ∘ l) (sm (a.prod b) x) := by
    rcases prod_points x with ⟨x,rfl⟩|⟨x,rfl⟩
    · change q (sm u x) = r (l (sm (a.prod b) (sm u x)))
      rw [← Scheme.Hom.comp_apply,hq,← Scheme.Hom.comp_apply,h₁,hl']
    change q (sm w x) = r (l (sm (a.prod b) (sm w x)))
    rw [← Scheme.Hom.comp_apply,hq',← Scheme.Hom.comp_apply,h₂]
    obtain ⟨z,rfl⟩ := ht x
    rw [← Scheme.Hom.comp_apply,← he,← Scheme.Hom.comp_apply,sm_comp,← ew,← sm_comp,
      Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,hl']
  obtain ⟨v,hv⟩ := fork hi hu _ _ hx hy q hq₀ (⇑r ∘ l) (r.continuous.comp hl) hq₁
  change sm (a.prod b) ≫ v = q at hv
  exact ⟨v,by rw [← h₁,Category.assoc,hv,hq],by rw [← h₂,Category.assoc,hv,hq']⟩

end

end AffineFork
/-!
# Lifting infinitesimal tangent vectors over an arbitrary affine test scheme

Credit: @PythonProgrammer77, Codex (GPT-6), for MO 134596.

For an S-point x of a scheme over k, consider lifts to split extensions
of S by S-modules. Suppose x lifts, after faithfully flat base change
to A, to an affine scheme formally smooth over k and formally étale
over the original scheme. Then the functor of tangent vectors at x
takes surjective module maps to surjections.

The key is to identify the restriction of this functor to A-modules
with the analogous functor upstairs, using a square-zero pushout.
There it is represented by a projective module of differentials.
Gluing using the module equalizer then gives the lifting result.
-/

namespace TangentChoices
open CategoryTheory AlgebraicGeometry AffineFork DescentModule TensorProduct
universe u

section
variable {k S A M N : Type u} [CommRing k] [CommRing S] [CommRing A] [Algebra S A]
  [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
  {Y : Scheme.{u}} (s : Y ⟶ sp k) (x : sp S ⟶ Y)

scoped instance opModule : Module Sᵐᵒᵖ M :=
  Module.compHom M ((RingHom.id S).fromOpposite (fun _ _ => mul_comm _ _))

scoped instance opCentral : IsCentralScalar S M := ⟨fun _ _ => rfl⟩

open TrivSqZeroExt

noncomputable abbrev pr (S M : Type u) [CommRing S] [AddCommGroup M] [Module S M] :
    TrivSqZeroExt S M →+* S := (fstHom S S M).toRingHom

noncomputable def change (f : M →ₗ[S] N) : TrivSqZeroExt S M →+* TrivSqZeroExt S N where
  toFun t := (t.fst, f t.snd)
  map_one' := TrivSqZeroExt.ext rfl (map_zero f)
  map_zero' := TrivSqZeroExt.ext rfl (map_zero f)
  map_add' x y := TrivSqZeroExt.ext rfl (map_add f _ _)
  map_mul' x y := by
    refine TrivSqZeroExt.ext rfl ?_
    change f (x.fst • y.snd + y.fst • x.snd) = x.fst • f y.snd + y.fst • f x.snd
    rw [map_add,map_smul,map_smul]

lemma pr_surj : Function.Surjective (pr S M) := fun t => ⟨(t,0),rfl⟩

lemma pr_sq : RingHom.ker (pr S M) ^ 2 = ⊥ := by
  rw [pow_two,eq_bot_iff,Ideal.mul_le]
  intro r hr t ht
  change r.fst = 0 at hr
  change t.fst = 0 at ht
  change r * t = 0
  apply TrivSqZeroExt.ext
  · simp [hr]
  change r.fst • t.snd + t.fst • r.snd = 0
  simp [hr,ht]

lemma pr_onto : Function.Surjective (sm (pr S M)) :=
  let ⟨q,_,_,h⟩ := sq_inverse (pr S M) pr_surj pr_sq
  fun t => ⟨q t,h t⟩

lemma base_change (f : M →ₗ[S] N) :
    (change f).comp (inlHom S M) = inlHom S N :=
  RingHom.ext fun _ => TrivSqZeroExt.ext rfl (map_zero f)

lemma pr_change (f : M →ₗ[S] N) :
    (pr S N).comp (change f) = pr S M := rfl

lemma change_surj (f : M →ₗ[S] N) : Function.Surjective (sm (change f)) := by
  intro t
  obtain ⟨w,rfl⟩ := pr_onto t
  exact ⟨sm (pr S N) w,by rw [← Scheme.Hom.comp_apply,sm_comp,pr_change]⟩

end

section
variable {k S A M N : Type u} [CommRing k] [CommRing S] [CommRing A] [Algebra S A]
  [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
  {Y : Scheme.{u}} (s : Y ⟶ sp k) (x : sp S ⟶ Y)
open TrivSqZeroExt
variable (d : k →+* S)

def Tangent (M : Type u) [AddCommGroup M] [Module S M] :=
  { v : sp (TrivSqZeroExt S M) ⟶ Y //
    sm (pr S M) ≫ v = x ∧ v ≫ s = sm ((inlHom S M).comp d) }

noncomputable def move (f : M →ₗ[S] N) (v : Tangent s x d M) : Tangent s x d N :=
  ⟨sm (change f) ≫ v.val,by rw [← Category.assoc,sm_comp,pr_change,v.property.1],
   by rw [Category.assoc,v.property.2,sm_comp,← RingHom.comp_assoc,base_change]⟩

noncomputable def tangents : Choices S where
  obj := Tangent s x d
  map := move s x d
  id {M} _ _ v := by
    apply Subtype.ext
    change sm (change (LinearMap.id : M →ₗ[S] M)) ≫ v.val = v.val
    have h : sm (change (LinearMap.id : M →ₗ[S] M)) = 𝟙 _ := Spec.map_id _
    rw [h,Category.id_comp]
  comp f g v := by
    apply Subtype.ext
    change sm (change g) ≫ sm (change f) ≫ v.val = sm (change (g.comp f)) ≫ v.val
    rw [← Category.assoc,sm_comp]
    rfl

lemma change_inj {f : M →ₗ[S] N} (hi : Function.Injective f) : Function.Injective (change f) :=
  fun _ _ h => by
    have h₁ := congrArg fst h
    have h₂ := congrArg snd h
    exact TrivSqZeroExt.ext h₁ (hi h₂)

end

section
variable {k S A M N : Type u} [CommRing k] [CommRing S] [CommRing A] [Algebra S A]
  [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
  {Y : Scheme.{u}} (s : Y ⟶ sp k) (x : sp S ⟶ Y)
open TrivSqZeroExt
variable (d : k →+* S)

lemma gluable [Module.FaithfullyFlat S A] : Gluable (tangents s x d) A where
  inj {M} _ _ u v h := by
    let j := TensorProduct.mk S A M (1 : A)
    apply Subtype.ext
    exact AffineFork.cancel (change_inj (f := j) ProjectiveDescent.unit_injection)
      (change_surj j) (congrArg Subtype.val h)
  glue {M} _ _ v h := by
    let j := TensorProduct.mk S A M (1 : A)
    let f := TensorProduct.mk S A (A ⊗[S] M) (1 : A)
    let g := j.lTensor A
    have wi : Function.Injective (change j) := change_inj ProjectiveDescent.unit_injection
    have ew : (change f).comp (change j) = (change g).comp (change j) := by
      ext z
      · rfl
      change (1 : A) ⊗ₜ[S] j z.snd = g (1 ⊗ₜ[S] z.snd)
      rw [show g = j.lTensor A from rfl,LinearMap.lTensor_tmul]
    have hf : ∀ z, change f z = change g z → ∃ w, change j w = z := by
      intro z hz
      have h' := congrArg snd hz.symm
      obtain ⟨w,hw⟩ := DescentModule.equalizer z.snd h'
      exact ⟨(z.fst,w),TrivSqZeroExt.ext rfl hw⟩
    let r := sm (inlHom S M) ≫ x
    change Tangent s x d (A ⊗[S] M) at v
    have he : ∀ t, v.val t = r (sm (change j) t) := by
      intro t
      obtain ⟨p,rfl⟩ := pr_onto t
      rw [← Scheme.Hom.comp_apply,v.property.1,← Scheme.Hom.comp_apply,
        ← Scheme.Hom.comp_apply,← Category.assoc,sm_comp,pr_change]
      unfold r
      rw [← Category.assoc,sm_comp,show sm ((pr S M).comp (inlHom S M)) = 𝟙 _ from
        Spec.map_id _, Category.id_comp]
    obtain ⟨t,ht⟩ := AffineFork.fork wi (change_surj j) (change f) (change g) ew hf v.val
      (congrArg Subtype.val h) r r.continuous he
    change sm (change j) ≫ t = v.val at ht
    have ht₁ := v.property.1
    rw [← ht,← Category.assoc,sm_comp,pr_change] at ht₁
    have ht₂ : t ≫ s = sm ((inlHom S M).comp d) := by
      apply AffineFork.cancel wi (change_surj j)
      change sm (change j) ≫ t ≫ s = sm (change j) ≫ _
      rw [← Category.assoc,ht,v.property.2,sm_comp,← RingHom.comp_assoc,base_change]
    exact ⟨(⟨t,ht₁,ht₂⟩ : Tangent s x d M),Subtype.ext ht⟩

end

section
variable {k S A M N : Type u} [CommRing k] [CommRing S] [CommRing A] [Algebra S A]
  [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
  {Y : Scheme.{u}} (s : Y ⟶ sp k) (x : sp S ⟶ Y)
open TrivSqZeroExt
variable (d : k →+* S)

variable [Module A M] [IsScalarTower S A M] [Module A N] [IsScalarTower S A N]

noncomputable def extend (S A M : Type u) [CommRing S] [CommRing A] [Algebra S A]
    [AddCommGroup M] [Module S M] [Module A M] [IsScalarTower S A M] :
    TrivSqZeroExt S M →+* TrivSqZeroExt A M where
  toFun t := (algebraMap S A t.fst,t.snd)
  map_one' := TrivSqZeroExt.ext (map_one _) rfl
  map_zero' := TrivSqZeroExt.ext (map_zero _) rfl
  map_add' x y := TrivSqZeroExt.ext (map_add _ _ _) rfl
  map_mul' x y := by
    refine TrivSqZeroExt.ext (map_mul _ _ _) ?_
    change x.fst • y.snd + y.fst • x.snd =
      algebraMap S A x.fst • y.snd + algebraMap S A y.fst • x.snd
    rw [algebraMap_smul,algebraMap_smul]

lemma extend_inj : Function.Injective ((pr S M).prod (extend S A M)) := by
  intro v w h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg (fun t => snd (Prod.snd t)) h
  exact TrivSqZeroExt.ext h₁ h₂

noncomputable def restrictT (v : Tangent s x d M) :
    Tangent s (sm (algebraMap S A) ≫ x) ((algebraMap S A).comp d) M :=
  ⟨sm (extend S A M) ≫ v.val,by
    rw [← Category.assoc,sm_comp,show (pr A M).comp (extend S A M) =
      (algebraMap S A).comp (pr S M) from rfl,← sm_comp,Category.assoc,v.property.1],
    by rw [Category.assoc,v.property.2,sm_comp];rfl⟩

lemma restrict_natural (v : Tangent s x d M) (e : M →ₗ[A] N) :
    restrictT (A := A) s x d (move s x d (e.restrictScalars S) v) =
    move _ _ _ e (restrictT s x d v) := by
  apply Subtype.ext
  change sm (extend S A N) ≫ sm (change (e.restrictScalars S)) ≫ v.val =
    sm (change e) ≫ sm (extend S A M) ≫ v.val
  rw [← Category.assoc,sm_comp,← Category.assoc,sm_comp]
  rfl

end

section
variable {k S A M N : Type u} [CommRing k] [CommRing S] [CommRing A] [Algebra S A]
  [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
  {Y : Scheme.{u}} (s : Y ⟶ sp k) (x : sp S ⟶ Y)
open TrivSqZeroExt
variable (d : k →+* S)

lemma restrict_bij [Module A M] [IsScalarTower S A M] (hx : x ≫ s = sm d) :
    Function.Bijective (restrictT (A := A) (M := M) s x d) := by
  constructor
  · intro u v h
    apply Subtype.ext
    exact duo_cancel _ _ (extend_inj (A := A)) pr_onto
      (u.property.1.trans v.property.1.symm) (congrArg Subtype.val h)
  intro t
  obtain ⟨v,h₁,h₂⟩ := paste (r := x) (t := t.val) (pr S M) (extend S A M) (algebraMap S A) (pr A M) rfl
    extend_inj (fun z w h => ⟨(z,w.snd),rfl,TrivSqZeroExt.ext h rfl⟩)
    pr_surj pr_sq pr_onto t.property.1.symm
  have hv : v ≫ s = sm ((inlHom S M).comp d) := by
    apply duo_cancel (pr S M) (extend S A M) extend_inj pr_onto
    · rw [← Category.assoc,h₁,hx,sm_comp]; rfl
    rw [← Category.assoc,h₂,t.property.2,sm_comp]; rfl
  exact ⟨⟨v,h₁,hv⟩,Subtype.ext h₂⟩

variable {V : Scheme.{u}} (j : V ⟶ Y)

def UniqueLift {V Y : Scheme.{u}} (j : V ⟶ Y) : Prop :=
  ∀ (R S : Type u) [CommRing R] [CommRing S] (π : R →+* S),
    Function.Surjective π → RingHom.ker π ^ 2 = ⊥ →
    ∀ (u : sp S ⟶ V) (v : sp R ⟶ Y), u ≫ j = sm π ≫ v →
      ∃! w : sp R ⟶ V, sm π ≫ w = u ∧ w ≫ j = v

end

section
variable {k S A M N : Type u} [CommRing k] [CommRing S] [CommRing A] [Algebra S A]
  [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
  {Y : Scheme.{u}} (s : Y ⟶ sp k) (x : sp S ⟶ Y)
open TrivSqZeroExt
variable (d : k →+* S)

variable {V : Scheme.{u}} {j : V ⟶ Y} {u : sp S ⟶ V} (h : u ≫ j = x)

noncomputable def pushT (h : u ≫ j = x) (v : Tangent (j ≫ s) u d M) : Tangent s x d M :=
  ⟨v.val ≫ j,by rw [← Category.assoc,v.property.1,h],
    by rw [Category.assoc,v.property.2]⟩

lemma push_natural (v : Tangent (j ≫ s) u d M) (e : M →ₗ[S] N) :
    pushT s x d h (move _ _ _ e v) = move _ _ _ e (pushT s x d h v) := by
  apply Subtype.ext
  exact Category.assoc _ _ _

lemma push_bij (hj : UniqueLift j) : Function.Bijective (pushT (M := M) s x d h) := by
  constructor
  · intro v w e
    have he : v.val ≫ j = w.val ≫ j := congrArg Subtype.val e
    obtain ⟨a,_,ha⟩ := hj _ _ (pr S M) pr_surj pr_sq u (w.val ≫ j)
      (by rw [← Category.assoc,w.property.1])
    exact Subtype.ext ((ha _ ⟨v.property.1,he⟩).trans (ha _ ⟨w.property.1,rfl⟩).symm)
  intro v
  obtain ⟨a,⟨h₁,h₂⟩,_⟩ := hj _ _ (pr S M) pr_surj pr_sq u v.val (h.trans v.property.1.symm)
  exact ⟨⟨a,h₁,by rw [← Category.assoc,h₂,v.property.2]⟩,Subtype.ext h₂⟩

end

section
variable {k S A M N : Type u} [CommRing k] [CommRing S] [CommRing A] [Algebra S A]
  [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
  {Y : Scheme.{u}} (s : Y ⟶ sp k) (x : sp S ⟶ Y)
open TrivSqZeroExt
variable (d : k →+* S)

structure Rep (T : Choices A) (L : Type u) [AddCommGroup L] [Module A L] where
  rep {X : Type u} [AddCommGroup X] [Module A X] : (L →ₗ[A] X) ≃ T.obj X
  natural {X Z : Type u} [AddCommGroup X] [Module A X] [AddCommGroup Z] [Module A Z]
    (f : L →ₗ[A] X) (g : X →ₗ[A] Z) : T.map g (rep f) = rep (g.comp f)

variable {V : Scheme.{u}} {j : V ⟶ Y} {u : sp A ⟶ V} {P : Type u}
  [AddCommGroup P] [Module S P] [Module A P] [IsScalarTower S A P]

noncomputable def transport (hx : x ≫ s = sm d) (hj : UniqueLift j)
    (h : u ≫ j = sm (algebraMap S A) ≫ x)
    (C : Rep (tangents (j ≫ s) u ((algebraMap S A).comp d)) P) :
    Coordinates (tangents s x d) A P where
  rep {M} _ _ _ _ :=
    (C.rep.trans (Equiv.ofBijective _ (push_bij s _ _ h hj))).trans
      (Equiv.ofBijective _ (restrict_bij s x d hx)).symm
  natural {M N} _ _ _ _ _ _ _ _ f g := by
    let r := Equiv.ofBijective _ (restrict_bij (M := M) (A := A) s x d hx)
    let t := Equiv.ofBijective _ (restrict_bij (M := N) (A := A) s x d hx)
    apply t.injective
    change restrictT s x d (move s x d (g.restrictScalars S)
      (r.symm (pushT s _ _ h (C.rep f)))) = t (t.symm (pushT s _ _ h (C.rep (g.comp f))))
    rw [t.apply_symm_apply, restrict_natural]
    change move _ _ _ g (r (r.symm _)) = _
    rw [r.apply_symm_apply]
    exact (push_natural s _ _ h (C.rep f) g).symm.trans
      (congrArg (pushT s _ _ h) (C.natural f g))

end

section
variable {k S A M N : Type u} [CommRing k] [CommRing S] [CommRing A] [Algebra S A]
  [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
  {Y : Scheme.{u}} (s : Y ⟶ sp k) (x : sp S ⟶ Y)
open TrivSqZeroExt
variable (d : k →+* S)
open KaehlerDifferential
variable {B : Type u} [CommRing B] [Algebra k B] [Algebra B S]

lemma sm_injective {B C : Type u} [CommRing B] [CommRing C] :
    Function.Injective (@sm B C _ _) := by
  intro a b h
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)

noncomputable def exponent (f : S ⊗[B] Ω[B⁄k] →ₗ[S] M) : B →+* TrivSqZeroExt S M where
  toFun b := (algebraMap B S b, f (1 ⊗ₜ[B] D k B b))
  map_one' := by
    refine TrivSqZeroExt.ext (map_one _) ?_
    simp
  map_zero' := by
    refine TrivSqZeroExt.ext (map_zero _) ?_
    simp
  map_add' a b := by
    refine TrivSqZeroExt.ext (map_add _ _ _) ?_
    simp [tmul_add]
    rfl
  map_mul' a b := by
    refine TrivSqZeroExt.ext (map_mul _ _ _) ?_
    change f (1 ⊗ₜ[B] D k B (a*b)) = algebraMap B S a • f (1 ⊗ₜ[B] D k B b) +
      algebraMap B S b • f (1 ⊗ₜ[B] D k B a)
    rw [Derivation.leibniz,tmul_add,map_add,← smul_tmul,← smul_tmul,
      Algebra.smul_def,Algebra.smul_def,mul_one,mul_one,← map_smul,← map_smul,
      smul_tmul',smul_tmul',smul_eq_mul,smul_eq_mul,mul_one,mul_one]

noncomputable def affineT (f : S ⊗[B] Ω[B⁄k] →ₗ[S] M) :
    Tangent (sm (algebraMap k B)) (sm (algebraMap B S))
      ((algebraMap B S).comp (algebraMap k B)) M :=
  ⟨sm (exponent f),by rw [sm_comp];rfl,by
    rw [sm_comp]
    congr 1
    apply RingHom.ext
    intro a
    refine TrivSqZeroExt.ext rfl ?_
    change f (1 ⊗ₜ[B] D k B (algebraMap k B a)) = 0
    simp⟩

end

section
variable {k S A M N : Type u} [CommRing k] [CommRing S] [CommRing A] [Algebra S A]
  [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
  {Y : Scheme.{u}} (s : Y ⟶ sp k) (x : sp S ⟶ Y)
open TrivSqZeroExt
variable (d : k →+* S)
open KaehlerDifferential
variable {B : Type u} [CommRing B] [Algebra k B] [Algebra B S]

lemma affine_inj : Function.Injective (affineT (B := B) (k := k) (S := S) (M := M)) := by
  intro f g e
  have h : exponent f = exponent g := sm_injective (congrArg Subtype.val e)
  let := Module.compHom M (algebraMap B S)
  let : IsScalarTower B S M := IsScalarTower.of_compHom B S M
  let := Module.compHom M (algebraMap k B)
  let : IsScalarTower k B M := IsScalarTower.of_compHom k B M
  ext w
  exact congrArg snd (DFunLike.congr_fun h w)

lemma affine_surj : Function.Surjective (affineT (B := B) (k := k) (S := S) (M := M)) := by
  intro v
  let a : B →+* TrivSqZeroExt S M := (Spec.preimage v.val).hom
  have ha : sm a = v.val := Spec.map_preimage _
  have h₁ := v.property.1
  have h₂ := v.property.2
  rw [← ha,sm_comp] at h₁ h₂
  have hb (b : B) : (a b).fst = algebraMap B S b := DFunLike.congr_fun (sm_injective h₁) b
  have hc (z : k) : (a (algebraMap k B z)).snd = 0 :=
    congrArg snd (DFunLike.congr_fun (sm_injective h₂) z)
  let := Module.compHom M (algebraMap B S)
  let : IsScalarTower B S M := IsScalarTower.of_compHom B S M
  let := Module.compHom M (algebraMap k B)
  let : IsScalarTower k B M := IsScalarTower.of_compHom k B M
  have hm (x y : B) : (a (x*y)).snd = x • (a y).snd + y • (a x).snd := by
    rw [map_mul,snd_mul,hb,hb]
    rfl
  let δ : Derivation k B M := Derivation.mk'
    { toFun b := (a b).snd
      map_add' x y := by rw [map_add];rfl
      map_smul' z b := by
        rw [Algebra.smul_def,hm,hc,smul_zero,add_zero]
        rfl } hm
  refine ⟨δ.liftKaehlerDifferential.liftBaseChange S,Subtype.ext ?_⟩
  change sm (exponent _) = v.val
  rw [← ha]
  congr 1
  apply RingHom.ext
  intro b
  refine TrivSqZeroExt.ext (hb b).symm ?_
  change δ.liftKaehlerDifferential.liftBaseChange S (1 ⊗ₜ[B] D k B b) = δ b
  rw [LinearMap.liftBaseChange_tmul,one_smul,Derivation.liftKaehlerDifferential_comp_D]

end

section
variable {k S A M N : Type u} [CommRing k] [CommRing S] [CommRing A] [Algebra S A]
  [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
  {Y : Scheme.{u}} (s : Y ⟶ sp k) (x : sp S ⟶ Y)
open TrivSqZeroExt
variable (d : k →+* S)
open KaehlerDifferential
variable {B : Type u} [CommRing B] [Algebra k B] [Algebra B S]

noncomputable def affineCoordinates :
    Rep (tangents (sm (algebraMap k B)) (sm (algebraMap B S))
      ((algebraMap B S).comp (algebraMap k B))) (S ⊗[B] Ω[B⁄k]) where
  rep {M} _ _ := Equiv.ofBijective (affineT (B := B) (S := S) (k := k) (M := M)) ⟨affine_inj,affine_surj⟩
  natural f g := by
    apply Subtype.ext
    change sm (change g) ≫ sm (exponent f) = sm (exponent (g.comp f))
    rw [sm_comp]
    rfl

end

section
variable {k S A M N : Type u} [CommRing k] [CommRing S] [CommRing A] [Algebra S A]
  [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
  {Y : Scheme.{u}} (s : Y ⟶ sp k) (x : sp S ⟶ Y)
open TrivSqZeroExt
variable (d : k →+* S)

open KaehlerDifferential
open OMA.S_mo_134596
theorem lift_tangent [Module.FaithfullyFlat S A] {B : Type u} [CommRing B]
    (j : sp B ⟶ Y) (u : sp A ⟶ sp B) (h : u ≫ j = sm (algebraMap S A) ≫ x)
    (hx : x ≫ s = sm d) (hj : UniqueLift j) (hf : FormallySmooth (j ≫ s))
    (e : M →ₗ[S] N) (he : Function.Surjective e) :
    Function.Surjective (move s x d e) := by
  let _ := (Spec.preimage (j ≫ s)).hom.toAlgebra
  let _ := (Spec.preimage u).hom.toAlgebra
  have hj' : sm (algebraMap k B) = j ≫ s := Spec.map_preimage _
  have hu : sm (algebraMap B A) = u := Spec.map_preimage _
  have hd : (algebraMap B A).comp (algebraMap k B) = (algebraMap S A).comp d := by
    apply sm_injective
    rw [← sm_comp,← sm_comp,hu,hj',← Category.assoc,h,Category.assoc,hx]
  have hf' : Algebra.FormallySmooth k B := SmoothCharts.to_ring (by change FormallySmooth (sm (algebraMap k B)); rw [hj'];exact hf)
  have : Module.Projective B Ω[B⁄k] := Algebra.FormallySmooth.projective_kaehlerDifferential
  have : Module.Projective A (A ⊗[B] Ω[B⁄k]) := inferInstance
  have c : Nonempty (Rep (tangents (j ≫ s) u ((algebraMap S A).comp d))
      (A ⊗[B] Ω[B⁄k])) := by
    rw [← hd,← hu,← hj']
    exact ⟨affineCoordinates⟩
  obtain ⟨C⟩ := c
  exact lift_choices (transport s x d hx hj h C) (gluable s x d) e he

end

end TangentChoices

/-!
# Descending a lift along an injection of thickenings

Credit: @PythonProgrammer77, Codex (GPT-6), for MO 134596.

Suppose the tangent functor at x sends module surjections to surjections.
For a lifting problem R → S at x, with square-zero kernel, it suffices
to solve the problem over W → A with R injecting into W and the maps
commuting. No flatness is necessary in this step.

First descend to D = S ×_A W by pasting. Let M be the kernel of D → S
and H its intersection with R. The difference from R defines a map
D → S ⋉ (M/H). Lift the resulting tangent to S ⋉ M. The second pushout
comes from the ring pullback D ×_{S ⋉ (M/H)} (S ⋉ M) ≃ R ⋉ M.
The projection onto R now gives the required lift.
-/

namespace SquareLift
open CategoryTheory AlgebraicGeometry AffineFork TangentChoices TrivSqZeroExt
universe u

section
variable {k R S D A W M N : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing D]
  [CommRing A] [CommRing W] [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
  {Y : Scheme.{u}} (s : Y ⟶ sp k) (x : sp S ⟶ Y)

lemma sq_prod {p : D →+* S} (hp : RingHom.ker p ^ 2 = ⊥)
    {x y : D} (hx : p x = 0) (hy : p y = 0) : x * y = 0 := by
  rw [pow_two,eq_bot_iff,Ideal.mul_le] at hp
  exact hp x hx y hy

lemma kernel_module (p : D →+* S) (hp : Function.Surjective p) (hq : RingHom.ker p ^ 2 = ⊥) :
    ∃ _ : Module S (RingHom.ker p), ∀ (z : D) (m : RingHom.ker p), p z • m = z • m := by
  obtain ⟨t,ht⟩ := hp.hasRightInverse
  let _ : SMul S (RingHom.ker p) := ⟨fun a m => t a • m⟩
  have hs (z : D) (m : RingHom.ker p) : p z • m = z • m := by
    apply Subtype.ext
    change t (p z) * m.val = z * m.val
    rw [← sub_eq_zero,← sub_mul]
    exact sq_prod hq (by rw [map_sub,ht _,sub_self]) m.property
  exact ⟨Function.Surjective.moduleLeft p hp hs,hs⟩

lemma square_spec (p : D →+* S) (hp : Function.Surjective p) (hq : RingHom.ker p ^ 2 = ⊥) :
    Function.Surjective (sm p) :=
  let ⟨r,_,_,h⟩ := sq_inverse p hp hq
  fun t => ⟨r t,h t⟩

def TangentSurj (d : k →+* S) : Prop :=
  ∀ {M N : Type u} [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
    (e : M →ₗ[S] N), Function.Surjective e → Function.Surjective (move s x d e)

end

section
variable {k R S D A W M N : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing D]
  [CommRing A] [CommRing W] [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
  {Y : Scheme.{u}} (s : Y ⟶ sp k) (x : sp S ⟶ Y)
variable [Algebra R S] (p : D →+* S) (i : R →+* D)
  [Module S (RingHom.ker p)] [Module R (RingHom.ker p)] [IsScalarTower R S (RingHom.ker p)]
  (ew : p.comp i = algebraMap R S)
  (hs : Function.Surjective (algebraMap R S)) (hq : RingHom.ker p ^ 2 = ⊥)
  (hm : ∀ (z : D) (m : RingHom.ker p), p z • m = z • m)

include ew hs hm in
def old : Submodule S (RingHom.ker p) where
  carrier := {m | m.val ∈ Set.range i}
  zero_mem' := ⟨0,map_zero i⟩
  add_mem' := by
    rintro m n ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b,by rw [map_add,ha,hb];rfl⟩
  smul_mem' := by
    rintro z m ⟨a,ha⟩
    obtain ⟨r,rfl⟩ := hs z
    refine ⟨r*a,?_⟩
    rw [map_mul,ha,← ew,RingHom.comp_apply,hm]
    rfl

noncomputable def plus (ew : p.comp i = algebraMap R S)
    (hq : RingHom.ker p ^ 2 = ⊥) (hm : ∀ (z : D) (m : RingHom.ker p), p z • m = z • m) :
    TrivSqZeroExt R (RingHom.ker p) →+* D where
  toFun t := i t.fst + t.snd.val
  map_zero' := by simp
  map_one' := by simp
  map_add' t u := by simp;abel
  map_mul' t u := by
    have h (r : R) (m : RingHom.ker p) : (r • m : RingHom.ker p).val = i r * m.val := by
      rw [← algebraMap_smul S r m,← ew,RingHom.comp_apply,hm]
      rfl
    change i (t.fst*u.fst) + (t.fst • u.snd + u.fst • t.snd : RingHom.ker p).val =
      (i t.fst + t.snd.val) * (i u.fst + u.snd.val)
    rw [Submodule.coe_add,h,h,map_mul,add_mul,mul_add,mul_add,
      sq_prod hq t.snd.property u.snd.property]
    ring

end

section
variable {k R S D A W M N : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing D]
  [CommRing A] [CommRing W] [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
  {Y : Scheme.{u}} (s : Y ⟶ sp k) (x : sp S ⟶ Y)
variable [Algebra R S] (p : D →+* S) (i : R →+* D)
  [Module S (RingHom.ker p)] [Module R (RingHom.ker p)] [IsScalarTower R S (RingHom.ker p)]
  (ew : p.comp i = algebraMap R S)
  (hs : Function.Surjective (algebraMap R S)) (hq : RingHom.ker p ^ 2 = ⊥)
  (hm : ∀ (z : D) (m : RingHom.ker p), p z • m = z • m)

include ew hs hq hm in
lemma plus_surj : Function.Surjective (plus p i ew hq hm) := by
  intro z
  obtain ⟨r,hr⟩ := hs (p z)
  have h : p (z-i r) = 0 := by
    rw [map_sub,← RingHom.comp_apply,ew,hr,sub_self]
  exact ⟨(r,⟨z-i r,h⟩),show i r + (z-i r) = z from add_sub_cancel _ _⟩

include ew hq hm in
lemma plus_red (t : TrivSqZeroExt R (RingHom.ker p)) :
    p (plus p i ew hq hm t) = algebraMap R S t.fst := by
  change p (i t.fst + t.snd.val) = _
  rw [map_add,show p t.snd.val = 0 from t.snd.property,add_zero,← RingHom.comp_apply,ew]

end

section
variable {k R S D A W M N : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing D]
  [CommRing A] [CommRing W] [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
  {Y : Scheme.{u}} (s : Y ⟶ sp k) (x : sp S ⟶ Y)
variable [Algebra R S] (p : D →+* S) (i : R →+* D)
  [Module S (RingHom.ker p)] [Module R (RingHom.ker p)] [IsScalarTower R S (RingHom.ker p)]
  (ew : p.comp i = algebraMap R S)
  (hs : Function.Surjective (algebraMap R S)) (hq : RingHom.ker p ^ 2 = ⊥)
  (hm : ∀ (z : D) (m : RingHom.ker p), p z • m = z • m)

include ew hs hq hm in
lemma difference :
    let e := (old p i ew hs hm).mkQ
    ∃ δ : D →+* TrivSqZeroExt S ((RingHom.ker p) ⧸ old p i ew hs hm),
      δ.comp (plus p i ew hq hm) = (change e).comp (extend R S (RingHom.ker p)) := by
  intro e
  let f := plus p i ew hq hm
  let a := (change e).comp (extend R S (RingHom.ker p))
  have h : RingHom.ker f ≤ RingHom.ker a := by
    intro t ht
    have h₁ : i t.fst + t.snd.val = 0 := ht
    have h₂ := plus_red p i ew hq hm t
    rw [show plus p i ew hq hm t = 0 from ht,map_zero] at h₂
    show a t = 0
    refine TrivSqZeroExt.ext h₂.symm ?_
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    exact ⟨-t.fst,by rw [map_neg];exact (neg_eq_of_add_eq_zero_right h₁)⟩
  have hf : Function.Surjective f := plus_surj p i ew hs hq hm
  exact ⟨f.liftOfSurjective hf ⟨a,h⟩,f.liftOfSurjective_comp hf ⟨a,h⟩⟩

include ew hq hm in
lemma plus_inj (hi : Function.Injective i) :
    Function.Injective ((extend R S (RingHom.ker p)).prod (plus p i ew hq hm)) := by
  intro t u h
  have h₁ : t.snd = u.snd := congrArg (fun z => (Prod.fst z).snd) h
  have h₂ : i t.fst + t.snd.val = i u.fst + u.snd.val := congrArg Prod.snd h
  rw [h₁] at h₂
  exact TrivSqZeroExt.ext (hi (add_right_cancel h₂)) h₁

end

section
variable {k R S D A W M N : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing D]
  [CommRing A] [CommRing W] [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
  {Y : Scheme.{u}} (s : Y ⟶ sp k) (x : sp S ⟶ Y)
variable [Algebra R S] (p : D →+* S) (i : R →+* D)
  [Module S (RingHom.ker p)] [Module R (RingHom.ker p)] [IsScalarTower R S (RingHom.ker p)]
  (ew : p.comp i = algebraMap R S)
  (hs : Function.Surjective (algebraMap R S)) (hq : RingHom.ker p ^ 2 = ⊥)
  (hm : ∀ (z : D) (m : RingHom.ker p), p z • m = z • m)

include ew hs hq hm in
lemma plus_pb
    (δ : D →+* TrivSqZeroExt S ((RingHom.ker p) ⧸ old p i ew hs hm))
    (hd : δ.comp (plus p i ew hq hm) =
      (change (old p i ew hs hm).mkQ).comp (extend R S (RingHom.ker p))) :
    ∀ t z, change (old p i ew hs hm).mkQ t = δ z →
      ∃ y, extend R S (RingHom.ker p) y = t ∧ plus p i ew hq hm y = z := by
  intro t z h
  obtain ⟨u,rfl⟩ := plus_surj p i ew hs hq hm z
  rw [← RingHom.comp_apply,hd] at h
  have h₁ : t.fst = algebraMap R S u.fst := congrArg fst h
  have h₂ : (old p i ew hs hm).mkQ t.snd = (old p i ew hs hm).mkQ u.snd :=
    congrArg snd h
  have hh : u.snd - t.snd ∈ old p i ew hs hm := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (old p i ew hs hm).mkQ (u.snd-t.snd) = 0
    rw [map_sub,h₂,sub_self]
  obtain ⟨a,ha⟩ := hh
  change i a = u.snd.val - t.snd.val at ha
  have hb : algebraMap R S a = 0 := by
    rw [← ew,RingHom.comp_apply,ha,map_sub,show p u.snd.val = 0 from u.snd.property,
      show p t.snd.val = 0 from t.snd.property,sub_self]
  refine ⟨(u.fst+a,t.snd),TrivSqZeroExt.ext ?_ rfl,?_⟩
  · change algebraMap R S (u.fst+a) = _
    rw [map_add,hb,add_zero,h₁]
  change i (u.fst+a) + t.snd.val = i u.fst + u.snd.val
  rw [map_add,ha,add_assoc,sub_add_cancel]

end

section
variable {k R S D A W M N : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing D]
  [CommRing A] [CommRing W] [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
  {Y : Scheme.{u}} (s : Y ⟶ sp k) (x : sp S ⟶ Y)

lemma extend_surj [Algebra R S] [Module R M] [IsScalarTower R S M]
    (hs : Function.Surjective (algebraMap R S)) : Function.Surjective (extend R S M) := by
  intro t
  obtain ⟨z,hz⟩ := hs t.fst
  exact ⟨(z,t.snd),TrivSqZeroExt.ext hz rfl⟩

lemma extend_sq [Algebra R S] [Module R M] [IsScalarTower R S M]
    (hr : RingHom.ker (algebraMap R S) ^ 2 = ⊥) : RingHom.ker (extend R S M) ^ 2 = ⊥ := by
  rw [pow_two,eq_bot_iff,Ideal.mul_le]
  intro t ht u hu
  change extend R S M t = 0 at ht
  change extend R S M u = 0 at hu
  change t*u = 0
  apply TrivSqZeroExt.ext
  · exact sq_prod hr (congrArg fst ht) (congrArg fst hu)
  have h₁ : t.snd = 0 := congrArg snd ht
  have h₂ : u.snd = 0 := congrArg snd hu
  rw [snd_mul,h₁,h₂,smul_zero,smul_zero,add_zero];rfl

lemma extend_onto [Algebra R S] [Module R M] [IsScalarTower R S M]
    (hs : Function.Surjective (algebraMap R S)) (hr : RingHom.ker (algebraMap R S) ^ 2 = ⊥) :
    Function.Surjective (sm (extend R S M)) :=
  square_spec _ (extend_surj hs) (extend_sq hr)

end

section
variable {k R S D A W M N : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing D]
  [CommRing A] [CommRing W] [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
  {Y : Scheme.{u}} (s : Y ⟶ sp k) (x : sp S ⟶ Y)
variable [Algebra R S] (p : D →+* S) (i : R →+* D)
  [Module S (RingHom.ker p)] [Module R (RingHom.ker p)] [IsScalarTower R S (RingHom.ker p)]
  (ew : p.comp i = algebraMap R S)
  (hs : Function.Surjective (algebraMap R S)) (hq : RingHom.ker p ^ 2 = ⊥)
  (hm : ∀ (z : D) (m : RingHom.ker p), p z • m = z • m)

include ew hs hq hm in
lemma backtrack (hi : Function.Injective i)
    (hr : RingHom.ker (algebraMap R S) ^ 2 = ⊥)
    (b : k →+* R) (ht : TangentSurj s x ((algebraMap R S).comp b))
    (v : sp D ⟶ Y) (hv : sm p ≫ v = x) (hb : v ≫ s = sm (i.comp b)) :
    ∃ r : sp R ⟶ Y, sm (algebraMap R S) ≫ r = x ∧ r ≫ s = sm b := by
  let H := old p i ew hs hm
  let N := (RingHom.ker p) ⧸ H
  let e := H.mkQ
  let f := plus p i ew hq hm
  let a := extend R S (RingHom.ker p)
  obtain ⟨δ,hδ⟩ := difference p i ew hs hq hm
  have h₁ : (pr S N).comp δ = p := by
    apply RingHom.ext
    intro z
    obtain ⟨y,rfl⟩ := plus_surj p i ew hs hq hm z
    rw [RingHom.comp_apply,show δ (plus p i ew hq hm y) = _ from DFunLike.congr_fun hδ y,plus_red p i ew hq hm]
    rfl
  have hf : f.comp (inlHom R (RingHom.ker p)) = i := by
    apply RingHom.ext
    intro r
    change i r + 0 = i r
    exact add_zero _
  have h₂ : δ.comp i = (inlHom S N).comp (algebraMap R S) := by
    refine (congrArg δ.comp hf.symm).trans ?_
    rw [← RingHom.comp_assoc,show δ.comp f = (change e).comp a from hδ,
      RingHom.comp_assoc,show a.comp (inlHom R (RingHom.ker p)) =
        (inlHom S (RingHom.ker p)).comp (algebraMap R S) from rfl,
      ← RingHom.comp_assoc,base_change]
  let t : Tangent s x ((algebraMap R S).comp b) N :=
    ⟨sm δ ≫ v,by rw [← Category.assoc,sm_comp,h₁,hv],
      by rw [Category.assoc,hb,sm_comp,← RingHom.comp_assoc,h₂,RingHom.comp_assoc]⟩
  obtain ⟨w,hw⟩ := ht e H.mkQ_surjective t
  have hw' : sm (change e) ≫ w.val = sm δ ≫ v := congrArg Subtype.val hw
  have hδs : Function.Surjective (sm δ) := by
    intro y
    have hp : Function.Surjective p := by
      intro z
      obtain ⟨r,hr⟩ := hs z
      exact ⟨i r,by rw [← RingHom.comp_apply,ew,hr]⟩
    obtain ⟨u,rfl⟩ := square_spec p hp hq y
    exact ⟨sm (pr S N) u,by rw [← Scheme.Hom.comp_apply,sm_comp,h₁]⟩
  have ha : Function.Surjective (sm a) := extend_onto hs hr
  have hj := plus_inj p i ew hq hm hi
  obtain ⟨l,hl,hl'⟩ := paste a f (change e) δ hδ.symm hj (plus_pb p i ew hs hq hm δ hδ)
    (extend_surj hs) (extend_sq hr) hδs (r := w.val) (t := v) hw'
  refine ⟨sm (pr R (RingHom.ker p)) ≫ l,?_,?_⟩
  · rw [← Category.assoc,sm_comp,show (algebraMap R S).comp (pr R (RingHom.ker p)) =
      (pr S (RingHom.ker p)).comp a from rfl,← sm_comp,Category.assoc,hl,w.property.1]
  have he : l ≫ s = sm ((inlHom R (RingHom.ker p)).comp b) := by
    apply duo_cancel a f hj ha
    · rw [← Category.assoc,hl,w.property.2,sm_comp];rfl
    rw [← Category.assoc,hl',hb,sm_comp,← RingHom.comp_assoc,hf]
  rw [Category.assoc,he,sm_comp];rfl

end

section
variable {k R S D A W M N : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing D]
  [CommRing A] [CommRing W] [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
  {Y : Scheme.{u}} (s : Y ⟶ sp k) (x : sp S ⟶ Y)

lemma lower (π : R →+* S) (hπ : Function.Surjective π) (hr : RingHom.ker π ^ 2 = ⊥)
    (b : k →+* R) (ht : TangentSurj s x (π.comp b))
    (p : D →+* S) (hq : RingHom.ker p ^ 2 = ⊥)
    (i : R →+* D) (hi : Function.Injective i) (ew : p.comp i = π)
    (v : sp D ⟶ Y) (hv : sm p ≫ v = x) (hb : v ≫ s = sm (i.comp b)) :
    ∃ r : sp R ⟶ Y, sm π ≫ r = x ∧ r ≫ s = sm b := by
  let _ := π.toAlgebra
  have hp : Function.Surjective p := by
    intro z
    obtain ⟨r,hr⟩ := hπ z
    exact ⟨i r,by rw [← RingHom.comp_apply,ew,hr]⟩
  obtain ⟨m,hm⟩ := kernel_module p hp hq
  let _ := Module.compHom (RingHom.ker p) (algebraMap R S)
  let _ : IsScalarTower R S (RingHom.ker p) := IsScalarTower.of_compHom R S (RingHom.ker p)
  exact backtrack s x p i ew hπ hq hm hi hr b ht v hv hb

end

section
variable {k R S D A W M N : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing D]
  [CommRing A] [CommRing W] [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
  {Y : Scheme.{u}} (s : Y ⟶ sp k) (x : sp S ⟶ Y)

theorem descend (π : R →+* S) (hπ : Function.Surjective π) (hr : RingHom.ker π ^ 2 = ⊥)
    (b : k →+* R) (hx : x ≫ s = sm (π.comp b)) (ht : TangentSurj s x (π.comp b))
    (j : R →+* W) (hj : Function.Injective j) (a : S →+* A)
    (q : W →+* A) (hs : Function.Surjective q) (hq : RingHom.ker q ^ 2 = ⊥)
    (ew : a.comp π = q.comp j)
    (w : sp W ⟶ Y) (hw : sm q ≫ w = sm a ≫ x) (hb : w ≫ s = sm (j.comp b)) :
    ∃ r : sp R ⟶ Y, sm π ≫ r = x ∧ r ≫ s = sm b := by
  let D := (a.comp (RingHom.fst S W)).eqLocus (q.comp (RingHom.snd S W))
  let p : D →+* S := (RingHom.fst S W).comp D.subtype
  let t : D →+* W := (RingHom.snd S W).comp D.subtype
  let i : R →+* D := (π.prod j).codRestrict D (fun r => DFunLike.congr_fun ew r)
  have he : a.comp p = q.comp t := RingHom.ext fun z => z.property
  have hi : Function.Injective (p.prod t) := fun _ _ h => Subtype.ext h
  have hp : Function.Surjective p := by
    intro z
    obtain ⟨r,hr⟩ := hπ z
    exact ⟨i r,hr⟩
  have hn : RingHom.ker p ^ 2 = ⊥ := by
    rw [pow_two,eq_bot_iff,Ideal.mul_le]
    intro r h₁ l h₂
    change p r = 0 at h₁
    change p l = 0 at h₂
    have ha (z : D) (hz : p z = 0) : q (t z) = 0 := by
      rw [← RingHom.comp_apply,← he,RingHom.comp_apply,hz,map_zero]
    show r*l = 0
    apply hi
    rw [map_zero,map_mul]
    exact Prod.ext (show p r * p l = 0 by rw [h₁,zero_mul]) (sq_prod hq (ha _ h₁) (ha _ h₂))
  obtain ⟨v,hv,hv'⟩ := paste p t a q he hi (fun u z hz => ⟨⟨(u,z),hz⟩,rfl,rfl⟩)
    hp hn (square_spec q hs hq) (r := x) (t := w) hw.symm
  have inj : Function.Injective i := by
    intro r l h
    exact hj (congrArg t h)
  apply lower s x π hπ hr b ht p hn i inj rfl v hv
  apply duo_cancel p t hi (square_spec p hp hn)
  · rw [← Category.assoc,hv,hx,sm_comp];rfl
  rw [← Category.assoc,hv',hb,sm_comp];rfl

end

end SquareLift

/-!
# Formal smoothness over an affine base is local on the source

Credit: @PythonProgrammer77, Codex (GPT-6), for MO 134596.

Use the lifting definition from the problem. The base can be the
spectrum of any commutative ring. Cover the test scheme by finitely
many affine opens whose reductions land in affine target charts.
The product of the target coordinate rings gives a formally smooth
chart with the unique lifting property over the target, proved here
using gluing of scheme morphisms. On the product of the test rings
we can therefore solve the problem and lift all tangents.
TangentChoices.lift_tangent and SquareLift.descend finish the proof.

In particular the remaining question for MO 134596 is purely affine,
the contraction of squares in SmoothCharts.SquareContraction.
-/

namespace LocalCharts
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AffineFork TangentChoices
open OMA.S_mo_134596
universe u

section
variable {k R S A B : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing A] [CommRing B]
variable {U V W X Y : Scheme.{u}} {ι : Type u}

def Charted (j : V ⟶ Y) : Prop :=
  ∀ z : V, ∃ (U : Scheme.{u}) (a : U ⟶ V), IsOpenImmersion a ∧ z ∈ Set.range ⇑a ∧
    IsOpenImmersion (a ≫ j)

lemma chart_unique {j : V ⟶ Y} (hj : Charted j) {r t : X ⟶ V}
    (h : r ≫ j = t ≫ j) (he : ∀ x, r x = t x) : r = t := by
  apply Scheme.hom_ext_of_forall
  intro x
  obtain ⟨U,a,ha,hx,haj⟩ := hj (r x)
  let L := r ⁻¹ᵁ a.opensRange
  refine ⟨L,hx,?_⟩
  have hs : Set.range ⇑(L.ι ≫ r) ⊆ Set.range ⇑a := by
    rintro _ ⟨y,rfl⟩
    exact y.property
  have ht : Set.range ⇑(L.ι ≫ t) ⊆ Set.range ⇑a := by
    rintro _ ⟨y,rfl⟩
    rw [Scheme.Hom.comp_apply,← he]
    exact y.property
  have hw : IsOpenImmersion.lift a _ hs = IsOpenImmersion.lift a _ ht := by
    rw [← cancel_mono (a ≫ j),IsOpenImmersion.lift_fac_assoc,IsOpenImmersion.lift_fac_assoc,
      Category.assoc,Category.assoc,h]
  exact (IsOpenImmersion.lift_fac a _ hs).symm.trans
    ((congrArg (fun f => f ≫ a) hw).trans (IsOpenImmersion.lift_fac a _ ht))

end

section
variable {k R S A B : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing A] [CommRing B]
variable {U V W X Y : Scheme.{u}} {ι : Type u}

lemma realize {j : V ⟶ Y} (hj : Charted j) (r : X → V) (hr : Continuous r)
    (v : X ⟶ Y) (he : ∀ x, j (r x) = v x) :
    ∃ t : X ⟶ V, (∀ x, t x = r x) ∧ t ≫ j = v := by
  choose U a ha hx haj using fun x => hj (r x)
  let L (x : X) : X.Opens :=
    ⟨r ⁻¹' Set.range ⇑(a x),hr.isOpen_preimage _ (IsOpenImmersion.isOpen_range _)⟩
  let C : X.OpenCover :=
    { I₀ := X, X := fun x => (L x).toScheme, f := fun x => (L x).ι
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        exact ⟨fun x => ⟨x,⟨x,hx x⟩,rfl⟩,fun _ => inferInstance⟩ }
  have hp (x : X) (y : C.X x) : ∃ z, a x z = r (C.f x y) := y.property
  have hs (x : X) : Set.range ⇑(C.f x ≫ v) ⊆ Set.range ⇑(a x ≫ j) := by
    rintro _ ⟨y,rfl⟩
    obtain ⟨z,hz⟩ := hp x y
    exact ⟨z,by rw [Scheme.Hom.comp_apply,hz,he];rfl⟩
  let b (x : X) := IsOpenImmersion.lift (a x ≫ j) _ (hs x)
  let w (x : X) := b x ≫ a x
  have hw (x : X) : w x ≫ j = C.f x ≫ v := by
    exact (Category.assoc _ _ _).trans (IsOpenImmersion.lift_fac _ _ (hs x))
  have hw' (x : X) (y : C.X x) : w x y = r (C.f x y) := by
    obtain ⟨z,hz⟩ := hp x y
    have e : b x y = z := by
      apply (a x ≫ j).injective
      rw [← Scheme.Hom.comp_apply,show b x ≫ a x ≫ j = _ from
        IsOpenImmersion.lift_fac _ _ (hs x),Scheme.Hom.comp_apply,Scheme.Hom.comp_apply,hz,he]
    exact (congrArg (a x) e).trans hz
  have hc (i l : C.I₀) :
      pullback.fst (C.f i) (C.f l) ≫ w i = pullback.snd (C.f i) (C.f l) ≫ w l := by
    apply chart_unique hj
    · rw [Category.assoc,hw,Category.assoc,hw,← Category.assoc,pullback.condition,Category.assoc]
    intro z
    rw [Scheme.Hom.comp_apply,hw',Scheme.Hom.comp_apply,hw',← Scheme.Hom.comp_apply,
      pullback.condition,Scheme.Hom.comp_apply]
  refine ⟨C.glueMorphisms w hc,?_,?_⟩
  · intro y
    obtain ⟨i,z,rfl⟩ := C.exists_eq y
    rw [← Scheme.Hom.comp_apply,C.ι_glueMorphisms,hw']
  apply C.hom_ext
  intro i
  rw [← Category.assoc,C.ι_glueMorphisms,hw]

end

section
variable {k R S A B : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing A] [CommRing B]
variable {U V W X Y : Scheme.{u}} {ι : Type u}

theorem unique {j : V ⟶ Y} (hj : Charted j) : UniqueLift j := by
  intro R S _ _ π hs hq u v hw
  obtain ⟨p,hp,h₁,h₂⟩ := sq_inverse π hs hq
  have he (x : sp R) : j (u (p x)) = v x := by
    rw [← Scheme.Hom.comp_apply,hw,Scheme.Hom.comp_apply,h₂]
  obtain ⟨t,ht,hv⟩ := realize hj (u ∘ p) (u.continuous.comp hp) v he
  refine ⟨t,⟨chart_unique hj ?_ ?_,hv⟩,?_⟩
  · rw [Category.assoc,hv,hw]
  · intro x
    rw [Scheme.Hom.comp_apply,ht,Function.comp_apply,h₁]
  rintro w ⟨h,h'⟩
  apply chart_unique hj (h'.trans hv.symm)
  intro z
  rw [ht,Function.comp_apply,← h,Scheme.Hom.comp_apply,h₂]

end

section
variable {k R S A B : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing A] [CommRing B]
variable {U V W X Y : Scheme.{u}} {ι : Type u}

variable (C : ι → CommRingCat.{u}) [Finite ι]

noncomputable def assemble (f : ∀ i, Spec (C i) ⟶ Y) : sp (∀ i, C i) ⟶ Y :=
  inv (sigmaSpec C) ≫ Sigma.desc f

lemma assemble_apply (f : ∀ i, Spec (C i) ⟶ Y) (i : ι) :
    sm (Pi.evalRingHom (fun i => C i) i) ≫ assemble C f = f i := by
  unfold assemble sm
  rw [← ι_sigmaSpec,Category.assoc,IsIso.hom_inv_id_assoc,Sigma.ι_desc]

lemma pi_ext (f g : sp (∀ i, C i) ⟶ Y)
    (h : ∀ i, sm (Pi.evalRingHom (fun i => C i) i) ≫ f =
      sm (Pi.evalRingHom (fun i => C i) i) ≫ g) : f = g := by
  rw [← cancel_epi (sigmaSpec C)]
  apply Sigma.hom_ext
  intro i
  rw [← Category.assoc,ι_sigmaSpec,← Category.assoc,ι_sigmaSpec]
  exact h i

lemma charted_family (f : ∀ i, Spec (C i) ⟶ Y) (hf : ∀ i, IsOpenImmersion (f i)) :
    Charted (assemble C f) := by
  intro z
  obtain ⟨i,y,h⟩ := PrimeSpectrum.exists_comap_evalRingHom_eq
    (R := fun i => C i) z
  refine ⟨_,sm (Pi.evalRingHom (fun i => C i) i),inferInstance,⟨y,h⟩,?_⟩
  rw [assemble_apply]
  exact hf i

end

section
variable {k R S A B : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing A] [CommRing B]
variable {U V W X Y : Scheme.{u}} {ι : Type u}

lemma family_smooth [Finite ι] (C : ι → CommRingCat.{u}) (f : ∀ i, Spec (C i) ⟶ Y)
    (s : Y ⟶ sp k) (h : ∀ i, FormallySmooth (f i ≫ s)) :
    FormallySmooth (assemble C f ≫ s) := by
  let _ (i : ι) : Algebra k (C i) := (Spec.preimage (f i ≫ s)).hom.toAlgebra
  have hf : ∀ i, Algebra.FormallySmooth k (C i) := by
    intro i
    apply SmoothCharts.to_ring
    exact (show Spec.map (CommRingCat.ofHom (algebraMap k (C i))) = f i ≫ s from
      Spec.map_preimage _).symm ▸ h i
  have hp : Algebra.FormallySmooth k (∀ i, C i) :=
    (Algebra.FormallySmooth.pi_iff (fun i => C i)).mpr hf
  have he : assemble C f ≫ s = sm (algebraMap k (∀ i, C i)) := by
    apply pi_ext C
    intro i
    rw [← Category.assoc,assemble_apply,sm_comp]
    exact (Spec.map_preimage (f i ≫ s)).symm
  rw [he]
  exact SmoothCharts.to_scheme hp

end

section
variable {k R S A B : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing A] [CommRing B]
variable {U V W X Y : Scheme.{u}} {ι : Type u}

open TensorProduct

variable [Algebra R S] [Algebra R B]

noncomputable abbrev q (R S B : Type u) [CommRing R] [CommRing S] [CommRing B]
    [Algebra R S] [Algebra R B] : B →+* S ⊗[R] B :=
  (Algebra.TensorProduct.includeRight (R := R)).toRingHom

lemma q_comp : (q R S B).comp (algebraMap R B) =
    (algebraMap S (S ⊗[R] B)).comp (algebraMap R S) := by
  apply RingHom.ext
  intro r
  change (1 : S) ⊗ₜ[R] algebraMap R B r = algebraMap R S r ⊗ₜ[R] (1 : B)
  rw [Algebra.algebraMap_eq_smul_one,← smul_tmul,Algebra.smul_def,mul_one]

lemma q_square (h : Function.Surjective (algebraMap R S))
    (hπ : RingHom.ker (algebraMap R S) ^ 2 = ⊥) : RingHom.ker (q R S B) ^ 2 = ⊥ := by
  let I := (RingHom.ker (algebraMap R S)).map (algebraMap R B)
  let v := Ideal.Quotient.mkₐ R I
  have hv : RingHom.ker (algebraMap R S) ≤ RingHom.ker (algebraMap R (B ⧸ I)) := by
    intro r hr
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.mem_map_of_mem _ hr
  let f : S →ₐ[R] B ⧸ I :=
    { __ := (algebraMap R S).liftOfSurjective h ⟨_,hv⟩
      commutes' := fun r => RingHom.liftOfSurjective_comp_apply _ h ⟨_,hv⟩ r }
  let l := Algebra.TensorProduct.lift f v (fun _ _ => mul_comm _ _)
  have le : RingHom.ker (q R S B) ≤ I := by
    intro b hb
    have he : l (1 ⊗ₜ[R] b) = 0 := (congrArg l (show q R S B b = 0 from hb)).trans (map_zero l)
    change f 1 * v b = 0 at he
    rw [map_one,one_mul] at he
    exact Ideal.Quotient.eq_zero_iff_mem.mp he
  have hh : I ^ 2 = ⊥ := by
    unfold I
    rw [← Ideal.map_pow,hπ,Ideal.map_bot]
  exact eq_bot_iff.mpr ((Ideal.pow_right_mono le 2).trans hh.le)

end

section
variable {k R S A B : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing A] [CommRing B]
variable {U V W X Y : Scheme.{u}} {ι : Type u}

variable (C L : ι → CommRingCat.{u}) (p : ∀ i, C i →+* L i)

noncomputable def family : (∀ i, C i) →+* (∀ i, L i) :=
  RingHom.pi fun i => (p i).comp (Pi.evalRingHom _ i)

lemma family_surj (hs : ∀ i, Function.Surjective (p i)) :
    Function.Surjective (family C L p) := by
  intro u
  choose v hv using fun i => hs i (u i)
  exact ⟨v,funext hv⟩

lemma family_sq (hq : ∀ i, RingHom.ker (p i) ^ 2 = ⊥) :
    RingHom.ker (family C L p) ^ 2 = ⊥ := by
  rw [pow_two,eq_bot_iff,Ideal.mul_le]
  intro r hr t ht
  change family C L p r = 0 at hr
  change family C L p t = 0 at ht
  show r * t = 0
  exact funext fun i => SquareLift.sq_prod (hq i) (congrFun hr i) (congrFun ht i)

lemma family_square (i : ι) :
    sm (Pi.evalRingHom (fun i => L i) i) ≫ sm (family C L p) =
      sm (p i) ≫ sm (Pi.evalRingHom (fun i => C i) i) := by
  rw [sm_comp,sm_comp]
  rfl

end

section
variable {k R S A B : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing A] [CommRing B]
variable {U V W X Y : Scheme.{u}} {ι : Type u}

variable {W : Type u} [CommRing W] [Algebra S A]

lemma solve [Module.FaithfullyFlat S A] (π : R →+* S)
    (hπ : Function.Surjective π) (hr : RingHom.ker π ^ 2 = ⊥)
    (s : Y ⟶ sp k) (b : k →+* R) (x : sp S ⟶ Y) (hx : x ≫ s = sm (π.comp b))
    (j : R →+* W) (hj : Function.Injective j)
    (p : W →+* A) (hs : Function.Surjective p) (hq : RingHom.ker p ^ 2 = ⊥)
    (ew : (algebraMap S A).comp π = p.comp j)
    (v : sp B ⟶ Y) (hv : Charted v) (hf : FormallySmooth (v ≫ s))
    (u : sp A ⟶ sp B) (hu : u ≫ v = sm (algebraMap S A) ≫ x) :
    ∃ r : sp R ⟶ Y, sm π ≫ r = x ∧ r ≫ s = sm b := by
  have ht : SquareLift.TangentSurj s x (π.comp b) := by
    intro M N _ _ _ _ e he
    exact lift_tangent s x _ v u hu hx (unique hv) hf e he
  have : HasLiftingProperty (sm p) (v ≫ s) := hf _ _ (CommRingCat.ofHom p) hs hq
  have sq : CommSq u (sm p) (v ≫ s) (sm (j.comp b)) :=
    ⟨by rw [← Category.assoc,hu,Category.assoc,hx,sm_comp,sm_comp,← RingHom.comp_assoc,ew,
      RingHom.comp_assoc]⟩
  apply SquareLift.descend s x π hπ hr b hx ht j hj _ p hs hq ew (sq.lift ≫ v)
  · rw [← Category.assoc,sq.fac_left,hu]
  rw [Category.assoc,sq.fac_right]

end

section
variable {k R S A B : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing A] [CommRing B]
variable {U V W X Y : Scheme.{u}} {ι : Type u}

lemma solve_family [Finite ι] (π : R →+* S)
    (hπ : Function.Surjective π) (hr : RingHom.ker π ^ 2 = ⊥)
    (s : Y ⟶ sp k) (b : k →+* R) (x : sp S ⟶ Y) (hx : x ≫ s = sm (π.comp b))
    (C L T : ι → CommRingCat.{u}) [∀ i, Algebra R (C i)] [∀ i, Algebra S (L i)]
    [∀ i, Module.Flat R (C i)] [∀ i, Module.Flat S (L i)]
    (hc : ∀ x : sp R, ∃ i, ∃ y : Spec (C i), sm (algebraMap R (C i)) y = x)
    (p : ∀ i, C i →+* L i) (hs : ∀ i, Function.Surjective (p i))
    (hq : ∀ i, RingHom.ker (p i) ^ 2 = ⊥)
    (ew : ∀ i, (algebraMap S (L i)).comp π = (p i).comp (algebraMap R (C i)))
    (v : ∀ i, Spec (T i) ⟶ Y) (hv : ∀ i, IsOpenImmersion (v i))
    (hf : ∀ i, FormallySmooth (v i ≫ s))
    (u : ∀ i, Spec (L i) ⟶ Spec (T i))
    (hu : ∀ i, u i ≫ v i = sm (algebraMap S (L i)) ≫ x) :
    ∃ r : sp R ⟶ Y, sm π ≫ r = x ∧ r ≫ s = sm b := by
  have hfi : Module.FaithfullyFlat R (∀ i, C i) := SmoothCharts.pi_ff (fun i => C i) hc
  have inj : Function.Injective (algebraMap R (∀ i, C i)) :=
    (RingHom.faithfullyFlat_algebraMap_iff.mpr hfi).injective
  have hff : Module.FaithfullyFlat S (∀ i, L i) := by
    apply SmoothCharts.pi_ff (fun i => L i)
    intro z
    obtain ⟨i,y,hy⟩ := hc (sm π z)
    obtain ⟨t,rfl⟩ := SquareLift.square_spec (p i) (hs i) (hq i) y
    obtain ⟨r,_,h₁,_⟩ := sq_inverse π hπ hr
    refine ⟨i,t,?_⟩
    apply Function.LeftInverse.injective (show Function.LeftInverse r (sm π) from h₁)
    change sm π (sm (algebraMap S (L i)) t) = sm π z
    rw [← Scheme.Hom.comp_apply,sm_comp,ew,← sm_comp,Scheme.Hom.comp_apply,hy]
  let l (i : ι) := u i ≫ sm (Pi.evalRingHom (fun i => T i) i)
  have eh : (algebraMap S (∀ i, L i)).comp π =
      (family C L p).comp (algebraMap R (∀ i, C i)) := by
    apply RingHom.ext
    intro r
    exact funext fun i => DFunLike.congr_fun (ew i) r
  apply solve π hπ hr s b x hx _ inj (family C L p) (family_surj C L p hs)
    (family_sq C L p hq) eh (assemble T v) (charted_family T v hv)
    (family_smooth T v s hf) (assemble L l)
  apply pi_ext L
  intro i
  rw [← Category.assoc,assemble_apply,← Category.assoc _ (sm _) x,sm_comp]
  unfold l
  rw [Category.assoc,assemble_apply,hu]
  rfl

end

section
variable {k R S A B : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing A] [CommRing B]
variable {U V W X Y : Scheme.{u}} {ι : Type u}

open TensorProduct

lemma finite_charts [Finite ι] (π : R →+* S)
    (hπ : Function.Surjective π) (hr : RingHom.ker π ^ 2 = ⊥)
    (s : Y ⟶ sp k) (b : k →+* R) (x : sp S ⟶ Y) (hx : x ≫ s = sm (π.comp b))
    (C T : ι → CommRingCat.{u}) (j : ∀ i, Spec (C i) ⟶ sp R)
    (hj : ∀ i, IsOpenImmersion (j i))
    (hc : ∀ x : sp R, ∃ i, ∃ y : Spec (C i), j i y = x)
    (v : ∀ i, Spec (T i) ⟶ Y) (hv : ∀ i, IsOpenImmersion (v i))
    (hf : ∀ i, FormallySmooth (v i ≫ s))
    (hp : ∀ i, ∀ z : sp S, sm π z ∈ Set.range ⇑(j i) → x z ∈ Set.range ⇑(v i)) :
    ∃ r : sp R ⟶ Y, sm π ≫ r = x ∧ r ≫ s = sm b := by
  let _ := π.toAlgebra
  let _ (i : ι) : Algebra R (C i) := (Spec.preimage (j i)).hom.toAlgebra
  have hj' (i : ι) : sm (algebraMap R (C i)) = j i := Spec.map_preimage _
  have hflat (i : ι) : Module.Flat R (C i) :=
    RingHom.flat_algebraMap_iff.mp
      ((HasRingHomProperty.Spec_iff (P := @Flat) (φ := Spec.preimage (j i))).mp
        (by rw [Spec.map_preimage];infer_instance))
  let L (i : ι) := CommRingCat.of (S ⊗[R] C i)
  let p (i : ι) := q R S (C i)
  have ht (i : ι) : Module.Flat S (L i) := Module.Flat.baseChange _ _ _
  have hsub (i : ι) : Set.range ⇑(sm (algebraMap S (L i)) ≫ x) ⊆ Set.range ⇑(v i) := by
    rintro _ ⟨z,rfl⟩
    apply hp
    refine ⟨sm (p i) z,?_⟩
    change j i (sm (p i) z) = sm π (sm (algebraMap S (L i)) z)
    rw [← hj',← Scheme.Hom.comp_apply,← Scheme.Hom.comp_apply,sm_comp,sm_comp]
    exact congrArg (fun l => sm l z) (q_comp (R := R) (S := S) (B := C i))
  refine solve_family π hπ hr s b x hx C L T ?_ p
    (fun i => Algebra.TensorProduct.includeRight_surjective (C i) hπ)
    (fun i => q_square hπ hr) (fun i => q_comp.symm) v hv hf
    (fun i => IsOpenImmersion.lift _ _ (hsub i)) (fun i => IsOpenImmersion.lift_fac _ _ _)
  intro z
  obtain ⟨i,y,h⟩ := hc z
  exact ⟨i,y,by rw [hj',h]⟩

end

section
variable {k R S A B : Type u} [CommRing k] [CommRing R] [CommRing S] [CommRing A] [CommRing B]
variable {U V W X Y : Scheme.{u}} {ι : Type u}

theorem local_to_global (s : Y ⟶ sp k)
    (h : ∀ (B : CommRingCat.{u}) (j : Spec B ⟶ Y), IsOpenImmersion j → FormallySmooth (j ≫ s)) :
    FormallySmooth s := by
  intro R S π hπ hq
  change HasLiftingProperty (Spec.map π) s
  constructor
  intro x b sq
  let β : k →+* R := (Spec.preimage b).hom
  have hb : sm β = b := Spec.map_preimage _
  have hx : x ≫ s = sm (π.hom.comp β) := by rw [← sm_comp,hb];exact sq.w
  obtain ⟨p,hp,h₁,_⟩ := sq_inverse π.hom hπ hq
  choose C j hj hz T v hv ht using neighborhoods (x ∘ p) (x.continuous.comp hp)
  obtain ⟨I,hI⟩ := CompactSpace.elim_nhds_subcover (fun z => Set.range ⇑(j z))
    (fun z => (IsOpenImmersion.isOpen_range _).mem_nhds (hz z))
  have hc (z : sp R) : ∃ i : I, ∃ y : Spec (C i), j i y = z := by
    have hu : z ∈ ⋃ i ∈ I, Set.range ⇑(j i) := by rw [hI];trivial
    obtain ⟨i,hi,hy⟩ := Set.mem_iUnion₂.mp hu
    exact ⟨⟨i,hi⟩,hy⟩
  have hv' (i : I) (z : sp S) (w : sm π.hom z ∈ Set.range ⇑(j i)) :
      x z ∈ Set.range ⇑(v i) := by
    obtain ⟨y,hy⟩ := w
    have he := ht i y
    rwa [Function.comp_apply,hy,h₁] at he
  obtain ⟨l,hl,hl'⟩ := finite_charts π.hom hπ hq s β x hx (fun i : I => C i) (fun i => T i)
    (fun i => j i) (fun i => hj i) hc (fun i => v i) (fun i => hv i)
    (fun i => h _ _ (hv i)) hv'
  exact CommSq.HasLift.mk' { l := l, fac_left := hl, fac_right := hl'.trans hb }

theorem gluing : SmoothCharts.AffineGluing.{u} :=
  fun _ _ _ s h => local_to_global s h

theorem reduce_to_contraction : SmoothCharts.SquareContraction.{u} →
    type_of% @OMA.S_mo_134596.main.{u} :=
  fun h => SmoothCharts.reduction h gluing

end

end LocalCharts


/-!
# Reducing square contraction to countable rings

Credit: @PythonProgrammer77, Codex (GPT-6), for MO 134596.

Any counterexample has a countable subdiagram witnessing the failure,
even if the original rings live in an arbitrary universe.

Use a filter generated by closure under countable choices. Its
diagonal property permits us to choose witnesses for every equation
whose finitely many parameters have been selected. In particular
we can retain ideal square membership for all selected relations.

The equational criterion and preservation of proper ideals retain
faithful flatness. For formal smoothness, restrict a section of
the polynomial presentation modulo the square of its kernel.
Injectivity on these quotients is exactly what is needed to see that
the restricted section is still an algebra homomorphism.

Finally transfer the counterexample polynomial, its relation, and
the square in the larger presentation. Nonmembership downstairs
is preserved by functoriality. The main theorem is contract.
-/

namespace CountableTower
universe u v

section
variable {D X Y Z : Type u}

open Filter

def club (D : Type u) : Filter (Set D) where
  sets := {P | ∃ f : Set D → Set D, (∀ s, s.Countable → (f s).Countable) ∧
    ∀ z : ℕ → Set D, Monotone z → (∀ n, f (z n) ⊆ z (n+1)) → ⋃ n, z n ∈ P}
  univ_sets := ⟨id,fun _ h => h,fun _ _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨f,hf,h⟩ le
    exact ⟨f,hf,fun z hz h' => le (h z hz h')⟩
  inter_sets := by
    rintro _ _ ⟨f,hf,h⟩ ⟨g,hg,h'⟩
    refine ⟨fun s => f s ∪ g s,fun s hs => (hf s hs).union (hg s hs),?_⟩
    intro z hz hc
    exact ⟨h z hz (fun n => Set.Subset.trans Set.subset_union_left (hc n)),
      h' z hz (fun n => Set.Subset.trans Set.subset_union_right (hc n))⟩

theorem select {P : Set D → Prop} (h : ∀ᶠ U in club D, P U) :
    ∃ U : Set D, U.Countable ∧ P U := by
  obtain ⟨f,hf,h⟩ := h
  let z : ℕ → Set D := Nat.rec ∅ (fun _ s => s ∪ f s)
  have hm : Monotone z := monotone_nat_of_le_succ fun _ => Set.subset_union_left
  have hc : ∀ n, (z n).Countable := by
    intro n
    induction n with
    | zero => exact Set.countable_empty
    | succ n ih => exact ih.union (hf _ ih)
  exact ⟨_,Set.countable_iUnion hc,h z hm (fun _ => Set.subset_union_right)⟩

lemma include_set {T : Set D} (h : T.Countable) : ∀ᶠ U in club D, T ⊆ U :=
  ⟨fun _ => T,fun _ _ => h,fun _ _ hz => (hz 0).trans (Set.subset_iUnion _ _)⟩

end

section
variable {D X Y Z : Type u}
open Filter

lemma club_all {ι : Type v} [Countable ι] {P : ι → Set D → Prop}
    (h : ∀ i, ∀ᶠ U in club D, P i U) : ∀ᶠ U in club D, ∀ i, P i U := by
  have hv (i : ι) : ∃ f : Set D → Set D, (∀ s, s.Countable → (f s).Countable) ∧
      ∀ z : ℕ → Set D, Monotone z → (∀ n, f (z n) ⊆ z (n+1)) → P i (⋃ n, z n) := h i
  choose f hf hi using hv
  refine ⟨fun s => ⋃ i, f i s,fun s hs => Set.countable_iUnion fun i => hf i s hs,?_⟩
  intro z hz hc i
  exact hi i z hz fun n => (Set.subset_iUnion _ i).trans (hc n)

structure Scope (D X : Type u) where
  part : Set D → Set X
  mono : Monotone part
  small : ∀ U, U.Countable → (part U).Countable
  full : part Set.univ = Set.univ
  limit : ∀ z : ℕ → Set D, Monotone z → ∀ x ∈ part (⋃ n, z n), ∃ n, x ∈ part (z n)
  support : ∀ x, ∃ U, U.Countable ∧ x ∈ part U

def atom (i : X → D) (hi : Function.Injective i) : Scope D X where
  part U := i ⁻¹' U
  mono _ _ h := Set.preimage_mono h
  small _ h := h.preimage hi
  full := rfl
  limit z _ x h := by
    change ∃ n, i x ∈ z n
    exact Set.mem_iUnion.mp (show i x ∈ ⋃ n, z n from h)
  support x := ⟨{i x},Set.countable_singleton _,rfl⟩

lemma capture (a : Scope D X) (x : X) : ∀ᶠ U in club D, x ∈ a.part U := by
  obtain ⟨T,hT,hx⟩ := a.support x
  exact (include_set hT).mono fun _ h => a.mono h hx


lemma diagonal (a : Scope D X) {P : X → Set D → Prop}
    (h : ∀ x, ∀ᶠ U in club D, P x U) :
    ∀ᶠ U in club D, ∀ x ∈ a.part U, P x U := by
  have hv (x : X) : ∃ f : Set D → Set D, (∀ s, s.Countable → (f s).Countable) ∧
      ∀ z : ℕ → Set D, Monotone z → (∀ n, f (z n) ⊆ z (n+1)) → P x (⋃ n, z n) := h x
  choose f hf hi using hv
  refine ⟨fun s => ⋃ x ∈ a.part s, f x s,fun s hs =>
    (a.small s hs).biUnion fun x _ => hf x s hs,?_⟩
  intro z hz hc x hx
  obtain ⟨n,hn⟩ := a.limit z hz x hx
  have he : (⋃ m, z (n+m)) = ⋃ m, z m := by
    refine Set.Subset.antisymm (Set.iUnion_subset fun m => Set.subset_iUnion z (n+m)) ?_
    exact Set.iUnion_subset fun m =>
      (hz (Nat.le_add_left m n)).trans (Set.subset_iUnion (fun j => z (n+j)) m)
  rw [← he]
  apply hi x (fun m => z (n+m)) (fun _ _ h => hz (Nat.add_le_add_left h _))
  intro m y hy
  exact hc (n+m) (Set.mem_iUnion₂.mpr ⟨x,a.mono (hz (Nat.le_add_right n m)) hn,hy⟩)

end

section
variable {D X Y Z : Type u}
open Filter

def tuple (n : ℕ) (a : Scope D X) : Scope D (Fin n → X) where
  part U := {f | ∀ i, f i ∈ a.part U}
  mono _ _ h _ hf i := a.mono h (hf i)
  small U h := Set.countable_pi fun _ => a.small U h
  full := by simp [a.full]
  limit z hz f h := by
    choose m hm using fun i => a.limit z hz (f i) (h i)
    exact ⟨Finset.univ.sup m,fun i =>
      a.mono (hz (Finset.le_sup (f := m) (Finset.mem_univ i))) (hm i)⟩
  support f := by
    choose T ht hm using fun i => a.support (f i)
    exact ⟨⋃ i, T i, Set.countable_iUnion ht,fun i =>
      a.mono (Set.subset_iUnion _ i) (hm i)⟩

lemma closure_small {R : Type u} [CommRing R] {T : Set R} (ht : T.Countable) :
    (Subring.closure T : Set R).Countable := by
  have : Countable T := ht.to_subtype
  let f : MvPolynomial T ℤ →+* R := (MvPolynomial.aeval Subtype.val).toRingHom
  have h : Subring.closure T ≤ f.range := by
    apply Subring.closure_le.mpr
    intro r hr
    refine ⟨MvPolynomial.X (⟨r,hr⟩ : T),?_⟩
    exact MvPolynomial.aeval_X _ _
  have : Countable (MvPolynomial T ℤ) := by
    apply Function.Injective.countable (f := fun x : MvPolynomial T ℤ => (AddMonoidAlgebra.coeff x : (T →₀ ℕ) →₀ ℤ))
    intro x y h
    exact AddMonoidAlgebra.coeff_injective h
  exact Set.Countable.mono h (Set.countable_range f)

end

section
variable {D X Y Z : Type u}
open Filter

variable {R : Type u} [CommRing R]

noncomputable def polys (a : Scope D R) (b : Scope D X) (U : Set D) : Subring (MvPolynomial X R) :=
  Subring.closure (MvPolynomial.C '' (a.part U) ∪ MvPolynomial.X '' (b.part U))

lemma polys_mono (a : Scope D R) (b : Scope D X) : Monotone (polys a b) := by
  intro U V h
  exact Subring.closure_mono (Set.union_subset_union
    (Set.image_mono (a.mono h)) (Set.image_mono (b.mono h)))

lemma polys_support (a : Scope D R) (b : Scope D X) (p : MvPolynomial X R) :
    ∃ U, U.Countable ∧ p ∈ polys a b U := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    obtain ⟨U,h,h'⟩ := a.support r
    exact ⟨U,h,Subring.subset_closure (.inl ⟨_,h',rfl⟩)⟩
  | add p q hp hq =>
    obtain ⟨U,h,h'⟩ := hp
    obtain ⟨V,k,k'⟩ := hq
    exact ⟨_,h.union k,add_mem (polys_mono a b Set.subset_union_left h')
      (polys_mono a b Set.subset_union_right k')⟩
  | mul_X p i hp =>
    obtain ⟨U,h,h'⟩ := hp
    obtain ⟨V,k,k'⟩ := b.support i
    exact ⟨_,h.union k,mul_mem (polys_mono a b Set.subset_union_left h')
      (Subring.subset_closure (.inr ⟨_,b.mono Set.subset_union_right k',rfl⟩))⟩

end

section
variable {D X Y Z : Type u}
open Filter

variable {R : Type u} [CommRing R]

noncomputable def poly (a : Scope D R) (b : Scope D X) : Scope D (MvPolynomial X R) where
  part U := polys a b U
  mono _ _ h := polys_mono a b h
  small U h := closure_small (((a.small U h).image _).union ((b.small U h).image _))
  full := by
    apply Set.eq_univ_of_forall
    intro p
    obtain ⟨U,_,h⟩ := polys_support a b p
    exact polys_mono a b (Set.subset_univ U) h
  support := polys_support a b
  limit z hz p hp := by
    apply (Subring.mem_iSup_of_directed
      (show Directed (· ≤ ·) (fun n => polys a b (z n)) from
        ((polys_mono a b).comp hz).directed_le)).mp
    have h : polys a b (⋃ n, z n) ≤ ⨆ n, polys a b (z n) := by
      apply Subring.closure_le.mpr
      rintro _ (⟨r,hr,rfl⟩|⟨i,hi,rfl⟩)
      · obtain ⟨n,hn⟩ := a.limit z hz r hr
        apply (le_iSup (fun n => polys a b (z n)) n)
        exact Subring.subset_closure (.inl ⟨r,hn,rfl⟩)
      obtain ⟨n,hn⟩ := b.limit z hz i hi
      apply (le_iSup (fun n => polys a b (z n)) n)
      exact Subring.subset_closure (.inr ⟨i,hn,rfl⟩)
    exact h hp

end

section
variable {D X Y Z : Type u}
open Filter

variable {R : Type u} [CommRing R]

theorem square (a : Scope D R) (I : Ideal R) :
    ∀ᶠ U in club D, ∀ x ∈ a.part U, x ∈ I ^ 2 →
      ∀ (L : Type) [CommRing L] (f : L →+* R), Set.range f = a.part U →
        ∃ y ∈ (I.comap f) ^ 2, f y = x := by
  apply diagonal a
  intro x
  by_cases hx : x ∈ I ^ 2
  · rw [sq] at hx
    suffices ∀ᶠ U in club D, ∀ (L : Type) [CommRing L] (f : L →+* R), Set.range f = a.part U →
        ∃ y ∈ I.comap f * I.comap f, f y = x by
      filter_upwards [this] with U h _
      simpa [sq] using h
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro y hy z hz
      filter_upwards [capture a y,capture a z] with U h₁ h₂ L _ f e
      rw [← e] at h₁ h₂
      obtain ⟨v,rfl⟩ := h₁
      obtain ⟨w,rfl⟩ := h₂
      exact ⟨v*w,Ideal.mul_mem_mul hy hz,map_mul f _ _⟩
    intro y z h₁ h₂
    filter_upwards [h₁,h₂] with U h₁' h₂' L _ f e
    obtain ⟨v,hv,rfl⟩ := h₁' L f e
    obtain ⟨w,hw,rfl⟩ := h₂' L f e
    exact ⟨v+w,add_mem hv hw,map_add f _ _⟩
  exact Eventually.of_forall fun _ h => (hx h).elim

end

section
variable {D X Y Z : Type u}
open Filter
open MvPolynomial
variable {R S : Type u} [CommRing R] [CommRing S] {R₀ S₀ X₀ : Type}
  [CommRing R₀] [CommRing S₀] (i : R₀ →+* R) (j : X₀ → X)

noncomputable def embed : MvPolynomial X₀ R₀ →+* MvPolynomial X R :=
  (rename j).toRingHom.comp (MvPolynomial.map i)

lemma embed_inj (hi : Function.Injective i) (hj : Function.Injective j) :
    Function.Injective (embed i j) :=
  (rename_injective _ hj).comp (MvPolynomial.map_injective i hi)

lemma embed_C (r : R₀) : embed i j (C r) = C (i r) := by
  change rename j (MvPolynomial.map i _) = _
  rw [map_C,rename_C]

lemma embed_X (x : X₀) : embed i j (MvPolynomial.X x) = MvPolynomial.X (j x) := by
  change rename j (MvPolynomial.map i _) = _
  rw [map_X,rename_X]

lemma embed_range (a : Scope D R) (b : Scope D X) {U : Set D}
    (hi : Set.range i = a.part U) (hj : Set.range j = b.part U) :
    Set.range (embed i j) = (poly a b).part U := by
  apply Set.Subset.antisymm
  · rintro _ ⟨p,rfl⟩
    change embed i j p ∈ polys a b U
    induction p using MvPolynomial.induction_on with
    | C r =>
      rw [embed_C]
      exact Subring.subset_closure (.inl ⟨_,show i r ∈ a.part U by rw [← hi]; exact ⟨_,rfl⟩,rfl⟩)
    | add p q hp hq => rw [map_add];exact add_mem hp hq
    | mul_X p n hp =>
      rw [map_mul,embed_X]
      exact mul_mem hp (Subring.subset_closure (.inr ⟨_,show j n ∈ b.part U by rw [← hj]; exact ⟨_,rfl⟩,rfl⟩))
  change polys a b U ≤ (embed i j).range
  apply Subring.closure_le.mpr
  rw [← hi,← hj]
  rintro _ (⟨_,⟨r,rfl⟩,rfl⟩ | ⟨_,⟨x,rfl⟩,rfl⟩)
  · exact ⟨_,embed_C i j r⟩
  exact ⟨_,embed_X i j x⟩

lemma evaluate [Algebra R S] [Algebra R₀ S₀] (l : S₀ →+* S)
    (h : ∀ r, l (algebraMap R₀ S₀ r) = algebraMap R S (i r))
    (x : X₀ → S₀) (y : X → S) (e : ∀ n, l (x n) = y (j n)) :
    (aeval y).toRingHom.comp (embed i j) = l.comp (aeval x).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply,embed_C,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
      aeval_C,h]
  intro n
  simp only [RingHom.comp_apply,embed_X,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
    aeval_X,e]

end

section
variable {D X Y Z : Type u}
open Filter
open MvPolynomial
variable {R S : Type u} [CommRing R] [CommRing S] {R₀ S₀ X₀ : Type}
  [CommRing R₀] [CommRing S₀] (i : R₀ →+* R) (j : X₀ → X)

lemma contract_power {V : Type} [CommRing V] (g : V →+* R) (I : Ideal R) :
    (I.comap g)^2 ≤ (I^2).comap g := by
  rw [← Ideal.map_le_iff_le_comap,Ideal.map_pow]
  exact Ideal.pow_right_mono Ideal.map_comap_le _

lemma contract_square (a : Scope D R) (I : Ideal R) :
    ∀ᶠ U in club D, ∀ (V : Type) [CommRing V] (g : V →+* R),
      Function.Injective g → Set.range g = a.part U → (I^2).comap g = (I.comap g)^2 := by
  filter_upwards [square a I] with U h V _ g hi hr
  apply le_antisymm _ (contract_power g I)
  intro v hv
  obtain ⟨y,hy,e⟩ := h (g v) (by rw [← hr];exact ⟨v,rfl⟩) hv V g hr
  rwa [← hi e]

lemma comap_rel [Algebra R S] [Algebra R₀ S₀] (l : S₀ →+* S) (hl : Function.Injective l)
    (h : ∀ r, l (algebraMap R₀ S₀ r) = algebraMap R S (i r))
    (x : X₀ → S₀) (y : X → S) (e : ∀ n, l (x n) = y (j n)) :
    (RingHom.ker (aeval y).toRingHom).comap (embed i j) =
    RingHom.ker (aeval x).toRingHom := by
  rw [RingHom.comap_ker,evaluate i j l h x y e,RingHom.ker_comp_of_injective _ hl]

end

section
variable {D X Y Z : Type u}
open Filter
open MvPolynomial
variable {R S : Type u} [CommRing R] [CommRing S] {R₀ S₀ X₀ : Type}
  [CommRing R₀] [CommRing S₀] (i : R₀ →+* R) (j : X₀ → X)

lemma factor {A L : Type} [CommRing A] [CommRing L] {i : A →+* R}
    (hi : Function.Injective i) (v : L →+* R)
    (h : ∀ x, ∃ y, i y = v x) : ∃ w : L →+* A, i.comp w = v := by
  choose w hw using h
  exact ⟨{ toFun := w
           map_one' := hi (by simp [hw])
           map_zero' := hi (by simp [hw])
           map_add' := fun x y => hi (by simp [hw])
           map_mul' := fun x y => hi (by simp [hw]) }, RingHom.ext hw⟩

lemma restrict_smooth [Algebra R S] [Algebra R₀ S₀] (l : S₀ →+* S) (hl : Function.Injective l)
    (h : ∀ r, l (algebraMap R₀ S₀ r) = algebraMap R S (i r))
    (f : MvPolynomial S R →ₐ[R] S) (f₀ : MvPolynomial S₀ R₀ →ₐ[R₀] S₀)
    (he : f.toRingHom.comp (embed i l) = l.comp f₀.toRingHom)
    (hs : (RingHom.ker f.toRingHom ^ 2).comap (embed i l) = RingHom.ker f₀.toRingHom ^ 2)
    (g : S →ₐ[R] MvPolynomial S R ⧸ RingHom.ker f.toRingHom ^ 2)
    (hg : f.kerSquareLift.comp g = AlgHom.id R S)
    (hcap : ∀ y : S₀, ∃ t, Ideal.Quotient.mk _ (embed i l t) = g (l y)) :
    Algebra.FormallySmooth R₀ S₀ := by
  let q := Ideal.quotientMap _ (embed i l) hs.ge
  have hq : Function.Injective q := Ideal.quotientMap_injective' hs.le
  have e (t : MvPolynomial S₀ R₀) : q (Ideal.Quotient.mk _ t) =
      Ideal.Quotient.mk _ (embed i l t) := Ideal.quotientMap_mk
  obtain ⟨w,hw⟩ := factor hq (g.toRingHom.comp l) (by
    intro y
    obtain ⟨t,ht⟩ := hcap y
    exact ⟨Ideal.Quotient.mk _ t,(e t).trans ht⟩)
  have hw' (z : S₀) : q (w z) = g (l z) := DFunLike.congr_fun hw z
  have hc (r : R₀) : w (algebraMap R₀ S₀ r) = algebraMap R₀ _ r := by
    apply hq
    rw [hw',h,g.commutes]
    change Ideal.Quotient.mk _ (C (i r)) = q (Ideal.Quotient.mk _ (C r))
    rw [e,embed_C]
  apply Algebra.FormallySmooth.of_split f₀ { __ := w, commutes' := hc }
  apply AlgHom.ext
  intro z
  change f₀.kerSquareLift (w z) = z
  obtain ⟨t,ht⟩ := Ideal.Quotient.mk_surjective (w z)
  apply hl
  rw [← ht,AlgHom.kerSquareLift_mk]
  have he' : f (embed i l t) = l (f₀ t) := DFunLike.congr_fun he t
  rw [← he',← AlgHom.kerSquareLift_mk,← e,ht,hw']
  exact DFunLike.congr_fun hg (l z)

end

section
variable {D X Y Z : Type u}
open Filter
open MvPolynomial
variable {R S : Type u} [CommRing R] [CommRing S] {R₀ S₀ X₀ : Type}
  [CommRing R₀] [CommRing S₀] (i : R₀ →+* R) (j : X₀ → X)

theorem smooth [Algebra R S] [Algebra.FormallySmooth R S] (a : Scope D R) (b : Scope D S) :
    ∀ᶠ U in club D, ∀ (R₀ S₀ : Type) [CommRing R₀] [CommRing S₀] [Algebra R₀ S₀]
      (i : R₀ →+* R) (j : S₀ →+* S),
      Function.Injective i → Function.Injective j →
      Set.range i = a.part U → Set.range j = b.part U →
      (∀ r, j (algebraMap R₀ S₀ r) = algebraMap R S (i r)) →
      Algebra.FormallySmooth R₀ S₀ := by
  let f : MvPolynomial S R →ₐ[R] S := aeval id
  have hf : Function.Surjective f := fun y => ⟨MvPolynomial.X y,aeval_X id y⟩
  obtain ⟨g,hg⟩ := (Algebra.FormallySmooth.iff_split_surjection f hf).mp inferInstance
  choose w hw using fun y => Ideal.Quotient.mk_surjective (g y)
  have hcap : ∀ᶠ U in club D, ∀ y ∈ b.part U, w y ∈ (poly a b).part U :=
    diagonal b (fun y => capture (poly a b) (w y))
  filter_upwards [hcap,contract_square (poly a b) (RingHom.ker f.toRingHom)]
    with U hc hs R₀ S₀ _ _ _ i j hi hj h₁ h₂ h
  have e := embed_range i j a b h₁ h₂
  let f₀ : MvPolynomial S₀ R₀ →ₐ[R₀] S₀ := aeval id
  have ht := evaluate i j j h id id (fun _ => rfl)
  apply restrict_smooth i j hj h f f₀ ht _ g hg
  · intro z
    have hz := hc (j z) (by rw [← h₂]; exact ⟨z,rfl⟩)
    rw [← e] at hz
    obtain ⟨t,ht⟩ := hz
    exact ⟨t,by rw [ht,hw]⟩
  rw [hs _ _ (embed_inj _ _ hi hj) e]
  exact congrArg (fun J => J ^ 2) (comap_rel i j j hj h id id fun _ => rfl)

end

section
variable {D X Y Z : Type u}
open Filter
variable {R S : Type u} [CommRing R] [CommRing S] {R₀ S₀ : Type}
  [CommRing R₀] [CommRing S₀]

lemma flat_event [Algebra R S] [Module.Flat R S] (a : Scope D R) (b : Scope D S) :
    ∀ᶠ U in club D, ∀ (n : ℕ) (f : Fin n → R), (∀ i, f i ∈ a.part U) →
      ∀ x : Fin n → S, (∀ i, x i ∈ b.part U) → ∑ i, f i • x i = 0 →
        ∃ (k : ℕ) (m : Fin n → Fin k → R) (y : Fin k → S),
          (∀ i j, m i j ∈ a.part U) ∧ (∀ j, y j ∈ b.part U) ∧
          (∀ i, x i = ∑ j, m i j • y j) ∧ ∀ j, ∑ i, f i * m i j = 0 := by
  apply club_all
  intro n
  apply diagonal (tuple n a)
  intro f
  apply diagonal (tuple n b)
  intro x
  by_cases he : ∑ i, f i • x i = 0
  · obtain ⟨k,m,y,h,h'⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (f := f) (x := x) he
    filter_upwards [capture (tuple k b) y,club_all (fun i => capture (tuple k a) (m i))]
      with U hy hm _
    exact ⟨_,m,y,hm,hy,h,h'⟩
  exact Eventually.of_forall fun _ h => (he h).elim

theorem flat [Algebra R S] [Module.Flat R S] (a : Scope D R) (b : Scope D S) :
    ∀ᶠ U in club D, ∀ (R₀ S₀ : Type) [CommRing R₀] [CommRing S₀] [Algebra R₀ S₀]
      (i : R₀ →+* R) (j : S₀ →+* S),
      Function.Injective i → Function.Injective j →
      Set.range i = a.part U → Set.range j = b.part U →
      (∀ r, j (algebraMap R₀ S₀ r) = algebraMap R S (i r)) →
      Module.Flat R₀ S₀ := by
  filter_upwards [flat_event a b] with U h R₀ S₀ _ _ _ i j hi hj h₁ h₂ e
  rw [← h₁,← h₂] at h
  apply Module.Flat.of_forall_isTrivialRelation
  intro n f x he
  have hs (r : R₀) (s : S₀) : j (r • s) = i r • j s := by
    rw [Algebra.smul_def,map_mul,e,Algebra.smul_def]
  have he' := congrArg j he
  simp only [map_sum,hs,map_zero] at he'
  obtain ⟨k,m,y,hm,hy,h₃,h₄⟩ := h n (i ∘ f) (fun l => ⟨f l,rfl⟩) (j ∘ x)
    (fun l => ⟨x l,rfl⟩) he'
  choose c hc using hm
  choose z hz using hy
  refine ⟨k,c,z,fun l => hj ?_,fun d => hi ?_⟩
  · simpa only [Function.comp_apply,map_sum,hs,hc,hz] using h₃ l
  simpa only [Function.comp_apply,map_sum,map_mul,hc,map_zero] using h₄ d

end

section
variable {D X Y Z : Type u}
open Filter
variable {R S : Type u} [CommRing R] [CommRing S] {R₀ S₀ : Type}
  [CommRing R₀] [CommRing S₀]

lemma unit_event (a : Scope D R) :
    ∀ᶠ U in club D, ∀ (n : ℕ) (f : Fin n → R), (∀ i, f i ∈ a.part U) →
      (1 : R) ∈ Ideal.span (Set.range f) →
      ∃ c : Fin n → R, (∀ i, c i ∈ a.part U) ∧ ∑ i, c i * f i = 1 := by
  apply club_all
  intro n
  apply diagonal (tuple n a)
  intro f
  by_cases h : (1 : R) ∈ Ideal.span (Set.range f)
  · obtain ⟨c,hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp h
    filter_upwards [capture (tuple n a) c] with U h' _
    exact ⟨c,h',hc⟩
  exact Eventually.of_forall fun _ he => (h he).elim

lemma proper (a : Scope D R) :
    ∀ᶠ U in club D, ∀ (R₀ : Type) [CommRing R₀] (i : R₀ →+* R),
      Function.Injective i → Set.range i = a.part U →
      ∀ I : Ideal R₀, I ≠ ⊤ → I.map i ≠ ⊤ := by
  filter_upwards [unit_event a] with U h R₀ _ i hi hr I hn he
  have hx : (1 : R) ∈ Ideal.span (i '' (I : Set R₀)) := by
    rw [← Ideal.map_span,Ideal.span_eq,he];trivial
  obtain ⟨T,hT,ht⟩ := Submodule.mem_span_finite_of_mem_span hx
  let f : Fin T.card → R := (Subtype.val : T → R) ∘ T.equivFin.symm
  have hf : Set.range f = (T : Set R) := by
    unfold f
    rw [Set.range_comp,T.equivFin.symm.surjective.range_eq,Set.image_univ,Subtype.range_coe]
  have hs (j : Fin T.card) : f j ∈ (T : Set R) := by rw [← hf];exact ⟨_,rfl⟩
  choose v hv hv' using fun j => hT (hs j)
  obtain ⟨c,hc,heq⟩ := h _ f (by
    intro j
    rw [← hr]
    exact ⟨_,hv' j⟩) (by rw [hf];exact ht)
  rw [← hr] at hc
  choose d hd using hc
  have e : ∑ j, d j * v j = 1 := by
    apply hi
    rwa [map_sum,map_one,show (fun j => i (d j * v j)) = fun j => c j * f j from
      funext fun j => by rw [map_mul,hd,hv']]
  apply hn
  apply (Ideal.eq_top_iff_one _).mpr
  rw [← e]
  exact I.sum_mem fun j _ => Ideal.mul_mem_left _ _ (hv j)

end

section
variable {D X Y Z : Type u}
open Filter
variable {R S : Type u} [CommRing R] [CommRing S] {R₀ S₀ : Type}
  [CommRing R₀] [CommRing S₀]

theorem faithful [Algebra R S] [Module.FaithfullyFlat R S] (a : Scope D R) (b : Scope D S) :
    ∀ᶠ U in club D, ∀ (R₀ S₀ : Type) [CommRing R₀] [CommRing S₀] [Algebra R₀ S₀]
      (i : R₀ →+* R) (j : S₀ →+* S),
      Function.Injective i → Function.Injective j →
      Set.range i = a.part U → Set.range j = b.part U →
      (∀ r, j (algebraMap R₀ S₀ r) = algebraMap R S (i r)) →
      Module.FaithfullyFlat R₀ S₀ := by
  filter_upwards [flat a b,proper a] with U ha hp R₀ S₀ _ _ _ i j hi hj h₁ h₂ e
  apply (Module.FaithfullyFlat.iff_flat_and_proper_ideal _ _).mpr
  refine ⟨ha _ _ i j hi hj h₁ h₂ e,?_⟩
  intro I hI ht
  rw [Ideal.smul_top_eq_map] at ht
  have hm : I.map (algebraMap R₀ S₀) = ⊤ := by
    apply (Ideal.eq_top_iff_one _).mpr
    change (1 : S₀) ∈ Submodule.restrictScalars R₀ (I.map (algebraMap R₀ S₀))
    rw [ht];trivial
  have h := congrArg (Ideal.map j) hm
  have ec : j.comp (algebraMap R₀ S₀) = (algebraMap R S).comp i := RingHom.ext e
  rw [Ideal.map_map,ec,← Ideal.map_map,Ideal.map_top] at h
  apply hp _ i hi h₁ I hI
  rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := S) (I.map i),h,Ideal.comap_top]

end

section
variable {D X Y Z : Type u}
open Filter
variable {R S : Type u} [CommRing R] [CommRing S] {R₀ S₀ : Type}
  [CommRing R₀] [CommRing S₀]

lemma unary (a : Scope D X) (b : Scope D Y) (f : X → Y) :
    ∀ᶠ U in club D, ∀ x ∈ a.part U, f x ∈ b.part U :=
  diagonal a fun x => capture b (f x)

lemma binary (a : Scope D X) (f : X → X → X) :
    ∀ᶠ U in club D, ∀ x ∈ a.part U, ∀ y ∈ a.part U, f x y ∈ a.part U :=
  diagonal a fun x => unary a a (f x)

lemma subring (a : Scope D R) :
    ∀ᶠ U in club D, ∃ T : Subring R, (T : Set R) = a.part U := by
  filter_upwards [capture a 0,capture a 1,unary a a Neg.neg,binary a (· + ·),binary a (· * ·)]
    with U h₀ h₁ hn ha hm
  exact ⟨{ carrier := a.part U
           zero_mem' := h₀
           one_mem' := h₁
           neg_mem' := fun {x} => hn x
           add_mem' := fun {x y} hx hy => ha _ hx _ hy
           mul_mem' := fun {x y} hx hy => hm _ hx _ hy },rfl⟩

theorem ring_small (a : Scope D R) :
    ∀ᶠ U in club D, U.Countable → ∃ (V : Type) (_ : CommRing V) (i : V →+* R),
      Countable V ∧ Function.Injective i ∧ Set.range i = a.part U := by
  filter_upwards [subring a] with U h hU
  obtain ⟨T,hT⟩ := h
  have : Countable T := Set.Countable.to_subtype (by rw [hT];exact a.small U hU)
  let e := (equivShrink.{0} T).symm
  let _ := e.commRing
  let i : Shrink.{0} T →+* R := T.subtype.comp e.ringEquiv.toRingHom
  refine ⟨_,_,i,e.injective.countable,Subtype.val_injective.comp e.injective,?_⟩
  change Set.range (Subtype.val ∘ e) = _
  rw [Set.range_comp,e.surjective.range_eq,Set.image_univ,Subtype.range_coe,hT]

theorem field_small {K : Type u} [Field K] (a : Scope D K) :
    ∀ᶠ U in club D, U.Countable → ∃ (V : Type) (_ : Field V) (i : V →+* K),
      Countable V ∧ Function.Injective i ∧ Set.range i = a.part U := by
  filter_upwards [subring a,unary a a Inv.inv] with U h hi hU
  obtain ⟨L,hL⟩ := h
  rw [← hL] at hi
  let T : Subfield K := ⟨L,hi⟩
  have hT : (T : Set K) = a.part U := hL
  have : Countable T := Set.Countable.to_subtype (by rw [hT];exact a.small U hU)
  let e := (equivShrink.{0} T).symm
  let _ := e.field
  let i : Shrink.{0} T →+* K := T.subtype.comp e.ringEquiv.toRingHom
  refine ⟨_,_,i,e.injective.countable,Subtype.val_injective.comp e.injective,?_⟩
  change Set.range (Subtype.val ∘ e) = _
  rw [Set.range_comp,e.surjective.range_eq,Set.image_univ,Subtype.range_coe,hT]

end

section
variable {D X Y Z : Type u}
open Filter

def union (a : Scope D X) (b : Scope D Y) : Scope D (X ⊕ Y) where
  part U := Sum.inl '' a.part U ∪ Sum.inr '' b.part U
  mono _ _ h := Set.union_subset_union (Set.image_mono (a.mono h)) (Set.image_mono (b.mono h))
  small U h := ((a.small U h).image _).union ((b.small U h).image _)
  full := by
    rw [a.full,b.full]
    apply Set.eq_univ_of_forall
    rintro (x|y)
    · exact .inl ⟨x,trivial,rfl⟩
    exact .inr ⟨y,trivial,rfl⟩
  support z := by
    cases z with
    | inl x =>
      obtain ⟨U,h,hx⟩ := a.support x
      exact ⟨U,h,.inl ⟨_,hx,rfl⟩⟩
    | inr x =>
      obtain ⟨U,h,hx⟩ := b.support x
      exact ⟨U,h,.inr ⟨_,hx,rfl⟩⟩
  limit z hz := by
    rintro _ (⟨x,h,rfl⟩|⟨y,h,rfl⟩)
    · obtain ⟨n,hn⟩ := a.limit z hz x h
      exact ⟨_,.inl ⟨_,hn,rfl⟩⟩
    obtain ⟨n,hn⟩ := b.limit z hz y h
    exact ⟨_,.inr ⟨_,hn,rfl⟩⟩

lemma union_eq {U : Set D} {a : Scope D X} {b : Scope D Y}
    {X₀ Y₀ : Type} (i : X₀ → X) (j : Y₀ → Y)
    (hi : Set.range i = a.part U) (hj : Set.range j = b.part U) :
    Set.range (Sum.map i j) = (union a b).part U := by
  change Set.range _ = Sum.inl '' a.part U ∪ Sum.inr '' b.part U
  rw [← hi,← hj]
  ext t
  constructor
  · rintro ⟨(x|y),rfl⟩
    · exact .inl ⟨_,⟨x,rfl⟩,rfl⟩
    exact .inr ⟨_,⟨y,rfl⟩,rfl⟩
  rintro (⟨_,⟨x,rfl⟩,rfl⟩|⟨_,⟨y,rfl⟩,rfl⟩)
  · exact ⟨.inl x,rfl⟩
  exact ⟨.inr y,rfl⟩

end

section
variable {D X Y Z : Type u}
open Filter
open Algebra MvPolynomial
variable {k B E : Type u} [Field k] [CommRing B] [CommRing E]
  [Algebra k B] [Algebra B E] [Algebra k E] [IsScalarTower k B E]
  {k₀ B₀ E₀ : Type} [Field k₀] [CommRing B₀] [CommRing E₀]
  [Algebra k₀ B₀] [Algebra B₀ E₀] [Algebra k₀ E₀] [IsScalarTower k₀ B₀ E₀]

noncomputable abbrev relations (k B E : Type u) [Field k] [CommRing B] [CommRing E]
    [Algebra k B] [Algebra B E] [Algebra k E] [IsScalarTower k B E] :
    Ideal (MvPolynomial (E ⊕ B) k) :=
  ((Generators.self B E).comp (Generators.self k B)).ker

lemma relations_comp (i : k₀ →+* k) (j : B₀ →+* B) (l : E₀ →+* E)
    (hl : Function.Injective l)
    (h : ∀ a, l (algebraMap k₀ E₀ a) = algebraMap k E (i a))
    (h' : ∀ b, l (algebraMap B₀ E₀ b) = algebraMap B E (j b)) :
    (relations k B E).comap (embed i (Sum.map l j)) = relations k₀ B₀ E₀ := by
  unfold relations
  rw [Generators.ker_eq_ker_aeval_val,Generators.ker_eq_ker_aeval_val]
  apply comap_rel i (Sum.map l j) l hl h
  rintro (x|y)
  · rfl
  exact h' y

omit [Algebra k B] [Algebra B E] [Algebra k E] [IsScalarTower k B E]
  [Algebra k₀ B₀] [Algebra B₀ E₀] [Algebra k₀ E₀] [IsScalarTower k₀ B₀ E₀] in
lemma embed_rename (i : k₀ →+* k) (j : B₀ →+* B) (l : E₀ →+* E)
    (p : MvPolynomial B₀ k₀) :
    embed i (Sum.map l j) (rename Sum.inr p) = rename (Sum.inr : B → E ⊕ B) (embed i j p) := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [rename_C,embed_C,embed_C,rename_C]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add]
  | mul_X p n hp =>
    rw [map_mul,map_mul,hp,rename_X,embed_X,map_mul,embed_X,map_mul,rename_X]
    rfl

lemma alg_small {U : Set D} {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {R₀ S₀ : Type} [CommRing R₀] [CommRing S₀]
    (a : Scope D R) (b : Scope D S) (i : R₀ →+* R) (j : S₀ →+* S)
    (hj : Function.Injective j) (h₁ : Set.range i = a.part U) (h₂ : Set.range j = b.part U)
    (h : ∀ r ∈ a.part U, algebraMap R S r ∈ b.part U) :
    ∃ _ : Algebra R₀ S₀, ∀ r, j (algebraMap R₀ S₀ r) = algebraMap R S (i r) := by
  rw [← h₁,← h₂] at h
  obtain ⟨f,hf⟩ := factor hj ((algebraMap R S).comp i) (fun r => h _ ⟨r,rfl⟩)
  exact ⟨f.toAlgebra,fun r => DFunLike.congr_fun hf r⟩

end

section
variable {D X Y Z : Type u}
open Filter
open Algebra MvPolynomial
variable {k B E : Type u} [Field k] [CommRing B] [CommRing E]
  [Algebra k B] [Algebra B E] [Algebra k E] [IsScalarTower k B E]
  {k₀ B₀ E₀ : Type} [Field k₀] [CommRing B₀] [CommRing E₀]
  [Algebra k₀ B₀] [Algebra B₀ E₀] [Algebra k₀ E₀] [IsScalarTower k₀ B₀ E₀]

def SmallContraction : Prop :=
  ∀ (k B E : Type) [Field k] [CommRing B] [CommRing E] [Algebra k B] [Algebra B E]
    [Algebra k E] [IsScalarTower k B E] [Countable k] [Countable B] [Countable E]
    [Module.FaithfullyFlat B E] [Algebra.FormallySmooth B E] [Algebra.FormallySmooth k E],
      ∀ p ∈ (Generators.self k B).ker,
        rename (Sum.inr : B → E ⊕ B) p ∈ (relations k B E)^2 →
        p ∈ (Generators.self k B).ker^2

lemma reflect_failure [Countable k₀] [Countable B₀] [Countable E₀]
    [Module.FaithfullyFlat B₀ E₀] [Algebra.FormallySmooth B₀ E₀] [Algebra.FormallySmooth k₀ E₀]
    (h : SmallContraction) (i : k₀ →+* k) (j : B₀ →+* B) (l : E₀ →+* E)
    (hj : Function.Injective j) (hl : Function.Injective l)
    (h₁ : ∀ r, j (algebraMap k₀ B₀ r) = algebraMap k B (i r))
    (h₂ : ∀ b, l (algebraMap B₀ E₀ b) = algebraMap B E (j b))
    (h₃ : ∀ r, l (algebraMap k₀ E₀ r) = algebraMap k E (i r))
    (h₄ : ((relations k B E)^2).comap (embed i (Sum.map l j)) =
      ((relations k B E).comap (embed i (Sum.map l j)))^2)
    (p : MvPolynomial B₀ k₀) (hp : embed i j p ∈ (Generators.self k B).ker)
    (hq : rename (Sum.inr : B → E ⊕ B) (embed i j p) ∈ (relations k B E)^2) :
    embed i j p ∈ (Generators.self k B).ker^2 := by
  rw [relations_comp i j l hl h₃ h₂] at h₄
  have ht : (Generators.self k B).ker.comap (embed i j) = (Generators.self k₀ B₀).ker := by
    rw [Generators.ker_eq_ker_aeval_val,Generators.ker_eq_ker_aeval_val]
    exact comap_rel i j j hj h₁ id id fun _ => rfl
  apply contract_power (embed i j) (Generators.self k B).ker
  rw [ht]
  apply h k₀ B₀ E₀
  · rw [← ht]
    exact hp
  rw [← h₄,Ideal.mem_comap,embed_rename]
  exact hq

end

section
variable {D X Y Z : Type u}
open Filter
open Algebra MvPolynomial
variable {k B E : Type u} [Field k] [CommRing B] [CommRing E]
  [Algebra k B] [Algebra B E] [Algebra k E] [IsScalarTower k B E]
  {k₀ B₀ E₀ : Type} [Field k₀] [CommRing B₀] [CommRing E₀]
  [Algebra k₀ B₀] [Algebra B₀ E₀] [Algebra k₀ E₀] [IsScalarTower k₀ B₀ E₀]

theorem contract [Module.FaithfullyFlat B E] [Algebra.FormallySmooth B E] [Algebra.FormallySmooth k E]
    (h : SmallContraction) (p : MvPolynomial B k) (hp : p ∈ (Generators.self k B).ker)
    (hq : rename (Sum.inr : B → E ⊕ B) p ∈ (relations k B E)^2) :
    p ∈ (Generators.self k B).ker^2 := by
  let D := k ⊕ B ⊕ E
  let a : Scope D k := atom Sum.inl Sum.inl_injective
  let b : Scope D B := atom (Sum.inr ∘ Sum.inl) (Sum.inr_injective.comp Sum.inl_injective)
  let c : Scope D E := atom (Sum.inr ∘ Sum.inr) (Sum.inr_injective.comp Sum.inr_injective)
  obtain ⟨U,hu,ha,hb,hc,hi,hj,hl,hf,hg,hs,ht,hw⟩ := select
    ((field_small a).and ((ring_small b).and ((ring_small c).and
    ((unary a b (algebraMap k B)).and ((unary b c (algebraMap B E)).and
    ((unary a c (algebraMap k E)).and ((faithful b c).and ((smooth b c).and
    ((smooth a c).and ((capture (poly a b) p).and
      (contract_square (poly a (union c b)) (relations k B E))))))))))))
  obtain ⟨K,_,i,_,hi',ei⟩ := ha hu
  obtain ⟨L,_,j,_,hj',ej⟩ := hb hu
  obtain ⟨M,_,l,_,hl',el⟩ := hc hu
  obtain ⟨_,h₁⟩ := alg_small a b i j hj' ei ej hi
  obtain ⟨_,h₂⟩ := alg_small b c j l hl' ej el hj
  obtain ⟨_,h₃⟩ := alg_small a c i l hl' ei el hl
  have : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq (by
    intro r
    apply hl'
    rw [h₃,h₂,h₁,IsScalarTower.algebraMap_apply k B E])
  have : Module.FaithfullyFlat L M := hf _ _ j l hj' hl' ej el h₂
  have : Algebra.FormallySmooth L M := hg _ _ j l hj' hl' ej el h₂
  have : Algebra.FormallySmooth K M := hs _ _ i l hi' hl' ei el h₃
  rw [← embed_range i j a b ei ej] at ht
  obtain ⟨z,rfl⟩ := ht
  apply reflect_failure h i j l hj' hl' h₁ h₂ h₃ _ z hp hq
  exact hw _ _ (embed_inj _ _ hi' (Sum.map_injective.mpr ⟨hl',hj'⟩))
    (embed_range i _ _ _ ei (union_eq _ _ el ej))

end

end CountableTower

/-!
# Countable affine criterion for MO 134596

Credit: @PythonProgrammer77, Codex (GPT-6).
Uses CountableTower and WikiLocalCharts and their dependencies.

The original assertion for arbitrary schemes in universe zero is
equivalent to SmallContraction, a condition on presentations of
countable rings. The latter already suffices for all universes.
-/

namespace CountableTower
open CategoryTheory AlgebraicGeometry OMA.S_mo_134596 AffineFork
universe u

theorem reduction (h : SmallContraction) : type_of% @OMA.S_mo_134596.main.{u} := by
  apply LocalCharts.reduce_to_contraction
  intro k B E _ _ _ _ _ _ _ _ _ _
  exact fun p hp hq => contract h p hp hq

theorem necessary (h : type_of% @OMA.S_mo_134596.main.{0}) : SmallContraction := by
  intro k B E _ _ _ _ _ _ _ _ _ _ _ _ _
  apply (ProjectiveDescent.smooth_squares (Algebra.Generators.self k B)
    (Algebra.Generators.self B E)).mp
  apply SmoothCharts.to_ring
  have hff := RingHom.faithfullyFlat_algebraMap_iff.mpr
    (inferInstance : Module.FaithfullyFlat B E)
  obtain ⟨hf,hs⟩ := RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp hff
  have he : sm (algebraMap B E) ≫ sm (algebraMap k B) = sm (algebraMap k E) := by
    rw [sm_comp,← IsScalarTower.algebraMap_eq k B E]
  have hl : Flat (sm (algebraMap B E)) :=
    (HasRingHomProperty.Spec_iff (P := @Flat)).mpr hf
  exact h k (sp E) (sp B) _ _ _ he ⟨hl,⟨hs⟩,inferInstance⟩
    (SmoothCharts.to_scheme inferInstance) (SmoothCharts.to_scheme inferInstance)

theorem scheme_iff : (type_of% @OMA.S_mo_134596.main.{0}) ↔ SmallContraction :=
  ⟨necessary,reduction⟩

end CountableTower

/-!
# Descent of formal smoothness reduces to countable local rings at a rational point

Credit: @PythonProgrammer77, Codex (GPT-6), for MO 134596.
Uses WikiAffineCriterion and its dependencies.

We can assume the field is algebraically closed, the rings are local
and countable, the maps are local, and the residue fields equal the
given field. Conversely these are instances of the original problem.

Projectivity of differentials lets us test a square-zero extension
one nonzero element at a time. Choose a maximal ideal of the cover
lying over the annihilator of this element, and pass to the algebraic
closure of the residue field. Tensor and localize the square-zero
extension at the resulting rational point. The element survives by
flatness over the ground field. The local hypothesis supplies a lift.
Taking a product of these tests and descending through an injection
now gives a global section.
-/

namespace PointTest
open CategoryTheory AlgebraicGeometry OMA.S_mo_134596 AffineFork TangentChoices
open TensorProduct KaehlerDifferential
universe u

section
variable {k R S B E A W K : Type u} [Field k] [CommRing R] [CommRing S] [CommRing B]
  [CommRing E] [CommRing A] [CommRing W] [Field K]

lemma tangents_surj [Algebra k B] [Module.Projective B Ω[B⁄k]] :
    SquareLift.TangentSurj (sm (algebraMap k B)) (𝟙 (sp B)) (algebraMap k B) := by
  have he : sm (algebraMap B B) = 𝟙 _ := Spec.map_id _
  have hc : (algebraMap B B).comp (algebraMap k B) = algebraMap k B := rfl
  let P := B ⊗[B] Ω[B⁄k]
  have : Module.Projective B P := inferInstanceAs (Module.Projective B (B ⊗[B] Ω[B⁄k]))
  have hn : Nonempty (Rep (tangents (sm (algebraMap k B)) (𝟙 (sp B)) (algebraMap k B)) P) := by
    rw [← he]
    exact ⟨affineCoordinates (B := B)⟩
  obtain ⟨C⟩ := hn
  intro M N _ _ _ _ e hs x
  obtain ⟨g,rfl⟩ := C.rep.surjective x
  obtain ⟨f,rfl⟩ := Module.projective_lifting_property e g hs
  exact ⟨C.rep f,C.natural f e⟩

lemma section_of_injection [Algebra k B] [Module.Projective B Ω[B⁄k]] [Algebra k R]
    (π : R →ₐ[k] B) (hs : Function.Surjective π) (hq : RingHom.ker π.toRingHom ^ 2 = ⊥)
    (j : R →+* W) (hj : Function.Injective j) (a : B →+* A) (q : W →+* A)
    (h : Function.Surjective q) (hn : RingHom.ker q ^ 2 = ⊥)
    (hw : a.comp π.toRingHom = q.comp j) (w : B →+* W)
    (he : q.comp w = a) (hc : w.comp (algebraMap k B) = j.comp (algebraMap k R)) :
    ∃ v : B →ₐ[k] R, π.comp v = AlgHom.id k B := by
  have ht : SquareLift.TangentSurj (sm (algebraMap k B)) (𝟙 (sp B))
      (π.toRingHom.comp (algebraMap k R)) := by
    rw [show π.toRingHom.comp (algebraMap k R) = _ from π.comp_algebraMap]
    exact tangents_surj
  obtain ⟨r,hr,hr'⟩ := SquareLift.descend _ _ π.toRingHom hs hq _ (by
    rw [Category.id_comp,show π.toRingHom.comp (algebraMap k R) = _ from π.comp_algebraMap])
    ht j hj a q h hn hw (sm w) (by rw [sm_comp,he,Category.comp_id]) (by rw [sm_comp,hc])
  let t : B →+* R := (Spec.preimage r).hom
  have htr : sm t = r := Spec.map_preimage _
  rw [← htr,sm_comp] at hr hr'
  have hr₁ : π.toRingHom.comp t = RingHom.id B :=
    sm_injective (hr.trans (Spec.map_id _).symm)
  exact ⟨{ __ := t, commutes' := fun z => DFunLike.congr_fun (sm_injective hr') z },
    AlgHom.ext fun z => DFunLike.congr_fun hr₁ z⟩

end

section
variable {k R S B E A W K : Type u} [Field k] [CommRing R] [CommRing S] [CommRing B]
  [CommRing E] [CommRing A] [CommRing W] [Field K]

variable [Algebra k B] [Algebra k R]

structure Witness (π : R →ₐ[k] B) (x : R) where
  W : Type u
  A : Type u
  [instW : CommRing W]
  [instA : CommRing A]
  j : R →+* W
  a : B →+* A
  q : W →+* A
  w : B →+* W
  ne : j x ≠ 0
  surj : Function.Surjective q
  sq : RingHom.ker q ^ 2 = ⊥
  square : a.comp π.toRingHom = q.comp j
  lift : q.comp w = a
  base : w.comp (algebraMap k B) = j.comp (algebraMap k R)

lemma split [Module.Projective B Ω[B⁄k]] (π : R →ₐ[k] B) (hs : Function.Surjective π)
    (hq : RingHom.ker π.toRingHom ^ 2 = ⊥)
    (h : ∀ x : R, x ≠ 0 → Nonempty (Witness π x)) :
    ∃ v : B →ₐ[k] R, π.comp v = AlgHom.id k B := by
  classical
  let I := {x : R // x ≠ 0}
  let H (x : I) := Classical.choice (h x x.property)
  let _ (x : I) := (H x).instW
  let _ (x : I) := (H x).instA
  let W (x : I) := CommRingCat.of (H x).W
  let A (x : I) := CommRingCat.of (H x).A
  let j := RingHom.pi fun x => (H x).j
  have hi : Function.Injective j := by
    intro y z e
    by_contra he
    let i : I := ⟨y-z,sub_ne_zero.mpr he⟩
    exact (H i).ne (show (H i).j (y-z) = 0 by rw [map_sub];exact sub_eq_zero.mpr (congrFun e i))
  let q := LocalCharts.family W A (fun x => (H x).q)
  apply section_of_injection π hs hq j hi (RingHom.pi fun x => (H x).a) q
    (LocalCharts.family_surj _ _ _ (fun x => (H x).surj))
    (LocalCharts.family_sq _ _ _ (fun x => (H x).sq)) _ (RingHom.pi fun x => (H x).w)
  · exact RingHom.ext fun b => funext fun x => DFunLike.congr_fun (H x).lift b
  · exact RingHom.ext fun r => funext fun x => DFunLike.congr_fun (H x).base r
  exact RingHom.ext fun r => funext fun x => DFunLike.congr_fun (H x).square r

theorem sufficient [Module.Projective B Ω[B⁄k]]
    (h : ∀ (R : Type u) [CommRing R] [Algebra k R] (π : R →ₐ[k] B),
      Function.Surjective π → RingHom.ker π.toRingHom ^ 2 = ⊥ →
      ∀ x : R, x ≠ 0 → Nonempty (Witness π x)) :
    Algebra.FormallySmooth k B := by
  let f : MvPolynomial B k →ₐ[k] B := MvPolynomial.aeval id
  have hf : Function.Surjective f := fun y => ⟨MvPolynomial.X y,MvPolynomial.aeval_X id y⟩
  apply (Algebra.FormallySmooth.iff_split_surjection f hf).mpr
  have hs : Function.Surjective f.kerSquareLift :=
    Ideal.Quotient.lift_surjective_of_surjective _ _ hf
  have hq : RingHom.ker f.kerSquareLift.toRingHom ^ 2 = ⊥ := by
    rw [AlgHom.ker_kerSquareLift,Ideal.cotangentIdeal_square]
  exact split f.kerSquareLift hs hq (h _ _ hs hq)

end

section
variable {k R S B E A W K : Type u} [Field k] [CommRing R] [CommRing S] [CommRing B]
  [CommRing E] [CommRing A] [CommRing W] [Field K]

lemma local_sq (π : R →+* B) (hs : Function.Surjective π) (hq : RingHom.ker π ^ 2 = ⊥)
    (M : Submonoid R) [Algebra R W] [IsLocalization M W] [Algebra B A]
    [IsLocalization (M.map π) A] :
    ∃ p : W →+* A, Function.Surjective p ∧ RingHom.ker p ^ 2 = ⊥ ∧
      ∀ r, p (algebraMap R W r) = algebraMap B A (π r) := by
  refine ⟨_,IsLocalization.map_surjective_of_surjective M W A hs,?_,
    fun r => IsLocalization.map_eq _ r⟩
  rw [IsLocalization.ker_map A π (show M.map π = M.map π from rfl),← Ideal.map_pow,hq,Ideal.map_bot]

lemma along_prime [Algebra k R] [Algebra k B] (π : R →ₐ[k] B)
    (hs : Function.Surjective π) (hq : RingHom.ker π.toRingHom ^ 2 = ⊥)
    (P : Ideal R) [P.IsPrime] (Q : Ideal B) [Q.IsPrime]
    (h : ∀ r, r ∈ P ↔ π r ∈ Q)
    [Algebra.FormallySmooth k (Localization.AtPrime Q)] :
    let W := Localization.AtPrime P
    let A := Localization.AtPrime Q
    ∃ (p : W →+* A) (v : B →ₐ[k] W), Function.Surjective p ∧ RingHom.ker p ^ 2 = ⊥ ∧
      (∀ r, p (algebraMap R W r) = algebraMap B A (π r)) ∧
      ∀ b, p (v b) = algebraMap B A b := by
  intro W A
  have he : P.primeCompl.map π.toRingHom = Q.primeCompl := by
    ext b
    constructor
    · rintro ⟨r,hr,rfl⟩
      exact mt (h r).mpr hr
    intro hb
    obtain ⟨r,rfl⟩ := hs b
    exact ⟨r,mt (h r).mp hb,rfl⟩
  have : IsLocalization (P.primeCompl.map π.toRingHom) A := by
    rw [he]; infer_instance
  obtain ⟨p,hp,hn,hc⟩ := local_sq (W := W) (A := A) π.toRingHom hs hq P.primeCompl
  let f : W →ₐ[k] A :=
    { __ := p
      commutes' := fun t => by
        change p (algebraMap k W t) = algebraMap k A t
        rw [IsScalarTower.algebraMap_apply k R W,hc]
        change algebraMap B A (π _) = _
        rw [π.commutes,← IsScalarTower.algebraMap_apply] }
  let v := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id k A) f hp
    (show IsNilpotent (RingHom.ker f.toRingHom) from ⟨2,hn.trans bot_eq_zero⟩)
  have hw : f.comp v = AlgHom.id k A := Algebra.FormallySmooth.comp_liftOfSurjective ..
  exact ⟨p,v.comp (IsScalarTower.toAlgHom k B A),hp,hn,hc,
    fun b => DFunLike.congr_fun hw (algebraMap B A b)⟩

end

section
variable {k R S B E A W K : Type u} [Field k] [CommRing R] [CommRing S] [CommRing B]
  [CommRing E] [CommRing A] [CommRing W] [Field K]
variable [Algebra k K] [Algebra k R] [Algebra k B]
open Algebra.TensorProduct

noncomputable abbrev geo (p : R →ₐ[k] K) : K ⊗[k] R →ₐ[K] K :=
  Algebra.TensorProduct.lift (AlgHom.id K K) p (fun _ _ => mul_comm _ _)

lemma tensor_sq (π : R →ₐ[k] B) (hs : Function.Surjective π) (hq : RingHom.ker π.toRingHom ^ 2 = ⊥) :
    RingHom.ker (Algebra.TensorProduct.map (AlgHom.id K K) π).toRingHom ^ 2 = ⊥ := by
  change RingHom.ker (Algebra.TensorProduct.map (AlgHom.id K K) π) ^ 2 = ⊥
  rw [Algebra.TensorProduct.map_ker _ _ Function.surjective_id hs,
    show RingHom.ker (AlgHom.id K K) = ⊥ by ext; rfl,
    Ideal.map_bot,bot_sup_eq,← Ideal.map_pow]
  change Ideal.map _ (RingHom.ker π.toRingHom ^ 2) = _
  rw [hq,Ideal.map_bot]

lemma geo_natural (π : R →ₐ[k] B) (p : B →ₐ[k] K) (r : K ⊗[k] R) :
    geo (p.comp π) r = geo p (Algebra.TensorProduct.map (AlgHom.id K K) π r) := by
  induction r using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | tmul a b => rfl

end

section
variable {k R S B E A W K : Type u} [Field k] [CommRing R] [CommRing S] [CommRing B]
  [CommRing E] [CommRing A] [CommRing W] [Field K]
variable [Algebra k K] [Algebra k R] [Algebra k B]
open Algebra.TensorProduct

lemma avoid (x : R) (p : R →ₐ[k] K) (h : ∀ r, r*x = 0 → p r = 0)
    (z : K ⊗[k] R) (hz : z * (1 ⊗ₜ[k] x) = 0) : geo p z = 0 := by
  let f : R →ₗ[k] R := LinearMap.mulRight k x
  have he : f.lTensor K z = z * (1 ⊗ₜ[k] x) := by
    clear hz
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z t e d => rw [map_add,e,d,add_mul]
    | tmul a b => rw [LinearMap.lTensor_tmul,Algebra.TensorProduct.tmul_mul_tmul,mul_one]; rfl
  obtain ⟨y,rfl⟩ := (Module.Flat.lTensor_exact K (LinearMap.exact_subtype_ker_map f) z).mp
    (he.trans hz)
  clear hz he
  induction y using TensorProduct.induction_on with
  | zero => simp
  | add z t e d => rw [map_add,map_add,e,d,zero_add]
  | tmul a b =>
    rw [LinearMap.lTensor_tmul]
    change a * p b.val = 0
    rw [h b b.property,mul_zero]

scoped instance geo_prime (p : R →ₐ[k] K) : (RingHom.ker (geo p)).IsPrime :=
  RingHom.ker_isPrime _

lemma survives (x : R) (p : R →ₐ[k] K) (h : ∀ r, r*x = 0 → p r = 0) :
    algebraMap (K ⊗[k] R) (Localization.AtPrime (RingHom.ker (geo p)))
      (1 ⊗ₜ[k] x) ≠ 0 := by
  intro e
  obtain ⟨m,hm⟩ := (IsLocalization.map_eq_zero_iff (RingHom.ker (geo p)).primeCompl _ _).mp e
  exact m.property (avoid x p h m hm)

end

section
variable {k R S B E A W K : Type u} [Field k] [CommRing R] [CommRing S] [CommRing B]
  [CommRing E] [CommRing A] [CommRing W] [Field K]
variable [Algebra k K] [Algebra k R] [Algebra k B]
open Algebra.TensorProduct

noncomputable abbrev atPoint (p : B →ₐ[k] K) :=
  Localization.AtPrime (RingHom.ker (geo p))

lemma geometric_witness (π : R →ₐ[k] B)
    (hs : Function.Surjective π) (hq : RingHom.ker π.toRingHom ^ 2 = ⊥)
    (x : R) (p : B →ₐ[k] K) (h : ∀ r, r*x = 0 → p (π r) = 0)
    [Algebra.FormallySmooth K (atPoint p)] : Nonempty (Witness π x) := by
  let f := Algebra.TensorProduct.map (AlgHom.id K K) π
  let P := RingHom.ker (geo (p.comp π))
  let Q := RingHom.ker (geo p)
  have he (r : K ⊗[k] R) : r ∈ P ↔ f r ∈ Q := by
    change geo (p.comp π) r = 0 ↔ geo p (f r) = 0
    rw [geo_natural]
  obtain ⟨q,v,hq',hn,hh,hv⟩ := along_prime f
    (Algebra.TensorProduct.map_surjective _ _ Function.surjective_id hs)
    (tensor_sq π hs hq) P Q he
  let W := atPoint (p.comp π)
  let A := atPoint p
  let i : R →ₐ[k] K ⊗[k] R := Algebra.TensorProduct.includeRight
  let l : B →ₐ[k] K ⊗[k] B := Algebra.TensorProduct.includeRight
  let j := (algebraMap _ W).comp i.toRingHom
  let a := (algebraMap _ A).comp l.toRingHom
  let w := v.toRingHom.comp l.toRingHom
  refine ⟨⟨W,A,j,a,q,w,survives x (p.comp π) h,hq',hn,?_,?_,?_⟩⟩
  · exact RingHom.ext fun r => (hh (i r)).symm
  · exact RingHom.ext fun b => hv (l b)
  apply RingHom.ext
  intro c
  change v (l (algebraMap k B c)) = algebraMap (K ⊗[k] R) W (i (algebraMap k R c))
  rw [l.commutes,i.commutes,IsScalarTower.algebraMap_apply k K (K ⊗[k] B),
    IsScalarTower.algebraMap_apply k K (K ⊗[k] R),v.commutes,← IsScalarTower.algebraMap_apply K (K ⊗[k] R) W]

end

section
variable {k R S B E A W K : Type u} [Field k] [CommRing R] [CommRing S] [CommRing B]
  [CommRing E] [CommRing A] [CommRing W] [Field K]

variable [Algebra k B] [Algebra k R] [Algebra B E] [Module.FaithfullyFlat B E]

lemma find_point (π : R →ₐ[k] B)
    (hs : Function.Surjective π) (hq : RingHom.ker π.toRingHom ^ 2 = ⊥)
    (x : R) (hx : x ≠ 0) :
    ∃ m : Ideal E, m.IsMaximal ∧ ∀ r, r*x = 0 → algebraMap B E (π r) ∈ m := by
  let I : Ideal R := LinearMap.ker (LinearMap.mulRight R x)
  have hi : I ≠ ⊤ := by
    intro e
    have hx' : (1 : R) ∈ I := by rw [e]; trivial
    exact hx ((one_mul x).symm.trans (show 1*x = 0 from hx'))
  obtain ⟨P,hP,he⟩ := Ideal.exists_le_maximal I hi
  let z : PrimeSpectrum R := ⟨P,inferInstance⟩
  have hp : Function.Surjective (PrimeSpectrum.comap π.toRingHom) :=
    SquareLift.square_spec π.toRingHom hs hq
  obtain ⟨Q,hQ⟩ := hp z
  have hff := RingHom.faithfullyFlat_algebraMap_iff.mpr
    (inferInstance : Module.FaithfullyFlat B E)
  obtain ⟨t,ht⟩ := (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp hff).2 Q
  obtain ⟨m,hm,h⟩ := Ideal.exists_le_maximal t.asIdeal t.isPrime.ne_top
  refine ⟨m,hm,fun r hr => h ?_⟩
  change r ∈ (PrimeSpectrum.comap π.toRingHom
    (PrimeSpectrum.comap (algebraMap B E) t)).asIdeal
  rw [ht,hQ]
  exact he hr

end

section
variable {k R S B E A W K : Type u} [Field k] [CommRing R] [CommRing S] [CommRing B]
  [CommRing E] [CommRing A] [CommRing W] [Field K]

-- Adapt the change of base equivalence used for RingHom.Flat.lTensor in Mathlib.
lemma smooth_tensor [Algebra k K] [Algebra k B] [Algebra k E] [Algebra B E]
    [IsScalarTower k B E] [Algebra.FormallySmooth B E] :
    (Algebra.TensorProduct.map (AlgHom.id K K) (IsScalarTower.toAlgHom k B E)).toRingHom.FormallySmooth := by
  let f := IsScalarTower.toAlgHom k B E
  let g := Algebra.TensorProduct.lTensor (S := K) K f
  let _ := g.toRingHom.toAlgebra
  let _ := Algebra.TensorProduct.rightAlgebra (R := k) (A := K) (B := B)
  let e : K ⊗[k] E ≃ₐ[K ⊗[k] B] (K ⊗[k] B) ⊗[B] E :=
    { __ := (Algebra.IsPushout.cancelBaseChangeAlg _ _ _ _ _).symm
      commutes' := fun x => DFunLike.congr_fun
        (Algebra.IsPushout.cancelBaseChange_symm_comp_lTensor k B E K) x }
  exact Algebra.FormallySmooth.of_equiv e.symm

lemma smooth_loc [Algebra R B] [Algebra.FormallySmooth R B] (P : Ideal B) [P.IsPrime]
    (Q : Ideal R) [Q.IsPrime] (he : Q = Ideal.comap (algebraMap R B) P) :
    (Localization.localRingHom Q P (algebraMap R B) he).FormallySmooth := by
  let _ := (Localization.localRingHom Q P (algebraMap R B) he).toAlgebra
  let _ : IsScalarTower R (Localization.AtPrime Q) (Localization.AtPrime P) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      rw [IsScalarTower.algebraMap_apply R B, RingHom.algebraMap_toAlgebra,
        Localization.localRingHom_to_map]
  exact Algebra.FormallySmooth.localization_base Q.primeCompl

end

section
variable {k R S B E A W K : Type u} [Field k] [CommRing R] [CommRing S] [CommRing B]
  [CommRing E] [CommRing A] [CommRing W] [Field K]

lemma count_alg [Countable K] : Countable (AlgebraicClosure K) :=
  Cardinal.mk_le_aleph0_iff.mp
    ((Algebra.IsAlgebraic.cardinalMk_le_max K (AlgebraicClosure K)).trans
      (max_le Cardinal.mk_le_aleph0 le_rfl))

lemma count_tensor [Algebra k K] [Algebra k B] [Countable K] [Countable B] :
    Countable (K ⊗[k] B) := by
  let f : K × B → K ⊗[k] B := fun x => x.1 ⊗ₜ[k] x.2
  have h := CountableTower.closure_small (Set.countable_range f)
  apply Set.countable_univ_iff.mp
  apply h.mono
  intro z _
  induction z using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
  | tmul x y => exact Subring.subset_closure ⟨(x,y),rfl⟩

lemma count_point [Algebra k K] [Algebra k B] [Countable K] [Countable B] (p : B →ₐ[k] K) :
    Countable (atPoint p) := by
  have := count_tensor (k := k) (K := K) (B := B)
  exact Function.Surjective.countable (IsLocalization.mk'_surjective
    (S := atPoint p) (RingHom.ker (geo p)).primeCompl)

end

section
variable {k R S B E A W K : Type u} [Field k] [CommRing R] [CommRing S] [CommRing B]
  [CommRing E] [CommRing A] [CommRing W] [Field K]

lemma pointed [Algebra K B] (p : B →ₐ[K] K) [P : (RingHom.ker p).IsPrime] :
    ∃ q : Localization.AtPrime (RingHom.ker p) →ₐ[K] K, IsLocalHom q := by
  let M := (RingHom.ker p).primeCompl
  let L := Localization.AtPrime (RingHom.ker p)
  have hm (y : M) : IsUnit (p.toRingHom y.val) := isUnit_iff_ne_zero.mpr y.property
  let q : L →+* K := IsLocalization.lift hm
  have he (r : B) : q (algebraMap B L r) = p r := IsLocalization.lift_eq hm r
  let t : L →ₐ[K] K :=
    { __ := q
      commutes' := fun r => by
        change q (algebraMap K L r) = _
        rw [IsScalarTower.algebraMap_apply K B L,he,p.commutes] }
  refine ⟨t,⟨fun z hz => ?_⟩⟩
  obtain ⟨⟨r,y⟩,hy⟩ := IsLocalization.surj M z
  change z * algebraMap B L y.val = algebraMap B L r at hy
  have hu : IsUnit (algebraMap B L y.val) := IsLocalization.map_units L y
  have hv : IsUnit (p r) := by
    rw [← he,← hy,map_mul]
    exact IsUnit.mul hz (hu.map q)
  refine isUnit_of_mul_isUnit_left (show IsUnit (z * algebraMap B L y.val) from ?_)
  rw [hy]
  exact (IsLocalization.AtPrime.isUnit_to_map_iff L (RingHom.ker p) r).mpr hv.ne_zero

end

section
variable {k R S B E A W K : Type u} [Field k] [CommRing R] [CommRing S] [CommRing B]
  [CommRing E] [CommRing A] [CommRing W] [Field K]

def LocalStatement : Prop :=
  ∀ (K B E : Type) [Field K] [IsAlgClosed K] [CommRing B] [CommRing E]
    [Countable K] [Countable B] [Countable E] [IsLocalRing B] [IsLocalRing E]
    [Algebra K B] [Algebra B E] [Algebra K E] [IsScalarTower K B E]
    [IsLocalHom (algebraMap B E)] [Module.FaithfullyFlat B E]
    [Algebra.FormallySmooth K E] [Algebra.FormallySmooth B E],
    ∀ p : E →ₐ[K] K, IsLocalHom p → Algebra.FormallySmooth K B

lemma apply_local (h : LocalStatement)
    {K B E : Type} [Field K] [IsAlgClosed K] [CommRing B] [CommRing E]
    [Countable K] [Countable B] [Countable E]
    [Algebra K B] [Algebra K E] [Algebra.FormallySmooth K E]
    (f : B →ₐ[K] E) (hf : f.toRingHom.Flat) (hs : f.toRingHom.FormallySmooth)
    (p : E →ₐ[K] K) [(RingHom.ker p).IsPrime] (Q : Ideal B) [Q.IsPrime]
    (he : Q = Ideal.comap f.toRingHom (RingHom.ker p))
    [Countable (Localization.AtPrime Q)] [Countable (Localization.AtPrime (RingHom.ker p))] :
    Algebra.FormallySmooth K (Localization.AtPrime Q) := by
  let P := RingHom.ker p
  let U := Localization.AtPrime Q
  let V := Localization.AtPrime P
  let g := Localization.localRingHom Q P f.toRingHom he
  let _ := f.toRingHom.toAlgebra
  let _ := g.toAlgebra
  have : Module.Flat U V := hf.localRingHom P Q he
  have : IsLocalHom (algebraMap U V) := inferInstanceAs (IsLocalHom g)
  have : Module.FaithfullyFlat U V := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have : Algebra.FormallySmooth B E := hs
  have : Algebra.FormallySmooth U V := smooth_loc P Q he
  have : Algebra.FormallySmooth K V := inferInstanceAs
    (Algebra.FormallySmooth K (Localization P.primeCompl))
  have : IsScalarTower K U V := IsScalarTower.of_algebraMap_eq (by
    intro z
    rw [IsScalarTower.algebraMap_apply K B U]
    change algebraMap K V z = g (algebraMap B U (algebraMap K B z))
    unfold g
    rw [Localization.localRingHom_to_map]
    exact (IsScalarTower.algebraMap_apply K E V z).trans
      (congrArg (algebraMap E V) (f.commutes z).symm))
  obtain ⟨a,ha⟩ := pointed p
  exact h K U V a ha

end

section
variable {k R S B E A W K : Type u} [Field k] [CommRing R] [CommRing S] [CommRing B]
  [CommRing E] [CommRing A] [CommRing W] [Field K]

lemma geometry (h : LocalStatement)
    {k K B E : Type} [Field k] [Field K] [IsAlgClosed K] [CommRing B] [CommRing E]
    [Countable K] [Countable B] [Countable E] [Algebra k K]
    [Algebra k B] [Algebra B E] [Algebra k E] [IsScalarTower k B E]
    [Module.FaithfullyFlat B E] [Algebra.FormallySmooth k E] [Algebra.FormallySmooth B E]
    (p : E →ₐ[k] K) :
    Algebra.FormallySmooth K (atPoint (p.comp (IsScalarTower.toAlgHom k B E))) := by
  let g := IsScalarTower.toAlgHom k B E
  let f := Algebra.TensorProduct.map (AlgHom.id K K) g
  have : Countable (K ⊗[k] B) := count_tensor
  have : Countable (K ⊗[k] E) := count_tensor
  have : Countable (atPoint p) := count_point p
  have : Countable (atPoint (p.comp g)) := count_point _
  have hf : f.toRingHom.Flat := RingHom.Flat.lTensor K
    (f := g) (RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat B E))
  have he : RingHom.ker (geo (p.comp g)) = Ideal.comap f.toRingHom (RingHom.ker (geo p)) := by
    ext z
    change geo (p.comp g) z = 0 ↔ geo p (f z) = 0
    rw [geo_natural]
  exact apply_local h f hf smooth_tensor (geo p) _ he

end

section
variable {k R S B E A W K : Type u} [Field k] [CommRing R] [CommRing S] [CommRing B]
  [CommRing E] [CommRing A] [CommRing W] [Field K]

theorem small_of_local (hlocal : LocalStatement) : CountableTower.SmallContraction := by
  intro k B E _ _ _ _ _ _ _ _ _ _ _ _ _
  apply (ProjectiveDescent.smooth_squares (Algebra.Generators.self k B)
    (Algebra.Generators.self B E)).mp
  have : Module.Projective B Ω[B⁄k] := ProjectiveDescent.differential k B E
  apply sufficient
  intro R _ _ π hs hq x hx
  obtain ⟨m,hm,h⟩ := find_point (E := E) π hs hq x hx
  let F := E ⧸ m
  let _ : Field F := Ideal.Quotient.field m
  let K := AlgebraicClosure F
  have : Countable F :=
    Function.Surjective.countable (Ideal.Quotient.mk_surjective (I := m))
  have : Countable K := count_alg
  let e := (algebraMap F K).comp (Ideal.Quotient.mk m)
  let _ := (e.comp (algebraMap k E)).toAlgebra
  let p : E →ₐ[k] K := { __ := e, commutes' := fun _ => rfl }
  have := geometry (B := B) hlocal p
  apply geometric_witness π hs hq x (p.comp (IsScalarTower.toAlgHom k B E))
  intro r hr
  change algebraMap F K (Ideal.Quotient.mk m (algebraMap B E (π r))) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (h _ hr),map_zero]

theorem reduction (h : LocalStatement) : type_of% @OMA.S_mo_134596.main.{u} :=
  CountableTower.reduction (small_of_local h)

theorem local_iff : (type_of% @OMA.S_mo_134596.main.{0}) ↔ LocalStatement := by
  refine ⟨?_,reduction⟩
  intro H K B E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  exact (ProjectiveDescent.smooth_squares (Algebra.Generators.self K B)
    (Algebra.Generators.self B E)).mpr (CountableTower.necessary H K B E)

end

end PointTest

/-!
# Infinite-order obstructions and homogeneous presentations

Credit: @PythonProgrammer77, Codex (GPT-6), for MO 134596.
Uses WikiPointTest and its dependencies.

In a tower k → B → E satisfying the descent hypotheses, present B
as P/I with P formally smooth over k. If descent fails, one element
of I outside I² must lie in Lⁿ + I² for every positive n and every
ideal L mapping onto the ideal of a rational point of B.

Indeed, formal smoothness over B lifts the geometric point on E to
every finite order after a field extension. Formal smoothness over k
supplies a lift of B there. An element surviving any such test is
detected by PointTest.Witness. Faithful scalar extension reflects
membership in powers of L. The projectivity of differentials lets us
choose a single undetected element in case of failure.

As a consequence, descent holds whenever B is the quotient of a
polynomial ring in arbitrarily many variables by a homogeneous ideal.
The square of the relation ideal is homogeneous too. At the origin
each homogeneous component can be tested at a finite order.
-/

namespace InfinitesimalDescent
open PointTest KaehlerDifferential
universe u
open TensorProduct

section
variable {k R B E W A : Type u} [Field k] [CommRing R] [CommRing B] [CommRing E]
  [CommRing W] [CommRing A] [Algebra k B] [Algebra k R] [Algebra k E]
  [Algebra B E] [IsScalarTower k B E]

lemma quotient_square (π : R →+* B) (hs : Function.Surjective π) (hq : RingHom.ker π ^ 2 = ⊥)
    (L : Ideal R) :
    RingHom.ker (Ideal.quotientMap (L.map π) π Ideal.le_comap_map) ^ 2 = ⊥ := by
  have h : RingHom.ker (Ideal.quotientMap (L.map π) π Ideal.le_comap_map) ≤
      (RingHom.ker π).map (Ideal.Quotient.mk L) := by
    intro z hz
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [RingHom.mem_ker,Ideal.quotientMap_mk,Ideal.Quotient.eq_zero_iff_mem] at hz
    obtain ⟨y,hy,he⟩ := (Ideal.mem_map_iff_of_surjective π hs).mp hz
    have hm : x - y ∈ RingHom.ker π := by rw [RingHom.mem_ker,map_sub,he,sub_self]
    have hh := Ideal.mem_map_of_mem (Ideal.Quotient.mk L) hm
    rwa [map_sub,Ideal.Quotient.eq_zero_iff_mem.mpr hy,sub_zero] at hh
  apply eq_bot_iff.mpr
  apply (Ideal.pow_right_mono h 2).trans
  rw [← Ideal.map_pow,hq,Ideal.map_bot]

lemma power_section [Algebra.FormallySmooth B E]
    (I : Ideal B) (p : E →ₐ[B] B ⧸ I) (n : ℕ) (hn : 0 < n) :
    Nonempty (E →ₐ[B] B ⧸ I^n) := by
  have h := Ideal.pow_le_self (I := I) (Nat.ne_of_gt hn)
  have hk : IsNilpotent (RingHom.ker (Ideal.Quotient.factor h)) := by
    refine ⟨n,?_⟩
    rw [Ideal.Quotient.factor_ker,← Ideal.map_pow,Ideal.map_quotient_self,bot_eq_zero]
  exact ⟨Algebra.FormallySmooth.liftOfSurjective p (Ideal.Quotient.factorₐ B h)
    (Ideal.Quotient.factor_surjective h) hk⟩

end

section
variable {k R B E W A : Type u} [Field k] [CommRing R] [CommRing B] [CommRing E]
  [CommRing W] [CommRing A] [Algebra k B] [Algebra k R] [Algebra k E]
  [Algebra B E] [IsScalarTower k B E]

lemma detect [Algebra.FormallySmooth k E] (π : R →ₐ[k] B)
    (hs : Function.Surjective π) (hq : RingHom.ker π.toRingHom ^ 2 = ⊥) (x : R)
    (L : Ideal R) (hx : x ∉ L) (p : E →ₐ[B] B ⧸ L.map π.toRingHom) :
    Nonempty (Witness π x) := by
  let I := L.map π.toRingHom
  let q := Ideal.quotientMapₐ I π (show L ≤ I.comap π from Ideal.le_comap_map)
  have h : Function.Surjective q := Ideal.quotientMap_surjective (f := π.toRingHom) (H := show L ≤ I.comap π.toRingHom from Ideal.le_comap_map) hs
  have hn : RingHom.ker q.toRingHom ^ 2 = ⊥ := quotient_square π.toRingHom hs hq L
  let v := Algebra.FormallySmooth.liftOfSurjective (p.restrictScalars k) q h
    (show IsNilpotent (RingHom.ker q.toRingHom) from ⟨2,hn.trans bot_eq_zero⟩)
  have he : q.comp v = p.restrictScalars k := Algebra.FormallySmooth.comp_liftOfSurjective ..
  let w := v.comp (IsScalarTower.toAlgHom k B E)
  refine ⟨⟨R ⧸ L,B ⧸ I,Ideal.Quotient.mk L,Ideal.Quotient.mk I,q.toRingHom,w.toRingHom,
    mt Ideal.Quotient.eq_zero_iff_mem.mp hx,h,hn,?_,?_,?_⟩⟩
  · exact RingHom.ext fun _ => rfl
  · apply RingHom.ext
    intro b
    change q (v (algebraMap B E b)) = _
    exact (DFunLike.congr_fun he (algebraMap B E b)).trans (p.commutes b)
  exact RingHom.ext fun r => w.commutes r

end

section
variable {k R B E W A : Type u} [Field k] [CommRing R] [CommRing B] [CommRing E]
  [CommRing W] [CommRing A] [Algebra k B] [Algebra k R] [Algebra k E]
  [Algebra B E] [IsScalarTower k B E]

lemma all_powers [Algebra.FormallySmooth k E] [Algebra.FormallySmooth B E]
    (π : R →ₐ[k] B) (hs : Function.Surjective π) (hq : RingHom.ker π.toRingHom ^ 2 = ⊥)
    (x : R) (hx : ¬ Nonempty (Witness π x))
    (L : Ideal R) (p : E →ₐ[B] B ⧸ L.map π.toRingHom) (n : ℕ) : x ∈ L^n := by
  by_cases hn : n = 0
  · rw [hn,pow_zero,Ideal.one_eq_top]
    exact Submodule.mem_top
  have hp : Nonempty (E →ₐ[B] B ⧸ (L^n).map π.toRingHom) := by
    rw [Ideal.map_pow]
    exact power_section _ p n (Nat.pos_of_ne_zero hn)
  obtain ⟨t⟩ := hp
  by_contra h
  exact hx (detect π hs hq x _ h t)

lemma residue_section (p : E →ₐ[k] k) (J : Ideal B)
    (hj : RingHom.ker (p.toRingHom.comp (algebraMap B E)) ≤ J) :
    Nonempty (E →ₐ[B] B ⧸ J) := by
  refine ⟨{ ((Ideal.Quotient.mk J).comp (algebraMap k B)).comp p.toRingHom with
             commutes' := ?_ }⟩
  intro b
  change Ideal.Quotient.mk J (algebraMap k B (p (algebraMap B E b))) = Ideal.Quotient.mk J b
  rw [Ideal.Quotient.eq]
  apply hj
  rw [RingHom.mem_ker,map_sub,RingHom.comp_apply,← IsScalarTower.algebraMap_apply k B E,
    AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,p.commutes,RingHom.comp_apply]
  exact sub_self _

end

section
variable {k R B E W A : Type u} [Field k] [CommRing R] [CommRing B] [CommRing E]
  [CommRing W] [CommRing A] [Algebra k B] [Algebra k R] [Algebra k E]
  [Algebra B E] [IsScalarTower k B E]
open TensorProduct
variable {K : Type u} [Field K] [Algebra k K]

lemma restrict (π : R →ₐ[k] B) (x : R)
    (h : Nonempty (Witness (Algebra.TensorProduct.map (AlgHom.id K K) π) (1 ⊗ₜ[k] x))) :
    Nonempty (Witness π x) := by
  obtain ⟨w⟩ := h
  let _ := w.instW
  let _ := w.instA
  let i : R →ₐ[k] K ⊗[k] R := Algebra.TensorProduct.includeRight
  let l : B →ₐ[k] K ⊗[k] B := Algebra.TensorProduct.includeRight
  refine ⟨⟨w.W,w.A,w.j.comp i.toRingHom,w.a.comp l.toRingHom,w.q,w.w.comp l.toRingHom,
    w.ne,w.surj,w.sq,?_,?_,?_⟩⟩
  · exact RingHom.ext fun r => DFunLike.congr_fun w.square (i r)
  · exact RingHom.ext fun b => DFunLike.congr_fun w.lift (l b)
  apply RingHom.ext
  intro c
  change w.w (l (algebraMap k B c)) = w.j (i (algebraMap k R c))
  rw [l.commutes,i.commutes,IsScalarTower.algebraMap_apply k K (K ⊗[k] B),
    IsScalarTower.algebraMap_apply k K (K ⊗[k] R)]
  exact DFunLike.congr_fun w.base (algebraMap k K c)

end

section
variable {k R B E W A : Type u} [Field k] [CommRing R] [CommRing B] [CommRing E]
  [CommRing W] [CommRing A] [Algebra k B] [Algebra k R] [Algebra k E]
  [Algebra B E] [IsScalarTower k B E]
open TensorProduct
variable {K : Type u} [Field K] [Algebra k K]

lemma descend_power (L : Ideal R) (n : ℕ) (x : R)
    (h : (1 ⊗ₜ[k] x : K ⊗[k] R) ∈ L.map (Algebra.TensorProduct.includeRight :
        R →ₐ[k] K ⊗[k] R).toRingHom ^ n) : x ∈ L^n := by
  let q := Ideal.Quotient.mkₐ k (L^n)
  let a : R ⧸ L^n →ₐ[k] K ⊗[k] (R ⧸ L^n) := Algebra.TensorProduct.includeRight
  let f := Algebra.TensorProduct.map (AlgHom.id K K) q
  let i : R →ₐ[k] K ⊗[k] R := Algebra.TensorProduct.includeRight
  have he : ((L^n).map i.toRingHom).map f.toRingHom = ⊥ := by
    rw [Ideal.map_map,Ideal.map_eq_bot_iff_le_ker]
    intro r hr
    change a (Ideal.Quotient.mk (L^n) r) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr,map_zero]
  rw [← Ideal.map_pow] at h
  have hz : a (q x) ∈ ((L^n).map i.toRingHom).map f.toRingHom :=
    Ideal.mem_map_of_mem f.toRingHom h
  rw [he,Ideal.mem_bot] at hz
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply Algebra.TensorProduct.includeRight_injective (algebraMap k K).injective
  exact hz.trans (map_zero a).symm

lemma extend_point (I : Ideal B) (a : B →ₐ[k] K)
    (h : ∀ b, ∃ c : k, b - algebraMap k B c ∈ I ∧ a b = algebraMap k K c) :
    RingHom.ker (geo a).toRingHom ≤
      I.map (Algebra.TensorProduct.includeRight : B →ₐ[k] K ⊗[k] B).toRingHom := by
  let i : B →ₐ[k] K ⊗[k] B := Algebra.TensorProduct.includeRight
  let J := I.map i.toRingHom
  have d (z : K ⊗[k] B) : z - algebraMap K (K ⊗[k] B) (geo a z) ∈ J := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      rw [map_add,map_add,add_sub_add_comm]
      exact J.add_mem hx hy
    | tmul x b =>
      obtain ⟨c,hc,e⟩ := h b
      have ht : i (b - algebraMap k B c) ∈ J := Ideal.mem_map_of_mem i.toRingHom hc
      rw [map_sub,i.commutes,IsScalarTower.algebraMap_apply k K (K ⊗[k] B),← e] at ht
      have hv := J.mul_mem_left (algebraMap K (K ⊗[k] B) x) ht
      rw [mul_sub,← map_mul] at hv
      change _ - algebraMap K (K ⊗[k] B) (x * a b) ∈ J
      rw [Algebra.TensorProduct.algebraMap_apply (S := K) x,Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul] at hv
      exact hv
  intro z hz
  specialize d z
  rw [show geo a z = 0 from hz,map_zero,sub_zero] at d
  exact d

end

section
variable {k R B E W A : Type u} [Field k] [CommRing R] [CommRing B] [CommRing E]
  [CommRing W] [CommRing A] [Algebra k B] [Algebra k R] [Algebra k E]
  [Algebra B E] [IsScalarTower k B E]
open TensorProduct
variable {K : Type u} [Field K] [Algebra k K]

lemma geometric_powers [Algebra.FormallySmooth k E] [Algebra.FormallySmooth B E]
    (π : R →ₐ[k] B) (hs : Function.Surjective π) (hq : RingHom.ker π.toRingHom ^ 2 = ⊥)
    (x : R) (hx : ¬ Nonempty (Witness π x))
    (L : Ideal R) (p : E →ₐ[k] K)
    (h : ∀ b, ∃ c : k, b - algebraMap k B c ∈ L.map π.toRingHom ∧
      p (algebraMap B E b) = algebraMap k K c) (n : ℕ) : x ∈ L^n := by
  let g := IsScalarTower.toAlgHom k B E
  let f := Algebra.TensorProduct.map (AlgHom.id K K) g
  let _ := f.toRingHom.toAlgebra
  have : Algebra.FormallySmooth (K ⊗[k] B) (K ⊗[k] E) := smooth_tensor
  have : IsScalarTower K (K ⊗[k] B) (K ⊗[k] E) :=
    IsScalarTower.of_algebraMap_eq (fun c => (f.commutes c).symm)
  let l : B →ₐ[k] K ⊗[k] B := Algebra.TensorProduct.includeRight
  let i : R →ₐ[k] K ⊗[k] R := Algebra.TensorProduct.includeRight
  let q := Algebra.TensorProduct.map (AlgHom.id K K) π
  have he : (L.map i.toRingHom).map q.toRingHom = (L.map π.toRingHom).map l.toRingHom := by
    rw [Ideal.map_map,Ideal.map_map]
    congr 1
  have hh : RingHom.ker ((geo p).toRingHom.comp (algebraMap (K ⊗[k] B) (K ⊗[k] E))) ≤
      (L.map i.toRingHom).map q.toRingHom := by
    rw [he]
    intro z hz
    apply extend_point _ (p.comp g) h
    exact (geo_natural g p z).trans hz
  obtain ⟨a⟩ := residue_section (geo p) _ hh
  apply descend_power (k := k) (K := K)
  exact all_powers q (Algebra.TensorProduct.map_surjective _ _ Function.surjective_id hs)
    (tensor_sq π hs hq) _ (fun w => hx (restrict π x w)) _ a n

end

section
variable {k R B E W A : Type u} [Field k] [CommRing R] [CommRing B] [CommRing E]
  [CommRing W] [CommRing A] [Algebra k B] [Algebra k R] [Algebra k E]
  [Algebra B E] [IsScalarTower k B E]
open TensorProduct
variable {K : Type u} [Field K] [Algebra k K]

theorem obstruction (E : Type u) [CommRing E] [Algebra k E] [Algebra B E] [IsScalarTower k B E]
    [Module.FaithfullyFlat B E] [Algebra.FormallySmooth k E] [Algebra.FormallySmooth B E]
    (π : R →ₐ[k] B) (hs : Function.Surjective π) (hq : RingHom.ker π.toRingHom ^ 2 = ⊥)
    (x : R) (hx : ¬ Nonempty (Witness π x))
    (L : Ideal R) (hL : L.map π.toRingHom ≠ ⊤)
    (h : ∀ b, ∃ c : k, b - algebraMap k B c ∈ L.map π.toRingHom) (n : ℕ) :
    x ∈ L^n := by
  obtain ⟨Q,hQ,hq'⟩ := Ideal.exists_le_maximal _ hL
  have hff := RingHom.faithfullyFlat_algebraMap_iff.mpr
    (inferInstance : Module.FaithfullyFlat B E)
  obtain ⟨t,ht⟩ := (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp hff).2
    (⟨Q,inferInstance⟩ : PrimeSpectrum B)
  obtain ⟨m,hm,h'⟩ := Ideal.exists_le_maximal t.asIdeal t.isPrime.ne_top
  let K := E ⧸ m
  let _ : Field K := Ideal.Quotient.field m
  let p : E →ₐ[k] K := Ideal.Quotient.mkₐ k m
  refine geometric_powers π hs hq x hx L p (fun b => ?_) n
  obtain ⟨c,hc⟩ := h b
  refine ⟨c,hc,?_⟩
  rw [← p.commutes,IsScalarTower.algebraMap_apply k B E,← sub_eq_zero,← map_sub,← map_sub]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply h'
  change b - algebraMap k B c ∈ (PrimeSpectrum.comap (algebraMap B E) t).asIdeal
  rw [ht]
  exact hq' hc

end

section
variable {k R B E W A : Type u} [Field k] [CommRing R] [CommRing B] [CommRing E]
  [CommRing W] [CommRing A] [Algebra k B] [Algebra k R] [Algebra k E]
  [Algebra B E] [IsScalarTower k B E]
open TensorProduct
variable {K : Type u} [Field K] [Algebra k K]
variable {P : Type u} [CommRing P] [Algebra k P]

lemma undetected (π : R →ₐ[k] B) (x : R) (hx : ¬ Nonempty (Witness π x)) :
    π x = 0 := by
  by_contra h
  apply hx
  refine ⟨⟨B,B,π.toRingHom,RingHom.id _,RingHom.id _,RingHom.id _,h,Function.surjective_id,?_,
    rfl,rfl,?_⟩⟩
  · rw [show RingHom.ker (RingHom.id B) = ⊥ by ext; rfl,bot_eq_zero,zero_pow (by decide)]
  exact RingHom.ext fun c => (π.commutes c).symm

theorem infinite_order (E : Type u) [CommRing E] [Algebra k E] [Algebra B E] [IsScalarTower k B E]
    [Module.FaithfullyFlat B E] [Algebra.FormallySmooth k E] [Algebra.FormallySmooth B E]
    [Algebra.FormallySmooth k P] (f : P →ₐ[k] B) (hf : Function.Surjective f)
    (hn : ¬ Algebra.FormallySmooth k B) :
    ∃ x ∈ RingHom.ker f.toRingHom, x ∉ RingHom.ker f.toRingHom ^ 2 ∧
      ∀ L : Ideal P, L.map f.toRingHom ≠ ⊤ →
      (∀ b, ∃ c : k, b - algebraMap k B c ∈ L.map f.toRingHom) →
      ∀ n : ℕ, x ∈ L^n ⊔ RingHom.ker f.toRingHom ^ 2 := by
  have : Module.Projective B Ω[B⁄k] := ProjectiveDescent.differential k B E
  let I := RingHom.ker f.toRingHom
  let a := Ideal.Quotient.mk (I^2)
  let π := f.kerSquareLift
  have hs : Function.Surjective π := Ideal.Quotient.lift_surjective_of_surjective _ _ hf
  have hq : RingHom.ker π.toRingHom ^ 2 = ⊥ := by
    unfold π
    rw [AlgHom.ker_kerSquareLift,Ideal.cotangentIdeal_square]
  have he : ∃ y, y ≠ 0 ∧ ¬ Nonempty (Witness π y) := by
    by_contra! h
    exact hn ((Algebra.FormallySmooth.iff_split_surjection f hf).mpr (PointTest.split π hs hq h))
  obtain ⟨y,hy,hy'⟩ := he
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨x,undetected π (a x) hy',mt Ideal.Quotient.eq_zero_iff_mem.mpr hy,?_⟩
  intro L hL h n
  have e : (L.map a).map π.toRingHom = L.map f.toRingHom := by rw [Ideal.map_map]; rfl
  have d := obstruction E π hs hq _ hy' (L.map a) (by rw [e]; exact hL)
    (by rw [e]; exact h) n
  rw [← Ideal.map_pow] at d
  have h' : x ∈ ((L^n).map a).comap a := d
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective] at h'
  change x ∈ L^n ⊔ RingHom.ker a at h'
  rwa [show RingHom.ker a = I^2 from Ideal.mk_ker] at h'

end

section
variable {k R B E W A : Type u} [Field k] [CommRing R] [CommRing B] [CommRing E]
  [CommRing W] [CommRing A] [Algebra k B] [Algebra k R] [Algebra k E]
  [Algebra B E] [IsScalarTower k B E]
open TensorProduct
variable {K : Type u} [Field K] [Algebra k K]
variable {P : Type u} [CommRing P] [Algebra k P]
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ : Type u}

lemma vars_iff (z : MvPolynomial σ k) : z ∈ idealOfVars σ k ↔ constantCoeff z = 0 := by
  have he := mem_pow_idealOfVars_iff' 1 z
  rw [pow_one] at he
  rw [he,constantCoeff_eq]
  constructor
  · intro h
    exact h 0 (by simp)
  intro h d hd
  have hd' : d = 0 := (Finsupp.degree_eq_zero_iff d).mp (Nat.lt_one_iff.mp hd)
  rwa [hd']

lemma closed (I : Ideal (MvPolynomial σ k)) (hi : I.IsHomogeneous (homogeneousSubmodule σ k))
    (x : MvPolynomial σ k) (h : ∀ n : ℕ, x ∈ idealOfVars σ k ^ n ⊔ I^2) :
    x ∈ I^2 := by
  have hi' : (I^2).IsHomogeneous (homogeneousSubmodule σ k) := by
    rw [pow_two]
    exact hi.mul hi
  rw [mem_iff_homogeneousComponent_mem hi']
  intro n
  obtain ⟨y,hy,z,hz,e⟩ := Submodule.mem_sup.mp (h (n+1))
  rw [← e,map_add]
  have he : homogeneousComponent n y = 0 := by
    ext d
    rw [coeff_homogeneousComponent,coeff_zero]
    split
    · exact (mem_pow_idealOfVars_iff' _ _).mp hy _ (by omega)
    exact rfl
  rw [he,zero_add]
  exact (mem_iff_homogeneousComponent_mem hi' _).mp hz n

end

section
variable {k R B E W A : Type u} [Field k] [CommRing R] [CommRing B] [CommRing E]
  [CommRing W] [CommRing A] [Algebra k B] [Algebra k R] [Algebra k E]
  [Algebra B E] [IsScalarTower k B E]
open TensorProduct
variable {K : Type u} [Field K] [Algebra k K]
variable {P : Type u} [CommRing P] [Algebra k P]
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {σ : Type u}

/-- No finiteness condition on either the variables or the homogeneous ideal is needed. -/
theorem graded (E : Type u) [CommRing E] [Algebra k E] [Algebra B E] [IsScalarTower k B E]
    [Module.FaithfullyFlat B E] [Algebra.FormallySmooth k E] [Algebra.FormallySmooth B E]
    (f : MvPolynomial σ k →ₐ[k] B) (hf : Function.Surjective f)
    (hi : (RingHom.ker f.toRingHom).IsHomogeneous (homogeneousSubmodule σ k)) :
    Algebra.FormallySmooth k B := by
  by_contra hn
  obtain ⟨x,_,hx,h⟩ := infinite_order E f hf hn
  apply hx
  apply closed _ hi
  by_cases he : (idealOfVars σ k).map f.toRingHom = ⊤
  · have ho : 1 ∈ (idealOfVars σ k).map f.toRingHom := by rw [he]; trivial
    obtain ⟨y,hy,hy'⟩ := (Ideal.mem_map_iff_of_surjective f.toRingHom hf).mp ho
    have hm : 1-y ∈ RingHom.ker f.toRingHom := by rw [RingHom.mem_ker,map_sub,map_one,hy',sub_self]
    have h1 := homogeneousComponent_mem_of_mem hi hm 0
    rw [homogeneousComponent_zero,← constantCoeff_eq,map_sub,map_one,(vars_iff y).mp hy,
      sub_zero,map_one] at h1
    rw [(Ideal.eq_top_iff_one _).mpr h1,Ideal.top_pow]
    simp
  apply h _ he
  intro b
  obtain ⟨y,rfl⟩ := hf b
  refine ⟨constantCoeff y,?_⟩
  rw [← f.commutes,← map_sub]
  apply Ideal.mem_map_of_mem f.toRingHom
  rw [vars_iff,map_sub]
  change _ - constantCoeff (C _) = 0
  rw [constantCoeff_C,sub_self]

end

end InfinitesimalDescent

/-!
# Formal smoothness descends through smooth approximations

Credit: @PythonProgrammer77, Codex (GPT-6), for MO 134596.
Uses WikiAdicTest and its dependencies.

In a faithfully flat tower k → B → E with E formally smooth over k
and projective differentials for B over k, assume the following.
For each field point of E, every finitely presented B-algebra mapping
to E has a solution on a smooth B-algebra with a field point over the
same base point. We require neither compatibility of the chosen
solutions nor factorizations of the maps to E.

To test x in a square-zero extension R of B, choose a point annihilating
its annihilator. Any putative failure of detection in the polynomial
presentation of E over R involves only a finite set of equations.
Pass to a smooth solution and lift a standard smooth neighborhood of
its point over R. This lift is flat, so x survives. All products of
the selected equations vanish in the lift, contradicting failure.
This applies to ind-smooth covers under the tower hypotheses.

For schemes this proves the assertion if the given flat surjective
formally smooth cover is locally of finite presentation. Its open
images give a finite subcover over each affine chart of the target,
so this version does not require quasi-compactness of the morphism.
-/

namespace SmoothApproximation
open PointTest KaehlerDifferential Algebra MvPolynomial
universe u
section
variable {k R B E W S : Type u} [Field k] [CommRing R] [CommRing B] [CommRing E]
  [CommRing W] [CommRing S] [Algebra B S] {ι σ : Type}

lemma square_map (π : R →+* B) (hq : RingHom.ker π ^ 2 = ⊥) :
    RingHom.ker (MvPolynomial.map (σ := ι) π) ^ 2 = ⊥ := by
  rw [MvPolynomial.ker_map,← Ideal.map_pow,hq,Ideal.map_bot]

lemma unit_of_square (π : R →+* B) (hs : Function.Surjective π)
    (hq : RingHom.ker π ^ 2 = ⊥) (x : R) (h : IsUnit (π x)) : IsUnit x := by
  obtain ⟨y,hy⟩ := h.exists_right_inv
  obtain ⟨z,rfl⟩ := hs y
  have hh : x*z-1 ∈ RingHom.ker π := by
    rw [RingHom.mem_ker,map_sub,map_mul,hy,map_one,sub_self]
  have hn : IsNilpotent (x*z-1) := by
    refine ⟨2,?_⟩
    have ht := Ideal.pow_mem_pow hh 2
    rwa [hq,Ideal.mem_bot] at ht
  have ht := hn.isUnit_one_add
  rw [add_comm,sub_add_cancel] at ht
  exact isUnit_of_mul_isUnit_left ht

end

section
variable {k R B E W S : Type u} [Field k] [CommRing R] [CommRing B] [CommRing E]
  [CommRing W] [CommRing S] [Algebra B S] {ι σ : Type}

lemma descent_map {T A : Type u} [CommRing T] [CommRing A]
    (a : R →+* T) (b : B →+* A) (q : R →+* B)
    (ha : Function.Surjective a) (hb : Function.Surjective b)
    (hs : Function.Surjective q) (hq : RingHom.ker q ^ 2 = ⊥)
    (he : (RingHom.ker a).map q = RingHom.ker b) :
    ∃ p : T →+* A, Function.Surjective p ∧ RingHom.ker p ^ 2 = ⊥ ∧
      ∀ x, p (a x) = b (q x) := by
  have hh : RingHom.ker a ≤ RingHom.ker (b.comp q) := by
    intro r hr
    exact (show q r ∈ RingHom.ker b by rw [← he]; exact Ideal.mem_map_of_mem q hr)
  let p := RingHom.liftOfSurjective a ha ⟨b.comp q,hh⟩
  have hp (x : R) : p (a x) = b (q x) := RingHom.liftOfSurjective_comp_apply ..
  refine ⟨p,?_,?_,hp⟩
  · intro y
    obtain ⟨z,rfl⟩ := hb y
    obtain ⟨x,rfl⟩ := hs z
    exact ⟨a x,hp x⟩
  have h : RingHom.ker p ≤ (RingHom.ker q).map a := by
    intro z hz
    obtain ⟨r,rfl⟩ := ha z
    rw [RingHom.mem_ker,hp] at hz
    have hm : q r ∈ (RingHom.ker a).map q := by rw [he]; exact hz
    obtain ⟨t,ht,he'⟩ := (Ideal.mem_map_iff_of_surjective q hs).mp hm
    have hh' : r - t ∈ RingHom.ker q := by rw [RingHom.mem_ker,map_sub,he',sub_self]
    have h' := Ideal.mem_map_of_mem a hh'
    rwa [map_sub,RingHom.mem_ker.mp ht,sub_zero] at h'
  apply eq_bot_iff.mpr
  apply (Ideal.pow_right_mono h 2).trans
  rw [← Ideal.map_pow,hq,Ideal.map_bot]

end

section
variable {k R B E W S : Type u} [Field k] [CommRing R] [CommRing B] [CommRing E]
  [CommRing W] [CommRing S] [Algebra B S] {ι σ : Type}

lemma lift_pair [Finite σ] [Algebra R W]
    (π : R →+* B) (hs : Function.Surjective π) (hq : RingHom.ker π ^ 2 = ⊥)
    (P : SubmersivePresentation B S ι σ)
    (Q : PreSubmersivePresentation R W ι σ)
    (hr : ∀ i, MvPolynomial.map π (Q.relation i) = P.relation i)
    (hm : Q.map = P.map) :
    IsUnit Q.jacobian ∧ ∃ p : W →+* S, Function.Surjective p ∧ RingHom.ker p ^ 2 = ⊥ ∧
      ∀ r, p (algebraMap R W r) = algebraMap B S (π r) := by
  classical
  let _ := Fintype.ofFinite σ
  let f := MvPolynomial.map (σ := ι) π
  have he : Q.ker.map f = P.ker := by
    rw [← P.span_range_relation_eq_ker,← Q.span_range_relation_eq_ker,
      Ideal.map_span,← Set.range_comp,show f ∘ Q.relation = P.relation from funext hr]
  obtain ⟨p,hp,hn,h⟩ := descent_map (algebraMap Q.Ring W) (algebraMap P.Ring S) f
    Q.algebraMap_surjective P.algebraMap_surjective (MvPolynomial.map_surjective π hs)
    (square_map π hq) he
  refine ⟨?_,p,hp,hn,?_⟩
  · apply unit_of_square p hp hn
    have hd : f.mapMatrix Q.jacobiMatrix = P.jacobiMatrix := by
      apply Matrix.ext
      intro i j
      change MvPolynomial.map π (Q.jacobiMatrix i j) = _
      rw [Q.jacobiMatrix_apply,P.jacobiMatrix_apply,← pderiv_map,hr,hm]
    rw [Q.jacobian_eq_jacobiMatrix_det,h,RingHom.map_det,hd,
      ← P.jacobian_eq_jacobiMatrix_det]
    exact P.jacobian_isUnit
  intro r
  specialize h (C r)
  rw [show f (C r) = C (π r) from MvPolynomial.map_C _ _,
    Q.algebraMap_apply,P.algebraMap_apply,aeval_C,aeval_C] at h
  exact h

end

section
variable {k R B E W S : Type u} [Field k] [CommRing R] [CommRing B] [CommRing E]
  [CommRing W] [CommRing S] [Algebra B S] {ι σ : Type}

theorem lift_standard (π : R →+* B) (hs : Function.Surjective π)
    (hq : RingHom.ker π ^ 2 = ⊥) (S : Type u) [CommRing S] [Algebra B S]
    [IsStandardSmooth B S] :
    ∃ (W : Type u) (_ : CommRing W) (_ : Algebra R W) (_ : IsStandardSmooth R W)
      (p : W →+* S), Function.Surjective p ∧ RingHom.ker p ^ 2 = ⊥ ∧
      ∀ r, p (algebraMap R W r) = algebraMap B S (π r) := by
  obtain ⟨ι,σ,_,_,⟨P⟩⟩ := IsStandardSmooth.out (R := B) (S := S)
  choose v hv using fun i => MvPolynomial.map_surjective π hs (P.relation i)
  let W := MvPolynomial ι R ⧸ Ideal.span (Set.range v)
  let Q : PreSubmersivePresentation R W ι σ :=
    { __ := Presentation.naive (v := v)
      map := P.map
      map_inj := P.map_inj }
  obtain ⟨hu,p,hp,hn,h⟩ := lift_pair π hs hq P Q hv rfl
  let T : SubmersivePresentation R W ι σ := { __ := Q, jacobian_isUnit := hu }
  exact ⟨W,_,_,T.isStandardSmooth,p,hp,hn,h⟩

end

section
variable {k R B E W S : Type u} [Field k] [CommRing R] [CommRing B] [CommRing E]
  [CommRing W] [CommRing S] [Algebra B S] {ι σ : Type}
open TensorProduct

lemma flat_detect [Algebra R W] [Module.Flat R W] {K : Type u} [Field K]
    (x : R) (a : W →+* K) (h : ∀ r, r*x = 0 → a (algebraMap R W r) = 0) :
    algebraMap R W x ≠ 0 := by
  intro hx
  let f := LinearMap.mulRight R x
  have ht : f.lTensor W (1 ⊗ₜ[R] (1:R)) = 0 := by
    apply (TensorProduct.rid R W).injective
    rw [LinearMap.lTensor_tmul,TensorProduct.rid_tmul,map_zero,Algebra.smul_def,mul_one]
    change algebraMap R W (1*x) = 0
    rwa [one_mul]
  obtain ⟨y,hy⟩ := (Module.Flat.lTensor_exact W (LinearMap.exact_subtype_ker_map f) _).mp ht
  have d (v : W ⊗[R] (LinearMap.ker f)) :
      a (TensorProduct.rid R W ((LinearMap.ker f).subtype.lTensor W v)) = 0 := by
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add z t hz ht => rw [map_add,map_add,map_add,hz,ht,zero_add]
    | tmul w r =>
      rw [LinearMap.lTensor_tmul,TensorProduct.rid_tmul,Algebra.smul_def,map_mul,
        Submodule.subtype_apply,h _ r.property,zero_mul]
  specialize d y
  rw [hy,TensorProduct.rid_tmul,one_smul,map_one] at d
  exact one_ne_zero d

lemma lift_smooth (π : R →+* B) (hs : Function.Surjective π) (hq : RingHom.ker π ^ 2 = ⊥)
    (x : R) [Smooth B S] {K : Type u} [Field K] (a : S →+* K)
    (h : ∀ r, r*x = 0 → a (algebraMap B S (π r)) = 0) :
    ∃ (W U : Type u) (_ : CommRing W) (_ : CommRing U) (i : R →+* W) (j : S →+* U)
      (p : W →+* U), i x ≠ 0 ∧ Function.Surjective p ∧ RingHom.ker p ^ 2 = ⊥ ∧
      ∀ r, p (i r) = j (algebraMap B S (π r)) := by
  have : (RingHom.ker a).IsPrime := RingHom.ker_isPrime _
  obtain ⟨s,hs',hh⟩ := IsSmoothAt.exists_notMem_isStandardSmooth B (RingHom.ker a)
  let U := Localization.Away s
  have hu : IsUnit (a s) := isUnit_iff_ne_zero.mpr hs'
  let b : U →+* K := IsLocalization.Away.lift s hu
  obtain ⟨W,_,_,_,p,hp,hn,e⟩ := lift_standard π hs hq U
  refine ⟨W,U,_,_,algebraMap R W,algebraMap S U,p,?_,hp,hn,fun r =>
    (e r).trans (IsScalarTower.algebraMap_apply B S U (π r))⟩
  apply flat_detect x (b.comp p)
  intro r hr
  rw [RingHom.comp_apply,e,IsScalarTower.algebraMap_apply B S U]
  exact (IsLocalization.Away.lift_eq s hu _).trans (h r hr)

end

section
variable {k R B E W S : Type u} [Field k] [CommRing R] [CommRing B] [CommRing E]
  [CommRing W] [CommRing S] [Algebra B S] {ι σ : Type}
open TensorProduct
variable [Algebra B E]

/-- Only a solution to each finite system on a smooth algebra over the same base point
is needed. We impose no compatibility between these solutions. -/
def Approximate (B E : Type u) [CommRing B] [CommRing E] [Algebra B E] : Prop :=
  ∀ (K : Type u) [Field K] (a : E →+* K) (F : Finset (MvPolynomial E B)),
    (∀ y ∈ F, eval₂Hom (algebraMap B E) id y = 0) →
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra B S) (_ : Smooth B S)
      (b : S →+* K) (v : E → S), (∀ t, b (algebraMap B S t) = a (algebraMap B E t)) ∧
        ∀ y ∈ F, eval₂Hom (algebraMap B S) v y = 0

lemma test (π : R →+* B) (hs : Function.Surjective π) (hq : RingHom.ker π ^ 2 = ⊥)
    (x : R) {K : Type u} [Field K] (a : E →+* K)
    (h : ∀ r, r*x = 0 → a (algebraMap B E (π r)) = 0)
    (ap : Approximate B E) (F : Finset (MvPolynomial E R))
    (hF : ∀ y ∈ F, eval₂Hom ((algebraMap B E).comp π) id y = 0) :
    ∃ (W : Type u) (_ : CommRing W) (t : MvPolynomial E R →+* W),
      t (C x) ≠ 0 ∧ ∀ y ∈ F, ∀ z ∈ F, t y * t z = 0 := by
  classical
  obtain ⟨S,_,_,_,b,v,hb,hv⟩ := ap K a (F.image (MvPolynomial.map π)) (by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    rw [eval₂Hom_map_hom,hF z hz])
  obtain ⟨W,U,_,_,i,j,p,hi,hp,hn,he⟩ :=
    lift_smooth π hs hq x b (fun r hr => (hb _).trans (h r hr))
  choose w hw using fun e => hp (j (v e))
  let t := eval₂Hom i w
  have ht (y) (hy : y ∈ F) : t y ∈ RingHom.ker p := by
    have hu := hv _ (Finset.mem_image_of_mem (MvPolynomial.map π) hy)
    rw [eval₂Hom_map_hom] at hu
    rw [RingHom.mem_ker]
    change p (eval₂Hom i w y) = 0
    rw [map_eval₂Hom,show p.comp i = j.comp ((algebraMap B S).comp π) from RingHom.ext he,
      show (fun e => p (w e)) = fun e => j (v e) from funext hw,← map_eval₂Hom,hu,map_zero]
  refine ⟨W,_,t,?_,?_⟩
  · exact fun e => hi ((eval₂Hom_C i w x).symm.trans e)
  intro y hy z hz
  have hh := Ideal.mul_mem_mul (ht y hy) (ht z hz)
  rwa [← pow_two,hn,Ideal.mem_bot] at hh

end

section
variable {k R B E W S : Type u} [Field k] [CommRing R] [CommRing B] [CommRing E]
  [CommRing W] [CommRing S] [Algebra B S] {ι σ : Type}
open TensorProduct
variable [Algebra B E]
variable [Algebra k B] [Algebra k R]

open scoped Pointwise
lemma nonvanish [Module.FaithfullyFlat B E] (π : R →ₐ[k] B)
    (hs : Function.Surjective π) (hq : RingHom.ker π.toRingHom ^ 2 = ⊥)
    (x : R) (hx : x ≠ 0) (ap : Approximate B E) :
    C x ∉ RingHom.ker (eval₂Hom ((algebraMap B E).comp π.toRingHom) (id : E → E)) ^ 2 := by
  obtain ⟨m,hm,h⟩ := find_point (E := E) π hs hq x hx
  let K := E ⧸ m
  let _ : Field K := Ideal.Quotient.field m
  intro e
  obtain ⟨F,hF,hf⟩ := ProjectiveDescent.finite_square _ _ e
  obtain ⟨W,_,t,ht,ht'⟩ := test π.toRingHom hs hq x (Ideal.Quotient.mk m)
    (fun r hr => Ideal.Quotient.eq_zero_iff_mem.mpr (h r hr)) ap F hF
  apply ht
  have h' := Ideal.mem_map_of_mem t hf
  rw [Ideal.map_pow,Ideal.map_span,pow_two,Ideal.span_mul_span] at h'
  have hh : (t '' (↑F : Set (MvPolynomial E R))) * (t '' (↑F : Set (MvPolynomial E R))) ⊆
      (↑(⊥ : Ideal W) : Set W) := by
    rintro _ ⟨_,⟨y,hy,rfl⟩,_,⟨z,hz,rfl⟩,rfl⟩
    exact ht' y hy z hz
  exact (Ideal.span_le.mpr hh) h'

end

section
variable {k R B E W S : Type u} [Field k] [CommRing R] [CommRing B] [CommRing E]
  [CommRing W] [CommRing S] [Algebra B S] {ι σ : Type}
open TensorProduct
variable [Algebra B E]
variable [Algebra k B] [Algebra k R] [Algebra k E] [IsScalarTower k B E]

lemma witness [Module.FaithfullyFlat B E] [FormallySmooth k E] (π : R →ₐ[k] B)
    (hs : Function.Surjective π) (hq : RingHom.ker π.toRingHom ^ 2 = ⊥)
    (x : R) (hx : x ≠ 0) (ap : Approximate B E) :
    Nonempty (Witness π x) := by
  let d := (algebraMap B E).comp π.toRingHom
  let g : MvPolynomial E R →ₐ[k] E :=
    { __ := eval₂Hom d id
      commutes' := fun c => by
        change eval₂Hom d id (algebraMap k (MvPolynomial E R) c) = algebraMap k E c
        rw [IsScalarTower.algebraMap_apply k R (MvPolynomial E R)]
        change eval₂Hom d id (C _) = _
        rw [eval₂Hom_C]
        change algebraMap B E (π (algebraMap k R c)) = _
        rw [π.commutes,← IsScalarTower.algebraMap_apply] }
  have hg : Function.Surjective g := fun y => ⟨X y,eval₂Hom_X' _ _ _⟩
  let I := RingHom.ker g.toRingHom
  let W := MvPolynomial E R ⧸ I^2
  let p := g.kerSquareLift
  have hp : Function.Surjective p := Ideal.Quotient.lift_surjective_of_surjective _ _ hg
  have hn : RingHom.ker p.toRingHom ^ 2 = ⊥ := by
    unfold p
    rw [AlgHom.ker_kerSquareLift,Ideal.cotangentIdeal_square]
  let v := FormallySmooth.liftOfSurjective (AlgHom.id k E) p hp
    (show IsNilpotent (RingHom.ker p.toRingHom) from ⟨2,hn.trans bot_eq_zero⟩)
  have he : p.comp v = AlgHom.id k E := FormallySmooth.comp_liftOfSurjective ..
  let w := v.comp (IsScalarTower.toAlgHom k B E)
  let j : R →ₐ[k] W := (Ideal.Quotient.mkₐ k (I^2)).comp
    (IsScalarTower.toAlgHom k R (MvPolynomial E R))
  refine ⟨⟨W,E,j.toRingHom,algebraMap B E,p.toRingHom,w.toRingHom,
    mt Ideal.Quotient.eq_zero_iff_mem.mp (nonvanish π hs hq x hx ap),hp,hn,?_,?_,?_⟩⟩
  · exact RingHom.ext fun r => ((g.kerSquareLift_mk (C r)).trans (eval₂Hom_C d id r)).symm
  · exact RingHom.ext fun b => DFunLike.congr_fun he (algebraMap B E b)
  exact RingHom.ext fun c => (w.commutes c).trans (j.commutes c).symm

theorem descend [Module.FaithfullyFlat B E] [FormallySmooth k E]
    [Module.Projective B Ω[B⁄k]] (ap : Approximate B E) :
    FormallySmooth k B :=
  sufficient (fun _ _ _ π hs hq x hx => witness π hs hq x hx ap)

theorem tower (k : Type u) [Field k] [Algebra k B] [Algebra k E] [IsScalarTower k B E]
    [Module.FaithfullyFlat B E] [FormallySmooth k E] [FormallySmooth B E]
    (ap : Approximate B E) : FormallySmooth k B := by
  have := ProjectiveDescent.differential k B E
  exact descend ap

end

section
variable {k R B E W S : Type u} [Field k] [CommRing R] [CommRing B] [CommRing E]
  [CommRing W] [CommRing S] [Algebra B S] {ι σ : Type}
open TensorProduct
variable [Algebra B E]
variable [Algebra k B] [Algebra k R] [Algebra k E] [IsScalarTower k B E]

/-- For finitely presented algebras mapping to the cover, only existence of
a smooth solution over each base point is needed. -/
def Solutions (B E : Type u) [CommRing B] [CommRing E] [Algebra B E] : Prop :=
  ∀ (K : Type u) [Field K] (a : E →+* K)
    (T : Type u) [CommRing T] [Algebra B T] [FinitePresentation B T], (T →ₐ[B] E) →
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra B S) (_ : Smooth B S)
      (b : S →+* K), (∀ t, b (algebraMap B S t) = a (algebraMap B E t)) ∧ Nonempty (T →ₐ[B] S)

theorem approximate_of_solutions (hs : Solutions B E) : Approximate B E := by
  classical
  intro K _ a F hF
  let L := F.biUnion MvPolynomial.vars
  let ι := ↥L
  let j : ι → E := Subtype.val
  have he (y : F) : ∃ q : MvPolynomial ι B, rename j q = y.val := by
    apply exists_rename_eq_of_vars_subset_range _ _ Subtype.val_injective
    intro x hx
    exact ⟨⟨x,Finset.mem_biUnion.mpr ⟨y,y.property,hx⟩⟩,rfl⟩
  choose p hp using he
  let I := Ideal.span (Set.range p)
  let T := MvPolynomial ι B ⧸ I
  have hi : I ≤ RingHom.ker (aeval j : MvPolynomial ι B →ₐ[B] E) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨y,rfl⟩
    have hy := hF _ y.property
    rw [← hp y,eval₂Hom_rename] at hy
    exact hy
  have hfg : I.FG := ⟨Finset.univ.image p,by simp [I]⟩
  have : FinitePresentation B T := FinitePresentation.quotient hfg
  obtain ⟨S,_,_,_,b,hb,⟨v⟩⟩ := hs K a T (Ideal.Quotient.liftₐ I (aeval j) (fun _ h => hi h))
  let g := v.comp (Ideal.Quotient.mkₐ B I)
  let w : E → S := fun e => if h : e ∈ L then g (X ⟨e,h⟩) else 0
  refine ⟨S,_,_,inferInstance,b,w,hb,?_⟩
  intro y hy
  let z : F := ⟨y,hy⟩
  have hv : aeval (w ∘ j) = g := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [aeval_X,Function.comp_apply]
    exact dif_pos i.property
  rw [show y = _ from (hp z).symm,eval₂Hom_rename,← aeval_eq_eval₂Hom,hv]
  change v (Ideal.Quotient.mk I (p z)) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr (show p z ∈ I from
    Ideal.subset_span (Set.mem_range_self z)),map_zero]

end

section
variable {k R B E W S : Type u} [Field k] [CommRing R] [CommRing B] [CommRing E]
  [CommRing W] [CommRing S] [Algebra B S] {ι σ : Type}
open TensorProduct
variable [Algebra B E]
variable [Algebra k B] [Algebra k R] [Algebra k E] [IsScalarTower k B E]

theorem of_factorization (k : Type u) [Field k] [Algebra k B] [Algebra k E]
    [IsScalarTower k B E] [Module.FaithfullyFlat B E] [FormallySmooth k E] [FormallySmooth B E]
    (h : ∀ (T : Type u) [CommRing T] [Algebra B T] [FinitePresentation B T], (T →ₐ[B] E) →
      ∃ (S : Type u) (_ : CommRing S) (_ : Algebra B S) (_ : Smooth B S),
         Nonempty (T →ₐ[B] S) ∧ Nonempty (S →ₐ[B] E)) : FormallySmooth k B := by
  apply tower k (E := E)
  apply approximate_of_solutions
  intro K _ a T _ _ _ f
  obtain ⟨S,_,_,_,v,⟨b⟩⟩ := h T f
  exact ⟨S,_,_,inferInstance,a.comp b.toRingHom,fun t => congrArg a (b.commutes t),v⟩

theorem smooth_cover (k B E : Type u) [Field k] [CommRing B] [CommRing E]
    [Algebra k B] [Algebra B E] [Algebra k E] [IsScalarTower k B E]
    [Module.FaithfullyFlat B E] [FormallySmooth k E] [Smooth B E] :
    FormallySmooth k B :=
  of_factorization k (E := E) fun _ _ _ _ f => ⟨E,_,_,inferInstance,⟨f⟩,⟨AlgHom.id B E⟩⟩

end

end SmoothApproximation

/-! # Locally finitely presented covers -/
namespace SmoothApproximation
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.S_mo_134596 SmoothCharts
universe u
section
lemma finite_smooth_cover {A B : CommRingCat.{u}} {ι : Type u} [Finite ι] (s : A ⟶ B)
    (C : ι → CommRingCat.{u}) (f : ∀ i, B ⟶ C i)
    (h₀ : ∀ i, Flat (Spec.map (f i)))
    (hfp : ∀ i, LocallyOfFinitePresentation (Spec.map (f i)))
    (h₁ : ∀ x : Spec B, ∃ i, ∃ y : Spec (C i), Spec.map (f i) y = x)
    (h₂ : ∀ i, FormallySmooth (Spec.map (f i)))
    (h₃ : ∀ i, FormallySmooth (Spec.map (f i) ≫ Spec.map s)) :
    let _ := s.hom.toAlgebra
    ∃ (D : Type u) (_ : CommRing D) (_ : Algebra B D) (_ : Algebra A D),
      IsScalarTower A B D ∧ Module.FaithfullyFlat B D ∧
      Algebra.Smooth B D ∧ Algebra.FormallySmooth A D := by
  intro a
  let _ (i) : Algebra B (C i) := (f i).hom.toAlgebra
  let _ (i) : Algebra A (C i) := (s ≫ f i).hom.toAlgebra
  let _ (i) : IsScalarTower A B (C i) := IsScalarTower.of_algebraMap_eq' rfl
  have hf (i) : Module.Flat B (C i) :=
    RingHom.flat_algebraMap_iff.mp ((HasRingHomProperty.Spec_iff (P := @Flat)).mp (h₀ i))
  have hfin (i) : Algebra.FinitePresentation B (C i) :=
    RingHom.finitePresentation_algebraMap.mp ((LocallyOfFinitePresentation.SpecMap_iff _).mp (hfp i))
  refine ⟨(∀ i, C i),inferInstance,inferInstance,inferInstance,inferInstance,
    pi_ff (fun i => C i) h₁,?_,?_⟩
  · refine ⟨?_,inferInstance⟩
    apply (Algebra.FormallySmooth.pi_iff (fun i => C i)).mpr
    intro i
    exact RingHom.formallySmooth_algebraMap.mp ((spec_criterion _).mp (h₂ i))
  · apply (Algebra.FormallySmooth.pi_iff (fun i => C i)).mpr
    intro i
    exact RingHom.formallySmooth_algebraMap.mp ((spec_criterion (s ≫ f i)).mp
      (by rw [Spec.map_comp];exact h₃ i))

end

section
lemma smooth_affine_base {A B : CommRingCat.{u}} {X : Scheme.{u}} (s : A ⟶ B)
    (f : X ⟶ Spec B) [Flat f] [Surjective f] [LocallyOfFinitePresentation f]
    (hf : FormallySmooth f) (hs : FormallySmooth (f ≫ Spec.map s)) :
    let _ := s.hom.toAlgebra
    ∃ (D : Type u) (_ : CommRing D) (_ : Algebra B D) (_ : Algebra A D),
      IsScalarTower A B D ∧ Module.FaithfullyFlat B D ∧
      Algebra.Smooth B D ∧ Algebra.FormallySmooth A D := by
  have h (x : Spec B) : ∃ (C : CommRingCat.{u}) (t : Spec C ⟶ X),
      IsOpenImmersion t ∧ x ∈ Set.range ⇑(t ≫ f) := by
    obtain ⟨y,rfl⟩ := f.surjective x
    let U := X.affineCover
    obtain ⟨i,z,rfl⟩ := U.exists_eq y
    refine ⟨Γ(U.X i, ⊤),(U.X i).isoSpec.inv ≫ U.f i,inferInstance,
      (U.X i).isoSpec.hom z,?_⟩
    rw [Scheme.Hom.comp_apply]
    exact congrArg f (by rw [← Scheme.Hom.comp_apply,Iso.hom_inv_id_assoc] :
      ((U.X i).isoSpec.inv ≫ U.f i) ((U.X i).isoSpec.hom z) = U.f i z)
  choose C t ht hc using h
  obtain ⟨I,hI⟩ := CompactSpace.elim_nhds_subcover (fun z => Set.range ⇑(t z ≫ f))
    (fun z => (t z ≫ f).isOpenMap.isOpen_range.mem_nhds (hc z))
  let g (i : I) := Spec.preimage (t i ≫ f)
  have hg (i) : Spec.map (g i) = t i ≫ f := Spec.map_preimage _
  apply finite_smooth_cover s (fun i : I => C i) g
  · intro i; rw [hg]; infer_instance
  · intro i; rw [hg]; infer_instance
  · intro x
    have hx : x ∈ ⋃ z ∈ I, Set.range ⇑(t z ≫ f) := by rw [hI];trivial
    obtain ⟨i,hi,hy⟩ := Set.mem_iUnion₂.mp hx
    refine ⟨⟨i,hi⟩,?_⟩
    rw [hg]
    exact hy
  · exact fun i => by rw [hg];exact fs_comp (fs_open _) hf
  · exact fun i => by rw [hg,Category.assoc];exact fs_comp (fs_open _) hs

end

section
theorem scheme {k : Type u} [Field k] {X Y : Scheme.{u}}
    (s : Y ⟶ Spec (CommRingCat.of k))
    (f : X ⟶ Y) [Flat f] [Surjective f] [LocallyOfFinitePresentation f]
    (hf : FormallySmooth f) (hs : FormallySmooth (f ≫ s)) :
    FormallySmooth s := by
  apply LocalCharts.local_to_global s
  intro B j hj
  let b := Spec.preimage (j ≫ s)
  let _ : Algebra k B := b.hom.toAlgebra
  obtain ⟨C,hC,bc,kc,ht,hff,h₁,h₂⟩ := smooth_affine_base b (pullback.snd f j) (fs_pull hf _)
    (by
      unfold b
      rw [Spec.map_preimage,← Category.assoc,← pullback.condition,Category.assoc]
      exact fs_comp (fs_open _) hs)
  have H : FormallySmooth (Spec.map b) := to_scheme (smooth_cover k B C)
  rwa [show Spec.map b = _ from Spec.map_preimage _] at H

end

end SmoothApproximation

/-!
# Finite covers and algebraization of a finite system

Credit: @PythonProgrammer77, Codex (GPT-6), for MO 134596.
Uses WikiSmoothApproximation and its dependencies.

A finite flat formally smooth surjection suffices for descent, even
without a finite presentation assumption on the morphism. Work over
a local base, where a finite flat module is free. This makes the
base change smooth. Formal smoothness of every maximal localization
and projective differentials then give global formal smoothness.

In the countable local problem over an algebraically closed field,
failure of descent would give a finitely presented B-algebra T with
maps to E, to the completion of B and to every quotient of B by a
positive power of the maximal ideal, but no B-algebra map to B.
Indeed a rational point of E lifts to all those targets. If every
such system had a solution on B, the smooth approximation criterion
would apply with the smooth algebra B itself.

FiniteDescent.iff_residual and reduction express this remaining
case in the original universes. The local problem is still open.
-/

namespace FiniteDescent
open PointTest KaehlerDifferential TensorProduct
universe u
section
variable {k R B E W S : Type u} [Field k] [CommRing R] [CommRing B] [CommRing E]
  [Algebra k B] [Algebra k R]

theorem of_localizations [Module.Projective B Ω[B⁄k]]
    (h : ∀ m : Ideal B, ∀ [m.IsMaximal], Algebra.FormallySmooth k (Localization.AtPrime m)) :
    Algebra.FormallySmooth k B := by
  apply sufficient
  intro R _ _ π hs hq x hx
  let I : Ideal R := LinearMap.ker (LinearMap.mulRight R x)
  have hi : I.map π.toRingHom ≠ ⊤ := by
    intro he
    have ho : 1 ∈ I.map π.toRingHom := by rw [he];trivial
    obtain ⟨r,hr,hr'⟩ := (Ideal.mem_map_iff_of_surjective _ hs).mp ho
    have hm : 1-r ∈ RingHom.ker π.toRingHom := by rw [RingHom.mem_ker,map_sub,map_one,show π.toRingHom r = 1 from hr',sub_self]
    have hh := Ideal.pow_mem_pow hm 2
    rw [hq,Ideal.mem_bot] at hh
    have hv : (1-r)*x=x := by rw [sub_mul,one_mul,show r*x=0 from hr,sub_zero]
    exact hx (by calc
      x = (1-r)*((1-r)*x) := by rw [hv,hv]
      _ = 0 := by rw [← mul_assoc,← pow_two,hh,zero_mul])
  obtain ⟨m,hm,hmi⟩ := Ideal.exists_le_maximal _ hi
  have := h m
  let P := m.comap π.toRingHom
  have : P.IsPrime := Ideal.comap_isPrime _ m
  obtain ⟨q,v,hq',hn,hh,hv⟩ := along_prime π hs hq P m (fun _ => Iff.rfl)
  let W := Localization.AtPrime P
  let A := Localization.AtPrime m
  refine ⟨⟨W,A,algebraMap R W,algebraMap B A,q,v.toRingHom,?_,hq',hn,?_,?_,?_⟩⟩
  · intro e
    obtain ⟨s,hs⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl _ _).mp e
    exact s.property (hmi (Ideal.mem_map_of_mem π.toRingHom (show s.val ∈ I from hs)))
  · exact RingHom.ext fun r => (hh r).symm
  · exact RingHom.ext hv
  exact RingHom.ext fun c => (v.commutes c).trans (IsScalarTower.algebraMap_apply k R W c)

end

section
variable {k R B E W S : Type u} [Field k] [CommRing R] [CommRing B] [CommRing E]
  [Algebra k B] [Algebra k R]
variable [Algebra k E] [Algebra B E] [IsScalarTower k B E]

theorem stalkwise (k B E : Type u) [Field k] [CommRing B] [CommRing E]
    [Algebra k B] [Algebra k E] [Algebra B E] [IsScalarTower k B E]
    [Module.FaithfullyFlat B E] [Algebra.FormallySmooth k E] [Algebra.FormallySmooth B E]
    (hp : ∀ m : Ideal B, ∀ [m.IsMaximal], Algebra.FinitePresentation
      (Localization.AtPrime m) ((Localization.AtPrime m) ⊗[B] E)) :
    Algebra.FormallySmooth k B := by
  have := ProjectiveDescent.differential k B E
  apply of_localizations
  intro m hm
  let A := Localization.AtPrime m
  let D := A ⊗[B] E
  let _ := Algebra.TensorProduct.rightAlgebra (R := B) (A := A) (B := E)
  have : Algebra.FinitePresentation A D := hp m
  have : Algebra.Smooth A D := ⟨inferInstance,inferInstance⟩
  have : Algebra.FormallySmooth E D :=
    Algebra.FormallySmooth.of_isLocalization (Algebra.algebraMapSubmonoid E m.primeCompl)
  have : IsScalarTower k E D := IsScalarTower.of_algebraMap_eq (by
    intro c
    rw [IsScalarTower.algebraMap_apply k B D,IsScalarTower.algebraMap_apply k B E,
      ← IsScalarTower.algebraMap_apply B E D])
  have : Algebra.FormallySmooth k D := Algebra.FormallySmooth.comp k E D
  exact SmoothApproximation.smooth_cover k A D

theorem finite (k B E : Type u) [Field k] [CommRing B] [CommRing E]
    [Algebra k B] [Algebra k E] [Algebra B E] [IsScalarTower k B E]
    [Module.FaithfullyFlat B E] [Algebra.FormallySmooth k E] [Algebra.FormallySmooth B E]
    [Module.Finite B E] : Algebra.FormallySmooth k B := by
  apply stalkwise k B E
  intro m hm
  let A := Localization.AtPrime m
  let D := A ⊗[B] E
  have : Module.Free A D := Module.free_of_flat_of_isLocalRing
  have : Module.FinitePresentation A D := Module.finitePresentation_of_projective _ _
  exact Algebra.FinitePresentation.of_finitePresentation A D

end

section
variable {k R B E W S : Type u} [Field k] [CommRing R] [CommRing B] [CommRing E]
  [Algebra k B] [Algebra k R]
variable [Algebra k E] [Algebra B E] [IsScalarTower k B E]

open SmoothApproximation IsLocalRing
/-- All finitely presented systems realized on E have solutions on B. -/
def Realized (B E : Type u) [CommRing B] [CommRing E] [Algebra B E] : Prop :=
  ∀ (T : Type u) [CommRing T] [Algebra B T] [Algebra.FinitePresentation B T],
    (T →ₐ[B] E) → Nonempty (T →ₐ[B] B)

theorem smooth_of_realized [Module.FaithfullyFlat B E] [Algebra.FormallySmooth k E]
    [Algebra.FormallySmooth B E] (h : Realized B E) : Algebra.FormallySmooth k B := by
  apply of_factorization k (E := E)
  intro T _ _ _ f
  exact ⟨B,_,_,inferInstance,h T f,⟨Algebra.ofId B E⟩⟩

lemma residue [IsLocalRing B] (p : E →ₐ[k] k) :
    Nonempty (E →ₐ[B] B ⧸ maximalIdeal B) := by
  apply InfinitesimalDescent.residue_section p
  intro b hb
  change ¬ IsUnit b
  intro hu
  exact (hu.map (p.toRingHom.comp (algebraMap B E))).ne_zero hb

theorem finite_gap [IsLocalRing B] [Module.FaithfullyFlat B E] [Algebra.FormallySmooth k E]
    [Algebra.FormallySmooth B E] (p : E →ₐ[k] k) (hf : ¬ Algebra.FormallySmooth k B) :
    ∃ (T : Type u) (_ : CommRing T) (_ : Algebra B T) (_ : Algebra.FinitePresentation B T),
      Nonempty (T →ₐ[B] E) ∧ Nonempty (T →ₐ[B] AdicCompletion (maximalIdeal B) B) ∧
      (∀ n : ℕ, 0 < n → Nonempty (T →ₐ[B] B ⧸ (maximalIdeal B)^n)) ∧
      ¬ Nonempty (T →ₐ[B] B) := by
  have h : ¬ Realized B E := fun h => hf (smooth_of_realized h)
  unfold Realized at h
  push Not at h
  obtain ⟨T,_,_,_,f,hn⟩ := h
  obtain ⟨v⟩ := residue (B := B) p
  obtain ⟨w,_⟩ := Algebra.FormallySmooth.exists_adicCompletionEvalOneₐ_comp_eq v
  refine ⟨T,_,_,inferInstance,⟨f⟩,⟨w.comp f⟩,?_,fun z => z.elim hn.false⟩
  intro n hpos
  obtain ⟨u⟩ := InfinitesimalDescent.power_section _ v n hpos
  exact ⟨u.comp f⟩

end

section
variable {k R B E W S : Type u} [Field k] [CommRing R] [CommRing B] [CommRing E]
  [Algebra k B] [Algebra k R]
variable [Algebra k E] [Algebra B E] [IsScalarTower k B E]

open IsLocalRing

theorem complete [IsLocalRing B] [Module.FaithfullyFlat B E] [Algebra.FormallySmooth k E]
    [Algebra.FormallySmooth B E] [IsAdicComplete (maximalIdeal B) B] (p : E →ₐ[k] k) :
    Algebra.FormallySmooth k B := by
  obtain ⟨w⟩ := residue (B := B) p
  obtain ⟨v,_⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete w
  exact smooth_of_realized (E := E) fun _ _ _ _ f => ⟨v.comp f⟩

theorem approximation [IsLocalRing B] [Module.FaithfullyFlat B E] [Algebra.FormallySmooth k E]
    [Algebra.FormallySmooth B E] (p : E →ₐ[k] k)
    (h : ∀ (T : Type u) [CommRing T] [Algebra B T] [Algebra.FinitePresentation B T],
      (T →ₐ[B] AdicCompletion (maximalIdeal B) B) → Nonempty (T →ₐ[B] B)) :
    Algebra.FormallySmooth k B := by
  by_contra hf
  obtain ⟨T,_,_,_,_,⟨g⟩,_,hn⟩ := finite_gap p hf
  exact hn (h T g)

def Residual : Prop :=
  ∀ (K B E : Type) [Field K] [IsAlgClosed K] [CommRing B] [CommRing E]
    [Countable K] [Countable B] [Countable E] [IsLocalRing B] [IsLocalRing E]
    [Algebra K B] [Algebra B E] [Algebra K E] [IsScalarTower K B E]
    [IsLocalHom (algebraMap B E)] [Module.FaithfullyFlat B E]
    [Algebra.FormallySmooth K E] [Algebra.FormallySmooth B E],
    ∀ p : E →ₐ[K] K, IsLocalHom p →
    ¬ Algebra.FinitePresentation B E →
    ¬ IsAdicComplete (maximalIdeal B) B →
    ∀ (T : Type) [CommRing T] [Algebra B T] [Algebra.FinitePresentation B T],
    (T →ₐ[B] E) → (T →ₐ[B] AdicCompletion (maximalIdeal B) B) →
    (∀ n : ℕ, 0 < n → Nonempty (T →ₐ[B] B ⧸ (maximalIdeal B)^n)) →
    (¬ Nonempty (T →ₐ[B] B)) → Algebra.FormallySmooth K B

lemma residual_iff : Residual ↔ PointTest.LocalStatement := by
  constructor
  · intro h K B E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p hp
    by_contra hf
    have hn : ¬ Algebra.FinitePresentation B E := by
      intro hfin
      have : Algebra.Smooth B E := ⟨inferInstance,hfin⟩
      exact hf (SmoothApproximation.smooth_cover K B E)
    have hc : ¬ IsAdicComplete (maximalIdeal B) B := fun _ => hf (complete p)
    obtain ⟨T,_,_,_,⟨f⟩,⟨v⟩,hh,hu⟩ := finite_gap p hf
    exact hf (h K B E p hp hn hc T f v hh hu)
  intro h K B E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p hp _ _ T _ _ _ _ _ _ _
  exact h K B E p hp

theorem iff_residual : (type_of% @OMA.S_mo_134596.main.{0}) ↔ Residual :=
  PointTest.local_iff.trans residual_iff.symm

theorem reduction (h : Residual) : type_of% @OMA.S_mo_134596.main.{u} :=
  PointTest.reduction (residual_iff.mp h)

end

end FiniteDescent

/-! # Finite scheme covers -/
namespace FiniteDescent
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry OMA.S_mo_134596 SmoothCharts
universe u
section
lemma finite_base {k : Type u} [Field k] {B : CommRingCat.{u}} {X : Scheme.{u}}
    (s : CommRingCat.of k ⟶ B)
    (f : X ⟶ Spec B) [Flat f] [Surjective f] [IsFinite f]
    (hf : FormallySmooth f) (hs : FormallySmooth (f ≫ Spec.map s)) :
    FormallySmooth (Spec.map s) := by
  have : IsAffine X := isAffine_of_isAffineHom f
  let C := Γ(X, ⊤)
  let t : Spec C ⟶ X := X.isoSpec.inv
  have : IsIso t := inferInstanceAs (IsIso X.isoSpec.inv)
  let g := Spec.preimage (t ≫ f)
  have hg : Spec.map g = t ≫ f := Spec.map_preimage _
  let _ : Algebra k B := s.hom.toAlgebra
  let _ : Algebra B C := g.hom.toAlgebra
  let _ : Algebra k C := (s ≫ g).hom.toAlgebra
  have : IsScalarTower k B C := IsScalarTower.of_algebraMap_eq' rfl
  have : Module.FaithfullyFlat B C := by
    apply RingHom.faithfullyFlat_algebraMap_iff.mp
    apply RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mpr
    have h₁ : Flat (Spec.map g) := by rw [hg];infer_instance
    have h₂ : Surjective (Spec.map g) := by rw [hg];infer_instance
    exact ⟨(HasRingHomProperty.Spec_iff (P := @Flat)).mp h₁, (Spec.map g).surjective⟩
  have : Module.Finite B C := RingHom.finite_algebraMap.mp
    ((IsFinite.SpecMap_iff g).mp (by rw [hg];infer_instance))
  have : Algebra.FormallySmooth B C := RingHom.formallySmooth_algebraMap.mp
    ((spec_criterion g).mp (by rw [hg];exact fs_comp (fs_open _) hf))
  have : Algebra.FormallySmooth k C := RingHom.formallySmooth_algebraMap.mp
    ((spec_criterion (s ≫ g)).mp (by
      rw [Spec.map_comp,hg,Category.assoc];exact fs_comp (fs_open _) hs))
  exact to_scheme (finite k B C)

end

section
theorem scheme {k : Type u} [Field k] {X Y : Scheme.{u}}
    (s : Y ⟶ Spec (CommRingCat.of k))
    (f : X ⟶ Y) [Flat f] [Surjective f] [IsFinite f]
    (hf : FormallySmooth f) (hs : FormallySmooth (f ≫ s)) :
    FormallySmooth s := by
  apply LocalCharts.local_to_global s
  intro B j hj
  let b := Spec.preimage (j ≫ s)
  have H := finite_base (k := k) b (pullback.snd f j) (fs_pull hf _)
    (by
      unfold b
      rw [Spec.map_preimage,← Category.assoc,← pullback.condition,Category.assoc]
      exact fs_comp (fs_open _) hs)
  rwa [show Spec.map b = _ from Spec.map_preimage _] at H

end

end FiniteDescent
