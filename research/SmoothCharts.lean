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
