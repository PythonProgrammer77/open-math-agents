import Mathlib

/-!
# A tensor incidence criterion for the commutator determinant

MathOverflow 128108, J. M. Landsberg.  Work with V = ℂ^N and a frame indexed
by I.  Tensor coordinates are T a b c, with a the extra vector index, b the
output index and c the input index of an endomorphism.  All trace pairings
are bilinear.  No Hermitian structure is used.
-/

noncomputable section

namespace MO128108
open Matrix

variable {N I : Type} [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I]
abbrev Mat (N : Type) := Matrix N N ℂ
abbrev Tensor (N : Type) := N → Mat N

/-- Exchange the two copies of V in V ⊗ V ⊗ V*. -/
def swapV (T : Tensor N) : Tensor N := fun a => Matrix.of fun b c => T b a c

omit [Fintype N] [DecidableEq N] in
theorem swapV_involutive : Function.Involutive (swapV (N := N)) := by
  intro T
  rfl

/-- F = ℂ·1 + E. -/
def extendPlane (E : Submodule ℂ (Mat N)) : Submodule ℂ (Mat N) :=
  Submodule.span ℂ {(1 : Mat N)} ⊔ E

/-- A nonzero tensor in F ⊗ V whose flip lies in the trace annihilator
of F tensored with V. This predicate does not use the chosen frame. -/
def incident (F : Submodule ℂ (Mat N)) : Prop :=
  ∃ T : Tensor N, T ≠ 0 ∧ (∀ a, T a ∈ F) ∧
    ∀ a, ∀ Y ∈ F, Matrix.trace (swapV T a * Y) = 0

variable (X : I → Mat N)

/-- The actual scalar matrix of size (card I)(card N). -/
def blocks : Matrix (I × N) (I × N) ℂ :=
  Matrix.of fun p q => (X p.1 * X q.1 - X q.1 * X p.1) p.2 q.2

def pack (u : N → ℂ) (v : I × N → ℂ) : Tensor N :=
  fun a => u a • (1 : Mat N) + ∑ j, v (j,a) • X j

def actionSum (v : I × N → ℂ) : N → ℂ :=
  ∑ j, X j *ᵥ (fun a => v (j,a))

def liftTensor (v : I × N → ℂ) : Tensor N := pack X (-actionSum X v) v

omit [DecidableEq N] in
theorem pair_swap (T : Tensor N) (Y : Mat N) (c : N) :
    (swapV T c * Y).trace = ∑ a, (T a * Y) c a := by
  simp only [trace, diag_apply, Matrix.mul_apply, swapV, Matrix.of_apply]

omit [DecidableEq I] in
theorem pair_pack (u : N → ℂ) (v : I × N → ℂ) (Y : Mat N) (c : N) :
    (swapV (pack X u v) c * Y).trace =
      (Y *ᵥ u) c + ∑ j, ((X j * Y) *ᵥ (fun a => v (j,a))) c := by
  rw [pair_swap]
  simp only [pack, Matrix.add_mul, Matrix.sum_mul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    Finset.sum_add_distrib, Matrix.mulVec_apply, dotProduct, Matrix.row_apply]
  congr 1
  · apply Fintype.sum_congr
    intro a
    exact mul_comm _ _
  · rw [Finset.sum_comm]
    apply Fintype.sum_congr
    intro j
    apply Fintype.sum_congr
    intro a
    exact mul_comm _ _

omit [DecidableEq I] in
theorem pair_one (u : N → ℂ) (v : I × N → ℂ) (c : N) :
    (swapV (pack X u v) c * 1).trace = u c + actionSum X v c := by
  rw [pair_pack, Matrix.one_mulVec]
  simp only [actionSum, Matrix.mul_one, Finset.sum_apply]

omit [DecidableEq I] in
theorem pair_lift (v : I × N → ℂ) (i : I) (c : N) :
    (swapV (liftTensor X v) c * X i).trace = -((blocks X *ᵥ v) (i,c)) := by
  rw [liftTensor, pair_pack, Matrix.mulVec_neg, actionSum, Matrix.mulVec_sum]
  simp only [Matrix.mulVec_mulVec, Pi.neg_apply, Finset.sum_apply, Matrix.mulVec_apply,
    dotProduct, Matrix.row_apply, blocks, Matrix.of_apply, Fintype.sum_prod_type,
    Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]
  ring

omit [DecidableEq I] in
theorem extend_iff (Y : Mat N) :
    Y ∈ extendPlane (Submodule.span ℂ (Set.range X)) ↔
    ∃ (s : ℂ) (r : I → ℂ), s • (1 : Mat N) + ∑ i, r i • X i = Y := by
  rw [extendPlane, Submodule.mem_sup]
  constructor
  · rintro ⟨A,hA,B,hB,rfl⟩
    obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hA
    obtain ⟨r,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hB
    exact ⟨s,r,rfl⟩
  · rintro ⟨s,r,rfl⟩
    exact ⟨_,Submodule.mem_span_singleton.mpr ⟨s,rfl⟩,_,
      (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨r,rfl⟩,rfl⟩

/-- This is (F ⊗ V) ∩ τ(Fᗮ ⊗ V), with the bilinear trace pairing. -/
def meeting (F : Submodule ℂ (Mat N)) : Submodule ℂ (Tensor N) where
  carrier := {T | (∀ a, T a ∈ F) ∧ ∀ a, ∀ Y ∈ F, (swapV T a * Y).trace = 0}
  zero_mem' := by
    refine ⟨fun _ => F.zero_mem, ?_⟩
    intro a Y _
    change ((0 : Mat N) * Y).trace = 0
    simp
  add_mem' := by
    intro S T hS hT
    refine ⟨fun a => F.add_mem (hS.1 a) (hT.1 a), ?_⟩
    intro a Y hY
    change ((swapV S a + swapV T a) * Y).trace = 0
    rw [Matrix.add_mul, trace_add, hS.2 a Y hY, hT.2 a Y hY, add_zero]
  smul_mem' := by
    intro s S hS
    refine ⟨fun a => F.smul_mem s (hS.1 a), ?_⟩
    intro a Y hY
    change ((s • swapV S a) * Y).trace = 0
    rw [Matrix.smul_mul, trace_smul, hS.2 a Y hY, smul_zero]

omit [DecidableEq I] in
theorem lift_mem (v : I × N → ℂ) (hv : blocks X *ᵥ v = 0) :
    liftTensor X v ∈ meeting (extendPlane (Submodule.span ℂ (Set.range X))) := by
  refine ⟨fun a => (extend_iff X _).mpr ⟨(-actionSum X v) a, fun i => v (i,a), rfl⟩, ?_⟩
  intro a Y hY
  obtain ⟨s,r,rfl⟩ := (extend_iff X _).mp hY
  have h1 : (swapV (liftTensor X v) a * 1).trace = 0 := by
    rw [liftTensor, pair_one, Pi.neg_apply, neg_add_cancel]
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sum, trace_add,
    trace_smul, trace_sum, h1, pair_lift, hv, Pi.zero_apply, neg_zero,
    smul_zero, Finset.sum_const_zero, zero_add]

omit [DecidableEq I] in
theorem lift_surj (T : Tensor N)
    (hT : T ∈ meeting (extendPlane (Submodule.span ℂ (Set.range X)))) :
    ∃ v, blocks X *ᵥ v = 0 ∧ liftTensor X v = T := by
  choose u r hr using fun a => (extend_iff X (T a)).mp (hT.1 a)
  let v : I × N → ℂ := fun p => r p.2 p.1
  have hp : pack X u v = T := funext hr
  have hu : u = -actionSum X v := by
    funext a
    have hz := hT.2 a 1 (Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton _)))
    rw [← hp, pair_one] at hz
    exact eq_neg_of_add_eq_zero_left hz
  have ht : liftTensor X v = T := by rw [liftTensor, ← hu, hp]
  refine ⟨v, ?_, ht⟩
  funext ⟨i,a⟩
  have hz := hT.2 a (X i) (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range_self i)))
  rw [← ht, pair_lift, neg_eq_zero] at hz
  exact hz

def liftMap : (I × N → ℂ) →ₗ[ℂ] Tensor N where
  toFun := liftTensor X
  map_add' := by
    intro x y
    have ha : actionSum X (x + y) = actionSum X x + actionSum X y := by
      unfold actionSum
      rw [← Finset.sum_add_distrib]
      apply Fintype.sum_congr
      intro j
      exact Matrix.mulVec_add (X j) (fun a => x (j,a)) (fun a => y (j,a))
    funext a
    simp only [liftTensor, pack, ha, Pi.add_apply, Finset.sum_add_distrib,
      Pi.neg_apply, neg_add, add_smul]
    abel
  map_smul' := by
    intro s x
    have ha : actionSum X (s • x) = s • actionSum X x := by
      unfold actionSum
      rw [Finset.smul_sum]
      apply Fintype.sum_congr
      intro j
      exact Matrix.mulVec_smul (X j) s (fun a => x (j,a))
    funext a
    simp only [liftTensor, pack, ha, Pi.smul_apply, Pi.neg_apply, RingHom.id_apply,
      smul_add, Finset.smul_sum, smul_smul, smul_eq_mul, mul_neg]

omit [DecidableEq I] in
theorem lift_injective [Nonempty N] (hX : LinearIndependent ℂ X)
    (htr : ∀ i, (X i).trace = 0) : Function.Injective (liftMap X) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  funext ⟨i,a⟩
  have ha : (-actionSum X v) a • (1 : Mat N) + ∑ j, v (j,a) • X j = 0 :=
    congrFun hv a
  have ht := congrArg Matrix.trace ha
  have hn : (Fintype.card N : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [trace_add, trace_smul, trace_one, trace_sum, htr, mul_zero,
    Finset.sum_const_zero, add_zero, trace_zero, smul_eq_mul, mul_eq_zero,
    hn, or_false] at ht
  rw [ht, zero_smul, zero_add] at ha
  exact Fintype.linearIndependent_iff.mp hX (fun j => v (j,a)) ha i

def onKernel :
    LinearMap.ker (blocks X).mulVecLin →ₗ[ℂ]
      meeting (extendPlane (Submodule.span ℂ (Set.range X))) :=
  ((liftMap X).comp (LinearMap.ker (blocks X).mulVecLin).subtype).codRestrict _
    (fun v => lift_mem X v.val v.property)

/-- The intersection recovers the entire kernel, including all coranks. -/
def kernelEquiv [Nonempty N] (hX : LinearIndependent ℂ X)
    (htr : ∀ i, (X i).trace = 0) :
    LinearMap.ker (blocks X).mulVecLin ≃ₗ[ℂ]
      meeting (extendPlane (Submodule.span ℂ (Set.range X))) :=
  LinearEquiv.ofBijective (onKernel X) (by
    constructor
    · intro x y h
      exact Subtype.ext (lift_injective X hX htr (congrArg Subtype.val h))
    · intro T
      obtain ⟨v,hv,ht⟩ := lift_surj X T.val T.property
      exact ⟨⟨v,hv⟩, Subtype.ext ht⟩)

omit [DecidableEq I] in
theorem corank [Nonempty N] (hX : LinearIndependent ℂ X)
    (htr : ∀ i, (X i).trace = 0) :
    Module.finrank ℂ (LinearMap.ker (blocks X).mulVecLin) =
    Module.finrank ℂ (meeting (extendPlane (Submodule.span ℂ (Set.range X)))) :=
  (kernelEquiv X hX htr).finrank_eq

/-- The determinant vanishes precisely on the pullback of the incidence locus. -/
theorem det_zero_iff [Nonempty N] (hX : LinearIndependent ℂ X)
    (htr : ∀ i, (X i).trace = 0) :
    (blocks X).det = 0 ↔ incident (extendPlane (Submodule.span ℂ (Set.range X))) := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨v,hv,hker⟩
    have h := lift_mem X v hker
    refine ⟨liftTensor X v, ?_, h.1, h.2⟩
    intro he
    exact hv (lift_injective X hX htr (show liftMap X v = liftMap X 0 by
      rw [map_zero]
      exact he))
  · rintro ⟨T,hT,hm,hp⟩
    obtain ⟨v,hv,he⟩ := lift_surj X T ⟨hm,hp⟩
    refine ⟨v, ?_, hv⟩
    rintro rfl
    exact hT (he.symm.trans (map_zero (liftMap X)))

/-- The incidence map in the frame (1,X), with row Y and column Z
giving the block ZY. -/
def incidenceMatrix : Mat (N ⊕ (I × N)) :=
  Matrix.fromBlocks (1 : Mat N)
    (Matrix.of fun a q => X q.1 a q.2)
    (Matrix.of fun p b => X p.1 p.2 b)
    (Matrix.of fun p q => (X q.1 * X p.1) p.2 q.2)

/-- Equality of local equations, including multiplicities. -/
theorem incidence_det :
    (incidenceMatrix X).det = (-1 : ℂ) ^ Fintype.card (I × N) * (blocks X).det := by
  rw [incidenceMatrix, Matrix.det_fromBlocks_one₁₁, ← Matrix.det_neg]
  congr 1
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.mul_apply, Matrix.neg_apply,
    blocks, neg_sub]

open scoped Kronecker

def changeFrame (P : Matrix I I ℂ) (i : I) : Mat N :=
  ∑ j, P i j • X j

private def mixed (Y : I → Mat N) : Mat (I × N) :=
  Matrix.of fun p q => (X p.1 * Y q.1 - Y q.1 * X p.1) p.2 q.2

omit [DecidableEq I] in
private theorem mixed_left (Y : I → Mat N) (P : Matrix I I ℂ) :
    mixed (changeFrame X P) Y = (P ⊗ₖ (1 : Mat N)) * mixed X Y := by
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [mixed, changeFrame, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply,
    Matrix.one_apply, mul_ite, ite_mul, mul_sub, Finset.sum_sub_distrib]

omit [DecidableEq I] in
private theorem mixed_right (Y : I → Mat N) (P : Matrix I I ℂ) :
    mixed X (changeFrame Y P) = mixed X Y * (Pᵀ ⊗ₖ (1 : Mat N)) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [mixed, changeFrame, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply,
    Matrix.one_apply, mul_ite, mul_sub, Finset.sum_sub_distrib, mul_comm]

/-- Row convention for the frame transformation. -/
theorem change_det (P : Matrix I I ℂ) :
    (blocks (changeFrame X P)).det = P.det ^ (2 * Fintype.card N) * (blocks X).det := by
  change (mixed (changeFrame X P) (changeFrame X P)).det = _ * (mixed X X).det
  rw [mixed_left, mixed_right, Matrix.det_mul, Matrix.det_mul, Matrix.det_kronecker,
    Matrix.det_kronecker, Matrix.det_transpose, Matrix.det_one, one_pow, pow_mul, sq]
  ring

/-- The same flip, bundled as a linear map for its fixed graph. -/
def flipLinear (N : Type) : Tensor N →ₗ[ℂ] Tensor N where
  toFun := swapV
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

/-- F ⊗ V in slice coordinates. -/
def slices (F : Submodule ℂ (Mat N)) : Submodule ℂ (Tensor N) where
  carrier := {T | ∀ a, T a ∈ F}
  zero_mem' := fun _ => F.zero_mem
  add_mem' := fun h k a => F.add_mem (h a) (k a)
  smul_mem' := fun s _ h a => F.smul_mem s (h a)

/-- Orthogonality for tr(ZY). -/
def tracePerp (F : Submodule ℂ (Mat N)) : Submodule ℂ (Mat N) where
  carrier := {Z | ∀ Y ∈ F, (Z * Y).trace = 0}
  zero_mem' := by intro Y _; simp
  add_mem' := by
    intro A B h k Y hY
    rw [Matrix.add_mul, trace_add, h Y hY, k Y hY, add_zero]
  smul_mem' := by
    intro s A h Y hY
    rw [Matrix.smul_mul, trace_smul, h Y hY, smul_zero]

def pairedPlane (E : Submodule ℂ (Mat N)) : Submodule ℂ (Tensor N × Tensor N) :=
  (slices (extendPlane E)).prod (slices (tracePerp (extendPlane E)))

open Module

private def pairing (N : Type) [Fintype N] : LinearMap.BilinForm ℂ (Mat N) :=
  LinearMap.mk₂ ℂ (fun Y Z => Matrix.trace (Z * Y))
    (by intros; rw [Matrix.mul_add, trace_add])
    (by intros; rw [Matrix.mul_smul, trace_smul])
    (by intros; rw [Matrix.add_mul, trace_add])
    (by intros; rw [Matrix.smul_mul, trace_smul])

private theorem perfect : (pairing N).Nondegenerate := by
  constructor
  · intro A h
    ext i j
    have t : (Matrix.single j i 1 * A).trace = 0 := h _
    simpa only [trace_single_mul, one_smul, Matrix.zero_apply] using t
  · intro A h
    ext i j
    have t : (A * Matrix.single j i 1).trace = 0 := h _
    rw [trace_mul_comm] at t
    simpa only [trace_single_mul, one_smul, Matrix.zero_apply] using t

private theorem perp_dimension (F : Submodule ℂ (Mat N)) :
    finrank ℂ F + finrank ℂ (tracePerp F) = finrank ℂ (Mat N) := by
  have h : tracePerp F = (pairing N).orthogonal F := by
    ext x
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    rfl
  rw [h, LinearMap.BilinForm.finrank_orthogonal perfect, Nat.add_sub_of_le F.finrank_le]

private def pairCoordinates (E : Submodule ℂ (Mat N)) :
    pairedPlane E ≃ₗ[ℂ] ((N → extendPlane E) × (N → tracePerp (extendPlane E))) where
  toFun x := (fun a => ⟨x.val.1 a, x.property.1 a⟩, fun a => ⟨x.val.2 a, x.property.2 a⟩)
  invFun x := ⟨(fun a => (x.1 a).val, fun a => (x.2 a).val),
    fun a => (x.1 a).property, fun a => (x.2 a).property⟩
  left_inv := by intro x; rfl
  right_inv := by intro x; rfl
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

/-- These are half-dimensional planes in the doubled tensor space. -/
theorem paired_dimension (E : Submodule ℂ (Mat N)) :
    finrank ℂ (pairedPlane E) = finrank ℂ (Tensor N) := by
  rw [(pairCoordinates E).finrank_eq, Module.finrank_prod]
  simp only [Tensor, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, ← Nat.left_distrib, perp_dimension]

theorem graph_dimension (N : Type) [Fintype N] :
    finrank ℂ (flipLinear N).graph = finrank ℂ (Tensor N) := by
  let e : (flipLinear N).graph ≃ₗ[ℂ] Tensor N :=
    { toFun := fun x => x.val.1
      invFun := fun t => ⟨(t, flipLinear N t), (LinearMap.mem_graph_iff _ _).mpr rfl⟩
      left_inv := by
        intro x
        exact Subtype.ext (Prod.ext rfl ((LinearMap.mem_graph_iff _ _).mp x.property).symm)
      right_inv := by intro x; rfl
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact e.finrank_eq

theorem incident_iff_graph (E : Submodule ℂ (Mat N)) :
    incident (extendPlane E) ↔ pairedPlane E ⊓ (flipLinear N).graph ≠ ⊥ := by
  rw [Submodule.ne_bot_iff]
  constructor
  · rintro ⟨T,hne,ha,hb⟩
    refine ⟨(T,swapV T), ⟨⟨ha,hb⟩, ?_⟩, fun h => hne (congrArg Prod.fst h)⟩
    exact (LinearMap.mem_graph_iff _ _).mpr rfl
  · rintro ⟨⟨T,U⟩,⟨⟨ha,hb⟩,hg⟩,hne⟩
    have hu : U = flipLinear N T := (LinearMap.mem_graph_iff _ _).mp hg
    subst U
    refine ⟨T, ?_, ha, hb⟩
    intro ht
    apply hne
    rw [ht, map_zero]
    rfl

/-- MO 128108. For any 2q-plane E of traceless matrices and any basis,
the equation cuts out incidence with the fixed graph of the tensor flip. -/
theorem grassmannian [Nonempty N] {q : ℕ} (E : Submodule ℂ (Mat N))
    (hE : ∀ Y ∈ E, Y.trace = 0) (b : Module.Basis (Fin (2 * q)) ℂ E) :
    (blocks (E.subtype ∘ b)).det = 0 ↔
      pairedPlane E ⊓ (flipLinear N).graph ≠ ⊥ := by
  have hlin := b.linearIndependent.map' E.subtype
    (LinearMap.ker_eq_bot.mpr E.injective_subtype)
  rw [det_zero_iff _ hlin (fun i => hE _ (b i).property), Set.range_comp,
    ← Submodule.map_span, b.span_eq, Submodule.map_subtype_top, incident_iff_graph]

/-- Identify a tensor in the intersection with the corresponding point on the graph. -/
def graphLift (E : Submodule ℂ (Mat N)) :
    meeting (extendPlane E) ≃ₗ[ℂ]
      ↥(pairedPlane E ⊓ (flipLinear N).graph : Submodule ℂ (Tensor N × Tensor N)) where
  toFun x := ⟨(x.val, flipLinear N x.val),
    ⟨x.property.1, x.property.2⟩, (LinearMap.mem_graph_iff _ _).mpr rfl⟩
  invFun y := ⟨y.val.1, y.property.1.1, by
    have hb : y.val.2 ∈ slices (tracePerp (extendPlane E)) := y.property.1.2
    rw [(LinearMap.mem_graph_iff _ _).mp y.property.2] at hb
    exact hb⟩
  left_inv := by intro x; rfl
  right_inv := by
    intro y
    exact Subtype.ext (Prod.ext rfl ((LinearMap.mem_graph_iff _ _).mp y.property.2).symm)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

/-- The dimension of the graph intersection recovers the corank. -/
theorem grassmannian_corank [Nonempty N] {q : ℕ} (E : Submodule ℂ (Mat N))
    (hE : ∀ Y ∈ E, Y.trace = 0) (b : Module.Basis (Fin (2 * q)) ℂ E) :
    finrank ℂ (LinearMap.ker (blocks (E.subtype ∘ b)).mulVecLin) =
      finrank ℂ ↥(pairedPlane E ⊓ (flipLinear N).graph : Submodule ℂ (Tensor N × Tensor N)) := by
  have hlin := b.linearIndependent.map' E.subtype
    (LinearMap.ker_eq_bot.mpr E.injective_subtype)
  rw [corank _ hlin (fun i => hE _ (b i).property), Set.range_comp,
    ← Submodule.map_span, b.span_eq, Submodule.map_subtype_top, (graphLift E).finrank_eq]

end MO128108
