import SignedPlane

/-! Ternary row space, orthogonal kernel, and rank in a projective plane of order twelve. -/

open Configuration Finset Matrix Module Submodule
open scoped Classical
namespace SignedTwelve

abbrev K := ZMod 3
variable {P L : Type} [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]

noncomputable def ternaryMatrix (P L : Type) [Membership P L] : Matrix L P K :=
  fun l p => if p ∈ l then 1 else 0

noncomputable def dotForm (P : Type) [Fintype P] : LinearMap.BilinForm K (P → K) :=
  dotProductBilin K K
noncomputable abbrev kernel3 (P L : Type) [Membership P L] [Fintype P] :=
  LinearMap.ker (ternaryMatrix P L).mulVecLin

private def castVector {T : Type} (z : T → ℤ) : T → K := fun p => (z p : K)

omit [Fintype L] [ProjectivePlane P L] in
private theorem cast_mul (z : P → ℤ) (l : L) :
    ((ternaryMatrix P L) *ᵥ castVector z) l = (lineSum z l : K) := by
  simp only [mulVec, dotProduct, ternaryMatrix, castVector, lineSum, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p ∈ l <;> simp [hp]

omit [Fintype P] [ProjectivePlane P L] in
private theorem cast_adj (y : L → ℤ) (p : P) :
    ((ternaryMatrix P L)ᵀ *ᵥ castVector y) p =
      (lineSum (show Dual L → ℤ from y) (show Dual P from p) : K) := by
  simp only [mulVec, dotProduct, transpose_apply, ternaryMatrix, castVector, lineSum, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro l _
  change (if p ∈ l then (1 : K) else 0)*↑(y l) = ↑(if p ∈ l then y l else 0)
  by_cases hp : p ∈ l <;> simp [hp]

private theorem matrix_ones (h : ProjectivePlane.order P L=12) :
    (ternaryMatrix P L)*ᵥ(1 : P → K)=1 := by
  funext l
  have v := cast_mul (P:=P) (fun _ => (1 : ℤ)) l
  rw [lsum_one h] at v
  have ident : castVector (fun _ : P => (1 : ℤ)) = (1 : P → K) := by funext p; rfl
  have co : ((13:ℤ):K)=1 := by decide
  rwa [ident,co] at v

private theorem matrix_block (h : ProjectivePlane.order P L=12) (l : L) :
    (ternaryMatrix P L)*ᵥ(castVector (block l))=1 := by
  funext m
  change ((ternaryMatrix P L) *ᵥ _) m=(1 : K)
  rw [cast_mul, block_meets h]
  split_ifs <;> decide

omit [Fintype L] [ProjectivePlane P L] in
private theorem dot_block (x : P → K) (l : L) :
    castVector (block l) ⬝ᵥ x = ((ternaryMatrix P L)*ᵥx) l := by
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p ∈ l <;> simp [castVector,block,ternaryMatrix,hp]

/-- Integer division by three recovers line coefficients for every constant syndrome. -/
theorem lift_constant_syndrome (h : ProjectivePlane.order P L=12) (x : P → K) (t : K)
    (hx : (ternaryMatrix P L)*ᵥx=fun _ => t) :
    x ∈ LinearMap.range (ternaryMatrix P L)ᵀ.mulVecLin := by
  let z (p : P) : ℤ := (x p).val
  let k : ℤ := t.val
  let u (l : L) := (lineSum z l-k)/3
  let c := ((∑ p, z p)-13*k)/3
  have cz : castVector z=x := by funext p; simp [castVector,z]
  have ck : (k : K)=t := by simp [k]
  have hu (l : L) : 3*u l=lineSum z l-k := by
    have a := cast_mul z l
    rw [cz, hx] at a
    have hz : ((lineSum z l-k : ℤ) : K)=0 := by push_cast; rw [← a,ck]; exact sub_self t
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hz
    dsimp [u]
    omega
  refine ⟨castVector (fun l => u l-c),?_⟩
  funext p
  change ((ternaryMatrix P L)ᵀ *ᵥ _) p=x p
  rw [cast_adj]
  have ih := pencil h z p
  have idiv : 3*(∑ l : L, if p ∈ l then u l else 0) = (∑ q, z q)+12*z p-13*k := by
    rw [Finset.mul_sum]
    have split (l : L) : 3*(if p ∈ l then u l else 0) =
      (if p ∈ l then lineSum z l else 0)-k*(if p ∈ l then 1 else 0) := by
      by_cases hp : p ∈ l <;> simp [hp,hu]
    simp_rw [split]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, through_point h, ih]
    ring
  have ec : (∑ l : L, if p ∈ l then u l else 0)=4*z p+c := by
    change _ = 4*z p+((∑ q, z q)-13*k)/3
    omega
  have split (l : L) : (if p ∈ l then u l-c else 0) =
      (if p ∈ l then u l else 0)-c*(if p ∈ l then 1 else 0) := by
    by_cases hp : p ∈ l <;> simp [hp]
  change ((∑ l : L, if p ∈ l then u l-c else 0 : ℤ) : K) = x p
  simp_rw [split]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, through_point h, ec]
  have cx := congrFun cz p
  change (z p : K)=x p at cx
  push_cast
  rw [show (4 : K)=1 by decide, show (13 : K)=1 by decide, cx]
  ring

theorem ternary_spaces (h : ProjectivePlane.order P L=12) :
    (dotForm P).orthogonal (kernel3 P L) = LinearMap.range (ternaryMatrix P L)ᵀ.mulVecLin ∧
    (dotForm P).orthogonal (kernel3 P L) = kernel3 P L ⊔ K ∙ (1 : P → K) ∧
    Disjoint (kernel3 P L) (K ∙ (1 : P → K)) := by
  let A := ternaryMatrix P L
  let C := kernel3 P L
  let D := (dotForm P).orthogonal C
  have cardL : Fintype.card L=157 := by simpa [h] using ProjectivePlane.card_lines P L
  let l₀ := Classical.choice (Fintype.card_pos_iff.mp (show 0<Fintype.card L by omega))
  have sub : LinearMap.range Aᵀ.mulVecLin ≤ D := by
    rintro _ ⟨w,rfl⟩ v hv
    change v ⬝ᵥ (Aᵀ *ᵥ w) = 0
    change A *ᵥ v = 0 at hv
    rw [← vecMul_transpose, transpose_transpose, dotProduct_comm, ← dotProduct_mulVec, hv]
    simp
  have constant {x : P → K} (hx : x ∈ D) : A*ᵥx=fun _ => (A*ᵥx) l₀ := by
    funext l
    let v := castVector (block l)-castVector (block l₀)
    have hv : v ∈ C := by
      change A*ᵥv=0
      simp [v,A,Matrix.mulVec_sub,matrix_block h]
    have z := hx v hv
    change (castVector (block l)-castVector (block l₀)) ⬝ᵥ x=0 at z
    rw [sub_dotProduct, dot_block, dot_block] at z
    exact sub_eq_zero.mp z
  have dp : D = LinearMap.range Aᵀ.mulVecLin := le_antisymm
    (fun x hx => lift_constant_syndrome h x _ (constant hx)) sub
  have csub : C ≤ D := by
    intro x hx
    apply sub
    exact lift_constant_syndrome h x 0 hx
  have one : (1 : P → K) ∈ D := sub (lift_constant_syndrome h _ 1 (matrix_ones h))
  have dc : D = C ⊔ K ∙ (1 : P → K) := by
    apply le_antisymm
    · intro x hx
      let t := (A*ᵥx) l₀
      refine Submodule.mem_sup.mpr ⟨x-t•1,?_,t•1,Submodule.mem_span_singleton.mpr ⟨t,rfl⟩,by abel⟩
      change A*ᵥ(x-t•1)=0
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, show A*ᵥ(1:P→K)=1 from matrix_ones h, constant hx]
      ext l
      simp [t]
    · exact sup_le csub (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr one))
  refine ⟨dp,dc,Submodule.disjoint_def.mpr ?_⟩
  intro x hx hy
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp hy
  subst x
  change A*ᵥ(t•(1:P→K))=0 at hx
  rw [Matrix.mulVec_smul, show A*ᵥ(1:P→K)=1 from matrix_ones h] at hx
  have z := congrFun hx l₀
  have tt : t=0 := by simpa using z
  simp [tt]

theorem ternary_rank (h : ProjectivePlane.order P L=12) :
    (ternaryMatrix P L).rank=79 ∧ finrank K (kernel3 P L)=78 := by
  obtain ⟨dr,ds,dis⟩ := ternary_spaces h
  have dim := Submodule.finrank_sup_add_finrank_inf_eq (kernel3 P L) (K ∙ (1 : P → K))
  rw [← ds, dr, dis.eq_bot, finrank_bot, add_zero] at dim
  have n : Fintype.card P=157 := by simpa [h] using ProjectivePlane.card_points P L
  let p₀ := Classical.choice (Fintype.card_pos_iff.mp (show 0<Fintype.card P by omega))
  have one_ne : (1 : P → K) ≠ 0 := by intro e; have z:=congrFun e p₀; exact one_ne_zero (α:=K) z
  rw [finrank_span_singleton one_ne] at dim
  change (ternaryMatrix P L)ᵀ.rank = _ at dim
  rw [Matrix.rank_transpose] at dim
  have nullity := (ternaryMatrix P L).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi,n] at nullity
  change (ternaryMatrix P L).rank + finrank K (kernel3 P L) = 157 at nullity
  omega

theorem kernel_intersection (h : ProjectivePlane.order P L=12) :
    kernel3 P L = (dotForm P).orthogonal (kernel3 P L) ⊓
      (dotForm P).orthogonal (K ∙ (1 : P → K)) := by
  let C := kernel3 P L
  let D := (dotForm P).orthogonal C
  obtain ⟨_,ds,_⟩ := ternary_spaces h
  have sub : C ≤ D := by change kernel3 P L ≤ (dotForm P).orthogonal _; rw [ds]; exact le_sup_left
  have un : (1 : P → K) ∈ D := by
    change (1 : P → K) ∈ (dotForm P).orthogonal _
    rw [ds]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨1,by simp⟩)
  have zero {x : P → K} (hx : x ∈ C) : (1 : P → K) ⬝ᵥ x=0 := by
    rw [dotProduct_comm]; exact un x hx
  have n : Fintype.card P=157 := by simpa [h] using ProjectivePlane.card_points P L
  ext x
  constructor
  · intro hx
    refine ⟨sub hx,?_⟩
    intro y hy
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hy
    change (a • (1 : P → K)) ⬝ᵥ x=0
    rw [smul_dotProduct,zero hx,smul_zero]
  · rintro ⟨hd,ho⟩
    rw [ds] at hd
    obtain ⟨z,hz,v,hv,rfl⟩ := Submodule.mem_sup.mp hd
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hv
    have eqn := ho (1 : P → K) (Submodule.mem_span_singleton.mpr ⟨1,by simp⟩)
    change (1 : P → K) ⬝ᵥ (z+t•1)=0 at eqn
    rw [dotProduct_add,dotProduct_smul,zero hz,one_dotProduct_one,n] at eqn
    have tt : t=0 := by
      rw [show ((157:ℕ):K)=1 by decide] at eqn
      simpa using eqn
    simpa [tt] using hz

/-- The signed negative sum of two different lines attains the next weight. -/
theorem weight_twenty_five (h : ProjectivePlane.order P L=12) (l m : L) (ne : l ≠ m) :
    ∃ x : P → ℤ, (∀ p, x p = -1 ∨ x p = 0 ∨ x p = 1) ∧
      (∀ t : L, lineSum x t % 3=1) ∧ ∑ p, (x p)^2=25 := by
  let f := block (P:=P) l
  let g := block (P:=P) m
  let x (p : P) := 3*(f p*g p)-f p-g p
  have val (p : P) : x p= -1 ∨ x p=0 ∨ x p=1 := by
    by_cases hl : p ∈ l <;> by_cases hm : p ∈ m <;> norm_num [x,f,g,block,hl,hm]
  have sq (p : P) : (x p)^2=f p+g p-f p*g p := by
    by_cases hl : p ∈ l <;> by_cases hm : p ∈ m <;> norm_num [x,f,g,block,hl,hm]
  have fg : ∑ p, f p*g p=1 := by
    have v := block_meets h l m
    rw [if_neg ne] at v
    convert v using 1
    apply Finset.sum_congr rfl
    intro p _
    by_cases hm : p ∈ m <;> simp [f,g,block,hm]
  refine ⟨x,val,?_,?_⟩
  · intro t
    change lineSum (fun p => 3*(f p*g p)-f p-g p) t % 3=1
    rw [lsum_sub,lsum_sub,lsum_mul,show lineSum f t=_ from block_meets h l t,
      show lineSum g t=_ from block_meets h m t]
    split_ifs <;> omega
  · simp_rw [sq]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, fg]
    have sf : ∑ p, f p=13 := lsum_one h l
    have sg : ∑ p, g p=13 := lsum_one h m
    omega

end SignedTwelve

#print axioms SignedTwelve.ternary_spaces
#print axioms SignedTwelve.ternary_rank

#print axioms SignedTwelve.kernel_intersection
#print axioms SignedTwelve.weight_twenty_five
