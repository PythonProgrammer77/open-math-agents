import Mathlib

/-!
# All complex linear square roots of cyclic convolution, MathOverflow 424824

Parameters are independent projections on the nonzero Fourier fibers,
and a map through a subspace of the zero fiber. No diagonal or normal
hypothesis on the desired root is imposed.
-/

noncomputable section
namespace CyclicRoots
open Finset
variable {n : ℕ} [NeZero n]
abbrev V (n : ℕ) := ZMod n → ℂ
abbrev Op (n : ℕ) := Module.End ℂ (V n)

def conv (x : V n) : Op n where
  toFun a k := ∑ j, a j * x (k-j)
  map_add' a b := by ext k; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c a := by ext k; simp [mul_assoc, Finset.mul_sum]

lemma fourier (x a : V n) : ZMod.dft (conv x a) = ZMod.dft x * ZMod.dft a := by
  funext k
  simp only [Pi.mul_apply, ZMod.dft_apply, conv, LinearMap.coe_mk, AddHom.coe_mk,
    smul_eq_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_mul]
  symm
  refine Fintype.sum_equiv (Equiv.addRight j) _ _ fun t => ?_
  simp only [show Equiv.addRight j t = t+j from rfl, add_sub_cancel_right, add_mul, neg_add,
    AddChar.map_add_eq_mul]
  ring

def root (c : ℂ) : ℂ := (IsAlgClosed.exists_pow_nat_eq c (show 0 < 2 by decide)).choose

lemma root_sq (c : ℂ) : (root c)^2 = c :=
  (IsAlgClosed.exists_pow_nat_eq c (show 0 < 2 by decide)).choose_spec

lemma root_ne {c : ℂ} (hc : c ≠ 0) : root c ≠ 0 := by
  intro e
  have := root_sq c
  simp [e] at this
  exact hc this.symm

def Fiber (d : V n) (c : ℂ) (v : V n) : Prop := d * v = c • v

omit [NeZero n] in
lemma support_iff (d : V n) (c : ℂ) (v : V n) :
    Fiber d c v ↔ ∀ i, d i ≠ c → v i = 0 := by
  constructor
  · intro h i hi
    have he := congrFun h i
    change d i * v i = c * v i at he
    exact (mul_eq_zero.mp (show (d i - c) * v i = 0 by rw [sub_mul,he,sub_self])).resolve_left
      (sub_ne_zero.mpr hi)
  · intro h
    funext i
    change d i * v i = c * v i
    by_cases e : d i = c
    · rw [e]
    · rw [h i e,mul_zero,mul_zero]

def cut (d : V n) (c : ℂ) : Op n where
  toFun v i := if d i = c then v i else 0
  map_add' v w := by funext i; by_cases e : d i = c <;> simp [e]
  map_smul' t v := by funext i; by_cases e : d i = c <;> simp [e]

omit [NeZero n] in
lemma cut_apply (d v : V n) (c : ℂ) (i : ZMod n) :
    cut d c v i = if d i = c then v i else 0 := rfl

omit [NeZero n] in
lemma cut_mem (d v : V n) (c : ℂ) : Fiber d c (cut d c v) := by
  rw [support_iff]; intro i hi; rw [cut_apply,if_neg hi]

lemma decomposition (d v : V n) : ∑ c ∈ univ.image d, cut d c v = v := by
  funext i
  simp [Finset.sum_apply,cut_apply]

/-- All restrictions are on the corresponding Fourier fibers only. -/
def Valid (d : V n) (P : ℂ → Op n) (N : Op n) (K : Submodule ℂ (V n)) : Prop :=
  (∀ c, c ≠ 0 → ∀ v, Fiber d c v → Fiber d c (P c v) ∧ P c (P c v) = P c v) ∧
  (∀ v, Fiber d 0 v → N v ∈ K) ∧
  (∀ v ∈ K, Fiber d 0 v ∧ N v = 0)

def piece (P : ℂ → Op n) (N : Op n) (c : ℂ) : Op n :=
  if c = 0 then N else root c • (P c + P c - (1 : Op n))

omit [NeZero n] in
lemma piece_apply (P : ℂ → Op n) (N : Op n) {c : ℂ} (hc : c ≠ 0) (v : V n) :
    piece P N c v = root c • (P c v + P c v - v) := by
  simp [piece,hc]

def assemble (d : V n) (P : ℂ → Op n) (N : Op n) : Op n :=
  ∑ c ∈ univ.image d, (piece P N c).comp (cut d c)

lemma assemble_apply (d : V n) (P : ℂ → Op n) (N : Op n) (v : V n) :
    assemble d P N v = ∑ c ∈ univ.image d, piece P N c (cut d c v) := by
  simp [assemble,LinearMap.sum_apply]

lemma on_fiber {d v : V n} {c : ℂ} (P : ℂ → Op n) (N : Op n) (hv : Fiber d c v) :
    assemble d P N v = piece P N c v := by
  rw [assemble_apply, sum_eq_single c]
  · have h : cut d c v = v := by
      funext i
      rw [cut_apply]
      split
      · rfl
      · exact ((support_iff _ _ _).mp hv i (by assumption)).symm
    rw [h]
  · intro b _ hbc
    have h : cut d b v = 0 := by
      funext i
      rw [cut_apply]
      split
      · exact (support_iff _ _ _).mp hv i (by rwa [show d i = b by assumption])
      · rfl
    rw [h,map_zero]
  · intro h
    have e : v = 0 := by
      funext i
      exact (support_iff _ _ _).mp hv i (fun he => h (mem_image.mpr ⟨i,mem_univ i,he⟩))
    simp [e]

/-- Each choice of data gives a root of the diagonal multiplier. -/
lemma square_assemble {d : V n} {P : ℂ → Op n} {N : Op n} {K : Submodule ℂ (V n)}
    (h : Valid d P N K) (v : V n) : assemble d P N (assemble d P N v) = d * v := by
  have single (c : ℂ) (u : V n) (hu : Fiber d c u) :
      assemble d P N (assemble d P N u) = d * u := by
    rw [on_fiber P N hu, show d * u = c • u from hu]
    by_cases hc : c = 0
    · subst c
      obtain ⟨hm,hz⟩ := h.2.2 (N u) (h.2.1 u hu)
      rw [show piece P N 0 = N by simp [piece],on_fiber P N hm]
      simp [piece,hz]
    · obtain ⟨hp,he⟩ := h.1 c hc u hu
      rw [piece_apply P N hc,map_smul,map_sub,map_add,on_fiber P N hp,
          on_fiber P N hu,piece_apply P N hc,piece_apply P N hc,he]
      calc
        _ = (root c)^2 • u := by module
        _ = c • u := by rw [root_sq]
  rw [← decomposition d v, map_sum, map_sum, mul_sum]
  exact sum_congr rfl fun c _ => single c _ (cut_mem _ _ _)

def projection (B : Op n) (c : ℂ) : Op n :=
  (2 : ℂ)⁻¹ • ((1 : Op n) + (root c)⁻¹ • B)

omit [NeZero n] in
lemma proj_apply (B : Op n) (c : ℂ) (v : V n) :
    projection B c v = (2 : ℂ)⁻¹ • (v + (root c)⁻¹ • B v) := by
  simp [projection]

omit [NeZero n] in
lemma recover (B : Op n) {c : ℂ} (hc : c ≠ 0) (v : V n) :
    piece (projection B) B c v = B v := by
  rw [piece_apply _ _ hc,proj_apply]
  funext i
  simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul]
  field_simp [root_ne hc]
  ring

omit [NeZero n] in
lemma proj_idem (B : Op n) {c : ℂ} (hc : c ≠ 0) (v : V n) (h : B (B v) = c • v) :
    projection B c (projection B c v) = projection B c v := by
  rw [proj_apply,proj_apply,map_smul,map_add,map_smul,h]
  funext i
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  have he := root_sq c
  generalize root c = z at *
  have hz : z ≠ 0 := by intro e; simp [e] at he; exact hc he.symm
  rw [← he]
  field_simp
  ring

omit [NeZero n] in
lemma invariant {B : Op n} {d : V n} (hB : ∀ v, B (B v) = d * v)
    {c : ℂ} {v : V n} (hv : Fiber d c v) : Fiber d c (B v) := by
  unfold Fiber at *
  rw [← hB,hB v,hv,map_smul]

omit [NeZero n] in
lemma projection_valid {B : Op n} {d : V n} (hB : ∀ v, B (B v) = d * v) :
    Valid d (projection B) B (LinearMap.ker B) := by
  refine ⟨?_,?_,?_⟩
  · intro c hc v hv
    refine ⟨?_,proj_idem B hc v ((hB v).trans hv)⟩
    have hw := invariant hB hv
    rw [support_iff] at hv hw ⊢
    intro i hi
    simp [proj_apply,hv i hi,hw i hi]
  · intro v hv
    rw [LinearMap.mem_ker,hB,show d * v = (0:ℂ) • v from hv, zero_smul]
  · intro v hv
    rw [LinearMap.mem_ker] at hv
    refine ⟨?_,hv⟩
    unfold Fiber
    rw [← hB,hv,map_zero,zero_smul]

lemma diagonal (d : V n) (B : Op n) :
    (∀ v, B (B v) = d * v) ↔
    ∃ P N K, Valid d P N K ∧ B = assemble d P N := by
  constructor
  · intro h
    refine ⟨projection B,B,LinearMap.ker B,projection_valid h,?_⟩
    apply LinearMap.ext
    intro v
    rw [assemble_apply]
    conv_lhs => rw [← decomposition d v,map_sum]
    apply sum_congr rfl
    intro c _
    by_cases hc : c = 0
    · simp [hc,piece]
    · exact (recover B hc _).symm
  · rintro ⟨P,N,K,h,rfl⟩
    exact square_assemble h

def F (n : ℕ) [NeZero n] : V n ≃ₗ[ℂ] V n := ZMod.dft

lemma transform (x : V n) (T : Op n) :
    T ^ 2 = conv x ↔ ∀ v, (F n).conj T ((F n).conj T v) = F n x * v := by
  have e (v : V n) : (F n).conj T v = F n (T ((F n).symm v)) := rfl
  have a (v : V n) : F n (conv x v) = F n x * F n v := fourier x v
  rw [pow_two]
  constructor
  · intro h v
    rw [e,e,LinearEquiv.symm_apply_apply,← Module.End.mul_apply,h,a,
        LinearEquiv.apply_symm_apply]
  · intro h
    apply LinearMap.ext
    intro v
    apply (F n).injective
    rw [Module.End.mul_apply,a]
    specialize h (F n v)
    rw [e,e,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply] at h
    exact h

/-- Evaluate the formula by Fourier transform, fiberwise operators and inversion. -/
def formula (x : V n) (P : ℂ → Op n) (N : Op n) : Op n :=
  (F n).conj.symm (assemble (F n x) P N)

lemma formula_apply (x v : V n) (P : ℂ → Op n) (N : Op n) :
    formula x P N v = (F n).symm
      (∑ c ∈ univ.image (F n x), piece P N c (cut (F n x) c (F n v))) := by
  rw [← assemble_apply]
  rfl

/-- Complete parametrization with no square-root test on the operator parameters. -/
theorem classification (x : V n) (T : Op n) :
    T^2 = conv x ↔ ∃ P N K, Valid (F n x) P N K ∧ T = formula x P N := by
  rw [transform,diagonal]
  simp only [formula,LinearEquiv.eq_symm_apply]

end CyclicRoots
