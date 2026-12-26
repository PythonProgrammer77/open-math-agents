import Mathlib

/-! MO 206340. The size of the kernel after extracting the forced factors. -/
namespace MixedJets
open Polynomial Finset Module
noncomputable section
variable {K : Type*} [Field K] (N : ℕ) (B : Finset K) (w : K → K)

def jets : degreeLT K N →ₗ[K] (↥B → K) :=
  LinearMap.pi fun x => (((leval (x : K)).comp derivative) +
    w x • leval (x : K)).comp (degreeLT K N).subtype

theorem onto (h : 2 * B.card ≤ N) : LinearMap.range (jets N B w) = ⊤ := by
  classical
  apply top_unique
  rw [← (Pi.basisFun K ↥B).span_eq, Submodule.span_le]
  rintro _ ⟨x,rfl⟩
  let P := ∏ y ∈ B.erase x.val, (X - C y)
  have nz : P.eval x.val ≠ 0 := by
    simp only [P, eval_prod, eval_sub, eval_X, eval_C]
    apply prod_ne_zero_iff.mpr
    exact fun y hy => sub_ne_zero.mpr (mem_erase.mp hy).1.symm
  let F := (X - C x.val) * P ^ 2
  have deg : F ∈ degreeLT K N := by
    have dP : P.natDegree = B.card - 1 :=
      (natDegree_finsetProd_X_sub_C_eq_card (B.erase x.val) id).trans
        (card_erase_of_mem x.property)
    have pos := card_pos.mpr ⟨x.val, x.property⟩
    have dF : F.natDegree < N := by
      apply lt_of_le_of_lt natDegree_mul_le
      rw [natDegree_X_sub_C, natDegree_pow, dP]
      omega
    exact mem_degreeLT.mpr (degree_le_natDegree.trans_lt (by exact_mod_cast dF))
  refine ⟨(P.eval x.val ^ 2)⁻¹ • (⟨F,deg⟩ : degreeLT K N), ?_⟩
  rw [map_smul, Pi.basisFun_apply]
  ext y
  change (P.eval x.val ^ 2)⁻¹ * ((derivative F).eval y.val + w y.val * F.eval y.val) = _
  by_cases e : y = x
  · subst y
    simp [F, derivative_mul, nz]
  · have zero : P.eval y.val = 0 := by
      simp only [P, eval_prod, eval_sub, eval_X, eval_C]
      exact prod_eq_zero (mem_erase.mpr ⟨fun hxy => e (Subtype.ext hxy), y.property⟩)
        (sub_self _)
    simp [F, derivative_mul, derivative_sq, zero, Pi.single_eq_of_ne e]

theorem bounds :
    N - B.card ≤ finrank K (LinearMap.ker (jets N B w)) ∧
    finrank K (LinearMap.ker (jets N B w)) ≤ N - min B.card (N / 2) := by
  have dim : finrank K (degreeLT K N) = N := by
    rw [(degreeLTEquiv K N).finrank_eq]
    simp
  constructor
  · have h := (jets N B w).finrank_range_add_finrank_ker
    have bound := (LinearMap.range (jets N B w)).finrank_le
    rw [dim] at h
    simp only [Module.finrank_pi, Fintype.card_coe] at bound
    omega
  · obtain ⟨A, sub, n⟩ := exists_subset_card_eq (min_le_left B.card (N / 2))
    have h := (jets N A w).finrank_range_add_finrank_ker
    rw [dim, onto N A w (by omega), finrank_top, Module.finrank_pi, Fintype.card_coe] at h
    have le : LinearMap.ker (jets N B w) ≤ LinearMap.ker (jets N A w) := by
      intro g hg
      rw [LinearMap.mem_ker] at hg ⊢
      ext x
      exact congrFun hg ⟨x.val, sub x.property⟩
    have hb := Submodule.finrank_mono le
    omega
end
end MixedJets
