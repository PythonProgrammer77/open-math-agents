import FormalConjectures.Paper.PfisterPythagorasNumber
import Mathlib
/-!
# Odd-degree descent for sums of squares

An elementary proof of Springer's theorem for diagonal quadratic forms
over finite separable extensions of odd degree. After normalizing one
coordinate to 1, descend directly on odd degrees in K[T]. The intermediate
modulus can be reducible. For the application to Pfister, odd_squares
shows that a bound on the length of a given sum of squares descends.
-/
namespace GramSamples
open Polynomial
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/58afff8e7c1a4b34aecef17aefbbfba5ddf060a5/proofs/PfisterPythagorasNumber.pfister_problem.variants.eq_two_pow.R1.H2.lean (via LTS Wiki)
-- Credit: @lettucrisp
lemma coeff_two_mul_sq_of_natDegree_le {K : Type*} [Field K] {r : K[X]} {D : ℕ}
    (hr : r.natDegree ≤ D) : (r ^ 2).coeff (2 * D) = (r.coeff D) ^ 2 := by
  rw [sq, sq, Polynomial.coeff_mul, Finset.sum_eq_single (D, D)]
  · intro x hx hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h1 : D < x.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hr h1), zero_mul]
    · have h2 : D < x.2 := by
        by_contra h2'
        apply hne
        ext <;> omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hr h2), mul_zero]
  · intro hnot
    exfalso
    apply hnot
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    omega


end GramSamples

/- # Positive diagonal forms in a rational function field -/
namespace PfisterRows
open Finset
noncomputable section
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] {n m : ℕ}
open Polynomial GramSamples
omit [CharZero K] in
lemma degree_diag {I : Type*} [Fintype I] (a : I → K)
    (han : ∀ v : I → K, ∑ i, a i * (v i)^2 = 0 → ∀ i, v i = 0)
    (p : I → K[X]) (j : I) (hj : p j = 1) :
    let D := univ.sup fun i => (p i).natDegree
    (∑ i, C (a i) * (p i)^2) ≠ 0 ∧
      (∑ i, C (a i) * (p i)^2).natDegree = 2 * D := by
  intro D
  have hd (i) : (p i).natDegree ≤ D := Finset.le_sup (f:=fun k => (p k).natDegree) (mem_univ i)
  have hn : (∑ i, C (a i) * (p i)^2).coeff (2*D) ≠ 0 := by
    rw [Polynomial.finsetSum_coeff]
    simp only [coeff_C_mul,coeff_two_mul_sq_of_natDegree_le (hd _)]
    intro h
    have hz := han (fun i => (p i).coeff D) h
    by_cases z : D = 0
    · have := hz j;simp [z,hj] at this
    obtain ⟨i,_,hi⟩ := exists_mem_eq_sup univ ⟨j,mem_univ _⟩ (fun k => (p k).natDegree)
    change D = _ at hi
    have hi' : p i ≠ 0 := by intro h0;apply z;rw [hi,h0,natDegree_zero]
    apply leadingCoeff_ne_zero.mpr hi'
    rw [leadingCoeff,← hi]
    exact hz _
  refine ⟨by intro h;rw [h,coeff_zero] at hn;exact hn rfl,
    le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero hn)⟩
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  exact (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans (Nat.mul_le_mul_left _ (hd i)))
end
end PfisterRows

/- # Odd degree descent for diagonal quadratic forms -/
namespace PfisterRows
open Finset
noncomputable section
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] {n m : ℕ}
open Polynomial
omit [CharZero K] in
lemma mod_diag {I : Type*} [Fintype I] (a : I → K) (p : I → K[X]) (q : K[X])
    (h : q ∣ ∑ i, C (a i)*(p i)^2) :
    q ∣ ∑ i, C (a i)*(p i % q)^2 := by
  let J := Ideal.span ({q} : Set K[X])
  let φ := Ideal.Quotient.mk J
  have he (x : K[X]) : φ (x % q) = φ x := by
    have hz : φ q = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    have e := congrArg φ (EuclideanDomain.mod_add_div x q)
    simpa only [map_add,map_mul,hz,zero_mul,add_zero] using e
  have hz : φ (∑ i, C (a i)*(p i)^2) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr h)
  apply Ideal.mem_span_singleton.mp
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change φ _ = _
  simpa only [map_sum,map_mul,map_pow,he] using hz

omit [CharZero K] in
lemma small_mod {q : K[X]} (hq : Odd q.natDegree) : (1 : K[X]) % q = 1 := by
  have hn : q ≠ 0 := by intro h;simp [h] at hq
  apply (Polynomial.mod_eq_self_iff hn).mpr
  rw [degree_one,degree_eq_natDegree hn]
  have hn' : q.natDegree ≠ 0 := by intro h;simp [h] at hq
  exact_mod_cast Nat.pos_of_ne_zero hn'
end
end PfisterRows

/- # Odd degree descent for diagonal quadratic forms -/
namespace PfisterRows
open Finset
noncomputable section
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] {n m : ℕ}
open Polynomial

omit [CharZero K] in
/-- No odd degree quotient of a polynomial ring contains an isotropic
vector with a coordinate equal to one for an anisotropic diagonal form. -/
theorem odd_barrier {I : Type*} [Fintype I] (a : I → K)
    (han : ∀ v : I → K, ∑ i, a i * (v i)^2 = 0 → ∀ i, v i = 0)
    (q : K[X]) (hq : Odd q.natDegree)
    (p : I → K[X]) (j : I) (hj : p j = 1) :
    ¬ q ∣ ∑ i, C (a i)*(p i)^2 := by
  intro h
  have h0 : q.natDegree ≠ 0 := by intro e;simp [e] at hq
  let u := fun i => p i % q
  have hu : u j = 1 := by unfold u;rw [hj,small_mod hq]
  have hd : univ.sup (fun i => (u i).natDegree) < q.natDegree := by
    obtain ⟨i,_,hi⟩ := exists_mem_eq_sup univ ⟨j,mem_univ _⟩ (fun k => (u k).natDegree)
    rw [hi]
    exact natDegree_mod_lt _ h0
  obtain ⟨r,hr⟩ := mod_diag a p q h
  change (∑ i, C (a i)*(u i)^2) = q*r at hr
  obtain ⟨hn,he⟩ := degree_diag a han u j hu
  rw [hr] at hn he
  rw [natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)] at he
  have hl : r.natDegree < q.natDegree := by omega
  have ho : Odd r.natDegree := by
    obtain ⟨k,hk⟩ := hq
    exact ⟨univ.sup (fun i => (u i).natDegree) - k - 1, by omega⟩
  exact odd_barrier a han r ho u j hu (dvd_of_mul_left_eq _ hr.symm)
termination_by q.natDegree
end
end PfisterRows

/- # Odd degree descent for diagonal quadratic forms -/
namespace PfisterRows
open Finset
noncomputable section
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] {n m : ℕ}
open Polynomial IntermediateField
omit [CharZero K] [CharZero L] in
lemma odd_simple [Algebra K L] {I : Type*} [Fintype I] (a : I → K)
    (han : ∀ v : I → K, ∑ i, a i * (v i)^2 = 0 → ∀ i, v i = 0)
    (α : L) (ho : Odd (minpoly K α).natDegree)
    (hs : Function.Surjective (aeval α : K[X] →ₐ[K] L))
    (v : I → L) (hv : ∑ i, algebraMap K L (a i) * (v i)^2 = 0) :
    ∀ i, v i = 0 := by
  classical
  intro j
  by_contra hj
  choose p hp using fun i => hs (v i / v j)
  let u := Function.update p j 1
  have he (i) : aeval α (u i) = v i / v j := by
    by_cases h : i = j
    · simp [u,h,div_self hj]
    simpa [u,h] using hp i
  apply odd_barrier a han _ ho u j (by simp [u])
  apply minpoly.dvd
  simp only [map_sum,map_mul,map_pow,aeval_C,he,div_pow,← mul_div_assoc,← Finset.sum_div,hv,zero_div]

omit [CharZero K] [CharZero L] in
theorem springer [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    {I : Type*} [Fintype I] (a : I → K)
    (han : ∀ v : I → K, ∑ i, a i * (v i)^2 = 0 → ∀ i, v i = 0)
    (ho : Odd (Module.finrank K L))
    (v : I → L) (hv : ∑ i, algebraMap K L (a i) * (v i)^2 = 0) :
    ∀ i, v i = 0 := by
  obtain ⟨α,hα⟩ := Field.exists_primitive_element K L
  refine odd_simple a han α ?_ ?_ v hv
  · rwa [(Field.primitive_element_iff_minpoly_natDegree_eq K α).mp hα]
  intro y
  change y ∈ (aeval α : K[X] →ₐ[K] L).range
  rw [← Algebra.adjoin_singleton_eq_range_aeval,
    ← adjoin_simple_toSubalgebra_of_isAlgebraic (IsIntegral.of_finite K α).isAlgebraic,hα]
  exact IntermediateField.mem_top
end
end PfisterRows

/- # Odd degree descent for diagonal quadratic forms -/
namespace PfisterRows
open Finset
noncomputable section
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] {n m : ℕ}
omit [CharZero K] in
lemma extra_aniso {x : K}
    (han : ∀ v : Fin m → K, ∑ i, v i^2 = 0 → ∀ i, v i = 0)
    (hx : ¬IsSumSqOfLength m x)
    (v : Fin (m+1) → K)
    (h : ∑ i, (Fin.cons (-x) (fun _ => 1) : Fin (m+1) → K) i * v i^2 = 0) :
    ∀ i, v i = 0 := by
  rw [Fin.sum_univ_succ] at h
  simp only [Fin.cons_zero,Fin.cons_succ,one_mul,neg_mul,neg_add_eq_zero] at h
  by_cases h0 : v 0 = 0
  · intro i
    cases i using Fin.cases with
    | zero => exact h0
    | succ i =>
      apply han (fun j => v j.succ) _ i
      simpa [h0,eq_comm] using h
  exfalso
  apply hx
  refine ⟨fun i => v i.succ/v 0,?_⟩
  simp only [← sq,div_pow,← Finset.sum_div]
  apply (eq_div_iff (pow_ne_zero _ h0)).mpr
  exact h

omit [CharZero K] [CharZero L] in
theorem odd_squares [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (han : ∀ v : Fin m → K, ∑ i, v i^2 = 0 → ∀ i, v i = 0)
    (ho : Odd (Module.finrank K L)) (x : K) :
    IsSumSqOfLength m (algebraMap K L x) ↔ IsSumSqOfLength m x := by
  constructor
  · rintro ⟨u,hu⟩
    by_contra hn
    have H := springer _ (extra_aniso han hn) ho (Fin.cons 1 u) (by
      rw [Fin.sum_univ_succ]
      simp [hu,sq]) 0
    exact one_ne_zero H
  rintro ⟨u,hu⟩
  exact ⟨algebraMap K L ∘ u, by rw [hu];simp⟩
end
end PfisterRows

