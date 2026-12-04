import OMAStatements.S_mo_371218

/-!
The finite-field implication is from János Nagy, Péter Pál Pach and István Tomon,
*Hyperplane covers of finite spaces and applications*, Lemma 3.2
(https://doi.org/10.1090/tran/9509). We expand the product of character differences
over all subsets and use orthogonality to isolate the zero subset sums. The
strict coordinate bounds in MathOverflow 371218 let us lift back to the integers.
-/

open Finset

namespace HyperplaneSubset

variable {p k m : ℕ} [Fact p.Prime]

private lemma character_sum {ι : Type*} (s : Finset ι) (a : ι → ZMod p) :
    ZMod.stdAddChar (∑ i ∈ s, a i) = ∏ i ∈ s, ZMod.stdAddChar (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, AddChar.map_add_eq_mul, ih]

private lemma orthogonality (u : Fin m → ZMod p) (hu : u ≠ 0) :
    (∑ x : Fin m → ZMod p, ZMod.stdAddChar (∑ j, u j * x j)) = 0 := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := by
    by_contra! h
    exact hu (funext h)
  simp_rw [character_sum]
  rw [← Fintype.prod_sum (fun j (t : ZMod p) => ZMod.stdAddChar (u j * t))]
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p hj)

private lemma modular_subset (a : Fin k → Fin m → ZMod p)
    (cover : ∀ x : Fin m → ZMod p, ∃ i, (∑ j, a i j * x j) = 0) :
    ∃ S : Finset (Fin k), S.Nonempty ∧ (∀ j, ∑ i ∈ S, a i j = 0) := by
  classical
  let row (i : Fin k) (x : Fin m → ZMod p) := ∑ j, a i j * x j
  let subsum (S : Finset (Fin k)) (j : Fin m) := ∑ i ∈ S, a i j
  have hexpand (S : Finset (Fin k)) (x : Fin m → ZMod p) :
      (∏ i ∈ S, ZMod.stdAddChar (row i x)) =
        ZMod.stdAddChar (∑ j, subsum S j * x j) := by
    rw [← character_sum]
    congr 1
    simp only [row, subsum, Finset.sum_mul]
    rw [Finset.sum_comm]
  have hzero (x : Fin m → ZMod p) :
      (∑ S : Finset (Fin k), (-1 : ℂ)^S.card *
        ZMod.stdAddChar (∑ j, subsum S j * x j)) = 0 := by
    obtain ⟨i, hi⟩ := cover x
    have hprod : (∏ i, (1 - ZMod.stdAddChar (row i x))) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [row, hi]
    rw [Finset.prod_sub (fun _ : Fin k => (1 : ℂ)) (fun i => ZMod.stdAddChar (row i x))] at hprod
    simpa [hexpand] using hprod
  by_contra! hn
  have hnon (S : Finset (Fin k)) (hS : S ≠ ∅) : subsum S ≠ 0 := by
    obtain ⟨j, hj⟩ := hn S (Finset.nonempty_iff_ne_empty.mpr hS)
    exact fun e => hj (congrFun e j)
  have hall : (∑ S : Finset (Fin k), (-1 : ℂ)^S.card *
      ∑ x : Fin m → ZMod p, ZMod.stdAddChar (∑ j, subsum S j * x j)) = 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun x _ => hzero x
  rw [Finset.sum_eq_single (∅ : Finset (Fin k))] at hall
  · simp [subsum, (Fact.out : p.Prime).ne_zero] at hall
  · intro S _ hne
    rw [orthogonality (subsum S) (hnon S hne), mul_zero]
  · simp

private lemma integer_subset (a : Fin k → Fin m → ℤ)
    (cover : OMA.S_mo_371218.CoversMod p a)
    (bounds : OMA.S_mo_371218.SubsetSumsInRange p a) :
    ∃ S : Finset (Fin k), S.Nonempty ∧ ∀ j, ∑ i ∈ S, a i j = 0 := by
  classical
  obtain ⟨S, hS, hmod⟩ := modular_subset (fun i j => (a i j : ZMod p)) cover
  refine ⟨S, hS, fun j => ?_⟩
  have hd : (p : ℤ) ∣ ∑ i ∈ S, a i j := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    (by push_cast; exact hmod j)
  have hu : ∑ i ∈ S, a i j < (p : ℤ) := calc
    _ ≤ ∑ i ∈ S, max (a i j) 0 := Finset.sum_le_sum fun _ _ => le_max_left _ _
    _ ≤ ∑ i, max (a i j) 0 := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ S) fun _ _ _ => le_max_right _ _
    _ < _ := (bounds j).2
  have hl : -(p : ℤ) < ∑ i ∈ S, a i j := calc
    _ < ∑ i, min (a i j) 0 := (bounds j).1
    _ = (∑ i ∈ univ \ S, min (a i j) 0) + ∑ i ∈ S, min (a i j) 0 :=
      (Finset.sum_sdiff (Finset.subset_univ S)).symm
    _ ≤ ∑ i ∈ S, min (a i j) 0 := add_le_of_nonpos_left
      (Finset.sum_nonpos fun _ _ => min_le_right _ _)
    _ ≤ _ := Finset.sum_le_sum fun _ _ => min_le_left _ _
  by_cases h : 0 ≤ ∑ i ∈ S, a i j
  · exact Int.eq_zero_of_dvd_of_nonneg_of_lt h hu hd
  · have hz : -(∑ i ∈ S, a i j) = 0 := Int.eq_zero_of_dvd_of_nonneg_of_lt
        (by omega) (by omega) (dvd_neg.mpr hd)
    omega

end HyperplaneSubset

open HyperplaneSubset in
theorem OMA.solution : type_of% @OMA.S_mo_371218.main := by
  intro p m n k hp a b L hb cover bounds
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨S, hS, hz⟩ := integer_subset a cover bounds
  refine ⟨S, hS, hz, ?_⟩
  have he : (∑ i ∈ S, fun j => (a i j : ℝ)) = 0 := by
    ext j
    simp only [Finset.sum_apply, Pi.zero_apply]
    exact_mod_cast hz j
  simp_rw [hb]
  rw [← map_sum, he, map_zero]
