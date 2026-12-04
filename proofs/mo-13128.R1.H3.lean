import OMAReductions.R_mo_13128_R1

/-!
For a strictly increasing spectrum, every denominator in its positive rational
weights is nonzero. Multiplying all residue masses by their common denominator
turns balance into equality of natural numbers. Bounded sums, products and
index comparisons decide this test by a primitive recursive predicate.
Searching list codes then recovers a spectrum for every feasible input modulus.

Credit: @PythonProgrammer77
-/
namespace JacobiSpectralSearch

open Finset OMA.S_mo_13128

def productExcept (n i : ℕ) (g : ℕ → ℕ) : ℕ :=
  ∏ j ∈ range n, if j = i then 1 else g j

def gap (x y : ℕ) : ℕ := (x-y) + (y-x)

def denominator (v : List ℕ) (i : ℕ) : ℕ :=
  productExcept v.length i (fun j => gap (v.getD i 0) (v.getD j 0))

def coefficient (v : List ℕ) (i : ℕ) : ℕ :=
  productExcept v.length i (denominator v)

def integerMass (v : List ℕ) (M r : ℕ) : ℕ :=
  ∑ i ∈ range v.length, if v.getD i 0 % M = r then coefficient v i else 0

def scale (v : List ℕ) : ℕ := ∏ i : Fin v.length, denominator v i

theorem omit_fin (n : ℕ) (i : Fin n) (g : ℕ → ℕ) :
    productExcept n i g = ∏ j ∈ (univ.erase i), g j.val := by
  unfold productExcept
  rw [← Fin.prod_univ_eq_prod_range]
  rw [← prod_erase_mul _ _ (mem_univ i)]
  simp only [ite_true, mul_one]
  apply prod_congr rfl
  intro j hj
  simp [Fin.val_ne_of_ne (mem_erase.mp hj).1]

theorem cast_gap (a b : ℕ) : (gap a b : ℚ) = |(a : ℚ) - b| := by
  unfold gap
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h,
      abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]

theorem weight_eq (v : List ℕ) (i : Fin v.length) :
    weight v i = (denominator v i : ℚ)⁻¹ := by
  rw [denominator, omit_fin, Nat.cast_prod]
  unfold weight
  congr 1
  apply prod_congr rfl
  intro j _
  rw [cast_gap, List.getD_eq_getElem v 0 i.isLt, List.getD_eq_getElem v 0 j.isLt]
  rfl

theorem denominator_pos {N : ℕ} {v : List ℕ} (hv : Valid N v) (i : Fin v.length) :
    0 < denominator v i := by
  rw [denominator, omit_fin]
  apply prod_pos
  intro j hj
  have h := hv.2.2.1.injective.ne (mem_erase.mp hj).1.symm
  rw [List.getD_eq_getElem v 0 i.isLt, List.getD_eq_getElem v 0 j.isLt]
  change v[i.val] ≠ v[j.val] at h
  unfold gap
  omega

theorem mass_scaled {N : ℕ} {v : List ℕ} (hv : Valid N v) (M r : ℕ) :
    (integerMass v M r : ℚ) = (scale v : ℚ) * mass v M r := by
  rw [integerMass, ← Fin.sum_univ_eq_sum_range, Nat.cast_sum, mass, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [List.getD_eq_getElem v 0 i.isLt]
  change (↑(if v.get i % M = r then coefficient v i else 0) : ℚ) = _
  split_ifs with h
  · have he : coefficient v i * denominator v i = scale v := by
      rw [coefficient, omit_fin]
      exact prod_erase_mul _ _ (mem_univ i)
    have hd : (denominator v i : ℚ) ≠ 0 := by exact_mod_cast (denominator_pos hv i).ne'
    rw [weight_eq, ← he, Nat.cast_mul, mul_assoc, mul_inv_cancel₀ hd, mul_one]
  · simp

def acceptable (N M : ℕ) (v : List ℕ) : Prop :=
  v.length = N ∧ v.head? = some 0 ∧
  (∀ i < v.length, ∀ j < v.length, i < j → v.getD i 0 < v.getD j 0) ∧
  (∀ i < v.length, v.getD i 0 % 2 = i % 2) ∧
  0 < M ∧ ∀ r < M, integerMass v M r = integerMass v M 0

theorem acceptable_iff (N M : ℕ) (v : List ℕ) :
    acceptable N M v ↔ Valid N v ∧ Balanced v M := by
  constructor
  · rintro ⟨hn, hh, hs, hp, hM, hm⟩
    have hv : Valid N v := by
      refine ⟨hn, hh, ?_, ?_⟩
      · intro i j hij
        simpa [List.getD_eq_getElem _ _ i.isLt, List.getD_eq_getElem _ _ j.isLt] using
          hs i i.isLt j j.isLt hij
      · intro i
        simpa [List.getD_eq_getElem _ _ i.isLt] using hp i i.isLt
    refine ⟨hv, hM, ?_⟩
    intro r s
    have hz : (scale v : ℚ) ≠ 0 := by
      exact_mod_cast (Finset.prod_pos fun i _ => denominator_pos hv i).ne'
    apply mul_left_cancel₀ hz
    rw [← mass_scaled hv, ← mass_scaled hv, hm r r.isLt, hm s s.isLt]
  · rintro ⟨hv, hM, hm⟩
    refine ⟨hv.1, hv.2.1, ?_, ?_, hM, ?_⟩
    · intro i hi j hj hij
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
      exact hv.2.2.1 (show (⟨i,hi⟩ : Fin v.length) < ⟨j,hj⟩ from hij)
    · intro i hi
      rw [List.getD_eq_getElem _ _ hi]
      exact hv.2.2.2 ⟨i,hi⟩
    · intro r hr
      have he := hm ⟨r,hr⟩ ⟨0,hM⟩
      have he' : (integerMass v M r : ℚ) = integerMass v M 0 := by
        simp only [mass_scaled hv]
        exact congrArg ((scale v : ℚ) * ·) he
      exact_mod_cast he'


section
open Primrec
variable {α : Type*} [Primcodable α]

theorem prSum {n : α → ℕ} {g : α → ℕ → ℕ} (hn : Primrec n) (hg : Primrec₂ g) :
    Primrec fun a => ∑ i ∈ range (n a), g a i := by
  have step : Primrec₂ (fun (a : α) (z : ℕ × ℕ) => z.2 + g a z.1) :=
    nat_add.comp (snd.comp snd) (hg.comp fst (fst.comp snd))
  have h : Primrec fun a => Nat.rec (motive := fun _ => ℕ) 0 (fun i s => s + g a i) (n a) :=
    nat_rec' hn (const 0) step
  apply h.of_eq
  intro a
  generalize n a = m
  induction m with
  | zero => simp
  | succ m ih => simp [sum_range_succ, ih]

theorem prProduct {n : α → ℕ} {g : α → ℕ → ℕ} (hn : Primrec n) (hg : Primrec₂ g) :
    Primrec fun a => ∏ i ∈ range (n a), g a i := by
  have step : Primrec₂ (fun (a : α) (z : ℕ × ℕ) => z.2 * g a z.1) :=
    nat_mul.comp (snd.comp snd) (hg.comp fst (fst.comp snd))
  have h : Primrec fun a => Nat.rec (motive := fun _ => ℕ) 1 (fun i s => s * g a i) (n a) :=
    nat_rec' hn (const 1) step
  apply h.of_eq
  intro a
  generalize n a = m
  induction m with
  | zero => simp
  | succ m ih => simp [prod_range_succ, ih]

theorem prBounded {n : α → ℕ} {P : α → ℕ → Prop} (hn : Primrec n) (hp : PrimrecRel P) :
    PrimrecPred fun a => ∀ i < n a, P a i := by
  have h := hp.swap.forall_mem_list.comp (list_range.comp hn) Primrec.id
  exact h.of_eq (fun a => by simp [Function.swap])

theorem prProductExcept {n i : α → ℕ} {g : α → ℕ → ℕ}
    (hn : Primrec n) (hi : Primrec i) (hg : Primrec₂ g) :
    Primrec fun a => productExcept (n a) (i a) (g a) :=
  prProduct hn (Primrec.ite (Primrec.eq.comp snd (hi.comp fst)) (const 1) hg)

theorem prDen {v : α → List ℕ} {i : α → ℕ} (hv : Primrec v) (hi : Primrec i) :
    Primrec fun a => denominator (v a) (i a) := by
  apply prProductExcept (list_length.comp hv) hi
  have hx : Primrec (fun p : α × ℕ => (v p.1).getD (i p.1) 0) :=
    (list_getD 0).comp (hv.comp fst) (hi.comp fst)
  have hy := (list_getD 0).comp (hv.comp fst) (snd (α := α) (β := ℕ))
  exact nat_add.comp (nat_sub.comp hx hy) (nat_sub.comp hy hx)

theorem prCoeff {v : α → List ℕ} {i : α → ℕ} (hv : Primrec v) (hi : Primrec i) :
    Primrec fun a => coefficient (v a) (i a) :=
  prProductExcept (list_length.comp hv) hi (prDen (hv.comp fst) snd)

theorem prMass {v : α → List ℕ} {m r : α → ℕ}
    (hv : Primrec v) (hm : Primrec m) (hr : Primrec r) :
    Primrec fun a => integerMass (v a) (m a) (r a) :=
  prSum (list_length.comp hv)
    (Primrec.ite (Primrec.eq.comp (nat_mod.comp ((list_getD 0).comp (hv.comp fst) snd) (hm.comp fst))
      (hr.comp fst)) (prCoeff (hv.comp fst) snd) (const 0))

theorem prAccept {n m : α → ℕ} {v : α → List ℕ} (hn : Primrec n) (hm : Primrec m)
    (hv : Primrec v) : PrimrecPred fun a => acceptable (n a) (m a) (v a) := by
  have len := list_length.comp hv
  refine (Primrec.eq.comp len hn).and ((Primrec.eq.comp (list_head?.comp hv) (const (some 0))).and ?_)
  have orderCheck : PrimrecPred (fun a => ∀ i < (v a).length, ∀ j < (v a).length,
      i < j → (v a).getD i 0 < (v a).getD j 0) := by
    apply prBounded len
    change PrimrecPred (fun t : α × ℕ => ∀ j < (v t.1).length,
      t.2 < j → (v t.1).getD t.2 0 < (v t.1).getD j 0)
    apply prBounded (len.comp fst)
    change PrimrecPred (fun z : (α × ℕ) × ℕ =>
      z.1.2 < z.2 → (v z.1.1).getD z.1.2 0 < (v z.1.1).getD z.2 0)
    have hi := snd.comp (fst (α := α × ℕ) (β := ℕ))
    have hx := hv.comp (fst.comp (fst (α := α × ℕ) (β := ℕ)))
    have test := (nat_lt.comp hi snd).not.or
      (nat_lt.comp ((list_getD 0).comp hx hi) ((list_getD 0).comp hx snd))
    exact test.of_eq fun _ => by tauto
  refine orderCheck.and ((prBounded len ?_).and ((nat_lt.comp (const 0) hm).and (prBounded hm ?_)))
  · exact Primrec.eq.comp (nat_mod.comp ((list_getD 0).comp (hv.comp fst) snd) (const 2))
      (nat_mod.comp snd (const 2))
  · exact Primrec.eq.comp (prMass (hv.comp fst) (hm.comp fst) snd)
      (prMass (hv.comp fst) (hm.comp fst) (const 0))
end

end JacobiSpectralSearch

theorem OMA.solution : OMA.R_mo_13128_R1.H3 := by
  classical
  intro f hf feasible
  let P (n c : ℕ) := n = 0 ∨ JacobiSpectralSearch.acceptable n (f n) (Denumerable.ofNat (List ℕ) c)
  let Q (p : (ℕ × ℕ) × ℕ) := p.1.1 = 0 ∨
    JacobiSpectralSearch.acceptable p.1.1 p.1.2 (Denumerable.ofNat (List ℕ) p.2)
  have hQ : PrimrecPred Q :=
    (Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 0)).or
      (JacobiSpectralSearch.prAccept (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)
        ((Primrec.ofNat (List ℕ)).comp Primrec.snd))
  have transform : Computable (fun p : ℕ × ℕ => ((p.1, f p.1), p.2)) :=
    (Computable.fst.pair (hf.comp Computable.fst)).pair Computable.snd
  obtain ⟨dec, hdec⟩ := hQ.computablePred
  have hP : ComputablePred (fun p : ℕ × ℕ => P p.1 p.2) :=
    ⟨fun p => dec ((p.1, f p.1), p.2), hdec.comp transform⟩
  have witness (n : ℕ) : ∃ c, P n c := by
    by_cases hn : n = 0
    · exact ⟨0, Or.inl hn⟩
    · obtain ⟨v, hv, hm⟩ := feasible n (Nat.pos_of_ne_zero hn)
      refine ⟨Encodable.encode v, Or.inr ?_⟩
      rw [Denumerable.ofNat_encode]
      exact (JacobiSpectralSearch.acceptable_iff _ _ _).2 ⟨hv, hm⟩
  refine ⟨fun n => Denumerable.ofNat (List ℕ) (Nat.find (witness n)),
    (Computable.ofNat _).comp (Computable.find hP witness), ?_⟩
  intro n hn
  exact (JacobiSpectralSearch.acceptable_iff _ _ _).1 ((Nat.find_spec (witness n)).resolve_left hn.ne')

