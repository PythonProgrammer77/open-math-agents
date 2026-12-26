import Mathlib

/-!
# A functional graph formula for the Cartan determinant, MO 324534

The proof replaces the outgoing edge at one root and uses the determinant
lemma for a rank-one update. All matrices in this file are over the integers.
-/

noncomputable section
namespace Winding
open Matrix Finset Function
variable {I : Type} [DecidableEq I]
def unit (i j : I) : ℤ := if i = j then 1 else 0
def Hits (f : I → I) (r i : I) := ∃ k : ℕ, f^[k] i = r
def Rooted (f : I → I) (r : I) := ∀ i, Hits f r i

def cut (f : I → I) (r : I) : Matrix I I ℤ :=
  of fun i j => unit i j - if i = r then 0 else unit (f i) j

def jump (f : I → I) (p : I → ℤ) (r : I) : Matrix I I ℤ :=
  of fun i j => unit i j - unit (f i) j + p i * unit r j

variable [Fintype I]
lemma cut_yes {f : I → I} {r : I} (h : Rooted f r) : (cut f r).det = 1 := by
  have diag (i : I) : cut f r i i = 1 := by
    by_cases e : i = r
    · simp [cut,unit,e]
    have hn : f i ≠ i := by
      intro he
      obtain ⟨k,hk⟩ := h i
      rw [iterate_fixed he] at hk
      contradiction
    simp [cut,unit,e,hn]
  rw [← det_transpose,det_apply',sum_eq_single_of_mem 1 (mem_univ 1)]
  · simp [diag]
  intro σ _ hσ
  suffices hp : (∏ i, (cut f r)ᵀ (σ i) i) = 0 by rw [hp,mul_zero]
  by_contra hn
  have ne (i : I) : cut f r i (σ i) ≠ 0 :=
    fun hz => hn (prod_eq_zero (mem_univ i) hz)
  have fixed (i : I) (hi : σ i ≠ i) : σ (f i) ≠ f i := by
    have he : f i = σ i := by
      by_contra hne
      have := ne i
      simp [cut,unit,Ne.symm hi,hne] at this
    rw [he]
    exact fun hh => hi (σ.injective hh)
  have er : σ r = r := by
    by_contra en
    have := ne r
    simp [cut,unit,Ne.symm en] at this
  apply hσ
  ext i
  by_contra hi
  change σ i ≠ i at hi
  have ha (k : ℕ) : σ (f^[k] i) ≠ f^[k] i := by
    induction k with
    | zero => exact hi
    | succ k ih => rw [iterate_succ_apply']; exact fixed _ ih
  obtain ⟨k,hk⟩ := h i
  exact ha k (by rw [hk,er])

lemma cut_no {f : I → I} {r : I} (h : ¬ Rooted f r) : (cut f r).det = 0 := by
  classical
  let v : I → ℤ := fun i => if Hits f r i then 0 else 1
  have hv : cut f r *ᵥ v = 0 := by
    funext i
    have hr : Hits f r r := ⟨0,rfl⟩
    by_cases e : i = r
    · subst i
      simp [mulVec,dotProduct,cut,unit]
      simp [v,hr]
    have step : Hits f r i ↔ Hits f r (f i) := by
      constructor
      · rintro ⟨_|k,hk⟩
        · exact (e hk).elim
        · exact ⟨k,hk⟩
      · rintro ⟨k,hk⟩
        exact ⟨k+1,hk⟩
    simp [mulVec,dotProduct,cut,unit,e,sub_mul,sum_sub_distrib]
    simp [v,step]
  by_contra he
  have hz := eq_zero_of_mulVec_eq_zero he hv
  unfold Rooted at h
  obtain ⟨i,hi⟩ := not_forall.mp h
  have := congrFun hz i
  simp [v,hi] at this

def bump (a b : I → ℤ) : Matrix I I ℤ :=
  1 + replicateCol Unit a * replicateRow Unit b

lemma bump_det (a b : I → ℤ) : (bump a b).det = 1 + ∑ i, b i * a i :=
  det_one_add_replicateCol_mul_replicateRow _ _

lemma bump_mul (a b : I → ℤ) (M : Matrix I I ℤ) (i j : I) :
    (bump a b * M) i j = M i j + a i * ∑ t, b t * M t j := by
  rw [bump,add_mul,one_mul,Matrix.add_apply,Matrix.mul_apply,Finset.mul_sum]
  congr 1
  apply sum_congr rfl
  intros; simp [Matrix.mul_apply,mul_assoc]

def Stable (f : I → I) (c : I → ℤ) : Prop :=
  ∀ a : I → ℤ, ∑ i, c i * a (f i) = ∑ i, c i * a i

lemma jump_det (f : I → I) (p c : I → ℤ) (r : I) (hc : Stable f c) (hr : c r = 1) :
    (jump f p r).det = (∑ i, c i * p i) * (cut f r).det := by
  let s := ∑ i, c i * p i
  let q (i : I) := if i = r then s-1 else p i
  let b (i : I) := c i - unit r i
  have lhs : (bump (unit r) b).det = 1 := by
    rw [bump_det]
    simp [unit,b,hr]
  have rhs : (bump q (unit r)).det = s := by
    rw [bump_det]
    simp [unit]
    simp [q]
  have z (j : I) : ∑ i, b i * jump f p r i j = s * unit r j - jump f p r r j := by
    have hm : (∑ i, c i * jump f p r i j) = s * unit r j := by
      simp only [jump,of_apply,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
      rw [hc (fun i => unit i j)]
      simp [s,sum_mul,mul_assoc]
    simp only [b,sub_mul,sum_sub_distrib,hm]
    simp [unit]
  have he : bump (unit r) b * jump f p r = bump q (unit r) * cut f r := by
    ext i j
    rw [bump_mul,bump_mul,z]
    have e : ∑ t, unit r t * cut f r t j = unit r j := by
      simp [unit,cut]
    rw [e]
    by_cases hi : i = r
    · subst i; simp [cut,q,unit];split <;> ring
    · simp [unit,hi,Ne.symm hi,cut,jump,q]
  have hd := congrArg Matrix.det he
  rw [det_mul,det_mul,lhs,rhs,one_mul] at hd
  exact hd

def visits (f : I → I) (r : I) (i : I) : ℤ :=
  ∑ k ∈ range (minimalPeriod f r), unit (f^[k] r) i

lemma visit_sum (f : I → I) (r : I) (a : I → ℤ) :
    ∑ i, visits f r i * a i = ∑ k ∈ range (minimalPeriod f r), a (f^[k] r) := by
  simp only [visits,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => by simp [unit]

lemma visit_stable (f : I → I) (r : I) : Stable f (visits f r) := by
  intro a
  rw [visit_sum f r (fun i => a (f i)),visit_sum]
  have h := Finset.sum_range_sub' (fun k => a (f^[k] r)) (minimalPeriod f r)
  simp only [iterate_zero_apply,iterate_minimalPeriod,iterate_succ_apply',
    sum_sub_distrib,sub_self] at h
  exact (sub_eq_zero.mp h).symm

omit [Fintype I] in
lemma visit_root {f : I → I} {r : I} (hr : r ∈ periodicPts f) : visits f r r = 1 := by
  have h := minimalPeriod_pos_of_mem_periodicPts hr
  rw [visits,sum_eq_single_of_mem 0 (mem_range.mpr h)]
  · simp [unit]
  · intro k hk hne
    exact if_neg fun he => hne ((iterate_eq_iterate_iff_of_lt_minimalPeriod
      (mem_range.mp hk) h).mp he)

def band (s : I → I) (l : I → ℕ) : Matrix I I ℤ :=
  of fun i j => ∑ k ∈ range (l i), unit (s^[k] i) j

def target (s : I → I) (l : I → ℕ) (i : I) := s^[l i] i

lemma telescope (s : I → I) (l : I → ℕ) (r : I) :
    band s l * jump s (fun _ => 1) r = jump (target s l) (fun i => l i) r := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [band,of_apply,sum_mul]
  rw [sum_comm]
  have e (k : ℕ) :
      ∑ t, unit (s^[k] i) t * jump s (fun _ => 1) r t j =
      unit (s^[k] i) j - unit (s^[k+1] i) j + unit r j := by
    simp only [unit,ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
    simp [jump,unit,iterate_succ_apply']
  simp_rw [e]
  rw [sum_add_distrib,sum_range_sub' (fun k => unit (s^[k] i) j)]
  simp [jump,target]

lemma det_formula (s : I → I) (l : I → ℕ) (r : I) (hs : Rooted s r)
    (hu : Stable s (fun _ => 1)) (hr : r ∈ periodicPts (target s l)) :
    (band s l).det * (Fintype.card I : ℤ) =
      (∑ k ∈ range (minimalPeriod (target s l) r), (l ((target s l)^[k] r) : ℤ)) *
      (cut (target s l) r).det := by
  have h := congrArg Matrix.det (telescope s l r)
  rw [det_mul,jump_det s _ _ r hu rfl,cut_yes hs,
    jump_det _ _ _ r (visit_stable _ _) (visit_root hr),visit_sum] at h
  simpa using h

section Cyclic
variable {n : ℕ} [NeZero n]
def shift (x : ZMod n) := x + 1
omit [NeZero n] in
lemma iterate_shift (x : ZMod n) (k : ℕ) : shift^[k] x = x + k := by
  induction k with
  | zero => simp
  | succ k ih => rw [iterate_succ_apply',ih];simp [shift,add_assoc]

lemma shift_rooted (r : ZMod n) : Rooted shift r := by
  intro i
  exact ⟨(r-i).val,by rw [iterate_shift,ZMod.natCast_zmod_val];abel⟩

lemma shift_stable (n : ℕ) [NeZero n] : Stable (shift : ZMod n → ZMod n) (fun _ => 1) := by
  intro a
  exact Fintype.sum_equiv (Equiv.addRight 1) _ _ fun _ => rfl

def steps (w : ℕ) (v : ZMod n → Bool) (i : ZMod n) : ℕ := if v i then w-1 else w
abbrev nextOf (w : ℕ) (v : ZMod n → Bool) := target shift (steps w v)

def cartan (w : ℕ) (v : ZMod n → Bool) :
    Matrix (ZMod n ⊕ {i // v i}) (ZMod n ⊕ {i // v i}) ℤ :=
  fromBlocks (band shift (fun _ => w))
    (of fun i j => unit i j.val)
    (of fun i j => unit (shift^[w-1] i.val) j) 1

lemma reduce (w : ℕ) (hw : 1 ≤ w) (v : ZMod n → Bool) :
    (cartan w v).det = (band shift (steps w v)).det := by
  let B : Matrix (ZMod n) {i // v i} ℤ := of fun i j => unit i j.val
  let C : Matrix {i // v i} (ZMod n) ℤ := of fun i j => unit (shift^[w-1] i.val) j
  change (fromBlocks (band shift (fun _ => w)) B C 1).det = _
  let : Invertible (1 : Matrix {i // v i} {i // v i} ℤ) := invertibleOne
  rw [det_fromBlocks₂₂,invOf_one,Matrix.mul_one,det_one,one_mul]
  congr 1
  ext i j
  rw [Matrix.sub_apply,Matrix.mul_apply]
  by_cases h : v i = true
  · rw [sum_eq_single_of_mem (⟨i,h⟩ : {i // v i}) (mem_univ _)]
    · simp only [B,C,of_apply,unit,↓reduceIte,one_mul,band,steps,h]
      have e := sum_range_succ (fun k => unit (shift^[k] i) j) (w-1)
      rw [Nat.sub_add_cancel hw] at e
      simp only [unit] at e
      rw [e];ring
    · intro k _ hk
      have he : i ≠ k.val := fun e => hk (Subtype.ext e.symm)
      simp [B,unit,he]
  · have he (k : {i // v i}) : i ≠ k.val := fun e => h (e.symm ▸ k.property)
    simp [B,unit,he,band,steps,h]

def lengthSum (w : ℕ) (v : ZMod n → Bool) (r : ZMod n) : ℤ :=
  ∑ k ∈ range (minimalPeriod (nextOf w v) r), (steps w v ((nextOf w v)^[k] r) : ℤ)

open scoped Classical
theorem formula (w : ℕ) (hw : 1 ≤ w) (v : ZMod n → Bool) (r : ZMod n)
    (hr : r ∈ periodicPts (nextOf w v)) :
    (cartan w v).det * (n : ℤ) =
      if Rooted (nextOf w v) r then lengthSum w v r else 0 := by
  classical
  rw [reduce w hw]
  have h := det_formula shift (steps w v) r (shift_rooted r) (shift_stable n) hr
  rw [ZMod.card] at h
  split
  · rename_i e
    rw [cut_yes e,mul_one] at h
    exact h
  · rename_i e
    rw [cut_no e,mul_zero] at h
    exact h

lemma some_periodic (f : ZMod n → ZMod n) : ∃ r, r ∈ periodicPts f := by
  obtain ⟨m,k,e,hne⟩ : ∃ m k : ℕ, f^[m] 0 = f^[k] 0 ∧ m ≠ k := by
    simpa [Injective] using not_injective_infinite_finite (f^[·] (0 : ZMod n))
  have aux (i j : ℕ) (h : i < j) (he : f^[i] 0 = f^[j] 0) :
      f^[i] 0 ∈ periodicPts f := by
    refine mk_mem_periodicPts (show 0 < j-i by omega) ?_
    change f^[j-i] (f^[i] 0) = f^[i] 0
    rw [← iterate_add_apply,Nat.sub_add_cancel h.le,he]
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨_,aux _ _ h e⟩
  · exact ⟨_,aux _ _ h e.symm⟩

theorem classification (w : ℕ) (hw : 2 ≤ w) (v : ZMod n → Bool) :
    (cartan w v).det = 1 ↔
      ∃ r, r ∈ periodicPts (nextOf w v) ∧ Rooted (nextOf w v) r ∧
          lengthSum w v r = (n : ℤ) := by
  classical
  have hn : (n:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne n
  constructor
  · intro he
    obtain ⟨r,hr⟩ := some_periodic (nextOf w v)
    have h := formula w (by omega) v r hr
    rw [he,one_mul] at h
    split at h
    · exact ⟨r,hr,by assumption,h.symm⟩
    · contradiction
  · rintro ⟨r,hr,hf,hl⟩
    have h := formula w (by omega) v r hr
    rw [if_pos hf,hl] at h
    exact mul_right_cancel₀ hn (h.trans (one_mul _).symm)


omit [NeZero n] in
/-- For the range of widths in the question the band uses ordinary 0/1 entries. -/
theorem ordinary_band (w : ℕ) (hw : w ≤ n) (i j : ZMod n) :
    band shift (fun _ => w) i j = if ∃ k : ℕ, k < w ∧ i + k = j then 1 else 0 := by
  simp only [band,of_apply,iterate_shift]
  split
  · rename_i hx
    obtain ⟨k,hk,he⟩ := hx
    rw [sum_eq_single_of_mem k (mem_range.mpr hk)]
    · simp [unit,he]
    · intro b hb hne
      refine if_neg (fun h => hne ?_)
      have eq : (b : ZMod n) = k := add_left_cancel (h.trans he.symm)
      have e := congrArg ZMod.val eq
      rwa [ZMod.val_natCast_of_lt ((mem_range.mp hb).trans_le hw),
        ZMod.val_natCast_of_lt (hk.trans_le hw)] at e
  · rename_i h
    exact sum_eq_zero fun k hk => if_neg fun he => h ⟨k,mem_range.mp hk,he⟩

end Cyclic
end Winding
