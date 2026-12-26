import Mathlib

/-! MO 483143. Turn the subset transform into a weighted count of exact unions. -/
noncomputable section
open Finset
namespace Cover
variable {α : Type*} [DecidableEq α]

def transform (f : Finset α → ℝ) (s : Finset α) : ℝ :=
  ∑ t ∈ s.powerset, (-1 : ℝ)^(s.card-t.card)*f t

def total (f : Finset α → ℝ) (s : Finset α) : ℝ := ∑ t ∈ s.powerset, f t

theorem step (f : Finset α → ℝ) (s : Finset α) (a : α) (ha : a ∉ s) :
    transform f (insert a s) = transform (fun t => f (insert a t) - f t) s := by
  unfold transform
  rw [sum_powerset_insert ha, ← sum_add_distrib]
  apply sum_congr rfl
  intro t ht
  have h := mem_powerset.mp ht
  have he : a ∉ t := fun ha' => ha (h ha')
  have hc := card_le_card h
  rw [card_insert_of_notMem ha, card_insert_of_notMem he,
      show s.card+1-t.card = s.card-t.card+1 by omega,
      show s.card+1-(t.card+1) = s.card-t.card by omega, pow_succ]
  ring

theorem invert (f : Finset α → ℝ) (s : Finset α) : transform (total f) s = f s := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [transform,total]
  | @insert a s ha ih =>
    rw [step _ _ _ ha, ← ih (fun t => f (insert a t))]
    apply sum_congr rfl
    intro t ht
    have he : a ∉ t := fun ht' => ha (mem_powerset.mp ht ht')
    simp [total, sum_powerset_insert he]

theorem restore (f : Finset α → ℝ) (s : Finset α) : total (transform f) s = f s := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp [transform,total]
  | @insert a s ha ih =>
    unfold total
    rw [sum_powerset_insert ha]
    have h : ∑ t ∈ s.powerset, transform f (insert a t) =
        total (transform (fun t => f (insert a t) - f t)) s :=
      sum_congr rfl fun _ ht => step _ _ _ (fun h => ha (mem_powerset.mp ht h))
    rw [h, ih]
    change total (transform f) s + _ = _
    rw [ih]
    ring

def weight (g : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ range (k+1), (k.choose j : ℝ) * ((-1 : ℝ)^(k-j)*g j)

omit [DecidableEq α] in
theorem by_card (g : ℕ → ℝ) (s : Finset α) :
    transform (fun t => g t.card) s = weight g s.card := by
  unfold transform weight
  rw [sum_powerset]
  apply sum_congr rfl
  intro j _
  exact (sum_powersetCard j s (fun a => (-1 : ℝ)^(s.card-a)*g a)).trans
    (nsmul_eq_mul _ _)

def below (F : Finset (Finset α)) (A : Finset α) := F.filter (· ⊆ A)
def covers (F : Finset (Finset α)) (A : Finset α) :=
  F.powerset.filter (fun C => C.biUnion id = A)

theorem group (w : Finset (Finset α) → ℝ) (F : Finset (Finset α)) (A : Finset α) :
    total (fun B => ∑ C ∈ covers F B, w C) A = total w (below F A) := by
  unfold total covers
  simp_rw [sum_filter]
  rw [sum_comm]
  simp_rw [sum_ite_eq,mem_powerset]
  rw [← sum_filter]
  apply congrArg (fun t => ∑ C ∈ t, w C)
  ext C
  simp only [mem_filter,mem_powerset,below,biUnion_subset_iff_forall_subset,id_eq]
  constructor
  · rintro ⟨h,hs⟩ x hx
    exact mem_filter.mpr ⟨h hx,hs x hx⟩
  · intro h
    exact ⟨fun _ hx => (mem_filter.mp (h hx)).1,fun _ hx => (mem_filter.mp (h hx)).2⟩

theorem exact_unions (g : ℕ → ℝ) (F : Finset (Finset α)) (A : Finset α) :
    transform (fun S => g (below F S).card) A =
    ∑ C ∈ covers F A, weight g C.card := by
  let h := fun B => ∑ C ∈ covers F B, weight g C.card
  have he : (fun S => g (below F S).card) = total h := by
    funext S
    unfold h
    rw [group, ← restore (fun t => g t.card) (below F S)]
    exact sum_congr rfl (fun C _ => by rw [by_card])
  rw [he,invert]

def bits (j : ℕ) : ℝ := (j : ℝ) * Real.logb 2 j

theorem q_cover (F : Finset (Finset α)) (A : Finset α) :
    (∑ S ∈ A.powerset, (-1 : ℝ)^(A.card-S.card) *
      ((below F S).card * Real.logb 2 (below F S).card)) =
    ∑ C ∈ covers F A, weight bits C.card := exact_unions bits F A

theorem small : weight bits 0 = 0 ∧ weight bits 1 = 0 ∧ weight bits 2 = 2 := by
  norm_num [weight,bits,Finset.sum_range_succ]

end Cover
