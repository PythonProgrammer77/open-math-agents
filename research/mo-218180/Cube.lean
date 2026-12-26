import Mathlib

/-! MO 218180. Three distinct variables in each clause. A row of the
diagonal pencil is blank (none) or holds one signed clause. -/
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
namespace Cube
variable {n : ℕ}

structure Clause (n : ℕ) where
  i : Fin n
  j : Fin n
  k : Fin n
  a : Bool
  b : Bool
  c : Bool
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k

abbrev Formula (n : ℕ) := Fin (2*n) → Option (Clause n)
def sign (a : Bool) : ℝ := if a then 1 else -1
def sat (x : Fin n → Bool) : Option (Clause n) → Prop
  | none => True
  | some d => x d.i = d.a ∨ x d.j = d.b ∨ x d.k = d.c

def coef (t : Fin n) : Option (Clause n) → ℝ
  | none => 0
  | some d => (if t = d.i then -sign d.a else 0) +
    (if t = d.j then -sign d.b else 0) + (if t = d.k then -sign d.c else 0)

def code (x : Fin n → Bool) : Option (Clause n) → ℝ
  | none => 1
  | some d => 1 - sign (x d.i)*sign d.a - sign (x d.j)*sign d.b - sign (x d.k)*sign d.c

theorem ternary (t : Fin n) (d : Option (Clause n)) :
    coef t d ∈ ({-1,0,1} : Set ℝ) := by
  cases d with
  | none => simp [coef]
  | some d =>
    by_cases hi : t = d.i
    · subst t
      cases h : d.a <;> norm_num [coef,sign,d.ij,d.ik,h]
    by_cases hj : t = d.j
    · subst t
      cases h : d.b <;> norm_num [coef,sign,d.ij.symm,d.jk,h]
    by_cases hk : t = d.k
    · subst t
      cases h : d.c <;> norm_num [coef,sign,d.ik.symm,d.jk.symm,h]
    simp [coef,hi,hj,hk]

theorem truth (x : Fin n → Bool) (d : Option (Clause n)) :
    (‖code x d‖ ≤ 2 ↔ sat x d) ∧ (‖code x d‖ < 3 ↔ sat x d) ∧
    (¬sat x d → code x d = 4) := by
  have aux (i j k a b c : Bool) :
      let v := 1 - sign i*sign a - sign j*sign b - sign k*sign c
      let p := i=a ∨ j=b ∨ k=c
      (‖v‖ ≤ 2 ↔ p) ∧ (‖v‖ < 3 ↔ p) ∧ (¬p → v = 4) := by
    cases i <;> cases j <;> cases k <;> cases a <;> cases b <;> cases c <;>
      norm_num [sign,Real.norm_eq_abs]
  cases d with
  | none => norm_num [code,sat]
  | some d => exact aux (x d.i) (x d.j) (x d.k) d.a d.b d.c

def M (F : Formula n) (t : Fin n) : Matrix (Fin (2*n)) (Fin (2*n)) ℝ :=
  diagonal fun i => coef t (F i)
def A (n : ℕ) : Matrix (Fin (2*n)) (Fin (2*n)) ℝ := diagonal fun _ => 1
def pencil (F : Formula n) (x : Fin n → Bool) :=
  A n + ∑ t, sign (x t) • M F t

theorem allowed (F : Formula n) (t : Fin n) :
    (M F t).IsSymm ∧ ∀ i j, M F t i j ∈ ({-1,0,1} : Set ℝ) := by
  refine ⟨isSymm_diagonal _,fun i j => ?_⟩
  rw [M,diagonal_apply]
  split
  · exact ternary _ _
  · simp

theorem entry (x : Fin n → Bool) (d : Option (Clause n)) :
    1 + ∑ t, sign (x t) * coef t d = code x d := by
  cases d with
  | none => simp [coef, code]
  | some d =>
    simp [coef,code,mul_add,Finset.sum_add_distrib, mul_ite]
    ring

theorem matrix_eq (F : Formula n) (x : Fin n → Bool) :
    pencil F x = diagonal (fun i => code x (F i)) := by
  ext i j
  by_cases h : i=j
  · subst j
    simpa [pencil,A,M,Matrix.sum_apply] using entry x (F i)
  simp [pencil,A,M,Matrix.sum_apply,h]

theorem reduction (F : Formula n) (x : Fin n → Bool) :
    (‖pencil F x‖ ≤ 2 ↔ ∀ i, sat x (F i)) ∧
    (‖pencil F x‖ < 3 ↔ ∀ i, sat x (F i)) := by
  rw [matrix_eq, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
    pi_norm_lt_iff (by norm_num : (0:ℝ) < 3)]
  exact ⟨forall_congr' (fun i => (truth x (F i)).1),
    forall_congr' (fun i => (truth x (F i)).2.1)⟩

theorem violation (F : Formula n) (x : Fin n → Bool)
    (hv : ¬∀ i, sat x (F i)) : ‖pencil F x‖ = 4 := by
  rw [matrix_eq, l2_opNorm_diagonal]
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
    intro i
    by_cases h : sat x (F i)
    · exact ((truth x (F i)).1.mpr h).trans (by norm_num)
    rw [(truth x (F i)).2.2 h]
    norm_num
  · by_contra! hr
    push Not at hv
    obtain ⟨i,hi⟩ := hv
    have h := (pi_norm_lt_iff (by norm_num : (0:ℝ) < 4)).mp hr i
    rw [(truth x (F i)).2.2 hi] at h
    norm_num at h

end Cube
