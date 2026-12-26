import Mathlib
namespace JointRanks
open Finset

def triangular (j : ℕ) := j*(j+1)/2
def rank (j : ℕ) := j + ((Icc 1 (triangular j)).filter
  (fun i => 3*i ≤ triangular j)).card

theorem formula (j : ℕ) : rank j = j+j*(j+1)/6 := by
  have e : ((Icc 1 (triangular j)).filter (fun i => 3*i ≤ triangular j)) =
      Icc 1 (triangular j/3) := by
    ext i
    simp only [mem_filter,mem_Icc]
    omega
  rw [rank,e,Nat.card_Icc,triangular,Nat.div_div_eq_div_mul]
  omega

theorem periodic (j : ℕ) : rank (j+3) = rank j + j + 5 := by
  rw [formula,formula,show (j+3)*(j+3+1) = j*(j+1)+6*j+12 by ring]
  omega

/-- Exactly one rotation of a nonconstant triple has the first gap minimal
and the following gap strictly larger. -/
def chosen (a b c : ℕ) := a < b ∧ a ≤ c

theorem rotation (a b c : ℕ) :
    (¬ (a = b ∧ b = c)) ↔
    (chosen a b c ∧ ¬chosen b c a ∧ ¬chosen c a b) ∨
    (chosen b c a ∧ ¬chosen c a b ∧ ¬chosen a b c) ∨
    (chosen c a b ∧ ¬chosen a b c ∧ ¬chosen b c a) := by
  unfold chosen
  omega

def gaps (r : ℕ) := ∑ i ∈ range r, (r-3*(i+1))

theorem step (r : ℕ) : gaps (r+3) = gaps r + r := by
  unfold gaps
  rw [sum_range_succ']
  simp only [zero_add,mul_one,Nat.add_sub_cancel]
  congr 1
  rw [sum_range_succ, sum_range_succ]
  have eq : ∀ i, r+3-3*(i+1+1) = r-3*(i+1) := by intro i; omega
  simp_rw [eq]
  rw [show r-3*(r+1+1)=0 by omega,show r-3*(r+1)=0 by omega,add_zero,add_zero]

/-- Normal forms of weight-three primitive tiling necklaces. -/
abbrev Forms (r : ℕ) :=
  Fin 3 ⊕ (Fin 2 × Fin (r-1)) ⊕ (Σ i : Fin r, Fin (r-3*(i.val+1)))

def Triples (r : ℕ) := {x : ℕ × ℕ × ℕ // 0 < x.1 ∧ chosen x.1 x.2.1 x.2.2 ∧
  x.1 + x.2.1 + x.2.2 = r}

def tripleEquiv (r : ℕ) : (Σ i : Fin r, Fin (r-3*(i.val+1))) ≃ Triples r where
  toFun p := ⟨(p.1.val+1, p.1.val+2+p.2.val, r-(2*p.1.val+3+p.2.val)),by
    dsimp [chosen]
    have := p.2.isLt
    omega⟩
  invFun x := ⟨⟨x.val.1-1, by
      have h := x.property
      unfold chosen at h
      omega⟩,⟨x.val.2.1-x.val.1-1,by
        dsimp
        have h := x.property
        unfold chosen at h
        omega⟩⟩
  left_inv := by
    rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
    apply Sigma.ext
    · rfl
    apply heq_of_eq
    apply Fin.ext
    dsimp
    omega
  right_inv := by
    rintro ⟨⟨a,b,c⟩,ha,h,e⟩
    change 0 < a at ha
    change a<b ∧ a≤c at h
    change a+b+c=r at e
    apply Subtype.ext
    change (a-1+1, a-1+2+(b-a-1),r-(2*(a-1)+3+(b-a-1))) = (a,b,c)
    simp only [Prod.mk.injEq]
    omega

theorem card (r : ℕ) : Fintype.card (Forms r) = 3+(2*(r-1)+gaps r) := by
  simp only [Forms,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_sigma]
  rw [Fin.sum_univ_eq_sum_range (fun i => r-3*(i+1))]
  rfl

theorem identity (r : ℕ) (hr : 0 < r) : Fintype.card (Forms r) = rank (r+1) := by
  rw [card]
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases h : r ≤ 3
    · interval_cases r <;> decide
    obtain ⟨m,rfl⟩ : ∃ m, r=m+3 := ⟨r-3,by omega⟩
    have h₀ := ih m (by omega) (by omega)
    rw [step,show m+3+1=m+1+3 by omega,periodic]
    omega
end JointRanks
