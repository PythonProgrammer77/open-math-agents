import Mathlib

/-!
# The first collision law of two synchronous planar random walks
MathOverflow 411878. A history contains one ordered pair of independent
uniform directions at each time. Counts here are exact integers.
-/

namespace Collision
open Finset
abbrev Point := ℤ × ℤ
abbrev Move := Fin 4 × Fin 4
abbrev History (n : ℕ) := Fin n → Move

def step (i : Fin 4) : Point := ![(1,0),(-1,0),(0,1),(0,-1)] i

/-- Separation B - A after one ordered pair of moves. -/
def advance (p : Point) (d : Move) : Point := p + step d.2 - step d.1

/-- One precisely when the separation first equals zero at the end of the history. -/
def first : (n : ℕ) → Point → History n → ℕ
  | 0, p, _ => if p = 0 then 1 else 0
  | n+1, p, w => if p = 0 then 0 else first n (advance p (w 0)) (Fin.tail w)

def hits (n : ℕ) (p : Point) := ∑ w : History n, first n p w

def probability (n : ℕ) (p : Point) : ℚ := (hits n p : ℚ) / Fintype.card (History n)

@[simp] theorem hits_initial (p : Point) : hits 0 p = if p = 0 then 1 else 0 := by
  simp [hits, first]

@[simp] theorem hits_from_zero (n : ℕ) : hits (n+1) 0 = 0 := by
  simp [hits, first]

theorem hits_step (n : ℕ) {p : Point} (hp : p ≠ 0) :
    hits (n+1) p = ∑ d : Move, hits n (advance p d) := by
  unfold hits
  rw [← Fintype.sum_prod_type' (fun d w => first n (advance p d) w)]
  symm
  apply Fintype.sum_equiv (Fin.consEquiv (n := n) (fun _ => Move))
  rintro ⟨d,w⟩
  change first n (advance p d) w = first (n+1) p (Fin.cons d w)
  simp [first, hp]

/-- Binomial coefficient extended by zero on negative lower indices. -/
def bin (n : ℕ) (k : ℤ) : ℕ := if k < 0 then 0 else n.choose k.toNat

lemma pascal (n : ℕ) (k : ℤ) : bin (n+1) k = bin n (k-1) + bin n k := by
  rcases lt_trichotomy k 0 with h|h|h
  · simp [bin,h,show k-1 < 0 by omega]
  · subst k; simp [bin]
  · have e : k.toNat = (k-1).toNat + 1 := by omega
    simp only [bin, if_neg (show ¬ k < 0 by omega), if_neg (show ¬ k-1 < 0 by omega),
      e, Nat.choose_succ_succ]

def axis (n : ℕ) (s : ℤ) : ℕ :=
  if s % 2 = 0 then bin (2*n) (n + s/2) else 0

lemma axis_step (n : ℕ) (s : ℤ) :
    axis (n+1) s = axis n (s-2) + 2 * axis n s + axis n (s+2) := by
  have h1 : (s-2)%2 = s%2 := by omega
  have h2 : (s+2)%2 = s%2 := by omega
  by_cases h : s % 2 = 0
  · simp only [axis,h1,h2,h,if_true, Nat.cast_add, Nat.cast_one,
      show 2*(n+1) = 2*n+1+1 by omega, pascal]
    rw [show (n:ℤ)+1+s/2-1-1 = n+(s-2)/2 by omega,
      show (n:ℤ)+1+s/2-1 = n+s/2 by omega, show (n:ℤ)+1+s/2 = n+(s+2)/2 by omega]
    omega
  · simp [axis,h1,h2,h]

lemma axis_initial (s : ℤ) : axis 0 s = if s = 0 then 1 else 0 := by
  by_cases h : s = 0
  · simp [h,axis,bin]
  rw [if_neg h]
  by_cases he : s % 2 = 0
  · by_cases hn : s / 2 < 0
    · simp [axis,bin,he,hn]
    · simp [axis,bin,he,hn,Nat.choose_eq_zero_of_lt (show 0 < (s/2).toNat by omega)]
  · simp [axis,he]

def kernel (n : ℕ) (p : Point) := axis n (p.1+p.2) * axis n (p.1-p.2)

@[simp] lemma kernel_initial (p : Point) : kernel 0 p = if p = 0 then 1 else 0 := by
  rcases p with ⟨a,b⟩
  simp only [kernel,axis_initial,Prod.mk_eq_zero]
  split_ifs <;> omega

set_option maxHeartbeats 800000 in
theorem kernel_step (n : ℕ) (p : Point) :
    kernel (n+1) p = ∑ d : Move, kernel n (advance p d) := by
  rcases p with ⟨a,b⟩
  simp only [kernel,axis_step,Fintype.sum_prod_type,Fin.sum_univ_succ,Finset.univ_eq_empty,
    Finset.sum_empty, add_zero, advance, Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add]
  norm_num [step, Fin.succ]
  ring_nf

/-- Renewal identity for the first meeting. No probabilistic limit is used. -/
theorem renewal (n : ℕ) (p : Point) :
    kernel n p = ∑ j ∈ range (n+1), hits j p * kernel (n-j) 0 := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']
    by_cases hp : p = 0
    · subst p; simp
    simp only [Nat.succ_sub_succ_eq_sub, hits_initial, if_neg hp,
      zero_mul, add_zero]
    rw [kernel_step]
    simp_rw [ih, hits_step _ hp, Finset.sum_mul]
    exact Finset.sum_comm

/-- An algorithm in terms of binomial coefficients, with no walk enumeration. -/
def count (p : Point) (n : ℕ) : ℕ :=
  kernel n p - ∑ j ∈ range n, if j < n then count p j * kernel (n-j) 0 else 0
termination_by n
decreasing_by assumption

theorem hits_formula (p : Point) (n : ℕ) : hits n p = count p n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [count]
    have e := renewal n p
    rw [sum_range_succ, Nat.sub_self, kernel_initial, if_pos rfl, mul_one] at e
    have s : (∑ j ∈ range n, hits j p * kernel (n-j) 0) =
        ∑ j ∈ range n, if j < n then count p j * kernel (n-j) 0 else 0 := by
      exact sum_congr rfl fun j hj => by rw [if_pos (mem_range.mp hj), ih j (mem_range.mp hj)]
    rw [s] at e
    omega

/-- Full finite-time probability mass function, including initial collisions. -/
theorem collision_law (a b : ℤ) (n : ℕ) :
    probability n (a,b) = (count (a,b) n : ℚ) / 16 ^ n := by
  simp [probability, History, Move, hits_formula]

theorem no_collision (a b : ℤ) (ho : (a+b)%2 = 1) (n : ℕ) :
    probability n (a,b) = 0 := by
  rw [collision_law, count]
  simp [kernel,axis,ho]

end Collision
