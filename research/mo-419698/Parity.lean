import Mathlib

namespace TwoRanks
open Finset
abbrev Bit := ZMod 2

def χ (v : Bit) : ℤ := if v = 0 then 1 else -1

theorem add (a b : Bit) : χ (a+b) = χ a * χ b := by
  revert a b
  decide

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [Fintype X] [Fintype Y]

theorem cancellation (g : X → Bit) (u : X) (h : ∀ x, g (x+u) = g x + 1) :
    ∑ x, χ (g x) = 0 := by
  have h1 : χ 1 = -1 := by decide
  have e : ∑ x, χ (g (x+u)) = ∑ x, χ (g x) :=
    Equiv.sum_comp (Equiv.addRight u) (fun x => χ (g x))
  simp_rw [h,add,h1,mul_neg_one] at e
  rw [sum_neg_distrib] at e
  omega

open scoped Classical in
theorem orthogonal (f : X →+ Bit) (d : Bit) :
    ∑ x, χ (f x+d) = if f = 0 then (Fintype.card X : ℤ)*χ d else 0 := by
  split
  next h => simp [h]
  next h =>
    obtain ⟨u,hu⟩ : ∃ u, f u ≠ 0 := by
      by_contra! bad
      exact h (by ext x; exact bad x)
    have one : f u = 1 := (show ∀ x : Bit, x ≠ 0 → x = 1 by decide) (f u) hu
    apply cancellation _ u
    intro x
    rw [map_add,one]
    abel

variable (a : X →+ Bit) (B : Y →+ (X →+ Bit)) (b : Y →+ Bit) (c : Bit)

def bias := ∑ y : Y, ∑ x : X, χ ((a + B y) x + (c+b y))

open scoped Classical in
theorem eliminate :
    bias a B b c = (Fintype.card X : ℤ) *
      ∑ y : Y, if a + B y = 0 then χ (c+b y) else 0 := by
  unfold bias
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  rw [orthogonal]
  split <;> simp

open scoped Classical in
theorem inconsistent (bad : ∀ y, a + B y ≠ 0) : bias a B b c = 0 := by
  simp [eliminate,bad]

theorem kernel_flip (k : Y) (hk : B k = 0) (hb : b k = 1) :
    bias a B b c = 0 := by
  unfold bias
  rw [sum_comm]
  apply sum_eq_zero
  intro x _
  apply cancellation _ k
  intro y
  rw [map_add,map_add,hk,hb,add_zero]
  abel

open scoped Classical in
theorem constant_fiber (y₀ : Y) (hy : a + B y₀ = 0) (hb : ∀ k, B k = 0 → b k = 0) :
    bias a B b c = (Fintype.card X : ℤ) * (Nat.card B.ker : ℤ) * χ (c+b y₀) := by
  rw [eliminate,mul_assoc]
  congr 1
  have tr := Equiv.sum_comp (Equiv.addRight y₀)
    (fun y => if a + B y = 0 then χ (c+b y) else 0)
  rw [← tr]
  have eq (k : Y) : (if a + B (k+y₀) = 0 then χ (c+b (k+y₀)) else 0) =
      if B k = 0 then χ (c+b y₀) else 0 := by
    rw [map_add,add_left_comm,hy,add_zero]
    split
    next h => rw [map_add,hb k h,zero_add]
    rfl
  change (∑ k : Y, if a + B (k+y₀) = 0 then χ (c+b (k+y₀)) else 0) = _
  simp_rw [eq]
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have card : Nat.card B.ker = (univ.filter fun y => B y = 0).card := by
    change Nat.card {y : Y // B y = 0} = _
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [card]

end TwoRanks
