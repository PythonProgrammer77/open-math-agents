import Mathlib
import OMAStatements.S_oeis_a249280

namespace DecimalBoundary
open OMA.S_oeis_a249280

/-- Normalize a list of column sums in the direction of carry propagation. -/
def narrow (c : ℕ) : List ℕ → List ℕ
  | [] => []
  | s :: t => (s+c)%10 :: narrow ((s+c)/10) t

def carry (c : ℕ) : List ℕ → ℕ
  | [] => c
  | s :: t => carry ((s+c)/10) t

@[simp] theorem narrow_length (c : ℕ) (s : List ℕ) : (narrow c s).length = s.length := by
  induction s generalizing c <;> simp_all [narrow]

theorem narrow_append (c : ℕ) (x y : List ℕ) :
    narrow c (x ++ y) = narrow c x ++ narrow (carry c x) y := by
  induction x generalizing c <;> simp_all [narrow, carry]

theorem carry_append (c : ℕ) (x y : List ℕ) :
    carry c (x ++ y) = carry (carry c x) y := by
  induction x generalizing c <;> simp_all [carry]

/-- The outer produced digits, oriented from either exterior toward the middle. -/
def left (s : List ℕ) (q : ℕ) : List ℕ :=
  let v := (narrow q s.reverse).reverse
  let c := carry q s.reverse
  ((if c = 0 then [] else [c]) ++ v).take s.length

def right (s : List ℕ) := narrow 0 s

theorem right_project (s : List ℕ) (t : ℕ) :
    (right (s ++ [t])).take s.length = right s := by
  unfold right
  rw [narrow_append, ← narrow_length 0 s, List.take_append_length]

theorem left_project (s : List ℕ) (t q : ℕ) :
    (left (s ++ [t]) q).take s.length = left s ((t+q)/10) := by
  simp only [left, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, narrow, carry, List.length_append, List.length_cons, List.length_nil,
    List.take_take, Nat.min_eq_left (by omega : s.length ≤ s.length + (0+1)),
    List.append_assoc, List.append_nil]
  let a := (if carry ((t+q)/10) s.reverse = 0 then [] else [carry ((t+q)/10) s.reverse]) ++
    (narrow ((t+q)/10) s.reverse).reverse
  rw [← List.append_assoc]
  change (a ++ [(t+q)%10]).take s.length = a.take s.length
  apply List.take_append_of_le_length
  simp [a]

theorem numeric_narrow (c : ℕ) (s : List ℕ) :
    Nat.ofDigits 10 (narrow c s) + 10^s.length * carry c s = Nat.ofDigits 10 s + c := by
  induction s generalizing c with
  | nil => simp [narrow, carry, Nat.ofDigits]
  | cons a s ih =>
    simp only [narrow, carry, Nat.ofDigits_cons, List.length_cons, pow_succ]
    have h := ih ((a+c)/10)
    have z := Nat.mod_add_div (a+c) 10
    linear_combination 10 * h + z

def RecurrentEdge {α : Type*} (R : α → α → Prop) (x y : α) :=
  R x y ∧ Relation.ReflTransGen R y x

theorem recurrent_project {α β : Type*} {R : α → α → Prop} {S : β → β → Prop} (f : α → β)
    (h : ∀ x y, R x y → S (f x) (f y)) {x y : α} (e : RecurrentEdge R x y) :
    RecurrentEdge S (f x) (f y) :=
  ⟨h _ _ e.1, Relation.ReflTransGen.lift f h _ _ e.2⟩

#print axioms left_project
#print axioms right_project
#print axioms numeric_narrow
#print axioms recurrent_project
end DecimalBoundary
