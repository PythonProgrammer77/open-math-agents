import Mathlib
import OMAStatements.S_oeis_a279143

namespace Rule137
open OMA.S_oeis_a279143

def rule (c e w n s : Bool) : Bool :=
  if c then ((e ^^ w) ^^ (n ^^ s)) else !(e || w || n || s)

theorem lookup (c e w n s : Bool) :
    (137 : ℕ).testBit (c.toNat + 2*(e.toNat+w.toNat+n.toNat+s.toNat)) = rule c e w n s := by
  cases c <;> cases e <;> cases w <;> cases n <;> cases s <;> decide

theorem of_local_rule (f : ℕ → ℤ → ℤ → Bool)
    (base : ∀ i j, f 0 i j = decide (i=0 ∧ j=0))
    (step : ∀ t i j, f (t+1) i j = rule (f t i j) (f t (i+1) j) (f t (i-1) j)
      (f t i (j+1)) (f t i (j-1))) : ∀ t i j, f t i j = cell 137 t i j := by
  intro t
  induction t with
  | zero => exact base
  | succ t ih => intro i j; simp only [step,cell,lookup,ih]

theorem binary_cover (P : ℕ → ℕ → ℕ → Prop) (zero : P 0 0 0)
    (bit : ∀ t x y i j k, i<2 → j<2 → k<2 → P t x y → P (2*t+i) (2*x+j) (2*y+k)) :
    ∀ t x y, P t x y := by
  suffices ∀ n t x y, t+x+y=n → P t x y by exact fun t x y => this _ t x y rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t x y hn
    by_cases h : t+x+y=0
    · obtain ⟨rfl,rfl,rfl⟩ : t=0 ∧ x=0 ∧ y=0 := by omega
      exact zero
    have p := ih (t/2+x/2+y/2) (by omega) (t/2) (x/2) (y/2) rfl
    have q := bit (t/2) (x/2) (y/2) (t%2) (x%2) (y%2) (by omega) (by omega) (by omega) p
    simpa only [Nat.div_add_mod] using q

#print axioms of_local_rule
#print axioms binary_cover
end Rule137
