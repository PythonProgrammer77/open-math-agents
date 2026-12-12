import Mathlib.Combinatorics.SimpleGraph.CycleGraph

namespace PentagonNecklace

open SimpleGraph
private abbrev C := cycleGraph 5

private theorem rotation : ∀ a b r : Fin 5, C.Adj a b → C.Adj (a+r) (b+r) := by decide
private theorem connector : ∀ u v a b : Fin 5,
    C.Adj ((u-v)+a) b → C.Adj (u+a) (v+b) := by decide

private def Step (d x y : Fin 5) : Prop := C.Adj (d+x) y
private instance (d x y : Fin 5) : Decidable (Step d x y) :=
  inferInstanceAs (Decidable (C.Adj (d+x) y))

private theorem four : ∀ d a b : Fin 5, ∃ i j k : Fin 5,
    Step d a i ∧ Step d i j ∧ Step d j k ∧ Step d k b := by decide
private theorem nextStep : ∀ d a : Fin 5, ∃ b : Fin 5, Step d a b := by decide

private theorem chain (d : Fin 5) (k : ℕ) (a b : Fin 5) :
    ∃ f : ℕ → Fin 5, f 0 = a ∧ f (4+k) = b ∧
      ∀ i < 4+k, Step d (f i) (f (i+1)) := by
  induction k generalizing a with
  | zero =>
    obtain ⟨x, y, z, h₁, h₂, h₃, h₄⟩ := four d a b
    refine ⟨(fun | 0 => a | 1 => x | 2 => y | 3 => z | _ => b), rfl, rfl, ?_⟩
    intro i hi
    have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases choices with rfl | rfl | rfl | rfl <;> assumption
  | succ k ih =>
    obtain ⟨x, hx⟩ := nextStep d a
    obtain ⟨f, h₀, hend, edges⟩ := ih x
    refine ⟨(fun | 0 => a | i+1 => f i), rfl, hend, ?_⟩
    intro i hi
    cases i with
    | zero =>
      change Step d a (f 0)
      rw [h₀]
      exact hx
    | succ i => exact edges i (by omega)

/-- A cyclic necklace has n copies of K, with the right port in copy i
joined to the left port in copy i+1. Identifying copy n with copy 0 closes it. -/
def NecklaceColourable {V : Type*} (K : SimpleGraph V) (left right : V) (n : ℕ) : Prop :=
  ∃ colour : ℕ → V → Fin 5, colour n = colour 0 ∧
    (∀ i < n, ∀ ⦃x y⦄, K.Adj x y → C.Adj (colour i x) (colour i y)) ∧
    (∀ i < n, C.Adj (colour i right) (colour (i+1) left))

/-- In the cyclic cover obtained by twisting a single edge, removing that
edge gives K. For every sheet count at least four this is an exact criterion. -/
theorem necklace_iff {V : Type*} (K : SimpleGraph V) (left right : V) (k : ℕ) :
    NecklaceColourable K left right (4+k) ↔ Nonempty (K →g C) := by
  constructor
  · rintro ⟨f, _, h, _⟩
    exact ⟨⟨f 0, fun {_ _} hxy => h 0 (by omega) hxy⟩⟩
  · rintro ⟨f⟩
    obtain ⟨r, h₀, hend, edges⟩ := chain (f right - f left) k 0 0
    refine ⟨fun i v => f v + r i, ?_, ?_, ?_⟩
    · simp only [hend, h₀]
    · intro i hi x y hxy
      exact rotation _ _ _ (f.map_adj hxy)
    · intro i hi
      exact connector _ _ _ _ (edges i hi)

#print axioms necklace_iff

end PentagonNecklace
