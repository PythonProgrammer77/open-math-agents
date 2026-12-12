import Capacity

open SimpleGraph
open scoped BigOperators
namespace RamseyRootPopulations

variable {V : Type*} [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def pattern (K : Finset V) (v : V) : Finset V :=
  K.filter (fun u => G.Adj u v)

/-- Every exterior vertex of a red four-clique belongs to a proper subset cell. -/
theorem proper_pattern {K : Finset V} (hK : G.IsClique K) (cardK : K.card = 4)
    (clear : G.CliqueFree 5) {v : V} (exterior : v ∉ K) :
    pattern G K v ∈ K.powerset.erase K := by
  have sub : pattern G K v ⊆ K := Finset.filter_subset _ _
  refine Finset.mem_erase.mpr ⟨?_, Finset.mem_powerset.mpr sub⟩
  intro h
  have disj : Disjoint K ({v} : Finset V) := by simpa using exterior
  have one : G.IsClique ({v} : Finset V) := by simp
  have avoid : G.CliqueFree (K.card + ({v} : Finset V).card) := by simpa [cardK] using clear
  apply RamseyCapacity.cross_forbidden G disj hK one avoid
  intro a ha b hb
  have hva : a ∈ pattern G K v := h.symm ▸ ha
  obtain rfl := Finset.mem_singleton.mp hb
  exact (Finset.mem_filter.mp hva).2

/-- The actual fibers of the exterior adjacency map exhaust exactly 39 vertices. -/
theorem partition_43 [Fintype V] {K : Finset V} (hK : G.IsClique K) (cardK : K.card = 4)
    (clear : G.CliqueFree 5) (host : Fintype.card V = 43) :
    (K.powerset.erase K).card = 15 ∧
    (∑ S ∈ K.powerset.erase K, ((Finset.univ \ K).filter
      (fun v => pattern G K v = S)).card) = 39 := by
  have mem : K ∈ K.powerset := Finset.mem_powerset.mpr fun _ h => h
  constructor
  · rw [Finset.card_erase_of_mem mem, Finset.card_powerset, cardK]
    decide
  · have fibers := Finset.card_eq_sum_card_fiberwise (s := Finset.univ \ K)
          (t := K.powerset.erase K) (f := pattern G K)
          (fun v hv => proper_pattern G hK cardK clear (Finset.mem_sdiff.mp hv).2)
    rw [← fibers, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, host, cardK]

/-- The Boolean-lattice upper sum in one coordinate and its inverse. -/
def up (f : Bool → ℤ) : Bool → ℤ
  | false => f false + f true
  | true => f true

def down (f : Bool → ℤ) : Bool → ℤ
  | false => f false - f true
  | true => f true

theorem down_up (f : Bool → ℤ) (i : Bool) : down (up f) i = f i := by
  cases i <;> simp [up, down]

abbrev Cube := Bool → Bool → Bool → Bool → ℤ
abbrev Operator := (Bool → ℤ) → Bool → ℤ

def at_a (op : Operator) (f : Cube) : Cube :=
  fun a b c d => op (fun x => f x b c d) a

theorem inverse_a (f : Cube) : at_a down (at_a up f) = f := by
  funext a b c d
  exact down_up (fun x => f x b c d) a

def at_b (op : Operator) (f : Cube) : Cube :=
  fun a b c d => op (fun x => f a x c d) b

theorem inverse_b (f : Cube) : at_b down (at_b up f) = f := by
  funext a b c d
  exact down_up (fun x => f a x c d) b

def at_c (op : Operator) (f : Cube) : Cube :=
  fun a b c d => op (fun x => f a b x d) c

theorem inverse_c (f : Cube) : at_c down (at_c up f) = f := by
  funext a b c d
  exact down_up (fun x => f a b x d) c

def at_d (op : Operator) (f : Cube) : Cube :=
  fun a b c d => op (fun x => f a b c x) d

theorem inverse_d (f : Cube) : at_d down (at_d up f) = f := by
  funext a b c d
  exact down_up (fun x => f a b c x) d

/-- The upper-set marginals recover all sixteen cells by finite differences. -/
theorem mobius_check (f : Cube) :
    at_a down (at_b down (at_c down (at_d down
      (at_d up (at_c up (at_b up (at_a up f))))))) = f := by
  rw [inverse_d, inverse_c, inverse_b, inverse_a]

#print axioms proper_pattern
#print axioms partition_43
#print axioms mobius_check
end RamseyRootPopulations
