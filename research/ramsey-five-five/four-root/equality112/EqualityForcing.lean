module
public import Mathlib.Combinatorics.SimpleGraph.Clique

public section
namespace RamseyEquality112

/-- Every blue-contact subset of the opposite root has no blue four. -/
theorem row_avoids_four {V : Type*} (G : SimpleGraph V) (blue : Gᶜ.CliqueFree 5)
    (y : V) (A : Finset V) (allBlue : ∀ v ∈ A, Gᶜ.Adj y v) : ¬Gᶜ.IsNClique 4 A := by
  classical
  intro four
  exact blue (insert y A) (four.insert allBlue)

/-- A bound on the blue-contact radius becomes a degree bound in the opposite neighborhood. -/
theorem complementary_degree {d privateCount opposite : ℕ}
    (partition : d = 1 + privateCount + opposite) (radius : privateCount ≤ 13) :
    d ≤ opposite + 14 := by omega

/-- A local maximum is attained precisely when the opposite triangle count reaches its lower endpoint. -/
theorem opposite_endpoint {t b L U : ℕ} (identity : t+b=L) (cap : t≤U) (hU : U≤L) :
    L-U ≤ b ∧ (t = U ↔ b = L-U) := by omega

/-- Numeric consequence for a 22-regular red graph. -/
theorem forces_112 {red blue : ℕ} (identity : red+blue=201) (maximum : red≤112) :
    89≤blue ∧ (red=112 ↔ blue=89) := by omega

/-- The two finite obstructions apply after sorting the three triangle counts. -/
theorem saturated_triangle_deficit {a b c e : ℕ} (hba : b≤a) (hcb : c≤b)
    (ceiling : a≤112) (two_maxima : b≤111)
    (next_equality : a=112 → b=111 → c≠111) (identity : e+a+b+c=353) :
    20≤e ∧ a+b+c≤333 := by omega

/-- On the next equality level, specifying the maximum forces the two remaining counts. -/
theorem next_forced {a b c e : ℕ} (ha : a=112) (hcb : c≤b) (hb : b≤111)
    (he : e=20) (identity : e+a+b+c=353) : b=111 ∧ c=110 := by omega

/-- Each of the three shores has at most 52 blue incidences into the exterior. -/
theorem three_shores {e b₀ b₁ b₂ : ℕ} (h₀ : b₀ ≤ 52) (h₁ : b₁ ≤ 52) (h₂ : b₂ ≤ 52)
    (degree_sum : 2*e+b₀+b₁+b₂=196) : 20≤e ∧
      (e=20 → b₀=52 ∧ b₁=52 ∧ b₂=52) := by omega

/-- Five-contacts on a shore lie in two families, each of size at most two.
The other rows have at most four contacts. -/
theorem shore_budget {q a b incidences : ℕ} (ha : a≤2) (hb : b≤2)
    (bound : incidences ≤ 4*q+a+b) : incidences ≤ 4*q+4 := by omega

/-- If all three red root degrees are 22 in a 22-regular graph, each shore
slack is exactly the corresponding red-neighborhood excess. -/
theorem shore_excess {t b e u contacts : ℕ} (colors : t+b=201)
    (blue_parts : b=18+e+contacts) (slack : contacts+u=52) : t+e=131+u := by omega

/-- Equality in the regular 20-edge bound makes each of the three red
neighborhoods have exactly 111 edges. -/
theorem all_111 {red blue : ℕ} (colors : red+blue=201) (blue_parts : blue=18+20+52) : red=111 := by omega

#print axioms three_shores
#print axioms shore_budget
#print axioms shore_excess
#print axioms all_111
#print axioms row_avoids_four
#print axioms complementary_degree
#print axioms opposite_endpoint
#print axioms forces_112
#print axioms saturated_triangle_deficit
#print axioms next_forced
end RamseyEquality112
