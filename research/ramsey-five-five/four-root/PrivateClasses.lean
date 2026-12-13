module
public import Mathlib.Combinatorics.SimpleGraph.Clique

public section
namespace RamseyPrivate
variable {V : Type*} (G : SimpleGraph V)

/-- The private class of an ordered pair is blue to `i` and red to `j`. -/
def Private (i j : V) (v : V) : Prop := Gᶜ.Adj i v ∧ G.Adj j v

/-- A finset of private vertices contains neither a red nor a blue four. -/
theorem private_clean {i j : V} (red : G.CliqueFree 5) (blue : Gᶜ.CliqueFree 5)
    {S : Finset V} (hs : ∀ v ∈ S, Private G i j v) : ¬G.IsNClique 4 S ∧ ¬Gᶜ.IsNClique 4 S := by
  classical
  exact ⟨fun h => red _ (h.insert (fun v hv => (hs v hv).2)),
         fun h => blue _ (h.insert (fun v hv => (hs v hv).1))⟩

/-- Inside a private class red to `j`, the contacts red to a further red neighbor `k`
are triangle-free. -/
theorem contacts_triangle_free {i j k : V} (red : G.CliqueFree 5) (hjk : G.Adj j k)
    {S : Finset V} (hs : ∀ v ∈ S, Private G i j v ∧ G.Adj k v) : ¬G.IsNClique 3 S := by
  classical
  intro tri
  have four := tri.insert (fun v hv => (hs v hv).2)
  refine red (insert j (insert k S)) (four.insert ?_)
  intro v hv
  rcases Finset.mem_insert.mp hv with rfl | hv
  · exact hjk
  · exact (hs v hv).1.2

/-- The shared contacts with both other marked roots form a red-independent set. -/
theorem shared_contacts_independent {i j k l : V} (red : G.CliqueFree 5)
    (hjk : G.Adj j k) (hjl : G.Adj j l) (hkl : G.Adj k l)
    {S : Finset V} (hs : ∀ v ∈ S, Private G i j v ∧ G.Adj k v ∧ G.Adj l v) :
    ¬G.IsNClique 2 S := by
  classical
  intro edge
  have tri := edge.insert (fun v hv => (hs v hv).2.2)
  have four : G.IsNClique 4 (insert k (insert l S)) := tri.insert (by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact hkl
    · exact (hs v hv).2.1)
  refine red (insert j (insert k (insert l S))) (four.insert ?_)
  intro v hv
  rcases Finset.mem_insert.mp hv with rfl | hv
  · exact hjk
  · rcases Finset.mem_insert.mp hv with rfl | hv
    · exact hjl
    · exact (hs v hv).1.2

#print axioms private_clean
#print axioms contacts_triangle_free
#print axioms shared_contacts_independent
end RamseyPrivate
