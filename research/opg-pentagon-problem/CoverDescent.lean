import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Dynamics.PeriodicPts.Defs

namespace PentagonCover

open Function SimpleGraph

/-- The five rotations and five reflections of the pentagon. -/
def symmetry (reflect : Bool) (offset x : Fin 5) : Fin 5 :=
  if reflect then offset - x else offset + x

private theorem period_ten :
    ∀ (r : Bool) (k x : Fin 5), IsPeriodicPt (symmetry r k) 10 x := by
  decide

/-- A colouring which a cyclic deck generator carries into a single rotation
or reflection is constant on its orbits when the deck order is coprime to ten. -/
theorem constant_on_orbit {W : Type*} (shift : W → W) (m : ℕ)
    (order : ∀ x, IsPeriodicPt shift m x) (cop : m.Coprime 10)
    (colour : W → Fin 5) (r : Bool) (k : Fin 5)
    (equivariance : Semiconj colour shift (symmetry r k)) (x : W) (i : ℕ) :
    colour (shift^[i] x) = colour x := by
  have h := ((order x).map equivariance).gcd (period_ten r k (colour x))
  rw [show m.gcd 10 = 1 from cop] at h
  have hfix : IsFixedPt (symmetry r k) (colour x) := by
    simpa [IsPeriodicPt] using h
  exact (equivariance.iterate_right i x).trans (hfix.iterate i)

/-- If fibres are deck orbits and every base edge lifts, such a colouring
induces a pentagon homomorphism on the base. -/
def descend {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (project : W → V) (choose : V → W) (shift : W → W)
    (orbit : ∀ x, ∃ i : ℕ, shift^[i] (choose (project x)) = x)
    (lifts : ∀ ⦃v w⦄, G.Adj v w → ∃ x y, H.Adj x y ∧ project x = v ∧ project y = w)
    (m : ℕ) (order : ∀ x, IsPeriodicPt shift m x) (cop : m.Coprime 10)
    (colour : H →g cycleGraph 5) (r : Bool) (k : Fin 5)
    (equivariance : Semiconj colour shift (symmetry r k)) : G →g cycleGraph 5 where
  toFun v := colour (choose v)
  map_rel' := by
    intro v w edge
    obtain ⟨x, y, hxy, rfl, rfl⟩ := lifts edge
    have fibre (z : W) : colour z = colour (choose (project z)) := by
      obtain ⟨i, hi⟩ := orbit z
      exact (congrArg (fun w => colour w) hi.symm).trans
        (constant_on_orbit shift m order cop colour r k equivariance (choose (project z)) i)
    simpa only [← fibre x, ← fibre y] using colour.map_adj hxy

#print axioms constant_on_orbit
#print axioms descend

end PentagonCover
