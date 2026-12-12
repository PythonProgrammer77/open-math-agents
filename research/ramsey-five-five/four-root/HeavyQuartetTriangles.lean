import Init

namespace RamseyHeavyQuartetTriangles

/-- Summing this truth table over unordered triples counts nonmonochromatic
triples twice by their vertices incident to both colors. -/
def mixedCenters (a b c : Bool) : Nat :=
  (if a=b then 0 else 1) + (if a=c then 0 else 1) + (if b=c then 0 else 1)

theorem mixed_centers : ∀ a b c : Bool,
    mixedCenters a b c = 2*(if a=b ∧ b=c then 0 else 1) := by decide

/-- Ordered incident-edge choices at a vertex give d(42−d) mixed centers. -/
theorem local_square (i : Fin 43) :
    (Int.ofNat i.val - 21)^2 + (Int.ofNat i.val)*(42-Int.ofNat i.val) = 441 := by
  exact (by decide +kernel : ∀ j : Fin 43, (Int.ofNat j.val - 21)^2 +
      (Int.ofNat j.val)*(42-Int.ofNat j.val) = 441) i

theorem signed_identity (triangles nonmono wedges dev : Nat)
    (all_triples : triangles+nonmono=12341)
    (triangles_to_centers : wedges=2*nonmono)
    (center_complements : wedges+dev=18963) :
    2*triangles=5719+dev ∧ 2860≤triangles ∧
      6*triangles=19*903+3*dev := by omega

#print axioms mixed_centers
#print axioms local_square
#print axioms signed_identity

end RamseyHeavyQuartetTriangles
