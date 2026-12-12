import Init

namespace RamseyHeavyQuartetEndpoint

/-- The endpoint contribution is exact separately at every vertex. -/
theorem local_endpoint (i : Fin 43) :
    (Int.ofNat i.val)*(Int.ofNat i.val-21) +
      (42-Int.ofNat i.val)*(21-Int.ofNat i.val) =
      2*(Int.ofNat i.val-21)^2 := by
  exact (by decide +kernel : ∀ j : Fin 43,
    (Int.ofNat j.val)*(Int.ofNat j.val-21) +
      (42-Int.ofNat j.val)*(21-Int.ofNat j.val) =
      2*(Int.ofNat j.val-21)^2) i

/-- Counting agreements from a vertex gives the agreement moment directly. -/
theorem local_agreements (i : Fin 43) :
    Int.ofNat (i.val*(i.val-1)/2 + (42-i.val)*(41-i.val)/2) =
      420+(Int.ofNat i.val-21)^2 := by
  exact (by decide +kernel : ∀ j : Fin 43,
    Int.ofNat (j.val*(j.val-1)/2 + (42-j.val)*(41-j.val)/2) =
      420+(Int.ofNat j.val-21)^2) i

theorem t_one (triangleMass endpointMass S : Int)
    (tri : triangleMass=3*S) (deg : endpointMass=2*S) :
    triangleMass-endpointMass=S := by omega

theorem t_minus_two (triangleMass endpointMass S : Int)
    (tri : triangleMass=3*S) (deg : endpointMass=2*S) :
    triangleMass+2*endpointMass=7*S := by omega

theorem uncovered_one (c d_u d_v : Int) (low : c≤4) (du : 18≤d_u) (dv : 18≤d_v) :
    2*c-19-(d_u+d_v-42)<0 := by omega

theorem uncovered_minus_two (c d_u d_v : Int) (low : c≤4)
    (opposite : 0≤c+43-d_u-d_v) :
    2*c-19+2*(d_u+d_v-42)<0 := by omega

#print axioms local_endpoint
#print axioms local_agreements
#print axioms t_one
#print axioms t_minus_two
#print axioms uncovered_one
#print axioms uncovered_minus_two

end RamseyHeavyQuartetEndpoint
