import Lean.Elab.Tactic.Omega

namespace RamseyTwoExtremalLinks

/-- Positive budget in the 39 vertices around a secondary opposite-color clique. -/
theorem secondary (single triple four degreeSum : Nat) (one : single ≤ 12)
    (counts : triple+2*four+78 = degreeSum+single) : triple+2*four+66 ≤ degreeSum := by omega

/-- No pair of nonempty even-degree classes can simultaneously attain 201. -/
theorem mixed_even (k x y : Nat) (low : 2*x=k) (high : 2*y=k+1) : False := by omega

/-- The global triangle-count identity after the five local maxima are applied. -/
theorem slack (center near far loss : Nat) (host : center+near+far=43)
    (count : 3*(5719+near+4*far)+2*loss=400*center+402*near+400*far) :
    2*loss+11*far=center := by omega

/-- Each nonextremal degree-21 site spends at least one unit of triangle slack. -/
theorem many_double_extrema (center far loss doubleSites : Nat)
    (budget : 2*loss+11*far=center) (lossBound : center≤doubleSites+loss) :
    center+11*far≤2*doubleSites := by omega

theorem forces_double (center far loss doubleSites : Nat) (some : 0<center)
    (budget : 2*loss+11*far=center) (lossBound : center≤doubleSites+loss) :
    0<doubleSites := by have h:=many_double_extrema _ _ _ _ budget lossBound; omega

#print axioms secondary
#print axioms mixed_even
#print axioms slack
#print axioms many_double_extrema
#print axioms forces_double
end RamseyTwoExtremalLinks
