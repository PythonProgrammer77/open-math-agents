import Init

namespace RamseyHeavyQuartetBounds

/-- The extrema of the common-link (3,5) catalog from order zero through 13. -/
def linkBounds : Nat → Nat × Nat
  | 0 => (0,0) | 1 => (0,0) | 2 => (0,1) | 3 => (0,2)
  | 4 => (0,4) | 5 => (1,6) | 6 => (2,9) | 7 => (3,12)
  | 8 => (4,16) | 9 => (7,17) | 10 => (10,20) | 11 => (15,22)
  | 12 => (20,24) | 13 => (26,26) | _ => (0,0)

def admissible (c : Fin 14) (h : Fin 27) : Prop :=
  (linkBounds c.val).1 ≤ h.val ∧ h.val ≤ (linkBounds c.val).2

instance (c : Fin 14) (h : Fin 27) : Decidable (admissible c h) := by
  unfold admissible; infer_instance

def numerator (c : Fin 14) : Int := 2*(Int.ofNat c.val) - 19
def twiceWeight (c : Fin 14) : Int := if c.val < 10 then 0 else if c.val=10 then 1 else 2

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem terms_upper (c : Fin 14) (h : Fin 27) (valid : admissible c h) (pos : 0<h.val) :
    20*numerator c ≤ (Int.ofNat c.val-7)*(Int.ofNat h.val) ∧
    26*numerator c ≤ 7*(Int.ofNat h.val) := by
  exact (by decide +kernel : ∀ c : Fin 14, ∀ h : Fin 27,
    admissible c h → 0<h.val →
    20*numerator c ≤ (Int.ofNat c.val-7)*(Int.ofNat h.val) ∧
    26*numerator c ≤ 7*(Int.ofNat h.val)) c h valid pos

theorem coarse_slope (c : Fin 14) (h : Fin 27) (valid : admissible c h) :
    -68+147*(Int.ofNat c.val-9) ≤
      4*(3*twiceWeight c-1)*(Int.ofNat h.val) := by
  exact (by decide +kernel : ∀ c : Fin 14, ∀ h : Fin 27, admissible c h →
    -68+147*(Int.ofNat c.val-9) ≤
    4*(3*twiceWeight c-1)*(Int.ofNat h.val)) c h valid

theorem uncovered (c : Fin 14) (h : Fin 27) (valid : admissible c h)
    (zero : h.val=0) : c.val≤4 := by
  exact (by decide +kernel : ∀ c : Fin 14, ∀ h : Fin 27, admissible c h →
    h.val=0 → c.val≤4) c h valid zero

theorem lcm_divisible (i : Fin 26) : 26771144400 % (i.val+1) = 0 := by
  exact (by decide +kernel : ∀ j : Fin 26, 26771144400 % (j.val+1) = 0) i

theorem signed_margin (triangles dev : Int) (identity : 2*triangles=5719+dev) :
    6*triangles-19*903=3*dev := by omega

/-- An outside neighbor sees precisely one, two, or three clique vertices.
Each of the three clique triangles through the marked vertex has room for
three outside common neighbors. -/
theorem incident_codegrees (d n1 n2 n3 total : Nat)
    (degree_count : d=3+n1+n2+n3) (pair_count : total=6+n2+2*n3)
    (triangle_cap : n3≤9) (degree_cap : d≤24) : total≤36 := by omega

theorem quartet_codegrees (s1 s2 s3 s4 total : Nat)
    (a : s1≤36) (b : s2≤36) (c : s3≤36) (d : s4≤36)
    (incidence : 2*total=s1+s2+s3+s4) : total≤72 := by omega

theorem count_from_upper (count dev S : Int) (lower : 6*dev ≤ S) (upper : S≤3*count) :
    2*dev ≤ count := by omega

#print axioms terms_upper
#print axioms coarse_slope
#print axioms uncovered
#print axioms lcm_divisible
#print axioms signed_margin
#print axioms incident_codegrees
#print axioms quartet_codegrees
#print axioms count_from_upper

end RamseyHeavyQuartetBounds
