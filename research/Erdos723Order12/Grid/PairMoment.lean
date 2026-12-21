import Mathlib

namespace OrderTwelvePairMoment

/-- Coefficients of the ternary Krawtchouk polynomials of degrees 0 through 39. -/
def multipliers : List Int :=
  [635013559600,635013559600,635013559600,158753389900,149414955200,149414955200,
    37353738800,32871290144,32871290144,8217822536,6708426560,6708426560,
    1677106640,1257829980,1257829980,314457495,214098720,214098720,53524680,
    32580240,32580240,8145060,4344032,4344032,1086008,493640,493640,123410,
    45920,45920,11480,3280,3280,820,160,160,40,4,4,1]

private def krawList (weight j : Nat) (previous current : Int) : Nat → List Int
  | 0 => []
  | steps+1 => current :: krawList weight (j+1) current
      (((312-3*(weight:Int)-(j:Int))*current-2*(157-(j:Int))*previous)/((j:Int)+1)) steps

private def binomial (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => binomial n k * (n-k) / (k+1)

def annihilatorAt (r : Nat) : Int :=
  (List.zipWith (·*·) multipliers (krawList (3*r) 0 0 1 40)).sum

/-- Kernel reduction evaluates the degree-39 identity at every allowed weight. -/
theorem annihilatorCertificate : (List.range 53).all (fun r =>
    annihilatorAt r == (3:Int)^78*(binomial (52-r) 39 : Int)) = true := by decide

private def commonCounts : List Int := [1,0,0,0,2,0,0,0,17556,0,0,66528,756800]
private def dualCounts : List Int :=
  [1,0,0,0,0,0,0,0,0,0,0,0,50,0,264,0,0,0,0,0,0,0,288,816,24252,6336,17292,0,0,0,
    0,0,19008,921888,434592,2217912,1279520,31680]

/-- The forced low coefficients supply the constant in the two-point equation. -/
theorem sparseConstant : 3*(List.zipWith (·*·) commonCounts
    ((List.range 13).map (fun r => (binomial (52-r) 39 : Int)))).sum -
    (List.zipWith (·*·) multipliers dualCounts).sum = 877528250720 := by decide

/-- Algebraic deduction once the common and dual coefficients at degrees 38 and 39 are identified. -/
theorem signedPairIdentity (p q pp nn u d : Int)
    (moment : 4*(d-u)+2*(p+q)=877528250720) (low : d=157080+2*nn) (high : u=2*pp) :
    4*(nn-pp) = 438763811200-(p+q) := by omega

theorem sharedEvenResidue {α : Type} (p : α → Int) (h : ∀ i j, i ≠ j → (p i+p j)%4=0)
    (enough : ∀ i j : α, ∃ k, k ≠ i ∧ k ≠ j) (i j : α) :
    p i % 2 = 0 ∧ p i % 4 = p j % 4 := by
  obtain ⟨k,hki,_⟩ := enough i i
  obtain ⟨m,hmi,hmk⟩ := enough i k
  have hik := h k i hki
  have him := h m i hmi
  have hkm := h m k hmk
  obtain ⟨z,hzi,hzj⟩ := enough i j
  have hi := h z i hzi
  have hj := h z j hzj
  omega

#print axioms annihilatorCertificate
#print axioms sparseConstant
#print axioms signedPairIdentity
#print axioms sharedEvenResidue
end OrderTwelvePairMoment
