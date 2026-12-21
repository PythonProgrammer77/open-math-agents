import MinimumOrbits

/-! Coordinate identities for small ternary subspaces. -/
open Finset SignedTwelve.MinimumOrbits
namespace SignedTwelve.ProjectiveRays

def ray (a b c : K) : Fin 13 → K :=
  ![c, b, b+c, b-c, a, a+c, a-c, a+b, a+b+c, a+b-c, a-b, a-b+c, a-b-c]

def active (a b c : K) : ℕ := if a=0 ∧ b=0 ∧ c=0 then 0 else 1

private theorem ray_cell : ∀ a b c : K, ∑ i, mark (ray a b c i) = 9 * active a b c := by
  decide

theorem weight_sum {P : Type} [Fintype P] (a b c : P → K) :
    ∑ i : Fin 13, wt (fun p => ray (a p) (b p) (c p) i) =
      9 * ∑ p, active (a p) (b p) (c p) := by
  simp only [wt]
  rw [Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => ray_cell _ _ _

theorem support_at_least_26 {P : Type} [Fintype P] (a b c : P → K)
    (lower : ∀ i, 18 ≤ wt (fun p => ray (a p) (b p) (c p) i)) :
    26 ≤ ∑ p, active (a p) (b p) (c p) := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => lower i)
  rw [weight_sum] at h
  have constant : ∑ _i : Fin 13, (18 : ℕ) = 234 := by decide
  omega

def seen (a b c d : K) : Bool := !(a==0 || b==0 || c==0 || d==0)
def marked (a b : K) : Bool := !(a==0 && b==0)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
private theorem four_cell : ∀ a b c d e f : K,
    let g := -(a+c+e); let h := -(b+d+f)
    marked a b && marked c d && marked e f && marked g h = true →
      seen a c e g || seen b d f h ||
      seen (a+b) (c+d) (e+f) (g+h) || seen (a-b) (c-d) (e-f) (g-h) = true := by
  decide

/-- Four nonzero ternary column pairs summing to zero are all visible
to at least one of the four projective linear functionals. -/
theorem four_marks (a b c d e f g h : K) (x : a+c+e+g=0) (y : b+d+f+h=0)
    (nonzero : marked a b && marked c d && marked e f && marked g h = true) :
    seen a c e g || seen b d f h ||
      seen (a+b) (c+d) (e+f) (g+h) || seen (a-b) (c-d) (e-f) (g-h) = true := by
  have gx : g= -(a+c+e) := eq_neg_of_add_eq_zero_right x
  have hy : h= -(b+d+f) := eq_neg_of_add_eq_zero_right y
  subst g
  subst h
  exact four_cell _ _ _ _ _ _ nonzero

#print axioms weight_sum
#print axioms support_at_least_26
#print axioms four_marks
end SignedTwelve.ProjectiveRays
