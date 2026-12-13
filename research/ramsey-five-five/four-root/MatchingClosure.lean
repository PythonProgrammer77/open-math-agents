import Capacity

namespace RamseyMatchingClosure

/-- All charges are tight in the extremal branch of the 43-vertex argument. -/
theorem forced_equality (S E H : ℕ) (positive : 1 ≤ S) (evenBound : 43 ≤ E+S)
    (heavyBound : H ≤ 172) (dual : 129*S+42*E+7*903 ≤ 48*H)
    (edgeParity : S=1 → E%2=1) :
    S=1 ∧ E=43 ∧ H=172 := by omega

theorem large_edges (a b c d : ℕ) (evenCount : a+c=43)
    (oddCount : b+d=129) (excess : a+2*b+3*c+4*d=453) : c+d=76 := by omega

/-- A small and a large heavy neighbor of an ordinary root would need at
least five common positions in the seventeen low neighbors. -/
theorem common_five {V : Type*} [DecidableEq V] (A B L : Finset V)
    (redA : A ⊆ L) (redB : B ⊆ L) (space : L.card≤17)
    (small : 10≤A.card) (large : 12≤B.card) : 5≤(A ∩ B).card := by
  have cap := Finset.card_le_card (Finset.union_subset redA redB)
  have count := Finset.card_union_add_card_inter A B
  omega

theorem ordinary_forces_large (red blue : ℕ) (inc : 20≤red+blue)
    (smallRed : red≤8) (smallBlue : blue≤8) : False := by omega

theorem final_count (large : ℕ) (catalog : large=76)
    (ordinary : 4*42 ≤ 2*large) : False := by omega

#print axioms forced_equality
#print axioms large_edges
#print axioms common_five
#print axioms ordinary_forces_large
#print axioms final_count
end RamseyMatchingClosure
