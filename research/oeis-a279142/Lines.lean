import Rectangle
import Far
namespace Rule137
open OMA.S_oeis_a279142

theorem bit_phase (t : ℕ) : bit2 (decide (t%2=1)) = (t:ZMod 2) := by
  rw [←ZMod.natCast_mod t 2]
  rcases (show t%2=0 ∨ t%2=1 by omega) with h|h <;> rw [h] <;> decide

theorem face_vanish (t : ℕ) (i j : ℤ)
    (h : (t:ℤ)<2*i+1 ∨ (t:ℤ)< -(2*i+1) ∨ (t:ℤ)<2*j+1 ∨ (t:ℤ)< -(2*j+1)) :
    face t i j=0 := by
  have a := le_abs_self (i+j+1)
  have b := le_abs_self (i-j)
  have c := neg_abs_le (i+j+1)
  have d := neg_abs_le (i-j)
  rw [face,oddF,outside t _ _ (by omega),bit_phase,CharTwo.add_self_eq_zero]

/-- A vertical strip spanning the full causal cone has constant total parity. -/
theorem strip (t N : ℕ) (ht : t≤N) (a : ℤ) (w : ℕ) :
    rect (vertex t) a (-(N:ℤ)) w (2*N) = rect (vertex 0) a (-(N:ℤ)) w (2*N) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have e := four_corners t a (-(N:ℤ)) w (2*N)
    have hi (x : ℤ) : face t x (-(N:ℤ)+(2*N:ℕ))=0 := face_vanish t _ _ (by push_cast; omega)
    have lo (x : ℤ) : face t x (-(N:ℤ))=0 := face_vanish t _ _ (by omega)
    rw [hi,hi,lo,lo,sub_zero,sub_zero] at e
    exact (sub_eq_zero.mp e).trans (ih (by omega))

/-- A face equals the change in the parity of a quadrant whose other corners
are beyond the causal cone. -/
theorem recover_face (t : ℕ) (a b : ℤ) (w h : ℕ)
    (ha : (t:ℤ)<2*(a+w)+1) (hb : (t:ℤ)<2*(b+h)+1) :
    face t a b = rect (vertex (t+1)) a b w h-rect (vertex t) a b w h := by
  rw [four_corners,face_vanish t (a+w) (b+h) (Or.inl ha),
      face_vanish t a (b+h) (Or.inr (Or.inr (Or.inl hb))),
      face_vanish t (a+w) b (Or.inl ha)]
  simp

#print axioms strip
#print axioms recover_face
end Rule137
