import Flux
namespace Rule137

/-- Remove the alternating infinite background from both parity classes. -/
def vertex (t : ℕ) (i j : ℤ) : ZMod 2 := evenV t i j+(t:ZMod 2)
def face (t : ℕ) (i j : ℤ) : ZMod 2 := oddF t i j+(t:ZMod 2)

theorem difference (t : ℕ) (i j : ℤ) :
    vertex (t+1) (i+1) (j+1)-vertex t (i+1) (j+1) =
      (face t (i+1) (j+1)-face t i (j+1)) - (face t (i+1) j-face t i j) := by
  simp only [vertex,face,Nat.cast_add,Nat.cast_one,CharTwo.sub_eq_add]
  have e := mixed t i j
  calc _ = evenV (t+1) (i+1) (j+1)+evenV t (i+1) (j+1)+1 := by
                rw [show evenV (t+1) (i+1) (j+1) + ((t:ZMod 2)+1) + (evenV t (i+1) (j+1)+t)
                  = evenV (t+1) (i+1) (j+1)+evenV t (i+1) (j+1)+1 + ((t:ZMod 2)+t) by ring,
                  CharTwo.add_self_eq_zero,add_zero]
       _ = _ := by rw [e]; linear_combination -2 * (CharTwo.add_self_eq_zero (t:ZMod 2))

def rect (v : ℤ → ℤ → ZMod 2) (a b : ℤ) (w h : ℕ) : ZMod 2 :=
  ∑ i ∈ Finset.range w, ∑ j ∈ Finset.range h, v (a+i+1) (b+j+1)

theorem rect_sub (v u : ℤ → ℤ → ZMod 2) (a b : ℤ) (w h : ℕ) :
    rect v a b w h - rect u a b w h = rect (fun i j => v i j-u i j) a b w h := by
  simp [rect,Finset.sum_sub_distrib]

theorem telescope {G : Type*} [AddCommGroup G] (f : ℕ → ℕ → G) (w h : ℕ) :
    (∑ i ∈ Finset.range w, ∑ j ∈ Finset.range h,
      ((f (i+1) (j+1)-f i (j+1))-(f (i+1) j-f i j))) =
      (f w h-f 0 h)-(f w 0-f 0 0) := by
  calc _ = ∑ i ∈ Finset.range w, ((f (i+1) h-f i h)-(f (i+1) 0-f i 0)) := by
              apply Finset.sum_congr rfl
              intro i _
              exact Finset.sum_range_sub (fun j => f (i+1) j-f i j) h
       _ = _ := by
              rw [Finset.sum_sub_distrib,Finset.sum_range_sub (fun i => f i h),Finset.sum_range_sub (fun i => f i 0)]

/-- Exactly four exterior faces account for the change in the whole rectangle. -/
theorem four_corners (t : ℕ) (a b : ℤ) (w h : ℕ) :
    rect (vertex (t+1)) a b w h-rect (vertex t) a b w h =
      (face t (a+w) (b+h)-face t a (b+h))-(face t (a+w) b-face t a b) := by
  rw [rect_sub,rect]
  simp_rw [difference]
  simpa only [Nat.cast_succ,Nat.cast_zero,add_zero,←add_assoc] using
    telescope (fun i j => face t (a+i) (b+j)) w h

#print axioms difference
#print axioms four_corners
end Rule137
