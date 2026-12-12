import Local
namespace Rule137
open OMA.S_oeis_a279142

def bit2 (b : Bool) : ZMod 2 := b.toNat
def evenV (t : ℕ) (i j : ℤ) : ZMod 2 := bit2 (cell 137 t (i+j) (i-j))
def oddF (t : ℕ) (i j : ℤ) : ZMod 2 := bit2 (cell 137 t (i+j+1) (i-j))

theorem even_local (t : ℕ) (x y : ℤ) (h : (x+y)%2=0) :
    bit2 (cell 137 (t+1) x y) + bit2 (cell 137 t x y) + 1 =
      bit2 (cell 137 t (x+1) y)+bit2 (cell 137 t (x-1) y)+
      bit2 (cell 137 t x (y+1))+bit2 (cell 137 t x (y-1)) := by
  have ea := odd_dominates t (x+1) y (by omega)
  have we := odd_dominates t (x-1) y (by omega)
  have no := odd_dominates t x (y+1) (by omega)
  have so := odd_dominates t x (y-1) (by omega)
  simp only [add_sub_cancel_right,sub_add_cancel] at ea we no so
  have ee : cell 137 t (x+1) y=true → cell 137 t x y=true := fun v => (ea v).2.1
  have ww : cell 137 t (x-1) y=true → cell 137 t x y=true := fun v => (we v).1
  have nn : cell 137 t x (y+1)=true → cell 137 t x y=true := fun v => (no v).2.2.2
  have ss : cell 137 t x (y-1)=true → cell 137 t x y=true := fun v => (so v).2.2.1
  clear ea we no so
  simp only [cell,lookup]
  generalize cell 137 t x y=c at *
  generalize cell 137 t (x+1) y=e at *
  generalize cell 137 t (x-1) y=w at *
  generalize cell 137 t x (y+1)=n at *
  generalize cell 137 t x (y-1)=s at *
  cases c <;> cases e <;> cases w <;> cases n <;> cases s <;> first | contradiction | decide

/-- The time difference on the rotated lattice is a mixed spatial difference. -/
theorem mixed (t : ℕ) (i j : ℤ) :
    evenV (t+1) (i+1) (j+1)+evenV t (i+1) (j+1)+1 =
      oddF t (i+1) (j+1)+oddF t i j+oddF t (i+1) j+oddF t i (j+1) := by
  unfold evenV oddF
  rw [even_local t _ _ (by omega)]
  let x := i+1+(j+1)
  let y := i+1-(j+1)
  have eqbit (a b a' b' : ℤ) (h : a=a') (k : b=b') :
      bit2 (cell 137 t a b)=bit2 (cell 137 t a' b') := by rw [h,k]
  change _ + bit2 (cell 137 t (x-1) y) + bit2 (cell 137 t x (y+1)) + bit2 (cell 137 t x (y-1)) = _
  rw [eqbit (x-1) y (i+j+1) (i-j) (by dsimp [x]; ring) (by dsimp [y]; ring),
      eqbit x (y+1) (i+1+j+1) (i+1-j) (by dsimp [x]; ring) (by dsimp [y]; ring),
      eqbit x (y-1) (i+(j+1)+1) (i-(j+1)) (by dsimp [x]; ring) (by dsimp [y]; ring)]

#print axioms even_local
#print axioms mixed
end Rule137
