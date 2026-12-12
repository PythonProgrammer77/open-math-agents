import Lines
namespace Rule137
open OMA.S_oeis_a279142

def history (t : ℕ) (i j : ℤ) : ZMod 2 := ∑ s ∈ Finset.range t, face s i j

def boundary (f : ℤ → ℤ → ZMod 2) (i j : ℤ) : ZMod 2 :=
  (f i j - f (i-1) j) - (f i (j-1)-f (i-1) (j-1))

def seed (i j : ℤ) : ZMod 2 := bit2 (decide (i=0 ∧ j=0))

theorem reconstruct (t : ℕ) (i j : ℤ) :
    vertex t i j = seed i j+boundary (history t) i j := by
  induction t with
  | zero =>
    have b : (i+j=0 ∧ i-j=0) ↔ (i=0 ∧ j=0) := by omega
    simp [vertex,evenV,cell,seed,history,boundary,b]
  | succ t ih =>
    have d := difference t (i-1) (j-1)
    simp only [sub_add_cancel] at d
    simp only [history,Finset.sum_range_succ,boundary] at ih ⊢
    linear_combination d + ih

theorem nor_local (t : ℕ) (x y : ℤ) (h : (x+y)%2=1) :
    bit2 (cell 137 (t+1) x y) =
      (1-bit2 (cell 137 t (x+1) y))*(1-bit2 (cell 137 t (x-1) y))*
      (1-bit2 (cell 137 t x (y+1)))*(1-bit2 (cell 137 t x (y-1))) := by
  have d := odd_dominates t x y h
  simp only [cell,lookup]
  generalize cell 137 t x y=c at *
  generalize cell 137 t (x+1) y=e at *
  generalize cell 137 t (x-1) y=w at *
  generalize cell 137 t x (y+1)=n at *
  generalize cell 137 t x (y-1)=s at *
  cases c <;> cases e <;> cases w <;> cases n <;> cases s <;> first | decide | simp_all

theorem face_product (t : ℕ) (i j : ℤ) :
    oddF (t+1) i j = (1-evenV t (i+1) (j+1))*(1-evenV t i j)*
      (1-evenV t (i+1) j)*(1-evenV t i (j+1)) := by
  unfold oddF evenV
  rw [nor_local t _ _ (by omega)]
  have eqbit (a b a' b' : ℤ) (h : a=a') (k : b=b') :
      bit2 (cell 137 t a b)=bit2 (cell 137 t a' b') := by rw [h,k]
  rw [eqbit (i+j+1+1) (i-j) ((i+1)+(j+1)) ((i+1)-(j+1)) (by ring) (by ring),
      eqbit (i+j+1-1) (i-j) (i+j) (i-j) (by ring) rfl,
      eqbit (i+j+1) (i-j+1) (i+1+j) (i+1-j) (by ring) (by ring),
      eqbit (i+j+1) (i-j-1) (i+(j+1)) (i-(j+1)) (by ring) (by ring)]

/-- The four mixed differences of the preceding height determine the next
height increment, with all data coming from the single-seed initial state. -/
theorem height_evolution (t : ℕ) (i j : ℤ) :
    let dark := fun x y : ℤ => 1-(seed x y+boundary (history t) x y-(t:ZMod 2))
    history (t+2) i j - history (t+1) i j =
      ((t+1:ℕ):ZMod 2)+dark (i+1) (j+1)*dark i j*dark (i+1) j*dark i (j+1) := by
  have ev (x y : ℤ) : evenV t x y = seed x y+boundary (history t) x y-(t:ZMod 2) := by
    rw [←reconstruct,vertex]; ring
  change history (t+2) i j-history (t+1) i j = _
  have hh : history (t+2) i j=history (t+1) i j+face (t+1) i j :=
    Finset.sum_range_succ _ _
  rw [hh,add_sub_cancel_left,face,face_product]
  simp only [←ev]
  ring

#print axioms reconstruct
#print axioms height_evolution
end Rule137
