import Rule137

/-! Parity identities for the Rule 137 automaton of OEIS A279141.
The underlying definition, symmetries and two-step update are in Rule137. -/
namespace A279141Probe
open OMA.S_oeis_a279141 OMA.R_oeis_a279141_R1

/-- Transposing the rotated coordinates reflects across the original horizontal axis. -/
theorem rot_transpose (t : ℕ) (u v : ℤ) : rot t u v = rot t v u := by
  unfold rot dark
  rw [show v+u=u+v by omega, show v-u= -(u-v) by omega, mirrorY]

theorem box_transpose (t : ℕ) (u v : ℤ) : box t u v = box t v u := by
  unfold box
  rw [rot_transpose t u v, rot_transpose t (u+1) v,
      rot_transpose t u (v+1), rot_transpose t (u+1) (v+1)]
  ac_rfl

/-- The central face is inactive at every stage. -/
theorem box_zero (t : ℕ) : box t 0 0 = false := by
  have h := local_rules.2.1 t
  have h0 := h 0
  have h1 := h 1
  simp at h0 h1
  unfold box rot dark
  simp only [Int.zero_add, Int.sub_zero, Int.zero_sub, Int.reduceNeg, Int.reduceAdd,
    h0, h1]
  rcases show t%2=0 ∨ t%2=1 by omega with h | h <;> simp [h]

/-- On the diagonal the two off-diagonal faces cancel. -/
theorem axis_flow (t : ℕ) (k : ℤ) :
    (rot (t+2) k k ^^ !rot (t+1) k k) =
      (box t k k ^^ box t (k-1) (k-1)) := by
  rw [rotatedTwoStep, box_transpose t (k-1) k]
  generalize rot (t+1) k k = q
  generalize box t k k = a
  generalize box t (k-1) (k-1) = b
  generalize box t k (k-1) = c
  cases q <;> cases a <;> cases b <;> cases c <;> decide

/-- XOR of the changes on the first k positive even sites of the physical axis. -/
def axisChanges (t : ℕ) : ℕ → Bool
  | 0 => false
  | k+1 => axisChanges t k ^^
      (rot (t+2) ((k:ℤ)+1) ((k:ℤ)+1) ^^ !rot (t+1) ((k:ℤ)+1) ((k:ℤ)+1))

theorem axisChanges_face (t k : ℕ) : axisChanges t k = box t (k:ℤ) (k:ℤ) := by
  induction k with
  | zero => simpa [axisChanges] using (box_zero t).symm
  | succ k ih =>
    simp only [axisChanges, ih, axis_flow, add_sub_cancel_right, Nat.cast_succ]
    generalize box t (k:ℤ) (k:ℤ) = a
    generalize box t ((k:ℤ)+1) ((k:ℤ)+1) = b
    cases a <;> cases b <;> decide

/-- At any stage the odd axis cells are determined by two consecutive even rows. -/
theorem axis_odd_from_even (t k : ℕ) :
    cell 137 (t+1) (2*(k:ℤ)+1) 0 = axisChanges t k := by
  rw [axisChanges_face, ← eastFace, oddStep t _ 0 (by omega)]
  congr 1 <;> omega

/-- If the two adjacent even axis cells are dark, the same prefix recovers their
common off-axis neighbor at physical coordinates (2k+1,1). -/
theorem row_one_from_axis (t k : ℕ)
    (hl : rot t (k:ℤ) (k:ℤ) = true)
    (hr : rot t ((k:ℤ)+1) ((k:ℤ)+1) = true) :
    dark t (2*(k:ℤ)+1) 1 = axisChanges t k := by
  rw [axisChanges_face]
  unfold box
  rw [hl, hr, rot_transpose t (k:ℤ) ((k:ℤ)+1)]
  simp [rot, show (k:ℤ)+1+k=2*(k:ℤ)+1 by omega]

end A279141Probe

#print axioms A279141Probe.axis_odd_from_even
#print axioms A279141Probe.row_one_from_axis


namespace A279141Probe
open OMA.S_oeis_a279141 OMA.R_oeis_a279141_R1

/-- The change of one even axis cell is the XOR of its two odd neighbors. -/
theorem axis_parity_step (t : ℕ) (i : ℤ) (hi : i%2=0) :
    cell 137 t (i+1) 0 = (cell 137 t (i-1) 0 ^^
      (cell 137 (t+1) i 0 ^^ !cell 137 t i 0)) := by
  have h := local_rules.2.2.2 t i
  rw [if_pos hi] at h
  have l := local_rules.1 t (i-1) 0 (by omega)
  have r := local_rules.1 t (i+1) 0 (by omega)
  simp only [sub_add_cancel, add_sub_cancel_right] at l r
  rw [h]
  generalize cell 137 t (i+1) 0 = a at *
  generalize cell 137 t (i-1) 0 = b at *
  generalize cell 137 t i 0 = c at *
  cases a <;> cases b <;> cases c <;> simp_all

/-- The difference between two consecutive even axis cells changes exactly
when their two outer odd neighbors differ. The shared odd neighbor cancels. -/
theorem pair_change (t : ℕ) (x : ℤ) (hx : x%2=0) :
    (cell 137 (t+1) x 0 ^^ cell 137 (t+1) (x+2) 0) =
      (cell 137 t x 0 ^^ cell 137 t (x+2) 0 ^^
        (cell 137 t (x-1) 0 ^^ cell 137 t (x+3) 0)) := by
  have a := axis_parity_step t x hx
  have b := axis_parity_step t (x+2) (by omega)
  rw [show x+2+1=x+3 by omega, show x+2-1=x+1 by omega] at b
  rw [b, a]
  generalize cell 137 (t+1) x 0 = d
  generalize cell 137 (t+1) (x+2) 0 = e
  generalize cell 137 t x 0 = f
  generalize cell 137 t (x+2) 0 = g
  generalize cell 137 t (x-1) 0 = h
  cases d <;> cases e <;> cases f <;> cases g <;> cases h <;> decide

/-- The still-open geometric hypothesis that the indicated odd columns of
the physical axis are dark after the wavefront passes. -/
def quietAfterFront : Prop := ∀ t j : ℕ, 4*j+1 ≤ t →
  cell 137 t (4*(j:ℤ)+1) 0 = false

private theorem odd_value (quiet : quietAfterFront) (t j : ℕ) :
    cell 137 t (4*(j:ℤ)+1) 0 = decide (t < 4*j+1 ∧ t%2=1) := by
  by_cases h : 4*j+1 ≤ t
  · simp [quiet t j h, Nat.not_lt_of_ge h]
  · have e := outside t (4*(j:ℤ)+1) 0
    have pos : 0 ≤ 4*(j:ℤ)+1 := by positivity
    rw [abs_of_nonneg pos, abs_zero, add_zero] at e
    simp [e (by omega), Nat.lt_of_not_ge h]

private theorem crossing_step (t j : ℕ) :
    (decide (t=4*j+2 ∨ t=4*j+3) ^^ (decide (t<4*j+1 ∧ t%2=1) ^^
      decide (t<4*j+5 ∧ t%2=1))) = decide (t+1=4*j+2 ∨ t+1=4*j+3) := by
  by_cases a : t=4*j+2 ∨ t=4*j+3 <;>
    by_cases b : t<4*j+1 ∧ t%2=1 <;>
    by_cases c : t<4*j+5 ∧ t%2=1 <;>
    by_cases e : t+1=4*j+2 ∨ t+1=4*j+3 <;>
    first
    | omega
    | (first | rw [decide_eq_true a] | rw [decide_eq_false a])
      (first | rw [decide_eq_true b] | rw [decide_eq_false b])
      (first | rw [decide_eq_true c] | rw [decide_eq_false c])
      (first | rw [decide_eq_true e] | rw [decide_eq_false e]) <;> decide

/-- With silent odd columns, the two sites in each even pair differ at
exactly the two stages when the front first crosses that pair. -/
theorem exact_pair_difference (quiet : quietAfterFront) (t j : ℕ) :
    (cell 137 t (4*(j:ℤ)+2) 0 ^^ cell 137 t (4*(j:ℤ)+4) 0) =
      decide (t=4*j+2 ∨ t=4*j+3) := by
  induction t with
  | zero =>
    have a : 4*(j:ℤ)+2 ≠ 0 := by omega
    have b : 4*(j:ℤ)+4 ≠ 0 := by omega
    simp [cell,a,b]
  | succ t ih =>
    have q := pair_change t (4*(j:ℤ)+2) (by omega)
    rw [show 4*(j:ℤ)+2+2=4*(j:ℤ)+4 by omega,
        show 4*(j:ℤ)+2-1=4*(j:ℤ)+1 by omega,
        show 4*(j:ℤ)+2+3=4*((j+1:ℕ):ℤ)+1 by omega] at q
    rw [q, ih, odd_value quiet t j, odd_value quiet t (j+1)]
    simpa [show 4*(j+1)+1=4*j+5 by omega] using crossing_step t j

end A279141Probe
#print axioms A279141Probe.pair_change
#print axioms A279141Probe.exact_pair_difference
