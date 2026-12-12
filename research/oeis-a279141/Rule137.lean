import Mathlib

/-!
# Return times in the two-dimensional Rule 137 automaton

The two-step update, the return-time theorem and the six-stage Boolean
classification below were formalized by @PythonProgrammer77 with OpenAI Codex.
The cellular automaton definition is from the A279141 statement by
@clementtrecourt. The local domination theorem and its prerequisites are
from @connoranderson's first reduction of the axis conjecture.
See the accompanying README for the original sources.
-/

namespace OMA.S_oeis_a279141

/-- `cell code t i j` is the value of the cell at `(i, j)` after `t` steps of the two-dimensional
outer totalistic cellular automaton with Wolfram code `code` on the 5-celled von Neumann
neighbourhood, starting from a single ON cell at `(0, 0)` on an all-OFF background: the new value
of a cell is bit number `c + 2 * s` of `code`, where `c` is its old value and `s` is the number of
ON cells among its four neighbours. -/
def cell (code : ℕ) : ℕ → ℤ → ℤ → Bool
  | 0 => fun i j => decide (i = 0 ∧ j = 0)
  | t + 1 => fun i j => code.testBit ((cell code t i j).toNat + 2 * ((cell code t (i + 1) j).toNat +
      (cell code t (i - 1) j).toNat + (cell code t i (j + 1)).toNat + (cell code t i (j - 1)).toNat))

end OMA.S_oeis_a279141

namespace OMA.R_oeis_a279141_R1
open OMA.S_oeis_a279141 Finset PowerSeries

theorem mirrorX (t : ℕ) (x y : ℤ) : cell 137 t (-x) y = cell 137 t x y := by
  induction t generalizing x y with
  | zero => simp only [cell,neg_eq_zero]
  | succ t ih =>
    simp only [cell,show -x+1 = -(x-1) by omega, show -x-1 = -(x+1) by omega,ih]
    ac_rfl

theorem mirrorY (t : ℕ) (x y : ℤ) : cell 137 t x (-y) = cell 137 t x y := by
  induction t generalizing x y with
  | zero => simp only [cell,neg_eq_zero]
  | succ t ih =>
    simp only [cell,show -y+1 = -(y-1) by omega, show -y-1 = -(y+1) by omega,ih]
    ac_rfl

theorem swap (t : ℕ) (x y : ℤ) : cell 137 t x y = cell 137 t y x := by
  induction t generalizing x y with
  | zero => simp only [cell,and_comm]
  | succ t ih =>
    simp only [cell]
    rw [ih x y,ih (x+1) y,ih (x-1) y,ih x (y+1),ih x (y-1)]
    ac_rfl

private theorem adjacent_abs (u v : ℤ) (hl : u-1≤v) (hr : v≤u+1) : |u| ≤ |v|+1 := by
  have hv := abs_le.mp (le_refl |v|)
  exact abs_le.mpr (by omega)

theorem outside (t : ℕ) (x y : ℤ) (h : (t:ℤ) < |x| + |y|) :
    cell 137 t x y = decide (t%2=1) := by
  induction t generalizing x y with
  | zero =>
    change decide (x=0 ∧ y=0) = false
    apply decide_eq_false
    rintro ⟨rfl,rfl⟩
    simp at h
  | succ t ih =>
    have xp := adjacent_abs x (x+1) (by omega) (by omega)
    have xm := adjacent_abs x (x-1) (by omega) (by omega)
    have yp := adjacent_abs y (y+1) (by omega) (by omega)
    have ym := adjacent_abs y (y-1) (by omega) (by omega)
    simp only [cell,ih x y (by omega),ih (x+1) y (by omega),ih (x-1) y (by omega),
      ih x (y+1) (by omega),ih x (y-1) (by omega)]
    rcases show t%2=0 ∨ t%2=1 by omega with h | h
    · simp [h,show (t+1)%2=1 by omega]
    · simp [h,show (t+1)%2=0 by omega]; decide

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
theorem local_rules :
    (∀ (t : ℕ) (x y : ℤ), (x+y)%2=1 → cell 137 t x y=true →
      cell 137 t (x+1) y=true ∧ cell 137 t (x-1) y=true ∧
      cell 137 t x (y+1)=true ∧ cell 137 t x (y-1)=true) ∧
    (∀ (t : ℕ) (x : ℤ), cell 137 t x x =
      if x=0 then decide (t%2=0) else decide (t%2=1)) ∧
    (∀ t : ℕ, cell 137 t 1 0 = false) ∧
    (∀ (t : ℕ) (x : ℤ), cell 137 (t+1) x 0 =
      if x%2=0 then !cell 137 t x 0 || (cell 137 t (x-1) 0 ^^ cell 137 t (x+1) 0)
      else !(cell 137 t (x-1) 0 || cell 137 t (x+1) 0 || cell 137 t x 1)) := by
  let step (f : ℤ → ℤ → Bool) (x y : ℤ) : Bool :=
    (137 : ℕ).testBit ((f x y).toNat + 2*((f (x+1) y).toNat +
      (f (x-1) y).toNat + (f x (y+1)).toNat + (f x (y-1)).toNat))

  have cell_step (t : ℕ) : cell 137 (t+1) = step (cell 137 t) := rfl

  /- A live odd site forces all of its even neighbors to be live. -/
  let dominated (f : ℤ → ℤ → Bool) : Prop :=
    ∀ x y : ℤ, (x+y)%2=1 → f x y=true →
      f (x+1) y=true ∧ f (x-1) y=true ∧ f x (y+1)=true ∧ f x (y-1)=true

  have dark_even_neighbors {f : ℤ → ℤ → Bool} (h : dominated f) (x y : ℤ)
      (hp : (x+y)%2=0) (hc : f x y=false) :
      f (x+1) y=false ∧ f (x-1) y=false ∧ f x (y+1)=false ∧ f x (y-1)=false := by
    have ea := h (x+1) y (by omega)
    have we := h (x-1) y (by omega)
    have no := h x (y+1) (by omega)
    have so := h x (y-1) (by omega)
    simp only [add_sub_cancel_right,sub_add_cancel,hc] at ea we no so
    grind

  have dark_even_birth {f : ℤ → ℤ → Bool} (h : dominated f) (x y : ℤ)
      (hp : (x+y)%2=0) (hc : f x y=false) : step f x y=true := by
    obtain ⟨e,w,n,s⟩ := dark_even_neighbors h x y hp hc
    simp only [step,hc,e,w,n,s]
    decide

  have odd_birth_neighbors {f : ℤ → ℤ → Bool} (h : dominated f) (x y : ℤ)
      (hp : (x+y)%2=1) : step f x y=true ↔
        f (x+1) y=false ∧ f (x-1) y=false ∧ f x (y+1)=false ∧ f x (y-1)=false := by
    cases hc : f x y with
    | false =>
      unfold step
      rw [hc]
      cases f (x+1) y <;> cases f (x-1) y <;> cases f x (y+1) <;> cases f x (y-1) <;> decide
    | true =>
      obtain ⟨e,w,n,s⟩ := h x y hp hc
      simp only [step,hc,e,w,n,s]
      decide

  have domination_preserved {f : ℤ → ℤ → Bool} (h : dominated f) : dominated (step f) := by
    intro x y hp hc
    obtain ⟨e,w,n,s⟩ := (odd_birth_neighbors h x y hp).mp hc
    exact ⟨dark_even_birth h _ _ (by omega) e,dark_even_birth h _ _ (by omega) w,
      dark_even_birth h _ _ (by omega) n,dark_even_birth h _ _ (by omega) s⟩

  have cell_dominated (t : ℕ) : dominated (cell 137 t) := by
    induction t with
    | zero =>
      intro x y hp on
      change decide (x=0 ∧ y=0)=true at on
      obtain ⟨rfl,rfl⟩ := of_decide_eq_true on
      norm_num at hp
    | succ t ih => exact domination_preserved ih

  /- On a diagonal the four neighbors occur in equal pairs, so no live cell survives. -/
  have diagonal_flip (t : ℕ) (x : ℤ) : cell 137 (t+1) x x = !cell 137 t x x := by
    rw [cell_step]
    cases h : cell 137 t x x with
    | false => exact dark_even_birth (cell_dominated t) x x (by omega) h
    | true =>
      unfold step
      rw [h,swap t (x+1) x,swap t (x-1) x]
      cases cell 137 t x (x+1) <;> cases cell 137 t x (x-1) <;> decide

  have diagonal_phase (t : ℕ) (x : ℤ) :
      cell 137 t x x = if x=0 then decide (t%2=0) else decide (t%2=1) := by
    induction t with
    | zero => by_cases h : x=0 <;> simp [cell,h]
    | succ t ih =>
      rw [diagonal_flip,ih]
      by_cases hx : x=0 <;> rcases show t%2=0 ∨ t%2=1 by omega with hp|hp <;>
        simp [hx,hp,show (t+1)%2=1-t%2 by omega]

  have first_axis_off (t : ℕ) : cell 137 t 1 0 = false := by
    cases h : cell 137 t 1 0 with
    | false => rfl
    | true =>
      obtain ⟨_,w,n,_⟩ := cell_dominated t 1 0 (by decide) h
      change cell 137 t 0 0 = true at w
      change cell 137 t 1 1 = true at n
      rw [diagonal_phase] at w n
      simp at w n
      omega

  let axisNext (x : ℤ) (c l r u : Bool) : Bool :=
    if x%2=0 then !c || (l ^^ r) else !(l || r || u)

  /- Reflection cancels the two transverse contributions in the parity test for survival. -/
  have native_axis_update (t : ℕ) (x : ℤ) :
      cell 137 (t+1) x 0 = axisNext x (cell 137 t x 0) (cell 137 t (x-1) 0)
        (cell 137 t (x+1) 0) (cell 137 t x 1) := by
    rw [cell_step]
    unfold axisNext
    by_cases hp : x%2=0
    · rw [if_pos hp]
      cases hc : cell 137 t x 0 with
      | false => simpa using dark_even_birth (cell_dominated t) x 0 (by simpa using hp) hc
      | true =>
        unfold step
        simp only [hc,zero_add,zero_sub,mirrorY t x 1]
        cases cell 137 t (x-1) 0 <;> cases cell 137 t (x+1) 0 <;> cases cell 137 t x 1 <;> decide
    · rw [if_neg hp]
      apply Bool.eq_iff_iff.mpr
      rw [odd_birth_neighbors (cell_dominated t) x 0 (by omega)]
      simp [mirrorY t x 1,and_comm,and_left_comm]
  exact ⟨cell_dominated, diagonal_phase, first_axis_off, native_axis_update⟩
end OMA.R_oeis_a279141_R1

-- The domination theorem used here is due to @connoranderson in
-- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a279141.R1.lean .
namespace A279141Probe
open OMA.S_oeis_a279141 OMA.R_oeis_a279141_R1
def rule (c e w n s : Bool) := (137:ℕ).testBit (c.toNat + 2*(e.toNat+w.toNat+n.toNat+s.toNat))
private theorem oddTable : ∀ c e w n s : Bool,
    (c=true → e=true ∧ w=true ∧ n=true ∧ s=true) →
      rule c e w n s = (!e && !w && !n && !s) := by decide
private theorem evenTable : ∀ c e w n s : Bool,
    (c=false → e=false ∧ w=false ∧ n=false ∧ s=false) →
      (!(rule c e w n s)) = (c ^^ (e ^^ w ^^ n ^^ s)) := by decide
def dark (t : ℕ) (x y : ℤ) := !cell 137 t x y
def face (t : ℕ) (x y : ℤ) :=
  dark t (x+1) y && dark t (x-1) y && dark t x (y+1) && dark t x (y-1)
theorem oddStep (t : ℕ) (x y : ℤ) (h : (x+y)%2=1) :
    cell 137 (t+1) x y = face t x y :=
  oddTable _ _ _ _ _ (local_rules.1 t x y h)
theorem evenStep (t : ℕ) (x y : ℤ) (h : (x+y)%2=0) :
    dark (t+1) x y = (cell 137 t x y ^^
      (cell 137 t (x+1) y ^^ cell 137 t (x-1) y ^^
       cell 137 t x (y+1) ^^ cell 137 t x (y-1))) := by
  apply evenTable
  intro hc
  have e := local_rules.1 t (x+1) y (by omega)
  have w := local_rules.1 t (x-1) y (by omega)
  have n := local_rules.1 t x (y+1) (by omega)
  have s := local_rules.1 t x (y-1) (by omega)
  simp only [add_sub_cancel_right,sub_add_cancel,hc] at e w n s
  grind
theorem eliminateOdd (t : ℕ) (x y : ℤ) (h : (x+y)%2=0) :
    dark (t+2) x y =
      (!dark (t+1) x y ^^ (face t (x+1) y ^^ face t (x-1) y ^^
        face t x (y+1) ^^ face t x (y-1))) := by
  rw [evenStep (t+1) x y h, oddStep t (x+1) y (by omega), oddStep t (x-1) y (by omega),
      oddStep t x (y+1) (by omega), oddStep t x (y-1) (by omega)]
  simp [dark]
def rot (t : ℕ) (u v : ℤ) := dark t (u+v) (u-v)
def box (t : ℕ) (u v : ℤ) :=
  rot t u v && rot t (u+1) v && rot t u (v+1) && rot t (u+1) (v+1)
theorem eastFace (t : ℕ) (u v : ℤ) :
    face t (u+v+1) (u-v) = box t u v := by
  unfold face box rot
  ring_nf
  ac_rfl
theorem rotatedTwoStep (t : ℕ) (u v : ℤ) :
    rot (t+2) u v = (!rot (t+1) u v ^^ (box t u v ^^
      box t (u-1) (v-1) ^^ box t u (v-1) ^^ box t (u-1) v)) := by
  have e := eastFace t u v
  have w := eastFace t (u-1) (v-1)
  have n := eastFace t u (v-1)
  have s := eastFace t (u-1) v
  have h := eliminateOdd t (u+v) (u-v) (by omega)
  unfold rot
  ring_nf at e w n s h ⊢
  rw [e,w,n,s] at h
  exact h
end A279141Probe

namespace A279141Probe
open OMA.S_oeis_a279141 OMA.R_oeis_a279141_R1

theorem darkRebirth (t : ℕ) (u v : ℤ) (h : rot t u v = true) :
    rot (t+1) u v = false := by
  let x := u+v
  let y := u-v
  have hp : (x+y)%2=0 := by dsimp [x,y]; omega
  have hc : cell 137 t x y = false := by simpa [rot,dark,x,y] using h
  have e := local_rules.1 t (x+1) y (by omega)
  have w := local_rules.1 t (x-1) y (by omega)
  have n := local_rules.1 t x (y+1) (by omega)
  have s := local_rules.1 t x (y-1) (by omega)
  simp only [add_sub_cancel_right,sub_add_cancel,hc] at e w n s
  change dark (t+1) x y = false
  rw [evenStep t x y hp, hc]
  grind

theorem centralCancellation (t : ℕ) (u v : ℤ) (h : rot t u v = false) :
    rot (t+2) u v = !(rot (t+1) u v) := by
  rw [rotatedTwoStep]
  simp [box, h]

theorem returnTwoOrThree (t : ℕ) (u v : ℤ) (h : rot t u v = true) :
    rot (t+1) u v = false ∧
      rot (t+3) u v = !(rot (t+2) u v) := by
  have next := darkRebirth t u v h
  exact ⟨next, centralCancellation (t+1) u v next⟩

end A279141Probe

namespace A279141Probe
def allowed3 (a b c : Bool) : Bool := !(a && b) && (a || b || c)
theorem sixClock : ∀ a b c d e f : Bool,
    (allowed3 a b c && allowed3 b c d && allowed3 c d e &&
     allowed3 d e f && allowed3 e f a && allowed3 f a b) = true →
    ([a,b,c,d,e,f] = [true,false,true,false,true,false] ∨
     [a,b,c,d,e,f] = [false,true,false,true,false,true] ∨
     [a,b,c,d,e,f] = [true,false,false,true,false,false] ∨
     [a,b,c,d,e,f] = [false,true,false,false,true,false] ∨
     [a,b,c,d,e,f] = [false,false,true,false,false,true]) := by decide
end A279141Probe

namespace A279141Probe

theorem three_allowed (t : ℕ) (u v : ℤ) :
    allowed3 (rot t u v) (rot (t+1) u v) (rot (t+2) u v) = true := by
  cases start : rot t u v with
  | false =>
    have next := centralCancellation t u v start
    cases middle : rot (t+1) u v <;> simp_all [allowed3]
  | true =>
    have next := darkRebirth t u v start
    simp [allowed3, next]

/-- If a site's two consecutive values agree across six stages, those six
stages have one of the five possible phase patterns. -/
theorem six_stage_patterns (t : ℕ) (u v : ℤ)
    (h6 : rot (t+6) u v = rot t u v)
    (h7 : rot (t+7) u v = rot (t+1) u v) :
    [rot t u v, rot (t+1) u v, rot (t+2) u v, rot (t+3) u v,
      rot (t+4) u v, rot (t+5) u v] ∈
    [[true,false,true,false,true,false], [false,true,false,true,false,true],
     [true,false,false,true,false,false], [false,true,false,false,true,false],
     [false,false,true,false,false,true]] := by
  have h0 := three_allowed t u v
  have h1 := three_allowed (t+1) u v
  have h2 := three_allowed (t+2) u v
  have h3 := three_allowed (t+3) u v
  have h4 := three_allowed (t+4) u v
  have h5 := three_allowed (t+5) u v
  simp only [Nat.add_assoc, Nat.reduceAdd, h6, h7] at h1 h2 h3 h4 h5
  have cases := sixClock (rot t u v) (rot (t+1) u v) (rot (t+2) u v)
    (rot (t+3) u v) (rot (t+4) u v) (rot (t+5) u v) (by rw [h0,h1,h2,h3,h4,h5]; decide)
  simpa using cases

end A279141Probe

#print axioms A279141Probe.rotatedTwoStep
#print axioms A279141Probe.returnTwoOrThree
#print axioms A279141Probe.sixClock
#print axioms A279141Probe.six_stage_patterns
