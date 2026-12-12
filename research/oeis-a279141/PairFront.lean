import Rule137

/-!
# The wavefront and the two even-axis hypotheses for A279141

For every pair index and every stage with front depth from 14 to 255
inclusive, both hypotheses of reduction R3 hold for the original singleton
seed. The proof packs a moving triangular region into a natural number,
proves its update correct in the Lean kernel, and verifies a cycle.

For arbitrary depth, assuming pair synchrony, the representative phase
condition is equivalent to a spatial condition at dark representatives.

Credit: PythonProgrammer77 with OpenAI Codex. Rule137 supplies the
original formalization by @clementtrecourt, the symmetries and domination
theorem by @connoranderson, and our previously published two-step rule.
-/

/-! A finite-width exact simulation at a moving front of Rule 137. -/
namespace A279141Band
open OMA.S_oeis_a279141 OMA.R_oeis_a279141_R1

def pitch (b : ℕ) := 2*b+3
def size (b : ℕ) := pitch b*(b+1)
def idx (b : ℕ) (d y : ℤ) : ℤ := (pitch b:ℤ)*d+(b:ℤ)+1+y
def atBit (n : ℕ) (i : ℤ) : Bool := decide (0 ≤ i) && n.testBit i.toNat
def tick (b q f : ℕ) : ℕ :=
  let l := pitch b
  let c := f <<< l
  let e := f <<< (2*l)
  let n := f <<< (l-1)
  let s := f <<< (l+1)
  let p := f ^^^ e ^^^ n ^^^ s
  let res := if q%2=0 then (c ||| f ||| e ||| n ||| s) ^^^ (c &&& p)
             else (c &&& f &&& e &&& n &&& s) ||| (p ^^^ (c &&& p))
  res &&& (2^size b-1)

def frame (b : ℕ) : ℕ → ℕ
  | 0 => 2^(b+1)
  | t+1 => tick b t (frame b t)

private theorem shifted (f k : ℕ) (i : ℤ) :
    atBit (f <<< k) i = atBit f (i-k) := by
  simp only [atBit, Nat.testBit_shiftLeft]
  by_cases lo : 0 ≤ i
  · by_cases le : (k:ℤ) ≤ i
    · have a : k ≤ i.toNat := by omega
      have h : 0 ≤ i-(k:ℤ) := by omega
      have eq : (i-(k:ℤ)).toNat = i.toNat-k := by omega
      simp [lo, a, le, eq]
    · have a : ¬ k ≤ i.toNat := by omega
      have h : ¬ 0 ≤ i-(k:ℤ) := by omega
      simp [lo, a, le]
  · have h : ¬ 0 ≤ i-(k:ℤ) := by omega
    simp [lo, show ¬ (k:ℤ) ≤ i by omega]

private theorem gate_even : ∀ c w e n s : Bool,
   (A279141Probe.rule c e w n s ^^ true) =
    ((c || w || e || n || s) ^^ (c && (w ^^ e ^^ n ^^ s))) := by decide

private theorem gate_odd : ∀ c w e n s : Bool,
   A279141Probe.rule (!c) (!e) (!w) (!n) (!s) =
    ((c && w && e && n && s) || ((w ^^ e ^^ n ^^ s) ^^ (c && (w ^^ e ^^ n ^^ s)))) := by decide

/-- All bits strictly ahead of the front are zero deviations, even at the edge of the triangle. -/
private theorem idx_neg (b : ℕ) (d y : ℤ) (hd : d<0) (hy : d+|y|≤b) :
    idx b d y < 0 := by
  have a := le_abs_self y
  have h := mul_nonneg (show (0:ℤ) ≤ 2*(b:ℤ)+2 by omega) (show 0 ≤ -1-d by omega)
  unfold idx pitch; push_cast; nlinarith

private theorem idx_bounds (b : ℕ) (d y : ℤ) (hd : 0≤d) (hy : d+|y|≤b) :
    0 ≤ idx b d y ∧ idx b d y < (size b:ℤ) := by
  have yl := neg_abs_le y
  have yu := le_abs_self y
  have pos := abs_nonneg y
  have a := mul_nonneg (show 0 ≤ 2*(b:ℤ)+3 by omega) hd
  have c := mul_nonneg (show 0 ≤ 2*(b:ℤ)+3 by omega) (show 0 ≤ (b:ℤ)-d by omega)
  unfold idx size pitch; push_cast; constructor <;> nlinarith

private theorem tick_read (b q f : ℕ) (d y : ℤ)
    (hd : 0≤d) (hy : d+|y|≤b) :
    atBit (tick b q f) (idx b d y) =
      (let c := atBit f (idx b (d-1) y)
       let w := atBit f (idx b d y)
       let e := atBit f (idx b (d-2) y)
       let n := atBit f (idx b (d-1) (y+1))
       let s := atBit f (idx b (d-1) (y-1))
       let p := w ^^ e ^^ n ^^ s
       if q%2=0 then (c || w || e || n || s) ^^ (c && p)
       else (c && w && e && n && s) || (p ^^ (c && p))) := by
  obtain ⟨lo,hi⟩ := idx_bounds b d y hd hy
  let i := idx b d y
  have a : (i-(pitch b:ℤ)) = idx b (d-1) y := by dsimp [i,idx]; ring
  have a₂ : (i-((2*pitch b:ℕ):ℤ)) = idx b (d-2) y := by dsimp [i,idx]; push_cast; ring
  have an : (i-((pitch b-1:ℕ):ℤ)) = idx b (d-1) (y+1) := by
    dsimp [i,idx]; rw [Nat.cast_sub (show 1 ≤ pitch b by unfold pitch; omega)]; push_cast; ring
  have as' : (i-((pitch b+1:ℕ):ℤ)) = idx b (d-1) (y-1) := by dsimp [i,idx]; push_cast; ring
  have bit (k : ℕ) : (f <<< k).testBit i.toNat = atBit f (i-k) := by
    rw [← shifted]; simp [atBit, i, lo]
  have wbit : f.testBit i.toNat = atBit f (idx b d y) := by simp [atBit, i, lo]
  have lt : i.toNat < size b := by dsimp [i]; omega
  change atBit (tick b q f) i = _
  unfold tick
  dsimp only
  by_cases z : q%2=0 <;>
    simp only [z, if_true, if_false, atBit, show 0 ≤ i from lo, decide_true,
      Bool.true_and, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow_sub_one,
      lt, Bool.and_true, bit, wbit, a, a₂, an, as']


/-- This is an exact identity for the singleton seed, for all stages. The signed
transverse coordinate may have either sign. No transverse boundary data are used. -/
theorem frame_exact (b t : ℕ) (d y : ℤ) (hy : d+|y|≤b) :
    cell 137 t ((t:ℤ)-d) y =
      (atBit (frame b t) (idx b d y) ^^ decide (t%2=1)) := by
  induction t generalizing d y with
  | zero =>
    by_cases hd : d<0
    · have hi := idx_neg b d y hd hy
      simp [atBit, show ¬ 0 ≤ idx b d y by omega, cell, show d ≠ 0 by omega]
    · have lo := (idx_bounds b d y (by omega) hy).1
      have h : (idx b d y).toNat = b+1 ↔ d=0 ∧ y=0 := by
        by_cases z : d=0
        · subst d; simp [idx] at lo ⊢; omega
        · have a := neg_abs_le y
          have c := mul_nonneg (show 0 ≤ 2*(b:ℤ)+3 by omega) (show 0 ≤ d-1 by omega)
          unfold idx pitch at lo ⊢; push_cast at lo ⊢
          have e : (2*(b:ℤ)+3)*d+(b:ℤ)+1+y > b+1 := by nlinarith
          omega
      simp [atBit, lo, frame, Nat.testBit_two_pow, cell, h, eq_comm]
  | succ t ih =>
    by_cases hd : d<0
    · have hi := idx_neg b d y hd hy
      rw [outside (t+1) ((t+1:ℕ)-d) y (by
        have a := le_abs_self ((t+1:ℕ)-d); have c := abs_nonneg y; push_cast at *; omega)]
      simp [atBit, show ¬0 ≤ idx b d y by omega]
    · have v : |y+1| ≤ |y|+1 := by simpa using abs_add_le y (1:ℤ)
      have w : |y-1| ≤ |y|+1 := by simpa [sub_eq_add_neg] using abs_add_le y (-1:ℤ)
      have hc := ih (d-1) y (by omega)
      have he := ih (d-2) y (by omega)
      have hw := ih d y hy
      have hn := ih (d-1) (y+1) (by omega)
      have hs := ih (d-1) (y-1) (by omega)
      change A279141Probe.rule (cell 137 t (((t+1:ℕ):ℤ)-d) y)
        (cell 137 t (((t+1:ℕ):ℤ)-d+1) y) (cell 137 t (((t+1:ℕ):ℤ)-d-1) y)
        (cell 137 t (((t+1:ℕ):ℤ)-d) (y+1)) (cell 137 t (((t+1:ℕ):ℤ)-d) (y-1)) = _
      rw [show ((t+1:ℕ):ℤ)-d-1=(t:ℤ)-d by omega,
          show ((t+1:ℕ):ℤ)-d+1=(t:ℤ)-(d-2) by omega,
          show ((t+1:ℕ):ℤ)-d=(t:ℤ)-(d-1) by omega, hc, he, hw, hn, hs, frame, tick_read _ _ _ _ _ (by omega) hy]
      rcases Nat.mod_two_eq_zero_or_one t with q | q
      · have q' : (t+1)%2=1 := by omega
        simp only [q, q', Nat.zero_ne_one, decide_false, Bool.xor_false, if_true, decide_true]
        have h := gate_even (atBit (frame b t) (idx b (d-1) y)) (atBit (frame b t) (idx b d y))
          (atBit (frame b t) (idx b (d-2) y)) (atBit (frame b t) (idx b (d-1) (y+1)))
          (atBit (frame b t) (idx b (d-1) (y-1)))
        rw [← h]; simp
      · have q' : (t+1)%2≠1 := by omega
        simpa [q,q'] using gate_odd (atBit (frame b t) (idx b (d-1) y))
          (atBit (frame b t) (idx b d y)) (atBit (frame b t) (idx b (d-2) y))
          (atBit (frame b t) (idx b (d-1) (y+1))) (atBit (frame b t) (idx b (d-1) (y-1)))

end A279141Band

namespace A279141Band
open OMA.S_oeis_a279141

/-- The bit at height zero in the physical, unreflected Rule 137 configuration. -/
def readAxis (b q f d : ℕ) := f.testBit (pitch b*d+b+1) ^^ decide (q%2=1)

def testPair (b q f d : ℕ) : Bool :=
  if 14 ≤ d ∧ 24 ≤ q ∧ d+2 ≤ q ∧ (q-d)%4=2 then
    let left := readAxis b q f d
    let right := readAxis b q f (d-2)
    let wanted := if (q-d)%8=2 then decide (d%2=0) else decide (d%3≠2)
    (left == right) && (left == wanted)
  else true

def scan (b : ℕ) : (count q f : ℕ) → Bool
  | 0, _, _ => true
  | n+1, q, f => ((List.range (b+1)).all (testPair b q f)) &&
      scan b n (q+1) (tick b q f)

theorem scan_sound (b n q : ℕ) (h : scan b n q (frame b q) = true)
    (t d : ℕ) (hlo : q≤t) (hhi : t<q+n) (hd : d≤b) :
    testPair b t (frame b t) d = true := by
  induction n generalizing q with
  | zero => omega
  | succ n ih =>
    obtain ⟨row, rest⟩ := Bool.and_eq_true_iff.mp h
    by_cases isNow : t=q
    · subst t; exact (List.all_eq_true.mp row) d (List.mem_range.mpr (by omega))
    · exact ih (q+1) rest (by omega) (by omega)

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
theorem seedCycle : frame 255 515 = frame 255 259 := by decide +kernel

set_option maxRecDepth 300000 in
set_option maxHeartbeats 10000000 in
theorem checkedFront : scan 255 515 0 (frame 255 0) = true := by decide +kernel


end A279141Band

namespace A279141Band
open OMA.S_oeis_a279141

set_option maxRecDepth 4096
attribute [local irreducible] frame

def stage (t : ℕ) := if t<259 then t else 259+(t-259)%256

private theorem stage_mod (t : ℕ) : t%8=(stage t)%8 ∧ t%2=(stage t)%2 := by
  unfold stage; split <;> omega

private theorem tick_match (b t u f : ℕ) (h : t%2=u%2) : tick b t f=tick b u f := by
  simp only [tick,h]

private theorem stage_next (t : ℕ) : stage (t+1) = if stage t=514 then 259 else stage t+1 := by
  by_cases early : t<259
  · have one : stage t=t := if_pos early
    rw [one, if_neg (by omega : t≠514)]
    by_cases h : t+1<259
    · exact if_pos h
    · have v : t+1=259 := by omega
      rw [v]; decide
  · have right := Nat.mod_lt (t-259) (by decide : 0<256)
    have et : 259≤t := by omega
    have ht : 259≤t+1 := by omega
    have vv : t+1-259=(t-259)+1 := by omega
    simp only [stage, if_neg early, if_neg (by omega : ¬t+1<259), vv]
    rw [Nat.add_mod (t-259) 1 256]
    change 259+((t-259)%256+1)%256 = _
    by_cases r : (t-259)%256=255
    · rw [r]; decide
    · rw [Nat.mod_eq_of_lt (by omega : (t-259)%256+1<256),if_neg (by omega : 259+(t-259)%256≠514)]
      omega

theorem frame_stage (t : ℕ) : frame 255 t = frame 255 (stage t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [frame, ih, tick_match 255 t (stage t) _ (stage_mod t).2]
    rw [← frame.eq_2]
    by_cases back : stage t=514
    · have next : stage (t+1)=259 := (stage_next t).trans (if_pos back)
      exact (congrArg (frame 255) (show stage t+1=515 by omega)).trans
        (seedCycle.trans (congrArg (frame 255) next.symm))
    · exact congrArg (frame 255) ((stage_next t).trans (if_neg back)).symm

private theorem physical_axis (b t d : ℕ) (hd : d ≤ b) :
    cell 137 t ((t:ℤ)-(d:ℤ)) 0 = readAxis b t (frame b t) d := by
  have h := frame_exact b t (d:ℤ) 0 (by simp; omega)
  have eq : idx b (d:ℤ) 0 = ((pitch b*d+b+1:ℕ):ℤ) := by simp [idx]
  rw [eq] at h
  simpa only [atBit, Int.natCast_nonneg, decide_true, Bool.true_and, Int.toNat_natCast, readAxis] using h

/-- The two exact R3 predicates hold at all pair indices up to depth 255 from the wavefront. -/
theorem both_lemmas_through_depth_255 (t j : ℕ) (ht : 24≤t)
    (hl : 4*j+16≤t) (hu : t≤4*j+2+255) :
    cell 137 t (4*(j:ℤ)+2) 0 = cell 137 t (4*(j:ℤ)+4) 0 ∧
    cell 137 t (4*(j:ℤ)+2) 0 =
      (if j%2=0 then decide (t%2=0) else decide ((t+j/2)%3≠2)) := by
  let d := t-(4*j+2)
  let q := stage t
  have hdt : 14 ≤ d ∧ d ≤ 255 ∧ d+4*j+2=t := by dsimp [d]; omega
  have hq : 24≤q ∧ q<515 ∧ d+2≤q := by dsimp [q,stage]; split_ifs <;> omega
  have hm := stage_mod t
  have hr : (q-d)%4=2 := by dsimp [q]; omega
  have h8 : (q-d)%8=2 ↔ j%2=0 := by dsimp [q]; omega
  have tab := scan_sound 255 515 0 checkedFront q d (by omega) (by omega) hdt.2.1
  simp only [testPair, if_pos (show 14≤d ∧ 24≤q ∧ d+2≤q ∧ (q-d)%4=2 from
    ⟨hdt.1,hq.1,hq.2.2,hr⟩), Bool.and_eq_true, beq_iff_eq] at tab
  have val (k : ℕ) (hk : k≤255) :
      cell 137 t ((t:ℤ)-(k:ℤ)) 0 = readAxis 255 q (frame 255 q) k := by
    rw [physical_axis 255 t k hk, frame_stage]
    simp [readAxis, q, hm.2]
  have a := val d hdt.2.1
  have c := val (d-2) (by omega)
  rw [show (t:ℤ)-(d:ℤ)=4*(j:ℤ)+2 by omega] at a
  rw [show (t:ℤ)-((d-2:ℕ):ℤ)=4*(j:ℤ)+4 by omega] at c
  refine ⟨a.trans (tab.1.trans c.symm), ?_⟩
  rw [a,tab.2]
  by_cases e : j%2=0
  · rw [if_pos e, if_pos (h8.mpr e)]
    have v : (d%2=0) ↔ (t%2=0) := by omega
    exact decide_eq_decide.mpr v
  · rw [if_neg e, if_neg (fun k => e (h8.mp k))]
    have sum : t+j/2=d+9*(j/2)+6 := by omega
    have v : (d%3≠2) ↔ ((t+j/2)%3≠2) := by rw [sum]; omega
    exact decide_eq_decide.mpr v

end A279141Band

namespace A279141Clock
open OMA.S_oeis_a279141 OMA.R_oeis_a279141_R1 A279141Probe A279141Band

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


def wanted (t j : ℕ) : Bool :=
  if j%2=0 then decide (t%2=0) else decide ((t+j/2)%3≠2)
def anchor (t j : ℕ) := cell 137 t (4*(j:ℤ)+2) 0
def adjacent (t j : ℕ) := cell 137 t (4*(j:ℤ)+3) 1
def sync : Prop := ∀ t j : ℕ, 24≤t → 4*j+16≤t →
  cell 137 t (4*(j:ℤ)+2) 0 = cell 137 t (4*(j:ℤ)+4) 0
def phase : Prop := ∀ t j : ℕ, 24≤t → 4*j+16≤t → anchor t j = wanted t j
def corner : Prop := ∀ t j : ℕ, 24≤t → 4*j+16≤t → anchor t j=false →
  adjacent t j = decide (j%2=0)
def evolve (j : ℕ) (a b : Bool) : Bool := if j%2=0 then !b else a ^^ b

/-- Cancellation across synchronized pairs leaves every intervening odd cell dark. -/
theorem quiet (h : sync) (t j : ℕ) (ht : 24 ≤ t) (hd : 4*j+12 ≤ t) :
    cell 137 t (4*(j:ℤ)+1) 0 = false := by
  induction j with
  | zero => simpa using local_rules.2.2.1 t
  | succ j ih =>
    have h0 := h t j ht (by omega)
    have h1 := h (t+1) j (by omega) (by omega)
    have a := axis_parity_step t (4*(j:ℤ)+2) (by omega)
    have b := axis_parity_step t (4*(j:ℤ)+4) (by omega)
    have old := ih (by omega)
    push_cast
    ring_nf at a b old h0 h1 ⊢
    rw [b, a, old, h0, h1]
    simp

/-- The real two-stage update reads the off-axis corner only when the anchor is dark. -/
theorem anchor_step (h : sync) (t j : ℕ) (ht : 24≤t) (hd : 4*j+16≤t) :
    anchor (t+2) j = ((!anchor (t+1) j) ^^ (!(anchor t j || adjacent t j))) := by
  have mid :=  local_rules.2.2.2 t (4*(j:ℤ)+3)
  rw [if_neg (by omega : ¬ (4*(j:ℤ)+3)%2=0)] at mid
  have a := axis_parity_step (t+1) (4*(j:ℤ)+2) (by omega)
  rw [show 4*(j:ℤ)+2+1=4*(j:ℤ)+3 by omega, show 4*(j:ℤ)+2-1=4*(j:ℤ)+1 by omega,
      quiet h (t+1) j (by omega) (by omega)] at a
  rw [show 4*(j:ℤ)+3-1=4*(j:ℤ)+2 by omega, show 4*(j:ℤ)+3+1=4*(j:ℤ)+4 by omega,
      ← h t j ht hd] at mid
  change cell 137 (t+1) (4*(j:ℤ)+3) 0 = !(anchor t j || anchor t j || adjacent t j) at mid
  change cell 137 (t+1) (4*(j:ℤ)+3) 0 = (false ^^ (anchor (t+2) j ^^ !anchor (t+1) j)) at a
  rw [mid] at a
  cases e : anchor (t+2) j <;> cases f : anchor (t+1) j <;>
    cases g : anchor t j <;> cases k : adjacent t j <;> simp_all

private theorem wanted_step (t j : ℕ) :
    wanted (t+2) j = evolve j (wanted t j) (wanted (t+1) j) := by
  by_cases e : j%2=0
  · simp only [wanted,e,evolve,if_true]
    by_cases t%2=0
    · rw [decide_eq_true (by omega : (t+2)%2=0),decide_eq_false (by omega : ¬(t+1)%2=0)]; decide
    · rw [decide_eq_false (by omega : ¬(t+2)%2=0),decide_eq_true (by omega : (t+1)%2=0)]; decide
  · simp only [wanted,e,evolve,if_false]
    rcases show (t+j/2)%3=0 ∨ (t+j/2)%3=1 ∨ (t+j/2)%3=2 by omega with r | r | r <;>
      (first | rw [decide_eq_true (by omega : (t+2+j/2)%3≠2)] | rw [decide_eq_false (by omega : ¬(t+2+j/2)%3≠2)]) <;>
      (first | rw [decide_eq_true (by omega : (t+j/2)%3≠2)] | rw [decide_eq_false (by omega : ¬(t+j/2)%3≠2)]) <;>
      (first | rw [decide_eq_true (by omega : (t+1+j/2)%3≠2)] | rw [decide_eq_false (by omega : ¬(t+1+j/2)%3≠2)]) <;> decide

theorem predicted_step (h : sync) (c : corner) (t j : ℕ) (ht : 24≤t) (hd : 4*j+16≤t) :
    anchor (t+2) j = evolve j (anchor t j) (anchor (t+1) j) := by
  rw [anchor_step h t j ht hd]
  cases a : anchor t j with
  | true => by_cases e : j%2=0 <;> simp [e,evolve]
  | false =>
    rw [c t j ht hd a]
    by_cases e : j%2=0 <;> simp [e,evolve]

theorem phase_of_corner_from_seed (h : sync) (c : corner)
    (seed : ∀ t j : ℕ, 24≤t → 4*j+16≤t → t≤4*j+2+255 → anchor t j=wanted t j) : phase := by
  intro t j
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht hd
    by_cases front : t≤4*j+2+255
    · exact seed t j ht hd front
    · have a := ih (t-2) (by omega) (by omega) (by omega)
      have b := ih (t-1) (by omega) (by omega) (by omega)
      have s := predicted_step h c (t-2) j (by omega) (by omega)
      have w := wanted_step (t-2) j
      rw [show t-2+1=t-1 by omega,show t-2+2=t by omega] at s w
      rw [s,a,b,←w]

theorem corner_of_phase (h : sync) (p : phase) : corner := by
  intro t j ht hd dark
  have step := anchor_step h t j ht hd
  have recur := wanted_step t j
  rw [← p t j ht hd, ← p (t+1) j (by omega) (by omega),
      ← p (t+2) j (by omega) (by omega), dark] at recur
  rw [dark,recur] at step
  by_cases e : j%2=0 <;> cases a : anchor (t+1) j <;> cases b : adjacent t j <;>
    simp_all [evolve]


end A279141Clock

namespace A279141Clock
open A279141Band

/-- Assuming synchrony, the remaining all-stage clock lemma is equivalent to
a constraint on a single off-axis neighbor only when the axis cell is dark. -/
theorem phase_iff_corner (h : sync) : phase ↔ corner :=
  ⟨corner_of_phase h, fun c => phase_of_corner_from_seed h c
    (fun t j ht hd hi => (both_lemmas_through_depth_255 t j ht hd hi).2)⟩

end A279141Clock

namespace A279141Final
open OMA.S_oeis_a279141 OMA.R_oeis_a279141_R1 A279141Probe
theorem firstLag (t : ℕ) : cell 137 (t+1) 1 1 = cell 137 t 0 0 := by
  rw [local_rules.2.1,local_rules.2.1]
  simp
  omega
theorem noDarkPair (t : ℕ) (u : ℤ) (h : cell 137 t (2*u) 0=false) :
    cell 137 (t+1) (2*u) 0=true := by
  have v := darkRebirth t u u
  simp [rot,dark,←two_mul,h] at v
  exact v
theorem blockedByLag (t : ℕ) (j : ℕ)
    (lag : cell 137 (t+1) (4*(j:ℤ)+1) 1=cell 137 t (4*(j:ℤ)) 0) :
    cell 137 (t+2) (4*(j:ℤ)+1) 0=false := by
  have h := local_rules.2.2.2 (t+1) (4*(j:ℤ)+1)
  simp only [if_neg (by omega : ¬ (4*(j:ℤ)+1)%2=0),add_sub_cancel_right] at h
  rw [h,lag]
  cases hc : cell 137 t (4*(j:ℤ)) 0 with
  | true => simp
  | false =>
    have p := noDarkPair t (2*(j:ℤ))
    rw [show 2*(2*(j:ℤ))=4*(j:ℤ) by ring] at p
    simp [p hc]
end A279141Final

open A279141Probe
namespace A279141Final

def flux (t : ℕ) (u v : ℤ) :=
  box t u v ^^ box t (u-1) (v-1) ^^ box t u (v-1) ^^ box t (u-1) v
def defect (t : ℕ) (u v : ℤ) := rot (t+1) (u+1) v ^^ rot t u v

theorem lagFlux (t : ℕ) (u v : ℤ) :
    defect (t+2) u v = (defect (t+1) u v ^^ (flux (t+1) (u+1) v ^^ flux t u v)) := by
  have a : rot (t+3) (u+1) v = (!(rot (t+2) (u+1) v) ^^ flux (t+1) (u+1) v) :=
    rotatedTwoStep (t+1) (u+1) v
  have b : rot (t+2) u v = (!(rot (t+1) u v) ^^ flux t u v) :=
    rotatedTwoStep t u v
  unfold defect
  rw [a,b]
  generalize rot (t+2) (u+1) v = p
  generalize rot (t+1) u v = q
  generalize flux (t+1) (u+1) v = a
  generalize flux t u v = b
  cases p <;> cases q <;> cases a <;> cases b <;> decide

end A279141Final

namespace A279141Final
open OMA.S_oeis_a279141 OMA.R_oeis_a279141_R1 A279141Probe
theorem noQuadrantLag (t : ℕ) (u : ℤ) (h : 0<u) :
  rot (t+1) (u+1) 0 ≠ rot t u 0 := by
  simp [rot,dark,local_rules.2.1,show u ≠ 0 by omega,show u+1 ≠ 0 by omega]
  omega
end A279141Final

#print axioms A279141Band.both_lemmas_through_depth_255
#print axioms A279141Clock.phase_iff_corner
#print axioms A279141Final.lagFlux
#print axioms A279141Final.noQuadrantLag
