import Rule137

/-! Finite propagation and a conditional dyadic reduction of row-four periodicity. -/
namespace A279141Return
open A279141Probe

-- The south-eastern coordinate k = u-v is the physical height.
def frame (g u k : ℕ) := rot (2*u+g) (u:ℤ) ((u:ℤ)-k)

-- Frame the west/east plaquette products by their shared middle-layer gate.
def mix (c w e south north sw nw se ne : Bool) : Bool :=
  c && ((w && ((south && sw) ^^ (north && nw))) ^^
        (e && ((south && se) ^^ (north && ne))))

private theorem factor : ∀ c w e s n sw nw se ne : Bool,
    ((c && e && n && ne) ^^ (sw && s && w && c) ^^
     (s && se && c && e) ^^ (w && c && nw && n)) =
    mix c w e s n sw nw se ne := by decide

theorem factoredRotation (t : ℕ) (u v : ℤ) :
    rot (t+2) u v = (!(rot (t+1) u v) ^^ mix (rot t u v)
      (rot t (u-1) v) (rot t (u+1) v) (rot t u (v-1)) (rot t u (v+1))
      (rot t (u-1) (v-1)) (rot t (u-1) (v+1))
      (rot t (u+1) (v-1)) (rot t (u+1) (v+1))) := by
  rw [rotatedTwoStep]
  unfold box
  simp only [sub_add_cancel]
  rw [factor]

-- Increasing u along a constant g (side depth) uses only the previous
-- column at heights k, k-1 and k-2. Its common same-depth gate is k-1.
theorem sideTransfer (g u k : ℕ) :
    frame (g+4) (u+1) (k+2) = (!(frame (g+3) (u+1) (k+2)) ^^
      mix (frame (g+2) (u+1) (k+2)) (frame (g+4) u (k+1))
        (frame g (u+2) (k+3)) (frame (g+2) (u+1) (k+3))
        (frame (g+2) (u+1) (k+1)) (frame (g+4) u (k+2)) (frame (g+4) u k)
        (frame g (u+2) (k+4)) (frame g (u+2) (k+2))) := by
  unfold frame
  push_cast
  have h := factoredRotation (2*(u+1)+g+2) (u+1) ((u+1:ℤ)-(k+2))
  ring_nf at h ⊢
  exact h
#print axioms sideTransfer
end A279141Return

open OMA.S_oeis_a279141
namespace A279141Return

theorem propagateHalf {t₀ t₁ : ℕ} {cut shift : ℤ}
    (h : ∀ x y : ℤ, cut ≤ x → cell 137 t₀ x y = cell 137 t₁ (x+shift) y)
    (s : ℕ) (x y : ℤ) (hx : cut + s ≤ x) :
    cell 137 (t₀+s) x y = cell 137 (t₁+s) (x+shift) y := by
  induction s generalizing x y with
  | zero => simpa using h x y (by omega)
  | succ s ih =>
    change A279141Probe.rule (cell 137 (t₀+s) x y)
      (cell 137 (t₀+s) (x+1) y) (cell 137 (t₀+s) (x-1) y)
      (cell 137 (t₀+s) x (y+1)) (cell 137 (t₀+s) x (y-1)) =
      A279141Probe.rule (cell 137 (t₁+s) (x+shift) y)
      (cell 137 (t₁+s) (x+shift+1) y) (cell 137 (t₁+s) (x+shift-1) y)
      (cell 137 (t₁+s) (x+shift) (y+1)) (cell 137 (t₁+s) (x+shift) (y-1))
    rw [ih x y (by omega),ih (x+1) y (by omega),ih (x-1) y (by omega),
      ih x (y+1) (by omega),ih x (y-1) (by omega)]
    rw [show x+1+shift=x+shift+1 by ring, show x-1+shift=x+shift-1 by ring]

def cornerCopy (T : ℕ) : Prop := ∀ x y : ℤ, 4 ≤ x →
    cell 137 T x y = cell 137 (2*T) (x+T) y

theorem copyLater {T : ℕ} (h : cornerCopy T) (t : ℕ) (x y : ℤ)
    (ht : T ≤ t) (hx : (t:ℤ)-x+4 ≤ T) :
    cell 137 t x y = cell 137 (t+T) (x+T) y := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le ht
  have e := propagateHalf (t₀:=T) (t₁:=2*T) (cut:=4) (shift:=T) h s x y (by omega)
  convert e using 2 <;> omega

theorem finiteRowFour {T d : ℕ} (hd : d+6 ≤ T) (h : cornerCopy T)
    (small : ∀ t x : ℕ, t < 2*T → t=x+d →
      cell 137 (t+2) x 4 = cell 137 t x 4) (t x : ℕ) (ht : t=x+d) :
    cell 137 (t+2) x 4 = cell 137 t x 4 := by
  induction t using Nat.strong_induction_on generalizing x with
  | h t ih =>
    by_cases bounded : t < 2*T
    · exact small t x bounded ht
    · obtain ⟨s,hs⟩ : ∃ s : ℕ, t=s+T := ⟨t-T,by omega⟩
      obtain ⟨z,hz⟩ : ∃ z : ℕ, x=z+T := ⟨x-T,by omega⟩
      have old := ih s (by omega) z (by omega)
      have current := copyLater h s z 4 (by omega) (by omega)
      have future := copyLater h (s+2) z 4 (by omega) (by omega)
      rw [show s+2+T = t+2 by omega, ←hs] at *
      rw [show (z:ℤ)+(T:ℤ)=(x:ℤ) by omega] at current future
      exact future.symm.trans (old.trans current)

theorem copyDoubleOuter {T : ℕ} (h : cornerCopy T)
    (x y : ℤ) (hx : (T:ℤ)+4 ≤ x) :
    cell 137 (2*T) x y = cell 137 (2*(2*T)) (x+2*T) y := by
  have h₁ := copyLater h (2*T) x y (by omega) (by omega)
  have h₂ := copyLater h (2*T+T) (x+T) y (by omega) (by omega)
  convert h₁.trans h₂ using 2 <;> push_cast <;> omega

-- The triangular inner part is the only additional part needed to double.
def centralBand (T : ℕ) : Prop := ∀ x y : ℤ, 4 ≤ x → x < (T:ℤ)+4 →
  x+|y| ≤ 2*T → cell 137 (2*T) x y = cell 137 (2*(2*T)) (x+2*T) y

theorem cornerDouble {T : ℕ} (h : cornerCopy T) (hc : centralBand T) :
    cornerCopy (2*T) := by
  intro x y hx
  push_cast
  by_cases outer : (T:ℤ)+4 ≤ x
  · exact copyDoubleOuter h x y outer
  by_cases inner : x+|y| ≤ 2*T
  · exact hc x y hx (by omega) inner
  have h1 := OMA.R_oeis_a279141_R1.outside (2*T) x y
  have h2 := OMA.R_oeis_a279141_R1.outside (2*(2*T)) (x+2*T) y
  push_cast at h1 h2
  rw [abs_of_nonneg (by omega : 0 ≤ x)] at h1
  rw [abs_of_nonneg (by positivity : 0 ≤ x+2*(T:ℤ))] at h2
  rw [h1 (by omega),h2 (by omega)]
  simp

#print axioms finiteRowFour
#print axioms cornerDouble
end A279141Return


namespace A279141Return
open OMA.S_oeis_a279141
theorem initialCopy : cornerCopy 2 := by
  intro x y hx
  have hy := abs_nonneg y
  have a := OMA.R_oeis_a279141_R1.outside 2 x y
  have b := OMA.R_oeis_a279141_R1.outside 4 (x+2) y
  rw [abs_of_nonneg (by omega : 0 ≤ x)] at a
  rw [abs_of_nonneg (by omega : 0 ≤ x+2)] at b
  exact (a (by omega)).trans (b (by omega)).symm

theorem allCopies (band : ∀ n : ℕ, centralBand (2^(n+1))) (n : ℕ) :
    cornerCopy (2^(n+1)) := by
  induction n with
  | zero => exact initialCopy
  | succ n ih => simpa only [pow_succ _ (n+1),Nat.mul_comm] using cornerDouble ih (band n)

theorem rowFourFromCones
    (band : ∀ n : ℕ, centralBand (2^(n+1)))
    (core : ∀ t x : ℕ, x+15 ≤ t → t < 4*(t-x+5) →
      cell 137 (t+2) x 4 = cell 137 t x 4)
    (t x : ℕ) (ht : x+15≤t) : cell 137 (t+2) x 4 = cell 137 t x 4 := by
  let d := t-x
  let n := Nat.log 2 (d+5)
  have hl : 2^n ≤ d+5 := Nat.pow_log_le_self _ (by omega)
  have hr : d+5 < 2^(n+1) := Nat.lt_pow_succ_log_self (b:=2) (by decide) _
  have hu : 2^(n+1) ≤ 2*(d+5) := by rw [pow_succ]; omega
  apply finiteRowFour (d:=d) (T:=2^(n+1)) (by omega) (allCopies band n)
  · intro s z hs hz
    apply core <;> dsimp [d] at * <;> omega
  · dsimp [d]; omega

#print axioms rowFourFromCones
end A279141Return
