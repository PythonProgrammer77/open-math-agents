import Diagram

namespace Rule137
open OMA.S_oeis_a279143

/- The domination invariant and this proof are adapted from the A279141/A279143 R1 reduction. -/
theorem odd_dominates : ∀ (t : ℕ) (x y : ℤ), (x+y)%2=1 → cell 137 t x y=true →
      cell 137 t (x+1) y=true ∧ cell 137 t (x-1) y=true ∧
      cell 137 t x (y+1)=true ∧ cell 137 t x (y-1)=true := by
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
  exact cell_dominated

def compatible (even c w : Bool) : Prop :=
  if even then w=true → c=true else c=true → w=true

theorem observed_edge (t : ℕ) (x y : ℤ) : compatible (decide ((x+y)%2=0))
    (cell 137 t x y) (cell 137 t (x-1) y) := by
  by_cases h : (x+y)%2=0
  · simp only [compatible,decide_eq_true h,if_true]
    intro hw
    have step := odd_dominates t (x-1) y (by omega) hw
    simpa using step.1
  · simp only [compatible,decide_eq_false h]
    exact fun hc => (odd_dominates t x y (by omega) hc).2.1

def guarded (even c e n s : Bool) : Bool :=
  if even then !c else c || e || n || s

theorem forced_bit (even c e n s w v : Bool)
    (hc : compatible even c w) (hv : compatible even c v)
    (hg : guarded even c e n s = true) : rule c e w n s = rule c e v n s := by
  revert hc hv hg
  cases even <;> cases c <;> cases e <;> cases n <;> cases s <;> cases w <;> cases v <;> simp [compatible,guarded,rule]

theorem moving_reset (t u : ℕ) (x y a b : ℤ)
    (hp : (x+y)%2=(a+b)%2)
    (hc : cell 137 t x y = cell 137 u a b)
    (he : cell 137 t (x+1) y = cell 137 u (a+1) b)
    (hn : cell 137 t x (y+1) = cell 137 u a (b+1))
    (hs : cell 137 t x (y-1) = cell 137 u a (b-1))
    (hg : guarded (decide ((x+y)%2=0)) (cell 137 t x y) (cell 137 t (x+1) y)
      (cell 137 t x (y+1)) (cell 137 t x (y-1)) = true) :
    cell 137 (t+1) x y = cell 137 (u+1) a b := by
  simp only [cell,lookup]
  have l := observed_edge t x y
  have r := observed_edge u a b
  rw [← hp, ← hc] at r
  rw [← hc,← he,← hn,← hs]
  exact forced_bit _ _ _ _ _ _ _ l r hg

#print axioms odd_dominates
#print axioms moving_reset
end Rule137
