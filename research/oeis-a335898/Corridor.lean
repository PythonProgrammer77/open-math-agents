import Bands
namespace QuotientWindow
open OMA.S_oeis_a335898

def width : ℕ → ℕ | 0 => 6 | i+1 => right i

lemma right_large (i : ℕ) : 2 ≤ left i ∧ 4 ≤ right i := by
  have W := (bands_explicit i).wide
  have : 2 ≤ left i := by cases i <;> simp [left]
  omega

lemma parent_width (i : ℕ) : 1+right i/(2*v i) ≤ width i := by
  cases i with
  | zero => decide
  | succ i =>
    rw [width]
    have hv := v0 i
    have hr := (right_large i).2
    suffices right (i+1)/(2*v (i+1)) < right i by omega
    apply (Nat.div_lt_iff_lt_mul (by have := v0 (i+1);omega)).mpr
    rw [right,v_succ]
    nlinarith [Nat.mul_le_mul_left (2*v i) (show 2 ≤ right i by omega)]

lemma flat_gate (i n d : ℕ) (hl : right (i+1) ≤ n)
    (hu : n < (2*v i+1)*(right i+1)) (dl : 2*v i+1 ≤ d) (du : d ≤ 2*(2*v i)) :
    a (n/d) = v i := by
  have B := bands_explicit i
  have w := B.wide
  have V := v0 i
  have hd : 0<d := by omega
  apply B.flat
  · apply (Nat.le_div_iff_mul_le hd).mpr
    rw [right] at hl
    calc
      left i*d ≤ left i*(2*(2*v i)) := Nat.mul_le_mul_left _ du
      _ ≤ 2*v i*(right i+1) := by nlinarith [Nat.mul_le_mul_left (2*v i) w]
      _ ≤ n := hl
  · apply Nat.lt_succ_iff.mp
    apply (Nat.div_lt_iff_lt_mul hd).mpr
    exact lt_of_lt_of_le hu (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left (right i+1) dl)

lemma gates_first (i s : ℕ) (hs : s ≤ right i)
    (h : two (v i) (a (right i+1+s/(2*v i)))) :
    ∃ p, gates (v i) (right (i+1)+s) p false false := by
  have V := v0 i
  have eqn : (right (i+1)+s)/(2*v i)=right i+1+s/(2*v i) := by
    rw [right, Nat.add_comm, Nat.add_mul_div_left _ _ (by omega),Nat.add_comm]
  have hi : right (i+1)+s < (2*v i+1)*(right i+1) := by rw [right,add_mul,one_mul];omega
  have flat := flat_gate i (right (i+1)+s)
  have Q := flat _ (by omega) hi (le_refl (2*v i+1)) (by omega)
  have R := flat (2*v i+2) (by omega) hi (by omega) (by omega)
  rcases h with h|h
  · exact ⟨false,by simpa [gates,eqn] using And.intro h (And.intro Q R)⟩
  · exact ⟨true,by simpa [gates,eqn] using And.intro h (And.intro Q R)⟩

/-- Within the band a pair of consecutive high children is impossible. -/
theorem band_pairs {k T W : ℕ} (ht : 3≤T) (seed : pairAt k (T-2) (false,false))
    (g : ∀ j≤W, ∃ p, gates k (T+j) p false false) :
    ∀ j≤W+1, ∃ s : Bool×Bool, pairAt k (T-2+j) s ∧ s≠(true,true) := by
  intro j
  induction j with
  | zero => intro _;exact ⟨(false,false),seed,by decide⟩
  | succ j ih =>
    intro h
    obtain ⟨⟨x,y⟩,st,_⟩ := ih (by omega)
    obtain ⟨p,hp⟩ := g j (by omega)
    rw [show T+j=T-2+j+2 by omega] at hp
    obtain ⟨st',_⟩ := gate_step (by omega) st hp
    refine ⟨_,st',?_⟩
    cases x <;> cases y <;> cases p <;> decide

theorem first_band (i : ℕ) : ∀ s≤width i, two (v i) (a (right i+s)) := by
  induction i with
  | zero =>
    intro s hs
    change s ≤ 6 at hs
    interval_cases s <;> unfold two <;> decide +kernel
  | succ i ih =>
    have V := v0 i
    have T := (right_large (i+1)).2
    have gatesAt (s : ℕ) (hs : s ≤ right i) : ∃ p, gates (v i) (right (i+1)+s) p false false := by
      apply gates_first i s hs
      rw [show right i+1+s/(2*v i) = right i+(1+s/(2*v i)) by omega]
      exact ih _ (by have := parent_width i; have := Nat.div_le_div_right (c := 2*v i) hs; omega)
    intro s hs
    change s ≤ right i at hs
    obtain ⟨⟨x,y⟩,st,legal⟩ := band_pairs (by omega) (start_pair i) gatesAt s (by omega)
    obtain ⟨p,hp⟩ := gatesAt s hs
    rw [show right (i+1)+s=right (i+1)-2+s+2 by omega] at hp
    obtain ⟨_,value⟩:=gate_step (by omega) st hp
    rw [v_succ,show right (i+1)+s=right (i+1)-2+s+2 by omega,value]
    cases x <;> cases y <;> simp [two,out] at legal ⊢

#print axioms first_band
#print axioms band_pairs
end QuotientWindow
