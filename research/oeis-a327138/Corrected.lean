import OMAStatements.S_oeis_a327138

/-!
# Local minima of cos(2k) and Kimberling's discrepancy bound

The A327138 review identifies the companion local-minimum sequence A327139
as the intended subject of the numerical bound. Theorem `KimberlingCos.intended`
proves its one-based exact floor formula and the bound for every positive index.
`valley` is the original pair of strict cosine comparisons at positive integers.
The literal A327138 rise conjecture was already disproved; its accepted upstream
proof is credited and reproduced at the end for the registered checker.
Sources: https://oeis.org/A327139 and https://lefttosolve.com/p/oeis-a327138
-/

namespace KimberlingCos
open Real

/-- These are the positive indices in the definition of OEIS A327139. -/
def valley (k : ℕ) : Prop := 1 ≤ k ∧
    cos (2*(k:ℝ)) > cos (2*k+2) ∧ cos (2*k+2) < cos (2*k+4)

lemma difference (x : ℝ) : cos x - cos (x+2) = 2 * sin (x+1) * sin 1 := by
  rw [cos_sub_cos,show (x+(x+2))/2=x+1 by ring,show (x-(x+2))/2= -1 by ring,sin_neg]
  ring

lemma signs (k : ℕ) : valley k ↔ 1 ≤ k ∧ 0 < sin (2*(k:ℝ)+1) ∧ sin (2*k+3) < 0 := by
  have h1 : 0 < sin 1 := sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [pi_gt_three])
  have h : 0 < (2:ℝ)*sin 1 := by positivity
  have d := difference (2*(k:ℝ)); have e := difference (2*(k:ℝ)+2)
  rw [show 2*(k:ℝ)+2+2=2*k+4 by ring,show 2*(k:ℝ)+2+1=2*k+3 by ring] at e
  rw [show 2*sin (2*(k:ℝ)+1)*sin 1=(2*sin 1)*sin (2*k+1) by ring] at d
  rw [show 2*sin (2*(k:ℝ)+3)*sin 1=(2*sin 1)*sin (2*k+3) by ring] at e
  constructor
  · rintro ⟨hk,ha,hb⟩
    exact ⟨hk,(mul_pos_iff_of_pos_left h).mp (by linarith),
      by
        by_contra! hz
        linarith [mul_nonneg h.le hz]⟩
  · rintro ⟨hk,ha,hb⟩
    exact ⟨hk,by linarith [mul_pos h ha],by linarith [mul_neg_of_pos_of_neg h hb]⟩

lemma crossing (x : ℝ) (hx : 0 ≤ x) :
    (0 < sin x ∧ sin (x+2) < 0) ↔ ∃ j : ℕ, x < (2*(j:ℝ)+1)*π ∧ (2*(j:ℝ)+1)*π < x+2 := by
  constructor
  · rintro ⟨h1,h2⟩
    let j := ⌊x/(2*π)⌋₊
    have hp : 0 < 2*π := by positivity
    have lo : (j:ℝ)*(2*π) ≤ x := (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg hx hp.le))
    have hi : x < ((j:ℝ)+1)*(2*π) := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
    have s := sin_sub_nat_mul_two_pi x j
    have t := sin_sub_nat_mul_two_pi (x+2) j
    refine ⟨j,?_,?_⟩
    · by_contra! hf
      have hr : 0 ≤ sin (x-(j:ℝ)*(2*π)-π) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      rw [sin_sub_pi,s] at hr
      linarith
    · by_contra! hf
      have hr : 0 ≤ sin (x+2-(j:ℝ)*(2*π)) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      linarith
  · rintro ⟨j,hl,hu⟩
    have h1 : 0 < sin (x-(j:ℝ)*(2*π)) := sin_pos_of_pos_of_lt_pi (by linarith [pi_gt_three]) (by linarith)
    have h2 : 0 < sin (x+2-(j:ℝ)*(2*π)-π) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_gt_three])
    rw [sin_sub_pi,sin_sub_nat_mul_two_pi] at h2
    rw [sin_sub_nat_mul_two_pi] at h1
    exact ⟨h1,by linarith⟩

end KimberlingCos

namespace KimberlingCos
open Real

private noncomputable def center (j : ℕ) : ℝ := ((2*(j:ℝ)+1)*π-1)/2

/-- Start with the first positive strict local minimum at index 1. -/
noncomputable def position (j : ℕ) : ℕ := ⌊center j⌋₊

private lemma center_pos (j : ℕ) : 1 ≤ center j := by
  unfold center
  nlinarith [pi_gt_three,mul_nonneg (Nat.cast_nonneg j (α:=ℝ)) pi_pos.le]

lemma interval (j : ℕ) : 2*(position j:ℝ)+1 < (2*(j:ℝ)+1)*π ∧
    (2*(j:ℝ)+1)*π < 2*(position j:ℝ)+3 := by
  have h0 : 0 ≤ center j := by linarith [center_pos j]
  have lo : (position j:ℝ) ≤ center j := Nat.floor_le h0
  have hi : center j < (position j:ℝ)+1 := Nat.lt_floor_add_one _
  have irr := (irrational_pi.natCast_mul (m:=2*j+1) (by omega)).ne_nat (2*position j+1)
  push_cast at irr
  unfold center at lo hi
  exact ⟨lt_of_le_of_ne (by linarith) (Ne.symm irr),by linarith⟩

lemma position_mono : StrictMono position := by
  apply strictMono_nat_of_lt_succ
  intro j
  have h := (interval j).1
  have g := (interval (j+1)).2
  push_cast at g
  exact_mod_cast (show (position j:ℝ) < position (j+1) by linarith [pi_gt_three])

lemma valley_range : Set.ofPred valley = Set.range position := by
  ext k
  change valley k ↔ ∃ j, position j = k
  rw [signs,show 2*(k:ℝ)+3=(2*k+1)+2 by ring,crossing _ (by positivity)]
  constructor
  · rintro ⟨_,j,lo,hi⟩
    refine ⟨j, (Nat.floor_eq_iff (show 0 ≤ center j by linarith [center_pos j])).mpr ?_⟩
    unfold center
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨j,rfl⟩
    refine ⟨(Nat.le_floor (by simpa using center_pos j)),j,(interval j).1,?_⟩
    linarith [(interval j).2]

lemma nth_position : Nat.nth valley = position := by
  have hinf : (Set.ofPred valley).Infinite := valley_range ▸ Set.infinite_range_of_injective position_mono.injective
  exact ((Nat.nth_strictMono hinf).range_inj position_mono).mp ((Nat.range_nth_of_infinite hinf).trans valley_range)

/-- The one-based A327139 sequence, defined directly by its cosine inequalities. -/
noncomputable def term (n : ℕ) := Nat.nth valley (n-1)

/-- Kimberling's floor formula and discrepancy at each positive index. -/
theorem intended (n : ℕ) (hn : 1 ≤ n) :
    term n = ⌊(n:ℝ)*π-(π+1)/2⌋₊ ∧
    (π+1)/2 < (n:ℝ)*π-term n ∧ (n:ℝ)*π-term n < (π+3)/2 ∧
    (207:ℝ)/100 < (n:ℝ)*π-term n ∧ (n:ℝ)*π-term n < (308:ℝ)/100 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have h := interval j
  simp only [term,Nat.succ_sub_one,nth_position,Nat.cast_succ]
  refine ⟨?_,by linarith [h.1,h.2],by linarith [h.1,h.2],by linarith [h.1,h.2,pi_gt_d2],by linarith [h.1,h.2,pi_lt_d2]⟩
  unfold position center
  congr 1
  ring

end KimberlingCos

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6ea5db71ea043eabe7283ea852d2f6b0f584c407/proofs/oeis-a327138.lean

open OMA.S_oeis_a327138 Real
-- Golfed disproof: rank 2 = 1 and rise 2 (cos 4 < cos 6, but not cos 2 < cos 4), while pi - 2 < 2.07.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a327138.main) := fun h => by
  have := pi_gt_three
  have := pi_lt_four
  have r : rise 2 := ⟨two_pos, by
    norm_num
    rw [← cos_two_pi_sub 4, ← cos_two_pi_sub 6]
    exact cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)⟩
  have s : ¬ rise 1 := fun ⟨_, h⟩ => by
    norm_num at h
    rw [← cos_two_pi_sub 4] at h
    linarith [cos_le_cos_of_nonneg_of_le_pi (x := 2) (y := 2 * π - 4) (by norm_num) (by linarith) (by linarith)]
  have := h 1 2 le_rfl r (by
    rw [rank, show Finset.range (2 + 1) = {0, 1, 2} by decide]
    simp [Finset.filter_insert, Finset.filter_singleton, r, s, show ¬ rise 0 from fun h => h.1.false])
  norm_num at this
  linarith [this.1]
