import FormalConjectures.OEIS.«206911»

/-! Bounds for successive harmonic ranks via decreasing normalized exponentials. -/

-- SPDX-License-Identifier: Apache-2.0
-- Original proof: Genbox; preceding shorter proof: joshuadc11.

open OeisA206911 Real

theorem OMA.solution : type_of% @OeisA206911.conjecture_1 := by
  intro n hn
  by_cases hsmall : n < 5
  · interval_cases n <;> norm_num [diff, a_1, a_2, a_3, a_4, a_5]
  let E (k : ℕ) := exp (harmonic k : ℝ)
  have upper {j k : ℕ} (hj : 0 < j) (h : j ≤ k) : E k / k ≤ E j / j := by
    have hk := hj.trans_le h
    simpa only [E, eulerMascheroniSeq', if_neg hj.ne', if_neg hk.ne', exp_sub,
      exp_log (Nat.cast_pos.mpr hj), exp_log (Nat.cast_pos.mpr hk)] using
      exp_le_exp.mpr (strictAnti_eulerMascheroniSeq'.antitone h)
  have base : E 5 ≤ 10 := by
    have ha := a_5
    change 5 + (⌊E 5 - 1⌋).toNat = 13 at ha
    have hf : ⌊E 5 - 1⌋ ≤ 8 := by omega
    have h := (sub_lt_iff_lt_add).mp (Int.floor_le_iff.mp hf)
    norm_num at h
    exact h.le
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hr : E n / n ≤ 2 :=
    (upper (by decide : 0 < 5) (by omega : 5 ≤ n)).trans (by linarith only [base])
  have hhi : E (n + 1) ≤ E n + 2 := by
    have h := (div_le_iff₀ (by positivity : (0 : ℝ) < ↑(n + 1))).mp (upper hn (Nat.le_succ n))
    rw [Nat.cast_add_one, mul_add, div_mul_cancel₀ _ hn'.ne', mul_one] at h
    linarith
  have lower {j k : ℕ} (h : j ≤ k) :
      E j / (j + 1) ≤ E k / (k + 1) := by
    simpa (disch := positivity) [E, eulerMascheroniSeq, exp_sub, exp_log] using
      exp_le_exp.mpr (strictMono_eulerMascheroniSeq.monotone h)
  have hlow : 1 ≤ E n / (n + 1) := by simpa [E] using lower (Nat.zero_le n)
  have hlo := (le_div_iff₀ (by positivity)).mp (lower (Nat.le_succ n))
  push_cast at hlo
  rw [mul_add, div_mul_cancel₀ _ (by positivity), mul_one] at hlo
  have fl := Int.floor_mono (show E n - 1 + 1 ≤ E (n+1) - 1 by linarith)
  have fu := Int.floor_mono (show E (n+1) - 1 ≤ E n - 1 + (2 : ℤ) by push_cast; linarith)
  rw [Int.floor_add_one] at fl
  rw [Int.floor_add_intCast] at fu
  have fn : 0 ≤ ⌊E n - 1⌋ := Int.floor_nonneg.mpr (by
    have := (le_div_iff₀ (by positivity)).mp hlow
    linarith)
  unfold diff a
  dsimp only [E] at *
  omega
