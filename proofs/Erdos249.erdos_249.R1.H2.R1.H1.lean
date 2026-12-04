import OMAReductions.R_Erdos249_erdos_249_R1_H2_R1
import Mathlib

/-! Rational normalization in the reduction by @Oceanswave.
The exact partial sums at indices four and five exclude the two outer ranges. -/
open Finset Nat

theorem OMA.solution : OMA.R_Erdos249_erdos_249_R1_H2_R1.H1 := by
  intro inside p q hq
  let P := fun M : ℕ => ∑ n ∈ range (M+1), n.totient * 2^(M-n)
  change ∃ M, p*2^M ≤ q*P M ∨ q*P M+q*(M+2)<p*2^M
  by_cases small : p ≤ q
  · refine ⟨4, Or.inl ?_⟩
    have value : P 4 = 18 := by decide
    rw [value]
    omega
  by_cases large : 3*q ≤ 2*p
  · refine ⟨5, Or.inr ?_⟩
    have value : P 5 = 40 := by decide
    rw [value]
    omega
  let g := p.gcd q
  let a := p/g
  let b := q/g
  have gpos : 0 < g := Nat.gcd_pos_of_pos_right _ hq
  have pa : a*g = p := Nat.div_mul_cancel (Nat.gcd_dvd_left p q)
  have qb : b*g = q := Nat.div_mul_cancel (Nat.gcd_dvd_right p q)
  have ba : b < a := Nat.lt_of_mul_lt_mul_right (qb.trans_lt ((lt_of_not_ge small).trans_eq pa.symm))
  have middle : 2*a < 3*b := by
    have scaled : (2*a)*g < (3*b)*g := by
      rw [Nat.mul_assoc, Nat.mul_assoc, pa, qb]
      omega
    exact Nat.lt_of_mul_lt_mul_right scaled
  have b3 : 3 ≤ b := by omega
  have cop : a.Coprime b := Nat.coprime_div_gcd_div_gcd gpos
  obtain ⟨M,hM⟩ := inside a b b3 cop ba middle
  refine ⟨M,?_⟩
  change a*2^M ≤ b*P M ∨ b*P M+b*(M+2)<a*2^M at hM
  rw [←pa, ←qb]
  rcases hM with h | h
  · exact Or.inl (by simpa [Nat.mul_right_comm] using Nat.mul_le_mul_right g h)
  · exact Or.inr (by simpa [Nat.add_mul, Nat.mul_right_comm] using Nat.mul_lt_mul_of_pos_right h gpos)
