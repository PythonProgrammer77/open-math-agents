import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R2_H2_R2_H2_R1
import Mathlib

/-! Along the factorial-square progression every factor n-i has the same
p-adic valuation as i+1. Each required prime power also produces a carry. -/

open Finset

namespace SmallPrimeCarry

private lemma val_desc {p F n m : ℕ} (hp : p.Prime) (hpF : p ∣ F)
    (hm : m ≤ n) (hf : m.factorial ∣ F) (hsq : F ^ 2 ∣ n+1) :
    (n.descFactorial m).factorization p = m.factorial.factorization p := by
  induction m with
  | zero => simp
  | succ i ih =>
    have ha : i+1 ∣ F := (Nat.dvd_factorial (by omega) (le_refl (i+1))).trans hf
    have hpa : (i+1)*p ∣ n+1 := (Nat.mul_dvd_mul ha hpF).trans (by simpa [sq] using hsq)
    obtain ⟨t, ht⟩ := hpa
    have hn : n-i = (i+1)*(p*t-1) := by
      have heq : n+1 = (i+1)*(p*t) := by simpa [Nat.mul_assoc] using ht
      rw [Nat.mul_sub, Nat.mul_one, ← heq]; omega
    have hpos : 0 < p*t := by
      by_contra! hh
      have hz : p*t=0 := by omega
      rw [Nat.mul_assoc, hz, mul_zero] at ht
      omega
    have hne : p*t-1 ≠ 0 := by intro h; rw [h,mul_zero] at hn; omega
    have hnot : ¬ p ∣ p*t-1 := by
      intro h
      have hsum : (p*t-1)+1=p*t := by omega
      have htot : p ∣ (p*t-1)+1 := by rw [hsum]; exact dvd_mul_right p t
      have hone : p ∣ 1 := (Nat.dvd_add_iff_right h).mpr htot
      exact hp.not_dvd_one hone
    have hv : (n-i).factorization p = (i+1).factorization p := by
      rw [hn, Nat.factorization_mul (by omega) hne, Finsupp.coe_add, Pi.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hnot, add_zero]
    rw [Nat.descFactorial_succ,Nat.factorial_succ,
      Nat.factorization_mul (by omega) (Nat.descFactorial_pos.mpr (by omega)).ne',
      Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _), Finsupp.coe_add, Finsupp.coe_add,
      Pi.add_apply, Pi.add_apply,hv,ih (by omega) ((Nat.factorial_dvd_factorial (by omega)).trans hf)]

theorem carry_le (p k n : ℕ) (hp : p.Prime) (hpk : p ≤ k+1) (hkn : k<n)
    (H : (k+1).factorial ^ 2 ∣ n+1) :
    (n.descFactorial (k+1)).factorization p ≤
      ((Ico 1 (2*n+1)).filter fun j => p^j ≤ 2*(n%p^j)).card := by
  let F := (k+1).factorial
  have hpF : p ∣ F := hp.dvd_factorial.mpr hpk
  have hFN : F ∣ n+1 := (dvd_pow_self F (by decide : 2 ≠ 0)).trans H
  rw [val_desc hp hpF (by omega) (dvd_refl F) H]
  have hsub : Icc 1 (F.factorization p) ⊆ (Ico 1 (2*n+1)).filter (fun j => p^j ≤ 2*(n%p^j)) := by
    intro j hj
    obtain ⟨hj,hle⟩ := mem_Icc.mp hj
    have hd : p^j ∣ n+1 := ((hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mpr hle).trans hFN
    have hpow : 2 ≤ p^j := hp.two_le.trans (le_self_pow₀ hp.one_le (by omega))
    have hrem := Nat.mod_lt n (by omega : 0 < p^j)
    have hr : n%p^j+1=p^j := by
      by_contra h
      have rhs : (n % p^j+1) % p^j = n % p^j+1 := Nat.mod_eq_of_lt (by omega)
      have hmod : (n % p^j+1) % p^j = 0 := calc
        _ = (n+1) % p^j := by rw [Nat.add_mod n 1 (p^j), Nat.mod_eq_of_lt (show 1 < p^j by omega)]
        _ = 0 := Nat.mod_eq_zero_of_dvd hd
      exact Nat.succ_ne_zero _ (rhs.symm.trans hmod)
    have hjle : j < p^j := (Nat.lt_two_pow_self (n := j)).trans_le (Nat.pow_le_pow_left hp.two_le _)
    have hpn := Nat.le_of_dvd (by omega : 0<n+1) hd
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hj,by omega⟩,by omega⟩
  simpa [Nat.card_Icc] using card_le_card hsub

end SmallPrimeCarry

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R2_H2_R2_H2_R1.H1 := SmallPrimeCarry.carry_le
