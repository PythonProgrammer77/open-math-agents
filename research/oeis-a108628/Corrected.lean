import OMAStatements.S_oeis_a108628

/-! The four half-index congruences proposed by Peter Bala on OEIS A108628.
Theorem A108628Half.intended below uses the registered crystal-ball count with offset zero.
The classical cubic Dixon identity is from Meta ATLAS, commit 0593a9fa66db90962fc0bd182e294bbd88eaed47.
It was adapted for Lean 4.33.1 by changing imports and the names of two conditional rewrite lemmas.
See atlas-license.txt for the complete upstream license. -/

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


namespace MetaMathlibExt

open scoped BigOperators

private noncomputable def xpoly (n k : ℚ) : ℚ :=
  (-58 - 392*n - 1042*n^2 - 1364*n^3 - 880*n^4 - 224*n^5)
  + k*(207/2 + 1113/2*n + 1107*n^2 + 966*n^3 + 312*n^4)
  + k^2*(-147/2 - 297*n - 396*n^2 - 174*n^3)
  + k^3*(24 + 66*n + 45*n^2)
  + k^4*(-3 - 9/2*n)

private noncomputable def npoly (n k : ℚ) : ℚ :=
  (n+1)^2 * ((2*n+2)*(2*n+1))^3
  + 3*(3*n+1)*(3*n+2)*((2*n+2-k)^3*((2*n+1-k)^3))

private lemma gosper_identity (n k : ℚ) :
    -((2*n+2-k)^3) * xpoly n (k+1) - k^3 * xpoly n k = npoly n k := by
  unfold xpoly npoly
  ring

private noncomputable def Fq (n k : ℕ) : ℚ :=
  (-1 : ℚ)^k * ((Nat.choose (2*n) k : ℕ) : ℚ)^3

private noncomputable def Gq (n k : ℕ) : ℚ :=
  if k = 0 ∨ 2*n+3 ≤ k then 0
  else (-1 : ℚ)^k * ((Nat.factorial (2*n) : ℕ) : ℚ)^3 * xpoly (n : ℚ) (k : ℚ)
    / ((((Nat.factorial (k-1) : ℕ) : ℚ)^3) * (((Nat.factorial (2*n+2-k) : ℕ) : ℚ)^3))


private lemma key_interior (n k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * n) :
    ((n : ℚ)+1)^2 * Fq (n+1) k + 3*(3*(n : ℚ)+1)*(3*(n : ℚ)+2) * Fq n k
      = Gq n (k+1) - Gq n k := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i+1 := ⟨k-1, by omega⟩
  have hk2' : i+1 ≤ 2*n := hk2
  have gk : ¬ (i+1 = 0 ∨ 2*n+3 ≤ i+1) := by omega
  have gk1 : ¬ (i+1+1 = 0 ∨ 2*n+3 ≤ i+1+1) := by omega
  unfold Fq Gq
  rw [if_neg gk, if_neg gk1]
  simp only [Nat.add_sub_cancel]
  have e2n : 2*n+2-(i+1+1) = 2*n+1-(i+1) := by omega
  rw [e2n]
  have hneg : (-1:ℚ)^(i+1+1) = -(-1:ℚ)^(i+1) := by rw [pow_succ]; ring
  rw [hneg]
  have hC0q : ((Nat.choose (2*n) (i+1) : ℕ):ℚ) * (Nat.factorial (i+1) : ℚ)
        * (Nat.factorial (2*n-(i+1)) : ℚ) = (Nat.factorial (2*n) : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk2'
  have hC1q : ((Nat.choose (2*(n+1)) (i+1) : ℕ):ℚ) * (Nat.factorial (i+1) : ℚ)
        * (Nat.factorial (2*(n+1)-(i+1)) : ℚ) = (Nat.factorial (2*(n+1)) : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega)
  have e2np1 : 2*(n+1) = 2*n+2 := by omega
  rw [e2np1] at hC1q
  have hB : ((Nat.factorial (i+1) : ℕ):ℚ) = (((i:ℕ):ℚ)+1) * ((Nat.factorial i : ℕ):ℚ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hA2 : ((Nat.factorial (2*n+2) : ℕ):ℚ)
      = ((2:ℚ)*n+2)*((2:ℚ)*n+1) * ((Nat.factorial (2*n) : ℕ):ℚ) := by
    have e1 : 2*n+2 = (2*n+1)+1 := by omega
    have e2 : 2*n+1 = (2*n)+1 := by omega
    rw [e1, Nat.factorial_succ, e2, Nat.factorial_succ]
    push_cast
    ring
  have hD1 : ((Nat.factorial (2*n+2-(i+1)) : ℕ):ℚ)
      = (((2*n+1-(i+1) : ℕ):ℚ)+1) * ((Nat.factorial (2*n+1-(i+1)) : ℕ):ℚ) := by
    have e1 : 2*n+2-(i+1) = (2*n+1-(i+1))+1 := by omega
    rw [e1, Nat.factorial_succ]
    push_cast
    ring
  have hF1 : ((Nat.factorial (2*n+1-(i+1)) : ℕ):ℚ)
      = (((2*n-(i+1) : ℕ):ℚ)+1) * ((Nat.factorial (2*n-(i+1)) : ℕ):ℚ) := by
    have e2 : 2*n+1-(i+1) = (2*n-(i+1))+1 := by omega
    rw [e2, Nat.factorial_succ]
    push_cast
    ring
  have hBi : ((Nat.factorial (i+1) : ℕ):ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hC0f : ((Nat.factorial (2*n-(i+1)) : ℕ):ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hC0' : ((Nat.choose (2*n) (i+1) : ℕ):ℚ)
      = ((Nat.factorial (2*n) : ℚ)) /
        (((Nat.factorial (i+1) : ℚ)) * ((Nat.factorial (2*n-(i+1)) : ℚ))) := by
    rw [eq_div_iff (mul_ne_zero hBi hC0f)]
    linear_combination hC0q
  have hD1ne : ((Nat.factorial (2*n+2-(i+1)) : ℕ):ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hC1' : ((Nat.choose (2*n+2) (i+1) : ℕ):ℚ)
      = ((Nat.factorial (2*n+2) : ℚ)) /
        (((Nat.factorial (i+1) : ℚ)) * ((Nat.factorial (2*n+2-(i+1)) : ℚ))) := by
    rw [eq_div_iff (mul_ne_zero hBi hD1ne)]
    linear_combination hC1q
  rw [e2np1, hC0', hC1', hB, hA2, hD1, hF1]
  have s2 : ((2*n-(i+1) : ℕ):ℚ) = 2*(n:ℚ)-(((i:ℕ):ℚ)+1) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have t1 : ((2*n+1-(i+1) : ℕ):ℚ) = (2*(n:ℚ)+1-(((i:ℕ):ℚ)+1)) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  simp only [s2, t1]
  have u1 : ((2*(n:ℚ)+1-(((i:ℕ):ℚ)+1))+1) = (2*(n:ℚ)+1-(i:ℚ)) := by ring
  have u2 : ((2*(n:ℚ)-(((i:ℕ):ℚ)+1))+1) = (2*(n:ℚ)-(i:ℚ)) := by ring
  simp only [u1, u2]
  push_cast
  -- Nonvanishing facts for the atoms.
  have hk2q : (i:ℚ)+1 ≤ 2*(n:ℚ) := by exact_mod_cast hk2'
  have hI1 : ((i:ℚ)+1) ≠ 0 := by positivity
  have hM : ((Nat.factorial i : ℕ):ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hC : ((Nat.factorial (2*n-(i+1)) : ℕ):ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hA : ((Nat.factorial (2*n) : ℕ):ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hJ0 : (2*(n:ℚ)-(i:ℚ)) ≠ 0 := ne_of_gt (by linarith)
  have hJ2 : (2*(n:ℚ)+1-(i:ℚ)) ≠ 0 := ne_of_gt (by linarith)
  -- Ring-normalized variants (field_simp normalizes denominators before discharging).
  have hJ0n : ((n:ℚ)*2 - (i:ℚ)) ≠ 0 := ne_of_gt (by linarith)
  have hJ2n : (1 + (n:ℚ)*2 - (i:ℚ)) ≠ 0 := ne_of_gt (by linarith)
  have hU : (-1:ℚ)^(i+1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hkf : ((i:ℚ)+1) * ((Nat.factorial i : ℕ):ℚ) ≠ 0 := mul_ne_zero hI1 hM
  have hd : (2*(n:ℚ)-(i:ℚ)) * ((Nat.factorial (2*n-(i+1)) : ℕ):ℚ) ≠ 0 :=
    mul_ne_zero hJ0 hC
  have he1 : (2*(n:ℚ)+1-(i:ℚ)) * ((2*(n:ℚ)-(i:ℚ)) * ((Nat.factorial (2*n-(i+1)) : ℕ):ℚ)) ≠ 0 :=
    mul_ne_zero hJ2 hd
  have hda : ((i:ℚ)+1) * ((Nat.factorial i : ℕ):ℚ) *
      ((2*(n:ℚ)+1-(i:ℚ)) * ((2*(n:ℚ)-(i:ℚ)) * ((Nat.factorial (2*n-(i+1)) : ℕ):ℚ))) ≠ 0 :=
    mul_ne_zero hkf he1
  have hdb : ((i:ℚ)+1) * ((Nat.factorial i : ℕ):ℚ) * ((Nat.factorial (2*n-(i+1)) : ℕ):ℚ) ≠ 0 :=
    mul_ne_zero hkf hC
  have hdc : (((i:ℚ)+1) * ((Nat.factorial i : ℕ):ℚ))^3 *
      ((2*(n:ℚ)-(i:ℚ)) * ((Nat.factorial (2*n-(i+1)) : ℕ):ℚ))^3 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 hkf) (pow_ne_zero 3 hd)
  have hdd : ((Nat.factorial i : ℕ):ℚ)^3 *
      ((2*(n:ℚ)+1-(i:ℚ)) * ((2*(n:ℚ)-(i:ℚ)) * ((Nat.factorial (2*n-(i+1)) : ℕ):ℚ)))^3 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 hM) (pow_ne_zero 3 he1)
  have hDEN0 : (((i:ℚ)+1) * ((Nat.factorial i : ℕ):ℚ))^3 *
      ((2*(n:ℚ)+1-(i:ℚ)) * ((2*(n:ℚ)-(i:ℚ)) * ((Nat.factorial (2*n-(i+1)) : ℕ):ℚ)))^3 *
      (((Nat.factorial (2*n-(i+1)) : ℕ):ℚ))^3 *
      (((2*(n:ℚ)-(i:ℚ)) * ((Nat.factorial (2*n-(i+1)) : ℕ):ℚ)))^3 *
      (((Nat.factorial i : ℕ):ℚ))^3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hkf)
      (pow_ne_zero 3 he1)) (pow_ne_zero 3 hC)) (pow_ne_zero 3 hd)) (pow_ne_zero 3 hM)
  -- Bridge: (LHS - RHS) * DEN0 = U * A^3 * P.
  -- Clear rewrite-equalities so `field_simp` cannot loop on them.
  clear hC0q hC1q hB hA2 hD1 hF1 hC0' hC1' s2 t1 u1 u2 e2n hneg e2np1 gk gk1 hk1 hk2 hk2'
  -- Four small bridges: each cleared separately so `field_simp` stays small.
  have hbr1 : (((n:ℚ)+1)^2 *
        ((-1:ℚ)^(i+1) *
          (((2*(n:ℚ)+2)*(2*(n:ℚ)+1) * ((Nat.factorial (2*n) : ℕ):ℚ) /
            (((i:ℚ)+1) * ((Nat.factorial i : ℕ):ℚ) *
              ((2*(n:ℚ)+1-(i:ℚ)) * ((2*(n:ℚ)-(i:ℚ)) *
                ((Nat.factorial (2*n-(i+1)) : ℕ):ℚ))))))^3))
      * ((((i:ℚ)+1) * ((Nat.factorial i : ℕ):ℚ))^3 *
        (((2*(n:ℚ)+1-(i:ℚ)) * ((2*(n:ℚ)-(i:ℚ)) *
          ((Nat.factorial (2*n-(i+1)) : ℕ):ℚ))))^3 *
        (((Nat.factorial (2*n-(i+1)) : ℕ):ℚ))^3 *
        ((((2*(n:ℚ)-(i:ℚ)) * ((Nat.factorial (2*n-(i+1)) : ℕ):ℚ))))^3 *
        ((((Nat.factorial i : ℕ):ℚ)))^3)
      = (-1:ℚ)^(i+1) * (((Nat.factorial (2*n) : ℕ):ℚ))^3 *
        (((n:ℚ)+1)^2 * ((2*(n:ℚ)+2)*(2*(n:ℚ)+1))^3 *
          (((Nat.factorial (2*n-(i+1)) : ℕ):ℚ))^3 *
          (((2*(n:ℚ)-(i:ℚ)) * ((Nat.factorial (2*n-(i+1)) : ℕ):ℚ)))^3 *
          (((Nat.factorial i : ℕ):ℚ))^3) := by
    field_simp
    linear_combination mul_inv_cancel₀ hJ2n
  have hbr2 : (3*(3*(n:ℚ)+1)*(3*(n:ℚ)+2) *
        ((-1:ℚ)^(i+1) * (((Nat.factorial (2*n) : ℕ):ℚ) /
          (((i:ℚ)+1) * ((Nat.factorial i : ℕ):ℚ) *
            ((Nat.factorial (2*n-(i+1)) : ℕ):ℚ)))^3))
      * ((((i:ℚ)+1) * ((Nat.factorial i : ℕ):ℚ))^3 *
        (((2*(n:ℚ)+1-(i:ℚ)) * ((2*(n:ℚ)-(i:ℚ)) *
          ((Nat.factorial (2*n-(i+1)) : ℕ):ℚ))))^3 *
        (((Nat.factorial (2*n-(i+1)) : ℕ):ℚ))^3 *
        ((((2*(n:ℚ)-(i:ℚ)) * ((Nat.factorial (2*n-(i+1)) : ℕ):ℚ))))^3 *
        ((((Nat.factorial i : ℕ):ℚ)))^3)
      = (-1:ℚ)^(i+1) * (((Nat.factorial (2*n) : ℕ):ℚ))^3 *
        ((3*(3*(n:ℚ)+1)*(3*(n:ℚ)+2)) *
          (((2*(n:ℚ)+1-(i:ℚ)) * ((2*(n:ℚ)-(i:ℚ)) * ((Nat.factorial (2*n-(i+1)) : ℕ):ℚ))))^3 *
          (((2*(n:ℚ)-(i:ℚ)) * ((Nat.factorial (2*n-(i+1)) : ℕ):ℚ)))^3 *
          (((Nat.factorial i : ℕ):ℚ))^3) := by
    field_simp
  have hbr3 : (((-1:ℚ)^(i+1) * ((Nat.factorial (2*n) : ℕ):ℚ)^3 *
          xpoly (n:ℚ) ((i:ℚ)+1+1) /
          ((((i:ℚ)+1) * ((Nat.factorial i : ℕ):ℚ))^3 *
            (((2*(n:ℚ)-(i:ℚ)) * ((Nat.factorial (2*n-(i+1)) : ℕ):ℚ)))^3)))
      * ((((i:ℚ)+1) * ((Nat.factorial i : ℕ):ℚ))^3 *
        (((2*(n:ℚ)+1-(i:ℚ)) * ((2*(n:ℚ)-(i:ℚ)) *
          ((Nat.factorial (2*n-(i+1)) : ℕ):ℚ))))^3 *
        (((Nat.factorial (2*n-(i+1)) : ℕ):ℚ))^3 *
        ((((2*(n:ℚ)-(i:ℚ)) * ((Nat.factorial (2*n-(i+1)) : ℕ):ℚ))))^3 *
        ((((Nat.factorial i : ℕ):ℚ)))^3)
      = (-1:ℚ)^(i+1) * (((Nat.factorial (2*n) : ℕ):ℚ))^3 *
        (xpoly (n:ℚ) ((i:ℚ)+1+1) *
          (((2*(n:ℚ)+1-(i:ℚ)) * ((2*(n:ℚ)-(i:ℚ)) * ((Nat.factorial (2*n-(i+1)) : ℕ):ℚ))))^3 *
          (((Nat.factorial (2*n-(i+1)) : ℕ):ℚ))^3 *
          (((Nat.factorial i : ℕ):ℚ))^3) := by
    field_simp
  have hbr4 : (((-1:ℚ)^(i+1) * ((Nat.factorial (2*n) : ℕ):ℚ)^3 *
          xpoly (n:ℚ) ((i:ℚ)+1) /
          ((((Nat.factorial i : ℕ):ℚ))^3 *
            (((2*(n:ℚ)+1-(i:ℚ)) * ((2*(n:ℚ)-(i:ℚ)) *
              ((Nat.factorial (2*n-(i+1)) : ℕ):ℚ))))^3)))
      * ((((i:ℚ)+1) * ((Nat.factorial i : ℕ):ℚ))^3 *
        (((2*(n:ℚ)+1-(i:ℚ)) * ((2*(n:ℚ)-(i:ℚ)) *
          ((Nat.factorial (2*n-(i+1)) : ℕ):ℚ))))^3 *
        (((Nat.factorial (2*n-(i+1)) : ℕ):ℚ))^3 *
        ((((2*(n:ℚ)-(i:ℚ)) * ((Nat.factorial (2*n-(i+1)) : ℕ):ℚ))))^3 *
        ((((Nat.factorial i : ℕ):ℚ)))^3)
      = (-1:ℚ)^(i+1) * (((Nat.factorial (2*n) : ℕ):ℚ))^3 *
        (xpoly (n:ℚ) ((i:ℚ)+1) *
          ((((i:ℚ)+1) * ((Nat.factorial i : ℕ):ℚ)))^3 *
          (((Nat.factorial (2*n-(i+1)) : ℕ):ℚ))^3 *
          (((2*(n:ℚ)-(i:ℚ)) * ((Nat.factorial (2*n-(i+1)) : ℕ):ℚ)))^3) := by
    field_simp
  -- Cleared numerator identity, a multiple of the Gosper identity.
  have hP : ((n:ℚ)+1)^2 * ((2*(n:ℚ)+2)*(2*(n:ℚ)+1))^3 *
        (((Nat.factorial (2*n-(i+1)) : ℕ):ℚ))^3 *
        (((2*(n:ℚ)-(i:ℚ)) * ((Nat.factorial (2*n-(i+1)) : ℕ):ℚ)))^3 *
        (((Nat.factorial i : ℕ):ℚ))^3
      + (3*(3*(n:ℚ)+1)*(3*(n:ℚ)+2)) *
        (((2*(n:ℚ)+1-(i:ℚ)) * ((2*(n:ℚ)-(i:ℚ)) * ((Nat.factorial (2*n-(i+1)) : ℕ):ℚ))))^3 *
        (((2*(n:ℚ)-(i:ℚ)) * ((Nat.factorial (2*n-(i+1)) : ℕ):ℚ)))^3 *
        (((Nat.factorial i : ℕ):ℚ))^3
      + xpoly (n:ℚ) ((i:ℚ)+1+1) *
        (((2*(n:ℚ)+1-(i:ℚ)) * ((2*(n:ℚ)-(i:ℚ)) * ((Nat.factorial (2*n-(i+1)) : ℕ):ℚ))))^3 *
        (((Nat.factorial (2*n-(i+1)) : ℕ):ℚ))^3 *
        (((Nat.factorial i : ℕ):ℚ))^3
      + xpoly (n:ℚ) ((i:ℚ)+1) *
        ((((i:ℚ)+1) * ((Nat.factorial i : ℕ):ℚ)))^3 *
        (((Nat.factorial (2*n-(i+1)) : ℕ):ℚ))^3 *
        (((2*(n:ℚ)-(i:ℚ)) * ((Nat.factorial (2*n-(i+1)) : ℕ):ℚ)))^3 = 0 := by
    have g := gosper_identity (n:ℚ) ((i:ℚ)+1)
    unfold npoly at g
    linear_combination (-((((Nat.factorial i : ℕ):ℚ))^3 *
      (2*(n:ℚ)+1-((i:ℚ)+1))^3 * (((Nat.factorial (2*n-(i+1)) : ℕ):ℚ))^6)) * g
  have hfin : (((n:ℚ)+1)^2 *
        ((-1:ℚ)^(i+1) *
          (((2*(n:ℚ)+2)*(2*(n:ℚ)+1) * ((Nat.factorial (2*n) : ℕ):ℚ) /
            (((i:ℚ)+1) * ((Nat.factorial i : ℕ):ℚ) *
              ((2*(n:ℚ)+1-(i:ℚ)) * ((2*(n:ℚ)-(i:ℚ)) *
                ((Nat.factorial (2*n-(i+1)) : ℕ):ℚ))))))^3) +
      3*(3*(n:ℚ)+1)*(3*(n:ℚ)+2) *
        ((-1:ℚ)^(i+1) * (((Nat.factorial (2*n) : ℕ):ℚ) /
          (((i:ℚ)+1) * ((Nat.factorial i : ℕ):ℚ) *
            ((Nat.factorial (2*n-(i+1)) : ℕ):ℚ)))^3)
      - (-(-1:ℚ)^(i+1) * ((Nat.factorial (2*n) : ℕ):ℚ)^3 *
          xpoly (n:ℚ) ((i:ℚ)+1+1) /
          ((((i:ℚ)+1) * ((Nat.factorial i : ℕ):ℚ))^3 *
            (((2*(n:ℚ)-(i:ℚ)) * ((Nat.factorial (2*n-(i+1)) : ℕ):ℚ)))^3) -
        (-1:ℚ)^(i+1) * ((Nat.factorial (2*n) : ℕ):ℚ)^3 *
          xpoly (n:ℚ) ((i:ℚ)+1) /
          ((((Nat.factorial i : ℕ):ℚ))^3 *
            (((2*(n:ℚ)+1-(i:ℚ)) * ((2*(n:ℚ)-(i:ℚ)) *
              ((Nat.factorial (2*n-(i+1)) : ℕ):ℚ))))^3)))
      * ((((i:ℚ)+1) * ((Nat.factorial i : ℕ):ℚ))^3 *
        (((2*(n:ℚ)+1-(i:ℚ)) * ((2*(n:ℚ)-(i:ℚ)) *
          ((Nat.factorial (2*n-(i+1)) : ℕ):ℚ))))^3 *
        (((Nat.factorial (2*n-(i+1)) : ℕ):ℚ))^3 *
        ((((2*(n:ℚ)-(i:ℚ)) * ((Nat.factorial (2*n-(i+1)) : ℕ):ℚ))))^3 *
        ((((Nat.factorial i : ℕ):ℚ)))^3) = 0 := calc
    (((n:ℚ)+1)^2 *
        ((-1:ℚ)^(i+1) *
          (((2*(n:ℚ)+2)*(2*(n:ℚ)+1) * ((Nat.factorial (2*n) : ℕ):ℚ) /
            (((i:ℚ)+1) * ((Nat.factorial i : ℕ):ℚ) *
              ((2*(n:ℚ)+1-(i:ℚ)) * ((2*(n:ℚ)-(i:ℚ)) *
                ((Nat.factorial (2*n-(i+1)) : ℕ):ℚ))))))^3) +
      3*(3*(n:ℚ)+1)*(3*(n:ℚ)+2) *
        ((-1:ℚ)^(i+1) * (((Nat.factorial (2*n) : ℕ):ℚ) /
          (((i:ℚ)+1) * ((Nat.factorial i : ℕ):ℚ) *
            ((Nat.factorial (2*n-(i+1)) : ℕ):ℚ)))^3)
      - (-(-1:ℚ)^(i+1) * ((Nat.factorial (2*n) : ℕ):ℚ)^3 *
          xpoly (n:ℚ) ((i:ℚ)+1+1) /
          ((((i:ℚ)+1) * ((Nat.factorial i : ℕ):ℚ))^3 *
            (((2*(n:ℚ)-(i:ℚ)) * ((Nat.factorial (2*n-(i+1)) : ℕ):ℚ)))^3) -
        (-1:ℚ)^(i+1) * ((Nat.factorial (2*n) : ℕ):ℚ)^3 *
          xpoly (n:ℚ) ((i:ℚ)+1) /
          ((((Nat.factorial i : ℕ):ℚ))^3 *
            (((2*(n:ℚ)+1-(i:ℚ)) * ((2*(n:ℚ)-(i:ℚ)) *
              ((Nat.factorial (2*n-(i+1)) : ℕ):ℚ))))^3)))
      * ((((i:ℚ)+1) * ((Nat.factorial i : ℕ):ℚ))^3 *
        (((2*(n:ℚ)+1-(i:ℚ)) * ((2*(n:ℚ)-(i:ℚ)) *
          ((Nat.factorial (2*n-(i+1)) : ℕ):ℚ))))^3 *
        (((Nat.factorial (2*n-(i+1)) : ℕ):ℚ))^3 *
        ((((2*(n:ℚ)-(i:ℚ)) * ((Nat.factorial (2*n-(i+1)) : ℕ):ℚ))))^3 *
        ((((Nat.factorial i : ℕ):ℚ)))^3)
        = (-1:ℚ)^(i+1) * (((Nat.factorial (2*n) : ℕ):ℚ))^3 *
        (((n:ℚ)+1)^2 * ((2*(n:ℚ)+2)*(2*(n:ℚ)+1))^3 *
          (((Nat.factorial (2*n-(i+1)) : ℕ):ℚ))^3 *
          (((2*(n:ℚ)-(i:ℚ)) * ((Nat.factorial (2*n-(i+1)) : ℕ):ℚ)))^3 *
          (((Nat.factorial i : ℕ):ℚ))^3
        + (3*(3*(n:ℚ)+1)*(3*(n:ℚ)+2)) *
          (((2*(n:ℚ)+1-(i:ℚ)) * ((2*(n:ℚ)-(i:ℚ)) * ((Nat.factorial (2*n-(i+1)) : ℕ):ℚ))))^3 *
          (((2*(n:ℚ)-(i:ℚ)) * ((Nat.factorial (2*n-(i+1)) : ℕ):ℚ)))^3 *
          (((Nat.factorial i : ℕ):ℚ))^3
        + xpoly (n:ℚ) ((i:ℚ)+1+1) *
          (((2*(n:ℚ)+1-(i:ℚ)) * ((2*(n:ℚ)-(i:ℚ)) * ((Nat.factorial (2*n-(i+1)) : ℕ):ℚ))))^3 *
          (((Nat.factorial (2*n-(i+1)) : ℕ):ℚ))^3 *
          (((Nat.factorial i : ℕ):ℚ))^3
        + xpoly (n:ℚ) ((i:ℚ)+1) *
          ((((i:ℚ)+1) * ((Nat.factorial i : ℕ):ℚ)))^3 *
          (((Nat.factorial (2*n-(i+1)) : ℕ):ℚ))^3 *
          (((2*(n:ℚ)-(i:ℚ)) * ((Nat.factorial (2*n-(i+1)) : ℕ):ℚ)))^3) := by
      linear_combination hbr1 + hbr2 + hbr3 + hbr4
    _ = 0 := by rw [hP, mul_zero]
  have h2 := (mul_eq_zero.mp hfin).resolve_right hDEN0
  exact sub_eq_zero.mp h2

private lemma key_k0 (n : ℕ) :
    ((n : ℚ)+1)^2 * Fq (n+1) 0 + 3*(3*(n : ℚ)+1)*(3*(n : ℚ)+2) * Fq n 0
      = Gq n 1 - Gq n 0 := by
  have g0 : Gq n 0 = 0 := by simp [Gq]
  rw [g0, sub_zero]
  have hF1 : Fq (n+1) 0 = 1 := by unfold Fq; simp
  have hF0 : Fq n 0 = 1 := by unfold Fq; simp
  rw [hF1, hF0, mul_one, mul_one]
  have h1 : ¬ ((1:ℕ) = 0 ∨ 2*n+3 ≤ 1) := by omega
  unfold Gq
  rw [if_neg h1]
  have e1 : (1:ℕ)-1 = 0 := by omega
  have e2 : 2*n+2-(1:ℕ) = 2*n+1 := by omega
  rw [e1, e2]
  simp only [Nat.factorial_zero, Nat.cast_one, one_pow, pow_one]
  have h21 : ((Nat.factorial (2*n+1) : ℕ):ℚ) = ((2:ℚ)*n+1) * ((Nat.factorial (2*n) : ℕ):ℚ) := by
    have e : 2*n+1 = (2*n)+1 := by omega
    rw [e, Nat.factorial_succ]
    push_cast
    ring
  rw [h21]
  have hpos1 : ((2:ℚ)*n+1) ≠ 0 := by positivity
  have hfact : ((Nat.factorial (2*n) : ℕ):ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hD : ((2:ℚ)*n+2)^3 ≠ 0 := by
    apply pow_ne_zero 3
    positivity
  field_simp
  have gosp := gosper_identity (n:ℚ) 0
  unfold npoly at gosp
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
    sub_zero, zero_add] at gosp
  have hmul : (-(((2:ℚ)*n+2)^3)) *
      ((((n:ℚ)+1)^2 + 3*(3*(n:ℚ)+1)*(3*(n:ℚ)+2)) * ((n:ℚ)*2+1)^3 +
        xpoly (n:ℚ) 1) = 0 := by
    linear_combination gosp
  have h2 := (mul_eq_zero.mp hmul).resolve_left (by simpa using hD)
  linear_combination h2

private lemma key_upper1 (n : ℕ) :
    ((n : ℚ)+1)^2 * Fq (n+1) (2*n+1) + 3*(3*(n : ℚ)+1)*(3*(n : ℚ)+2) * Fq n (2*n+1)
      = Gq n (2*n+2) - Gq n (2*n+1) := by
  have hF0 : Fq n (2*n+1) = 0 := by
    unfold Fq
    have h : Nat.choose (2*n) (2*n+1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [h]
    simp
  have hC : Nat.choose (2*(n+1)) (2*n+1) = 2*n+2 := by
    have e : 2*(n+1) = (2*n+1)+1 := by omega
    rw [e, Nat.choose_succ_self_right]
  have hodd : Odd (2*n+1) := ⟨n, rfl⟩
  have hev : Even (2*n+2) := ⟨n+1, by ring⟩
  have hF1 : Fq (n+1) (2*n+1) = -((2*(n:ℚ)+2)^3) := by
    unfold Fq
    rw [hC, hodd.neg_one_pow]
    push_cast
    ring
  rw [hF1, hF0, mul_zero, add_zero]
  have g2 : ¬ (2*n+2 = 0 ∨ 2*n+3 ≤ 2*n+2) := by omega
  have g1 : ¬ (2*n+1 = 0 ∨ 2*n+3 ≤ 2*n+1) := by omega
  unfold Gq
  rw [if_neg g2, if_neg g1]
  have e1 : (2*n+2-1 : ℕ) = 2*n+1 := by omega
  have e2 : (2*n+2-(2*n+2) : ℕ) = 0 := by omega
  have e3 : (2*n+1-1 : ℕ) = 2*n := by omega
  have e4 : (2*n+2-(2*n+1) : ℕ) = 1 := by omega
  rw [e1, e2, e3, e4]
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, one_pow, mul_one]
  rw [hev.neg_one_pow, hodd.neg_one_pow]
  have h21 : ((Nat.factorial (2*n+1) : ℕ):ℚ) = ((2:ℚ)*n+1) * ((Nat.factorial (2*n) : ℕ):ℚ) := by
    have e : 2*n+1 = (2*n)+1 := by omega
    rw [e, Nat.factorial_succ]
    push_cast
    ring
  rw [h21]
  have ecast : ((2*n+2 : ℕ):ℚ) = ((2*n+1 : ℕ):ℚ)+1 := by push_cast; ring
  rw [ecast]
  have c1 : ((2*n+1 : ℕ):ℚ) = 2*(n:ℚ)+1 := by push_cast; ring
  rw [c1]
  have hpos1 : ((2:ℚ)*n+1) ≠ 0 := by positivity
  have hfact : ((Nat.factorial (2*n) : ℕ):ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp
  have gosp := gosper_identity (n:ℚ) ((n:ℚ)*2+1)
  unfold npoly at gosp
  linear_combination gosp

private lemma key_upper2 (n : ℕ) :
    ((n : ℚ)+1)^2 * Fq (n+1) (2*n+2) + 3*(3*(n : ℚ)+1)*(3*(n : ℚ)+2) * Fq n (2*n+2)
      = Gq n (2*n+3) - Gq n (2*n+2) := by
  have hev : Even (2*n+2) := ⟨n+1, by ring⟩
  have hF1 : Fq (n+1) (2*n+2) = 1 := by
    unfold Fq
    have e : 2*(n+1) = 2*n+2 := by omega
    rw [e, Nat.choose_self, hev.neg_one_pow]
    simp
  have hF0 : Fq n (2*n+2) = 0 := by
    unfold Fq
    have h : Nat.choose (2*n) (2*n+2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [h]
    simp
  have g3 : Gq n (2*n+3) = 0 := by simp [Gq]
  rw [hF1, hF0, g3, mul_one, mul_zero, add_zero, zero_sub]
  have gk : ¬ (2*n+2 = 0 ∨ 2*n+3 ≤ 2*n+2) := by omega
  unfold Gq
  rw [if_neg gk]
  have e1 : (2*n+2-1 : ℕ) = 2*n+1 := by omega
  have e2 : (2*n+2-(2*n+2) : ℕ) = 0 := by omega
  rw [e1, e2]
  simp only [Nat.factorial_zero, Nat.cast_one, one_pow, mul_one]
  rw [hev.neg_one_pow]
  have h21 : ((Nat.factorial (2*n+1) : ℕ):ℚ) = ((2:ℚ)*n+1) * ((Nat.factorial (2*n) : ℕ):ℚ) := by
    have e : 2*n+1 = (2*n)+1 := by omega
    rw [e, Nat.factorial_succ]
    push_cast
    ring
  rw [h21]
  have ecast : ((2*n+2 : ℕ):ℚ) = ((2*n+1 : ℕ):ℚ)+1 := by push_cast; ring
  rw [ecast]
  have c1 : ((2*n+1 : ℕ):ℚ) = (n:ℚ)*2+1 := by push_cast; ring
  rw [c1]
  have hpos1 : ((2:ℚ)*n+1) ≠ 0 := by positivity
  have hfact : ((Nat.factorial (2*n) : ℕ):ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hD : ((n:ℚ)*2+2)^3 ≠ 0 := by
    apply pow_ne_zero 3
    positivity
  field_simp
  have gosp := gosper_identity (n:ℚ) ((n:ℚ)*2+1+1)
  unfold npoly at gosp
  have hmul : (-(((n:ℚ)*2+2)^3)) *
      (((n:ℚ)+1)^2 * (((n:ℚ)*2+1)^3) + xpoly (n:ℚ) ((n:ℚ)*2+1+1)) = 0 := by
    linear_combination gosp
  have h2 := (mul_eq_zero.mp hmul).resolve_left (by simpa using hD)
  linear_combination h2

private lemma key_tail (n k : ℕ) (hk : 2 * n + 3 ≤ k) :
    ((n : ℚ)+1)^2 * Fq (n+1) k + 3*(3*(n : ℚ)+1)*(3*(n : ℚ)+2) * Fq n k
      = Gq n (k+1) - Gq n k := by
  have hFk1 : Fq (n+1) k = 0 := by
    unfold Fq
    have h : Nat.choose (2*(n+1)) k = 0 := by
      apply Nat.choose_eq_zero_of_lt
      omega
    rw [h]
    simp
  have hFk : Fq n k = 0 := by
    unfold Fq
    have h : Nat.choose (2*n) k = 0 := by
      apply Nat.choose_eq_zero_of_lt
      omega
    rw [h]
    simp
  have gk : (k = 0 ∨ 2*n+3 ≤ k) := Or.inr hk
  have gk1 : (k+1 = 0 ∨ 2*n+3 ≤ k+1) := Or.inr (by omega)
  have e1 : Gq n k = 0 := by simp [Gq, gk]
  have e2 : Gq n (k+1) = 0 := by
    unfold Gq
    rw [if_pos gk1]
  rw [hFk1, hFk, e1, e2]
  ring

private noncomputable def Sq (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (2*n+1), Fq n k

private noncomputable def Dq (n : ℕ) : ℚ :=
  (-1 : ℚ)^n * (Nat.factorial (3*n) : ℚ) / ((Nat.factorial n : ℚ)^3)

private lemma key_identity (n k : ℕ) :
    ((n : ℚ)+1)^2 * Fq (n+1) k + 3*(3*(n : ℚ)+1)*(3*(n : ℚ)+2) * Fq n k
      = Gq n (k+1) - Gq n k := by
  by_cases hk0 : k = 0
  · subst hk0
    exact key_k0 n
  · by_cases hk2 : k ≤ 2*n
    · by_cases hk1 : 1 ≤ k
      · exact key_interior n k hk1 hk2
      · omega
    · by_cases hk3 : k ≤ 2*n+2
      · by_cases hk4 : k ≤ 2*n+1
        · have hkk : k = 2*n+1 := by omega
          rw [hkk]
          exact key_upper1 n
        · have hkk : k = 2*n+2 := by omega
          rw [hkk]
          exact key_upper2 n
      · exact key_tail n k (by omega)

private lemma Fq_eq_zero_of_lt (n k : ℕ) (h : 2 * n < k) : Fq n k = 0 := by
  unfold Fq
  have hh : Nat.choose (2*n) k = 0 := Nat.choose_eq_zero_of_lt h
  rw [hh]
  simp

private lemma Sq_recurrence (n : ℕ) :
    ((n : ℚ)+1)^2 * Sq (n+1) + 3*(3*(n : ℚ)+1)*(3*(n : ℚ)+2) * Sq n = 0 := by
  have h2 : 2*(n+1)+1 = 2*n+3 := by omega
  unfold Sq
  rw [h2]
  have hF1 : Fq n (2*n+1) = 0 := Fq_eq_zero_of_lt n _ (by omega)
  have hF2 : Fq n (2*n+2) = 0 := Fq_eq_zero_of_lt n _ (by omega)
  have hsum : ∑ k ∈ Finset.range (2*n+3), Fq n k = ∑ k ∈ Finset.range (2*n+1), Fq n k := by
    have e1 : 2*n+3 = (2*n+2)+1 := by omega
    have e2 : 2*n+2 = (2*n+1)+1 := by omega
    rw [e1, Finset.sum_range_succ, e2, Finset.sum_range_succ, hF1, hF2, add_zero, add_zero]
  have hH : (∑ k ∈ Finset.range (2*n+3),
      (((n:ℚ)+1)^2 * Fq (n+1) k + 3*(3*(n:ℚ)+1)*(3*(n:ℚ)+2) * Fq n k))
      = ((n:ℚ)+1)^2 * (∑ k ∈ Finset.range (2*n+3), Fq (n+1) k)
        + 3*(3*(n:ℚ)+1)*(3*(n:ℚ)+2) * (∑ k ∈ Finset.range (2*n+3), Fq n k) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [hsum] at hH
  have htel : (∑ k ∈ Finset.range (2*n+3),
      (((n:ℚ)+1)^2 * Fq (n+1) k + 3*(3*(n:ℚ)+1)*(3*(n:ℚ)+2) * Fq n k)) = 0 := by
    have hterm : ∀ k ∈ Finset.range (2*n+3),
        (((n:ℚ)+1)^2 * Fq (n+1) k + 3*(3*(n:ℚ)+1)*(3*(n:ℚ)+2) * Fq n k)
        = (Gq n (k+1) - Gq n k) := fun k _ => key_identity n k
    rw [Finset.sum_congr rfl hterm]
    rw [Finset.sum_range_sub]
    have g0 : Gq n 0 = 0 := by simp [Gq]
    have g3 : Gq n (2*n+3) = 0 := by simp [Gq]
    rw [g3, g0, sub_zero]
  rw [htel] at hH
  linarith

private lemma Dq_recurrence (n : ℕ) :
    ((n : ℚ)+1)^2 * Dq (n+1) + 3*(3*(n : ℚ)+1)*(3*(n : ℚ)+2) * Dq n = 0 := by
  unfold Dq
  have hfact : ∀ m : ℕ, ((Nat.factorial m : ℕ) : ℚ) ≠ 0 := fun m =>
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have h1 : ((Nat.factorial (3*(n+1)) : ℕ):ℚ) =
      ((3*(n:ℚ)+3)*(3*(n:ℚ)+2)*(3*(n:ℚ)+1)) * ((Nat.factorial (3*n) : ℕ):ℚ) := by
    have e : 3*(n+1) = (3*n+2)+1 := by omega
    have e2 : 3*n+2 = (3*n+1)+1 := by omega
    have e3 : 3*n+1 = (3*n)+1 := by omega
    rw [e, Nat.factorial_succ, e2, Nat.factorial_succ, e3, Nat.factorial_succ]
    push_cast
    ring
  have h2 : ((Nat.factorial (n+1) : ℕ):ℚ) = ((n:ℚ)+1) * ((Nat.factorial n : ℕ):ℚ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hneg : (-1:ℚ)^(n+1) = -(-1:ℚ)^n := by rw [pow_succ]; ring
  rw [h1, h2, hneg]
  have hn1 : ((n:ℚ)+1) ≠ 0 := by positivity
  field_simp
  ring

private lemma Sq_eq_Dq (n : ℕ) : Sq n = Dq n := by
  induction n with
  | zero =>
    have hS0 : Sq 0 = 1 := by
      have hr : Finset.range (2*0+1) = {0} := by decide
      unfold Sq
      rw [hr, Finset.sum_singleton]
      unfold Fq
      simp
    have hD0 : Dq 0 = 1 := by
      unfold Dq
      simp
    rw [hS0, hD0]
  | succ k ih =>
    have hS := Sq_recurrence k
    have hD := Dq_recurrence k
    have h2 : ((k:ℚ)+1)^2 * (Sq (k+1) - Dq (k+1)) = 0 := by
      have hS' := hS
      rw [ih] at hS'
      linear_combination hS' - hD
    have hne : ((k:ℚ)+1)^2 ≠ 0 := by positivity
    have h3 : Sq (k+1) - Dq (k+1) = 0 := (mul_eq_zero.mp h2).resolve_left hne
    exact sub_eq_zero.mp h3

private lemma choose_prod_eq (n : ℕ) :
    ((Nat.choose (2*n) n : ℕ) : ℚ) * ((Nat.choose (3*n) (2*n) : ℕ) : ℚ)
      = (Nat.factorial (3*n) : ℚ) / ((Nat.factorial n : ℚ)^3) := by
  have h1 : Nat.choose (2*n) n * Nat.factorial n * Nat.factorial n = Nat.factorial (2*n) := by
    have hle : n ≤ 2*n := Nat.le_mul_of_pos_left n (by omega)
    have h := Nat.choose_mul_factorial_mul_factorial hle
    have hsub : 2*n - n = n := by omega
    rwa [hsub] at h
  have h2 : Nat.choose (3*n) (2*n) * Nat.factorial (2*n) * Nat.factorial n
      = Nat.factorial (3*n) := by
    have hle : 2*n ≤ 3*n := by omega
    have h := Nat.choose_mul_factorial_mul_factorial hle
    have hsub : 3*n - 2*n = n := by omega
    rwa [hsub] at h
  have hfact : ∀ m : ℕ, ((Nat.factorial m : ℕ) : ℚ) ≠ 0 := fun m =>
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have h1q : ((Nat.choose (2*n) n : ℕ) : ℚ) * (Nat.factorial n : ℚ) * (Nat.factorial n : ℚ)
      = (Nat.factorial (2*n) : ℚ) := by exact_mod_cast h1
  have h2q : ((Nat.choose (3*n) (2*n) : ℕ) : ℚ) * (Nat.factorial (2*n) : ℚ) * (Nat.factorial n : ℚ)
      = (Nat.factorial (3*n) : ℚ) := by exact_mod_cast h2
  field_simp
  linear_combination (((Nat.choose (3*n) (2*n) : ℕ) : ℚ) * (Nat.factorial n : ℚ)) * h1q + h2q

/-- **Dixon's alternating cubic binomial sum.** For every natural number $n$,
$\sum_{k=0}^{2n} (-1)^k \binom{2n}{k}^3 = (-1)^n \binom{2n}{n} \binom{3n}{2n}$.

Mikić attributes the identity to A. C. Dixon, "On the sum of the cubes of the
coefficients in a certain expansion by the binomial theorem", Messenger of
Mathematics 20 (1891), 79--80. This is the specialization of Dixon's three-parameter
identity in which all three parameters equal $n$; the three-parameter identity is not stated.

Proves `Wanted` entry `dixon_alternating_cubic_binomial_sum`.

Source: Jovan Mikić, "A Method For Examining Divisibility Properties Of Some
Binomial Sums", Journal of Integer Sequences 21 (2018), Article 18.8.7,
<https://cs.uwaterloo.ca/journals/JIS/VOL21/Mikic/mikic25.tex>,
equation (2.0.1), lines 119--124. Source file SHA-256
`6a6fc0f14a3e02c8d5cbbbb626412ac1151d9853c1ebf6ce8860b8b98d4306a2`,
canonical source-span SHA-256
`8511f3d8adc6b3c69d4bcc08bd4f88b9c62c93b1ff2fd0c01dd3fe720b7df3a2`.
-/
theorem dixon_alternating_cubic_binomial_sum (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n + 1),
      (-1 : ℤ) ^ k * (Nat.choose (2 * n) k : ℤ) ^ 3 =
      (-1 : ℤ) ^ n * (Nat.choose (2 * n) n : ℤ) *
        (Nat.choose (3 * n) (2 * n) : ℤ) := by
  have hQ := Sq_eq_Dq n
  have hSQ : ((∑ k ∈ Finset.range (2*n+1), (-1:ℤ)^k * ((Nat.choose (2*n) k : ℤ))^3 : ℤ) : ℚ)
      = Sq n := by
    unfold Sq Fq
    push_cast
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hDQ : (((-1:ℤ)^n * (Nat.choose (2*n) n : ℤ) * (Nat.choose (3*n) (2*n) : ℤ) : ℤ) : ℚ)
      = Dq n := by
    unfold Dq
    have h := choose_prod_eq n
    push_cast
    linear_combination (-1:ℚ)^n * h
  have hcast : ((∑ k ∈ Finset.range (2*n+1), (-1:ℤ)^k * ((Nat.choose (2*n) k : ℤ))^3 : ℤ) : ℚ)
      = (((-1:ℤ)^n * (Nat.choose (2*n) n : ℤ) * (Nat.choose (3*n) (2*n) : ℤ) : ℤ) : ℚ) := by
    rw [hSQ, hDQ, hQ]
  exact_mod_cast hcast

end MetaMathlibExt

namespace A108628Half
open OMA.S_oeis_a108628

/-- Coefficients of the reciprocal power (1-x)^(-M). -/
def kernel (M k : ℕ) : ℕ := (M+k-1).choose k

theorem kernel_mul (M k : ℕ) (hk : 0 < k) :
    kernel M k * k = (M+k-1).choose (k-1) * M := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simpa only [kernel, Nat.add_succ, Nat.succ_sub_one, Nat.add_sub_cancel_right]
    using Nat.choose_succ_right_eq (M+i) i

theorem unramified_kernel {p r k : ℕ} (hp : p.Prime) (hk : ¬ p ∣ k) :
    p^r ∣ kernel (p^r) k := by
  have hc : (p^r).Coprime k := (hp.coprime_iff_not_dvd.mpr hk).pow_left _
  apply hc.dvd_of_dvd_mul_right
  have hpos : 0 < k := Nat.pos_of_ne_zero (fun h => hk (h ▸ dvd_zero p))
  rw [kernel_mul _ _ hpos]
  exact dvd_mul_left _ _

/-- Reindex the registered crystal-ball count in the form of the Dixon comparison. -/
theorem count_reindexed (n : ℕ) :
    a n = ∑ j ∈ Finset.range (n+1), ((n+1).choose j)^2 * (2*n+1-j).choose (n-j) := by
  unfold a
  rw [Finset.sum_range_succ']
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.choose_zero_right,
    one_pow, if_pos rfl, mul_zero, add_zero]
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn := Finset.mem_range.mp hk
  have hs : n + 1 - 1 - k + 1 = n+1-k := by omega
  rw [hs, Nat.choose_symm (by omega : k ≤ n+1)]
  congr 2 <;> omega

end A108628Half

namespace A108628Half
open Polynomial
open scoped Polynomial

theorem low_mul_expand {R : Type*} [CommRing R] (F G : R[X]) (s a b : ℕ)
    (ha : a < s) (hF : F.natDegree < a+s) :
    (F * expand R s G).coeff (a + s*b) = F.coeff a * G.coeff b := by
  induction G using Polynomial.induction_on' with
  | add P Q ihP ihQ => simp only [map_add, mul_add, coeff_add, ihP, ihQ]
  | monomial k c =>
    rw [expand_monomial, ← C_mul_X_pow_eq_monomial, ← mul_assoc, coeff_mul_X_pow', coeff_monomial]
    rcases lt_trichotomy k b with h | rfl | h
    · have hb : k*s ≤ a+s*b := by nlinarith [Nat.mul_le_mul_left s (Nat.le_of_lt h)]
      have hd : F.natDegree < a+s*b - k*s := by
        have hb' := Nat.mul_le_mul_left s (Nat.succ_le_of_lt h)
        nlinarith [Nat.sub_add_cancel hb]
      rw [if_pos hb, if_neg (Nat.ne_of_lt h), coeff_mul_C, coeff_eq_zero_of_natDegree_lt hd]
      simp
    · have heq : a+s*k-k*s=a := by rw [mul_comm k s]; omega
      rw [if_pos (by rw [mul_comm k s]; omega), if_pos rfl, heq, coeff_mul_C]
    · have hb : ¬ k*s ≤ a+s*b := by
        nlinarith [Nat.mul_le_mul_left s (Nat.succ_le_of_lt h)]
      simp [hb, Nat.ne_of_gt h]

abbrev Bi := Polynomial (Polynomial ℤ)

noncomputable def val2 (P : Bi) (i j : ℕ) : ℤ := (P.coeff j).coeff i

noncomputable def dilate (s : ℕ) : Bi →+* Bi :=
  (expand (Polynomial ℤ) s).toRingHom.comp (Polynomial.mapRingHom (expand ℤ s).toRingHom)

theorem digit {F G : Bi} (s a b i j : ℕ) (ha : a < s) (hb : b < s)
    (degY : F.natDegree < b+s) (degX : (F.coeff b).natDegree < a+s) :
    val2 (F * dilate s G) (a+s*i) (b+s*j) = val2 F a b * val2 G i j := by
  unfold val2
  change ((F * expand (Polynomial ℤ) s (G.map (expand ℤ s).toRingHom)).coeff _).coeff _ = _
  rw [low_mul_expand _ _ _ _ _ hb degY, coeff_map]
  exact low_mul_expand _ _ _ _ _ ha degX

end A108628Half

namespace A108628Half
open Polynomial
open scoped Polynomial
noncomputable section

def U : Bi := (X+1)*(X+C X)
def K : Bi := C (1-X) * U
def Q (n : ℕ) : Bi := C ((1-X)^(n-1)) * U^(n+1)
def B (n : ℕ) : ℤ[X] := ∑ j ∈ Finset.range (n+1), monomial j ((n.choose j : ℤ)^2)

theorem B_coeff (n j : ℕ) : (B n).coeff j = (n.choose j : ℤ)^2 := by
  classical
  rw [B, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · have hj : n < j := by simpa using h
    simp [Nat.choose_eq_zero_of_lt hj]

theorem U_mid (n : ℕ) : (U^n).coeff n = B n := by
  classical
  rw [U, mul_pow, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => ((X+1 : Bi)^n).coeff i * ((X+C X : Bi)^n).coeff j)]
  apply Finset.sum_congr rfl
  intro j hj
  have h : j ≤ n := by simpa using hj
  rw [coeff_X_add_one_pow, coeff_X_add_C_pow, Nat.choose_symm h,
    Nat.sub_sub_self h, ← C_mul_X_pow_eq_monomial]
  push_cast
  simp only [map_pow, map_natCast]
  ring

theorem Q_mid (n : ℕ) : (Q n).coeff (n+1) = (1-X)^(n-1) * B (n+1) := by
  rw [Q, coeff_C_mul, U_mid]

theorem K_mid (n : ℕ) : (K^n).coeff n = (1-X)^n * B n := by
  rw [K, mul_pow, ← map_pow, coeff_C_mul, U_mid]

theorem B_degree (n : ℕ) : (B n).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  simp [B_coeff, Nat.choose_eq_zero_of_lt hj]

private theorem degU : U.natDegree ≤ 2 := by
  unfold U
  calc
    _ ≤ (X+1 : Bi).natDegree + (X+C (X : ℤ[X]) : Bi).natDegree := natDegree_mul_le
    _ ≤ 2 := by
      have h := natDegree_add_le (X : Bi) 1
      simp only [natDegree_X, natDegree_one, Nat.max_zero] at h
      simpa using Nat.add_le_add h (le_of_eq (natDegree_X_add_C (X : ℤ[X])))

private theorem deg_one_sub : (1-X : ℤ[X]).natDegree ≤ 1 := by
  have h := natDegree_sub_le (1 : ℤ[X]) X
  simpa using h

theorem degQy (n : ℕ) : (Q n).natDegree ≤ 2*(n+1) := by
  unfold Q
  have h := natDegree_mul_le (p := (C ((1-X)^(n-1)) : Bi)) (q := U^(n+1))
  simp only [natDegree_C, zero_add] at h
  exact h.trans ((natDegree_pow_le ..).trans (by nlinarith [degU]))

theorem degQx (n : ℕ) (hn : 0 < n) : ((Q n).coeff (n+1)).natDegree ≤ 2*n := by
  rw [Q_mid]
  calc
    _ ≤ ((1-X : ℤ[X])^(n-1)).natDegree + (B (n+1)).natDegree := natDegree_mul_le
    _ ≤ 2*n := by
      have h := (natDegree_pow_le (p := (1-X : ℤ[X])) (n := n-1)).trans
        (Nat.mul_le_mul_left _ deg_one_sub)
      have := B_degree (n+1)
      omega

theorem degKy (n : ℕ) : (K^n).natDegree ≤ 2*n := by
  have h := natDegree_mul_le (p := (C (1-X) : Bi)) (q := U)
  simp only [natDegree_C, zero_add] at h
  exact (natDegree_pow_le ..).trans (by have : K.natDegree ≤ 2 := h.trans degU; nlinarith)

theorem degKx (n : ℕ) : ((K^n).coeff n).natDegree ≤ 2*n := by
  rw [K_mid]
  calc
    _ ≤ ((1-X : ℤ[X])^n).natDegree + (B n).natDegree := natDegree_mul_le
    _ ≤ 2*n := by
      have h := (natDegree_pow_le (p := (1-X : ℤ[X])) (n := n)).trans
        (Nat.mul_le_mul_left _ deg_one_sub)
      have := B_degree n
      omega

theorem Q_split (a b : ℕ) (ha : 0<a) : Q (a+b) = Q a * K^b := by
  have h : a+b-1=(a-1)+b := by omega
  have hh : a+b+1=(a+1)+b := by omega
  simp only [Q, K, h, hh, pow_add, map_mul, mul_pow, map_pow]
  ring

end
end A108628Half

namespace A108628Half
variable {R S : Type*} [CommRing R] [CommRing S]
def Cong (m : ℕ) (A B : R) : Prop := ∃ E : R, A = B + (m:R)*E

theorem Cong.refl (m : ℕ) (A : R) : Cong m A A := ⟨0,by ring⟩
theorem Cong.trans {m : ℕ} {A B C : R} (h : Cong m A B) (h' : Cong m B C) :
    Cong m A C := by
  obtain ⟨E,rfl⟩ := h
  obtain ⟨F,rfl⟩ := h'
  exact ⟨E+F,by ring⟩
theorem Cong.mul {m : ℕ} {A B C D : R} (h : Cong m A B) (h' : Cong m C D) :
    Cong m (A*C) (B*D) := by
  obtain ⟨E,rfl⟩ := h
  obtain ⟨F,rfl⟩ := h'
  exact ⟨E*D+B*F+m*E*F,by ring⟩
theorem Cong.pow {m : ℕ} {A B : R} (h : Cong m A B) (k : ℕ) :
    Cong m (A^k) (B^k) := by
  induction k with
  | zero => simp only [pow_zero]; exact Cong.refl _ _
  | succ k ih => simpa only [pow_succ] using ih.mul h
theorem Cong.map {m : ℕ} {A B : R} (h : Cong m A B) (f : R →+* S) :
    Cong m (f A) (f B) := by
  obtain ⟨E,rfl⟩ := h
  exact ⟨f E,by simp⟩

theorem add_frob {p : ℕ} (hp : p.Prime) (A B : R) :
    Cong p ((A+B)^p) (A^p+B^p) := by
  obtain ⟨T,ht⟩ := exists_add_pow_prime_eq hp A B
  exact ⟨A*B*T,by rw [ht]; ring⟩

theorem Cong.lift {p : ℕ} (hp : p.Prime) {A B : R} (h : Cong p A B) :
    Cong (p*p) (A^p) (B^p) := by
  obtain ⟨E,rfl⟩ := h
  obtain ⟨T,ht⟩ := exists_add_pow_prime_eq hp ((p:R)*E) B
  have hpow : (p:R)^p = (p:R)^2*(p:R)^(p-2) := by
    rw [← pow_add]; congr 1; have := hp.two_le; omega
  refine ⟨(p:R)^(p-2)*E^p+E*B*T,?_⟩
  rw [add_comm B _, ht, mul_pow, hpow, Nat.cast_mul]; ring

theorem Cong.val2 {m : ℕ} {P Q : Bi} (h : Cong m P Q) (i j : ℕ) :
    Cong m (A108628Half.val2 P i j) (A108628Half.val2 Q i j) := by
  obtain ⟨E,rfl⟩ := h
  refine ⟨A108628Half.val2 E i j,?_⟩
  simp only [A108628Half.val2, Polynomial.coeff_add, Polynomial.coeff_natCast_mul]

end A108628Half

namespace A108628Half
open Polynomial
open scoped Polynomial

theorem twice (p q : ℕ) (G : Bi) : dilate p (dilate q G) = dilate (p*q) G := by
  change expand (ℤ[X]) p ((expand (ℤ[X]) q (G.map _)).map _) =
    expand (ℤ[X]) (p*q) (G.map _)
  rw [map_expand, expand_expand, map_map]
  congr 2
  apply RingHom.ext
  intro f
  exact expand_expand p q f

theorem frobK {p : ℕ} (hp : p.Prime) (ho : Odd p) : Cong p (K^p) (dilate p K) := by
  let x : Bi := C X
  let y : Bi := X
  have hx : dilate p x = x^p := by
    simp [dilate, x, ← map_pow]
  have hy : dilate p y = y^p := by simp [dilate, y]
  have hc : Cong p ((1-x)^p) (1-x^p) := by
    have H := add_frob hp (1 : Bi) (-x)
    rw [Odd.neg_pow ho x, one_pow] at H
    simpa only [sub_eq_add_neg] using H
  have h1 : Cong p ((y+1)^p) (y^p+1) := by simpa only [one_pow] using add_frob hp y (1 : Bi)
  have h2 := add_frob hp y x
  have hk : K = (1-x)*((y+1)*(y+x)) := by simp [K,U,x,y]
  rw [hk]
  simp only [mul_pow,map_mul,map_sub,map_add,map_one,hx,hy]
  exact hc.mul (h1.mul h2)

theorem lifted_blocks {p : ℕ} (hp : p.Prime) (ho : Odd p) (h : ℕ) :
    ∃ S : Bi, Cong (p*p) (K^(p*p*h)) (dilate (p*p) (K^h) + (p : Bi)*dilate p S) := by
  have f := frobK hp ho
  have first := (f.lift hp).pow h
  obtain ⟨S,hs⟩ := f.pow h
  have second := congrArg (dilate p) hs
  simp only [map_pow,map_add,map_mul,map_natCast,← twice] at second
  refine ⟨S, ?_⟩
  simp only [← pow_mul] at first
  convert first using 1
  have ht : (dilate p (K^p))^h = (dilate p K)^(p*h) := by rw [map_pow, pow_mul]
  simp only [map_pow, ← pow_mul, ← twice] at second ⊢
  exact second.symm

end A108628Half

namespace A108628Half
open Polynomial

@[simp] theorem val_add (F G : Bi) (i j : ℕ) : val2 (F+G) i j = val2 F i j + val2 G i j := by simp [val2]
@[simp] theorem val_nat (p : ℕ) (F : Bi) (i j : ℕ) : val2 ((p:Bi)*F) i j = (p:ℤ)*val2 F i j := by
  simp only [val2, coeff_natCast_mul]

theorem q_digit {s h : ℕ} (he : s=2*h+1) (hh : 0<h) (F : Bi) (i j : ℕ) :
    val2 (Q h * dilate s F) (h+s*i) (h+1+s*j) = val2 (Q h) h (h+1)*val2 F i j := by
  apply digit <;> first | omega | have := degQy h; omega | have := degQx h hh; omega

theorem k_digit {s h : ℕ} (he : s=2*h+1) (hh : 0<h) (F : Bi) (i j : ℕ) :
    val2 (K^h * dilate s F) (h+s*i) (h+s*j) = val2 (K^h) h h*val2 F i j := by
  apply digit <;> first | omega | have := degKy h; omega | have := degKx h; omega

theorem q_low {p h : ℕ} (hp : p.Prime) (he : p=2*h+1) (hh : 0<h) (b : ℕ)
    (F : Bi) (i j : ℕ) :
    Cong p (val2 (Q (h+p*b)*dilate p F) (h+p*i) (h+1+p*j))
      (val2 (Q h) h (h+1) * val2 (K^b*F) i j) := by
  have ho : Odd p := ⟨h,he⟩
  have H := ((Cong.refl p (Q h)).mul ((frobK hp ho).pow b)).mul (Cong.refl p (dilate p F))
  rw [← pow_mul, ← map_pow, mul_assoc (Q h) (dilate p (K^b)), ← map_mul] at H
  rw [← Q_split h (p*b) hh] at H
  have V := H.val2 (h+p*i) (h+1+p*j)
  rw [q_digit he hh] at V
  exact V

theorem q_low_alone {p h : ℕ} (hp : p.Prime) (he : p=2*h+1) (hh : 0<h)
    (b i j : ℕ) :
    Cong p (val2 (Q (h+p*b)) (h+p*i) (h+1+p*j))
      (val2 (Q h) h (h+1)*val2 (K^b) i j) := by
  simpa only [map_one,mul_one] using q_low hp he hh b 1 i j

theorem k_low {p h : ℕ} (hp : p.Prime) (he : p=2*h+1) (hh : 0<h)
    (b i j : ℕ) :
    Cong p (val2 (K^(h+p*b)) (h+p*i) (h+p*j))
      (val2 (K^h) h h*val2 (K^b) i j) := by
  have ho : Odd p := ⟨h,he⟩
  have H := (Cong.refl p (K^h)).mul ((frobK hp ho).pow b)
  rw [← pow_mul, ← map_pow, ← pow_add] at H
  have V := H.val2 (h+p*i) (h+p*j)
  rw [k_digit he hh] at V
  exact V

theorem q_two {p h : ℕ} (hp : p.Prime) (he : p=2*h+1) (hh : 0<h)
    (low : val2 (Q h) h (h+1)=0)
    (center : val2 (Q (h+p*h)) (h+p*h) (h+p*h+1)=0) (i j : ℕ) :
    (p:ℤ)^2 ∣ val2 (Q ((h+p*h)+(p*p)*h)) ((h+p*h)+(p*p)*i) ((h+p*h)+1+(p*p)*j) := by
  let b := h+p*h
  have hb : 0<b := by dsimp [b]; omega
  have htwo : p*p=2*b+1 := by dsimp [b]; rw [he]; ring
  obtain ⟨S,H⟩ := lifted_blocks hp (show Odd p from ⟨h,he⟩) h
  have A := ((Cong.refl (p*p) (Q b)).mul H).val2 (b+(p*p)*i) (b+1+(p*p)*j)
  have B' := q_low hp he hh h S (h+p*i) (h+p*j)
  change Cong p (val2 (Q b * dilate p S) _ _) _ at B'
  have hx : h+p*(h+p*i)=b+p*p*i := by dsimp [b]; ring
  have hy : h+1+p*(h+p*j)=b+1+p*p*j := by dsimp [b]; ring
  rw [hx,hy,low,zero_mul] at B'
  obtain ⟨r,hr⟩ := B'
  rw [mul_add, show Q b * ((p:Bi)*dilate p S) = (p:Bi)*(Q b*dilate p S) by ring,
    val_add, val_nat, q_digit htwo hb, center, zero_mul, zero_add, hr, zero_add] at A
  obtain ⟨z,hz⟩ := A
  rw [Q_split b _ hb]
  refine ⟨r+z, ?_⟩
  push_cast at hz
  linear_combination hz

end A108628Half

namespace A108628Half

def cubic (n : ℕ) : ℤ := ∑ k ∈ Finset.range (n+1), (-1:ℤ)^k * (n.choose k : ℤ)^3

theorem low_choose {p n k : ℕ} (hp : p.Prime) (h : n%p < k%p) : p ∣ n.choose k := by
  letI : Fact p.Prime := ⟨hp⟩
  have H := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=n) (k:=k)
  rw [Nat.choose_eq_zero_of_lt h, zero_mul] at H
  exact Nat.modEq_zero_iff_dvd.mp H

theorem next_choose {p n k : ℕ} (hp : p.Prime) (h : (n/p)%p < (k/p)%p) : p ∣ n.choose k := by
  letI : Fact p.Prime := ⟨hp⟩
  have H := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=n) (k:=k)
  have hd : p ∣ (n%p).choose (k%p) * (n/p).choose (k/p) :=
    dvd_mul_of_dvd_right (low_choose hp h) _
  exact Nat.modEq_zero_iff_dvd.mp (H.trans (Nat.modEq_zero_iff_dvd.mpr hd))

theorem cubic_odd {n : ℕ} (hn : Odd n) : cubic n = 0 := by
  have H := Finset.sum_range_reflect (fun k => (-1:ℤ)^k * (n.choose k : ℤ)^3) (n+1)
  have Z : (∑ k ∈ Finset.range (n+1), (-1:ℤ)^(n+1-1-k) * (n.choose (n+1-1-k) : ℤ)^3) =
      -cubic n := by
    unfold cubic
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have hkn : k ≤ n := by simpa using hk
    simp only [Nat.add_sub_cancel, Nat.choose_symm hkn]
    have hprod : (-1:ℤ)^(n-k)*(-1:ℤ)^k = -1 := by
      rw [← pow_add, Nat.sub_add_cancel hkn, hn.neg_one_pow]
    have hs : ((-1:ℤ)^k)^2=1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]; simp
    calc
      _ = ((-1:ℤ)^(n-k)*(-1:ℤ)^k)*(-1:ℤ)^k*(n.choose k : ℤ)^3 := by
        linear_combination -((-1:ℤ)^(n-k)*(n.choose k : ℤ)^3)*hs
      _ = _ := by rw [hprod]; ring
  change _ = cubic n at H
  omega

theorem cubic_divisible {p t : ℕ} (hp : p.Prime)
    (h1 : p ∣ (2*t).choose t) (h2 : p ∣ (3*t).choose (2*t)) :
    (p:ℤ)^2 ∣ cubic (2*t) := by
  unfold cubic
  rw [MetaMathlibExt.dixon_alternating_cubic_binomial_sum]
  obtain ⟨u,hu⟩ := h1
  obtain ⟨v,hv⟩ := h2
  exact ⟨(-1:ℤ)^t*(u:ℤ)*v, by rw [hu,hv]; push_cast; ring⟩

theorem cubic_short {p a : ℕ} (hp : p.Prime) (H : p=4*a+3) :
    (p:ℤ)^2 ∣ cubic (2*(3*a+2)) := by
  let t := 3*a+2
  have ht : t%p=t := Nat.mod_eq_of_lt (by dsimp [t]; omega)
  have h₂ : (2*t)%p = 2*a+1 := by
    have h : 2*t=(2*a+1)+p*1 := by dsimp [t]; omega
    rw [h,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  have h₃ : (3*t)%p = a := by
    have h : 3*t=a+p*2 := by dsimp [t]; omega
    rw [h,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  apply cubic_divisible hp
  · apply low_choose hp; change (2*t)%p < t%p; rw [h₂, ht]; dsimp [t]; omega
  · apply low_choose hp; change (3*t)%p < (2*t)%p; omega

end A108628Half

namespace A108628Half
open Polynomial
open scoped Polynomial

theorem neg_coeff (u i : ℕ) : ((1-X : ℤ[X])^u).coeff i = (-1:ℤ)^i*(u.choose i) := by
  induction u generalizing i with
  | zero =>
    cases i <;> simp [Nat.choose_zero_succ, Polynomial.coeff_one]
  | succ u ih =>
    rw [pow_succ, mul_sub, mul_one, coeff_sub]
    cases i with
    | zero => simp [ih]
    | succ j =>
      rw [coeff_mul_X, ih, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
      ring

theorem mixed_coeff (u v l : ℕ) :
    (((1-X : ℤ[X])^u * B v).coeff l) =
      ∑ j ∈ Finset.range (l+1), (-1:ℤ)^j*(u.choose j)*(v.choose (l-j) : ℤ)^2 := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => ((1-X : ℤ[X])^u).coeff i * (B v).coeff j)]
  simp only [neg_coeff, B_coeff]

theorem K_center (h : ℕ) : val2 (K^h) h h = cubic h := by
  rw [val2, K_mid, mixed_coeff, cubic]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Nat.choose_symm (by simpa using hk : k ≤ h)]; ring

theorem D_sum (n : ℕ) :
    val2 (Q n) n (n+1) =
      ∑ j ∈ Finset.range (n+1), (-1:ℤ)^j*((n-1).choose j)*((n+1).choose (j+1) : ℤ)^2 := by
  rw [val2, Q_mid, mixed_coeff]
  apply Finset.sum_congr rfl
  intro j hj
  have h : j ≤ n := by simpa using hj
  have hh : n-j = n+1-(j+1) := by omega
  rw [hh, Nat.choose_symm (by omega)]

def T (n j : ℕ) : ℤ := (-1:ℤ)^j * (n.choose j : ℤ)^3

private theorem T_step (n k : ℕ) (h : k ≤ n) :
    (k+1:ℤ)^3*T n (k+1) = -((n:ℤ)-k)^3*T n k := by
  have H := congrArg (fun a : ℕ => (a : ℤ)) (Nat.choose_succ_right_eq n k)
  push_cast [Nat.cast_sub h] at H
  have H3 := congrArg (fun z : ℤ => z^3) H
  simp only [mul_pow] at H3
  unfold T
  rw [pow_succ (-1:ℤ)]
  linear_combination -((-1:ℤ)^k) * H3

theorem cube_moment (n : ℕ) :
    (n:ℤ)^3*cubic n =
      3*n * ∑ k ∈ Finset.range (n+1), (k:ℤ)*(n-k : ℤ)*T n k := by
  let f (k : ℕ) := (k:ℤ)^3*T n k
  have hshift : (∑ k ∈ Finset.range (n+1), f (k+1)) =
      ∑ k ∈ Finset.range (n+1), f k := by
    have left := Finset.sum_range_succ f (n+1)
    have right := Finset.sum_range_succ' f (n+1)
    have z : f 0 = 0 := by simp [f]
    have e : f (n+1) = 0 := by simp [f,T]
    rw [z, add_zero] at right
    rw [e, add_zero] at left
    exact right.symm.trans left
  have hs : (∑ k ∈ Finset.range (n+1), ((k:ℤ)^3+((n:ℤ)-k)^3)*T n k) = 0 := by
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib]
    change (∑ k ∈ Finset.range (n+1), f k) + _ = _
    rw [← hshift]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro k hk
    have hh := T_step n k (by simpa using hk)
    change ((k+1:ℕ):ℤ)^3*T n (k+1) + _ = _
    push_cast
    linarith
  unfold cubic
  rw [Finset.mul_sum, Finset.mul_sum]
  apply eq_of_sub_eq_zero
  rw [← Finset.sum_sub_distrib, ← hs]
  apply Finset.sum_congr rfl
  intro k _
  unfold T
  ring

private theorem prev_choose (n j : ℕ) (hn : 0<n) (hj : j ≤ n) :
    n*(n-1).choose j = (n-j)*n.choose j := by
  by_cases eq : j=n
  · subst j; simp [Nat.choose_eq_zero_of_lt (by omega : n-1<n)]
  have hj' : j≤n-1 := by omega
  have h := Nat.add_one_mul_choose_eq (n-1) (n-1-j)
  rw [Nat.sub_add_cancel hn, Nat.choose_symm hj',
    show n-1-j+1=n-j by omega, Nat.choose_symm hj, mul_comm (n.choose j)] at h
  exact h

theorem central_moment (n : ℕ) (hn : 0<n) :
    3*n*val2 (Q n) n (n+1) = -((n:ℤ)+1)*cubic (n+1) := by
  let f (j : ℕ) := (j:ℤ)*((n+1:ℤ)-j)*T (n+1) j
  have hh : (n:ℤ)*(n+1)*val2 (Q n) n (n+1) = -(∑ j ∈ Finset.range (n+1+1), f j) := by
    rw [D_sum, Finset.mul_sum, Finset.sum_range_succ' f (n+1)]
    have hz : f 0=0 := by simp [f]
    rw [hz, add_zero, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have h : j ≤ n := by simpa using hj
    have A := congrArg (fun a : ℕ => (a:ℤ)) (prev_choose n j hn h)
    have B' := congrArg (fun a : ℕ => (a:ℤ)) (Nat.add_one_mul_choose_eq n j)
    push_cast [Nat.cast_sub h] at A B'
    have main : (n:ℤ)*(n+1)*((n-1).choose j : ℤ) =
        ((n:ℤ)-j)*(j+1)*((n+1).choose (j+1) : ℤ) := by
      linear_combination (n+1:ℤ)*A + ((n:ℤ)-j)*B'
    simp only [f,T,Nat.cast_add_one,pow_succ (-1:ℤ)]
    linear_combination ((-1:ℤ)^j*((n+1).choose (j+1):ℤ)^2)*main
  have hm := cube_moment (n+1)
  change ((n+1:ℕ):ℤ)^3*cubic (n+1) = 3*((n+1:ℕ):ℤ)*_ at hm
  push_cast at hm
  change (n+1:ℤ)^3*cubic (n+1) = 3*(n+1) * ∑ j ∈ Finset.range (n+1+1), f j at hm
  have hx : (n+1:ℤ)^2 * (3*n*val2 (Q n) n (n+1) + (n+1)*cubic (n+1)) = 0 := by
    linear_combination hm + 3*(n+1:ℤ)*hh
  have hz := (mul_eq_zero.mp hx).resolve_left (by positivity)
  linarith

theorem even_center (n : ℕ) (hn : 0<n) (he : Even n) : val2 (Q n) n (n+1) = 0 := by
  obtain ⟨j,hj⟩ := he
  have H := central_moment n hn
  rw [cubic_odd (show Odd (n+1) from ⟨j, by omega⟩), mul_zero] at H
  exact (mul_eq_zero.mp H).resolve_left (by positivity)

end A108628Half

namespace A108628Half
open scoped Polynomial PowerSeries
open OMA.S_oeis_a108628

noncomputable def invP (m : ℕ) : PowerSeries ℤ := (PowerSeries.invOneSubPow ℤ m).val

theorem coeff_invP (m k : ℕ) (hm : 0 < m) : PowerSeries.coeff k (invP m) = (kernel m k : ℤ) := by
  rw [invP, PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℤ m hm, PowerSeries.coeff_mk]
  unfold kernel
  congr 1
  have h : m+k-1 = (m-1)+k := by omega
  rw [h]
  exact Nat.choose_symm_of_eq_add rfl

theorem cancel_inverse_power (a b : ℕ) :
    (1-PowerSeries.X : PowerSeries ℤ)^a * invP (a+b) = invP b := by
  let u := PowerSeries.invOneSubPow ℤ a
  have H : invP (a+b) = invP a * invP b := by
    simp only [invP, PowerSeries.invOneSubPow_eq_inv_one_sub_pow, pow_add, Units.val_mul]
  rw [H, ← mul_assoc]
  have cancel : (1-PowerSeries.X : PowerSeries ℤ)^a * invP a = 1 := by
    rw [← PowerSeries.invOneSubPow_inv_eq_one_sub_pow ℤ a]
    exact u.inv_val
  rw [cancel, one_mul]

theorem count_series (n : ℕ) :
    (a n : ℤ) = PowerSeries.coeff n ((B (n+1) : PowerSeries ℤ) * invP (n+2)) := by
  rw [count_reindexed, Nat.cast_sum, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (B (n+1) : PowerSeries ℤ) * PowerSeries.coeff j (invP (n+2)))]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Polynomial.coeff_coe, B_coeff, coeff_invP _ _ (by omega)]
  push_cast
  unfold kernel
  have : n+2+(n-j)-1 = 2*n+1-j := by have := Finset.mem_range.mp hj; omega
  rw [this]

theorem convolution (n : ℕ) (hn : 0<n) :
    (a n : ℤ) = ∑ k ∈ Finset.range (n+1), (kernel (2*n+1) k : ℤ)*val2 (Q n) (n-k) (n+1) := by
  have H : invP (2*n+1) * (((Q n).coeff (n+1) : ℤ[X]) : PowerSeries ℤ) =
      (B (n+1) : PowerSeries ℤ) * invP (n+2) := by
    rw [Q_mid, Polynomial.coe_mul, Polynomial.coe_pow]
    have hz : (((1-Polynomial.X : ℤ[X]) : PowerSeries ℤ)) = 1-PowerSeries.X := by simp
    rw [hz]
    have he : 2*n+1 = (n-1)+(n+2) := by omega
    rw [he]
    calc
      _ = (B (n+1) : PowerSeries ℤ) * ((1-PowerSeries.X)^(n-1) * invP ((n-1)+(n+2))) := by ring
      _ = _ := by rw [cancel_inverse_power]
  rw [count_series, ← H, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (invP (2*n+1)) *
        PowerSeries.coeff j (((Q n).coeff (n+1) : ℤ[X]) : PowerSeries ℤ))]
  apply Finset.sum_congr rfl
  intro k hk
  rw [coeff_invP _ _ (by omega), Polynomial.coeff_coe]
  rfl

end A108628Half

namespace A108628Half

theorem scalar_zero {p : ℕ} {v : ℤ} (H : Cong p v 0) : (p:ℤ) ∣ v := by
  obtain ⟨t,ht⟩ := H
  exact ⟨t,by simpa only [zero_add] using ht⟩

theorem stride {p i : ℕ} (hp : p.Prime) (s r : ℕ) (hf : ¬p ∣ i) :
    p^r ∣ kernel (p^(s+r)) (p^s*i) := by
  have hi : 0 < i := Nat.pos_of_ne_zero (fun h => hf (h ▸ dvd_zero p))
  have hsp : 0 < p^s := pow_pos hp.pos _
  have E := kernel_mul (p^(s+r)) (p^s*i) (Nat.mul_pos hsp hi)
  let B := (p^(s+r)+p^s*i-1).choose (p^s*i-1)
  change kernel (p^(s+r)) (p^s*i)*(p^s*i) = B * p^(s+r) at E
  have hcancel : kernel (p^(s+r)) (p^s*i)*i = B*p^r := by
    apply Nat.eq_of_mul_eq_mul_left hsp
    calc
      _ = kernel (p^(s+r)) (p^s*i)*(p^s*i) := by ring
      _ = B*p^(s+r) := E
      _ = _ := by rw [pow_add]; ring
  apply ((hp.coprime_iff_not_dvd.mpr hf).pow_left r).dvd_of_dvd_mul_right
  rw [hcancel]
  exact dvd_mul_left _ _

theorem ix_le {s a b i : ℕ} (ha : a<s) (h : s*i≤a+s*b) : i≤b := by
  by_contra! hi
  have := Nat.mul_le_mul_left s hi
  nlinarith [Nat.mul_le_mul_left s (Nat.succ_le_of_lt hi)]

theorem ix_sub {s a b i : ℕ} (hi : i≤b) : a+s*b-s*i = a+s*(b-i) := by
  rw [Nat.mul_sub]
  have := Nat.mul_le_mul_left s hi
  omega

theorem shifted_one {p h : ℕ} (hp : p.Prime) (he : p=2*h+1) (hh : 0<h)
    (b i : ℕ) (hi : i≤b) :
    Cong p (val2 (Q (h+p*b)) (h+p*b-p*i) (h+p*b+1))
      (val2 (Q h) h (h+1) * val2 (K^b) (b-i) b) := by
  rw [ix_sub hi, show h+p*b+1=h+1+p*b by omega]
  exact q_low_alone hp he hh b (b-i) b

theorem shifted_two_even {p h : ℕ} (hp : p.Prime) (he : p=2*h+1) (hh : 0<h)
    (eh : Even h) (i : ℕ) (hi : i≤h) :
    (p:ℤ)^2 ∣ val2 (Q ((h+p*h)+p*p*h)) ((h+p*h)+p*p*h-p*p*i) ((h+p*h)+p*p*h+1) := by
  have eb : Even (h+p*h) := by obtain ⟨j,rfl⟩ := eh; exact ⟨j+p*j,by ring⟩
  rw [ix_sub hi, show h+p*h+p*p*h+1 = (h+p*h)+1+p*p*h by omega]
  exact q_two hp he hh (even_center h hh eh) (even_center _ (by omega) eb) _ _

theorem shifted_two_odd {p h : ℕ} (hp : p.Prime) (he : p=2*h+1) (hh : 0<h)
    (oh : Odd h) (i : ℕ) (hi : i≤h) :
    (p:ℤ) ∣ val2 (Q ((h+p*h)+p*p*h)) ((h+p*h)+p*p*h-p*p*i) ((h+p*h)+p*p*h+1) := by
  let b := h+p*h
  have hn : (h+p*h)+p*p*h=h+p*b := by dsimp [b]; ring
  have hx : (h+p*h)+p*p*h-p*p*i=h+p*(h+p*(h-i)) := by rw [ix_sub hi]; ring
  have hy : (h+p*h)+p*p*h+1=h+1+p*b := by rw [hn]; omega
  rw [hx,hy,hn]
  have H := q_low_alone hp he hh b (h+p*(h-i)) b
  have J := k_low hp he hh h (h-i) h
  rw [K_center,cubic_odd oh,zero_mul] at J
  obtain ⟨x,hx'⟩ := H
  obtain ⟨y,hy'⟩ := J
  change val2 (K^b) (h+p*(h-i)) b = 0+(p:ℤ)*y at hy'
  exact ⟨val2 (Q h) h (h+1)*y+x,by rw [hx',hy']; ring⟩

end A108628Half

namespace A108628Half

private theorem second_digit (p x y z : ℕ) (hx : x<p) (hy : y<p) :
    ((x+p*(y+p*z))/p)%p = y := by
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hx, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]

theorem cubic_long {p a : ℕ} (hp : p.Prime) (he : p=4*a+3) (ha : 0<a) :
    (p:ℤ)^2 ∣ cubic (2*((a+1)+p*((3*a+2)+p*a))) := by
  let t := (a+1)+p*((3*a+2)+p*a)
  have hd1 : (t/p)%p = 3*a+2 := second_digit _ _ _ _ (by omega) (by omega)
  have hd2 : (2*t/p)%p = 2*a+1 := by
    have H : 2*t = (2*a+2)+p*((2*a+1)+p*(1+2*a)) := by dsimp [t]; rw [he]; ring
    rw [H]; apply second_digit <;> omega
  have hd3 : (3*t/p)%p = a := by
    have H : 3*t = (3*a+3)+p*(a+p*(2+3*a)) := by dsimp [t]; rw [he]; ring
    rw [H]; apply second_digit <;> omega
  apply cubic_divisible hp
  · apply next_choose hp; change (2*t/p)%p < (t/p)%p; omega
  · apply next_choose hp; change (3*t/p)%p < (2*t/p)%p; omega

theorem odd_long_center {p a : ℕ} (hp : p.Prime) (he : p=4*a+3) (ha : 0<a)
    {n : ℕ} (hn : 2*n+1=p^3) :
    (p:ℤ)^2 ∣ val2 (Q n) n (n+1) := by
  have hp3 : 3 < p := by omega
  have hpos : 0<n := by have h := Nat.pow_le_pow_left (show 2 ≤ p by omega) 3; norm_num at h; omega
  have hn1 : n+1=2*((a+1)+p*((3*a+2)+p*a)) := by
    rw [he] at hn ⊢
    nlinarith only [hn]
  have H : (p:ℤ)^2 ∣ cubic (n+1) := hn1 ▸ cubic_long hp he ha
  have E := central_moment n hpos
  have hdiv : (p:ℤ)^2 ∣ (3*n:ℤ)*val2 (Q n) n (n+1) := by
    rw [E]; exact dvd_mul_of_dvd_right H _
  have hnfree : ¬p ∣ n := by
    intro h
    have H' : p ∣ p^3 := dvd_pow_self _ (by decide)
    rw [← hn] at H'
    have one := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right h 2)).mpr H'
    exact hp.not_dvd_one one
  have hc : (p^2).Coprime (3*n) := ((hp.coprime_iff_not_dvd.mpr (by
    intro h; rcases hp.dvd_mul.mp h with h | h
    · exact (Nat.not_dvd_of_pos_of_lt (by decide) hp3) h
    · exact hnfree h))).pow_left 2
  have hi : IsCoprime ((p:ℤ)^2) (3*n:ℤ) := by
    exact_mod_cast (Nat.isCoprime_iff_coprime.mpr hc)
  exact hi.dvd_of_dvd_mul_left hdiv

end A108628Half

namespace A108628Half
open OMA.S_oeis_a108628

theorem root_from_terms {p n e : ℕ} (hn : 0<n)
    (H : ∀ k ≤ n, (p:ℤ)^e ∣ (kernel (2*n+1) k : ℤ)*val2 (Q n) (n-k) (n+1)) :
    p^e ∣ a n := by
  have Hz : (p:ℤ)^e ∣ (a n : ℤ) := by
    rw [convolution n hn]
    apply Finset.dvd_sum
    intro i hi
    exact H i (by simpa using hi)
  exact_mod_cast Hz

theorem mul_split {p s t k : ℕ} {c : ℤ} (hk : p^s ∣ k) (hc : (p:ℤ)^t ∣ c) :
    (p:ℤ)^(s+t) ∣ (k:ℤ)*c := by
  have hid : (p:ℤ)^s ∣ (k:ℤ) := by exact_mod_cast hk
  rw [pow_add]; exact mul_dvd_mul hid hc

theorem squared_even (p h : ℕ) (hp : p.Prime) (he : p=2*h+1) (hh : 0<h) (eh : Even h) :
    p^2 ∣ a (h+p*h) := by
  let n := h+p*h
  have hn : 0<n := by dsimp [n]; omega
  have hM : 2*n+1=p^2 := by dsimp [n]; rw [he]; ring
  have en : Even n := by obtain ⟨z,hz⟩ := eh; exact ⟨z+p*z,by dsimp [n]; rw [hz]; ring⟩
  apply root_from_terms hn
  intro k hkn
  change (p:ℤ)^2 ∣ (kernel (2*n+1) k : ℤ)*val2 (Q n) (n-k) (n+1)
  rw [hM]
  by_cases h0 : k=0
  · subst k; simp only [Nat.sub_zero, even_center n hn en, mul_zero, dvd_zero]
  by_cases hk : p ∣ k
  · obtain ⟨i,rfl⟩ := hk
    have hi := ix_le (a:=h) (b:=h) (i:=i) (by omega : h<p) hkn
    have hf : ¬p ∣ i := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero (fun hi0 => h0 (hi0 ▸ Nat.mul_zero p)))
      (by omega)
    have K' : p^1 ∣ kernel (p^2) (p*i) := by simpa using stride hp 1 1 hf
    have H := shifted_one hp he hh h i hi
    rw [even_center h hh eh, zero_mul] at H
    exact mul_split (s:=1) (t:=1) K' (by simpa using scalar_zero H)
  · have hd : p^2 ∣ kernel (p^2) k := unramified_kernel hp hk
    exact dvd_mul_of_dvd_left (by exact_mod_cast hd) _

end A108628Half

namespace A108628Half

theorem prime_square_free {p i : ℕ} (hp : p.Prime) (hi : 0 < i) (hib : i < p) :
    IsCoprime ((p:ℤ)^2) (i:ℤ) := by
  have h : (p^2).Coprime i := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hi hib)).pow_left _
  exact_mod_cast (Nat.isCoprime_iff_coprime.mpr h)

theorem partial_row {p : ℕ} (hp : p.Prime) (t : ℕ) (ht : t < p) :
    (p-1).choose t ≡ (-1:ℤ)^t [ZMOD p] := by
  induction t with
  | zero => simp
  | succ j ih =>
    have hj : j<p := by omega
    have hj' : 0<j+1 := by omega
    have free : IsCoprime (p:ℤ) ((j+1:ℕ):ℤ) := Nat.isCoprime_iff_coprime.mpr
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hj' ht))
    have A := congrArg (fun n : ℕ => (n:ℤ)) (Nat.choose_succ_right_eq (p-1) j)
    have hpos := hp.pos
    push_cast [Nat.cast_sub (show j≤p-1 by omega), Nat.cast_sub (show 1≤p by omega)] at A
    have HB := (ih hj).mul_right (((p:ℤ)-1-j))
    rw [Int.modEq_iff_dvd] at HB ⊢
    apply free.dvd_of_dvd_mul_left
    obtain ⟨k,hk⟩ := HB
    refine ⟨-((-1:ℤ)^j)+k,?_⟩
    push_cast
    rw [pow_succ]
    linear_combination -A + hk

theorem inc_neighbor {p i : ℕ} (hp : p.Prime) (hi : 0 < i) (hib : i < p) :
    (p^2+p*i-1).choose (p*i-1) ≡ 1 [MOD p] := by
  letI : Fact p.Prime := ⟨hp⟩
  have hp0 := hp.pos
  have hi0 : (i-1)+1=i := Nat.sub_add_cancel hi
  have hp1 : (p-1)+1=p := Nat.sub_add_cancel hp0
  have hh := congrArg (fun v : ℕ => p*v) hi0
  change p*((i-1)+1)=p*i at hh
  rw [Nat.mul_add,Nat.mul_one] at hh
  have B : p*i-1 = (p-1)+p*(i-1) := by omega
  have A : p^2+p*i-1 = (p-1)+p*(p+(i-1)) := by
    rw [Nat.mul_add, ← Nat.pow_two]
    have hi1 : 0<p*i := Nat.mul_pos hp0 hi
    omega
  rw [A,B]
  have base := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p)
    (n:=(p-1)+p*(p+(i-1))) (k:=(p-1)+p*(i-1))
  simp only [Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hp0,
    Nat.mod_eq_of_lt (show p-1<p by omega), Nat.div_eq_of_lt (show p-1<p by omega),
    zero_add,Nat.choose_self,one_mul] at base
  have last := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=p+(i-1)) (k:=i-1)
  have hm : (p+(i-1))%p=i-1 := by
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [hm,Nat.mod_eq_of_lt (by omega : i-1<p),Nat.div_eq_of_lt (by omega : i-1<p),
    Nat.choose_self,Nat.choose_zero_right,one_mul] at last
  exact base.trans last

theorem coefficient_pair {p i : ℕ} (hp : p.Prime) (hi : 0 < i) (hib : i < p) :
    (p:ℤ)^2 ∣ (kernel (p^2) (p*i) : ℤ) + (-1:ℤ)^i*(p.choose i : ℤ) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  let V := (p^2+p*(j+1)-1).choose (p*(j+1)-1)
  have H := kernel_mul (p^2) (p*(j+1)) (Nat.mul_pos hp.pos hi)
  have L : kernel (p^2) (p*(j+1))*(j+1)=V*p := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    change kernel _ _ * (p*(j+1)) = V*p^2 at H
    linear_combination H
  have P := Nat.add_one_mul_choose_eq (p-1) j
  rw [Nat.sub_add_cancel hp.pos] at P
  have Vmod : (V:ℤ) ≡ 1 [ZMOD p] := Int.natCast_modEq_iff.mpr (inc_neighbor hp hi hib)
  have Cmod := partial_row hp j (by omega)
  rw [Int.modEq_iff_dvd] at Vmod Cmod
  obtain ⟨v,hv⟩ := Vmod
  obtain ⟨c,hc⟩ := Cmod
  have Lz := congrArg (fun n:ℕ => (n:ℤ)) L
  have Pz := congrArg (fun n:ℕ => (n:ℤ)) P
  push_cast at Lz Pz
  have hs : ((-1:ℤ)^j)^2=1 := by rw [← pow_mul,Nat.mul_comm,pow_mul]; simp
  apply (prime_square_free hp hi hib).dvd_of_dvd_mul_left
  refine ⟨-v+(-1:ℤ)^j*c,?_⟩
  push_cast
  rw [pow_succ (-1:ℤ) j]
  linear_combination Lz - ((-1:ℤ)^j)*(-Pz) - (p:ℤ)*hv + (-1:ℤ)^j*(p:ℤ)*hc - (p:ℤ)*hs

end A108628Half

namespace A108628Half
open Polynomial
open scoped Polynomial

theorem T_even_reflect {N j : ℕ} (hN : Even N) (hj : j ≤ N) :
    T N (N-j) = T N j := by
  unfold T
  rw [Nat.choose_symm hj]
  have ha : (-1:ℤ)^(N-j)*(-1:ℤ)^j=1 := by
    rw [←pow_add,Nat.sub_add_cancel hj,hN.neg_one_pow]
  have hb : ((-1:ℤ)^j)^2=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul]; simp
  have h : (-1:ℤ)^(N-j)=(-1:ℤ)^j := by
    linear_combination ((-1:ℤ)^j)*ha - (-1:ℤ)^(N-j)*hb
  rw [h]

def shortBlock (p h : ℕ) : ℤ := ∑ j ∈ Finset.range (h+1), T (h+p) j

theorem short_div {p h a : ℕ} (hp : p.Prime) (he : p=4*a+3) (hh : h=2*a+1) :
    (p:ℤ)^2 ∣ shortBlock p h := by
  let N := h+p
  let gap := p-(h+1)
  have hp0 := hp.pos
  have hlt : h<p := by omega
  have hg : h+1+gap=p := by dsimp [gap]; omega
  have hN : N+1=(h+1+gap)+(h+1) := by dsimp [N]; omega
  have evenN : Even N := ⟨3*a+2,by dsimp [N]; omega⟩
  have middle : (p:ℤ)^2 ∣ ∑ j ∈ Finset.range gap, T N (h+1+j) := by
    apply Finset.dvd_sum
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have jlt : h+1+j<p := by omega
    have hd := low_choose (n:=N) (k:=h+1+j) hp (by
      dsimp [N]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt jlt]
      omega)
    obtain ⟨u,hu⟩ := hd
    exact ⟨(-1:ℤ)^(h+1+j)*p*(u:ℤ)^3,by unfold T; rw [hu]; push_cast; ring⟩
  have high : (∑ j ∈ Finset.range (h+1), T N ((h+1+gap)+j)) = shortBlock p h := by
    rw [hg]
    unfold shortBlock
    change _ = ∑ j ∈ Finset.range (h+1), T N j
    rw [← Finset.sum_range_reflect (T N) (h+1)]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j≤h := by simpa using hj
    have H := T_even_reflect evenN (show p+j ≤ N by dsimp [N]; omega)
    rw [← H]
    congr 1
    dsimp [N]; omega
  have hD : (p:ℤ)^2 ∣ cubic N := by
    rw [show N=2*(3*a+2) by dsimp [N]; omega]; exact cubic_short hp he
  change (p:ℤ)^2 ∣ ∑ j ∈ Finset.range (N+1), T N j at hD
  rw [hN,Finset.sum_range_add,Finset.sum_range_add,high] at hD
  change (p:ℤ)^2 ∣ shortBlock p h + _ + shortBlock p h at hD
  have HD := dvd_sub hD middle
  apply (prime_square_free hp (i:=2) (by decide) (by omega)).dvd_of_dvd_mul_left
  convert HD using 1 <;> ring

theorem short_lucas {p h j : ℕ} (hp : p.Prime) (hh : h<p) (hj : j≤h) :
    ((h+p).choose j : ℤ) ≡ (h.choose j : ℤ) [ZMOD p] := by
  letI : Fact p.Prime := ⟨hp⟩
  apply Int.natCast_modEq_iff.mpr
  have H := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=p) (n:=h+p) (k:=j)
  rwa [Nat.add_mod_right, Nat.mod_eq_of_lt hh, Nat.mod_eq_of_lt (show j<p by omega),
    Nat.div_eq_of_lt (show j<p by omega),Nat.choose_zero_right,mul_one] at H

def mixedSum (p h : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (h+1), (-1:ℤ)^j*((h+p).choose j)*(h.choose j : ℤ)^2

theorem mixed_div {p h a : ℕ} (hp : p.Prime) (he : p=4*a+3) (hh : h=2*a+1) (ha : 0<a) :
    (p:ℤ)^2 ∣ mixedSum p h := by
  have E : (p:ℤ)^2 ∣ shortBlock p h + 2*cubic h - 3*mixedSum p h := by
    unfold shortBlock cubic mixedSum
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    apply Finset.dvd_sum
    intro j hj
    have H := short_lucas hp (show h<p by omega) (by simpa using hj : j≤h)
    obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp H
    refine ⟨(-1:ℤ)^j * z^2 * (((h+p).choose j : ℤ)+2*(h.choose j : ℤ)),?_⟩
    unfold T
    have hh' : (h.choose j : ℤ)=((h+p).choose j:ℤ)+p*z := by linarith only [hz]
    rw [hh']; ring
  rw [cubic_odd (show Odd h from ⟨a,hh⟩),mul_zero, add_zero] at E
  have H := dvd_sub (short_div hp he hh) E
  apply (prime_square_free hp (i:=3) (by decide) (by omega)).dvd_of_dvd_mul_left
  convert H using 1 <;> ring

theorem mixed_convolution (p h : ℕ) :
    (∑ i ∈ Finset.range (h+1), (-1:ℤ)^i*(p.choose i)*val2 (K^h) (h-i) h) = mixedSum p h := by
  have H := coeff_mul (p := (1-X : ℤ[X])^p) (q := (K^h).coeff h) h
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => ((1-X : ℤ[X])^p).coeff i * ((K^h).coeff h).coeff j)] at H
  simp only [neg_coeff] at H
  change (∑ i ∈ Finset.range (h+1), (-1:ℤ)^i*(p.choose i)*((K^h).coeff h).coeff (h-i)) = _
  rw [← H,K_mid,← mul_assoc,← pow_add,mixed_coeff,add_comm p h]
  unfold mixedSum
  apply Finset.sum_congr rfl
  intro j hj
  rw [Nat.choose_symm (by simpa using hj : j≤h)]

end A108628Half

namespace A108628Half
open OMA.S_oeis_a108628

def cubeIndex (p h : ℕ) := (h+p*h)+p*p*h

theorem cube_assemble {p h e : ℕ} (hp : p.Prime) (he : p=2*h+1) (hh : 0<h)
    (he2 : 2 ≤ e) (he3 : e ≤ 3)
    (h0 : (p:ℤ)^e ∣ val2 (Q (cubeIndex p h)) (cubeIndex p h) (cubeIndex p h+1))
    (h1 : ∀ i ≤ h+p*h, (p:ℤ)^(e-2) ∣
      val2 (Q (cubeIndex p h)) (cubeIndex p h-p*i) (cubeIndex p h+1))
    (h2 : ∀ j ≤ h, (p:ℤ)^(e-1) ∣
      val2 (Q (cubeIndex p h)) (cubeIndex p h-p*p*j) (cubeIndex p h+1)) :
    p^e ∣ a (cubeIndex p h) := by
  let n := cubeIndex p h
  let b := h+p*h
  have hn : 0<n := by dsimp [n,cubeIndex]; omega
  have hn1 : n=h+p*b := by dsimp [n,b,cubeIndex]; ring
  have hM : 2*n+1=p^3 := by dsimp [n,cubeIndex]; rw [he]; ring
  have hb : 2*b+1=p*p := by dsimp [b]; rw [he]; ring
  apply root_from_terms hn
  intro k hkn
  rw [hM]
  by_cases z : k=0
  · subst k
    simpa [kernel,n] using h0
  by_cases hk : p ∣ k
  · obtain ⟨i,rfl⟩ := hk
    by_cases hi : p ∣ i
    · obtain ⟨j,rfl⟩ := hi
      rw [← Nat.mul_assoc] at hkn z ⊢
      have hj := ix_le (a:=b) (b:=h) (i:=j) (by omega : b<p*p) hkn
      have hj0 : 0<j := Nat.pos_of_ne_zero (fun zj => z (zj ▸ Nat.mul_zero (p*p)))
      have hf := Nat.not_dvd_of_pos_of_lt hj0 (show j<p by omega)
      have H : p^1 ∣ kernel (p^3) (p*p*j) := by simpa [pow_two] using stride hp 2 1 hf
      simpa only [show 1+(e-1)=e by omega] using mul_split H (h2 j hj)
    · rw [hn1] at hkn
      have hib := ix_le (a:=h) (b:=b) (i:=i) (by omega : h<p) hkn
      have H : p^2 ∣ kernel (p^3) (p*i) := by simpa using stride hp 1 2 hi
      simpa only [show 2+(e-2)=e by omega] using mul_split H (h1 i hib)
  · have hd : p^e ∣ kernel (p^3) k := (pow_dvd_pow p he3).trans (unramified_kernel hp hk)
    exact dvd_mul_of_dvd_left (by exact_mod_cast hd) _

theorem cubed_even {p h : ℕ} (hp : p.Prime) (he : p=2*h+1) (hh : 0<h) (eh : Even h) :
    p^3 ∣ a (cubeIndex p h) := by
  apply cube_assemble hp he hh (by decide) (by decide)
  · have en : Even (cubeIndex p h) := by
      obtain ⟨u,hu⟩ := eh
      exact ⟨u+p*u+p*p*u,by dsimp [cubeIndex]; rw [hu]; ring⟩
    rw [even_center _ (by dsimp [cubeIndex]; omega) en]
    exact dvd_zero _
  · intro i hi
    have H := shifted_one hp he hh (h+p*h) i hi
    rw [even_center h hh eh,zero_mul] at H
    have hn : cubeIndex p h = h+p*(h+p*h) := by dsimp [cubeIndex]; ring
    rw [hn]
    simpa using scalar_zero H
  · intro i hi
    exact shifted_two_even hp he hh eh i hi

theorem cubed_odd {p h a' : ℕ} (hp : p.Prime) (he : p=2*h+1) (hh : 0<h)
    (oh : Odd h) (ha : p=4*a'+3) (ha0 : 0<a') :
    p^2 ∣ a (cubeIndex p h) := by
  apply cube_assemble hp he hh (by decide) (by decide)
  · apply odd_long_center hp ha ha0
    dsimp [cubeIndex]; rw [he]; ring
  · intro i hi; simp
  · intro i hi; simpa [cubeIndex] using shifted_two_odd hp he hh oh i hi

end A108628Half

namespace A108628Half
open OMA.S_oeis_a108628

theorem sum_multiples {p h : ℕ} (hp : 0<p) (hh : h<p) (F : ℕ → ℤ) :
    (∑ k ∈ Finset.range (h+p*h+1), if p ∣ k then F (k/p) else 0) =
      ∑ i ∈ Finset.range (h+1), F i := by
  rw [← Finset.sum_filter]
  apply Finset.sum_nbij' (fun k => k/p) (fun i => p*i)
  · intro k hk
    obtain ⟨hk,hd⟩ := Finset.mem_filter.mp hk
    obtain ⟨i,rfl⟩ := hd
    rw [Nat.mul_div_cancel_left _ hp]
    exact Finset.mem_range_succ_iff.mpr (ix_le hh (Finset.mem_range_succ_iff.mp hk))
  · intro i hi
    have hle := Nat.mul_le_mul_left p (Finset.mem_range_succ_iff.mp hi)
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_range_succ_iff.mpr (by omega),dvd_mul_right _ _⟩
  · intro k hk
    rw [Nat.mul_comm,Nat.div_mul_cancel (Finset.mem_filter.mp hk).2]
  · intro i _; exact Nat.mul_div_cancel_left _ hp
  · intro _ _; rfl

theorem squared_odd {p h b : ℕ} (hp : p.Prime) (he : p=4*b+3) (hh : h=2*b+1) (hb : 0<b) :
    p^2 ∣ a (h+p*h) := by
  let n := h+p*h
  let D := val2 (Q h) h (h+1)
  let W (i : ℕ) : ℤ := (-1:ℤ)^i*(p.choose i)*val2 (K^h) (h-i) h
  let F (i : ℕ) : ℤ := D*W i
  have hpn : p=2*h+1 := by omega
  have hpos : 0<h := by omega
  have hlt : h<p := by omega
  have hn : 0<n := by dsimp [n]; omega
  have hM : 2*n+1=p^2 := by dsimp [n]; rw [hpn]; ring
  have en : Even n := ⟨(2*b+2)*h,by dsimp [n]; rw [he]; ring⟩
  have oh : Odd h := ⟨b,hh⟩
  have exactSum : (∑ k ∈ Finset.range (n+1), if p ∣ k then F (k/p) else 0) = D*mixedSum p h := by
    rw [sum_multiples hp.pos hlt,← mixed_convolution,Finset.mul_sum]
  have sumdiv : (p:ℤ)^2 ∣ (a n : ℤ)+D*mixedSum p h := by
    rw [convolution n hn,←exactSum,←Finset.sum_add_distrib,hM]
    apply Finset.dvd_sum
    intro k hk
    have hkn : k≤n := by simpa using hk
    by_cases kd : p ∣ k
    · rw [if_pos kd]
      obtain ⟨i,rfl⟩ := kd
      rw [Nat.mul_div_cancel_left _ hp.pos]
      have hi := ix_le hlt hkn
      by_cases i0 : i=0
      · subst i
        simp [F,W,Nat.sub_zero,even_center n hn en,K_center,cubic_odd oh]
      · have ipos := Nat.pos_of_ne_zero i0
        have ilt : i<p := by omega
        have HK : p^1 ∣ kernel (p^2) (p*i) := by
          simpa using stride hp 1 1 (Nat.not_dvd_of_pos_of_lt ipos ilt)
        have hkcast : (p:ℤ) ∣ (kernel (p^2) (p*i):ℤ) := by
          rw [pow_one] at HK; exact_mod_cast HK
        obtain ⟨u,hu⟩ := hkcast
        obtain ⟨v,hv⟩ := shifted_one hp hpn hpos h i hi
        obtain ⟨w,hw⟩ := coefficient_pair hp ipos ilt
        refine ⟨u*v+w*D*val2 (K^h) (h-i) h,?_⟩
        change val2 (Q n) (n-p*i) (n+1) = D*val2 (K^h) (h-i) h+(p:ℤ)*v at hv
        dsimp only [F,W]
        rw [hv]
        linear_combination (D*val2 (K^h) (h-i) h)*hw + ((p:ℤ)*v)*hu
    · rw [if_neg kd,add_zero]
      have H : p^2 ∣ kernel (p^2) k := unramified_kernel hp kd
      exact dvd_mul_of_dvd_left (by exact_mod_cast H) _
  have HM := dvd_mul_of_dvd_right (mixed_div hp he hh hb) D
  have HA := (dvd_add_left HM).mp sumdiv
  exact_mod_cast HA

end A108628Half

namespace A108628Half
open OMA.S_oeis_a108628

theorem first_even {p h : ℕ} (hp : p.Prime) (he : p=2*h+1) (hh : 0<h) (eh : Even h) :
    p ∣ a h := by
  suffices p^1 ∣ a h by simpa using this
  apply root_from_terms hh
  intro k hk
  rw [← he]
  by_cases z : k=0
  · subst k; simp [even_center h hh eh]
  · have hfree := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero z) (show k < p by omega)
    have H := unramified_kernel (r:=1) hp hfree
    rw [pow_one] at H ⊢
    exact dvd_mul_of_dvd_left (by exact_mod_cast H) _

theorem index_one {p h : ℕ} (hp : p=2*h+1) : (p-1)/2=h := by omega
theorem index_two {p h : ℕ} (hp : p=2*h+1) : (p^2-1)/2=h+p*h := by
  have H : p^2=2*(h+p*h)+1 := by rw [hp]; ring
  omega
theorem index_three {p h : ℕ} (hp : p=2*h+1) : (p^3-1)/2=cubeIndex p h := by
  have H : p^3=2*cubeIndex p h+1 := by dsimp [cubeIndex]; rw [hp]; ring
  omega

private theorem three_check : 3^2 ∣ a ((3^3-1)/2) := by
  norm_num [a, Finset.sum_range_succ, Nat.choose]

/-- Peter Bala's four half-index congruences as printed in OEIS A108628, with offset zero. -/
theorem intended (p : ℕ) (hp : p.Prime) :
    (p%4=1 → p ∣ a ((p-1)/2)) ∧
    (p%4=1 → p^3 ∣ a ((p^3-1)/2)) ∧
    (p%4=3 → p^2 ∣ a ((p^3-1)/2)) ∧
    (5≤p → p^2 ∣ a ((p^2-1)/2)) := by
  let b := p/4
  have hp2 := hp.two_le
  have even_cases (hm : p%4=1) :
      p ∣ a ((p-1)/2) ∧ p^3 ∣ a ((p^3-1)/2) ∧ p^2 ∣ a ((p^2-1)/2) := by
    let h := 2*b
    have he : p=2*h+1 := by dsimp [h,b]; omega
    have hh : 0<h := by omega
    have eh : Even h := ⟨b,by dsimp [h]; omega⟩
    rw [index_one he,index_two he,index_three he]
    exact ⟨first_even hp he hh eh,cubed_even hp he hh eh,squared_even p h hp he hh eh⟩
  refine ⟨fun hm => (even_cases hm).1,fun hm => (even_cases hm).2.1,?_,?_⟩
  · intro hm
    by_cases h3 : p=3
    · subst p; exact three_check
    let h := 2*b+1
    have ha : p=4*b+3 := by dsimp [b]; omega
    have he : p=2*h+1 := by dsimp [h]; omega
    rw [index_three he]
    exact cubed_odd hp he (by dsimp [h]; omega) ⟨b,rfl⟩ ha (by omega)
  · intro hp5
    have ho := hp.odd_of_ne_two (by omega)
    obtain ⟨j,hj⟩ := ho
    by_cases hm : p%4=1
    · exact (even_cases hm).2.2
    let h := 2*b+1
    have ha : p=4*b+3 := by dsimp [b]; omega
    have he : p=2*h+1 := by dsimp [h]; omega
    rw [index_two he]
    exact squared_odd hp ha rfl (by omega)

end A108628Half

/- The original catalogue identity follows here solely for the catalogue verifier.
It is the project proof by dogaozden, merged in pull request 71799. -/


open OMA.S_oeis_a108628

theorem a108628_key (n k : ℕ) :
    Nat.choose (n + 1) (k + 1) ^ 2 * Nat.choose (n + k + 1) k
      + Nat.choose n (k + 1) ^ 2 * Nat.choose (n + k + 2) (k + 1)
    = Nat.choose n (k + 1) * Nat.choose (n + 1) (k + 1) * Nat.choose (n + k + 2) (k + 1)
      + Nat.choose n k ^ 2 * Nat.choose (n + k + 1) k := by
  have hA : Nat.choose (n + 1) (k + 1) * (k + 1) = (n + 1) * Nat.choose n k :=
    by have := Nat.add_one_mul_choose_eq n k; linarith
  have hB : Nat.choose n (k + 1) * (k + 1) = Nat.choose n k * (n - k) := Nat.choose_succ_right_eq n k
  have hC : Nat.choose (n + k + 2) (k + 1) * (k + 1) = (n + k + 2) * Nat.choose (n + k + 1) k :=
    by have := Nat.add_one_mul_choose_eq (n + k + 1) k; linarith
  apply Nat.eq_of_mul_eq_mul_right (show 0 < (k + 1) ^ 3 by positivity)
  set A := Nat.choose (n + 1) (k + 1)
  set B := Nat.choose n (k + 1)
  set C := Nat.choose (n + k + 2) (k + 1)
  set Xc := Nat.choose n k
  set Y := Nat.choose (n + k + 1) k
  calc (A ^ 2 * Y + B ^ 2 * C) * (k + 1) ^ 3
      = (A * (k + 1)) ^ 2 * Y * (k + 1) + (B * (k + 1)) ^ 2 * (C * (k + 1)) := by ring
    _ = ((n + 1) * Xc) ^ 2 * Y * (k + 1) + (Xc * (n - k)) ^ 2 * ((n + k + 2) * Y) := by
        rw [hA, hB, hC]
    _ = (Xc * (n - k)) * ((n + 1) * Xc) * ((n + k + 2) * Y) + Xc ^ 2 * Y * (k + 1) ^ 3 := by
        rcases Nat.lt_or_ge n k with h | h
        · have : Xc = 0 := Nat.choose_eq_zero_of_lt h
          rw [this]; ring
        · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
          rw [show k + m - k = m by omega]
          ring
    _ = (B * (k + 1)) * (A * (k + 1)) * (C * (k + 1)) + Xc ^ 2 * Y * (k + 1) ^ 3 := by
        rw [hA, hB, hC]
    _ = (B * A * C + Xc ^ 2 * Y) * (k + 1) ^ 3 := by ring

theorem OMA.solution : type_of% @OMA.S_oeis_a108628.main := by
  intro n
  set u : ℕ → ℕ := fun j => Nat.choose n j ^ 2 * Nat.choose (n + j + 1) j with hu
  have tel : ∀ N : ℕ,
      (∑ j ∈ Finset.range N, Nat.choose (n + 1) (j + 1) ^ 2 * Nat.choose (n + j + 1) j) + u N
        = (∑ j ∈ Finset.range N,
            Nat.choose n (j + 1) * Nat.choose (n + 1) (j + 1) * Nat.choose (n + j + 2) (j + 1)) + u 0 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hk := a108628_key n N
      simp only [hu] at ih ⊢
      rw [show n + (N + 1) + 1 = n + N + 2 by ring]
      linarith
  have h1 := tel (n + 1)
  have hu1 : u (n + 1) = 0 := by simp [hu]
  have hu0 : u 0 = 1 := by simp [hu]
  rw [hu1, hu0, add_zero] at h1
  unfold a
  rw [Finset.sum_range_succ' _ (n + 1)]
  rw [Finset.sum_range_succ' (fun k => Nat.choose n k * Nat.choose (n + 1) k * Nat.choose (n + k + 1) k) n]
  simp only [if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel, if_true, mul_zero, add_zero, Nat.choose_zero_right]
  simp only [← add_assoc] at h1 ⊢
  rw [h1, Finset.sum_range_succ]
  simp
