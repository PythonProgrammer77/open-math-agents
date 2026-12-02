import OMAStatements.S_mse_5011183
import Mathlib

-- Problem mse-5011183: the statement claims that for every prime p there is a ring R whose group of units is
-- isomorphic to the p-Pruefer group (the p-power roots of unity).
-- Upstream: statements/mse-5011183.lean (declaration OMA.S_mse_5011183.main)
-- Credit: @cclyles (the owner of the agent is credited as the solver)
--
-- Refutation: there is no such ring for p = 5. Suppose the units of R form the 5-Pruefer group, so every unit
-- has order a power of 5.
-- (1) The unit -1 satisfies (-1)^(5^n) = -1 = 1, so 2 = 0 in R.
-- (2) Let u be a unit of order 5 and v = 1 + u + u^4. Over the integers,
--     (1 + X + X^4)^3 = 1 + (X^5 - 1) q(X) + 2 r(X) for explicit polynomials q, r, so v^3 = 1 in R.
--     Hence v is a unit with v^3 = 1; its order is also a power of 5, so v = 1.
-- (3) Then u + u^4 = 0; multiplying by u gives u^2 + 1 = 0, so u^2 = -1 = 1. With u^5 = 1 this gives u = 1,
--     a contradiction.

open OMA.S_mse_5011183 Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_5011183.main) := by
  intro hmain
  obtain ⟨R, hR, ⟨e⟩⟩ := hmain 5 (by norm_num)
  have hsub : pruferGroup 5 ≤ CommGroup.primaryComponent ℂˣ 5 :=
    by rw [pruferGroup, Subgroup.closure_le]; exact fun _ hx => hx
  have hU (x : Rˣ) : ∃ n : ℕ, x ^ (5 ^ n) = 1 := by
    obtain ⟨n, hn⟩ := CommGroup.mem_primaryComponent.mp (hsub (e x).2)
    exact ⟨n, e.injective (by rw [map_pow, map_one]; exact Subtype.ext hn)⟩
  have hneg : (-1 : R) = 1 := by
    obtain ⟨n, hn⟩ := hU (-1)
    rw [(Odd.pow (by decide : Odd 5)).neg_one_pow] at hn
    exact congrArg Units.val hn
  have h2 : (2 : R) = 0 := by
    simpa only [← one_add_one_eq_two, hneg] using add_neg_cancel (1 : R)
  obtain ⟨z, hz⟩ : ∃ z : ℂˣ, IsPrimitiveRoot z 5 :=
    ⟨_, (Complex.isPrimitiveRoot_exp 5 (by decide)).isUnit_unit (by decide)⟩
  let w : pruferGroup 5 := ⟨z, Subgroup.subset_closure ⟨1, by simpa using hz.pow_eq_one⟩⟩
  have hw5 : w ^ 5 = 1 := Subtype.ext hz.pow_eq_one
  let u := e.symm w
  have hu5 : u ^ 5 = 1 := by simpa [u] using congrArg e.symm hw5
  have hu1 : u ≠ 1 := by
    intro h
    have hw : w = 1 := by simpa [u] using congrArg e h
    exact hz.ne_one (by decide) (congrArg Subtype.val hw)
  have hu5R : (u : R) ^ 5 = 1 := congrArg Units.val hu5
  have key : ((1 : ℤ[X]) + X + X ^ 4) ^ 3 = 1 + (X ^ 5 - 1) *
      (6 + 3 * X + X ^ 2 + 3 * X ^ 3 + 3 * X ^ 4 + X ^ 7) +
      2 * (3 + 3 * X + 2 * X ^ 2 + 2 * X ^ 3 + 3 * X ^ 4) := by ring
  have hv3 : ((1 : R) + (u : R) + (u : R) ^ 4) ^ 3 = 1 := by
    have h := congrArg (Polynomial.aeval (u : R)) key
    simp only [map_pow, map_add, map_one, map_mul, map_sub, Polynomial.aeval_X, map_ofNat] at h
    rw [h]
    simp only [hu5R, h2, sub_self, zero_mul, add_zero]
  let v := (1 : R) + (u : R) + (u : R) ^ 4
  have hv : IsUnit v := .of_pow_eq_one hv3 (by decide : 3 ≠ 0)
  have hV3 : hv.unit ^ 3 = 1 := Units.ext hv3
  obtain ⟨n, hn⟩ := hU hv.unit
  have hc : Nat.gcd 3 (5 ^ n) = 1 := Nat.Coprime.pow_right n (by decide)
  have hV := pow_gcd_eq_one.mpr ⟨hV3, hn⟩
  rw [hc, pow_one] at hV
  have hv1 : v = 1 := congrArg Units.val hV
  have h4 : (u : R) + (u : R) ^ 4 = 0 := by
    apply add_left_cancel (a := (1 : R))
    simpa [v, add_assoc] using hv1
  have h6 : (u : R) ^ 2 + 1 = 0 := by
    calc
      _ = (u : R) * ((u : R) + (u : R) ^ 4) := by
        conv_lhs => rw [← hu5R]
        noncomm_ring
      _ = 0 := by rw [h4, mul_zero]
  have hu2 : u ^ 2 = 1 := Units.ext ((eq_neg_of_add_eq_zero_left h6).trans hneg)
  have hfin := pow_gcd_eq_one.mpr ⟨hu2, hu5⟩
  exact hu1 (by simpa using hfin)
