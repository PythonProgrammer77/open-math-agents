import OMAReductions.R_Erdos885_erdos_885_R1_H1_R1
import Mathlib.Tactic

-- Credit: @PythonProgrammer77

/-! The difference-of-squares search for simultaneous factor differences is
classical. For seeds u<v, a divisor of v²−u² determines each candidate n.
The integer square tests below give an exact search, including all parity
conditions. The example with four differences comes from Barry Guiduli's
triple reported by Erdős and Rosenfeld, The factor-difference set of integers
(1997). Here all positive integers meeting those four tests are enumerated. -/

namespace Erdos885DivisorSearch

open Erdos885 OMA.R_Erdos885_erdos_885_R1_H1_R1

private lemma square_mod_two (s : ℕ) : s^2 % 2 = s % 2 := by
  rw [sq, Nat.mul_mod]
  rcases Nat.mod_two_eq_zero_or_one s with h | h <;> rw [h]

/-- The usual discriminant test includes the parity needed to recover two natural factors. -/
theorem difference_iff_square (n x : ℕ) : x ∈ factorDifferenceSet n ↔
    (x^2 + 4*n).sqrt ^ 2 = x^2 + 4*n := by
  constructor
  · rintro ⟨a, b, rfl, hd⟩
    have hx : (x : ℤ)^2 = ((a : ℤ) - b)^2 := by rw [hd, sq_abs]
    have h : x^2 + 4*(a*b) = (a+b)^2 := by
      exact_mod_cast (show (x : ℤ)^2 + 4*((a : ℤ)*b) = ((a : ℤ)+b)^2 by nlinarith [hx])
    rw [h, Nat.sqrt_eq']
  · intro h
    let s := (x^2 + 4*n).sqrt
    have hs : s^2 = x^2 + 4*n := h
    have hxs : x ≤ s := by
      by_contra! hlt
      have := Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
      omega
    have parity : s % 2 = x % 2 := by
      rw [← square_mod_two s, hs, ← square_mod_two x]
      omega
    let b := (s-x)/2
    have hb : s = 2*b+x := by dsimp [b]; omega
    apply mem_factorDifferenceSet_of_eq (b := b)
    rw [hb] at hs
    nlinarith only [hs]

/-- When two distinct prescribed differences occur, their root difference is
a divisor of the difference of squares. Its complementary divisor is the
root sum, and the original integer can be recovered from the pair. -/
private lemma recover_candidate {u v n : ℕ} (huv : u < v)
    (hu : u ∈ factorDifferenceSet n) (hv : v ∈ factorDifferenceSet n) :
    ∃ q ∈ (v^2-u^2).divisors, q ≤ (v^2-u^2).sqrt ∧ ((((v^2-u^2)/q-q)/2)^2-u^2)/4 = n := by
  let s := (u^2+4*n).sqrt
  let t := (v^2+4*n).sqrt
  have hs : s^2 = u^2+4*n := (difference_iff_square n u).mp hu
  have ht : t^2 = v^2+4*n := (difference_iff_square n v).mp hv
  have huv2 := Nat.pow_lt_pow_left huv (by decide : 2 ≠ 0)
  have hst : s < t := by
    by_contra! hle
    have := Nat.pow_le_pow_left hle 2
    omega
  have fac : v^2-u^2 = (t-s)*(t+s) := by
    calc
      v^2-u^2 = t^2-s^2 := by rw [ht, hs]; omega
      _ = (t-s)*(t+s) := by rw [Nat.pow_two_sub_pow_two, Nat.mul_comm]
  have small : t-s ≤ (v^2-u^2).sqrt := Nat.le_sqrt.mpr (by
    rw [fac]
    exact Nat.mul_le_mul_left _ (by omega))
  refine ⟨t-s, Nat.mem_divisors.mpr ⟨⟨t+s, fac⟩, by omega⟩, small, ?_⟩
  have hq : (v^2-u^2)/(t-s) = t+s := by
    rw [fac, Nat.mul_div_cancel_left _ (by omega : 0 < t-s)]
  have root : (t+s-(t-s))/2 = s := by omega
  rw [hq, root, hs]
  omega

/-- The computed finset contains all and only the common witnesses. -/
theorem exact_search : H1 := by
  intro u v D huv hu hv
  dsimp only
  intro n
  constructor
  · intro h
    obtain ⟨_, hn, hs⟩ := Finset.mem_filter.mp h
    exact ⟨hn, fun d hd => (difference_iff_square n d).mpr (hs d hd)⟩
  · rintro ⟨hn, hall⟩
    obtain ⟨q, hq, _, heq⟩ := recover_candidate huv (hall u hu) (hall v hv)
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨q, hq, heq⟩, hn,
      fun d hd => (difference_iff_square n d).mp (hall d hd)⟩

/-- Only divisors at most the square root of the difference of squares are
needed. This version makes the finite search inexpensive for fixed input. -/
def smallHits (u v : ℕ) (D : Finset ℕ) : Finset ℕ :=
  let delta := v^2-u^2
  let small := (Finset.Icc 1 delta.sqrt).filter (fun q => q ∣ delta)
  let candidates := small.image (fun q => (((delta/q-q)/2)^2-u^2)/4)
  candidates.filter (fun n => 0 < n ∧ ∀ d ∈ D, (d^2+4*n).sqrt^2 = d^2+4*n)

theorem mem_smallHits {u v n : ℕ} {D : Finset ℕ} (huv : u < v) (hu : u ∈ D) (hv : v ∈ D) :
    n ∈ smallHits u v D ↔ 0 < n ∧ ∀ d ∈ D, d ∈ factorDifferenceSet n := by
  constructor
  · intro h
    obtain ⟨_, hn, hs⟩ := Finset.mem_filter.mp h
    exact ⟨hn, fun d hd => (difference_iff_square n d).mpr (hs d hd)⟩
  · rintro ⟨hn, hall⟩
    obtain ⟨q, hq, hbound, heq⟩ := recover_candidate huv (hall u hu) (hall v hv)
    have hsmall : q ∈ (Finset.Icc 1 (v^2-u^2).sqrt).filter (fun r => r ∣ v^2-u^2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hq, hbound⟩,
      Nat.dvd_of_mem_divisors hq⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨q, hsmall, heq⟩, hn,
      fun d hd => (difference_iff_square n d).mp (hall d hd)⟩

/-- Exactly three positive integers have both 1 and 11 as factor differences. -/
theorem fixed_pair (n : ℕ) :
    (0 < n ∧ ∀ d ∈ ({1, 11} : Finset ℕ), d ∈ factorDifferenceSet n) ↔
      n ∈ ({12,42,210} : Finset ℕ) := by
  have certificate : smallHits 1 11 {1,11} = {12,42,210} := by decide +kernel
  have h := mem_smallHits (u := 1) (v := 11) (D := {1,11}) (n := n) (by decide) (by decide) (by decide)
  change n ∈ smallHits 1 11 {1,11} ↔ _ at h
  rwa [certificate, iff_comm] at h

/-- Guiduli's four prescribed differences admit exactly the three displayed
positive integers. The search also rules out any further positive integer. -/
theorem guiduli_rows (n : ℕ) :
    (0 < n ∧ ∀ d ∈ ({36,468,692,1028} : Finset ℕ), d ∈ factorDifferenceSet n) ↔
      n ∈ ({79200,227205,1258560} : Finset ℕ) := by
  have certificate : smallHits 36 468 {36,468,692,1028} = {79200,227205,1258560} := by
    decide +kernel
  have h := mem_smallHits (u := 36) (v := 468) (D := {36,468,692,1028}) (n := n) (by decide) (by decide) (by decide)
  change n ∈ smallHits 36 468 {36,468,692,1028} ↔ _ at h
  rwa [certificate, iff_comm] at h

end Erdos885DivisorSearch

theorem OMA.solution : OMA.R_Erdos885_erdos_885_R1_H1_R1.H1 :=
  Erdos885DivisorSearch.exact_search
