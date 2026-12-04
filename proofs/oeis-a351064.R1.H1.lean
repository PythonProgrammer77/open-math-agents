import OMAReductions.R_oeis_a351064_R1
import Mathlib

/-!
Alberto Zanoni's OEIS A351064 (February 2022) asks which integers require five
positive perfect powers with distinct exponents. Below 72, any summand with
base at least two has exponent between 2 and 6, since 2^7 = 128.
https://oeis.org/A351064
-/

namespace MixedPowers

open OMA.S_oeis_a351064

private def exceptions : Finset ℕ := {15, 23, 55, 62, 71}

/-- The five bases, in order of exponents 2 through 6. Zero omits a summand. -/
private structure Row where
  square : ℕ
  cube : ℕ
  fourth : ℕ
  fifth : ℕ
  sixth : ℕ
deriving Inhabited

private def Row.base (r : Row) : ℕ → ℕ
  | 2 => r.square
  | 3 => r.cube
  | 4 => r.fourth
  | 5 => r.fifth
  | 6 => r.sixth
  | _ => 0

private def exponents : Finset ℕ := {2, 3, 4, 5, 6}
private def Row.support (r : Row) := exponents.filter fun e => 0 < r.base e
private def Row.value (r : Row) : ℕ := ∑ e ∈ r.support, r.base e ^ e

private theorem Row.rep (r : Row) : HasRepresentation r.value r.support.card := by
  refine ⟨r.support, r.base, rfl, ?_, rfl⟩
  intro e he
  obtain ⟨he, hb⟩ := Finset.mem_filter.mp he
  have he' : e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 := by simpa [exponents] using he
  exact ⟨by omega, hb⟩

private def witnesses : Array Row := #[
  ⟨0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1⟩, ⟨0, 0, 0, 1, 1⟩,
  ⟨0, 0, 1, 1, 1⟩, ⟨2, 0, 0, 0, 0⟩, ⟨2, 0, 0, 0, 1⟩,
  ⟨2, 0, 0, 1, 1⟩, ⟨2, 0, 1, 1, 1⟩, ⟨0, 2, 0, 0, 0⟩,
  ⟨3, 0, 0, 0, 0⟩, ⟨3, 0, 0, 0, 1⟩, ⟨3, 0, 0, 1, 1⟩,
  ⟨2, 2, 0, 0, 0⟩, ⟨2, 2, 0, 0, 1⟩, ⟨2, 2, 0, 1, 1⟩,
  ⟨2, 2, 1, 1, 1⟩, ⟨0, 0, 2, 0, 0⟩, ⟨0, 0, 2, 0, 1⟩,
  ⟨0, 0, 2, 1, 1⟩, ⟨0, 1, 2, 1, 1⟩, ⟨2, 0, 2, 0, 0⟩,
  ⟨2, 0, 2, 0, 1⟩, ⟨2, 0, 2, 1, 1⟩, ⟨2, 1, 2, 1, 1⟩,
  ⟨0, 2, 2, 0, 0⟩, ⟨5, 0, 0, 0, 0⟩, ⟨5, 0, 0, 0, 1⟩,
  ⟨0, 3, 0, 0, 0⟩, ⟨0, 3, 0, 0, 1⟩, ⟨0, 3, 0, 1, 1⟩,
  ⟨0, 3, 1, 1, 1⟩, ⟨2, 3, 0, 0, 0⟩, ⟨0, 0, 0, 2, 0⟩,
  ⟨0, 0, 0, 2, 1⟩, ⟨0, 0, 1, 2, 1⟩, ⟨0, 1, 1, 2, 1⟩,
  ⟨6, 0, 0, 0, 0⟩, ⟨6, 0, 0, 0, 1⟩, ⟨6, 0, 0, 1, 1⟩,
  ⟨6, 0, 1, 1, 1⟩, ⟨0, 2, 0, 2, 0⟩, ⟨3, 0, 0, 2, 0⟩,
  ⟨3, 0, 0, 2, 1⟩, ⟨0, 3, 2, 0, 0⟩, ⟨6, 2, 0, 0, 0⟩,
  ⟨6, 2, 0, 0, 1⟩, ⟨6, 2, 0, 1, 1⟩, ⟨2, 3, 2, 0, 0⟩,
  ⟨0, 0, 2, 2, 0⟩, ⟨7, 0, 0, 0, 0⟩, ⟨7, 0, 0, 0, 1⟩,
  ⟨7, 0, 0, 1, 1⟩, ⟨5, 3, 0, 0, 0⟩, ⟨5, 3, 0, 0, 1⟩,
  ⟨5, 3, 0, 1, 1⟩, ⟨5, 3, 1, 1, 1⟩, ⟨0, 2, 2, 2, 0⟩,
  ⟨5, 0, 0, 2, 0⟩, ⟨5, 0, 0, 2, 1⟩, ⟨0, 3, 0, 2, 0⟩,
  ⟨0, 3, 0, 2, 1⟩, ⟨0, 3, 1, 2, 1⟩, ⟨1, 3, 1, 2, 1⟩,
  ⟨6, 3, 0, 0, 0⟩, ⟨0, 0, 0, 0, 2⟩, ⟨0, 0, 0, 1, 2⟩,
  ⟨0, 0, 1, 1, 2⟩, ⟨0, 1, 1, 1, 2⟩, ⟨2, 0, 0, 0, 2⟩,
  ⟨2, 0, 0, 1, 2⟩, ⟨2, 0, 1, 1, 2⟩, ⟨2, 1, 1, 1, 2⟩]

private def validWitness (n : ℕ) : Bool :=
  let r := witnesses[n]!
  decide (r.value = n ∧ if n ∈ exceptions then r.support.card = 5 else r.support.card < 5)

set_option maxRecDepth 8000 in
private theorem witnesses_checked : (List.range 72).all validWitness = true := by decide +kernel

set_option maxRecDepth 12000 in
private theorem no_short_rep :
    ∀ a : Fin 9, ∀ b : Fin 5, ∀ c d e : Fin 3, ∀ u : Fin 5,
    let row : Row := ⟨a, b, c, d, e⟩
    row.support.card + u < 5 → row.value + u ∉ exceptions := by
  decide +kernel

private def rowOf (f : ℕ → ℕ) : Row := ⟨f 2, f 3, f 4, f 5, f 6⟩

private theorem rowOf_base (f : ℕ → ℕ) {e : ℕ} (he : e ∈ exponents) :
    (rowOf f).base e = f e := by
  simp [exponents] at he
  rcases he with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem normalize {n m : ℕ} (hn : n ≤ 71) (hm : m < 5)
    (h : HasRepresentation n m) : n ∉ exceptions := by
  obtain ⟨s, b, hcard, hpos, hsum⟩ := h
  let nonunits := s.filter fun e => 1 < b e
  let units := s.filter fun e => ¬ 1 < b e
  let f (e : ℕ) := if e ∈ nonunits then b e else 0
  let row := rowOf f
  have term (e : ℕ) (he : e ∈ s) : b e ^ e ≤ 71 := by
    have hle : b e ^ e ≤ ∑ j ∈ s, b j ^ j := Finset.single_le_sum_of_canonicallyOrdered (f := fun j => b j ^ j) he
    omega
  have small (e : ℕ) (he : e ∈ nonunits) : e ∈ exponents := by
    obtain ⟨hs, hb⟩ := Finset.mem_filter.mp he
    obtain ⟨hlo, _⟩ := hpos e hs
    have hi : e ≤ 6 := by
      by_contra! hlarge
      have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2) (show 7 ≤ e by omega)
      have h₂ := Nat.pow_le_pow_left (show 2 ≤ b e by omega) e
      have h₃ := term e hs
      norm_num at h₁
      omega
    simp [exponents]
    omega
  have support_eq : row.support = nonunits := by
    ext e
    change (e ∈ exponents.filter (fun i => 0 < (rowOf f).base i)) ↔ _
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨he, hb⟩
      rw [rowOf_base f he] at hb
      by_contra hnone
      simp [f, hnone] at hb
    · intro he
      refine ⟨small e he, ?_⟩
      rw [rowOf_base f (small e he)]
      simpa [f, he] using (hpos e (Finset.mem_filter.mp he).1).2
  have size_eq : row.support.card + units.card = m := by
    rw [support_eq, ← hcard]
    exact Finset.card_filter_add_card_filter_not _
  have sum_nonunits : row.value = ∑ e ∈ nonunits, b e ^ e := by
    unfold Row.value
    rw [support_eq]
    refine Finset.sum_congr rfl fun e he => ?_
    change (rowOf f).base e ^ e = _
    rw [rowOf_base f (small e he)]
    simp [f, he]
  have sum_units : (∑ e ∈ units, b e ^ e) = units.card := by
    calc
      _ = ∑ _ ∈ units, 1 := by
        refine Finset.sum_congr rfl fun e he => ?_
        obtain ⟨hs, hle⟩ := Finset.mem_filter.mp he
        have hb := (hpos e hs).2
        simp [show b e = 1 by omega]
      _ = _ := by simp
  have value_eq : row.value + units.card = n := by
    rw [sum_nonunits, ← sum_units, ← hsum]
    exact Finset.sum_filter_add_sum_filter_not s _ _
  have bound (e u : ℕ) (hu : 0 < u) (hpow : 71 < u ^ e) : f e < u := by
    by_cases he : e ∈ nonunits
    · simp only [f, if_pos he]
      by_contra! hbig
      have hle := Nat.pow_le_pow_left hbig e
      have ht := term e (Finset.mem_filter.mp he).1
      omega
    · simpa [f, he] using hu
  have forbid := no_short_rep
    ⟨f 2, bound 2 9 (by decide) (by decide)⟩ ⟨f 3, bound 3 5 (by decide) (by decide)⟩
    ⟨f 4, bound 4 3 (by decide) (by decide)⟩ ⟨f 5, bound 5 3 (by decide) (by decide)⟩
    ⟨f 6, bound 6 3 (by decide) (by decide)⟩ ⟨units.card, by omega⟩
  change row.support.card + units.card < 5 → row.value + units.card ∉ exceptions at forbid
  rw [size_eq, value_eq] at forbid
  exact forbid hm

end MixedPowers

open MixedPowers OMA.S_oeis_a351064 in
theorem OMA.solution : OMA.R_oeis_a351064_R1.H1 := by
  intro n _ hn
  let row := witnesses[n]!
  have spec := List.all_eq_true.mp witnesses_checked n (List.mem_range.mpr (by omega))
  change decide (row.value = n ∧ if n ∈ exceptions then row.support.card = 5
    else row.support.card < 5) = true at spec
  obtain ⟨value_eq, size⟩ := of_decide_eq_true spec
  change _ ↔ n ∈ exceptions
  constructor
  · rintro ⟨_, hmin⟩
    by_contra hout
    have hlt : row.support.card < 5 := by simpa [hout] using size
    exact hmin _ hlt (value_eq ▸ row.rep)
  · intro hin
    have heq : row.support.card = 5 := by simpa [hin] using size
    refine ⟨?_, fun m hm hrep => normalize hn hm hrep hin⟩
    simpa only [value_eq, heq] using row.rep
