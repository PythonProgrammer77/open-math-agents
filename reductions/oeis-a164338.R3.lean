import OMAStatements.S_oeis_a164338
import Mathlib

/-!
# Digit growth in Conway's RATS conjecture

A pair of steps can increase decimal length by at most one. This splits the
conjecture into ruling out slow escape and identifying the trajectories
that sustain the maximum growth rate. No finite search is assumed.
-/
-- Credit: @PythonProgrammer77

namespace OMA.R_oeis_a164338_R3

open OMA.S_oeis_a164338

private lemma reverse_bound (n : ℕ) :
    (Nat.ofDigits 10 (Nat.digits 10 n).reverse) < 10 ^ (Nat.digits 10 n).length := by
  simpa using Nat.ofDigits_lt_base_pow_length (l := (Nat.digits 10 n).reverse) (by decide : 1 < 10)
    (fun _ hx => Nat.digits_lt_base (by decide) (List.mem_reverse.mp hx))

private lemma sorted_bound (n k : ℕ) (hn : n < 10 ^ k) :
    Nat.ofDigits 10 ((Nat.digits 10 n).mergeSort fun a b => decide (b ≤ a)) < 10 ^ k := by
  let s := (Nat.digits 10 n).mergeSort fun a b => decide (b ≤ a)
  have hp : s.Perm (Nat.digits 10 n) := List.mergeSort_perm _ _
  have hlen := (Nat.digits_length_le_iff (by decide : 1 < 10) n).2 hn
  have h := Nat.ofDigits_lt_base_pow_length (l := s) (by decide : 1 < 10)
    (fun _ hx => Nat.digits_lt_base (by decide) (hp.mem_iff.mp hx))
  exact h.trans_le (Nat.pow_le_pow_right (by decide) (hp.length_eq.trans_le hlen))

private lemma sorted_bound_digit (n k d : ℕ) (hd : d ∈ Nat.digits 10 n)
    (hlen : (Nat.digits 10 n).length ≤ k + 1) :
    Nat.ofDigits 10 ((Nat.digits 10 n).mergeSort fun a b => decide (b ≤ a)) < (d + 1) * 10 ^ k := by
  let s := (Nat.digits 10 n).mergeSort fun a b => decide (b ≤ a)
  have hp : s.Perm (Nat.digits 10 n) := List.mergeSort_perm _ _
  have hmem := hp.mem_iff.mpr hd
  have hne := List.ne_nil_of_mem hmem
  have hsort : s.Pairwise (fun a b => b ≤ a) :=
    List.pairwise_mergeSort' (· ≥ ·) _
  have hlast : s.getLast hne ≤ d := hsort.rel_getLast hmem
  have hb := Nat.ofDigits_lt_base_pow_length (l := s.dropLast) (by decide : 1 < 10)
    (fun _ hx => Nat.digits_lt_base (by decide) (hp.mem_iff.mp (List.dropLast_subset _ hx)))
  have hlen' : s.dropLast.length ≤ k := by
    rw [List.length_dropLast, hp.length_eq]; omega
  change Nat.ofDigits 10 s < _
  calc
    Nat.ofDigits 10 s = Nat.ofDigits 10 s.dropLast + 10 ^ s.dropLast.length * s.getLast hne := by
      conv_lhs => rw [← List.dropLast_append_getLast hne, Nat.ofDigits_append, Nat.ofDigits_singleton]
    _ < (s.getLast hne + 1) * 10 ^ s.dropLast.length := by nlinarith
    _ ≤ (d + 1) * 10 ^ k :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) hlen')

private lemma decimal_digit_mem (n k : ℕ) (h : 10 ^ k ≤ n) :
    n / 10 ^ k % 10 ∈ Nat.digits 10 n := by
  have hi := (Nat.lt_digits_length_iff (by decide : 1 < 10) n).2 h
  rw [← Nat.getD_digits n k (by decide : 2 ≤ 10), List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi]
  exact List.getElem_mem hi

private lemma one_at_top (n k : ℕ) (lo : 10 ^ k ≤ n) (hi : n < 2 * 10 ^ k) :
    n / 10 ^ k = 1 :=
  Nat.div_eq_of_lt_le (by simpa using lo) (by simpa using hi)

private lemma sorted_below_twice (n k : ℕ) (h : n < 2 * 10 ^ k) :
    (Nat.ofDigits 10 ((Nat.digits 10 n).mergeSort fun a b => decide (b ≤ a))) < 2 * 10 ^ k := by
  by_cases lo : n < 10 ^ k
  · have := sorted_bound n k lo
    omega
  have top := decimal_digit_mem n k (by omega)
  rw [one_at_top n k (by omega) h] at top
  have size : n < 10 ^ (k + 1) := by rw [pow_succ]; omega
  exact sorted_bound_digit n k 1 top ((Nat.digits_length_le_iff (by decide) n).2 size)

private lemma first_step_bound (n : ℕ) : rats n < 2 * 10 ^ (Nat.digits 10 n).length := by
  apply sorted_below_twice
  have h := reverse_bound n
  have h' := Nat.lt_base_pow_length_digits (m := n) (by decide : 1 < 10)
  omega

private lemma reverse_units (n k : ℕ) (hn : (Nat.digits 10 n).length = k + 1)
    (lo : 10 ^ k ≤ n) (hi : n < 2 * 10 ^ k) : (Nat.ofDigits 10 (Nat.digits 10 n).reverse) % 10 = 1 := by
  have hne : Nat.digits 10 n ≠ [] := by intro e; simp [e] at hn
  have hk : k < (Nat.digits 10 n).length := by omega
  have hd := Nat.getD_digits n k (by decide : 2 ≤ 10)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, one_at_top n k lo hi] at hd
  have hlast : (Nat.digits 10 n).getLast hne = 1 := by
    simpa [List.getLast_eq_getElem, hn] using hd
  change Nat.ofDigits 10 (Nat.digits 10 n).reverse % 10 = 1
  conv_lhs => rw [← List.dropLast_append_getLast hne, List.reverse_append]
  simp [Nat.ofDigits_cons, hlast]

private lemma reverse_leading (n k : ℕ) (hn : (Nat.digits 10 n).length = k + 1)
    (hpos : n ≠ 0) (hsmall : n % 10 ≤ 8) : (Nat.ofDigits 10 (Nat.digits 10 n).reverse) < 9 * 10 ^ k := by
  have hcons := Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hpos
  have hlen : (Nat.digits 10 (n / 10)).length = k := by
    rw [hcons, List.length_cons] at hn
    omega
  have hb := reverse_bound (n / 10)
  change Nat.ofDigits 10 (Nat.digits 10 (n / 10)).reverse < _ at hb
  rw [hlen] at hb
  change Nat.ofDigits 10 (Nat.digits 10 n).reverse < _
  rw [hcons, Nat.ofDigits_reverse_cons, hlen]
  have := Nat.mul_le_mul_left (10 ^ k) hsmall
  omega

/-- When a number starts with 1, overflowing after reversal and addition forces a zero.
If it ends with 9 the units digit vanishes. Otherwise an overflowing sum starts with 10. -/
private lemma no_gain_after_one (n k : ℕ) (lo : 10 ^ k ≤ n) (hi : n < 2 * 10 ^ k) :
    rats n < 10 ^ (k + 1) := by
  have Mpos : 0 < (10 : ℕ) ^ k := by positivity
  have upper : n < 10 ^ (k + 1) := by rw [pow_succ]; omega
  have len : (Nat.digits 10 n).length = k + 1 := by
    have := (Nat.digits_length_le_iff (by decide : 1 < 10) n).2 upper
    have := (Nat.lt_digits_length_iff (by decide : 1 < 10) n).2 lo
    omega
  let s := n + (Nat.ofDigits 10 (Nat.digits 10 n).reverse)
  change (Nat.ofDigits 10 ((Nat.digits 10 s).mergeSort fun a b => decide (b ≤ a))) < _
  by_cases hs : s < 10 ^ (k + 1)
  · exact sorted_bound s _ hs
  have big : 10 ^ (k + 1) ≤ s := by omega
  have Mle : 10 ^ k ≤ s := by rw [pow_succ] at big; omega
  have hsLen : (Nat.digits 10 s).length ≤ k + 1 + 1 := by
    apply (Nat.digits_length_le_iff (by decide : 1 < 10) s).2
    have hr := reverse_bound n
    rw [len] at hr
    dsimp [s]
    rw [pow_succ, pow_succ] at *
    omega
  have hz : 0 ∈ Nat.digits 10 s := by
    by_cases h9 : n % 10 = 9
    · have unit := decimal_digit_mem s 0 (by norm_num; omega)
      have hmod : s % 10 = 0 := by
        dsimp [s]
        rw [Nat.add_mod, h9, reverse_units n k len lo hi]
      simpa [hmod] using unit
    · have hr := reverse_leading n k len (by omega) (by omega)
      have div : s / 10 ^ k = 10 := Nat.div_eq_of_lt_le
        (by simpa [pow_succ, Nat.mul_comm] using big)
        (by dsimp [s]; omega)
      have hd := decimal_digit_mem s k Mle
      simpa [div] using hd
  simpa using sorted_bound_digit s (k + 1) 0 hz hsLen

/-- Two RATS steps add at most one decimal digit, for an arbitrary input. -/
theorem two_step_digit_bound (n : ℕ) :
    (Nat.digits 10 (rats (rats n))).length ≤ (Nat.digits 10 n).length + 1 := by
  let k := (Nat.digits 10 n).length
  have h := first_step_bound n
  apply (Nat.digits_length_le_iff (by decide : 1 < 10) _).2
  by_cases hy : rats n < 10 ^ k
  · have hylen := (Nat.digits_length_le_iff (by decide : 1 < 10) _).2 hy
    have h2 := first_step_bound (rats n)
    have hle := Nat.pow_le_pow_right (n := 10) (by decide) hylen
    change rats (rats n) < 10 ^ (k + 1)
    rw [pow_succ]
    omega
  · exact no_gain_after_one (rats n) k (by omega) h


/-- A bounded shortfall forces a tail on which every increment is maximal. -/
private lemma eventually_gain (d : ℕ → ℕ) (hstep : ∀ k, d (k + 1) ≤ d k + 1)
    (C : ℕ) (hC : ∀ k, k ≤ d k + C) :
    ∃ N, ∀ k ≥ N, d (k + 1) = d k + 1 := by
  classical
  let f := fun k => d k + C - k
  have hanti : Antitone f := antitone_nat_of_succ_le fun k => by
    dsimp [f]
    have := hstep k
    omega
  have hex : ∃ v : ℕ, ∃ k, f k = v := ⟨_, 0, rfl⟩
  obtain ⟨N, hN⟩ := Nat.find_spec hex
  have stationary : ∀ k ≥ N, f k = f N := by
    intro k hk
    exact Nat.le_antisymm (hanti hk) (hN ▸ Nat.find_min' hex ⟨k, rfl⟩)
  refine ⟨N, fun k hk => ?_⟩
  have hsame := (stationary (k + 1) (by omega)).trans (stationary k hk).symm
  dsimp [f] at hsame
  have := hC (k + 1)
  have := hC k
  omega

private lemma repeat_of_collision {n i j : ℕ} (hij : i < j)
    (heq : (rats^[i]) n = (rats^[j]) n) :
    ∃ k p : ℕ, 0 < p ∧ (rats^[k + p]) n = (rats^[k]) n := by
  exact ⟨i, j - i, by omega, by rw [show i + (j - i) = j by omega]; exact heq.symm⟩

/-- Along an escaping even subsequence, the shortfall from one new digit per pair
of steps is bounded. Here escape means eventually exceeding every length. -/
def H1 : Prop := ∀ n : ℕ, 0 < n →
    (∀ B : ℕ, ∃ K : ℕ, ∀ k ≥ K, B ≤ (Nat.digits 10 ((rats^[2 * k]) n)).length) →
    ∃ C : ℕ, ∀ k : ℕ, k ≤ (Nat.digits 10 ((rats^[2 * k]) n)).length + C

/-- Classify the trajectories that gain one digit in every pair of steps. -/
def H2 : Prop := ∀ n : ℕ,
    (∀ k : ℕ, (Nat.digits 10 ((rats^[2 * (k + 1)]) n)).length =
      (Nat.digits 10 ((rats^[2 * k]) n)).length + 1) →
    ∃ k j : ℕ, (rats^[k]) n = (rats^[j]) 12334444

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a164338.main := by
  intro h1 h2 n hn
  by_cases cycle : ∃ k p : ℕ, 0 < p ∧ (rats^[k + p]) n = (rats^[k]) n
  · exact Or.inl cycle
  right
  let x := fun k : ℕ => (rats^[2 * k]) n
  let d := fun k : ℕ => (Nat.digits 10 (x k)).length
  have inj : Function.Injective x := by
    intro i j heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact cycle (repeat_of_collision (by omega : 2 * i < 2 * j) heq)
    · exact cycle (repeat_of_collision (by omega : 2 * j < 2 * i) heq.symm)
  have tend : Filter.Tendsto x Filter.atTop Filter.atTop := by
    simpa only [Nat.cofinite_eq_atTop] using inj.tendsto_cofinite
  have escape : ∀ B : ℕ, ∃ K : ℕ, ∀ k ≥ K, B ≤ d k := by
    intro B
    obtain ⟨K, hK⟩ := Filter.tendsto_atTop_atTop.mp tend (10 ^ B)
    exact ⟨K, fun k hk => ((Nat.lt_digits_length_iff (by decide : 1 < 10) (x k)).2 (hK k hk)).le⟩
  obtain ⟨C, hC⟩ := h1 n hn escape
  have hstep (k : ℕ) : d (k + 1) ≤ d k + 1 := by
    dsimp [d, x]
    rw [show 2 * (k + 1) = 2 + 2 * k by omega, Function.iterate_add_apply]
    exact two_step_digit_bound _
  obtain ⟨N, hN⟩ := eventually_gain d hstep C hC
  have shift (k : ℕ) : (rats^[2 * k]) (x N) = x (k + N) := by
    simp only [x, Nat.mul_add, Function.iterate_add_apply]
  have maximal (k : ℕ) : (Nat.digits 10 ((rats^[2 * (k + 1)]) (x N))).length =
      (Nat.digits 10 ((rats^[2 * k]) (x N))).length + 1 := by
    rw [shift, shift, show k + 1 + N = (k + N) + 1 by omega]
    exact hN (k + N) (by omega)
  obtain ⟨k, j, h⟩ := h2 (x N) maximal
  exact ⟨k + 2 * N, j, by rwa [Function.iterate_add_apply]⟩

end OMA.R_oeis_a164338_R3
