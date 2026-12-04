import OMAReductions.R_oeis_a361534_R1
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
The greedy rule defining OEIS A361534 is due to David James Sycamore.
https://oeis.org/A361534

The latest term supplies a prime divisor. The candidate primes form a finite
set, so the minimum count and the greatest prime attaining it both exist.
A multiple larger than all the earlier terms guarantees that the least
unused multiple exists.
-/

namespace GreedyPrimeSequence

open OMA.S_oeis_a361534

private theorem chosen {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 1 < z) :
    ∃ p, IsChosenPrime x y z p := by
  classical
  let count := divisibilityCount x y z
  let primes := (Finset.range (max x (max y z) + 1)).filter
    (fun p => p.Prime ∧ 0 < count p)
  have mem {p : ℕ} (hp : p.Prime) (hc : 0 < count p) : p ∈ primes := by
    have hd : p ∣ x ∨ p ∣ y ∨ p ∣ z := by
      by_contra! h
      simp [count, divisibilityCount, h.1, h.2.1, h.2.2] at hc
    have bound : p ≤ max x (max y z) := by
      rcases hd with h | h | h
      · exact (Nat.le_of_dvd hx h).trans (le_max_left _ _)
      · exact (Nat.le_of_dvd hy h).trans ((le_max_left _ _).trans (le_max_right _ _))
      · exact (Nat.le_of_dvd (by omega) h).trans ((le_max_right _ _).trans (le_max_right _ _))
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, hc⟩
  obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd (show z ≠ 1 by omega)
  have hc : 0 < count r := by simp [count, divisibilityCount, hd]
  obtain ⟨q, hq, hmin⟩ := primes.exists_min_image count ⟨r, mem hr hc⟩
  let ties := primes.filter (fun p => count p = count q)
  have hties : ties.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨hq, rfl⟩⟩
  obtain ⟨p, hpt, hmax⟩ := ties.exists_max_image id hties
  obtain ⟨hpm, heq⟩ := Finset.mem_filter.mp hpt
  obtain ⟨_, hp, hpc⟩ := Finset.mem_filter.mp hpm
  refine ⟨p, hp, hpc, ?_⟩
  intro s hs hsc
  have hsm := mem hs hsc
  rcases (hmin s hsm).lt_or_eq with h | h
  · exact Or.inl (heq.trans_lt h)
  · exact Or.inr ⟨heq.trans h, hmax s (Finset.mem_filter.mpr ⟨hsm, h.symm⟩)⟩

private def Valid (x y z : ℕ) (used : Finset ℕ) (v : ℕ) : Prop :=
  ∃ p, IsChosenPrime x y z p ∧ IsLeast {w : ℕ | 0 < w ∧ p ∣ w ∧ w ∉ used} v

private theorem exists_next {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 1 < z)
    (used : Finset ℕ) : ∃ v, Valid x y z used v := by
  classical
  obtain ⟨p, hp⟩ := chosen hx hy hz
  have havail : ∃ w : ℕ, 0 < w ∧ p ∣ w ∧ w ∉ used := by
    let M := used.sup id + 1
    refine ⟨M * p, Nat.mul_pos (by dsimp [M]; omega) hp.1.pos, dvd_mul_left _ _, ?_⟩
    intro h
    have hle : M * p ≤ used.sup id := Finset.le_sup (f := id) h
    have hlower : M ≤ M * p := Nat.le_mul_of_pos_right M hp.1.pos
    dsimp [M] at hlower hle
    omega
  exact ⟨Nat.find havail, p, hp, Nat.find_spec havail, fun _ h => Nat.find_min' havail h⟩

private noncomputable def nextTerm (x y z : ℕ) (used : Finset ℕ) : ℕ := by
  classical
  exact if h : ∃ v, Valid x y z used v then h.choose else 2

private theorem nextTerm_large (x y z : ℕ) (used : Finset ℕ) :
    1 < nextTerm x y z used := by
  classical
  unfold nextTerm
  split
  next h =>
    obtain ⟨p, hp, hv⟩ := h.choose_spec
    exact hp.1.two_le.trans (Nat.le_of_dvd hv.1.1 hv.1.2.1)
  next => decide

private noncomputable def seq : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | n + 3 => nextTerm (seq n) (seq (n + 1)) (seq (n + 2))
      (Finset.univ.image fun j : Fin (n + 3) => seq j.val)
termination_by n => n
decreasing_by all_goals omega

private theorem large (n : ℕ) : 1 < seq (n + 1) := by
  match n with
  | 0 => rw [seq]; decide
  | 1 => rw [seq]; decide
  | k + 2 => rw [seq]; exact nextTerm_large _ _ _ _

private theorem positive (n : ℕ) : 0 < seq n := by
  cases n with
  | zero => rw [seq]; decide
  | succ k => exact lt_trans Nat.zero_lt_one (large k)

theorem exists_sequence : OMA.R_oeis_a361534_R1.H1 := by
  classical
  refine ⟨seq, seq.eq_1, seq.eq_2, seq.eq_3, ?_⟩
  intro n
  let used := Finset.univ.image fun j : Fin (n + 3) => seq j.val
  have h := exists_next (positive n) (positive (n + 1)) (large (n + 1)) used
  have valid : Valid (seq n) (seq (n + 1)) (seq (n + 2)) used (seq (n + 3)) := by
    rw [seq]
    simpa [nextTerm, used, h] using h.choose_spec
  obtain ⟨p, hp, hv⟩ := valid
  refine ⟨p, hp, ?_⟩
  have unused (w : ℕ) : w ∉ used ↔ ∀ j < n + 3, seq j ≠ w := by
    simp [used, Fin.forall_iff]
  simpa only [unused] using hv

end GreedyPrimeSequence

theorem OMA.solution : OMA.R_oeis_a361534_R1.H1 :=
  GreedyPrimeSequence.exists_sequence
