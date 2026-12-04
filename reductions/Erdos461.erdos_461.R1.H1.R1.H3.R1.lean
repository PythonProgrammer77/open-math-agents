import OMAReductions.R_Erdos461_erdos_461_R1_H1_R1

-- Reduction Erdos461.erdos_461.R1.H1.R1.H3.R1 of step Erdos461.erdos_461.R1.H1.R1.H3
-- Credit: @PythonProgrammer77

/-! Reduce the high-interval branch of the smooth-component problem to one
finite interval of starts at each length. The modulus is the product of the
lcm up to half the interval length and all primes below the cutoff. This
formalizes the residue argument documented by @LucasGenova and the
repeated-label observation of @MikhailLevit1987. -/

namespace OMA.R_Erdos461_erdos_461_R1_H1_R1_H3_R1

open Finset Filter Erdos461

def H1 : Prop :=
  ∀ t : ℕ, 3 ≤ t → ∀ n m : ℕ,
    Nat.ModEq ((Icc 1 ((t-1)/2)).lcm id * ∏ p ∈ Nat.primesBelow t, p) n m →
    f n t = f m t

def H2 : Prop :=
  ∃ K : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℕ in atTop, ∀ n : ℕ,
    t^K < n → n ≤ t^K + (Icc 1 ((t-1)/2)).lcm id * ∏ p ∈ Nat.primesBelow t, p →
    c * (t : ℝ) ≤ (f n t : ℝ)

theorem modulus_pos (t : ℕ) :
    0 < (Icc 1 ((t-1)/2)).lcm id * ∏ p ∈ Nat.primesBelow t, p := by
  apply Nat.mul_pos
  · apply Nat.pos_of_ne_zero
    exact lcm_ne_zero_iff.mpr (fun i hi => Nat.ne_of_gt (mem_Icc.mp hi).1)
  · exact prod_pos (fun p hp => (Nat.prime_of_mem_primesBelow hp).pos)

theorem main : H1 → H2 → OMA.R_Erdos461_erdos_461_R1_H1_R1.H3 := by
  rintro periodic ⟨K,c,hc,finite⟩
  refine ⟨K,c,hc,?_⟩
  filter_upwards [finite,eventually_ge_atTop (3 : ℕ)] with t bound ht
  intro n hn
  let L := (Icc 1 ((t-1)/2)).lcm id * ∏ p ∈ Nat.primesBelow t, p
  let a := t^K+1
  let r := a + (n-a)%L
  have hp : 0 < L := modulus_pos t
  have order : a ≤ n := hn
  have eq : a+(n-a)=n := by omega
  have congruence : Nat.ModEq L r n := by
    change Nat.ModEq L (a + (n-a)%L) n
    simpa only [eq] using (Nat.mod_modEq (n-a) L).add_left a
  have hmod := Nat.mod_lt (n-a) hp
  have above : t^K < r := by dsimp [r,a]; omega
  have below : r ≤ t^K+L := by dsimp only [r,a] at *; omega
  rw [←periodic t ht r n congruence]
  exact bound r above below

end OMA.R_Erdos461_erdos_461_R1_H1_R1_H3_R1
