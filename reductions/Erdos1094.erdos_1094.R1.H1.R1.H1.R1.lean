import OMAReductions.R_Erdos1094_erdos_1094_R1_H1_R1

-- Credit: @PythonProgrammer77

/-! Write n = kq+r. An exception in the range n≥k² must have q dividing
entry r of Pascal row k-1. At each position the gcd with the marked
coefficient removes a known part of the numerator term. The remaining
cofactor is either one or a single prime greater than q. -/

namespace OMA.R_Erdos1094_erdos_1094_R1_H1_R1_H1_R1

/-- Exact criterion involving neither the value nor the factorization of
the large binomial coefficient on the right side of the equivalence. -/
def H1 : Prop := ∀ n k : ℕ, 0<k → 2*k≤n → k*k≤n →
    let q := n/k
    let G := fun i => (n-i).gcd (k * (k-1).choose i)
    let L := fun i => (n-i)/G i
    q < (n.choose k).minFac ↔ q ∣ (k-1).choose (n%k) ∧
      (∏ i ∈ Finset.range k, G i) = k.factorial ∧
      ∀ i < k, L i = 1 ∨ (L i).Prime ∧ q < L i

/-- For each width the possible quotients belong to the positive divisors
of one Pascal entry per residue. The remaining question is a uniform bound
on widths surviving the factorial and cofactor tests. -/
def H2 : Prop := ∃ K : ℕ, ∀ k r : ℕ, 0<k → r<k →
    ∀ q ∈ ((k-1).choose r).divisors, k≤q →
    let n := k*q+r
    let G := fun i => (n-i).gcd (k * (k-1).choose i)
    let L := fun i => (n-i)/G i
    2*k≤n → (∏ i ∈ Finset.range k, G i) = k.factorial →
      (∀ i < k, L i = 1 ∨ (L i).Prime ∧ q < L i) → k≤K

theorem main : H1 → H2 → OMA.R_Erdos1094_erdos_1094_R1_H1_R1.H1 := by
  intro criterion bounds
  obtain ⟨K,hK⟩ := bounds
  refine ⟨K,?_⟩
  intro n k hk h2 hsq hmin
  have hq := (Nat.le_div_iff_mul_le hk).mpr hsq
  obtain ⟨hdiv,he,hp⟩ := (criterion n k hk h2 hsq).mp
    ((le_max_left (n/k) k).trans_lt hmin)
  have hr := Nat.mod_lt n hk
  have hpos := Nat.choose_pos (show n%k≤k-1 by omega)
  have h := hK k (n%k) hk hr (n/k) (Nat.mem_divisors.mpr ⟨hdiv,hpos.ne'⟩) hq
  dsimp only at h
  rw [Nat.div_add_mod] at h
  exact h h2 he hp

end OMA.R_Erdos1094_erdos_1094_R1_H1_R1_H1_R1
