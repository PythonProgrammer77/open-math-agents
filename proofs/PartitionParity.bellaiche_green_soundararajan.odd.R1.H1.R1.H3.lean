import OMAReductions.R_PartitionParity_bellaiche_green_soundararajan_odd_R1_H1_R1

/-!
Squarefree discriminants in the progression 23 modulo 24. This is the
elementary density input in the project reduction of the partition parity
bound from Q.-Y. Zheng's appendix to Ono and Swaminathan (arXiv:2509.09553).
For the classical distribution of squarefree integers in arithmetic
progressions, see K. Prachar, Monatsh. Math. 62 (1958), 173–176.

The bound below uses only integer division and holds for every K ≥ 1024.
AlbertYe2 recorded the same sieve argument and threshold in desk note 1046144.
-/

-- Credit: @PythonProgrammer77
-- uses note #1046144

open Finset

namespace DyadicSquarefree

/-- A residue class modulo q hits an interval of length K at most K/q + 1 times. -/
private theorem class_card {s : Finset ℕ} {a K q : ℕ}
    (within : s ⊆ Ico a (a+K))
    (congruent : ∀ x ∈ s, ∀ y ∈ s, x ≡ y [MOD q]) :
    s.card ≤ K / q + 1 := by
  rw [← card_range (K / q + 1)]
  apply card_le_card_of_injOn (fun k => (k-a)/q)
  · intro x hx
    obtain ⟨hx₁,hx₂⟩ := mem_Ico.mp (within hx)
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
  · intro x hx y hy he
    have hx₁ := (mem_Ico.mp (within hx)).1
    have hy₁ := (mem_Ico.mp (within hy)).1
    have hxy := congruent x hx y hy
    have rem : (x-a) % q = (y-a) % q := Nat.ModEq.add_right_cancel' a
      (by simpa [Nat.sub_add_cancel hx₁, Nat.sub_add_cancel hy₁] using hxy)
    have rep := Nat.mod_add_div (x-a) q
    change (x-a)/q = (y-a)/q at he
    rw [he, rem, Nat.mod_add_div] at rep
    omega

/-- Counting the floor terms by telescoping avoids real rounding errors. -/
private theorem floor_budget (K n : ℕ) :
    (∑ i ∈ range n, K / ((i+5)*(i+5))) + K / (n+4) ≤ K / 4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    let p := n+5
    have prod : K / (p*p) * p ≤ K / p := by
      rw [← Nat.div_div_eq_div_mul]
      exact Nat.div_mul_le_self _ _
    have hp : p = (n+4)+1 := rfl
    have split : K / (p*p) + K / p ≤ K / (n+4) := by
      apply (Nat.le_div_iff_mul_le (by omega)).mpr
      have h := Nat.div_mul_le_self K p
      nlinarith only [h, prod, hp, Nat.zero_le (K/(p*p))]
    rw [sum_range_succ]
    change (∑ i ∈ range n, K / ((i+5)*(i+5))) + K / (p*p) + K / p ≤ K / 4
    omega

private def excluded (K i : ℕ) : Finset ℕ :=
  (Ico K (2*K)).filter (fun k => (i+5).Prime ∧ (i+5)*(i+5) ∣ 24*k+23)

private theorem card_excluded (K i : ℕ) :
    (excluded K i).card ≤ K/((i+5)*(i+5))+1 := by
  apply class_card (a := K) (within := ?_)
  · intro x hx y hy
    obtain ⟨hp,hdx⟩ := (mem_filter.mp hx).2
    have hdy := (mem_filter.mp hy).2.2
    have cop : (i+5).Coprime 24 := by
      apply hp.coprime_iff_not_dvd.mpr
      intro hd
      have n2 : ¬ i+5 ∣ 2 := fun h => by
        have := Nat.le_of_dvd (by decide : 0 < 2) h
        omega
      have n3 : ¬ i+5 ∣ 3 := fun h => by
        have := Nat.le_of_dvd (by decide : 0 < 3) h
        omega
      change i+5 ∣ 2*(2*(2*3)) at hd
      simp only [hp.dvd_mul, n2, n3, or_self] at hd
    apply Nat.ModEq.cancel_left_of_coprime (cop.mul_left cop)
    exact Nat.ModEq.add_right_cancel' 23 (hdx.modEq_zero_nat.trans hdy.zero_modEq_nat)
  · intro k hk
    simpa [two_mul] using (mem_filter.mp hk).1

private theorem nonsquarefree_cover (K : ℕ) :
    (Ico K (2*K)).filter (fun k => ¬ Squarefree (24*k+23)) ⊆
      (range (48*K).sqrt).biUnion (excluded K) := by
  intro k hk
  obtain ⟨hk,hbad⟩ := mem_filter.mp hk
  rw [Nat.squarefree_iff_prime_squarefree] at hbad
  push Not at hbad
  obtain ⟨p,hp,hd⟩ := hbad
  have h5 : 5 ≤ p := by
    by_contra! hp5
    have := hp.two_le
    have : p=2 ∨ p=3 ∨ p=4 := by omega
    rcases this with rfl | rfl | rfl <;> omega
  have hs : p ≤ (48*K).sqrt := Nat.le_sqrt.mpr (by
    have := Nat.le_of_dvd (by omega : 0 < 24*k+23) hd
    have := (mem_Ico.mp hk).2
    omega)
  have e : p-5+5 = p := Nat.sub_add_cancel h5
  apply mem_biUnion.mpr
  refine ⟨p-5,mem_range.mpr (by omega),?_⟩
  apply mem_filter.mpr
  exact ⟨hk,by simpa only [e] using And.intro hp hd⟩

theorem half_squarefree {K : ℕ} (hK : 1024 ≤ K) :
    K ≤ 2*((Ico K (2*K)).filter (fun k => Squarefree (24*k+23))).card := by
  let M := (48*K).sqrt
  have sq : M*M ≤ 48*K := Nat.sqrt_le _
  have error : 4*M ≤ K := by
    by_cases small : M ≤ 192
    · omega
    · have h := Nat.mul_le_mul_left M (show 192 ≤ M by omega)
      nlinarith
  have bad : ((Ico K (2*K)).filter (fun k => ¬ Squarefree (24*k+23))).card ≤ K/4+M := by
    calc
      _ ≤ ((range M).biUnion (excluded K)).card := card_le_card (nonsquarefree_cover K)
      _ ≤ ∑ i ∈ range M, (excluded K i).card := card_biUnion_le
      _ ≤ ∑ i ∈ range M, (K/((i+5)*(i+5))+1) := sum_le_sum (fun i _ => card_excluded K i)
      _ ≤ K/4+M := by
        rw [sum_add_distrib]
        simp only [sum_const, card_range, smul_eq_mul, mul_one]
        exact Nat.add_le_add_right ((Nat.le_add_right _ _).trans (floor_budget K M)) M
  have part := card_filter_add_card_filter_not (s := Ico K (2*K)) (fun k => Squarefree (24*k+23))
  rw [Nat.card_Ico] at part
  omega

end DyadicSquarefree

theorem OMA.solution : OMA.R_PartitionParity_bellaiche_green_soundararajan_odd_R1_H1_R1.H3 :=
  ⟨1024, fun _ hK => DyadicSquarefree.half_squarefree hK⟩
