import Powers233

/-! The input-independent test removes cubes and exponents at least five.
A congruence automatically rules out even exponents. -/
namespace Sun233.Large

def exceptional (P B k : ℕ) : Prop :=
  (∃ a p : ℕ, 0 < a ∧ p.Prime ∧ P < p ∧ p ∣ k ∧ p-1 ∣ (a-1)^3+1 ∧
       (a*p-1)^3 ≤ B ∧ k ∣ (a*p-1)^3+1) ∨
  (∃ x r : ℕ, 2 ≤ x ∧ 5 ≤ r ∧ r ≤ Nat.log 2 B ∧ x^r ≤ B ∧ k ∣ x^r+1)

theorem cover {k m p P B x r : ℕ} (hp : p.Prime) (hpP : P < p) (hr : p % 3 = 2) (h4 : 4 ∣ p-1)
    (hk : 0 < k) (hm : 0 < m) (hd : p ∣ k) (hb : value k m ≤ B)
    (hx : 2 ≤ x) (he : 2 ≤ r) (hf : value k m = x^r) : exceptional P B k := by
  by_cases hl : 5 ≤ r
  · have hu := index_dvd hk hm
    rw [hf] at hu hb
    exact Or.inr ⟨x,r,hx,hl,Nat.le_log_of_pow_le (by decide)
      ((Nat.pow_le_pow_left hx r).trans hb),hb,hu⟩
  have n2 := no_even hp hk hm hd h4 x 1
  have n4 := no_even hp hk hm hd h4 x 2
  have hr3 : r = 3 := by
    rcases (by omega : r = 2 ∨ r = 3 ∨ r = 4) with h|h|h
    · subst r; exact (n2 hf).elim
    · exact h
    · subst r; exact (n4 hf).elim
  subst r
  obtain ⟨a,ha,heq,hpred,hdv⟩ := cube_envelope hp hr hk hm hd hf
  have hh : a*p-1=x := by omega
  exact Or.inl ⟨a,p,ha,hp,hpP,hd,hpred,by rw [hh,←hf]; exact hb,by rw [hh]; exact hdv⟩

theorem detector {k m p P B : ℕ} (hp : p.Prime) (hpP : P < p) (hr : p%3 = 2) (h4 : 4 ∣ p-1)
    (hk : 0 < k) (hm : 0 < m) (hd : p ∣ k) (hb : value k m ≤ B)
    (hgood : ¬exceptional P B k) :
    0 < ArithmeticFunction.vonMangoldt (value k m) ↔ (value k m).Prime := by
  rw [ArithmeticFunction.vonMangoldt_pos_iff]
  refine ⟨?_, Nat.Prime.isPrimePow⟩
  intro h
  obtain ⟨x,r,hx,hr',he⟩ := (isPrimePow_nat_iff _).mp h
  by_cases h1 : r = 1
  · rwa [← he,h1,pow_one]
  exact (hgood (cover hp hpP hr h4 hk hm hd hb hx.two_le (by omega) he.symm)).elim

theorem size_bound {N n k : ℕ} (hn : n ≤ (N+1)^2) (hk : k^2 < n) :
    value k (n-k^2) ≤ (N+1)^4 := by
  unfold value
  apply (Nat.sub_le _ 1).trans
  rw [show (N+1)^4 = (N+1)^2*(N+1)^2 by ring]
  exact Nat.mul_le_mul ((Nat.totient_le _).trans (hk.le.trans hn))
    ((Nat.totient_le _).trans ((Nat.sub_le _ _).trans hn))

theorem clean_sum {N n P : ℕ} (I : Finset ℕ) (hn : n ≤ (N+1)^2)
    (h : ∀ k ∈ I, 0 < k ∧ k^2 < n ∧ ¬exceptional P ((N+1)^4) k ∧
      ∃ p : ℕ, p.Prime ∧ P < p ∧ p%12 = 5 ∧ p ∣ k) :
    (0 < ∑ k ∈ I, ArithmeticFunction.vonMangoldt (value k (n-k^2))) ↔
       ∃ k ∈ I, (value k (n-k^2)).Prime := by
  have hh (k : ℕ) (hk : k ∈ I) : 0 < ArithmeticFunction.vonMangoldt (value k (n-k^2)) ↔
        (value k (n-k^2)).Prime := by
    obtain ⟨h0,h1,he,p,hp,hpP,hr,hd⟩ := h k hk
    exact detector hp hpP (by omega) (by omega) h0 (by omega) hd (size_bound hn h1) he
  have h0 (k : ℕ) (_ : k ∈ I) : 0 ≤ ArithmeticFunction.vonMangoldt (value k (n-k^2)) :=
    ArithmeticFunction.vonMangoldt_nonneg
  rw [Finset.sum_pos_iff_of_nonneg h0]
  exact exists_congr fun k => and_congr_right (hh k)

end Sun233.Large
#print axioms Sun233.Large.clean_sum
