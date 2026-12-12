import OMAReductions.R_oeis_a152763_R1
namespace CatalanGap
open OMA.R_oeis_a152763_R1
open OMA.S_oeis_a152763

theorem submult (m n : ℕ) : (m*n).divisors.card ≤ m.divisors.card*n.divisors.card := by
  rw [Nat.divisors_mul]; exact Finset.card_mul_le

theorem list_bounds (b : ℕ) (l : List ℕ) (hl : ∀ p ∈ l, p.Prime ∧ b≤p) :
    l.prod.divisors.card ≤ 2^l.length ∧ b^l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons p tl ih =>
    have h := hl p (List.mem_cons_self ..)
    obtain ⟨hc,hm⟩ := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
    have cp : p.divisors.card=2 := by
      rw [Nat.Prime.divisors h.1]; simp [h.1.ne_one.symm]
    simp only [List.prod_cons,List.length_cons,pow_succ]
    constructor
    · calc _ ≤ p.divisors.card*tl.prod.divisors.card := submult _ _
           _ ≤ 2 * 2^tl.length := by rw [cp];exact Nat.mul_le_mul_left _ hc
           _ = _ := Nat.mul_comm ..
    · rw [Nat.mul_comm]; exact Nat.mul_le_mul h.2 hm

/-- Only a lower bound on each prime in the remaining factor is needed. -/
theorem rough_divisors {B b s : ℕ} (pos : B≠0) (bp : 1 ≤ b)
    (rough : ∀ p ∈ B.primeFactorsList, b≤p) (small : B<b^s) :
    B.divisors.card ≤ 2^(s-1) := by
  have h := list_bounds b B.primeFactorsList (fun p hp => ⟨Nat.prime_of_mem_primeFactorsList hp,rough p hp⟩)
  rw [Nat.prod_primeFactorsList pos] at h
  have lt : B.primeFactorsList.length < s := by
    by_contra! he
    exact small.not_ge ((Nat.pow_le_pow_right bp he).trans h.2)
  exact h.1.trans (Nat.pow_le_pow_right (by decide) (by omega))

/-- A partial multiplier and a size budget for the unfactored remainder imply
the exact strict inequality of adjacent Catalan divisor counts. -/
theorem upper {k A B b s : ℕ} (hk : 3 ≤ k) (split : 2^(k+1)-3=A*B)
    (pos : B≠0) (bp : 1 ≤ b) (rough : ∀ p ∈ B.primeFactorsList, b≤p) (small : B<b^s)
    (budget : ∀ d : ℕ, catalan (2^k-2)=2^(k-1)*d →
      2^(s-1)*(A*d).divisors.card < k*d.divisors.card) :
    a (2^k-1)<a (2^k-2) := by
  obtain ⟨d,od,e,f⟩ := normalized k hk
  unfold a
  rw [e,f,((Nat.coprime_two_left.mpr od).pow_left (k-1)).card_divisors_mul]
  rw [← ArithmeticFunction.sigma_zero_apply (2^(k-1)),
    ArithmeticFunction.sigma_zero_apply_prime_pow Nat.prime_two,Nat.sub_add_cancel (by omega)]
  rw [split,show A*B*d=B*(A*d) by ring]
  exact (submult _ _).trans_lt ((Nat.mul_le_mul_right _ (rough_divisors pos bp rough small)).trans_lt (budget d e))

#print axioms rough_divisors
#print axioms upper
end CatalanGap
