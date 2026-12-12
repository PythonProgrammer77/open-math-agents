import Integer
import OMAReductions.R_oeis_a152763_R1_H1_R1
namespace CatalanGap
open Finset OMA.S_oeis_a152763 OMA.R_oeis_a152763_R1 OMA.R_oeis_a152763_R1_H1_R1

lemma double_carry {n q : ℕ} (hq : 0 < q) :
    q ≤ 2*(n%q) ↔ (2*n/q)%2=1 := by
  have rem := Nat.mod_lt n hq
  have dec : 2*n = 2*(n%q)+q*(2*(n/q)) := by
    have e := congrArg (2*·) (Nat.mod_add_div n q)
    calc _ = 2*(n%q+q*(n/q)) := e.symm
         _ = _ := by ring
  rw [dec, Nat.add_mul_div_left _ _ hq]
  by_cases h : q ≤ 2*(n%q)
  · have one : 2*(n%q)/q=1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [one]; omega
  · rw [Nat.div_eq_of_lt (by omega : 2*(n%q)<q)]; omega

def carries (M p : ℕ) : ℕ :=
  ((Ico 1 (Nat.log p (M-1)+1)).filter (fun i => ((M-1)/p^i)%2=1)).card

theorem carry_valuation {k p : ℕ} (hk : 3≤k) (hp : p ∈ (2^(k+1)-3).primeFactors) :
    (catalan (2^k-2)/2^(k-1)).factorization p = carries (2^(k+1)-3) p := by
  let n := 2^k-2
  have big : 2^3 ≤ 2^k := Nat.pow_le_pow_right (by decide) hk
  have link : 2^(k+1)-3=2*n+1 := by dsimp [n]; rw [pow_succ]; omega
  obtain ⟨d,_,hd,_⟩ := normalized k hk
  have pr := Nat.prime_of_mem_primeFactors hp
  have dvd := Nat.dvd_of_mem_primeFactors hp
  rw [link] at dvd
  rw [normalized_factorization_eq_carries pr dvd (show 2^(k-1) ∣ catalan n from ⟨d,hd⟩)]
  unfold carries
  rw [link, show 2*n+1-1=n+n by omega]
  congr 1
  apply Finset.filter_congr
  intro i _
  simpa only [two_mul n] using (double_carry (n:=n) (pow_pos pr.pos i))

/-- This certifies the original inequality using only the multiplier's digits
and prime factors, with no Catalan-number computation or real arithmetic. -/
theorem from_digit_test {k : ℕ} (hk : 3≤k)
    (all : ∀ p ∈ (2^(k+1)-3).primeFactors,
      (2^(k+1)-3)^100 < p^(69*(Nat.log 2 k)*(carries (2^(k+1)-3) p+1))) :
    a (2^k-1)<a (2^k-2) := by
  by_contra fail
  obtain ⟨p,hp,z⟩ := integer_sparse hk fail
  rw [carry_valuation hk hp] at z
  exact (all p hp).not_ge z
#print axioms carry_valuation
#print axioms from_digit_test
end CatalanGap
