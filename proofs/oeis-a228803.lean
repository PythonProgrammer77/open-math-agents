import OMAStatements.S_oeis_a228803
import Mathlib

-- Credit: @PythonProgrammer77
open OMA.S_oeis_a228803

private theorem bounds (w : List Bool) :
    0 < (continuants w).1 ∧ (continuants w).2 ≤ (continuants w).1 ∧
    w.length + 1 ≤ (continuants w).1 + (continuants w).2 ∧
    Nat.Coprime (continuants w).1 (continuants w).2 := by
  induction w with
  | nil => decide
  | cons b w ih =>
    generalize h : continuants w = pq at ih
    obtain ⟨p,q⟩ := pq
    rcases ih with ⟨hp,hqp,hlen,hcop⟩
    simp only [continuants, h, List.length_cons]
    refine ⟨?_, ?_, ?_, by simpa using hcop.symm⟩ <;> cases b <;> simp [digit] <;> omega

private theorem tail_ratio (w : List Bool) :
    tail w = ((continuants w).2 : ℚ) / (continuants w).1 := by
  induction w with
  | nil => simp [tail, continuants]
  | cons b w ih =>
    generalize h : continuants w = pq at ih ⊢
    obtain ⟨p,q⟩ := pq
    have hp := (bounds w).1
    rw [h] at hp
    have hpn : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
    simp only [tail, ih, continuants, h, Nat.cast_add, Nat.cast_mul]
    rw [show (digit b : ℚ) + q / p = ((digit b : ℚ) * p + q) / p by field_simp,
      inv_div]

private theorem denominator (b : Bool) (w : List Bool) : (value b w).den = (continuants w).1 := by
  obtain ⟨hp, _, _, hcop⟩ := bounds w
  generalize h : continuants w = pq at hp hcop ⊢
  obtain ⟨p,q⟩ := pq
  have hpn : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have hc : Nat.Coprime p (digit b * p + q) := by simpa using hcop
  have hv : value b w = mkRat (↑(digit b * p + q) : ℤ) p := by
    simp only [value, tail_ratio, h, Rat.mkRat_eq_div]
    push_cast
    field_simp
  rw [hv, Rat.den_mkRat, if_neg hp.ne']
  change p / p.gcd (digit b * p + q) = p
  rw [hc.gcd_eq_one, Nat.div_one]

private theorem word_of_accepts (p q : ℕ) (ha : accepts p q = true) :
    ∃ w, continuants w = (p,q) := by
  by_cases hz : q = 0
  · subst q
    simp [accepts] at ha
    subst p
    exact ⟨[], rfl⟩
  by_cases hq : q ≤ p
  · rw [accepts, if_neg hz, if_pos hq, Bool.or_eq_true] at ha
    rcases ha with h | h
    · obtain ⟨w, hw⟩ := word_of_accepts q (p-q) h
      exact ⟨false :: w, by simp [continuants, hw, digit]; omega⟩
    · split at h
      next h₂ =>
        obtain ⟨w, hw⟩ := word_of_accepts q (p-2*q) h
        exact ⟨true :: w, by simp [continuants, hw, digit]; omega⟩
      next => contradiction
  · simp [accepts, hz, hq] at ha
termination_by p+q
decreasing_by all_goals omega

private theorem accepts_word (w : List Bool) :
    accepts (continuants w).1 (continuants w).2 = true := by
  induction w with
  | nil => simp [continuants, accepts]
  | cons b w ih =>
    have hp := (bounds w).1
    generalize h : continuants w = pq at ih hp ⊢
    obtain ⟨p,q⟩ := pq
    change 0 < p at hp
    change accepts p q = true at ih
    cases b
    · change accepts (continuants (false :: w)).1 (continuants (false :: w)).2 = true
      simp only [continuants, h, digit, Bool.false_eq_true, if_false, one_mul]
      rw [accepts, if_neg hp.ne', if_pos (by omega)]
      simp [ih]
    · change accepts (continuants (true :: w)).1 (continuants (true :: w)).2 = true
      simp only [continuants, h, digit, if_true]
      rw [accepts, if_neg hp.ne', if_pos (by omega), if_pos (by omega)]
      simp [ih]

private theorem membership (d : ℕ) : hasDenominator d = true ↔ IsDenominator d := by
  simp only [hasDenominator, List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨q, _, ha⟩
    obtain ⟨w, hw⟩ := word_of_accepts d q ha
    exact ⟨false, w, by rw [denominator, hw]⟩
  · rintro ⟨b, w, hw⟩
    rw [denominator] at hw
    subst d
    exact ⟨(continuants w).2, by have := (bounds w).2.1; omega, accepts_word w⟩

private theorem ones (k : ℕ) :
    continuants (List.replicate k false) = (Nat.fib (k+1), Nat.fib k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [List.replicate_succ]
    simp only [continuants, ih, digit, Bool.false_eq_true, if_false, one_mul]
    rw [Nat.fib_add_two]
    simp [Nat.add_comm]

private theorem all_denominators_infinite : (Set.ofPred IsDenominator).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro x
  refine ⟨Nat.fib (x+5), ?_, ?_⟩
  · exact ⟨false, List.replicate (x+4) false, by rw [denominator, ones]⟩
  · have := Nat.le_fib_self (n := x+5) (by omega)
    omega

namespace OMA.S_oeis_a228803

/-- Each pair records a denominator missed by the 1000-row table and one
word of continued-fraction digits after the initial integer part 1. -/
def tableWitnesses : List (ℕ × ℕ) :=
  [(720, 1211111111121),
   (1024, 1212111111121),
   (1039, 1211121111121),
   (1044, 1211112111121),
   (1089, 1221111111121),
   (1199, 12121111111111),
   (1212, 12111111112111),
   (1217, 12111211111111),
   (1219, 12111111211111),
   (1220, 12111112111111),
   (1221, 12111121111111),
   (1228, 12112111111111),
   (1241, 12111111111211),
   (1275, 12211111111111),
   (1364, 121111111111111),
   (1419, 111211111111111),
   (1428, 111111121111111),
   (1429, 111111211111111),
   (1479, 1211121211121),
   (1525, 1211211121121),
   (1561, 1211122111121),
   (1571, 1211221111121),
   (1573, 1221111211121),
   (1575, 1221112111121),
   (1582, 1221121111121),
   (1586, 1221111121121),
   (1621, 1222111111121),
   (1697, 12112111111121),
   (1724, 12121111112111),
   (1729, 12111111212111),
   (1739, 12121111121111),
   (1745, 12121121111111),
   (1752, 12111121112111),
   (1762, 12111211121111),
   (1763, 12111112112111),
   (1765, 12112111112111),
   (1769, 12111211211111),
   (1772, 12112111211111),
   (1783, 12112111121111),
   (1791, 12111211111211),
   (1792, 12111112111211),
   (1804, 12122111111111),
   (1805, 12111111211211),
   (1808, 12112111111211),
   (1825, 12212111111111),
   (1826, 12111221111111),
   (1828, 12111112211111),
   (1832, 12111122111111),
   (1833, 12211111112111),
   (1834, 12111111221111),
   (1840, 12112211111111),
   (1842, 12211121111111),
   (1850, 12211111121111),
   (1853, 12211211111111),
   (1856, 12111111112211),
   (1877, 12211111111211),
   (1885, 121111111111121),
   (1940, 121211111111111),
   (1969, 121112111111111),
   (1972, 121111111211111),
   (1975, 121111112111111),
   (1979, 121111111121111),
   (1987, 121121111111111),
   (2008, 121111111111211),
   (2024, 111212111111111),
   (2036, 111112121111111),
   (2040, 111111212111111),
   (2044, 111121211111111),
   (2049, 111211121111111),
   (2051, 111211111211111),
   (2056, 111211112111111),
   (2063, 122111111111111),
   (2065, 111211211111111),
   (2072, 111121111211111),
   (2075, 1212121211121),
   (2076, 112121111111111),
   (2083, 111121121111111),
   (2099, 112111211111111),
   (2101, 112111111211111),
   (2103, 112111112111111),
   (2104, 112111121111111),
   (2108, 112111111121111),
   (2138, 1212121121121),
   (2147, 111122111111111),
   (2150, 1211212121121)]

private def readTail (s : ℕ) : List Bool := (Nat.digits 10 s).reverse.map (· == 2)

theorem tableWitnesses_valid : ∀ z ∈ tableWitnesses, IsDenominator z.1 := by
  have h : tableWitnesses.all (fun z => (continuants (readTail z.2)).1 == z.1) = true := by
    decide
  intro z hz
  apply (fun he => ⟨false, readTail z.2, (denominator false _).trans he⟩ :
    (continuants (readTail z.2)).1 = z.1 → IsDenominator z.1)
  exact of_decide_eq_true (List.all_eq_true.mp h z hz)

end OMA.S_oeis_a228803

theorem OMA.solution : type_of% @OMA.S_oeis_a228803.main := by
  have hi := all_denominators_infinite
  have hz : Nat.nth IsDenominator 0 = 1 := by
    have hm : Nat.nth IsDenominator 0 ≤ 1 := by
      rw [Nat.nth_zero]
      exact Nat.sInf_le (show IsDenominator 1 from ⟨false, [], by rw [denominator]; rfl⟩)
    obtain ⟨b,w,hw⟩ := Nat.nth_mem_of_infinite hi 0
    have hp := Rat.den_pos (value b w)
    omega
  refine ⟨by simpa [a] using hz, ?_, ?_, membership, ?_⟩
  · simpa [a] using Nat.nth_strictMono hi
  · simpa [a] using Nat.range_nth_of_infinite hi
  · exact tableWitnesses_valid (720, 1211111111121) (by decide)
