import OMAStatements.S_oeis_a228804
import Mathlib

-- Credit: @PythonProgrammer77
open OMA.S_oeis_a228804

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

theorem OMA.solution : type_of% @OMA.S_oeis_a228804.main := by
  constructor
  · intro d hd
    constructor
    · intro hh w _
      simpa only [denominator] using hh.2 false w
    · intro hh
      refine ⟨hd, fun b w he => ?_⟩
      rw [denominator] at he
      obtain ⟨_, hqp, hlen, _⟩ := bounds w
      apply hh w (by omega) he
  · intro hh
    let w := [false,true] ++ List.replicate 11 false ++ [true,false]
    have hw : (continuants w).1 = 1885 := by decide
    exact hh.2 false w ((denominator false w).trans hw)
