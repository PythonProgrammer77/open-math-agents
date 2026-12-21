import Mathlib

/-! Incidence restrictions for a possible projective plane of order twelve. -/

open Configuration Finset
open scoped Classical

namespace OrderTwelve

variable {P L : Type} [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]

private noncomputable def lineSum (x : P → ℤ) (l : L) : ℤ :=
  ∑ p, if p ∈ l then x p else 0

private theorem through_point (h : ProjectivePlane.order P L = 12) (p : P) :
    (∑ l : L, if p ∈ l then (1 : ℤ) else 0) = 13 := by
  rw [Finset.sum_boole, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  change (lineCount L p : ℤ) = _
  rw [ProjectivePlane.lineCount_eq L p, h]
  norm_num

-- The common-line count is adapted from the Left to Solve Bruck–Ryser proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos723.erdos_723.variants.bruck_ryser.lean
private theorem common_lines (h : ProjectivePlane.order P L = 12) (p q : P) :
    (∑ l : L, if p ∈ l ∧ q ∈ l then (1 : ℤ) else 0) = if p = q then 13 else 1 := by
  by_cases hpq : p = q
  · subst q
    simpa using through_point h p
  · obtain ⟨l₀, hl₀, unique⟩ := HasLines.existsUnique_line P L p q hpq
    have eqn (l : L) : (p ∈ l ∧ q ∈ l) ↔ l = l₀ := ⟨unique l, fun e => e ▸ hl₀⟩
    simp [eqn, hpq]

omit [ProjectivePlane P L] in
private theorem incidence_pairing (x : P → ℤ) (y : L → ℤ) :
    (∑ l, lineSum x l * y l) = ∑ p, x p * ∑ l, if p ∈ l then y l else 0 := by
  simp only [lineSum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [ite_mul, mul_ite]

private theorem pencil (h : ProjectivePlane.order P L = 12) (x : P → ℤ) (p : P) :
    (∑ l : L, if p ∈ l then lineSum x l else 0) = (∑ q, x q) + 12 * x p := by
  have expand (l : L) : (if p ∈ l then lineSum x l else 0) =
      ∑ q, (if p ∈ l ∧ q ∈ l then (1 : ℤ) else 0) * x q := by
    by_cases hp : p ∈ l <;> simp [hp, lineSum, ite_mul]
  have splitTerm (q : P) : (if p = q then (13 : ℤ) else 1) * x q =
      x q + (if p = q then 12 * x p else 0) := by
    by_cases he : p = q
    · subst q; simp; ring
    · simp [he]
  simp_rw [expand]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, common_lines h, splitTerm]
  simp [Finset.sum_add_distrib]

private theorem first_moment (h : ProjectivePlane.order P L = 12) (x : P → ℤ) :
    (∑ l : L, lineSum x l) = 13 * ∑ p, x p := by
  have pair := incidence_pairing x (fun _ : L => (1 : ℤ))
  simp only [mul_one, through_point h, ← Finset.sum_mul] at pair
  simpa [mul_comm] using pair

private theorem second_moment (h : ProjectivePlane.order P L = 12) (x : P → ℤ) :
    (∑ l : L, (lineSum x l)^2) = (∑ p, x p)^2 + 12 * ∑ p, (x p)^2 := by
  calc
    _ = ∑ p, x p * ((∑ q, x q) + 12 * x p) := by
      simpa only [pow_two, pencil h] using incidence_pairing x (lineSum x : L → ℤ)
    _ = ∑ p, (x p * (∑ q, x q) + 12 * (x p)^2) := by
      apply Finset.sum_congr rfl
      intro p _
      ring
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, pow_two]

private theorem consecutive (x k : ℤ) : 0 ≤ (x-k) * (x-(k+1)) := by
  by_cases hx : x ≤ k
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact mul_nonneg (by omega) (by omega)

/-- In a projective plane of order 12, a set of 17 points must meet a line evenly. -/
theorem no_odd_seventeen (h : ProjectivePlane.order P L = 12) (S : Finset P)
    (hs : S.card = 17) :
    ¬ ∀ l : L, Odd (Nat.card {p : P // p ∈ l ∧ p ∈ S}) := by
  intro oddLines
  let a (p : P) : ℤ := if p ∈ S then 1 else 0
  let t (l : L) := lineSum a l
  have asum : ∑ p, a p = 17 := by simp [a, hs]
  have asq (p : P) : a p ^ 2 = a p := by by_cases hp : p ∈ S <;> simp [a, hp]
  have tcount (l : L) : t l = (Nat.card {p : P // p ∈ l ∧ p ∈ S} : ℤ) := by
    simp [t, lineSum, a, ← ite_and, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have oddt (l : L) : Odd (t l) := by
    obtain ⟨k, hk⟩ := oddLines l
    rw [tcount, hk]
    exact ⟨(k : ℤ), by push_cast; rfl⟩
  have tpos (l : L) : 1 ≤ t l := by
    have hn : 0 ≤ t l := by rw [tcount]; positivity
    obtain ⟨k, hk⟩ := oddt l
    omega
  have tsum : (∑ l, t l) = 221 := by
    simpa only [asum, t, show (13 : ℤ) * 17 = 221 by norm_num] using first_moment h a
  have tsq : (∑ l, (t l)^2) = 493 := by
    simpa only [asq, asum, t, show (17 : ℤ)^2 + 12 * 17 = 493 by norm_num] using second_moment h a
  have lineCard : Fintype.card L = 157 := by
    simpa [h] using ProjectivePlane.card_lines P L
  have dualOrder : ProjectivePlane.order (Dual L) (Dual P) = 12 :=
    (ProjectivePlane.Dual.order P L).trans h

  -- The first two line moments bound the size of a secant.
  let g (l : L) : ℤ := (t l - 1) * (t l - 3)
  have gnonneg (l : L) : 0 ≤ g l := by
    obtain ⟨k, hk⟩ := oddt l
    by_cases hsmall : t l ≤ 1
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have gsum : (∑ l, g l) = 80 := by
    have expand (l : L) : g l = (t l)^2 - 4 * t l + 3 := by dsimp [g]; ring
    simp_rw [expand]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, tsum, tsq]
    norm_num [lineCard]
  have exterior (l : L) : ∃ p : P, p ∈ l ∧ p ∉ S := by
    by_contra! hall
    have entire : t l = 13 := by
      calc
        _ = ∑ p : P, if p ∈ l then (1 : ℤ) else 0 := by
          apply Finset.sum_congr rfl
          intro p _
          by_cases hp : p ∈ l
          · simp [a, hp, hall p hp]
          · simp [hp]
        _ = _ := through_point dualOrder (l : Dual L)
    have bound := Finset.single_le_sum (fun j _ => gnonneg j) (Finset.mem_univ l)
    rw [gsum] at bound
    norm_num [g, entire] at bound
  have tcap (l : L) : t l ≤ 5 := by
    obtain ⟨p, hp, hout⟩ := exterior l
    let cost (m : L) : ℤ := if p ∈ m then t m - 1 else 0
    have splitCost (m : L) : cost m =
        (if p ∈ m then t m else 0) - (if p ∈ m then (1 : ℤ) else 0) := by
      by_cases hm : p ∈ m <;> simp [cost, hm]
    have budget : (∑ m, cost m) = 4 := by
      simp_rw [splitCost]
      rw [Finset.sum_sub_distrib, through_point h, show
        (∑ m : L, if p ∈ m then t m else 0) = (∑ q, a q) + 12 * a p from pencil h a p, asum]
      norm_num [a, hout]
    have hpCost (m : L) : 0 ≤ cost m := by
      by_cases hm : p ∈ m <;> simp [cost, hm, tpos]
    have bound := Finset.single_le_sum (fun m _ => hpCost m) (Finset.mem_univ l)
    rw [budget] at bound
    simp only [cost, hp, if_true] at bound
    omega

  -- There would have to be ten lines meeting S in five points.
  let b (l : L) : ℤ := if t l = 5 then 1 else 0
  have bsum : (∑ l, b l) = 10 := by
    have values (l : L) : t l = 1 ∨ t l = 3 ∨ t l = 5 := by
      obtain ⟨k, hk⟩ := oddt l
      have := tpos l
      have := tcap l
      omega
    have eqn (l : L) : g l = 8 * b l := by
      rcases values l with e | e | e <;> norm_num [g, b, e]
    simp_rw [eqn] at gsum
    rw [← Finset.mul_sum] at gsum
    omega
  have bsq (l : L) : b l ^ 2 = b l := by by_cases ht : t l = 5 <;> simp [b, ht]

  -- Count incidences and ordered pairs of these ten lines through the 17 points.
  let d (p : P) : ℤ := ∑ l : L, if p ∈ l then b l else 0
  have dsum : (∑ p, d p) = 130 := by
    have eqn := first_moment dualOrder (show Dual L → ℤ from b)
    change (∑ p, d p) = 13 * ∑ l, b l at eqn
    simpa only [bsum, show (13 : ℤ) * 10 = 130 by norm_num] using eqn
  have dsq : (∑ p, (d p)^2) = 220 := by
    have eqn := second_moment dualOrder (show Dual L → ℤ from b)
    change (∑ p, (d p)^2) = (∑ l, b l)^2 + 12 * ∑ l, (b l)^2 at eqn
    simpa only [bsq, bsum, show (10 : ℤ)^2 + 12 * 10 = 220 by norm_num] using eqn
  have hits : (∑ p, a p * d p) = 50 := by
    have eqn := incidence_pairing a b
    change (∑ l, t l * b l) = ∑ p, a p * d p at eqn
    have five (l : L) : t l * b l = 5 * b l := by
      by_cases ht : t l = 5 <;> simp [b, ht]
    simp_rw [five] at eqn
    rw [← Finset.mul_sum, bsum] at eqn
    exact eqn.symm
  have bound (p : P) : 4 * (a p * d p) - 6 * a p ≤ (d p)^2 - d p := by
    by_cases hp : p ∈ S
    · simp only [a, hp, if_true, one_mul, mul_one]
      nlinarith [consecutive (d p) 2]
    · simp only [a, hp, if_false, zero_mul, mul_zero, sub_zero]
      nlinarith [consecutive (d p) 0]
  have total := Finset.sum_le_sum (s := Finset.univ) (fun p _ => bound p)
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hits, asum, dsq, dsum] at total
  omega

/-- Among 13 points with at most three on a line, exactly one trisecant is impossible. -/
theorem no_single_trisecant (h : ProjectivePlane.order P L = 12) (S : Finset P)
    (hs : S.card = 13) (cap : ∀ l : L, Nat.card {p : P // p ∈ l ∧ p ∈ S} ≤ 3) :
    ¬ ∃! l : L, Nat.card {p : P // p ∈ l ∧ p ∈ S} = 3 := by
  rintro ⟨m, hm, unique⟩
  let a (p : P) : ℤ := if p ∈ S then 1 else 0
  let t (l : L) := lineSum a l
  have asum : (∑ p, a p) = 13 := by simp [a, hs]
  have asq (p : P) : (a p)^2 = a p := by by_cases hp : p ∈ S <;> simp [a, hp]
  have tcount (l : L) : t l = (Nat.card {p : P // p ∈ l ∧ p ∈ S} : ℤ) := by
    simp [t, lineSum, a, ← ite_and, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have tsum : (∑ l, t l) = 169 := by
    simpa only [asum, t, show (13 : ℤ) * 13 = 169 by norm_num] using first_moment h a
  have tsq : (∑ l, (t l)^2) = 325 := by
    simpa only [asq, asum, t, show (13 : ℤ)^2 + 12 * 13 = 325 by norm_num] using second_moment h a
  have uniqueLine (l : L) : t l = 3 ↔ l = m := by
    rw [tcount]
    constructor
    · intro eqn
      apply unique l
      exact_mod_cast eqn
    · rintro rfl
      exact_mod_cast hm
  let B := Finset.univ.filter fun l : L => t l % 2 = 1
  have bit (l : L) : (if l ∈ B then (1 : ℤ) else 0) = t l % 2 := by
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> omega
  have oddCount : (B.card : ℤ) = ∑ l, t l % 2 := by
    calc
      _ = ∑ l : L, if l ∈ B then (1 : ℤ) else 0 := by simp
      _ = _ := Finset.sum_congr rfl (fun l _ => bit l)
  have coeff (l : L) : t l % 2 = 2 * t l - (t l)^2 + 4 * (if l = m then 1 else 0) := by
    have lo : 0 ≤ t l := by rw [tcount]; positivity
    have hi : t l ≤ 3 := by rw [tcount]; exact_mod_cast cap l
    rw [← uniqueLine]
    have cases : t l = 0 ∨ t l = 1 ∨ t l = 2 ∨ t l = 3 := by omega
    rcases cases with e | e | e | e <;> norm_num [e]
  have bcard : B.card = 17 := by
    simp_rw [coeff] at oddCount
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      tsum, tsq] at oddCount
    simp at oddCount
    omega
  have dualOrder : ProjectivePlane.order (Dual L) (Dual P) = 12 :=
    (ProjectivePlane.Dual.order P L).trans h
  apply no_odd_seventeen dualOrder (show Finset (Dual L) from B) bcard
  intro p
  change Odd (Nat.card {l : L // (p : P) ∈ l ∧ l ∈ B})
  have through : (Nat.card {l : L // (p : P) ∈ l ∧ l ∈ B} : ℤ) =
      ∑ l : L, if (p : P) ∈ l then t l % 2 else 0 := by
    simp_rw [← bit]
    simp [← ite_and, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have residue : (Nat.card {l : L // (p : P) ∈ l ∧ l ∈ B} : ℤ) % 2 = 1 := calc
    _ = (∑ l : L, if (p : P) ∈ l then t l % 2 else 0) % 2 := by rw [through]
    _ = (∑ l : L, if (p : P) ∈ l then t l else 0) % 2 := by
      conv_rhs => rw [Finset.sum_int_mod]
      congr 1
      apply Finset.sum_congr rfl
      intro l _
      by_cases hp : (p : P) ∈ l <;> simp [hp]
    _ = (13 + 12 * a (p : P)) % 2 := by rw [show
      (∑ l : L, if (p : P) ∈ l then t l else 0) = (∑ q, a q) + 12 * a (p : P)
      from pencil h a (p : P), asum]
    _ = 1 := by omega
  rw [Nat.odd_iff]
  omega

end OrderTwelve

#print axioms OrderTwelve.no_odd_seventeen
#print axioms OrderTwelve.no_single_trisecant
