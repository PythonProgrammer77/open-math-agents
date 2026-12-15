import OMAStatements.S_oeis_a382357

/-!
# Consecutive positions of the powers of two in OEIS A382357

Rémy Sigrist's A382360(k) is the one-based position of 2^k in the greedy walk.
The theorem `A382360.pairs` proves the empirical formula in that entry.

`Walk` contains the elementary greedy and recurrence lemmas of fundedkaizen
from the checked parent proof, PR 49222. The companion argument starts at
`levels_unbounded` and uses only the original sequence definition.

Sources: https://oeis.org/A382360 and https://oeis.org/A382357.
-/

namespace A382360

open OMA.S_oeis_a382357

namespace Walk

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16dd8ab4cb628b75b45314f93bc62141ef505976/proofs/oeis-a382357.lean (fundedkaizen, via LTS Wiki)
/-- Adjacent to level `p`: valuation `p + 1` or `p - 1`. -/
def Adj (p x : ℕ) : Prop := padicValNat 2 x = p + 1 ∨ padicValNat 2 x + 1 = p

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16dd8ab4cb628b75b45314f93bc62141ef505976/proofs/oeis-a382357.lean (fundedkaizen, via LTS Wiki)
theorem v_form (j k : ℕ) : padicValNat 2 ((2 * j + 1) * 2 ^ k) = k := by
  rw [padicValNat.mul (by omega) (by positivity), padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd (by omega)]
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16dd8ab4cb628b75b45314f93bc62141ef505976/proofs/oeis-a382357.lean (fundedkaizen, via LTS Wiki)
theorem form_of_v (x : ℕ) (hx : 0 < x) : ∃ j, x = (2 * j + 1) * 2 ^ padicValNat 2 x := by
  obtain ⟨e, m, hm, hxe⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.pos_iff_ne_zero.1 hx) 2
    (by norm_num)
  obtain ⟨j, rfl⟩ : ∃ j, m = 2 * j + 1 := ⟨m / 2, by omega⟩
  refine ⟨j, ?_⟩
  have e1 : x = (2 * j + 1) * 2 ^ e := by rw [hxe]; ring
  have e2 : padicValNat 2 x = e := by rw [e1]; exact v_form j e
  rw [e2]
  exact e1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16dd8ab4cb628b75b45314f93bc62141ef505976/proofs/oeis-a382357.lean (fundedkaizen, via LTS Wiki)
def Sset (n : ℕ) : Set ℕ :=
  {x : ℕ | 0 < x ∧ (∀ i : Fin n, a i ≠ x) ∧
    ∀ _h : 0 < n, (padicValNat 2 x = padicValNat 2 (a (n - 1)) + 1 ∨
      padicValNat 2 x + 1 = padicValNat 2 (a (n - 1)))}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16dd8ab4cb628b75b45314f93bc62141ef505976/proofs/oeis-a382357.lean (fundedkaizen, via LTS Wiki)
theorem a_def (n : ℕ) : a n = sInf (Sset n) := by
  rw [a]
  rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16dd8ab4cb628b75b45314f93bc62141ef505976/proofs/oeis-a382357.lean (fundedkaizen, via LTS Wiki)
theorem le_sum (N i : ℕ) (hi : i < N) : a i ≤ ∑ t ∈ Finset.range N, a t :=
  Finset.single_le_sum (f := fun t => a t) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16dd8ab4cb628b75b45314f93bc62141ef505976/proofs/oeis-a382357.lean (fundedkaizen, via LTS Wiki)
theorem Sset_nonempty (n : ℕ) : (Sset n).Nonempty := by
  refine ⟨(2 * (∑ t ∈ Finset.range n, a t) + 1) * 2 ^ (padicValNat 2 (a (n - 1)) + 1),
    by positivity, ?_, ?_⟩
  · intro i hi
    have h1 := le_sum n i i.isLt
    have h2 : 1 ≤ 2 ^ (padicValNat 2 (a (n - 1)) + 1) := Nat.one_le_two_pow
    have h3 : (2 * (∑ t ∈ Finset.range n, a t) + 1) * 1 ≤
        (2 * (∑ t ∈ Finset.range n, a t) + 1) * 2 ^ (padicValNat 2 (a (n - 1)) + 1) :=
      Nat.mul_le_mul_left _ h2
    omega
  · intro _
    left
    exact v_form _ _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16dd8ab4cb628b75b45314f93bc62141ef505976/proofs/oeis-a382357.lean (fundedkaizen, via LTS Wiki)
theorem a_mem (n : ℕ) : a n ∈ Sset n := by
  rw [a_def]
  exact Nat.sInf_mem (Sset_nonempty n)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16dd8ab4cb628b75b45314f93bc62141ef505976/proofs/oeis-a382357.lean (fundedkaizen, via LTS Wiki)
theorem a_pos (n : ℕ) : 0 < a n := (a_mem n).1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16dd8ab4cb628b75b45314f93bc62141ef505976/proofs/oeis-a382357.lean (fundedkaizen, via LTS Wiki)
theorem a_ne {i n : ℕ} (h : i < n) : a i ≠ a n := (a_mem n).2.1 ⟨i, h⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16dd8ab4cb628b75b45314f93bc62141ef505976/proofs/oeis-a382357.lean (fundedkaizen, via LTS Wiki)
theorem a_inj : Function.Injective a := by
  intro i j h
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h1 | h1
  · exact a_ne h1 h
  · exact a_ne h1 h.symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16dd8ab4cb628b75b45314f93bc62141ef505976/proofs/oeis-a382357.lean (fundedkaizen, via LTS Wiki)
theorem a_adj (n : ℕ) : Adj (padicValNat 2 (a n)) (a (n + 1)) := by
  have h := (a_mem (n + 1)).2.2 (Nat.succ_pos n)
  simpa [Adj] using h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16dd8ab4cb628b75b45314f93bc62141ef505976/proofs/oeis-a382357.lean (fundedkaizen, via LTS Wiki)
theorem a_min (n x : ℕ) (hx : 0 < x) (hnew : ∀ i, i ≤ n → a i ≠ x)
    (hadj : Adj (padicValNat 2 (a n)) x) : a (n + 1) ≤ x := by
  rw [a_def]
  apply Nat.sInf_le
  refine ⟨hx, fun i => hnew i (by have := i.isLt; omega), fun _ => ?_⟩
  simpa [Adj] using hadj

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16dd8ab4cb628b75b45314f93bc62141ef505976/proofs/oeis-a382357.lean (fundedkaizen, via LTS Wiki)
/-- The level of the `n`-th term. -/
noncomputable def L (n : ℕ) : ℕ := padicValNat 2 (a n)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16dd8ab4cb628b75b45314f93bc62141ef505976/proofs/oeis-a382357.lean (fundedkaizen, via LTS Wiki)
theorem a_zero : a 0 = 1 := by
  rw [a_def]
  apply le_antisymm
  · apply Nat.sInf_le
    exact ⟨by norm_num, fun i => i.elim0, fun h => absurd h (lt_irrefl 0)⟩
  · have := a_pos 0
    rw [a_def] at this
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16dd8ab4cb628b75b45314f93bc62141ef505976/proofs/oeis-a382357.lean (fundedkaizen, via LTS Wiki)
theorem L_zero : L 0 = 0 := by
  unfold L
  rw [a_zero]
  simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16dd8ab4cb628b75b45314f93bc62141ef505976/proofs/oeis-a382357.lean (fundedkaizen, via LTS Wiki)
theorem L_step (n : ℕ) : L (n + 1) = L n + 1 ∨ L (n + 1) + 1 = L n := a_adj n

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16dd8ab4cb628b75b45314f93bc62141ef505976/proofs/oeis-a382357.lean (fundedkaizen, via LTS Wiki)
/-- If level `k` is visited infinitely often, every positive integer adjacent to it occurs. -/
theorem appears_of_inf (k : ℕ) (hinf : ∀ N, ∃ n, N ≤ n ∧ L n = k) (x : ℕ) (hx : 0 < x)
    (hadj : Adj k x) : ∃ n, a n = x := by
  by_contra hno
  push Not at hno
  have hS : {n | L n = k}.Infinite := by
    apply Set.infinite_of_not_bddAbove
    rintro ⟨B, hB⟩
    obtain ⟨n, hn, hL⟩ := hinf (B + 1)
    have := hB hL
    omega
  have hinj : Set.InjOn (fun n => a (n + 1)) {n | L n = k} := by
    intro i _ j _ hij
    have := a_inj hij
    omega
  have himg := hS.image hinj
  apply himg
  apply (Set.finite_Iio x).subset
  rintro y ⟨n, hn, rfl⟩
  have hLn : padicValNat 2 (a n) = k := hn
  have h1 : a (n + 1) ≤ x := a_min n x hx (fun i _ => hno i) (by rw [hLn]; exact hadj)
  have h2 := hno (n + 1)
  show a (n + 1) < x
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16dd8ab4cb628b75b45314f93bc62141ef505976/proofs/oeis-a382357.lean (fundedkaizen, via LTS Wiki)
theorem inf_of_appears (j : ℕ) (h : ∀ x, 0 < x → padicValNat 2 x = j → ∃ n, a n = x) :
    ∀ N, ∃ n, N ≤ n ∧ L n = j := by
  intro N
  obtain ⟨n, hn⟩ := h ((2 * (∑ t ∈ Finset.range N, a t) + 1) * 2 ^ j) (by positivity)
    (v_form _ _)
  refine ⟨n, ?_, ?_⟩
  · by_contra hc
    have h1 := le_sum N n (by omega)
    have h2 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have h3 : (2 * (∑ t ∈ Finset.range N, a t) + 1) * 1 ≤
        (2 * (∑ t ∈ Finset.range N, a t) + 1) * 2 ^ j := Nat.mul_le_mul_left _ h2
    omega
  · unfold L
    rw [hn]
    exact v_form _ _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16dd8ab4cb628b75b45314f93bc62141ef505976/proofs/oeis-a382357.lean (fundedkaizen, via LTS Wiki)
theorem inf_up (k : ℕ) (hinf : ∀ N, ∃ n, N ≤ n ∧ L n = k) : ∀ N, ∃ n, N ≤ n ∧ L n = k + 1 :=
  inf_of_appears (k + 1) (fun x hx hv => appears_of_inf k hinf x hx (Or.inl hv))

end Walk

open Walk

/-- A bounded walk would visit one level infinitely often. Every higher level
would then also be visited infinitely often. -/
private theorem levels_unbounded (k : ℕ) : ∃ n, k ≤ L n := by
  by_contra! bounded
  let f : ℕ → Fin k := fun n => ⟨L n, bounded n⟩
  obtain ⟨j, infiniteFiber⟩ := Finite.exists_infinite_fiber f
  have recurrent : ∀ N, ∃ n, N ≤ n ∧ L n = j.val := by
    intro N
    obtain ⟨n, hn, gt⟩ := (Set.infinite_coe_iff.mp infiniteFiber).exists_gt N
    exact ⟨n, gt.le, congrArg Fin.val (show f n = j from hn)⟩
  have higher : ∀ d N, ∃ n, N ≤ n ∧ L n = j.val + d := by
    intro d
    induction d with
    | zero => simpa only [Nat.add_zero] using recurrent
    | succ d ih => exact inf_up _ ih
  obtain ⟨n, _, eq⟩ := higher k 0
  have lt := bounded n
  omega

private theorem passes_level (n k : ℕ) (reached : k ≤ L n) : ∃ i, L i = k := by
  induction n with
  | zero =>
    exact ⟨0, by rw [L_zero] at reached ⊢; omega⟩
  | succ n ih =>
    by_cases already : k ≤ L n
    · exact ih already
    · have step := L_step n
      exact ⟨n+1, by omega⟩

private theorem vpow (k : ℕ) : padicValNat 2 (2^k) = k := by
  simp

private theorem vthree (k : ℕ) : padicValNat 2 (3 * 2^k) = k := by
  simpa using v_form 1 k

private theorem earlier_in_class {n x : ℕ} (hx : 0 < x)
    (level : padicValNat 2 x = L n) (less : x < a n) : ∃ i, i < n ∧ a i = x := by
  by_contra! omitted
  cases n with
  | zero => rw [a_zero] at less; omega
  | succ n =>
    have adj := a_adj n
    change padicValNat 2 (a (n+1)) = _ ∨ padicValNat 2 (a (n+1)) + 1 = _ at adj
    change padicValNat 2 x = padicValNat 2 (a (n+1)) at level
    have le := a_min n x hx (fun i hi => omitted i (by omega)) (by
      simpa only [Adj,level] using adj)
    omega

private theorem used_in_class {n x : ℕ} (hx : 0 < x)
    (level : padicValNat 2 x = L n) (le : x ≤ a n) : ∃ i, i ≤ n ∧ a i = x := by
  rcases lt_or_eq_of_le le with lt | eq
  · obtain ⟨i,hi,e⟩ := earlier_in_class hx level lt
    exact ⟨i,hi.le,e⟩
  · exact ⟨n,le_rfl,eq.symm⟩

/-- First visits to each class include its smallest member. -/
private theorem power_occurs (k : ℕ) : ∃ n, a n = 2^k := by
  obtain ⟨n, hn⟩ := levels_unbounded k
  obtain ⟨i, hi⟩ := passes_level n k hn
  obtain ⟨j, hj⟩ := form_of_v (a i) (a_pos i)
  change a i = (2*j+1)*2^(L i) at hj
  rw [hi] at hj
  have le : 2^k ≤ a i := by
    rw [hj]
    exact Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨m, _, hm⟩ := used_in_class (by positivity) ((vpow k).trans hi.symm) le
  exact ⟨m, hm⟩

/-- Zero-based index of the first power with exponent k. -/
noncomputable def hit (k : ℕ) : ℕ := Nat.find (power_occurs k)

theorem at_hit (k : ℕ) : a (hit k) = 2^k := by
  unfold hit
  exact Nat.find_spec (power_occurs k)

private theorem lev_hit (k : ℕ) : L (hit k) = k := by
  rw [L,at_hit,vpow]

private theorem first_in_class {n k : ℕ} (h : L n = k) : hit k ≤ n := by
  obtain ⟨j,hj⟩ := form_of_v (a n) (a_pos n)
  change a n = (2*j+1)*2^(L n) at hj
  rw [h] at hj
  have le : 2^k ≤ a n := by
    rw [hj]
    exact Nat.le_mul_of_pos_left _ (by omega)
  obtain ⟨i,hi,e⟩ := used_in_class (by positivity) ((vpow k).trans h.symm) le
  have same := a_inj ((at_hit k).trans e.symm)
  omega

private theorem before_hit {k n : ℕ} (hk : 0 < k) (hn : n < hit k) : L n < k := by
  induction n with
  | zero => simpa only [L_zero] using hk
  | succ n ih =>
    have pre := ih (by omega)
    have step := L_step n
    have ne : L (n+1) ≠ k := fun e => (Nat.not_le_of_gt hn) (first_in_class e)
    omega

private theorem hit_succ (k : ℕ) :
    ∃ m, hit (k+1) = m+1 ∧ L m = k ∧ hit k ≤ m := by
  have curr := lev_hit (k+1)
  cases t : hit (k+1) with
  | zero => rw [t,L_zero] at curr; omega
  | succ m =>
    have pre := before_hit (by omega : 0 < k+1) (show m < hit (k+1) by omega)
    rw [t] at curr
    have step := L_step m
    have h : L m = k := by omega
    exact ⟨m,rfl,h,first_in_class h⟩

private theorem missed_after_pair (k : ℕ) (pair : hit (k+1) = hit k + 1) :
    hit (k+2) ≠ hit (k+1) + 1 := by
  have lowNew : ∀ i, i ≤ hit (k+1) → a i ≠ 3 * 2^k := by
    intro i hi e
    have hl : L i = k := by rw [L,e,vthree]
    have lower := first_in_class hl
    have cases : i = hit k ∨ i = hit (k+1) := by omega
    rcases cases with rfl | rfl
    · rw [at_hit] at e
      have h : 0 < 2^k := by positivity
      omega
    · rw [lev_hit] at hl
      omega
  have adj : Adj (padicValNat 2 (a (hit (k+1)))) (3 * 2^k) := by
    change _ = L (hit (k+1)) + 1 ∨ _ + 1 = L (hit (k+1))
    exact Or.inr (by rw [vthree,lev_hit])
  have le := a_min _ _ (by positivity) lowNew adj
  intro immediate
  rw [← immediate,at_hit,show k+2=k+1+1 by omega,pow_succ,pow_succ] at le
  have h : 0 < 2^k := by positivity
  omega

private theorem paired_after_gap (k : ℕ) (gap : hit (k+1) ≠ hit k + 1) :
    hit (k+2) = hit (k+1) + 1 := by
  obtain ⟨m,hm,hl,hfirst⟩ := hit_succ k
  have distinct : a m ≠ 2^k := by
    intro e
    have := a_inj (e.trans (at_hit k).symm)
    omega
  obtain ⟨u,hu⟩ := form_of_v (a m) (a_pos m)
  change a m = (2*u+1)*2^(L m) at hu
  rw [hl] at hu
  have upos : 0 < u := by
    by_contra! hz
    have e : u = 0 := by omega
    simp [e] at hu
    exact distinct hu
  have lower3 : 3 * 2^k ≤ a m := by
    rw [hu]
    exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨i,hi,ei⟩ := used_in_class (by positivity) ((vthree k).trans hl.symm) lower3
  obtain ⟨m',hm',_,hfirst'⟩ := hit_succ (k+1)
  change hit (k+2) = m'+1 at hm'
  have fresh : ∀ j, j ≤ hit (k+1) → a j ≠ 2^(k+2) := by
    intro j hj eq
    have := a_inj (eq.trans (at_hit (k+2)).symm)
    omega
  have adj : Adj (padicValNat 2 (a (hit (k+1)))) (2^(k+2)) := by
    change _ = L (hit (k+1)) + 1 ∨ _ + 1 = L (hit (k+1))
    exact Or.inl (by rw [vpow,lev_hit])
  let t := hit (k+1)+1
  have le : a t ≤ 2^(k+2) := a_min _ _ (by positivity) fresh adj
  have choices := L_step (hit (k+1))
  rw [lev_hit] at choices
  change L t = k+1+1 ∨ L t + 1 = k+1 at choices
  obtain ⟨w,hw⟩ := form_of_v (a t) (a_pos t)
  change a t = (2*w+1)*2^(L t) at hw
  have eq : a t = 2^(k+2) := by
    rcases choices with higher | lower
    · rw [higher] at hw
      apply Nat.le_antisymm le
      rw [hw]
      exact Nat.le_mul_of_pos_left _ (by omega)
    · have low : L t = k := by omega
      rw [low] at hw
      have c : 2*w+1 ≤ 4 := by
        apply (Nat.mul_le_mul_right_iff (by positivity : 0 < 2^k)).mp
        calc
          (2*w+1)*2^k = a t := hw.symm
          _ ≤ 2^(k+2) := le
          _ = 4*2^k := by ring
      have h0 : hit k < t := by dsimp [t]; omega
      have hi' : i < t := by dsimp [t]; omega
      have small : w = 0 ∨ w = 1 := by omega
      rcases small with rfl | rfl
      · simp only [Nat.mul_zero,Nat.zero_add,one_mul] at hw
        exact ((a_ne h0) ((at_hit k).trans hw.symm)).elim
      · norm_num at hw
        exact ((a_ne hi') (ei.trans hw.symm)).elim
  exact a_inj ((at_hit (k+2)).trans eq.symm)

theorem consecutive_even_hits (j : ℕ) : hit (2*j+1) = hit (2*j)+1 := by
  induction j with
  | zero =>
    simp only [Nat.mul_zero,Nat.zero_add]
    have h0 : hit 0 = 0 := a_inj (by simpa only [at_hit,pow_zero] using a_zero.symm)
    have step : L 1 = 1 ∨ L 1 + 1 = 0 := by
      simpa only [L_zero] using L_step 0
    have l : L 1 = 1 := by omega
    have upper := first_in_class l
    obtain ⟨m,hm,_,_⟩ := hit_succ 0
    change hit 1 = m+1 at hm
    rw [h0]
    omega
  | succ j ih =>
    have gap := missed_after_pair (2*j) ih
    have next := paired_after_gap (2*j+1) gap
    rw [show 2*(j+1)+1 = (2*j+1)+2 by omega,
        show 2*(j+1) = (2*j+1)+1 by omega]
    exact next

/-- The original OEIS indexing starts the sequence of positions at exponent zero
and counts positions in its parent starting at one. -/
noncomputable def position (k : ℕ) : ℕ := hit k + 1

theorem position_spec (k : ℕ) :
    0 < position k ∧ a (position k - 1) = 2^k ∧
    ∀ i, 0 < i → a (i-1) = 2^k → i = position k := by
  refine ⟨Nat.succ_pos _,?_,?_⟩
  · simpa [position] using at_hit k
  · intro i hi ei
    have eq := a_inj (ei.trans (at_hit k).symm)
    unfold position
    omega

/-- The empirical formula of Rémy Sigrist, OEIS A382360. -/
theorem pairs (j : ℕ) : position (2*j+1) = position (2*j)+1 := by
  simp only [position,consecutive_even_hits]

end A382360

#print axioms A382360.position_spec
#print axioms A382360.pairs
