import OMAReductions.R_Erdos312_erdos_312_R1_H1_R1_H1_R1
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

/-! Chebyshev’s upper bound for the sum of log p gives a uniform bound
on the mass contributed by one dyadic interval. The greedy packing lemma of
@LDJAI and @JoakimMunkhammar in the parent reductions then supplies the subset. -/

namespace UnitFractions312

open Finset

/-- A dyadic block of primes contributes at most twice Chebyshev's constant. -/
theorem prime_block (k : ℕ) :
    (∑ p ∈ (Nat.primesLE (2^(k+1))).filter (fun p => 2^k < p), Real.log p / p)
      ≤ 2 * Real.log 4 := by
  let N : ℕ := 2^k
  let T := (Nat.primesLE (2^(k+1))).filter (fun p => N < p)
  have pos : 0 < (N:ℝ) := by dsimp [N]; positivity
  have subset : T ⊆ Nat.primesLE (2^(k+1)) := filter_subset _ _
  have eq : ((2^(k+1) : ℕ) : ℝ) = 2*(N:ℝ) := by dsimp [N]; push_cast; ring
  change (∑ p ∈ T, Real.log p / p) ≤ 2*Real.log 4
  calc
    (∑ p ∈ T, Real.log p / p) ≤ ∑ p ∈ T, Real.log p / N := by
      apply sum_le_sum
      intro p hp
      have h := (mem_filter.mp hp).2
      have h' : (N:ℝ) ≤ p := by exact_mod_cast h.le
      exact div_le_div_of_nonneg_left (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).one_le)) pos h'
    _ = (∑ p ∈ T, Real.log p) / N := by rw [sum_div]
    _ ≤ Chebyshev.theta (2^(k+1) : ℕ) / N := by
      rw [Chebyshev.theta_eq_sum_primesLE_log]
      apply div_le_div_of_nonneg_right _ pos.le
      apply sum_le_sum_of_subset_of_nonneg subset
      intro p hp _
      exact Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le)
    _ ≤ 2 * Real.log 4 := by
      apply (div_le_iff₀ pos).mpr
      have bound := Chebyshev.theta_le_log4_mul_x (x := ((2^(k+1) : ℕ):ℝ)) (by positivity)
      rw [eq] at bound ⊢
      linarith

/-- The total weighted reciprocal mass up to a power of two. -/
theorem prime_sum_pow (j : ℕ) :
    (∑ p ∈ Nat.primesLE (2^j), Real.log p / p) ≤ j*(2*Real.log 4) := by
  induction j with
  | zero => simp
  | succ k ih =>
    let S := Nat.primesLE (2^(k+1))
    have hfilter : S.filter (fun p => ¬ 2^k < p) = Nat.primesLE (2^k) := by
      ext p
      simp only [S, mem_filter, Nat.mem_primesLE, not_lt]
      have hpow : (2:ℕ)^k ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
      constructor
      · rintro ⟨⟨_, hp⟩, hle⟩
        exact ⟨hle, hp⟩
      · rintro ⟨hle, hp⟩
        exact ⟨⟨hle.trans hpow, hp⟩, hle⟩
    have split := sum_filter_add_sum_filter_not S (fun p => 2^k < p) (fun p : ℕ => Real.log p / p)
    rw [hfilter] at split
    have seg := prime_block k
    change (∑ p ∈ S.filter (fun p => 2^k < p), Real.log p / p) ≤ 2 * Real.log 4 at seg
    change (∑ p ∈ S, Real.log p / p) ≤ (↑(k+1):ℝ)*(2*Real.log 4)
    rw [← split]
    push_cast
    linarith

/-- A logarithmic multiplicity cap gives a logarithmic bound on the truncated mass. -/
theorem truncated_mass (A : Multiset ℕ) (L X : ℝ) (hL : 0 ≤ L) (hX : 1 ≤ X)
    (support : ∀ p ∈ A, p.Prime ∧ (p:ℝ) ≤ X)
    (count : ∀ p ∈ A, (A.count p:ℝ) ≤ L*Real.log p) :
    (A.map (fun n : ℕ => (n:ℝ)⁻¹)).sum ≤ L*(4*Real.log X+4) := by
  classical
  let j := ⌈Real.log X / Real.log 2⌉₊
  have lpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have lfour : Real.log 4 = 2 * Real.log 2 := by
    convert Real.log_pow 2 2 using 1 <;> norm_num
  have ltwo : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have nonneg : 0 ≤ Real.log X / Real.log 2 := div_nonneg (Real.log_nonneg hX) lpos.le
  have jj : Real.log X / Real.log 2 ≤ (j:ℝ) := Nat.le_ceil _
  have jp : (j:ℝ) ≤ Real.log X / Real.log 2+1 := (Nat.ceil_lt_add_one nonneg).le
  have cap : X ≤ (2:ℝ)^j := by
    apply (Real.log_le_log_iff (by linarith) (by positivity)).mp
    rw [Real.log_pow]
    exact (div_le_iff₀ lpos).mp jj
  have sub : A.toFinset ⊆ Nat.primesLE (2^j) := by
    intro p hp
    obtain ⟨hpP,hpX⟩ := support p (Multiset.mem_toFinset.mp hp)
    exact Nat.mem_primesLE.mpr ⟨by exact_mod_cast hpX.trans cap,hpP⟩
  have estimate : (j:ℝ)*(2*Real.log 4) ≤ 4*Real.log X+4 := by
    rw [lfour]
    have hj := mul_le_mul_of_nonneg_right jp lpos.le
    rw [add_mul,div_mul_cancel₀ _ lpos.ne',one_mul] at hj
    linarith
  calc
    (A.map (fun n : ℕ => (n:ℝ)⁻¹)).sum = ∑ p ∈ A.toFinset, (A.count p:ℝ)*(p:ℝ)⁻¹ := by
      rw [Finset.sum_multiset_map_count]
      simp only [nsmul_eq_mul]
    _ ≤ ∑ p ∈ A.toFinset, L*(Real.log p / p) := by
      apply sum_le_sum
      intro p hp
      rw [div_eq_mul_inv,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (count p (Multiset.mem_toFinset.mp hp)) (by positivity)
    _ = L*(∑ p ∈ A.toFinset, Real.log p / p) := (mul_sum ..).symm
    _ ≤ L*(∑ p ∈ Nat.primesLE (2^j), Real.log p / p) := by
      apply mul_le_mul_of_nonneg_left _ hL
      exact sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => div_nonneg (Real.log_natCast_nonneg p) (by positivity))
    _ ≤ L*(4*Real.log X+4) := mul_le_mul_of_nonneg_left ((prime_sum_pow j).trans estimate) hL

open OMA.R_Erdos312_erdos_312_R1_H1_R1

/-- For count(p) ≤ L log p, greedy packing gives a deficit smaller than exp(-K/(16L)). -/
theorem low_count (L : ℝ) (hL : 1 ≤ L) :
    ∀ K : ℝ, 1 < K → ∀ A : Multiset ℕ,
      (∀ p ∈ A, p.Prime) → (∀ p ∈ A, (A.count p:ℝ) ≤ L * Real.log p) →
      K < (A.map (fun n : ℕ => (n:ℝ)⁻¹)).sum →
      ∃ S ≤ A, 1 - Real.exp (-(1 / (16 * L) * K)) < (S.map (fun n : ℕ => (n:ℝ)⁻¹)).sum ∧
        (S.map (fun n : ℕ => (n:ℝ)⁻¹)).sum ≤ 1 := by
  classical
  have Lpos : 0 < L := by linarith
  let c := 1/(16*L)
  have cpos : 0 < c := by dsimp [c]; positivity
  intro K hK A prime count mass
  change ∃ S ≤ A, 1 - Real.exp (-(c*K)) < (S.map (fun n : ℕ => (n:ℝ)⁻¹)).sum ∧
    (S.map (fun n : ℕ => (n:ℝ)⁻¹)).sum ≤ 1
  have Kpos : 0 < K := by linarith
  by_cases small : K ≤ 8*L
  · have coin (p : ℕ) (hp : p ∈ A) : (p:ℝ)⁻¹ ≤ 1/2 := by
      simpa only [one_div] using inv_anti₀ (by norm_num : (0:ℝ) < 2)
        (Nat.cast_le.mpr (prime p hp).two_le)
    obtain ⟨S,hS,lo,hi⟩ := greedy A (1/2) (by norm_num) coin 1 zero_le_one (hK.trans mass).le
    have cK : c*K ≤ 1/2 := by
      dsimp [c]
      rw [one_div_mul_eq_div, div_le_iff₀ (by positivity : 0 < 16*L)]
      linarith
    refine ⟨S,hS,?_,hi⟩
    linarith [Real.add_one_le_exp (-(c*K))]
  · let X := Real.exp (c*K)
    let B := A.filter (fun p : ℕ => (p:ℝ) ≤ X)
    let T := A.filter (fun p : ℕ => ¬ (p:ℝ) ≤ X)
    have subB : B ≤ A := Multiset.filter_le _ _
    have subT : T ≤ A := Multiset.filter_le _ _
    have split : B+T = A := Multiset.filter_add_not _ _
    have Xpos : 0 < X := Real.exp_pos _
    have massB := truncated_mass B L X Lpos.le
      (Real.one_le_exp_iff.mpr (mul_nonneg cpos.le Kpos.le))
      (fun p hp => ⟨prime p (Multiset.mem_of_le subB hp),(Multiset.mem_filter.mp hp).2⟩)
      (fun p hp => (Nat.cast_le.mpr (Multiset.count_le_of_le p subB)).trans
        (count p (Multiset.mem_of_le subB hp)))
    have logX : Real.log X = c*K := Real.log_exp _
    have Lc : L*c = 1/16 := by dsimp [c]; field_simp
    have eqmass : (B.map (fun n : ℕ => (n:ℝ)⁻¹)).sum +
        (T.map (fun n : ℕ => (n:ℝ)⁻¹)).sum = (A.map (fun n : ℕ => (n:ℝ)⁻¹)).sum := by
      rw [←mass_add, split]
    have massT : 1 ≤ (T.map (fun n : ℕ => (n:ℝ)⁻¹)).sum := by
      rw [logX] at massB
      have expr : L*(4*(c*K)+4) = 4*(L*c)*K+4*L := by ring
      rw [expr,Lc] at massB
      linarith
    have coin (p : ℕ) (hp : p ∈ T) : (p:ℝ)⁻¹ ≤ Real.exp (-(c*K)) := by
      have lower : X < (p:ℝ) := lt_of_not_ge (Multiset.mem_filter.mp hp).2
      exact (inv_anti₀ Xpos lower.le).trans_eq (Real.exp_neg _).symm
    obtain ⟨S,hS,lo,hi⟩ := greedy T (Real.exp (-(c*K))) (Real.exp_pos _) coin 1 zero_le_one massT
    exact ⟨S,hS.trans subT,lo,hi⟩

end UnitFractions312

theorem OMA.solution : OMA.R_Erdos312_erdos_312_R1_H1_R1_H1_R1.H1 := UnitFractions312.low_count
