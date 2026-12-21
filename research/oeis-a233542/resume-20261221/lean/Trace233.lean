import OMAStatements.S_oeis_a233542

/-! A Lucas certificate for the common prime in a family of inputs.
The recurrence is the trace of successive squarings of a norm-one root.
Compare Mathlib.NumberTheory.LucasLehmer, with a free initial residue. -/
namespace Sun233

def traceIter (n b : ℕ) : ℕ → ℕ
  | 0 => b
  | i+1 => (traceIter n b i ^ 2 + (n - 2)) % n

private theorem mod_cast_zero {K : Type} [Field K] {n : ℕ} (hn : (n : K) = 0) (x : ℕ) :
    ((x % n : ℕ) : K) = x := by
  have h := congrArg (Nat.cast : ℕ → K) (Nat.mod_add_div x n)
  simpa only [Nat.cast_add, Nat.cast_mul, hn, zero_mul, add_zero] using h

private theorem iter_eq {K : Type} [Field K] {n b : ℕ} (h : 2 ≤ n) (hn : (n : K) = 0)
    {a d : K} (hs : a + d = b) (hm : a*d = 1) (i : ℕ) :
    (traceIter n b i : K) = a^(2^i) + d^(2^i) := by
  induction i with
  | zero => simp [traceIter, hs]
  | succ i ih =>
    rw [traceIter, mod_cast_zero hn, Nat.cast_add, Nat.cast_pow, Nat.cast_sub h, hn,
      Nat.cast_ofNat, ih, pow_succ 2 i, pow_mul, pow_mul]
    have hh : a^(2^i)*d^(2^i) = 1 := by rw [← mul_pow, hm, one_pow]
    linear_combination 2*hh

private theorem trace_bound {p n b i : ℕ} [Fact p.Prime] (hp : 2 < p)
    (h : 2 ≤ n) (hd : p ∣ n) (hz : traceIter n b i = 0) :
    2^(i+2) ≤ p+1 := by
  let K := AlgebraicClosure (ZMod p)
  have hn : (n : K) = 0 := (CharP.cast_eq_zero_iff K p n).2 hd
  have two : (2 : K) ≠ 0 := by
    rw [← Nat.cast_ofNat (n := 2), ne_eq, CharP.cast_eq_zero_iff K p]
    exact Nat.not_dvd_of_pos_of_lt (by decide) hp
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq ((b : K)^2 - 4) (by decide : 0 < 2)
  let a := ((b : K)+y)/2
  let d := ((b : K)-y)/2
  have hs : a+d = b := by unfold a d; rw [← add_div, div_eq_iff two]; ring
  have hm : a*d = 1 := by
    unfold a d
    rw [div_mul_div_comm, div_eq_iff (mul_ne_zero two two)]
    linear_combination -hy
  have h0 := iter_eq h hn hs hm i
  rw [hz,Nat.cast_zero] at h0
  have h1 : a^(2^(i+1)) = -1 := by
    rw [pow_succ,pow_mul]
    have hh : a^(2^i)*d^(2^i) = 1 := by rw [← mul_pow, hm, one_pow]
    linear_combination -a^(2^i)*h0 - hh
  have h2 : a^(2^(i+1)) ≠ 1 := by
    rw [h1]
    intro he
    apply two
    linear_combination -he
  have h3 : a^(2^(i+1+1)) = 1 := by rw [pow_succ, pow_mul, h1]; simp
  have h4 := orderOf_eq_prime_pow h2 h3
  have hf : (frobenius K p y)^2 = y^2 := by
    rw [← map_pow, hy, map_sub, map_pow, map_natCast, map_ofNat]
  have h5 : a^p = a ∨ a^p = d := by
    rw [← frobenius_def]
    unfold a d
    rw [map_div₀, map_add, map_natCast, map_ofNat]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hf with he | he
    · exact Or.inl (by rw [he])
    · exact Or.inr (by rw [he, sub_eq_add_neg])
  rcases h5 with he|he
  · have ha : a^(p-1) = 1 := by
      apply mul_right_cancel₀ (left_ne_zero_of_mul_eq_one hm)
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ p), he, one_mul]
    have ho := orderOf_dvd_of_pow_eq_one ha
    rw [h4] at ho
    exact (Nat.le_of_dvd (by omega) ho).trans (by omega)
  · have ha : a^(p+1) = 1 := by rw [pow_succ, he, mul_comm, hm]
    have ho := orderOf_dvd_of_pow_eq_one ha
    rw [h4] at ho
    exact Nat.le_of_dvd (by omega) ho

theorem trace_prime {n b i : ℕ} (h : 2 ≤ n) (ho : n%2 = 1)
    (hb : n < (2^(i+2)-1)^2) (hz : traceIter n b i = 0) : n.Prime := by
  let p := n.minFac
  have : Fact p.Prime := ⟨Nat.minFac_prime (by omega)⟩
  have he : p ≠ 2 := by
    intro he
    have hd : p ∣ n := Nat.minFac_dvd n
    rw [he, Nat.dvd_iff_mod_eq_zero, ho] at hd
    contradiction
  have ht : 2 < p := lt_of_le_of_ne (Fact.out (p := p.Prime)).two_le (Ne.symm he)
  have hn := trace_bound ht h (Nat.minFac_dvd n) hz
  by_contra hc
  have h1 : 2^(i+2)-1 ≤ n.minFac := by change _ ≤ p; omega
  exact hb.not_ge ((Nat.pow_le_pow_left h1 2).trans (Nat.minFac_sq_le_self (by omega) hc))

end Sun233
#print axioms Sun233.trace_prime
