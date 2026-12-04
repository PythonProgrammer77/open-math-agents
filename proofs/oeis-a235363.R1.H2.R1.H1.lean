import OMAReductions.R_oeis_a235363_R1_H2_R1

/-!
# The finite prefix of Giuga's prime congruence

Giuseppe Giuga's local divisibility criterion and the reciprocal-prime
argument exclude odd squarefree composites up to 200001. See Giuga (1950)
and D. Borwein, J. M. Borwein, P. B. Borwein and R. Girgensohn,
*Giuga's conjecture on primality*, https://www.cecm.sfu.ca/~pborwein/PAPERS/P114.pdf.

The prime block lemmas below adapt nixhound's desk note 994457. The
divisibility of the reciprocal sum follows futurum-dev's Apache-2.0 proof
of the 1000-digit bound in
`proofs/AgohGiuga.agoh_giuga.variants._1000_le_digits_length_of_isStrongGiuga.lean`.
For this finite prefix a direct six-factor bound suffices.
-/
namespace GiugaPrefix
open Finset

private lemma primeBlockPow {p e : ℕ} [Fact p.Prime] (he : e ≠ 0) :
    ∑ k ∈ range p, (k : ZMod p) ^ e = if p - 1 ∣ e then -1 else 0 := by
  classical
  have hr : ∑ k ∈ range p, (k : ZMod p) ^ e = ∑ x : ZMod p, x ^ e := by
    exact sum_bij' (fun k _ => (k : ZMod p)) (fun x _ => x.val)
      (fun _ _ => mem_univ _) (fun x _ => mem_range.mpr x.val_lt)
      (fun _ h => ZMod.val_cast_of_lt (mem_range.mp h))
      (fun x _ => x.natCast_zmod_val) (fun _ _ => rfl)
  let φ : (ZMod p)ˣ ↪ ZMod p := ⟨fun x => x, Units.val_injective⟩
  have hφ : univ.map φ = univ \ {0} := by
    ext x
    simpa only [mem_map, mem_univ, Function.Embedding.coeFn_mk, true_and, mem_sdiff,
      mem_singleton, φ] using! isUnit_iff_ne_zero
  rw [hr]
  calc
    ∑ x : ZMod p, x ^ e = ∑ x ∈ univ \ {(0 : ZMod p)}, x ^ e := by
      rw [← sum_sdiff ({0} : Finset (ZMod p)).subset_univ, sum_singleton, zero_pow he, add_zero]
    _ = ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ e := by simp [φ, ← hφ, univ.sum_map φ]
    _ = _ := by rw [FiniteField.sum_pow_units, ZMod.card]

private lemma primeBlocksPow {p e : ℕ} [Fact p.Prime] (m : ℕ) (he : e ≠ 0) :
    ∑ k ∈ range (m * p), (k : ZMod p) ^ e =
      (m : ZMod p) * (if p - 1 ∣ e then -1 else 0) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]
    rw [primeBlockPow he]

private lemma giugaLocalResidue {e p : ℕ} [Fact p.Prime] (he : e ≠ 0) (hd : p ∣ e+1) :
    ((1 + ∑ k ∈ Icc 1 e, k ^ e : ℕ) : ZMod p) =
      1 + (((e+1)/p : ℕ) : ZMod p) * (if p-1 ∣ e then -1 else 0) := by
  push_cast
  have hset : insert 0 (Icc 1 e) = range (e+1) := by ext k; simp; omega
  have hrange : ∑ k ∈ range (e+1), (k : ZMod p)^e = ∑ k ∈ Icc 1 e, (k : ZMod p)^e := by
    rw [← hset, sum_insert (by simp)]
    simp [he]
  have hblock := primeBlocksPow (p := p) ((e+1)/p) he
  rw [Nat.div_mul_cancel hd] at hblock
  rw [← hrange, hblock]

private lemma giugaFactorNecessary {e p : ℕ} (he : e ≠ 0) (hp : p.Prime) (hd : p ∣ e+1)
    (hz : (1 + ∑ k ∈ Icc 1 e, k ^ e) % (e+1) = 0) :
    p-1 ∣ e ∧ p ∣ (e+1)/p - 1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hcast := (ZMod.natCast_eq_zero_iff _ p).2 (hd.trans (Nat.dvd_of_mod_eq_zero hz))
  rw [giugaLocalResidue he hd] at hcast
  have h₁ : p-1 ∣ e := by
    by_contra hn
    simp [hn] at hcast
  refine ⟨h₁, (ZMod.natCast_eq_zero_iff _ p).mp ?_⟩
  have hq : 1 ≤ (e+1)/p := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hp.pos
  rw [Nat.cast_sub hq, Nat.cast_one, sub_eq_zero, eq_comm]
  simpa [h₁, add_neg_eq_zero] using hcast


private lemma reciprocal_lower {a : ℕ} (ha : 1 < a) (hc : ¬ a.Prime) (hs : Squarefree a)
    (hgiuga : ∀ p ∈ a.primeFactors, p ∣ a / p - 1) :
    a+1 ≤ ∑ p ∈ a.primeFactors, a / p := by
  have hprod := Nat.prod_primeFactors_of_squarefree hs
  have hcard : 1 < a.primeFactors.card := by
    by_contra! h
    have hne := Nat.nonempty_primeFactors.mpr ha
    have hpos : 0 < a.primeFactors.card := hne.card_pos
    have hone : a.primeFactors.card = 1 := by omega
    obtain ⟨p,hp⟩ := Finset.card_eq_one.mp hone
    have hval : p = a := by simpa [hp] using hprod
    exact hc (hval ▸ Nat.prime_of_mem_primeFactors (show p ∈ a.primeFactors by simp [hp]))
  have hsum_ge : a + 1 ≤ ∑ p ∈ a.primeFactors, a / p := by
    have hge2 : 2 ≤ ∑ p ∈ a.primeFactors, a / p := by
      obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := Finset.one_lt_card.mp (hcard : 1 < a.primeFactors.card)
      have hpair : ({p₁, p₂} : Finset ℕ) ⊆ a.primeFactors := by
        intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      have hle := Finset.sum_le_sum_of_subset (f := fun p => a / p) hpair
      rw [Finset.sum_pair hne] at hle
      have hp1_le : 1 ≤ a / p₁ := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp₁))
        (Nat.prime_of_mem_primeFactors hp₁).pos
      have hp2_le : 1 ≤ a / p₂ := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp₂))
        (Nat.prime_of_mem_primeFactors hp₂).pos
      omega
    set M := (∑ p ∈ a.primeFactors, a / p) - 1
    have hM_pos : 0 < M := by omega
    have hM_dvd : a ∣ M := by
      rw [← hprod, Nat.prod_primeFactors_dvd_iff hM_pos.ne']
      intro q hq
      rw [Nat.mem_primeFactors]
      refine ⟨Nat.prime_of_mem_primeFactors hq, ?_, hM_pos.ne'⟩
      have hsplit : ∑ p ∈ a.primeFactors, a / p = a / q + ∑ p ∈ a.primeFactors.erase q, a / p :=
        (Finset.add_sum_erase _ _ hq).symm
      have haq_pos : 1 ≤ a / q := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hq))
        (Nat.prime_of_mem_primeFactors hq).pos
      have hM_eq : M = (a / q - 1) + ∑ p ∈ a.primeFactors.erase q, a / p := by
        dsimp [M]; rw [hsplit]; omega
      rw [hM_eq]
      refine dvd_add (hgiuga q hq) (Finset.dvd_sum fun p hp => ?_)
      have hp_ne : p ≠ q := (Finset.mem_erase.mp hp).1
      have hp_mem : p ∈ a.primeFactors := (Finset.mem_erase.mp hp).2
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
      have hcop : Nat.Coprime p q := (Nat.coprime_primes hp_prime hq_prime).mpr hp_ne
      have hpq : p * q ∣ a := hcop.mul_dvd_of_dvd_of_dvd
        (Nat.dvd_of_mem_primeFactors hp_mem) (Nat.dvd_of_mem_primeFactors hq)
      obtain ⟨k, hk⟩ := hpq
      refine ⟨k, ?_⟩
      rw [hk, mul_assoc, Nat.mul_div_cancel_left _ hp_prime.pos]
    have ha_le_M : a ≤ M := Nat.le_of_dvd hM_pos hM_dvd
    omega
  exact hsum_ge

private lemma small_prime {a p : ℕ} (ho : Odd a) (hp : p ∈ a.primeFactors) :
    p = 3 ∨ p = 5 ∨ p = 7 ∨ 11 ≤ p := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hodd : Odd p := ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  by_contra! h
  have hle : p ≤ 10 := by omega
  interval_cases p <;> norm_num at *

private lemma card_bound {a : ℕ} (ha : 0 < a) (ho : Odd a) (hm : a ≤ 200001) :
    a.primeFactors.card ≤ 6 := by
  classical
  by_contra! h
  obtain ⟨s, hs, hcard⟩ := exists_subset_card_eq (s := a.primeFactors) (by omega : 7 ≤ a.primeFactors.card)
  let small : Finset ℕ := {3,5,7}
  have hsmall : (s ∩ small).card ≤ 3 := by
    calc
      _ ≤ small.card := card_le_card inter_subset_right
      _ = _ := by decide
  have hd : 4 ≤ (s \ small).card := by
    have := card_sdiff_add_card_inter s small
    omega
  obtain ⟨t, ht, htcard⟩ := exists_subset_card_eq (s := s \ small) hd
  have hts : t ⊆ s := ht.trans sdiff_subset
  have hsize : (s \ t).card = 3 := by rw [card_sdiff_of_subset hts, hcard, htcard]
  have hthree : 3^3 ≤ ∏ p ∈ s \ t, p := by
    calc
      _ = ∏ _p ∈ s \ t, 3 := by simp [hsize]
      _ ≤ _ := by
        apply prod_le_prod' ; intro p hp
        rcases small_prime ho (hs (mem_sdiff.mp hp).1) with h | h | h | h <;> omega
  have heleven : 11^4 ≤ ∏ p ∈ t, p := by
    calc
      _ = ∏ _p ∈ t, 11 := by simp [htcard]
      _ ≤ _ := by
        apply prod_le_prod' ; intro p hp
        have hx := mem_sdiff.mp (ht hp)
        have hnin := hx.2
        simp [small] at hnin
        rcases small_prime ho (hs hx.1) with h | h | h | h <;> omega
  have hb := Nat.mul_le_mul hthree heleven
  rw [prod_sdiff hts] at hb
  have hdvd : (∏ p ∈ s, p) ∣ a :=
    (prod_dvd_prod_of_subset s a.primeFactors id hs).trans (Nat.prod_primeFactors_dvd a)
  have hle := Nat.le_of_dvd ha hdvd
  omega

private lemma weighted_bound {a : ℕ} (ho : Odd a) (hcard : a.primeFactors.card ≤ 6) :
    1155 * (∑ p ∈ a.primeFactors, a / p) ≤ 1096 * a := by
  classical
  have term (p : ℕ) (hp : p ∈ a.primeFactors) :
      1155*(a/p) ≤ 105*a + (if p=3 then 280*a else 0) +
        (if p=5 then 126*a else 0) + (if p=7 then 60*a else 0) := by
    have hm := Nat.div_mul_le_self a p
    rcases small_prime ho hp with rfl | rfl | rfl | hl
    · simp; omega
    · simp; omega
    · simp; omega
    · have hz : 11*(a/p) ≤ a := (Nat.mul_le_mul_right (a/p) hl).trans (by simpa [Nat.mul_comm] using hm)
      simp only [show p≠3 by omega, show p≠5 by omega, show p≠7 by omega, if_false, add_zero]
      omega
  have H := sum_le_sum term
  rw [mul_sum]
  refine H.trans ?_
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_eq', Nat.cast_id]
  have hc := Nat.mul_le_mul_right (105*a) hcard
  split_ifs <;> omega

end GiugaPrefix

open GiugaPrefix in
theorem OMA.solution : OMA.R_oeis_a235363_R1_H2_R1.H1 := by
  intro n hn hN hcomp hsq hz
  let a := 2*n+1
  have ho : Odd a := ⟨n, by dsimp [a]⟩
  have hcard := card_bound (a := a) (by dsimp [a]; omega) ho (by dsimp [a]; omega)
  have H := reciprocal_lower (a := a) (by dsimp [a]; omega) hcomp hsq
    (fun p hp => (giugaFactorNecessary (p := p) (e := 2*n) (by omega)
      (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp) hz).2)
  have W := weighted_bound ho hcard
  omega
