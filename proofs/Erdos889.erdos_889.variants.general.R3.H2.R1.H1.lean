import OMAReductions.R_Erdos889_erdos_889_variants_general_R3_H2_R1
import Mathlib

-- Credit: @PythonProgrammer77
/-! A finite-prime sieve gives a uniform interval estimate, by the divergent
sum of prime reciprocals and the count of coprime residues. -/

open Finset Filter
open scoped BigOperators

private theorem prime_sum_tail (b : ℕ) (C : ℝ) :
    ∃ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ b < p) ∧ C < ∑ p ∈ S, (1 / (p : ℝ)) := by
  classical
  let f := fun p : ℕ => if p.Prime ∧ b < p then (1 / (p : ℝ)) else 0
  have hdiv : ¬ Summable f := by
    intro hf
    apply not_summable_one_div_on_primes
    apply (summable_congr_atTop ?_).mp hf
    filter_upwards [eventually_ge_atTop (b+1)] with p hp
    by_cases pp : p.Prime <;> simp [f, Set.indicator, pp, show b < p by omega]
  obtain ⟨t, ht⟩ : ∃ t : Finset ℕ, C < ∑ p ∈ t, f p := by
    by_contra! h
    exact hdiv (summable_of_sum_le (fun p => by dsimp [f]; split <;> positivity) h)
  refine ⟨t.filter (fun p => p.Prime ∧ b < p), fun p hp => (mem_filter.mp hp).2, ?_⟩
  simpa only [sum_filter, f] using ht

private theorem totient_sum_bound (S : Finset ℕ) (h : ∀ p ∈ S, p.Prime) :
    ((∏ p ∈ S, p).totient : ℝ) * (1+∑ p ∈ S, (1 / (p : ℝ))) ≤ (∏ p ∈ S, p : ℕ) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have pp := h p (mem_insert_self _ _)
    have hs : ∀ r ∈ S, Nat.Prime r := fun r hr => h r (mem_insert_of_mem hr)
    have hc : p.Coprime (∏ r ∈ S, r) := Nat.coprime_prod_right_iff.mpr fun r hr =>
      (Nat.coprime_primes pp (hs r hr)).mpr (fun he => hp (he ▸ hr))
    rw [prod_insert hp, sum_insert hp, Nat.totient_mul hc, Nat.totient_prime pp]
    push_cast [Nat.cast_sub pp.one_le]
    have hi := ih hs
    have hh : ((∏ r ∈ S, r).totient : ℝ) ≤ (∏ r ∈ S, r : ℕ) := by exact_mod_cast Nat.totient_le _
    have hpos : (0 : ℝ) < p := by exact_mod_cast pp.pos
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast pp.one_le
    have hf : ((p:ℝ)-1)*(1/(p:ℝ)) ≤ 1 := by
      rw [mul_one_div, div_le_iff₀ hpos]; linarith
    rw [← Nat.cast_prod]
    nlinarith [mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hp1),
      mul_le_mul_of_nonneg_right hf (show (0:ℝ) ≤ (∏ r ∈ S, r).totient by positivity)]

private theorem sieve_block (b D : ℕ) : ∃ q : ℕ, 0 < q ∧ D*q.totient ≤ q ∧
    ∀ p : ℕ, p.Prime → p ∣ q → b < p := by
  obtain ⟨S, hS, hsum⟩ := prime_sum_tail b D
  let q := ∏ r ∈ S, r
  refine ⟨q, prod_pos (fun r hr => (hS r hr).1.pos), ?_, ?_⟩
  · have hx := totient_sum_bound S (fun p hp => (hS p hp).1)
    change (q.totient : ℝ) * _ ≤ (q : ℝ) at hx
    have ht : (D : ℝ) ≤ 1+∑ p ∈ S, 1 / (p : ℝ) := by linarith
    have hy := (mul_le_mul_of_nonneg_left ht (show (0:ℝ) ≤ q.totient by positivity)).trans hx
    rw [mul_comm] at hy
    exact_mod_cast hy
  · intro p pp hd
    obtain ⟨r, hr, hd'⟩ := (pp.prime.dvd_finsetProd_iff id).mp hd
    have he : p = r := (Nat.prime_dvd_prime_iff_eq pp (hS r hr).1).mp hd'
    exact he ▸ (hS r hr).2


private def factorsBetween (x b P : ℕ) : Finset ℕ :=
  x.primeFactors.filter fun p => b < p ∧ p ≤ P

private theorem block_gain {x b q P M : ℕ} (hx : 0 < x) (hq : 0 < q)
    (hr : ∀ p : ℕ, p.Prime → p ∣ q → b < p) (hc : ¬ q.Coprime x)
    (hm : M ≤ (factorsBetween x (max b q) P).card) :
    M+1 ≤ (factorsBetween x b (max q P)).card := by
  obtain ⟨p, pp, hpq, hpx⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hp : p ≤ q := Nat.le_of_dvd hq hpq
  have hnot : p ∉ factorsBetween x (max b q) P := by
    simp only [factorsBetween, mem_filter]; omega
  have hs : insert p (factorsBetween x (max b q) P) ⊆ factorsBetween x b (max q P) := by
    intro r h
    rcases mem_insert.mp h with rfl | hr'
    · exact mem_filter.mpr ⟨pp.mem_primeFactors hpx hx.ne', hr _ pp hpq, by omega⟩
    · obtain ⟨hf, hlo, hhi⟩ := mem_filter.mp hr'
      exact mem_filter.mpr ⟨hf, by omega, by omega⟩
  have hh := card_le_card hs
  rw [card_insert_of_notMem hnot] at hh
  omega

private theorem sieve_intervals (M b D : ℕ) : ∃ P N : ℕ, ∀ a t : ℕ, 0 < a → N ≤ t →
    D * ((Ico a (a+t)).filter fun x => (factorsBetween x b P).card < M).card ≤ t := by
  induction M generalizing b D with
  | zero => exact ⟨0, 0, by simp⟩
  | succ M ih =>
    obtain ⟨q, hq, hφ, hr⟩ := sieve_block b (4*D)
    obtain ⟨P, N, hN⟩ := ih (max b q) (2*D)
    refine ⟨max q P, max q N, ?_⟩
    intro a t ha ht
    let I := Ico a (a+t)
    let B := I.filter fun x => (factorsBetween x (max b q) P).card < M
    let C := I.filter fun x => q.Coprime x
    have sub : (I.filter fun x => (factorsBetween x b (max q P)).card < M+1) ⊆ B ∪ C := by
      intro x hx
      obtain ⟨hI, hbad⟩ := mem_filter.mp hx
      by_cases hc : q.Coprime x
      · exact mem_union_right _ (mem_filter.mpr ⟨hI, hc⟩)
      apply mem_union_left
      refine mem_filter.mpr ⟨hI, ?_⟩
      by_contra! hh
      exact (not_lt_of_ge (block_gain (lt_of_lt_of_le ha (mem_Ico.mp hI).1) hq hr hc hh)) hbad
    have smallB : (2*D) * B.card ≤ t := hN a t ha (by omega)
    have cardC : C.card ≤ q.totient * (t/q+1) := Nat.Ico_filter_coprime_le a t hq.ne'
    have hqt : 1 ≤ t/q := (Nat.le_div_iff_mul_le hq).mpr (by omega)
    have smallC : (2*D)*C.card ≤ t := calc
      _ ≤ (2*D)*(q.totient*(t/q+1)) := Nat.mul_le_mul_left _ cardC
      _ ≤ (4*D*q.totient)*(t/q) := by
        have := Nat.mul_le_mul_left ((2*D)*q.totient) (show t/q+1 ≤ 2*(t/q) by omega)
        nlinarith only [this]
      _ ≤ q*(t/q) := Nat.mul_le_mul_right _ hφ
      _ ≤ t := Nat.mul_div_le t q
    have hc := (card_le_card sub).trans (card_union_le B C)
    change D * _ ≤ t
    nlinarith only [Nat.mul_le_mul_left D hc, smallB, smallC]

theorem OMA.solution : OMA.R_Erdos889_erdos_889_variants_general_R3_H2_R1.H1 := by
  intro l M D
  exact sieve_intervals M l D
