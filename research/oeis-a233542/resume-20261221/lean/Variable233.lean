import Arithmetic233

/-! Exact switching of the sum over composite survivors. Each z is the
floor of a real cutoff. The hypotheses allow z=floor(x^(1/3)). -/
namespace Sun233

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1c34ea0f35291a9cfb887c83182a13835f67a511/reductions/arxiv-2608.24930.R1.lean#L75-L92 (via LTS Wiki)
theorem minFac_pow_three_le {n : ℕ} (hn : 2 ≤ n) (hnp : ¬ n.Prime)
    (hm : ¬ (n / n.minFac).Prime) : n.minFac ^ 3 ≤ n := by
  have hn1 : n ≠ 1 := by omega
  have hpm : n.minFac * (n / n.minFac) = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have hple : n.minFac ≤ n / n.minFac := Nat.minFac_le_div (by omega) hnp
  have hp2 : 2 ≤ n.minFac := (Nat.minFac_prime hn1).two_le
  have hm1 : n / n.minFac ≠ 1 := by omega
  have hr : (n / n.minFac).minFac.Prime := Nat.minFac_prime hm1
  have hrm : (n / n.minFac).minFac * (n / n.minFac / (n / n.minFac).minFac) = n / n.minFac :=
    Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have hrle : (n / n.minFac).minFac ≤ n / n.minFac / (n / n.minFac).minFac :=
    Nat.minFac_le_div (by omega) hm
  have hpr : n.minFac ≤ (n / n.minFac).minFac :=
    Nat.minFac_le_of_dvd hr.two_le ((Nat.minFac_dvd _).trans (Dvd.intro_left _ hpm))
  calc n.minFac ^ 3 = n.minFac * (n.minFac * n.minFac) := by ring
    _ ≤ n.minFac * ((n / n.minFac).minFac * (n / n.minFac / (n / n.minFac).minFac)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hpr (hpr.trans hrle))
    _ = n := by rw [hrm, hpm]

theorem opposite {p q : ℕ} (h : p*q % 4 = 3) :
    (p%4 = 1 ∧ q%4 = 3) ∨ (p%4 = 3 ∧ q%4 = 1) := by
  rw [Nat.mul_mod] at h
  have hp := Nat.mod_lt p (by decide : 0 < 4)
  have hq := Nat.mod_lt q (by decide : 0 < 4)
  generalize p % 4 = a at *
  generalize q % 4 = b at *
  interval_cases a <;> interval_cases b <;> simp_all

def marked (x z : ℕ) : Finset ℕ :=
  x.primeFactors.filter fun r => r % 4 = 1 ∧ z < r ∧ z*r < x

theorem marked_singleton {p q z : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ha : p % 4 = 1) (hb : q % 4 = 3) (hzp : z < p) (hzq : z < q) :
    marked (p*q) z = {p} := by
  have hx : p*q ≠ 0 := (Nat.mul_pos hp.pos hq.pos).ne'
  ext r
  rw [marked, Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hr, hd, _⟩, hm, _⟩
    rcases hr.dvd_mul.mp hd with hl|hr'
    · exact (Nat.prime_dvd_prime_iff_eq hr hp).mp hl
    · have := (Nat.prime_dvd_prime_iff_eq hr hq).mp hr'
      omega
  · rintro rfl
    exact ⟨⟨hp, dvd_mul_right _ _, hx⟩, ha, hzp,
      by rw [mul_comm z]; exact Nat.mul_lt_mul_of_pos_left hzq hp.pos⟩

theorem marked_count {x z : ℕ} (hx : 2 ≤ x) (hm : x%4 = 3) (_hz : 1 ≤ z)
    (hs : z < x.minFac) (hc : x < (z+1)^3) :
    (if x.Prime then 1 else 0) + (marked x z).card = 1 := by
  by_cases hp : x.Prime
  · have he : marked x z = ∅ := by
      ext r
      simp [marked, hp.primeFactors]
      intro hr
      subst r
      omega
    simp [hp, he]
  rw [if_neg hp, zero_add]
  have hq : (x/x.minFac).Prime := by
    by_contra hn
    exact (not_le.mpr hc) ((Nat.pow_le_pow_left hs 3).trans (minFac_pow_three_le hx hp hn))
  have hmin := Nat.minFac_prime (show x ≠ 1 by omega)
  have hprod := Nat.mul_div_cancel' (Nat.minFac_dvd x)
  have hbig := hs.trans_le (Nat.minFac_le_div (by omega) hp)
  have he : x.minFac * (x/x.minFac) % 4 = 3 := by rw [hprod]; exact hm
  rcases opposite he with ⟨ha,hb⟩|⟨ha,hb⟩
  · have hu := marked_singleton hmin hq ha hb hs hbig
    rw [hprod] at hu
    rw [hu, Finset.card_singleton]
  · have hu := marked_singleton hq hmin hb ha hbig hs
    rw [mul_comm, hprod] at hu
    rw [hu, Finset.card_singleton]

theorem variable_count (I : Finset ℕ) (f z w : ℕ → ℕ)
    (hyp : ∀ k ∈ I, 2 ≤ f k ∧ f k % 4 = 3 ∧ 1 ≤ z k ∧ z k < f k ∧ f k < (z k + 1)^3) :
    (∑ k ∈ I with (f k).Prime, w k) +
    (∑ k ∈ I with z k < (f k).minFac, w k * (marked (f k) (z k)).card) =
    ∑ k ∈ I with z k < (f k).minFac, w k := by
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨hx,hm,hz,hlt,hc⟩ := hyp i hi
  by_cases hs : z i < (f i).minFac
  · rw [if_pos hs, if_pos hs]
    have eq := congrArg (fun a : ℕ => w i * a) (marked_count hx hm hz hs hc)
    simpa only [mul_add, mul_ite, mul_one, mul_zero] using eq
  · have hn : ¬ (f i).Prime := fun hp => hs (hp.minFac_eq.symm ▸ hlt)
    simp [hs, hn]

end Sun233
#print axioms Sun233.variable_count
