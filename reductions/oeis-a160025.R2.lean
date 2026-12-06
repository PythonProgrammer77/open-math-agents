import OMAStatements.S_oeis_a160025

/-! A prime-power criterion for the quartic. On the progression 1 modulo 9,
its proper powers have exponent at least five. The number of possible bases and
exponents on a dyadic interval then gives an explicit error bound. -/

namespace OMA.R_oeis_a160025_R2

open scoped Classical

/-- A lower bound on the support of the von Mangoldt function at the quartic
values at primes in one progression. The dyadic interval starts at 2^(5k). -/
def H1 : Prop := ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧
  (2^(4*k+1)+1) * (20*k+6) <
    ((Finset.Ioc (2^(5*k)) (2^(5*k+1))).filter
      (fun p : ℕ => p.Prime ∧ p % 9 = 1 ∧ IsPrimePow (p^4+28642))).card

/-- An upper bound for all proper powers, allowing composite bases and all
integer inputs in the progression. -/
def H2 : Prop := ∀ k : ℕ, 1 ≤ k →
  ((Finset.Ioc (2^(5*k)) (2^(5*k+1))).filter
    (fun n : ℕ => n % 9 = 1 ∧ ∃ b e : ℕ, 2 ≤ b ∧ 2 ≤ e ∧ b^e = n^4+28642)).card ≤
    (2^(4*k+1)+1) * (20*k+6)

lemma quartic_ne_square (n b : ℕ) : b^2 ≠ n^4+28642 := by
  have all : ∀ a b : ZMod 4, b^2 ≠ a^4 + 28642 := by decide
  intro eqn
  have h := congrArg (fun t : ℕ => (t : ZMod 4)) eqn
  push_cast at h
  exact all n b h

lemma quartic_ne_cube {n : ℕ} (hn : n % 9 = 1) (b : ℕ) : b^3 ≠ n^4+28642 := by
  have all : ∀ b : ZMod 9, b^3 ≠ 5 := by decide
  have nr : (n : ZMod 9) = 1 := by rw [← ZMod.natCast_mod n 9, hn]; rfl
  intro eqn
  have h := congrArg (fun t : ℕ => (t : ZMod 9)) eqn
  push_cast at h
  rw [nr] at h
  exact all b (h.trans (by decide))

lemma proper_exponent {n b e : ℕ} (hn : n % 9 = 1) (he : 2 ≤ e)
    (eqn : b^e = n^4+28642) : 5 ≤ e := by
  by_contra! h
  interval_cases e
  · exact quartic_ne_square n b eqn
  · exact quartic_ne_cube hn b eqn
  · apply quartic_ne_square n (b^2)
    simpa only [← pow_mul] using eqn

lemma representation_bounds {n b e k : ℕ} (hk : 1 ≤ k) (hn : n ≤ 2^(5*k+1))
    (hb : 2 ≤ b) (he : 5 ≤ e) (eqn : b^e = n^4+28642) :
    b ≤ 2^(4*k+1) ∧ e ≤ 20*k+5 := by
  have fourth : n^4 ≤ 2^(20*k+4) := calc
    n^4 ≤ (2^(5*k+1))^4 := Nat.pow_le_pow_left hn _
    _ = 2^(20*k+4) := by rw [← pow_mul]; congr 1; omega
  have offset : 28642 ≤ 2^(20*k+4) := calc
    28642 ≤ 2^15 := by decide
    _ ≤ (2:ℕ)^(20*k+4) := Nat.pow_le_pow_right (by decide) (by omega)
  have upper : b^e ≤ 2^(20*k+5) := by
    calc
      b^e = n^4+28642 := eqn
      _ ≤ 2^(20*k+4) + 2^(20*k+4) := Nat.add_le_add fourth offset
      _ = 2^(20*k+5) := by rw [show 20*k+5 = (20*k+4)+1 by omega, pow_succ (2:ℕ) (20*k+4), Nat.mul_two]
  constructor
  · apply (Nat.pow_le_pow_iff_left (by decide : 5 ≠ 0)).mp
    calc
      b^5 ≤ b^e := Nat.pow_le_pow_right (by omega) he
      _ ≤ 2^(20*k+5) := upper
      _ = (2^(4*k+1))^5 := by rw [← pow_mul]; congr 1; omega
  · apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    exact (Nat.pow_le_pow_left hb e).trans upper

/-- The upper bound in H2 holds unconditionally. Distinct quartic values are
counted inside the image of a box of possible bases and exponents. -/
theorem proper_power_bound : H2 := by
  intro k hk
  let s := (Finset.Ioc (2^(5*k)) (2^(5*k+1))).filter
    (fun n : ℕ => n % 9 = 1 ∧ ∃ b e : ℕ, 2 ≤ b ∧ 2 ≤ e ∧ b^e = n^4+28642)
  let box := (Finset.range (2^(4*k+1)+1)) ×ˢ (Finset.range (20*k+6))
  have inc : s.image (fun n => n^4+28642) ⊆ box.image (fun t : ℕ × ℕ => t.1^t.2) := by
    intro y hy
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hi, hr, b, e, hb, he, eqn⟩ := Finset.mem_filter.mp hn
    obtain ⟨hbase, hexp⟩ := representation_bounds hk (Finset.mem_Ioc.mp hi).2 hb
      (proper_exponent hr he eqn) eqn
    refine Finset.mem_image.mpr ⟨(b,e), ?_, eqn⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  have inj : Function.Injective (fun n : ℕ => n^4+28642) := by
    intro a b hab
    have eqpow : a^4 = b^4 := Nat.add_right_cancel hab
    exact (Nat.pow_left_inj (by decide : 4 ≠ 0)).mp eqpow
  calc
    s.card = (s.image (fun n => n^4+28642)).card := (Finset.card_image_of_injective _ inj).symm
    _ ≤ (box.image (fun t : ℕ × ℕ => t.1^t.2)).card := Finset.card_le_card inc
    _ ≤ box.card := Finset.card_image_le
    _ = _ := by simp [box]

/-- For any finite prime sieve, unboundedly many prime inputs on the very same
progression have quartic values surviving that sieve. -/
theorem finite_sieve (s : Finset ℕ) (hs : ∀ q ∈ s, Nat.Prime q) (N : ℕ) :
    ∃ p > N, p.Prime ∧ p % 9 = 1 ∧ ∀ q ∈ s, ¬ q ∣ p^4+28642 := by
  have hQ : Nat.Prime 28643 := by norm_num
  let t := s.erase 28643
  let m := 9 * ∏ q ∈ t, q
  have hc : m.Coprime 28643 := by
    apply Nat.Coprime.mul_left (by decide : Nat.Coprime 9 28643)
    apply Nat.Coprime.prod_left
    intro q hq
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hq
    exact (Nat.coprime_primes (hs q hmem) hQ).2 hne
  let a := Nat.chineseRemainder hc 1 2
  have ha : a.val.Coprime (m*28643) := by
    apply Nat.Coprime.mul_right
    · change a.val.gcd m = 1
      rw [a.property.1.gcd_eq, Nat.gcd_one_left]
    · change a.val.gcd 28643 = 1
      rw [a.property.2.gcd_eq]; decide
  have hprod : (∏ q ∈ t, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun q hq => (hs q (Finset.mem_erase.mp hq).2).ne_zero)
  have hm : m ≠ 0 := Nat.mul_ne_zero (by decide) hprod
  obtain ⟨p, hN, hp, hpa⟩ := Nat.forall_exists_prime_gt_and_modEq N
    (Nat.mul_ne_zero hm (by decide)) ha
  have hone : p ≡ 1 [MOD m] :=
    (hpa.of_dvd (dvd_mul_right m 28643)).trans a.property.1
  have htwo : p ≡ 2 [MOD 28643] :=
    (hpa.of_dvd (dvd_mul_left 28643 m)).trans a.property.2
  refine ⟨p, hN, hp, hone.of_dvd (dvd_mul_right 9 _), ?_⟩
  intro q hq hd
  by_cases heq : q = 28643
  · subst q
    have impossible := ((htwo.pow 4).add_right 28642).dvd_iff dvd_rfl |>.mp hd
    exact (by decide : ¬28643 ∣ 2^4+28642) impossible
  · have hqt : q ∈ t := Finset.mem_erase.mpr ⟨heq, hq⟩
    have hqm : q ∣ m := (Finset.dvd_prod_of_mem id hqt).trans (dvd_mul_left _ _)
    have local_eq := (hone.of_dvd hqm).pow 4 |>.add_right 28642
    exact heq ((Nat.prime_dvd_prime_iff_eq (hs q hq) hQ).1 ((local_eq.dvd_iff dvd_rfl).1 hd))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a160025.main := by
  intro mass bounds
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨k, hk, hmass⟩ := mass (N+1)
  have hbounds := bounds k (by omega)
  obtain ⟨p, hgood, hbad⟩ := Finset.not_subset.mp
    (fun h => hmass.not_ge ((Finset.card_le_card h).trans hbounds))
  obtain ⟨hi, hp, hr, hpp⟩ := Finset.mem_filter.mp hgood
  have hprime : (p^4+28642).Prime := by
    by_contra hn
    obtain ⟨b, e, hb, he, h⟩ := (isPrimePow_nat_iff _).mp hpp
    have hne : e ≠ 1 := by
      rintro rfl
      rw [pow_one] at h
      exact hn (h ▸ hb)
    exact hbad (Finset.mem_filter.mpr ⟨hi, hr, b, e, hb.two_le, by omega, h⟩)
  refine ⟨p, ⟨hp, ?_⟩, ?_⟩
  · simpa only [show 13^4 = (28561 : ℕ) by decide, show 3^4 = (81 : ℕ) by decide,
      Nat.add_assoc] using hprime
  · have hlow := (Finset.mem_Ioc.mp hi).1
    have hx : 5*k < 2^(5*k) := Nat.lt_two_pow_self
    omega

end OMA.R_oeis_a160025_R2
