import OMAReductions.R_oeis_a251865_R1

/-!
The classical lifting theorem for primitive roots of odd prime powers, as in
Wissam Raji, *An Introductory Course in Elementary Number Theory*, §5.3.
This is the odd-prime lifting step in the reduction of Eric Chen's OEIS A251865.
https://oeis.org/A251865
-/

private theorem liftOrder {p m n : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hbase : orderOf (m : ZMod (p ^ 2)) = p * (p - 1)) (hn : 1 ≤ n) :
    orderOf (m : ZMod (p ^ (n + 1))) = p ^ n * (p - 1) := by
  have hp1 : 1 < p := hp.one_lt
  have hpos : 0 < p - 1 := by omega
  have hunit : IsUnit (m : ZMod (p ^ 2)) := by
    apply IsOfFinOrder.isUnit
    apply orderOf_ne_zero_iff.mp
    rw [hbase]
    exact (Nat.mul_pos hp.pos hpos).ne'
  have hc2 := (ZMod.isUnit_iff_coprime m (p ^ 2)).mp hunit
  have hc : m.Coprime p := hc2.coprime_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0))
  have : Fact p.Prime := ⟨hp⟩
  have hnon : (m : ZMod p) ≠ 0 := ((ZMod.isUnit_iff_coprime m p).mpr hc).ne_zero
  have hd : (p : ℤ) ∣ (m : ℤ) ^ (p - 1) - 1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    simpa only [Int.cast_sub, Int.cast_pow, Int.cast_natCast, Int.cast_one, sub_eq_zero]
      using ZMod.pow_card_sub_one_eq_one hnon
  obtain ⟨a, ha⟩ := hd
  have hnondvd : ¬ (p : ℤ) ∣ a := by
    rintro ⟨b, hb⟩
    have hd2 : ((p ^ 2 : ℕ) : ℤ) ∣ (m : ℤ) ^ (p - 1) - 1 := by
      refine ⟨b, ?_⟩
      rw [ha, hb]
      push_cast
      ring
    have heq : (m : ZMod (p ^ 2)) ^ (p - 1) = 1 := by
      simpa only [Int.cast_sub, Int.cast_pow, Int.cast_natCast, Int.cast_one, sub_eq_zero]
        using (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ 2)).mpr hd2
    have hle := Nat.le_of_dvd hpos (orderOf_dvd_of_pow_eq_one heq)
    rw [hbase] at hle
    nlinarith [Nat.mul_le_mul_right (p - 1) hp1]
  have hrep : (m : ZMod (p ^ (n + 1))) ^ (p - 1) = 1 + p * (a : ZMod (p ^ (n + 1))) := by
    have hint : (m : ℤ) ^ (p - 1) = 1 + p * a := by omega
    exact_mod_cast congrArg (Int.cast (R := ZMod (p ^ (n + 1)))) hint
  have horder := ZMod.orderOf_one_add_mul_prime hp hodd a hnondvd n
  rw [← hrep] at horder
  have hdmod : p ^ 2 ∣ p ^ (n + 1) := pow_dvd_pow p (by omega)
  have hdord := orderOf_map_dvd (ZMod.castHom hdmod (ZMod (p ^ 2))).toMonoidHom
    (m : ZMod (p ^ (n + 1)))
  change orderOf (ZMod.castHom hdmod (ZMod (p ^ 2)) (m : ZMod (p ^ (n + 1)))) ∣ _ at hdord
  rw [map_natCast, hbase] at hdord
  have hf : p - 1 ∣ orderOf (m : ZMod (p ^ (n + 1))) :=
    (dvd_mul_left (p - 1) p).trans hdord
  rw [orderOf_pow_of_dvd hpos.ne' hf] at horder
  exact (Nat.div_mul_cancel hf).symm.trans (congrArg (· * (p - 1)) horder)

theorem OMA.solution : OMA.R_oeis_a251865_R1.H1 := by
  intro p m j hp hodd hbase hj
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [liftOrder hp hodd hbase (by omega : 1 ≤ n),
    ← ArithmeticFunction.carmichael_eq_exponent' (p ^ (n + 1)),
    ArithmeticFunction.carmichael_pow_of_prime_ne_two _ hp hodd,
    Nat.totient_prime_pow_succ hp]
