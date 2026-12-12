import Lucas
namespace FibOffset
open OMA.S_oeis_a292794

theorem divisor_profile {L u s d : ℕ} (e : L=u*Nat.fib (s+1)+Nat.fib s)
    (dl : d ∣ L) (m : ℕ) :
    ((d:ℤ) ∣ quotientLucas u m) ↔ d ∣ Nat.fib (m*(s+1)) := by
  have hc : (Nat.fib (s+1)).Coprime L := by
    rw [e,Nat.coprime_mul_right_add_right]; exact (Nat.fib_coprime_fib_succ _).symm
  have hu := ((ZMod.isUnit_iff_coprime _ _).2 (hc.of_dvd_right dl)).pow m
  have z := congrArg (ZMod.castHom dl (ZMod d)) (multiples e m)
  simp only [map_mul,map_pow,map_natCast,map_intCast] at z
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd,←ZMod.natCast_eq_zero_iff,←z]
  exact hu.mul_right_eq_zero.symm

theorem gcd_profile {L u s : ℕ} (e : L=u*Nat.fib (s+1)+Nat.fib s) (m : ℕ) :
    Nat.gcd L (quotientLucas u m).natAbs = Nat.gcd L (Nat.fib (m*(s+1))) := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((divisor_profile e (Nat.gcd_dvd_left _ _) m).mp
      (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)))
  · exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (Int.natCast_dvd.mp
      ((divisor_profile e (Nat.gcd_dvd_left _ _) m).mpr (Nat.gcd_dvd_right _ _)))

/-- GCD with the Fibonacci LCM is invariant under a prime index factor above n. -/
theorem drop_prime {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) (np : n < p) (m : ℕ) :
    Nat.gcd (fibLcm n) (Nat.fib (m*p)) = Nat.gcd (fibLcm n) (Nat.fib m) := by
  classical
  rcases Nat.eq_zero_or_pos m with h|hm
  · simp [h]
  let S := Finset.Icc 1 n
  have non : S.Nonempty := ⟨1,Finset.mem_Icc.mpr ⟨by decide,hn⟩⟩
  have pos : ∀ i ∈ S, Nat.fib i ≠ 0 := by
    intro i hi; exact (Nat.fib_pos.mpr (Finset.mem_Icc.mp hi).1).ne'
  have lx : fibLcm n ≠ 0 := by
    change S.lcm Nat.fib ≠ 0
    simpa only [ne_eq,Finset.lcm_eq_zero_iff,not_exists,not_and] using pos
  have a := (Nat.fib_pos.mpr (Nat.mul_pos hm hp.pos)).ne'
  have b := (Nat.fib_pos.mpr hm).ne'
  apply Nat.eq_of_factorization_eq (Nat.gcd_ne_zero_left lx) (Nat.gcd_ne_zero_left lx)
  intro q
  obtain ⟨i,hi,hmax⟩ := Finset.exists_mem_eq_sup S non (fun i => (Nat.fib i).factorization q)
  have il := Finset.mem_Icc.mp hi
  have co : p.Coprime i := hp.coprime_iff_not_dvd.mpr (by
    intro d; have := Nat.le_of_dvd il.1 d; omega)
  have same : (Nat.fib i).gcd (Nat.fib (m*p))=(Nat.fib i).gcd (Nat.fib m) := by
    rw [←Nat.fib_gcd,←Nat.fib_gcd,co.gcd_mul_right_cancel_right]
  have vals := congrArg (fun x:ℕ => x.factorization q) same
  rw [Nat.factorization_gcd lx a,Nat.factorization_gcd lx b]
  rw [Nat.factorization_gcd (pos i hi) a,Nat.factorization_gcd (pos i hi) b] at vals
  simp only [Finsupp.inf_apply] at vals ⊢
  change min ((S.lcm Nat.fib).factorization q) _ = min ((S.lcm Nat.fib).factorization q) _
  rw [Finset.factorization_lcm pos,hmax]
  exact vals

#print axioms divisor_profile
#print axioms gcd_profile
#print axioms drop_prime
end FibOffset
