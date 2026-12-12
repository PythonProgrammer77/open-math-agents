import OMAStatements.S_oeis_a289111

namespace SubtractiveOffsets

/-! The covering-set duality is due to Filaseta, Finch and Kozek, J. Number Theory 128 (2008), 1916–1940, Lemma 4. -/

/-- A common-period covering system for the classical Riesel sequence. -/
def RieselCover (c H : ℕ) : Prop := ∀ r : ℕ, ∃ q : ℕ,
  q.Prime ∧ 2^H ≡ 1 [MOD q] ∧ c * 2^r ≡ 1 [MOD q]

/-- Reflecting the exponent transports a Riesel covering divisor to the
subtractive sequence, including exponents for which the difference is negative. -/
theorem reflect_cover {c H : ℕ} (pos : 0 < H) (cover : RieselCover c H) (k : ℕ) :
    ∃ q : ℕ, q.Prime ∧ 2^H ≡ 1 [MOD q] ∧ q ∣ ((c : ℤ) - 2^k).natAbs := by
  let r := H-k%H
  obtain ⟨q, prime, period, hit⟩ := cover r
  refine ⟨q, prime, period, ?_⟩
  have eq : r+k = H*(k/H+1) := by
    dsimp [r]
    rw [Nat.mul_add, Nat.mul_one]
    have := Nat.mod_add_div k H
    have := Nat.mod_lt k pos
    omega
  have ret : 2^(r+k) ≡ 1 [MOD q] := by
    simpa only [eq,pow_mul,one_pow] using period.pow (k/H+1)
  have h1 : c*2^(r+k) ≡ 2^k [MOD q] := by
    simpa only [pow_add,←mul_assoc,one_mul] using hit.mul_right (2^k)
  have h2 : c*2^(r+k) ≡ c [MOD q] := by simpa using ret.mul_left c
  have h := Nat.modEq_iff_dvd.mp (h1.symm.trans h2)
  simpa using Int.natAbs_dvd_natAbs.mpr h

#print axioms reflect_cover
open OMA.S_oeis_a289111

/-- If an odd offset is a square, every even exponent supplies an algebraic
factor. The explicit distance condition rules out unit factors on either side. -/
theorem square_even_composite (u n : ℕ)
    (far : 1 < ((u : ℤ) - 2^n).natAbs) (large : 1 < u+2^n) :
    Composite (((u : ℤ)^2 - 2^(2*n)).natAbs) := by
  have split : (u : ℤ)^2 - 2^(2*n) = ((u : ℤ) - 2^n)*(u+2^n) := by
    rw [Nat.mul_comm 2 n,pow_mul]
    ring
  rw [split,Int.natAbs_mul]
  have other : 1 < ((u : ℤ)+2^n).natAbs := by
    have eq : (u : ℤ)+2^n = ((u+2^n : ℕ) : ℤ) := by push_cast; rfl
    rw [eq,Int.natAbs_natCast]
    exact large
  exact ⟨by nlinarith, Nat.not_prime_mul (by omega) (by omega)⟩

#print axioms square_even_composite
/-- The covering prime is a proper divisor whenever the absolute difference
has reached the common period's power of two. This handles the tail without
testing exponents and makes the finite exceptions explicit. -/
theorem large_composite {c H k : ℕ} (pos : 0 < H) (cover : RieselCover c H)
    (large : 2^H ≤ ((c : ℤ)-2^k).natAbs) : Composite (((c : ℤ)-2^k).natAbs) := by
  obtain ⟨q, hq, period, dvd⟩ := reflect_cover pos cover k
  have growth : 1 < (2:ℕ)^H := one_lt_pow₀ (by decide) (by omega)
  have divret : q ∣ 2^H-1 := (Nat.modEq_iff_dvd' (by omega)).mp period.symm
  have bound := Nat.le_of_dvd (by omega : 0 < 2^H-1) divret
  refine ⟨by omega, fun prime => ?_⟩
  rcases (Nat.dvd_prime prime).mp dvd with h|h
  · exact hq.ne_one h
  · omega

#print axioms large_composite
end SubtractiveOffsets
