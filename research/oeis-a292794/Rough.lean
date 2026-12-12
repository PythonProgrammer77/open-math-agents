import Norm
namespace FibOffset
open OMA.S_oeis_a292794

/-- No prime dividing the LCM can divide the quadratic norm of the quotient. -/
theorem norm_unit {p L u s : ℕ} (hp : p.Prime) (d : p ∣ L)
    (eq : L=u*Nat.fib (s+1)+Nat.fib s) :
    ¬ (p:ℤ) ∣ (u:ℤ)^2-u-1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  intro dv
  have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr dv
  push_cast at zero
  have e := congrArg (fun z : ℤ => (z:ZMod p)) (norm_identity eq)
  push_cast at e
  rw [zero,(ZMod.natCast_eq_zero_iff L p).mpr d] at e
  have ne : (-1 : ZMod p)^s ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  simp [ne] at e

/-- Every prime divisor of u²-u-1 is greater than n+1 at a violation. -/
theorem norm_rough {n s u : ℕ} (hn : 5 ≤ n)
    (eq : fibLcm n=u*Nat.fib (s+1)+Nat.fib s)
    {p : ℕ} (hp : p.Prime) (dv : (p:ℤ) ∣ (u:ℤ)^2-u-1) : n+1 < p := by
  by_contra! lim
  apply norm_unit hp (L:=fibLcm n) _ eq dv
  by_cases same : p=5
  · subst p
    have d : Nat.fib 5 ∣ fibLcm n := Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by decide,hn⟩)
    exact d
  let _ : Fact p.Prime := ⟨hp⟩
  have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr dv
  push_cast at zero
  have root : (u:ZMod p)^2=u+1 := by linear_combination zero
  have d : Nat.fib (p-1) ∣ fibLcm n := Finset.dvd_lcm (Finset.mem_Icc.mpr
    ⟨by have := hp.two_le; omega,by omega⟩)
  exact (split_rank hp same (u:ZMod p) root).trans d

#print axioms norm_unit
#print axioms norm_rough
end FibOffset
