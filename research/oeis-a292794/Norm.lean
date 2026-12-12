import Transport
namespace FibOffset
open OMA.S_oeis_a292794

/-- Cassini expressed in terms of the quotient of a hypothetical violation. -/
theorem norm_identity {L u s : ℕ} (eq : L = u*Nat.fib (s+1)+Nat.fib s) :
    ((u:ℤ)^2-u-1)*((Nat.fib (s+1):ℤ)^2) =
      L*(((u:ℤ)-1)*Nat.fib (s+1)-Nat.fib s) - (-1:ℤ)^s := by
  have c := determinant s 1
  rw [show s+1+1=s+2 by omega,Nat.fib_add_two] at c
  simp only [Nat.fib_one,Int.natCast_one,mul_one,Int.natCast_add] at c
  have e : (L:ℤ)=(u:ℤ)*Nat.fib (s+1)+Nat.fib s := by exact_mod_cast eq
  rw [e,←c]; ring

theorem power_root {R : Type*} [CommRing R] (x : R) (hx : x^2=x+1) (k : ℕ) :
    x^(k+1)=(Nat.fib (k+1):R)*x+Nat.fib k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ x (k+1),ih,Nat.fib_add_two,Nat.cast_add]
    calc (_*x+_)*x = (Nat.fib (k+1):R)*x^2 + (Nat.fib k:R)*x := by ring
         _ = _ := by rw [hx]; ring

/-- A prime divisor of u²-u-1, other than five, occurs in F_(p-1). -/
theorem split_rank {p : ℕ} (hp : p.Prime) (p5 : p≠5) (u : ZMod p) (rt : u^2=u+1) :
    p ∣ Nat.fib (p-1) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let v := 1-u
  have vr : v^2=v+1 := by dsimp [v]; linear_combination rt
  have nz (w : ZMod p) (rr : w^2=w+1) : w ≠ 0 := by intro zero; simp [zero] at rr
  have diff : u≠v := by
    intro eq
    have er : 2*u=1 := by dsimp [v] at eq; linear_combination eq
    have five : (5 : ZMod p)=0 := by linear_combination (2*u-1)*er - 4*rt
    have pd := (ZMod.natCast_eq_zero_iff 5 p).mp five
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp pd with h|h
    · exact hp.ne_one h
    · exact p5 h
  have fm (w : ZMod p) (wr : w^2=w+1) : w^(p-1) = 1 := by
    simpa using FiniteField.pow_card_sub_one_eq_one w (nz w wr)
  have sf (w : ZMod p) (rr : w^2=w+1) :
      1=(Nat.fib (p-1):ZMod p)*w+Nat.fib (p-2) := by
    have h := power_root w rr (p-2)
    rw [show p-2+1=p-1 by have := hp.two_le; omega,fm w rr] at h
    exact h
  have prod : (Nat.fib (p-1):ZMod p)*(u-v)=0 := by linear_combination (sf v vr) - (sf u rt)
  exact (ZMod.natCast_eq_zero_iff _ _).mp ((mul_eq_zero.mp prod).resolve_right (sub_ne_zero.mpr diff))

#print axioms norm_identity
#print axioms split_rank
end FibOffset
