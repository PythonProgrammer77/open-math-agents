import Norm
namespace FibOffset

/-- The Lucas sequence attached to the conjugate pair (α-u, β-u). -/
def quotientLucas (u : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | m+2 => (1-2*u)*quotientLucas u (m+1)-(u^2-u-1)*quotientLucas u m

theorem stride (s k : ℕ) :
    (Nat.fib (k+2*(s+1)):ℤ) =
      (Nat.fib s+ (Nat.fib (s+2):ℤ))*Nat.fib (k+(s+1)) -
        (-1:ℤ)^(s+1)*Nat.fib k := by
  have h := determinant (s+1) k
  rw [Nat.add_comm (s+1) k] at h
  have exp := Nat.fib_add (k+(s+1)) s
  have add : (Nat.fib (k+2*(s+1)):ℤ) =
      (Nat.fib (k+(s+1)):ℤ)*Nat.fib s+
        (Nat.fib (k+(s+1)+1):ℤ)*Nat.fib (s+1) := by
    rw [show k+2*(s+1)=k+(s+1)+s+1 by omega, exp]; push_cast; rfl
  rw [add]; linear_combination -h

/-- Multiplying the Fibonacci index by m transforms the quotient to the mth
term of an explicit integer Lucas sequence modulo the entire LCM. -/
theorem multiples {L u s : ℕ} (eq : L=u*Nat.fib (s+1)+Nat.fib s) (m : ℕ) :
    (Nat.fib (s+1):ZMod L)^m * (quotientLucas u m : ZMod L) =
      (Nat.fib (m*(s+1)):ZMod L) := by
  let B : ZMod L := Nat.fib (s+1)
  have cz : (L:ZMod L)=0 := ZMod.natCast_self L
  have ev : (0:ZMod L) = (u:ZMod L)*B+Nat.fib s := by
    have z := congrArg (fun x:ℕ => (x:ZMod L)) eq
    push_cast at z
    rw [cz] at z; exact z
  have pr : (1-2*(u:ZMod L))*B = Nat.fib s+(Nat.fib (s+2):ZMod L) := by
    rw [Nat.fib_add_two]; push_cast
    change _=Nat.fib s+(Nat.fib s+B)
    linear_combination 2*ev
  have qr : ((u:ZMod L)^2-u-1)*B^2 = (-1:ZMod L)^(s+1) := by
    have z := congrArg (fun x:ℤ => (x:ZMod L)) (norm_identity eq)
    push_cast at z
    rw [cz] at z
    simpa [B,pow_succ] using z
  change B^m * _=_
  induction m using Nat.twoStepInduction with
  | zero => simp [quotientLucas]
  | one => simp [quotientLucas,B]
  | more m h0 h1 =>
    have z := congrArg (fun x:ℤ => (x:ZMod L)) (stride s (m*(s+1)))
    push_cast at z
    rw [show (m+2)*(s+1)=m*(s+1)+2*(s+1) by ring,z]
    rw [quotientLucas]; push_cast
    calc _ = ((1-2*(u:ZMod L))*B) * (B^(m+1)*(quotientLucas u (m+1):ZMod L)) -
          (((u:ZMod L)^2-u-1)*B^2) * (B^m*(quotientLucas u m:ZMod L)) := by ring
         _ = _ := by rw [pr,qr,h0,h1,show (m+1)*(s+1)=m*(s+1)+(s+1) by ring]

#print axioms stride
#print axioms multiples
end FibOffset
