import Mathlib
import OMAStatements.S_oeis_a389368

namespace FiveMinusThree
open OMA.S_oeis_a389368

/- The exact edges and reduction to odd inputs are from Air-crypto's upstream R2. -/
def regular (n : ℕ) : Prop := 0<n ∧ ¬ 2∣n ∧ ¬ 3∣n

theorem split_a (n : ℕ) : a n=ordCompl[3] (ordCompl[2] (5*A007310 n+1)) := by
  let m := 5*A007310 n+1
  change m / (2 ^ (m.factorization 2) * 3 ^ (m.factorization 3)) =
    (ordCompl[2] m) / (3^((ordCompl[2] m).factorization 3))
  rw [Nat.factorization_ordCompl,Finsupp.erase_ne (by decide : 3≠2)]
  exact (Nat.div_div_eq_div_mul _ _ _).symm

theorem regular_next (n : ℕ) : regular (a n) := by
  let m := 5*A007310 n+1
  have hm : m≠0 := by dsimp [m]; omega
  have h2 := Nat.ordCompl_pos 2 hm
  have h3 := Nat.ordCompl_pos 3 h2.ne'
  rw [split_a]
  change regular (ordCompl[3] (ordCompl[2] m))
  exact ⟨h3,fun h => (Nat.not_dvd_ordCompl Nat.prime_two hm)
    (h.trans (Nat.ordCompl_dvd _ 3)),Nat.not_dvd_ordCompl Nat.prime_three h2.ne'⟩

theorem odd_step (x : ℕ) (h : regular x) : a x=ordCompl[2] (5*x-3) := by
  obtain ⟨hp,h2,h3⟩ := h
  have hx : x%2=1 := by omega
  have hnum : 5*A007310 x+1 = 3*(5*x-3) := by simp [A007310,hx]; omega
  have nd3 : ¬ 3∣(5*x-3) := by omega
  rw [split_a,hnum,Nat.ordCompl_mul]
  have k : ordCompl[2] 3=3 := (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).2 (Or.inr (by decide))
  rw [k,Nat.ordCompl_mul]
  have m : ordCompl[3] 3=1 := by simpa using (Nat.ordCompl_self_pow (k:=1) Nat.prime_three)
  rw [m,one_mul]
  exact (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_three).2
    (Or.inr (fun h => nd3 (h.trans (Nat.ordCompl_dvd _ 2))))

theorem edge (x : ℕ) (hr : regular x) :
    2^((5*x-3).factorization 2)*a x+3=5*x := by
  rw [odd_step x hr,Nat.ordProj_mul_ordCompl_eq_self]
  have := hr.1; omega

theorem edge_of_certificate (x y e : ℕ) (h : regular x) (hn : ¬2∣y)
    (he : 2^e*y+3=5*x) : a x=y := by
  rw [odd_step x h,show 5*x-3=2^e*y by omega,Nat.ordCompl_self_pow_mul _ _ Nat.prime_two]
  exact (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).2 (Or.inr hn)


def ex (x : ℕ) := (5*x-3).factorization 2
def total : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t+1,x => ex x + total t (a x)
def defect : ℕ → ℕ → ℕ
  | 0, _ => 0
  | t+1,x => 5^t + 2^(ex x)*defect t (a x)

theorem affine (t x : ℕ) (h : regular x) :
    2^(total t x) * a^[t] x + 3*defect t x = 5^t*x := by
  induction t generalizing x with
  | zero => simp [total,defect]
  | succ t ih =>
    have s := edge x h
    change 2^(ex x)*a x+3=5*x at s
    have e := ih (a x) (regular_next x)
    simp only [total,defect,Function.iterate_succ_apply,pow_add,pow_succ]
    nlinarith only [congrArg (fun z : ℕ => 2^(ex x)*z) e,
      congrArg (fun z : ℕ => 5^t*z) s]

theorem linear_min (t x m : ℕ) (h : regular x) (above : ∀ i ≤ t, m ≤ a^[i] x) :
    m * defect t x ≤ t * 5^(t-1)*x := by
  induction t generalizing x with
  | zero => simp [defect]
  | succ t ih =>
    have xm : m ≤ x := by simpa using above 0 (by omega)
    have aq := regular_next x
    have bound := ih (a x) aq (fun i hi => by simpa [Function.iterate_succ_apply] using above (i+1) (by omega))
    have e := edge x h
    change 2^(ex x)*a x+3=5*x at e
    cases t with
    | zero => simpa [defect] using xm
    | succ k =>
      simp only [defect,Nat.add_sub_cancel,pow_succ] at bound ⊢
      have b := Nat.mul_le_mul_left (2^(ex x)) bound
      have c := Nat.mul_le_mul_left (5^k*5) xm
      have f := Nat.mul_le_mul_left ((k+1)*5^k) (show 2^(ex x)*a x ≤ 5*x by omega)
      nlinarith only [b,c,f]

theorem ceiling (t m : ℕ) (ht : 0<t) (hr : regular m)
    (above : ∀ i ≤ t, m ≤ a^[i] m) (ret : a^[t] m=m) :
    m*(5^t-2^(total t m)) ≤ 3*t*5^(t-1) := by
  have f := affine t m hr
  rw [ret] at f
  have p := linear_min t m m hr above
  have small : 2^(total t m) ≤ 5^t := by
    apply Nat.le_of_mul_le_mul_right _ hr.1
    omega
  have e : 5^t-2^(total t m)+2^(total t m)=5^t := Nat.sub_add_cancel small
  apply Nat.le_of_mul_le_mul_right _ hr.1
  nlinarith only [f,p,congrArg (fun z : ℕ => m*m*z) e,
    congrArg (fun z : ℕ => m*z) f]
#print axioms affine
#print axioms linear_min
#print axioms ceiling
end FiveMinusThree
