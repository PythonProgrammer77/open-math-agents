import Mathlib
import OMAStatements.S_oeis_a351871

/-! Partial results on Gerbicz's conjecture for the gcd recurrence.

The upstream sequence and the proposed classification are in OEIS A351871.
The orbit definitions are imported from the project's statement. The lower
bound on a periodic odd orbit uses an exact inverse calculation four terms
before a minimum and is independent of the period and maximum.
-/


namespace GcdOrbit

def update (x y : ℕ) : ℕ := x.gcd y + (x+y)/(x.gcd y)

theorem factor_step (g r s : ℕ) (hg : 0 < g) (h : r.Coprime s) :
    update (g*r) (g*s) = g+r+s := by
  have e : (g*r).gcd (g*s)=g := by rw [Nat.gcd_mul_left, h.gcd_eq_one, Nat.mul_one]
  simp only [update,e,← Nat.mul_add, Nat.mul_div_cancel_left _ hg]
  omega

/-- The exact incoming edges of a given pair, including the coprimality test.
The retained term is g*q and the new term is g+q+r. -/
theorem predecessors {x y z : ℕ} (hx : 0<x) :
    update z x = y ↔ ∃ g q r : ℕ, 0<g ∧ 0<q ∧ x=g*q ∧ z=g*r ∧
      y=g+q+r ∧ q.Coprime r := by
  constructor
  · intro eq
    let g := z.gcd x
    have pos : 0<g := Nat.gcd_pos_of_pos_right _ hx
    obtain ⟨q,hq⟩ := Nat.gcd_dvd_right z x
    obtain ⟨r,hr⟩ := Nat.gcd_dvd_left z x
    change x=g*q at hq
    change z=g*r at hr
    have cg : g*(r.gcd q)=g := by
      calc
        _ = (g*r).gcd (g*q) := (Nat.gcd_mul_left ..).symm
        _ = z.gcd x := by rw [←hr,←hq]
        _ = g := rfl
    have co : r.Coprime q := by
      change r.gcd q=1
      exact Nat.eq_of_mul_eq_mul_left pos (by simpa using cg : g*(r.gcd q)=g*1)
    have hqpos : 0<q := by
      by_contra! zero
      have qzero : q=0 := by omega
      rw [qzero,Nat.mul_zero] at hq
      omega
    refine ⟨g,q,r,pos,hqpos,hq,hr,?_,co.symm⟩
    rw [←eq,hr,hq,factor_step g r q pos co]
    omega
  · rintro ⟨g,q,r,hg,_,rfl,rfl,rfl,h⟩
    rw [factor_step g r q hg h.symm]
    omega

#print axioms predecessors
end GcdOrbit


namespace GcdOrbit

/-- The input pairs which can emit the least term in a positive periodic
orbit lie in a finite search indexed by the minimum alone. -/
theorem minimum_anchor {x y m : ℕ} (hm : 0 < m) (hx : m ≤ x) (hy : m ≤ y)
    (step : update x y=m) :
    ∃ g r s : ℕ, 1 < g ∧ 0 < r ∧ 0 < s ∧ r.Coprime s ∧
      m=g+r+s ∧ x=g*r ∧ y=g*s ∧ 4 * (x + y) ≤ m ^ 2 := by
  obtain ⟨g,s,r,hg,hs,hys,hxr,eq,co⟩ := (predecessors (by omega : 0 < y)).mp step
  have hr : 0 < r := by
    by_contra! h
    have rz : r=0 := by omega
    rw [rz,Nat.mul_zero] at hxr
    omega
  have hg' : 1 < g := by
    by_contra! h
    have one : g=1 := by omega
    rw [one,Nat.one_mul] at hys hxr
    omega
  refine ⟨g,r,s,hg',hr,hs,co.symm,by omega,hxr,hys,?_⟩
  rw [hxr,hys,eq]
  have hsq : 4*((g:ℤ)*r+g*s) ≤ (g+s+r)^2 := by
    nlinarith [sq_nonneg ((g : ℤ) - s - r)]
  exact_mod_cast hsq

#print axioms minimum_anchor
end GcdOrbit


namespace GcdOrbit

theorem energy_bound {u v w : ℕ} (hv : 0 < v) (h : update u v = w) :
    4*(u+v) ≤ w^2 := by
  obtain ⟨g,q,r,_,_,rfl,rfl,rfl,_⟩ := (predecessors hv).mp h
  have sq : 4*((g:ℤ)*r+g*q) ≤ (g+q+r)^2 := by
    nlinarith [sq_nonneg ((g : ℤ) - q - r)]
  exact_mod_cast sq

private theorem small_choices :
    ∀ (m : Fin 14) (x y : Fin 43), 0 < m.val → m.val ≤ x.val → m.val ≤ y.val →
    x.val % 2 = 1 → y.val % 2 = 1 → update x.val y.val = m.val →
    m.val=13 ∧ ((x.val=15 ∧ y.val=25) ∨ (x.val=25 ∧ y.val=15)) := by
  decide +kernel

private theorem exclude_pre :
    ∀ b : Fin 44, 13 ≤ b.val →
      update b.val 15 ≠ 25 ∧ (b.val ≤ 31 → update b.val 25 ≠ 15) := by
  decide +kernel

/-- An odd minimum of a periodic orbit cannot lie below 15. Four preceding
terms suffice; their magnitudes and the potential period are unrestricted. -/
theorem odd_local_min_ge15 {a b x y m : ℕ} (hm : 0 < m)
    (ma : m ≤ a) (mb : m ≤ b) (mx : m ≤ x) (my : m ≤ y)
    (om : m%2=1) (ox : x%2=1) (oy : y%2=1)
    (ab : update a b=x) (bx : update b x=y) (xy : update x y=m) : 15 ≤ m := by
  by_contra! small
  have le13 : m ≤ 13 := by omega
  have e₁ := energy_bound (by omega : 0 < b) ab
  have e₂ := energy_bound (by omega : 0 < x) bx
  have e₃ := energy_bound (by omega : 0 < y) xy
  have cap := (Nat.pow_le_pow_left le13 2)
  norm_num at cap
  have ch := small_choices ⟨m,by omega⟩ ⟨x,by omega⟩ ⟨y,by omega⟩ hm mx my ox oy xy
  change m=13 ∧ ((x=15 ∧ y=25) ∨ (x=25 ∧ y=15)) at ch
  obtain ⟨rfl,h|h⟩ := ch <;> obtain ⟨rfl,rfl⟩ := h
  · norm_num at e₁
    exact (exclude_pre ⟨b,by omega⟩ mb).1 bx
  · norm_num at e₂
    exact (exclude_pre ⟨b,by omega⟩ mb).2 (show b ≤ 31 by omega) bx

#print axioms odd_local_min_ge15
end GcdOrbit


namespace GcdOrbit

/-- Any periodic positive odd orbit has every term at least 15. There
is no upper bound on its terms or restriction on its period. -/
theorem periodic_odd_lower {f : ℕ → ℕ} {P : ℕ} (hp : 0 < P)
    (period : ∀ n, f (n+P)=f n) (odd : ∀ n, f n%2=1)
    (step : ∀ n, update (f n) (f (n+1))=f (n+2)) :
    ∀ n, 15 ≤ f n := by
  classical
  have exists_val : ∃ v, ∃ i, f i=v := ⟨_,0,rfl⟩
  let m := Nat.find exists_val
  obtain ⟨i,hi⟩ : ∃ i, f i=m := Nat.find_spec exists_val
  have least (k : ℕ) : m ≤ f k := Nat.find_min' exists_val ⟨k,rfl⟩
  have shift (n j : ℕ) : f (n+j*P)=f n := by
    induction j with
    | zero => simp
    | succ j h => simpa only [Nat.succ_mul,Nat.add_assoc] using
                    (show f ((n+j*P)+P)=f n from (period _).trans h)
  let t := i+4*P-4
  have endeq : f (t+4)=m := by
    have idx : t+4=i+4*P := by dsimp [t]; omega
    rw [idx,shift,hi]
  have sm := odd_local_min_ge15 (a:=f t) (b:=f (t+1)) (x:=f (t+2)) (y:=f (t+3))
    (m:=f (t+4)) (by have h := odd (t+4); omega)
    (endeq ▸ least _) (endeq ▸ least _) (endeq ▸ least _) (endeq ▸ least _)
    (odd _) (odd _) (odd _) (step t) (step (t+1)) (step (t+2))
  rw [endeq] at sm
  exact fun n => sm.trans (least n)

#print axioms periodic_odd_lower
end GcdOrbit


namespace GcdOrbit

/-- Once the sum of the two predecessors is bounded by C times their output,
either the gcd or the sum of the two coprime quotients is small. This makes
a finite split even when none of the three actual terms has a size bound. -/
theorem pivot_split {u v w C : ℕ} (hu : 0 < u) (hv : 0 < v)
    (step : update u v=w) (rel : u+v ≤ C*w) :
    ∃ g r s : ℕ, 0<g ∧ 0<r ∧ 0<s ∧ r.Coprime s ∧
    u=g*r ∧ v=g*s ∧ w=g+r+s ∧ (g ≤ 2*C ∨ r+s ≤ 2*C) := by
  obtain ⟨g,s,r,hg,hs,hv',hu',hw,co⟩ := (predecessors hv).mp step
  have hr : 0<r := by
    by_contra! h
    have hz : r=0 := by omega
    rw [hz,Nat.mul_zero] at hu'
    omega
  refine ⟨g,r,s,hg,hr,hs,co.symm,hu',hv',by omega,?_⟩
  rw [hu',hv',hw] at rel
  by_contra! large
  obtain ⟨h,j⟩ := large
  have part₁ := Nat.mul_lt_mul_of_pos_right h (by omega : 0 < r+s)
  have part₂ := Nat.mul_lt_mul_of_pos_right j hg
  nlinarith

#print axioms pivot_split
end GcdOrbit

namespace GcdOrbit
open OMA.S_oeis_a351871

theorem state_add (x y i j : ℕ) :
    st x y (i+j)=st (st x y i).1 (st x y i).2 j := by
  induction j with
  | zero => simp [st]
  | succ j ih =>
    exact congrArg (fun u : ℕ × ℕ => (u.2,update u.1 u.2)) ih

theorem odd_loop_refutes {x y p : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (ox : Odd x) (oy : Odd y) (hp : 0 < p) (loop : st x y p=(x,y)) :
    ¬(type_of% @OMA.S_oeis_a351871.main) := by
  intro claim
  have tail := (claim x y hx hy).1 ⟨ox,oy⟩
  obtain ⟨N,after⟩ := Filter.tendsto_atTop_atTop.mp tail (x+1)
  have repeats (k : ℕ) : st x y (k*p)=(x,y) := by
    induction k with
    | zero => simp [st]
    | succ k ih => rw [Nat.succ_mul,state_add,ih]; exact loop
  have far : N ≤ N*p := by simpa using Nat.mul_le_mul_left N hp
  have h := after (N*p) far
  change x+1 ≤ (st x y (N*p)).1 at h
  rw [repeats N] at h
  exact Nat.not_succ_le_self x h

#print axioms odd_loop_refutes
end GcdOrbit
