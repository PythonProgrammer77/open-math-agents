import Grid
import Transport
import OMAReductions.R_oeis_a292794_R1_H2_R1

/-! The multiplication inequality and the LCM-to-product comparison build
on adammcarter's Fibonacci index reduction (upstream reduction R1.H2.R1). -/
namespace FibOffset
open OMA.S_oeis_a292794
open OMA.R_oeis_a292794_R1_H2_R1 (fib_mul_le)

def triangular : ℕ → ℕ
  | 0 => 0
  | n+1 => triangular n+(n+1)

theorem twice_triangle (n : ℕ) : 2*triangular n=n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [triangular,Nat.mul_add,ih]; ring

theorem triangle_bound {n r : ℕ} (hn : 4 ≤ n) (hf : Nat.fib r ≤ fibLcm n) : 2*r≤n*(n+1) := by
  have prod (m : ℕ) (hm : 1 ≤ m) : ∏ i ∈ Finset.Icc 1 m, Nat.fib i ≤ Nat.fib (triangular m) := by
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      rw [Finset.prod_Icc_succ_top (by omega)]
      exact (Nat.mul_le_mul_right _ ih).trans (fib_mul_le _ _)
  have div : fibLcm n ∣ ∏ i ∈ Finset.Icc 1 n, Nat.fib i :=
    Finset.lcm_dvd fun i hi => Finset.dvd_prod_of_mem _ hi
  have pos : 0 < ∏ i ∈ Finset.Icc 1 n, Nat.fib i :=
    Finset.prod_pos fun i hi => Nat.fib_pos.mpr (by simp at hi; omega)
  have f := hf.trans ((Nat.le_of_dvd pos div).trans (prod n (by omega)))
  have t := twice_triangle n
  have ht : 2 ≤ triangular n := by nlinarith
  have : r ≤ triangular n := by
    by_contra! z
    exact ((Nat.fib_lt_fib ht).mpr z).not_ge f
  omega

/-- Every possible quotient for a violation in the remaining indices grows
at least exponentially in n. This holds uniformly for both types of index. -/
theorem uniform_barrier {n r u : ℕ} (hn : 16 ≤ n) (nr : n < r)
    (fr : Nat.fib r ≤ fibLcm n)
    (eq : fibLcm n = u*Nat.fib r+Nat.fib (r-1)) :
    Nat.fib (n/2-4) ≤ u+1 := by
  obtain ⟨l,d,j,hl,dn,hj,re,gap⟩ := grid hn nr (triangle_bound (by omega) fr)
  have dp : 1 ≤ d := by omega
  have ju : r=j-1+l*d+1 := by omega
  have jr : r-1=j-1+l*d := by omega
  have dL : Nat.fib d ∣ fibLcm n := Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨dp,dn⟩)
  have dt : Nat.fib d ∣ Nat.fib (l*d) := Nat.fib_dvd d (l*d) (dvd_mul_left d l)
  have v := transfer (k:=j-1) (t:=l*d) (u:=u) (by rw [←ju,←jr]; exact eq) dL dt
  rw [show j-1+1=j by omega] at v
  have fj : 0 < Nat.fib j := Nat.fib_pos.mpr hj
  have fprev : Nat.fib (r-1) < Nat.fib r :=
    (Nat.fib_lt_fib (by omega)).mpr (by omega)
  have up : 0 < u := by
    by_contra! z
    have u0 : u=0 := by omega
    simp [u0] at eq
    omega
  have good : 0 < u*Nat.fib j+Nat.fib (j-1) := by positivity
  have small := Nat.le_of_dvd good v
  have mono := Nat.fib_mono (show j+(n/2-4)≤d by omega)
  have le := (fib_mul_le j (n/2-4)).trans (mono.trans small)
  have jp := Nat.fib_mono (show j-1≤j by omega)
  have mult : Nat.fib j*Nat.fib (n/2-4) ≤ Nat.fib j*(u+1) := by nlinarith
  exact Nat.le_of_mul_le_mul_left mult fj

#print axioms triangle_bound
#print axioms uniform_barrier
end FibOffset
