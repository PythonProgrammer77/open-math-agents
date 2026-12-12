import Reverse
namespace SquareSisyphus
open OMA.S_oeis_a350742

/-- Index k pairs squares (2k)^2 and (2k+1)^2, starting at k=1. -/
def valley : ℕ → ℕ
  | 0 => 1
  | k+1 => if k=0 then 1 else advance k (valley k)

lemma valley_succ {k : ℕ} (hk : 0<k) : valley (k+1)=advance k (valley k) := by
  simp [valley, Nat.ne_of_gt hk]

lemma inc_strict {i j : ℕ} (h : i<j) : inc i < inc j := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_lt h
  rw [hd];unfold inc;nlinarith

lemma valley_band {k : ℕ} (hk : 0<k) : 0<valley k ∧ Odd (valley k) ∧ valley k < inc k := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨by decide,by decide,by decide⟩
  | succ k hk ih =>
    rw [valley_succ hk]
    obtain ⟨h1,h2,h3⟩ := advance_band ih.2.1 ih.2.2
    exact ⟨h1,h2,h3.trans (inc_strict (by omega))⟩

def depth (k : ℕ) := (valley k+inc k).factorization 2

lemma valley_eq {k : ℕ} (hk : 0<k) :
    2^(depth k)*valley (k+1)=valley k+inc k := by
  rw [valley_succ hk]
  exact Nat.ordProj_mul_ordCompl_eq_self _ _

lemma halve_chain (e y j : ℕ) : step^[e] (2^e*y,j)=(y,j) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Function.iterate_succ_apply]
    rw [show 2^(e+1)*y=2*(2^e*y) by rw [pow_succ];ring]
    simpa [step] using ih

lemma square_pair {k u : ℕ} (hk : 0<k) (ho : Odd u) :
    step^[2] (u,2*k-1)=(u+inc k,2*k+1) := by
  have h1 : u%2 ≠ 0 := by obtain ⟨_,e⟩:=ho;omega
  have h2 : (u+(2*k)^2)%2 ≠ 0 := by
    have z : (2*k)^2=2*(2*k^2) := by ring
    rw [z];omega
  have eq : 2*k-1+1=2*k := by omega
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,step,if_neg h1,eq,if_neg h2]
  simp [inc,Nat.add_assoc]

lemma official_pair {k : ℕ} (hk : 0<k) :
    step^[depth k+2] (valley k,2*k-1)=(valley (k+1),2*(k+1)-1) := by
  rw [Function.iterate_add_apply,square_pair hk (valley_band hk).2.1,←valley_eq hk,halve_chain]
  congr 1

def time : ℕ → ℕ
  | 0 => 0
  | k+1 => if k=0 then 2 else time k+depth k+2

lemma marker {k : ℕ} (hk : 0<k) : step^[time k] (1,0)=(valley k,2*k-1) := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [time,if_neg (by omega)]
    rw [show time k+depth k+2=(depth k+2)+time k by omega,Function.iterate_add_apply,ih,official_pair hk]
#print axioms valley_band
#print axioms marker
end SquareSisyphus
