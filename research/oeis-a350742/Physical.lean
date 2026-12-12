import Density
namespace SquareSisyphus
open OMA.S_oeis_a350742

def value (t : ℕ) := (step^[t] (1,0)).1

lemma time_succ {k : ℕ} (hk : 0<k) : time (k+1)=time k+depth k+2 := by
  simp [time, Nat.ne_of_gt hk]

lemma time_lower {k : ℕ} (hk : 0<k) : 2*k ≤ time k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [time_succ hk];omega

lemma time_interval {t : ℕ} (ht : 2≤t) :
    ∃ k : ℕ, 0<k ∧ time k≤t ∧ t<time (k+1) := by
  induction t, ht using Nat.le_induction with
  | base =>
    refine ⟨1,by decide,by decide,?_⟩
    rw [time_succ (by decide : 0<1)]
    change 2<2+depth 1+2;omega
  | succ t ht ih =>
    obtain ⟨k,hk,lo,hi⟩ := ih
    by_cases h : t+1<time (k+1)
    · exact ⟨k,hk,by omega,h⟩
    · refine ⟨k+1,by omega,by omega,?_⟩
      rw [time_succ (by omega : 0<k+1)];omega

lemma first_in_pair {k : ℕ} (hk : 0<k) : value (time k+1)=valley k+(2*k)^2 := by
  unfold value
  rw [Function.iterate_succ_apply',marker hk]
  have h : valley k%2 ≠ 0 := by have o:= (valley_band hk).2.1;rw [Nat.odd_iff] at o;omega
  simp [step,h,show 2*k-1+1=2*k by omega]

lemma within_halving {k j : ℕ} (hk : 0<k) (hj : j≤depth k) :
    value (time k+2+j) = 2^(depth k-j)*valley (k+1) := by
  unfold value
  rw [show time k+2+j=j+(2+time k) by omega,Function.iterate_add_apply,
    Function.iterate_add_apply,marker hk,square_pair hk (valley_band hk).2.1,←valley_eq hk]
  nth_rw 1 [show depth k=j+(depth k-j) by omega]
  rw [pow_add,Nat.mul_assoc,halve_chain]

/-- Every small physical state lies near the marker of a small odd valley. -/
theorem near_marker {t B : ℕ} (ht : 2≤t) (hb : value t≤B) :
    ∃ k, 0<k ∧ k≤t ∧ valley k≤B ∧ time k≤t+B ∧ t≤time k+1 := by
  obtain ⟨k,hk,low,high⟩ := time_interval ht
  have bigger := time_lower hk
  rcases eq_or_lt_of_le low with eq|late
  · have r : value (time k)=valley k := by unfold value;rw [marker hk]
    rw [←eq,r] at hb
    exact ⟨k,hk,by omega,hb,by omega,by omega⟩
  by_cases h : t=time k+1
  · rw [h,first_in_pair hk] at hb
    exact ⟨k,hk,by omega,by omega,by omega,by omega⟩
  let j := t-(time k+2)
  have eq : time k+2+j=t := by dsimp [j];omega
  have ts := time_succ hk
  have hj : j≤depth k := by omega
  have z := within_halving hk hj
  rw [eq] at z
  have positive := (valley_band (show 0<k+1 by omega)).1
  have one : 1 ≤ 2^(depth k-j) := Nat.one_le_two_pow
  have vy : valley (k+1)≤value t := by
    rw [z];simpa using Nat.mul_le_mul_right (valley (k+1)) one
  have pw : 2^(depth k-j) ≤ value t := by
    rw [z];simpa using Nat.mul_le_mul_left (2^(depth k-j)) positive
  have dd := (depth k-j).lt_two_pow_self
  exact ⟨k+1,by omega,by omega,vy.trans hb,by omega,by omega⟩

#print axioms within_halving
#print axioms near_marker
end SquareSisyphus
