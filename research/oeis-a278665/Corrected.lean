import OMAStatements.S_oeis_a278665
import Mathlib

/-!
# Rule 62 and the generating function of OEIS A278665

The local cellular pattern and its induction (gB through nb) are reused
from the project's merged proof of A270080 by @max-otc (PR 53091):
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a270080.lean
Credit for the A278665 proof: @PythonProgrammer77.
The state bridge, decimal weights, recurrence with its exact exceptional
index, and the rational generating function concern the original axis
sequence introduced by Robert Price and conjectured by Colin Barker.
-/

namespace BarkerAxis
open OMA.S_oeis_a278665

def gB (t d : ℕ) : Bool := decide (d ≤ t ∧ (d % 2 = 0 ∨ t ≤ d + 1))

def aB (t d : ℕ) : Bool := decide (d ≤ t ∧ (t ≤ d + 1 ∨ ((t = d + 4 ∨ t = d + 5) ∧
  (d % 4 = 1 ∨ d % 4 = 2)) ∨ (d + 6 ≤ t ∧ d % 2 = 0)))

def PN (t a b : ℕ) : Bool :=
  if a = 0 ∧ b = 0 then decide (t ≤ 1) else if a = 0 ∨ b = 0 then aB t (a + b) else gB t (a + b)

def am (a : ℕ) : ℕ := if a = 0 then 1 else a - 1

def R (c n1 n2 n3 n4 : Bool) : Bool :=
  Nat.testBit 62 (c.toNat + 2 * (n1.toNat + n2.toNat + n3.toNat + n4.toNat))

theorem R_eq (c n1 n2 n3 n4 : Bool) : R c n1 n2 n3 n4 =
    ((c || n1 || n2 || n3 || n4) && !(n1 && n2 && n3) && !(n1 && n2 && n4) &&
      !(n1 && n3 && n4) && !(n2 && n3 && n4)) := by
  cases c <;> cases n1 <;> cases n2 <;> cases n3 <;> cases n4 <;> decide

theorem R_sw1 (c n1 n2 n3 n4 : Bool) : R c n1 n2 n3 n4 = R c n2 n1 n3 n4 := by
  cases c <;> cases n1 <;> cases n2 <;> cases n3 <;> cases n4 <;> decide

theorem R_sw2 (c n1 n2 n3 n4 : Bool) : R c n1 n2 n3 n4 = R c n1 n2 n4 n3 := by
  cases c <;> cases n1 <;> cases n2 <;> cases n3 <;> cases n4 <;> decide

theorem R_true (c n1 n2 n3 n4 : Bool) : R c n1 n2 n3 n4 = true ↔
    ((c = true ∨ n1 = true ∨ n2 = true ∨ n3 = true ∨ n4 = true) ∧
      ¬(n1 = true ∧ n2 = true ∧ n3 = true) ∧ ¬(n1 = true ∧ n2 = true ∧ n4 = true) ∧
      ¬(n1 = true ∧ n3 = true ∧ n4 = true) ∧ ¬(n2 = true ∧ n3 = true ∧ n4 = true)) := by
  cases c <;> cases n1 <;> cases n2 <;> cases n3 <;> cases n4 <;> decide

theorem gB_true (t d : ℕ) : gB t d = true ↔ (d ≤ t ∧ (d % 2 = 0 ∨ t ≤ d + 1)) := by
  simp [gB]

theorem aB_true (t d : ℕ) : aB t d = true ↔ (d ≤ t ∧ (t ≤ d + 1 ∨ ((t = d + 4 ∨ t = d + 5) ∧
    (d % 4 = 1 ∨ d % 4 = 2)) ∨ (d + 6 ≤ t ∧ d % 2 = 0))) := by
  simp [aB]

theorem gB_false (t d : ℕ) : gB t d = false ↔ ¬(d ≤ t ∧ (d % 2 = 0 ∨ t ≤ d + 1)) := by
  simp [gB]

theorem aB_false (t d : ℕ) : aB t d = false ↔ ¬(d ≤ t ∧ (t ≤ d + 1 ∨ ((t = d + 4 ∨ t = d + 5) ∧
    (d % 4 = 1 ∨ d % 4 = 2)) ∨ (d + 6 ≤ t ∧ d % 2 = 0))) := by
  simp [aB]

theorem dt_true (t : ℕ) : decide (t ≤ 1) = true ↔ t ≤ 1 := by simp

theorem L_A (t d p q r s : ℕ) (hd : 4 ≤ d) (hp : p = d + 1) (hq : q + 1 = d) (hr : r = d + 1)
    (hs : s + 1 = d) : gB (t + 1) d = R (gB t d) (gB t p) (gB t q) (gB t r) (gB t s) := by
  rw [show s = q by omega]
  subst hp hr hq
  cases h0 : gB (t + 1) (q + 1) <;> cases h1 : gB t (q + 1) <;> cases h2 : gB t (q + 1 + 1) <;>
    cases h3 : gB t q <;> simp only [gB_true, gB_false] at h0 h1 h2 h3 <;> first | decide | omega

theorem L_B1 (t d p q r s : ℕ) (hd : 3 ≤ d) (hp : p = d + 1) (hq : q + 1 = d) (hr : r = d + 1)
    (hs : s + 1 = d) : gB (t + 1) d = R (gB t d) (gB t p) (aB t q) (gB t r) (gB t s) := by
  rw [show s = q by omega]
  subst hp hr hq
  cases h0 : gB (t + 1) (q + 1) <;> cases h1 : gB t (q + 1) <;> cases h2 : gB t (q + 1 + 1) <;>
    cases h3 : gB t q <;> cases h4 : aB t q <;>
    simp only [gB_true, gB_false, aB_true, aB_false] at h0 h1 h2 h3 h4 <;> first | decide | omega

theorem L_B2 (t d p q r s : ℕ) (hd : 3 ≤ d) (hp : p = d + 1) (hq : q + 1 = d) (hr : r = d + 1)
    (hs : s + 1 = d) : gB (t + 1) d = R (gB t d) (gB t p) (gB t q) (gB t r) (aB t s) := by
  rw [show s = q by omega]
  subst hp hr hq
  cases h0 : gB (t + 1) (q + 1) <;> cases h1 : gB t (q + 1) <;> cases h2 : gB t (q + 1 + 1) <;>
    cases h3 : gB t q <;> cases h4 : aB t q <;>
    simp only [gB_true, gB_false, aB_true, aB_false] at h0 h1 h2 h3 h4 <;> first | decide | omega

theorem L_D1 (t d p p' r s : ℕ) (hd : 2 ≤ d) (hp : p = d + 1) (hp' : p' = d + 1) (hr : r = d + 1)
    (hs : s + 1 = d) : aB (t + 1) d = R (aB t d) (gB t p) (gB t p') (aB t r) (aB t s) := by
  subst hp hp' hr hs
  cases h0 : aB (t + 1) (s + 1) <;> cases h1 : aB t (s + 1) <;> cases h2 : gB t (s + 1 + 1) <;>
    cases h3 : aB t (s + 1 + 1) <;> cases h4 : aB t s <;>
    simp only [gB_true, gB_false, aB_true, aB_false] at h0 h1 h2 h3 h4 <;> first | decide | omega

theorem L_D2 (t d p p' r s : ℕ) (hd : 2 ≤ d) (hp : p = d + 1) (hp' : p' = d + 1) (hr : r = d + 1)
    (hs : s + 1 = d) : aB (t + 1) d = R (aB t d) (aB t r) (aB t s) (gB t p) (gB t p') := by
  subst hp hp' hr hs
  cases h0 : aB (t + 1) (s + 1) <;> cases h1 : aB t (s + 1) <;> cases h2 : gB t (s + 1 + 1) <;>
    cases h3 : aB t (s + 1 + 1) <;> cases h4 : aB t s <;>
    simp only [gB_true, gB_false, aB_true, aB_false] at h0 h1 h2 h3 h4 <;> first | decide | omega

theorem L_C (t : ℕ) : gB (t + 1) 2 = R (gB t 2) (gB t 3) (aB t 1) (gB t 3) (aB t 1) := by
  rcases Nat.lt_or_ge t 9 with h | h
  · interval_cases t <;> decide
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 9 := ⟨t - 9, by omega⟩
    simp [R_eq, gB, aB]

theorem L_E1 (t : ℕ) : aB (t + 1) 1 = R (aB t 1) (gB t 2) (gB t 2) (aB t 2) (decide (t ≤ 1)) := by
  rcases Nat.lt_or_ge t 9 with h | h
  · interval_cases t <;> decide
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 9 := ⟨t - 9, by omega⟩
    simp [R_eq, gB, aB]

theorem L_E2 (t : ℕ) : aB (t + 1) 1 = R (aB t 1) (aB t 2) (decide (t ≤ 1)) (gB t 2) (gB t 2) := by
  rcases Nat.lt_or_ge t 9 with h | h
  · interval_cases t <;> decide
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 9 := ⟨t - 9, by omega⟩
    simp [R_eq, gB, aB]

theorem L_F (t : ℕ) : decide (t = 0) = R (decide (t ≤ 1)) (aB t 1) (aB t 1) (aB t 1) (aB t 1) := by
  rcases Nat.lt_or_ge t 9 with h | h
  · interval_cases t <;> decide
  · obtain ⟨s, rfl⟩ : ∃ s, t = s + 9 := ⟨t - 9, by omega⟩
    simp [R_eq, gB, aB]

theorem stepN (t a b : ℕ) : PN (t + 1) a b =
    R (PN t a b) (PN t (a + 1) b) (PN t (am a) b) (PN t a (b + 1)) (PN t a (am b)) := by
  rcases Nat.lt_or_ge a 2 with ha | ha <;> rcases Nat.lt_or_ge b 2 with hb | hb
  · interval_cases a <;> interval_cases b <;> simp [PN, am]
    · exact L_F t
    · exact L_E1 t
    · exact L_E2 t
    · exact L_C t
  · obtain ⟨b, rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
    interval_cases a <;> simp [PN, am]
    · apply L_D1 <;> omega
    · apply L_B1 <;> omega
  · obtain ⟨a, rfl⟩ : ∃ a', a = a' + 2 := ⟨a - 2, by omega⟩
    interval_cases b <;> simp [PN, am]
    · apply L_D2 <;> omega
    · apply L_B2 <;> omega
  · obtain ⟨a, rfl⟩ : ∃ a', a = a' + 2 := ⟨a - 2, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
    simp [PN, am]
    apply L_A <;> omega

theorem nb (i : ℤ) : ((i + 1).natAbs = i.natAbs + 1 ∧ (i - 1).natAbs = am i.natAbs) ∨
    ((i + 1).natAbs = am i.natAbs ∧ (i - 1).natAbs = i.natAbs + 1) := by
  unfold am
  split_ifs with h <;> omega

theorem state_eq (t : ℕ) : ∀ i j : ℤ, state t i j = PN t i.natAbs j.natAbs := by
  induction t with
  | zero =>
    intro i j
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [state, PN, aB, gB, hi, hj]
  | succ t ih =>
    intro i j
    show ca 62 (state t i j) _=_
    have compat (c l r b u : Bool) :
        ca 62 c (l.toNat+r.toNat+b.toNat+u.toNat)=R c r l u b := by
      unfold ca R
      congr 1
      omega
    rw [compat]
    simp only [ih]
    rw [stepN]
    rcases nb i with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases nb j with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      rw [h1, h2, h3, h4]
    · exact R_sw2 _ _ _ _ _
    · exact R_sw1 _ _ _ _ _
    · exact (R_sw1 _ _ _ _ _).trans (R_sw2 _ _ _ _ _)


end BarkerAxis

namespace BarkerAxis
open OMA.S_oeis_a278665

def digitTerm (t k : ℕ) : ℕ := if PN t k 0 then 10^(t-k) else 0
def axisValue (t : ℕ) := ∑ k ∈ Finset.range (t+1), digitTerm t k

theorem axis_eq (t : ℕ) : a t=axisValue t := by
  unfold a axisValue
  apply Finset.sum_congr rfl
  intro k _
  simp [digitTerm,state_eq,ite_mul]

lemma shift_digit (t k : ℕ) :
    digitTerm (t+4) (5+k)=digitTerm t (1+k) := by
  have eqn : PN (t+4) (5+k) 0=PN t (1+k) 0 := by
    simp only [PN,show 5+k≠0 by omega,show 1+k≠0 by omega,
      false_and,false_or,if_false,if_true,Nat.add_zero]
    cases h : aB t (1+k) with
    | false =>
      apply (aB_false _ _).mpr
      have := (aB_false _ _).mp h
      omega
    | true =>
      apply (aB_true _ _).mpr
      have := (aB_true _ _).mp h
      omega
  simp only [digitTerm,eqn,show t+4-(5+k)=t-(1+k) by omega]

theorem shift_four (t : ℕ) (ht : 6≤t) :
    a (t+4)=a t+101*10^t := by
  have bits (d : ℕ) (hd : d<5) : PN (t+4) d 0=decide (d=2 ∨ d=4) := by
    interval_cases d <;> simp [PN,aB] <;> omega
  have front : ∑ k ∈ Finset.range 5, digitTerm (t+4) k = 101*10^t := by
    simp [Finset.sum_range_succ,digitTerm,bits _ (by decide : 4<5),
      bits _ (by decide : 3<5),bits _ (by decide : 2<5),
      bits _ (by decide : 1<5),bits _ (by decide : 0<5),
      show t+4-2=t+2 by omega,pow_add]
    <;> ring
  rw [axis_eq,axis_eq]
  unfold axisValue
  rw [show t+4+1=5+t by omega,Finset.sum_range_add,front,
      show t+1=1+t by omega,Finset.sum_range_add]
  have origin : digitTerm t 0=0 := by simp [digitTerm,PN,show ¬t≤1 by omega]
  simp only [shift_digit,Finset.sum_range_one,origin,zero_add]
  omega

theorem recur_move (t : ℕ) (ht : 6≤t) :
    (a (t+5):ℤ)=10*a (t+4)+a (t+1)-10*a t := by
  have A : (a (t+4):ℤ)=(a t:ℤ)+101*(10:ℤ)^t := by exact_mod_cast shift_four t ht
  have B : (a (t+5):ℤ)=(a (t+1):ℤ)+101*(10:ℤ)^(t+1) := by exact_mod_cast shift_four (t+1) (by omega)
  rw [A,B,pow_succ]
  ring

def recurrenceAt (n : ℕ) : Prop :=
  (a n:ℤ)=10*a (n-1)+a (n-4)-10*a (n-5)

theorem recur_from (n : ℕ) (hn : 10<n) : recurrenceAt n := by
  have h:=recur_move (n-5) (by omega)
  rw [show n-5+5=n by omega,show n-5+4=n-1 by omega,show n-5+1=n-4 by omega] at h
  exact h

theorem exact_recurrence (n : ℕ) (hn : 7<n) : recurrenceAt n ↔ n≠10 := by
  by_cases hi : 10<n
  · exact iff_of_true (recur_from n hi) (by omega)
  · interval_cases n <;> simp only [recurrenceAt,axis_eq] <;> decide +kernel

end BarkerAxis

namespace BarkerAxis
open OMA.S_oeis_a278665 PowerSeries

theorem generating_function :
    mk (fun n => (a n : ℤ)) * ((1-X)*(1+X)*(1-10*X)*(1+X^2)) =
      (1+X-99*X^2-99*X^3-100*X^4+9900*X^5+10000*X^6-1000000*X^7+1000000*X^10 : PowerSeries ℤ) := by
  let S := mk (fun n => (a n : ℤ))
  have D : S*((1-X)*(1+X)*(1-10*X)*(1+X^2)) =
      S*X^0*C 1 + S*X^1*C (-10) + S*X^4*C (-1) + S*X^5*C 10 := by
    simp only [map_neg,map_one,map_ofNat];ring
  have N : (1+X-99*X^2-99*X^3-100*X^4+9900*X^5+10000*X^6-1000000*X^7+1000000*X^10 : PowerSeries ℤ) =
      X^0*C 1 + X^1*C 1 + X^2*C (-99) + X^3*C (-99) + X^4*C (-100) +
        X^5*C 9900 + X^6*C 10000 + X^7*C (-1000000) + X^10*C 1000000 := by
    simp only [map_neg,map_one,map_ofNat];ring
  change S*_=_
  rw [D,N]
  ext n
  simp only [map_add,coeff_mul_C,coeff_mul_X_pow',coeff_X_pow,S,coeff_mk]
  by_cases hn : n≤10
  · interval_cases n <;> simp only [axis_eq] <;> decide +kernel
  · have recn:=recur_from n (by omega)
    unfold recurrenceAt at recn
    simp only [if_pos (show 0≤n by omega),if_pos (show 1≤n by omega),
      if_pos (show 4≤n by omega),if_pos (show 5≤n by omega),
      if_neg (show n≠0 by omega),if_neg (show n≠1 by omega),
      if_neg (show n≠2 by omega),if_neg (show n≠3 by omega),if_neg (show n≠4 by omega),
      if_neg (show n≠5 by omega),if_neg (show n≠6 by omega),if_neg (show n≠7 by omega),
      if_neg (show n≠10 by omega),Nat.sub_zero] 
    linarith

/-- Both claims about the actual cellular automaton, including the exact
exception in the range printed by OEIS. -/
theorem intended :
    (∀ n, 7<n → (recurrenceAt n ↔ n≠10)) ∧
    mk (fun n => (a n : ℤ)) * ((1-X)*(1+X)*(1-10*X)*(1+X^2)) =
      (1+X-99*X^2-99*X^3-100*X^4+9900*X^5+10000*X^6-1000000*X^7+1000000*X^10 : PowerSeries ℤ) :=
  ⟨exact_recurrence,generating_function⟩
end BarkerAxis


/-- The project's catalogue retains the printed range. The certified
classification of the actual sequence supplies the failure at 10. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a278665.main) := by
  intro h
  exact ((BarkerAxis.intended.1 10 (by decide)).mp (h.1 10 (by decide))) rfl
