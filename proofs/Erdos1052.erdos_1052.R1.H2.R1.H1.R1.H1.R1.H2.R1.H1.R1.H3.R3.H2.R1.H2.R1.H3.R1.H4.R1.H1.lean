import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1_H3_R1_H4_R1

/-! Classify the first two primes of the residual equation in the two-one-one
valuation profile of Erdős 1052. Above 73, the least prime must be 127.
The next prime belongs to {991, 1151, 1471, 1523}. A certified directed
forest bound excludes the other branches. Smooth roots are ranked by their
individual path bounds, retaining distinct roots even when the bound is equal.
The finite Mersenne contribution uses the same path bound. The inherited
forest constructions and dyadic enumeration are credited below. -/
/-!
# Forest bounds for the exponent-eleven census of Erdős problem 1052

The census through `below_two` comes from `Erdos1052ElevenCensus.lean`.
The remaining forest bounds come from `RapidFourRemaining.lean` through
`coverage_bound`. Their state records whether 37 is present and the unused
factors of three. Both choices of side are covered.

The nine-prime normalization follows PR #41536 and @studer's six-prime balance
in PR #35627. The finite candidate and Mersenne arguments build on MatriX-'s
PR #42675 and @studer's prime-path inequalities. The upstream prime-source
lemmas are due to @adammcarter and @Dugongue. @npnelson and @huurou supplied
earlier numerical evidence for the exponent-eleven support restrictions.
The structural reduction identifying 19 and the two branches is PR #43647.

The source census targets Lean 4.33.1 and formal-conjectures commit
9097e2f90e66d2f6244209cb1c07f7120d17ec53.
-/

namespace Core243Event
def products (H : Nat) : List Nat → List Nat
  | [] => if 1 ≤ H then [1] else []
  | c :: cs =>
    let rest := products H cs
    rest ++ (rest.map (fun d => c*d)).filter (fun d => decide (d ≤ H))
theorem products_filter_complete (H : Nat) (slots : List Nat) (f : Nat → Bool)
    (hp : ∀ c ∈ slots, 0 < c) (hH : (slots.filter f).prod ≤ H) :
    (slots.filter f).prod ∈ products H slots := by
  induction slots with
  | nil =>
    have h1 : 1 ≤ H := by simpa using hH
    simp [products,h1]
  | cons c cs ih =>
    have hc : 0 < c := hp c (by simp)
    have hcs : ∀ d ∈ cs, 0 < d := fun d hd => hp d (by simp [hd])
    by_cases hf : f c = true
    · have hprod : c * (cs.filter f).prod ≤ H := by
        simpa [hf] using hH
      have htail : (cs.filter f).prod ≤ H := by
        calc
          (cs.filter f).prod = 1 * (cs.filter f).prod := by simp
          _ ≤ c * (cs.filter f).prod := Nat.mul_le_mul_right _ (by omega)
          _ ≤ H := hprod
      have hm := ih hcs htail
      have hfilter : (c::cs).filter f = c :: cs.filter f := by simp [hf]
      rw [hfilter,List.prod_cons,products,List.mem_append]
      right
      exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,hm,rfl⟩,decide_eq_true_eq.mpr hprod⟩
    · have hf' : f c = false := by cases hfc : f c <;> simp_all
      have htail : (cs.filter f).prod ≤ H := by simpa [hf'] using hH
      have hfilter : (c::cs).filter f = cs.filter f := by simp [hf']
      rw [hfilter,products,List.mem_append]
      exact Or.inl (ih hcs htail)
def doubles (H : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, z => if z ≤ H then z :: doubles H fuel (2*z) else []
theorem doubles_complete (H fuel z k : Nat) (hk : k < fuel)
    (hH : z*2^k ≤ H) : z*2^k ∈ doubles H fuel z := by
  induction fuel generalizing z k with
  | zero => omega
  | succ n ih =>
    have hz : z ≤ H := calc
      z = z*1 := by simp
      _ ≤ z*2^k := Nat.mul_le_mul_left _ (by
        have h : 0 < (2:Nat)^k := by positivity
        omega)
      _ ≤ H := hH
    rw [doubles, if_pos hz]
    cases k with
    | zero => simp
    | succ k =>
      have hval : z*2^(k+1) = (2*z)*2^k := by rw [pow_succ]; ac_rfl
      rw [hval] at hH ⊢
      exact List.mem_cons_of_mem _ (ih (2*z) k (by omega) hH)
def shifts (K b hi : Nat) (slots : List Nat) : List Nat :=
  (products (hi+1) slots).flatMap fun d =>
    (List.range (b+1)).flatMap fun j =>
      doubles (hi+1) K (2*(3^j*d))
def candidates (K b lo hi : Nat) (slots : List Nat) : List Nat :=
  ((shifts K b hi slots).map (fun z => z-1)).filter
    (fun p => decide (lo < p ∧ p ≤ hi))
theorem candidate_of_form {K b lo hi p k j : Nat} {slots : List Nat}
    (f : Nat → Bool) (hslots : ∀ c ∈ slots, 0 < c)
    (hk : 1 ≤ k) (hkK : k ≤ K) (hjb : j ≤ b)
    (hlo : lo < p) (hhi : p ≤ hi)
    (hform : p+1 = 2^k*3^j*(slots.filter f).prod) :
    p ∈ candidates K b lo hi slots := by
  let d := (slots.filter f).prod
  have hd : d ≤ hi+1 := by
    have hpow : 1 ≤ 2^k*3^j := by
      have hpos : 0 < (2:Nat)^k*3^j := by positivity
      omega
    calc
      d = 1*d := by simp
      _ ≤ (2^k*3^j)*d := Nat.mul_le_mul_right _ hpow
      _ = p+1 := hform.symm
      _ ≤ hi+1 := by omega
  have hdm : d ∈ products (hi+1) slots := products_filter_complete _ _ f hslots hd
  obtain ⟨r,hr⟩ : ∃ r : Nat, k = r+1 := ⟨k-1,by omega⟩
  have hshift : p+1 = (2*(3^j*d))*2^r := by
    rw [hform,hr,pow_succ]
    change (2^r*2)*3^j*d = _
    ac_rfl
  have hm : p+1 ∈ shifts K b hi slots := by
    unfold shifts
    apply List.mem_flatMap.mpr
    refine ⟨d,hdm,?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨j,List.mem_range.mpr (by omega),?_⟩
    rw [hshift]
    exact doubles_complete _ _ _ _ (by omega) (by rw [← hshift]; omega)
  unfold candidates
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨p+1,hm,by omega⟩,
    decide_eq_true_eq.mpr ⟨hlo,hhi⟩⟩

def modPow (m a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | fuel+1, e =>
    if e=0 then 1 % m else
      let r := modPow m a fuel (e/2)
      (r*r*(a^(e%2))) % m
theorem modPow_lt (m a fuel e : Nat) (hm : 0 < m) :
    modPow m a fuel e < m := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel =>
    simp only [modPow]
    split <;> exact Nat.mod_lt _ hm
theorem modPow_modEq (m a fuel e : Nat) (he : e < 2^fuel) :
    modPow m a fuel e ≡ a^e [MOD m] := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e=0 := by simpa using he
    simp [he0,modPow,Nat.ModEq]
  | succ fuel ih =>
    by_cases he0 : e=0
    · simp [he0,modPow,Nat.ModEq]
    · have hh : e/2 < 2^fuel := by rw [pow_succ] at he; omega
      let r := modPow m a fuel (e/2)
      have hr : r ≡ a^(e/2) [MOD m] := ih (e/2) hh
      simp only [modPow,if_neg he0]
      change (r*r*a^(e%2))%m ≡ a^e [MOD m]
      calc
        (r*r*a^(e%2))%m ≡ r*r*a^(e%2) [MOD m] := by simp [Nat.ModEq]
        _ ≡ a^(e/2)*a^(e/2)*a^(e%2) [MOD m] :=
          (hr.mul hr).mul (Nat.ModEq.refl _)
        _ ≡ a^e [MOD m] := by
          rw [← pow_add,← pow_add]
          have heq : e/2+e/2+e%2=e := by omega
          rw [heq]
theorem modPow_correct (m a fuel e : Nat) (hm : 0 < m) (he : e < 2^fuel) :
    modPow m a fuel e = a^e % m := by
  have h := modPow_modEq m a fuel e he
  change modPow m a fuel e % m = a^e % m at h
  rwa [Nat.mod_eq_of_lt (modPow_lt m a fuel e hm)] at h
def divisorReject (p a : Nat) : Bool := decide (1<a ∧ a<p ∧ p%a=0)
theorem divisorReject_sound {p a : Nat} (h : divisorReject p a = true) : ¬ p.Prime := by
  intro hp
  unfold divisorReject at h
  obtain ⟨ha,hap,hd⟩ := decide_eq_true_eq.mp h
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd) with h1 | h2 <;> omega
def fermatReject (fuel p a : Nat) : Bool :=
  decide (1<a ∧ a<p ∧ p-1<2^fuel) && !(modPow p a fuel (p-1) == 1)
theorem fermatReject_sound {fuel p a : Nat} (h : fermatReject fuel p a = true) :
    ¬ p.Prime := by
  intro hp
  unfold fermatReject at h
  obtain ⟨hguard,hbad⟩ := (Bool.and_eq_true_eq_eq_true_and_eq_true _ _).mp h
  obtain ⟨ha,hap,hfuel⟩ := decide_eq_true_eq.mp hguard
  have hn : ¬ p ∣ a := fun hd => by
    have hle := Nat.le_of_dvd (by omega : 0<a) hd
    omega
  have hc : a.Coprime p := ((hp.coprime_iff_not_dvd).mpr hn).symm
  have hf := Nat.ModEq.pow_card_sub_one_eq_one hp hc
  change a^(p-1)%p = 1%p at hf
  have hmod : modPow p a fuel (p-1) = 1 := by
    rw [modPow_correct _ _ _ _ hp.pos hfuel,hf,Nat.mod_eq_of_lt hp.one_lt]
  simp [hmod] at hbad
def trialBases : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,157]
def fermatBases : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37]
def trialReject (p : Nat) : Bool := trialBases.any (divisorReject p)

theorem trialReject_sound {p : Nat} (h : trialReject p = true) : ¬ p.Prime := by
  unfold trialReject at h
  obtain ⟨a,_,ha⟩ := List.any_eq_true.mp h
  exact divisorReject_sound ha

end Core243Event

namespace Core243Large

structure Frac where
  n : Nat
  d : Nat
  deriving DecidableEq, Repr
def Frac.mul (a b : Frac) : Frac := ⟨a.n*b.n, a.d*b.d⟩
def Frac.pow (a : Frac) (k : Nat) : Frac := ⟨a.n^k,a.d^k⟩
def Frac.val (a : Frac) : ℚ := (a.n : ℚ)/a.d
def aWeight (p : Nat) : Frac := ⟨p+1,p⟩
def bWeight (p : Nat) : Frac := ⟨p+1,p-1⟩

def mExponents : List Nat := [2, 3, 5, 7, 13, 17, 19, 31, 61]
def mValues : List Nat := [3, 7, 31, 127, 8191, 131071, 524287, 2147483647, 2305843009213693951]
def mDivisors : List Nat := [0, 0, 0, 0, 3, 0, 3, 0, 3, 7, 3, 23, 3, 0, 3, 7, 3, 0, 3, 0, 3, 7, 3, 47, 3, 31, 3, 7, 3, 233, 3, 0, 3, 7, 3, 31, 3, 223, 3, 7, 3, 13367, 3, 431, 3, 7, 3, 2351, 3, 127, 3, 7, 3, 6361, 3, 31, 3, 7, 3, 179951, 3, 0]
def mDiv (k : Nat) : Nat := mDivisors[k]?.getD 0
def mCheck (k : Nat) : Bool :=
  decide (k < 2) || mExponents.contains k ||
    Core243Event.divisorReject (2^k-1) (mDiv k)
private theorem mCheck_all : (List.range 62).all mCheck = true := by decide
private theorem mExp_allowed {q k : Nat} (hq : q.Prime)
    (hk : q+1=2^k) (h62 : k<62) : k ∈ mExponents := by
  have hm := (List.all_eq_true.mp mCheck_all) k (List.mem_range.mpr h62)
  have heq : 2^k-1=q := by omega
  simp only [mCheck, Bool.or_eq_true, decide_eq_true_eq, or_assoc] at hm
  rcases hm with hlt | hmem | h
  · have hp := hq.two_le
    interval_cases k <;> norm_num at hk <;> omega
  · simpa using hmem
  · rw [heq] at h
    exact False.elim (Core243Event.divisorReject_sound h hq)
private theorem mValues_map :
    mExponents.map (fun k => 2^k-1) = mValues := by decide
private theorem mValues_nodup : mValues.Nodup := by decide
private theorem mValues_ge (p : Nat) (hp : p ∈ mValues) : 2 ≤ p := by
  simp only [mValues,List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with h|h|h|h|h|h|h|h|h <;> omega
private theorem mSmall {q k : Nat} (hq : q.Prime) (hk : q+1=2^k)
    (hsmall : q<2^62-1) : q ∈ mValues := by
  have hk62 : k<62 := by
    by_contra! hn
    have hp : 2^62 ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hn
    omega
  rw [← mValues_map]
  exact List.mem_map.mpr ⟨k,mExp_allowed hq hk hk62,by omega⟩
def mt (x : Nat) : Frac :=
  mValues.foldl (fun acc p => acc.mul (if x<p then bWeight p else ⟨1,1⟩))
    ⟨2^60,2^60-1⟩

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

private def AW (p : Nat) : ℚ := 1 + 1 / (p : ℚ)
private def BW (p : Nat) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
private theorem aw_ge (p : Nat) : 1 ≤ AW p := by
  unfold AW
  exact le_add_of_nonneg_right (by positivity)
private theorem aw_pos (p : Nat) : 0 < AW p := by
  have := aw_ge p
  linarith
private theorem bw_ge {p : Nat} (hp : 2 ≤ p) : 1 ≤ BW p :=
  (aw_ge p).trans (one_add_le_B hp)
private theorem bw_pos {p : Nat} (hp : 2 ≤ p) : 0 < BW p := by
  have := bw_ge hp
  linarith

private theorem val_mul (a b : Frac) : (a.mul b).val = a.val * b.val := by
  simp only [Frac.mul, Frac.val, Nat.cast_mul, div_mul_div_comm]

private theorem val_b {p : Nat} (hp : 2 ≤ p) : (bWeight p).val = BW p := by
  simp [bWeight, Frac.val, BW, Nat.cast_sub (by omega : 1 ≤ p)]

private theorem fold_val (l : List Nat) (f : Nat → Frac) (a : Frac) :
    (l.foldl (fun acc p => acc.mul (f p)) a).val =
      a.val * (l.map (fun p => (f p).val)).prod := by
  induction l generalizing a with
  | nil => simp
  | cons p l ih =>
    simp only [List.foldl_cons, ih, val_mul, List.map_cons, List.prod_cons, mul_assoc]

private def MB (x p : Nat) : ℚ := if x < p then BW p else 1
private theorem mb_ge (x : Nat) {p : Nat} (hp : 2 ≤ p) : 1 ≤ MB x p := by
  unfold MB
  split <;> first | exact bw_ge hp | exact le_rfl
private theorem mt_val (x : Nat) :
    (mt x).val = (∏ p ∈ mValues.toFinset, MB x p) *
      ((2^60 : ℚ)/(2^60-1)) := by
  unfold mt
  rw [fold_val,List.prod_toFinset _ mValues_nodup]
  have hm : mValues.map (fun p => (if x<p then bWeight p else ⟨1,1⟩ : Frac).val) =
      mValues.map (MB x) := by
    apply List.map_congr_left
    intro p hp
    by_cases hxp : x<p
    · simp only [MB,if_pos hxp]
      exact val_b (mValues_ge p hp)
    · simp [MB,hxp,Frac.val]
  rw [hm]
  change ((2^60 : Nat) : ℚ) / (((2^60 : Nat)-1 : Nat) : ℚ) *
    (mValues.map (MB x)).prod = _
  norm_num
  ring
theorem mersenne_large (x : Nat) (R : Finset Nat)
    (hp : ∀ p ∈ R, p.Prime)
    (hm : ∀ p ∈ R, ∃ k : Nat, p+1=2^k)
    (hx : ∀ p ∈ R, x<p) :
    ∏ p ∈ R, BW p ≤ (mt x).val := by
  classical
  let S := R.filter (fun p => p<2^62-1)
  let Q := R.filter (fun p => ¬p<2^62-1)
  have hS : S ⊆ R := Finset.filter_subset _ _
  have hQ : Q ⊆ R := Finset.filter_subset _ _
  have hsub : S ⊆ mValues.toFinset := by
    intro p hps
    obtain ⟨k,hk⟩ := hm p (hS hps)
    exact List.mem_toFinset.mpr (mSmall (hp p (hS hps)) hk (Finset.mem_filter.mp hps).2)
  have hB : (∏ p ∈ S, BW p) = ∏ p ∈ S, MB x p :=
    Finset.prod_congr rfl (fun p hps => (if_pos (hx p (hS hps))).symm)
  have hsmall : (∏ p ∈ S, BW p) ≤ ∏ p ∈ mValues.toFinset, MB x p := by
    rw [hB]
    apply Finset.prod_le_prod_of_subset_of_one_le hsub
    · intro p hps
      exact le_trans (by norm_num) (mb_ge x (hp p (hS hps)).two_le)
    · intro p hpm _
      exact mb_ge x (mValues_ge p (List.mem_toFinset.mp hpm))
  have htail : (∏ p ∈ Q, BW p) ≤ (2^60 : ℚ)/(2^60-1) := by
    have ht := tail_bound Q.card Q (2^62-1) rfl (by norm_num)
      (fun p hpq => by have hh := (Finset.mem_filter.mp hpq).2; omega)
      (fun p hpq p' hpq' hlt => by
        obtain ⟨k,hk⟩ := hm p (hQ hpq)
        obtain ⟨k',hk'⟩ := hm p' (hQ hpq')
        have hkk : k<k' := by
          by_contra! hn
          have hh : 2^k' ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hn
          omega
        have hh : 2^(k+1) ≤ 2^k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at hh
        omega)
    convert ht using 1 <;> norm_num [BW]
  have hsplit : (∏ p ∈ R, BW p) = (∏ p ∈ S, BW p) * ∏ p ∈ Q, BW p :=
    (Finset.prod_filter_mul_prod_filter_not R (fun p => p<2^62-1) BW).symm
  rw [hsplit,mt_val]
  exact mul_le_mul hsmall htail
    (Finset.prod_nonneg (fun p hpq => (bw_pos (hp p (hQ hpq)).two_le).le))
    (Finset.prod_nonneg (fun p hpm => (le_trans (by norm_num) (mb_ge x (mValues_ge p (List.mem_toFinset.mp hpm))))))

end Core243Large

/-
# Transporting the exponent-eleven balance through the two finite searches

The initial cancellations are those of the R3 census. The remaining positive
three-adic valuations determine its initial partition. Erasing a chosen prime
updates that same partition and the exact integer balance.
-/
namespace OMA.ElevenPartitionStart
open Finset

def balance (a : ℕ) (T : Finset ℕ) : Prop :=
  (2^a+1)*2^21*(∏ p ∈ T, (p+1)) = 2^(a+1)*(3^5*257*19)*(∏ p ∈ T, p)

theorem present_root {a : ℕ} {T : Finset ℕ} (bal : balance a T)
    (cost : ∑ p ∈ T, (p+1).factorization 3 = 5) (h : 37 ∈ T) :
    let S := T.erase 37
    (2^a+1)*2^22*(∏ p ∈ S, (p+1)) = 2^(a+1)*2310687*(∏ p ∈ S, p) ∧
    ∑ p ∈ S, (p+1).factorization 3 = 5 := by
  classical
  dsimp only
  unfold balance at bal
  rw [← mul_prod_erase T (fun p : ℕ => p+1) h, ← mul_prod_erase T (fun p : ℕ => p) h] at bal
  constructor
  · apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 19)
    calc
      19 * ((2^a+1)*2^22*(∏ p ∈ T.erase 37, (p+1))) =
          (2^a+1)*2^21*((37+1)*(∏ p ∈ T.erase 37, (p+1))) := by ring
      _ = 2^(a+1)*(3^5*257*19)*(37*(∏ p ∈ T.erase 37, p)) := bal
      _ = 19*(2^(a+1)*2310687*(∏ p ∈ T.erase 37, p)) := by ring
  · rw [← add_sum_erase T (fun p : ℕ => (p+1).factorization 3) h] at cost
    simpa only [show (37+1 : ℕ).factorization 3 = 0 by decide +kernel, zero_add] using cost

theorem absent_root {a : ℕ} {T : Finset ℕ} (bal : balance a T)
    (cost : ∑ p ∈ T, (p+1).factorization 3 = 5) (h23 : 23 ∈ T) (h31 : 31 ∈ T) :
    let S := (T.erase 23).erase 31
    (2^a+1)*2^29*(∏ p ∈ S, (p+1)) = 2^(a+1)*282007899*(∏ p ∈ S, p) ∧
    ∑ p ∈ S, (p+1).factorization 3 = 4 := by
  classical
  dsimp only
  have still31 : 31 ∈ T.erase 23 := mem_erase.mpr ⟨by decide,h31⟩
  unfold balance at bal
  rw [← mul_prod_erase T (fun p : ℕ => p+1) h23, ← mul_prod_erase T (fun p : ℕ => p) h23,
    ← mul_prod_erase (T.erase 23) (fun p : ℕ => p+1) still31,
    ← mul_prod_erase (T.erase 23) (fun p : ℕ => p) still31] at bal
  constructor
  · apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3)
    calc
      3*((2^a+1)*2^29*(∏ p ∈ (T.erase 23).erase 31, (p+1))) =
          (2^a+1)*2^21*((23+1)*((31+1)*(∏ p ∈ (T.erase 23).erase 31, (p+1)))) := by ring
      _ = 2^(a+1)*(3^5*257*19)*(23*(31*(∏ p ∈ (T.erase 23).erase 31, p))) := bal
      _ = 3*(2^(a+1)*282007899*(∏ p ∈ (T.erase 23).erase 31, p)) := by ring
  · rw [← add_sum_erase T (fun p : ℕ => (p+1).factorization 3) h23,
      ← add_sum_erase (T.erase 23) (fun p : ℕ => (p+1).factorization 3) still31] at cost
    simp only [show (23+1 : ℕ).factorization 3 = 1 by decide +kernel,
      show (31+1 : ℕ).factorization 3 = 0 by decide +kernel, zero_add] at cost
    omega
end OMA.ElevenPartitionStart

namespace OMA.ElevenPartitionBridge
open Finset

abbrev cost (p : ℕ) := (p+1).factorization 3

def count (S : Finset ℕ) (j : ℕ) := (S.filter (fun p => cost p = j)).card

structure Pattern where
  ones : ℕ
  twos : ℕ
  threes : ℕ
  fours : ℕ
  fives : ℕ
deriving DecidableEq

def partition (S : Finset ℕ) : Pattern :=
  ⟨count S 1,count S 2,count S 3,count S 4,count S 5⟩

def value (p : Pattern) := p.ones + 2*p.twos + 3*p.threes + 4*p.fours + 5*p.fives

/-- The entries count parts of size one through five, in that order. -/
def presentPatterns : List Pattern :=
  [⟨0,0,0,0,1⟩, ⟨1,0,0,1,0⟩, ⟨0,1,1,0,0⟩, ⟨2,0,1,0,0⟩,
   ⟨1,2,0,0,0⟩, ⟨3,1,0,0,0⟩, ⟨5,0,0,0,0⟩]

def absentPatterns : List Pattern :=
  [⟨0,0,0,1,0⟩, ⟨1,0,1,0,0⟩, ⟨0,2,0,0,0⟩, ⟨2,1,0,0,0⟩, ⟨4,0,0,0,0⟩]

theorem count_insert {p : ℕ} {S : Finset ℕ} (hp : p ∉ S) (j : ℕ) :
    count (insert p S) j = count S j + if cost p = j then 1 else 0 := by
  classical
  by_cases e : cost p = j <;> simp [count,filter_insert,e,hp]

theorem partition_value (S : Finset ℕ) (small : ∀ p ∈ S, cost p ≤ 5) :
    value (partition S) = ∑ p ∈ S,cost p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [value,partition,count]
  | @insert p S hp ih =>
    have ih' := ih (fun q hq => small q (mem_insert_of_mem hq))
    have ple := small p (mem_insert_self _ _)
    have cases : cost p = 0 ∨ cost p = 1 ∨ cost p = 2 ∨ cost p = 3 ∨ cost p = 4 ∨ cost p = 5 := by omega
    simp only [value,partition] at ih' ⊢
    rw [sum_insert hp, ← ih']
    simp only [count_insert hp]
    rcases cases with h|h|h|h|h|h <;> simp [h] <;> omega

private theorem five {p : Pattern} (hv : value p = 5) : p ∈ presentPatterns := by
  rcases p with ⟨u,v,w,x,y⟩
  change u+2*v+3*w+4*x+5*y = 5 at hv
  simp only [presentPatterns,List.mem_cons,List.not_mem_nil,or_false,Pattern.mk.injEq]
  by_cases hy : 0 < y
  · left; omega
  by_cases hx : 0 < x
  · right; left; omega
  by_cases hw : 0 < w
  · by_cases h : 0 < v
    · right; right; left; omega
    · right; right; right; left; omega
  by_cases hv2 : v = 2
  · right; right; right; right; left; omega
  by_cases hv1 : v = 1
  · right; right; right; right; right; left; omega
  · right; right; right; right; right; right; omega

private theorem four {p : Pattern} (hv : value p = 4) : p ∈ absentPatterns := by
  rcases p with ⟨u,v,w,x,y⟩
  change u+2*v+3*w+4*x+5*y = 4 at hv
  simp only [absentPatterns,List.mem_cons,List.not_mem_nil,or_false,Pattern.mk.injEq]
  by_cases hx : 0 < x
  · left; omega
  by_cases hw : 0 < w
  · right; left; omega
  by_cases hv2 : v = 2
  · right; right; left; omega
  by_cases hv1 : v = 1
  · right; right; right; left; omega
  · right; right; right; right; omega

theorem bounded_cost {S : Finset ℕ} (h : ∑ p∈S,cost p ≤ 5) :
    ∀ p ∈ S, cost p ≤ 5 := by
  intro p hp
  exact (Finset.single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) hp).trans h

/-- Every actual normalized solution starts in one of the seven 37-present jobs. -/
theorem present {a : ℕ} {T : Finset ℕ} (bal : ElevenPartitionStart.balance a T)
    (budget : ∑ p ∈ T,cost p = 5) (h : 37 ∈ T) :
    let S := T.erase 37
    (2^a+1)*2^22*(∏ p∈S,(p+1)) = 2^(a+1)*2310687*(∏ p∈S,p) ∧
    partition S ∈ presentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.present_root bal budget h
  exact ⟨eq,five ((partition_value _ (bounded_cost sum.le)).trans sum)⟩

/-- Every actual normalized solution in the 37-absent case starts in one of the five jobs. -/
theorem absent {a : ℕ} {T : Finset ℕ} (bal : ElevenPartitionStart.balance a T)
    (budget : ∑ p ∈ T,cost p = 5) (h23 : 23 ∈ T) (h31 : 31 ∈ T) :
    let S := (T.erase 23).erase 31
    (2^a+1)*2^29*(∏ p∈S,(p+1)) = 2^(a+1)*282007899*(∏ p∈S,p) ∧
    partition S ∈ absentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.absent_root bal budget h23 h31
  exact ⟨eq,four ((partition_value _ (bounded_cost (sum.le.trans (by decide)))).trans sum)⟩

/-- An actual positive cost is always admitted by its partition slot. -/
theorem count_pos {S : Finset ℕ} {p : ℕ} (hp : p∈S) : 0 < count S (cost p) := by
  exact Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩

/-- Erasing one prime updates every slot exactly, including repeated costs. -/
theorem erase_count {S : Finset ℕ} {p : ℕ} (hp : p∈S) (j : ℕ) :
    count (S.erase p) j = count S j - if cost p=j then 1 else 0 := by
  have he := count_insert (Finset.notMem_erase p S) j
  rw [Finset.insert_erase hp] at he
  omega

/-- This is the exact integer update in the C++ visit loop, conditional on
the independently verified successor shape and positive odd divisor. -/
theorem erase_balance {S : Finset ℕ} {p a z k D d : ℕ} (hp : p∈S)
    (shape : p+1 = 2^k*d) (dpos : 0<d) (div : d∣D)
    (bal : (2^a+1)*2^z*(∏ q∈S,(q+1)) = 2^(a+1)*D*(∏ q∈S,q)) :
    (2^a+1)*2^(z+k)*(∏ q∈S.erase p,(q+1)) =
      2^(a+1)*((D/d)*p)*(∏ q∈S.erase p,q) := by
  rw [← mul_prod_erase S (fun q : ℕ => q+1) hp, ← mul_prod_erase S (fun q : ℕ => q) hp] at bal
  have D_eq := Nat.div_mul_cancel div
  apply Nat.eq_of_mul_eq_mul_left dpos
  calc
    d*((2^a+1)*2^(z+k)*(∏ q∈S.erase p,(q+1))) =
      (2^a+1)*2^z*((p+1)*(∏ q∈S.erase p,(q+1))) := by rw [shape,pow_add]; ring
    _ = 2^(a+1)*D*(p*(∏ q∈S.erase p,q)) := bal
    _ = 2^(a+1)*((D/d)*d)*(p*(∏ q∈S.erase p,q)) := by rw [D_eq]
    _ = d*(2^(a+1)*((D/d)*p)*(∏ q∈S.erase p,q)) := by ring


end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

/-- The simple factors consumed by this successor. -/
def used (p : ℕ) := ((p+1).primeFactors.erase 2).erase 3

theorem used_iff {p c : ℕ} : c ∈ used p ↔ c.Prime ∧ c ≠ 2 ∧ c ≠ 3 ∧ c ∣ p+1 := by
  simp only [used,mem_erase,Nat.mem_primeFactors]
  have : p+1 ≠ 0 := by omega
  tauto

/-- The search can preload 37, or 19,23,31, before starting at 4. No order
assumption between already open primes and future primes is required. -/
theorem least_consumes_open {O S : Finset ℕ} {p : ℕ} (hp : p∈S)
    (least : ∀ q∈S,p≤q) (pr : p.Prime) (p5 : 5≤p)
    (children : ∀ q∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 → c∈O∪S) :
    used p ⊆ O := by
  intro c hc
  obtain ⟨prime,c2,c3,div⟩ := used_iff.mp hc
  rcases mem_union.mp (children p hp c prime c2 c3 div) with old|future
  · exact old
  · have small := two_mul_le prime c2 pr (by omega) div
    have := least c future
    omega

/-- Squarefreeness of the odd factors other than 3 gives the exact
candidate shape, including the case with no simple factors. -/
theorem candidate_shape {p : ℕ}
    (square : ∀ c, c.Prime → c≠2 → c≠3 → ¬ c*c ∣ p+1) :
    p+1 = 2^(p+1).factorization 2 * 3^(cost p) * ∏ c∈used p,c := by
  classical
  let f := fun c : ℕ => c^(p+1).factorization c
  have all : (p+1).primeFactors ⊆ insert 2 (insert 3 (used p)) := by
    intro c hc
    by_cases e : c=2
    · simp [e]
    by_cases t : c=3
    · simp [t]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨t,mem_erase.mpr ⟨e,hc⟩⟩))
  have same : ∏ c∈(p+1).primeFactors,f c = ∏ c∈insert 2 (insert 3 (used p)),f c := by
    apply Finset.prod_subset all
    intro c _ hn
    have zero : (p+1).factorization c=0 := Finsupp.notMem_support_iff.mp hn
    simp [f,zero]
  have first : 2 ∉ insert 3 (used p) := by simp [used]
  have second : 3 ∉ used p := by simp [used]
  have unweighted : ∏ c∈used p,f c = ∏ c∈used p,c := by
    apply prod_congr rfl
    intro c hc
    obtain ⟨pr,c2,c3,dv⟩ := used_iff.mp hc
    have positive := pr.factorization_pos_of_dvd (by omega : p+1≠0) dv
    have less : (p+1).factorization c < 2 := by
      by_contra! h
      have dbl := (pr.pow_dvd_iff_le_factorization (by omega : p+1≠0)).mpr h
      exact square c pr c2 c3 (by simpa only [pow_two] using dbl)
    simp [f,show (p+1).factorization c=1 by omega]
  calc
    p+1 = ∏ c∈(p+1).primeFactors,f c := Nat.prod_primeFactors_pow_factorization (by omega)
    _ = ∏ c∈insert 2 (insert 3 (used p)),f c := same
    _ = _ := by rw [prod_insert first,prod_insert second,unweighted]; simp [f,cost,mul_assoc]

/-- Erasing a chosen supplier removes each simple factor it consumed from
the open set. Unique supply prevents any remaining successor from using it. -/
theorem remaining_children {O S : Finset ℕ} {p : ℕ} (hp : p∈S)
    (children : ∀ q∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 → c∈O∪S)
    (unique : ∀ q∈S, ∀ r∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 → c∣r+1 → q=r) :
    ∀ q∈S.erase p, ∀ c, c.Prime → c≠2 → c≠3 → c∣q+1 →
      c∈insert p (O \ used p) ∪ S.erase p := by
  intro q hq c prime c2 c3 dv
  obtain ⟨ne,hs⟩ := mem_erase.mp hq
  rcases mem_union.mp (children q hs c prime c2 c3 dv) with old|future
  · refine mem_union_left _ (mem_insert_of_mem (mem_sdiff.mpr ⟨old,?_⟩))
    intro hu
    exact ne (unique q hs p hp c prime c2 c3 dv (used_iff.mp hu).2.2.2)
  · by_cases e : c=p
    · exact mem_union_left _ (mem_insert.mpr (Or.inl e))
    · exact mem_union_right _ (mem_erase.mpr ⟨e,future⟩)

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

def denominator (b : ℕ) (O : Finset ℕ) := 257*3^b*(∏ c∈O,c)
def oddPart (p : ℕ) := 3^(cost p)*(∏ c∈used p,c)

theorem oddPart_pos (p : ℕ) : 0 < oddPart p :=
  Nat.mul_pos (by positivity) (Finset.prod_pos fun c hc => (used_iff.mp hc).1.pos)

/-- The exact division in the implementation is justified by the product
of the current open primes and the remaining three-adic budget. -/
theorem denominator_step {O : Finset ℕ} {p b : ℕ} (sub : used p ⊆ O)
    (fresh : p ∉ O) (budget : cost p ≤ b) :
    oddPart p ∣ denominator b O ∧
    (denominator b O / oddPart p)*p = denominator (b-cost p) (insert p (O \ used p)) := by
  have hp : 3^b = 3^(b-cost p)*3^(cost p) := by rw [←pow_add,Nat.sub_add_cancel budget]
  have hs : (∏ c∈O \ used p,c)*(∏ c∈used p,c) = ∏ c∈O,c := Finset.prod_sdiff sub
  have eq : denominator b O = denominator (b-cost p) (O \ used p)*oddPart p := by
    unfold denominator oddPart
    rw [←hs,hp]
    ring
  refine ⟨⟨_,eq.trans (Nat.mul_comm _ _)⟩,?_⟩
  rw [eq,Nat.mul_div_cancel _ (oddPart_pos p)]
  have fn : p∉O \ used p := fun h => fresh (mem_sdiff.mp h).1
  simp only [denominator,prod_insert fn]
  ring

def recipients (x : Pattern) := x.ones+x.twos+x.threes+x.fours+x.fives

/-- This identifies the number of paths charged by the C++ horizon to the
number of positive three-adic recipients in the actual remaining set. -/
theorem recipient_count (S : Finset ℕ) (small : ∀ p∈S,cost p ≤ 5) :
    recipients (partition S) = (S.filter (fun p => 3∣p+1)).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [recipients,partition,count]
  | @insert p S hp ih =>
    have ih' := ih (fun q hq => small q (mem_insert_of_mem hq))
    have ple := small p (mem_insert_self _ _)
    have cases : cost p = 0 ∨ cost p = 1 ∨ cost p = 2 ∨ cost p = 3 ∨ cost p = 4 ∨ cost p = 5 := by omega
    have hd : 3∣p+1 ↔ 0<cost p := ⟨Nat.prime_three.factorization_pos_of_dvd (by omega),
      fun v => Nat.dvd_of_factorization_pos v.ne'⟩
    simp only [recipients,partition] at ih' ⊢
    simp only [count_insert hp,filter_insert]
    by_cases v : 3∣p+1
    · have pos := hd.mp v
      simp [v,hp,←ih']
      rcases cases with h|h|h|h|h|h <;> simp [h] at * <;> omega
    · have zero : cost p=0 := by have hn := mt hd.mpr v; omega
      simp [v,zero,ih']

theorem listed_once : presentPatterns.Nodup ∧ absentPatterns.Nodup := by decide

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

/-- Every state records the unexpanded actual prime set. The integer equation,
rather than the output of an external program, constrains each transition. -/
structure State (a z b : ℕ) (O S : Finset ℕ) : Prop where
  old : ∀ r∈O,r.Prime ∧ 5≤r
  future : ∀ r∈S,r.Prime ∧ 5≤r
  disjoint : Disjoint O S
  no257 : ∀ r∈S,¬257∣r+1
  total : ∑ r∈S,cost r = b
  balance : (2^a+1)*2^z*(∏ r∈S,(r+1)) = 2^(a+1)*denominator b O*(∏ r∈S,r)

private theorem ordinary_budget {a z b c : ℕ} {O S : Finset ℕ}
    (state : State a z b O S) (pr : c.Prime) (c2 : c≠2) (c3 : c≠3) (c257 : c≠257) :
    ∑ r∈S,(r+1).factorization c ≤ if c∈O∪S then 1 else 0 := by
  let P := O∪S
  have primes (r : ℕ) (hr : r∈P) : r.Prime := by
    rcases mem_union.mp hr with ho|hs
    · exact (state.old r ho).1
    · exact (state.future r hs).1
  have prodpos : (∏ r∈P,r) ≠ 0 := (Finset.prod_pos (fun r hr => (primes r hr).pos)).ne'
  have incpos : (∏ r∈S,(r+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => by omega)
  have countP : (∏ r∈P,r).factorization c = if c∈P then 1 else 0 := by
    rw [Nat.factorization_prod_apply (fun r hr => (primes r hr).ne_zero)]
    calc
      _ = ∑ r∈P, if r=c then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro r hr
        simp [(primes r hr).factorization,Finsupp.single_apply,eq_comm]
      _ = _ := by simp
  have nodiv : ¬c ∣ 2^(a+1)*257*3^b := by
    intro dv
    rcases pr.dvd_mul.mp dv with v|v
    · rcases pr.dvd_mul.mp v with t|t
      · exact c2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow t))
      · exact c257 ((Nat.prime_dvd_prime_iff_eq pr (by norm_num : Nat.Prime 257)).mp t)
    · exact c3 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow v))
  have eq : (2^a+1)*2^z*(∏ r∈S,(r+1)) = (2^(a+1)*257*3^b)*(∏ r∈P,r) := by
    rw [state.balance,show (∏r∈P,r)=(∏r∈O,r)*(∏r∈S,r) from prod_union state.disjoint]
    unfold denominator
    ring
  have valuations := congrArg (fun x : ℕ => x.factorization c) eq
  rw [Nat.factorization_mul (by positivity : (2^a+1)*2^z≠0) incpos,
    Nat.factorization_mul (by positivity : 2^(a+1)*257*3^b≠0) prodpos,
    Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nodiv,
    zero_add,countP,Nat.factorization_prod_apply (fun _ _ => by omega)] at valuations
  change _ ≤ if c∈P then 1 else 0
  omega

/-- The right side of the exact state equation contains every open or future
ordinary prime just once. This rules out both repeated use and squares. -/
theorem graph {a z b : ℕ} {O S : Finset ℕ} (state : State a z b O S) :
    (∀ p∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣p+1 → c∈O∪S) ∧
    (∀ p∈S, ∀ q∈S, ∀ c, c.Prime → c≠2 → c≠3 → c∣p+1 → c∣q+1 → p=q) ∧
    (∀ p∈S, ∀ c, c.Prime → c≠2 → c≠3 → ¬ c*c∣p+1) := by
  have one {c p : ℕ} (hp : p∈S) (pr : c.Prime) (c2 : c≠2) (c3 : c≠3) (dv : c∣p+1) :=
    ordinary_budget state pr c2 c3 (fun he => state.no257 p hp (he ▸ dv))
  have bound {c p : ℕ} (hp : p∈S) : (p+1).factorization c ≤ ∑ r∈S,(r+1).factorization c :=
    Finset.single_le_sum (f := fun r => (r+1).factorization c) (fun _ _ => Nat.zero_le _) hp
  refine ⟨?_,?_,?_⟩
  · intro p hp c pr c2 c3 dv
    by_contra hn
    have l := one hp pr c2 c3 dv
    have h := bound (c:=c) hp
    have pos := pr.factorization_pos_of_dvd (by omega : p+1≠0) dv
    rw [if_neg hn] at l
    omega
  · intro p hp q hq c pr c2 c3 vp vq
    by_contra hn
    have l := one hp pr c2 c3 vp
    have ppos := pr.factorization_pos_of_dvd (by omega : p+1≠0) vp
    have qpos := pr.factorization_pos_of_dvd (by omega : q+1≠0) vq
    have erased := Finset.single_le_sum (f := fun r => (r+1).factorization c)
      (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨Ne.symm hn,hq⟩ : q ∈ S.erase p)
    rw [← add_sum_erase S (fun r => (r+1).factorization c) hp] at l
    split at l <;> omega
  · intro p hp c pr c2 c3 sq
    have l := one hp pr c2 c3 ((dvd_mul_right c c).trans sq)
    have h := bound (c:=c) hp
    have high := (pr.pow_dvd_iff_le_factorization (by omega : p+1≠0)).mp
      (show c^2 ∣ p+1 by simpa only [pow_two] using sq)
    split at l <;> omega

theorem advance {a z b p : ℕ} {O S : Finset ℕ} (state : State a z b O S)
    (hp : p∈S) (least : ∀ q∈S,p≤q) :
    0<(p+1).factorization 2 ∧
    used p ⊆ O ∧
    p+1 = 2^(p+1).factorization 2 * oddPart p ∧
    oddPart p ∣ denominator b O ∧
    (denominator b O / oddPart p)*p = denominator (b-cost p) (insert p (O \ used p)) ∧
    State a (z+(p+1).factorization 2) (b-cost p) (insert p (O \ used p)) (S.erase p) := by
  obtain ⟨closure,_,sq⟩ := graph state
  obtain ⟨pr,p5⟩ := state.future p hp
  have odd := (pr.eq_two_or_odd).resolve_left (by omega)
  have even : 2∣p+1 := by omega
  have two := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
  have sub := least_consumes_open hp least pr p5 closure
  have shape : p+1 = 2^(p+1).factorization 2 * oddPart p := by
    simpa only [oddPart,mul_assoc] using candidate_shape (sq p hp)
  have cb := (Finset.single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) hp).trans state.total.le
  obtain ⟨div,dstep⟩ := denominator_step sub (fun ho => Finset.disjoint_left.mp state.disjoint ho hp) cb
  have next := erase_balance hp shape (oddPart_pos p) div state.balance
  rw [dstep] at next
  refine ⟨two,sub,shape,div,dstep,?_,?_,?_,?_,?_,next⟩
  · intro q hq
    rcases mem_insert.mp hq with rfl|ho
    · exact state.future _ hp
    · exact state.old _ (mem_sdiff.mp ho).1
  · exact fun q hq => state.future q (mem_of_mem_erase hq)
  · apply Finset.disjoint_left.mpr
    intro q old future
    rcases mem_insert.mp old with rfl|ho
    · exact (mem_erase.mp future).1 rfl
    · exact Finset.disjoint_left.mp state.disjoint (mem_sdiff.mp ho).1 (mem_of_mem_erase future)
  · exact fun q hq => state.no257 q (mem_of_mem_erase hq)
  · have h := state.total
    rw [← add_sum_erase S cost hp] at h
    omega

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

abbrev InitialPrime (T : Finset ℕ) :=
  ∀ p∈T,p.Prime ∧ p≠2 ∧ p∉({3,5,7,11,17,19,43,67,83,257,331,661}:Finset ℕ)

private theorem initial_prime {T : Finset ℕ} (h : InitialPrime T) {p : ℕ} (hp : p∈T) :
    p.Prime ∧ 5 ≤ p := by
  obtain ⟨pr,n2,excluded⟩ := h p hp
  have n3 : p≠3 := fun he => excluded (by rw [he]; decide)
  have n4 : p≠4 := fun he => (by have hh : (4:ℕ).Prime := he ▸ pr; norm_num at hh)
  exact ⟨pr,by have := pr.two_le; omega⟩

theorem present_state {a : ℕ} {T : Finset ℕ} (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀ p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (h37 : 37∈T) :
    State a 22 5 {37} (T.erase 37) ∧ partition (T.erase 37) ∈ presentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.present_root bal budget h37
  refine ⟨⟨?_,fun p hp => initial_prime h (mem_of_mem_erase hp),?_,
    fun p hp => no257 p (mem_of_mem_erase hp),sum,?_⟩,(present bal budget h37).2⟩
  · intro p hp
    have := mem_singleton.mp hp
    subst p; decide
  · simp
  · simpa only [show denominator 5 {37}=2310687 by decide] using eq

theorem absent_state {a : ℕ} {T : Finset ℕ} (h : InitialPrime T)
    (bal : ElevenPartitionStart.balance a T) (no257 : ∀ p∈T,¬257∣p+1)
    (budget : ∑p∈T,cost p=5) (h23 : 23∈T) (h31 : 31∈T) :
    let S := (T.erase 23).erase 31
    State a 29 4 {19,23,31} S ∧ partition S ∈ absentPatterns := by
  obtain ⟨eq,sum⟩ := ElevenPartitionStart.absent_root bal budget h23 h31
  let S := (T.erase 23).erase 31
  have inc : S⊆T := fun _ hp => mem_of_mem_erase (mem_of_mem_erase hp)
  refine ⟨⟨?_,fun _ hp => initial_prime h (inc hp),?_,fun p hp => no257 p (inc hp),sum,?_⟩,
    (absent bal budget h23 h31).2⟩
  · intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> decide
  · apply Finset.disjoint_left.mpr
    intro p ho hf
    simp only [mem_insert,mem_singleton] at ho
    rcases ho with rfl|rfl|rfl
    · exact (h 19 (inc hf)).2.2 (by decide)
    · exact (mem_erase.mp (mem_of_mem_erase hf)).1 rfl
    · exact (mem_erase.mp hf).1 rfl
  · simpa only [show denominator 4 {19,23,31}=282007899 by decide] using eq

/-- An empty actual remainder necessarily triggers the recorded exact-terminal
condition. The census requires the count of such terminal hits to be zero. -/
theorem terminal {a z b : ℕ} {O : Finset ℕ} (ha : 0<a) (state : State a z b O ∅) :
    b=0 ∧ z=a+1 ∧ denominator b O=2^a+1 ∧ 2*denominator b O-2^z=2 := by
  have bzero : b=0 := by simpa using state.total.symm
  have nodvd : ¬2 ∣ denominator b O := by
    intro h
    rcases Nat.prime_two.dvd_mul.mp h with v|v
    · rcases Nat.prime_two.dvd_mul.mp v with w|w
      · exact (by decide : ¬2∣257) w
      · exact (by decide : ¬2∣3) (Nat.prime_two.dvd_of_dvd_pow w)
    · obtain ⟨p,hp,dv⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp v
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (state.old p hp).1).mp dv
      have := (state.old p hp).2
      omega
  have E : (2^a+1)*2^z=2^(a+1)*denominator b O := by simpa using state.balance
  have nodvd1 : ¬2∣2^a+1 := by
    have even : 2∣(2:ℕ)^a := dvd_pow_self _ (by omega)
    omega
  have hd : denominator b O≠0 := fun he => nodvd (by simp [he])
  have val := congrArg (fun n : ℕ => n.factorization 2) E
  simp [Nat.factorization_mul (show 2^a+1≠0 by omega) (show (2:ℕ)^z≠0 by positivity),
    Nat.factorization_mul (show (2:ℕ)^(a+1)≠0 by positivity) hd,
    Nat.factorization_eq_zero_of_not_dvd nodvd1,Nat.factorization_eq_zero_of_not_dvd nodvd,
    Nat.factorization_pow,Nat.prime_two.factorization] at val
  have zeq : z=a+1 := val
  rw [zeq,mul_comm (2^a+1)] at E
  have deq : denominator b O = 2^a+1 := (Nat.eq_of_mul_eq_mul_left (by positivity) E).symm
  refine ⟨bzero,zeq,deq,?_⟩
  rw [zeq,deq,pow_succ]
  omega

end OMA.ElevenPartitionBridge

namespace ElevenCensusState

def W (p : ℕ) : ℚ := ((p:ℚ)+1)/p
theorem lower_prime (N D p : ℕ) (upper : N*(p+1)<2*D*p) :
    N/(2*D-N)<p := by
  have same : N<2*D := by
    by_contra! rev
    have := Nat.mul_le_mul_right p rev
    nlinarith
  apply (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt same)).mpr
  rw [Nat.mul_sub]
  have bound : p*N+N<p*(2*D) := by nlinarith only [upper]
  omega
theorem from_integer_balance (H V N D : ℕ) (T : Finset ℕ) (le : H≤V) (hd : 0<D)
    (positive : ∀ p∈T, 0<p)
    (balance : (V+1)*N*(∏ p∈T, (p+1)) = 2*V*D*(∏ p∈T, p)) :
    2*(D:ℚ)*(H:ℚ)/((H:ℚ)+1) ≤ (N:ℚ)*∏ p∈T, W p ∧
    (N:ℚ)*∏ p∈T, W p < 2*D := by
  let A : ℚ := ∏p∈T, ((p:ℚ)+1)
  let B : ℚ := ∏p∈T, (p:ℚ)
  have hB : 0<B := Finset.prod_pos (fun p hp => by exact_mod_cast positive p hp)
  have bal : ((V:ℚ)+1)*N*A = 2*V*D*B := by
    have cast := congrArg (Nat.cast : ℕ → ℚ) balance
    push_cast at cast
    exact cast
  have exact : (N:ℚ)*∏p∈T, W p = 2*(V:ℚ)*D/((V:ℚ)+1) := by
    change (N:ℚ)*∏p∈T, (((p:ℚ)+1)/(p:ℚ)) = _
    rw [Finset.prod_div_distrib]
    change (N:ℚ)*(A/B) = _
    apply (eq_div_iff (by positivity : (V:ℚ)+1≠0)).mpr
    apply (mul_left_inj' (ne_of_gt hB)).mp
    field_simp [ne_of_gt hB]
    linarith only [bal,show (N:ℚ)*A*((V:ℚ)+1) = ((V:ℚ)+1)*N*A by ring]
  rw [exact]
  have hD : (0:ℚ)<D := by exact_mod_cast hd
  have hle : (H:ℚ)≤V := by exact_mod_cast le
  constructor
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hle hD.le]
  · apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith
end ElevenCensusState

/- Candidate-specific path inequality for the exponent-eleven census. The underlying
finite path argument is adapted from MatriX- (PR #42675), using @studer's path_bound.
The open set need not be a prefix of the complete ordered support. -/
namespace ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
def AW (p : Nat) : ℚ := 1 + 1 / (p : ℚ)
def BW (p : Nat) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
private theorem aw_ge (p : Nat) : 1 ≤ AW p := by
  unfold AW
  exact le_add_of_nonneg_right (by positivity)
private theorem aw_pos (p : Nat) : 0 < AW p := by
  have := aw_ge p
  linarith
private theorem bw_ge {p : Nat} (hp : 2 ≤ p) : 1 ≤ BW p :=
  (aw_ge p).trans (one_add_le_B hp)
private theorem bw_pos {p : Nat} (hp : 2 ≤ p) : 0 < BW p := by
  have := bw_ge hp
  linarith
private theorem child_lt {p c : Nat} (hp : p.Prime) (hp2 : p ≠ 2)
    (hc : c.Prime) (hc2 : c ≠ 2) (hd : c ∣ p+1) : c < p := by
  have hh := two_mul_le hc hc2 hp hp2 hd
  have hc' := hc.two_le
  omega

/-- Once every possible supplier of an open prime r has been proved at least L r,
its remaining path costs at most BW (L r). All other paths start at Mersenne
primes or primes with successor supported on two and three. -/
theorem weight_by_roots (O T : Finset ℕ) (L : ℕ → ℕ) (smooth mers : ℚ)
    (hO : ∀ p ∈ O, p.Prime ∧ 5 ≤ p)
    (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p)
    (hdis : Disjoint O T)
    (hchildren : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ O ∪ T)
    (hunique : ∀ p ∈ T, ∀ p' ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 →
        c ∣ p+1 → c ∣ p'+1 → p = p')
    (hL : ∀ r ∈ O, 2 ≤ L r)
    (hsupplier : ∀ r ∈ O, ∀ p ∈ T, r ∣ p+1 → L r ≤ p)
    (hsmooth : ∀ R ⊆ T, (∀ p ∈ R, 3 ∣ p+1 ∧ ∃ k j : ℕ, p+1 = 2^k*3^j) →
        ∏ p ∈ R, BW p ≤ smooth)
    (hmers : ∀ R ⊆ T, (∀ p ∈ R, ∃ k : ℕ, p+1 = 2^k) →
        ∏ p ∈ R, BW p ≤ mers) :
    (∏ p ∈ T, AW p) ≤ (∏ r ∈ O, BW (L r)) * (smooth * mers) := by
  classical
  have hnot : ∀ p ∈ T, p ∉ O := fun p hp ho => Finset.disjoint_left.mp hdis ho hp
  obtain ⟨g,hg⟩ := exists_child ({3} : Finset Nat)
  let f : Nat → Nat := fun p => if p ∈ O then 1 else g p
  let β : Nat → ℚ := fun p => if p ∈ O then AW p * BW (L p) else BW p
  have hmem : ∀ p ∈ O ∪ T, 5 ≤ p := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (hO p hp).2
    · exact (hT p hp).2
  have hone : 1 ∉ O ∪ T := fun hh => by have := hmem 1 hh; omega
  have hf : ∀ p ∈ T, f p = g p := fun p hp => if_neg (hnot p hp)
  have hchild : ∀ p ∈ T, g p ≠ 1 → g p ∈ O ∪ T := by
    intro p hp hne
    obtain ⟨hpr,h2,h3⟩ := (hg p).2.2.1 hne
    exact hchildren p hp _ hpr h2 (by simpa using h3) (hg p).1
  have hβ : ∀ p ∈ O ∪ T, AW p ≤ β p := by
    intro p hp
    by_cases ho : p ∈ O
    · change AW p ≤ if p ∈ O then AW p * BW (L p) else BW p
      rw [if_pos ho]
      have hb := bw_ge (hL p ho)
      nlinarith [mul_nonneg (aw_pos p).le (sub_nonneg.mpr hb)]
    · simpa [β,ho,AW,BW] using (one_add_le_B (p := p) (by have := hmem p hp; omega))
  have hpath := path_bound f β (O ∪ T).card (O ∪ T) rfl
    (fun p hp => by have := hmem p hp; omega)
    (fun p hp hfp => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have hne : g p ≠ 1 := fun he => hone (by simpa [f,ho,he] using hfp)
      obtain ⟨hc,hc2,_⟩ := (hg p).2.2.1 hne
      rw [hf p ht]
      exact child_lt (hT p ht).1 (by have := hmem p hp; omega) hc hc2 (hg p).1)
    (fun p hp p' hp' hfp he => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ho' : p' ∉ O := by
        intro ho'
        have hfp' : f p' ∈ O ∪ T := he ▸ hfp
        exact hone (by simpa [f,ho'] using hfp')
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have ht' := (Finset.mem_union.mp hp').resolve_left ho'
      have hne : g p ≠ 1 := fun hh => hone (by simpa [f,ho,hh] using hfp)
      obtain ⟨hc,hc2,hc3⟩ := (hg p).2.2.1 hne
      have he' : g p = g p' := by simpa [f,ho,ho'] using he
      exact hunique p ht p' ht' _ hc hc2 (by simpa using hc3) (hg p).1 (by rw [he']; exact (hg p').1))
    (fun p hp => hβ p hp)
    (fun p hp hfp => by
      have ho : p ∉ O := by
        intro ho
        exact hone (by simpa [f,ho] using hfp)
      have ht := (Finset.mem_union.mp hp).resolve_left ho
      have hne : g p ≠ 1 := fun hh => hone (by simpa [f,ho,hh] using hfp)
      obtain ⟨hc,hc2,_⟩ := (hg p).2.2.1 hne
      have hd := two_mul_le hc hc2 (hT p ht).1 (by have := hmem p hp; omega) (hg p).1
      rw [hf p ht]
      change AW (g p) * β p ≤ β (g p)
      rw [show β p = BW p from if_neg ho]
      by_cases hco : g p ∈ O
      · rw [show β (g p) = AW (g p) * BW (L (g p)) from if_pos hco]
        have hmax : L (g p) ≤ p := hsupplier _ hco _ ht (hg p).1
        exact mul_le_mul_of_nonneg_left (B_anti (hL _ hco) hmax) (aw_pos _).le
      · rw [show β (g p) = BW (g p) from if_neg hco]
        exact B_step hc.two_le hd)
  let R := T.filter (fun p => g p = 1)
  have hroot : (O ∪ T).filter (fun p => f p ∉ O ∪ T) = O ∪ R := by
    ext p
    constructor
    · intro hp
      obtain ⟨hp,hn⟩ := Finset.mem_filter.mp hp
      apply Finset.mem_union.mpr
      rcases Finset.mem_union.mp hp with ho | ht
      · exact Or.inl ho
      · right
        apply Finset.mem_filter.mpr
        refine ⟨ht,?_⟩
        by_contra he
        exact hn (by rw [hf p ht]; exact hchild p ht he)
    · intro hp
      apply Finset.mem_filter.mpr
      rcases Finset.mem_union.mp hp with ho | hr
      · exact ⟨Finset.mem_union.mpr (Or.inl ho),by simpa [f,ho] using hone⟩
      · obtain ⟨ht,hg1⟩ := Finset.mem_filter.mp hr
        exact ⟨Finset.mem_union.mpr (Or.inr ht),by rw [hf p ht,hg1]; exact hone⟩
  have hR : R ⊆ T := Finset.filter_subset _ _
  have hdisR : Disjoint O R := Finset.disjoint_left.mpr (fun p hp hr =>
    Finset.disjoint_left.mp hdis hp (hR hr))
  have hBO : (∏ p ∈ O, β p) =
      (∏ p ∈ O, AW p) * ∏ p ∈ O, BW (L p) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun p hp => if_pos hp)
  have hBR : (∏ p ∈ R, β p) = ∏ p ∈ R, BW p := by
    exact Finset.prod_congr rfl (fun p hp => if_neg (hnot p (hR hp)))
  change (∏ p ∈ O ∪ T, AW p) ≤ ∏ p ∈ (O ∪ T).filter (fun p => f p ∉ O ∪ T), β p at hpath
  rw [hroot, Finset.prod_union hdis, Finset.prod_union hdisR, hBO,hBR] at hpath
  have hOpos : 0 < ∏ p ∈ O, AW p := Finset.prod_pos (fun p _ => aw_pos p)
  have hTbound : (∏ p ∈ T, AW p) ≤
      (∏ p ∈ O, BW (L p)) * ∏ p ∈ R, BW p := by
    apply le_of_mul_le_mul_left _ hOpos
    rwa [← mul_assoc]
  let R3 := R.filter (fun p => 3 ∣ p+1)
  let RM := R.filter (fun p => ¬ 3 ∣ p+1)
  have hR3 : R3 ⊆ T := (Finset.filter_subset _ _).trans hR
  have hRM : RM ⊆ T := (Finset.filter_subset _ _).trans hR

  have hb3 : (∏ p ∈ R3, BW p) ≤ smooth := by
    apply hsmooth R3 hR3
    intro p hp
    have hr := (Finset.mem_filter.mp hp).1
    have hg1 := (Finset.mem_filter.mp hr).2
    refine ⟨(Finset.mem_filter.mp hp).2, two_pow_mul_pow_of_odd_primes_eq (by omega) ?_⟩
    intro c hc hc2 hd
    simpa using (hg p).2.1 hg1 c hc hc2 hd
  have hbM : (∏ p ∈ RM, BW p) ≤ mers := by
    apply hmers RM hRM
    intro p hp
    have hr := (Finset.mem_filter.mp hp).1
    have hg1 := (Finset.mem_filter.mp hr).2
    have h3 := (Finset.mem_filter.mp hp).2
    apply two_pow_of_no_odd_prime
    intro c hc hc2 hd
    have hc3 : c = 3 := by simpa using (hg p).2.1 hg1 c hc hc2 hd
    exact h3 (hc3 ▸ hd)
  have hsplit : (∏ p ∈ R, BW p) =
      (∏ p ∈ R3, BW p) * ∏ p ∈ RM, BW p :=
    (Finset.prod_filter_mul_prod_filter_not R (fun p => 3 ∣ p+1) BW).symm
  have hRMnonneg : 0 ≤ ∏ p ∈ RM, BW p :=
    Finset.prod_nonneg (fun p hp => (bw_pos (by have := (hT p (hRM hp)).2; omega)).le)
  have hsmoothnonneg : 0 ≤ smooth := by
    apply le_trans _ hb3
    exact Finset.prod_nonneg (fun p hp => (bw_pos (by have := (hT p (hR3 hp)).2; omega)).le)
  have hRcap : (∏ p ∈ R, BW p) ≤ smooth * mers := by
    rw [hsplit]
    exact mul_le_mul hb3 hbM hRMnonneg hsmoothnonneg
  exact hTbound.trans (mul_le_mul_of_nonneg_left hRcap
    (Finset.prod_nonneg (fun p hp => (bw_pos (hL p hp)).le)))

/-- Bound the contribution of at most this many distinct roots in one valuation class,
using its smallest eligible candidate values and a common bound for the rest. -/
def rootCap (floor : ℕ) : ℕ → List ℕ → ℚ
  | 0, _ => 1
  | b+1, [] => BW floor ^ (b+1)
  | b+1, y::ys => BW y * rootCap floor b ys

private theorem rootCap_one {floor : ℕ} (hf : 2 ≤ floor) (b : ℕ) (es : List ℕ)
    (he : ∀ p ∈ es, 2 ≤ p) : 1 ≤ rootCap floor b es := by
  induction b generalizing es with
  | zero => simp [rootCap]
  | succ b ih =>
    cases es with
    | nil => exact one_le_pow₀ (bw_ge hf)
    | cons y ys =>
      exact one_le_mul_of_one_le_of_one_le (bw_ge (he y (by simp)))
        (ih ys (fun p hp => he p (by simp [hp])))

theorem rootCap_sound {floor : ℕ} (hf : 2 ≤ floor) (b : ℕ) (es : List ℕ) (R : Finset ℕ)
    (he : ∀ p ∈ es, 2 ≤ p ∧ p ≤ floor) (horder : es.Pairwise (· ≤ ·))
    (hcard : R.card ≤ b) (hcover : ∀ p ∈ R, p ∈ es ∨ floor ≤ p) :
    ∏ p ∈ R, BW p ≤ rootCap floor b es := by
  classical
  induction b generalizing es R with
  | zero =>
    have hr : R = ∅ := Finset.card_eq_zero.mp (by omega)
    simp [hr,rootCap]
  | succ b ih =>
    cases es with
    | nil =>
      apply prod_le_pow_of_card (bw_ge hf) _ hcard
      intro q hq
      have hh : floor ≤ q := by simpa using hcover q hq
      exact ⟨(bw_pos (hf.trans hh)).le, B_anti hf hh⟩
    | cons y ys =>
      have hy := he y (by simp)
      have hys : ∀ t ∈ ys, 2 ≤ t ∧ t ≤ floor := fun t ht => he t (by simp [ht])
      obtain ⟨hord,htail⟩ := List.pairwise_cons.mp horder
      by_cases hnon : R.Nonempty
      · obtain ⟨q,hq,hpick⟩ : ∃ q ∈ R, y ∈ R → q = y := by
          by_cases h : y ∈ R
          · exact ⟨y,h,fun _ => rfl⟩
          · obtain ⟨q,hq⟩ := hnon
            exact ⟨q,hq,fun hyR => (h hyR).elim⟩
        have hyq : y ≤ q := by
          rcases hcover q hq with h | hfar
          · rcases List.mem_cons.mp h with eq | ht
            · exact le_of_eq eq.symm
            · exact hord _ ht
          · exact hy.2.trans hfar
        have hnext := ih ys (R.erase q) hys htail (by
          rw [Finset.card_erase_of_mem hq]; omega) (by
          intro p hp
          obtain ⟨hne,hpr⟩ := Finset.mem_erase.mp hp
          rcases hcover p hpr with hi | hfar
          · rcases List.mem_cons.mp hi with hy' | ht
            · subst p
              exact (hne (hpick hpr).symm).elim
            · exact Or.inl ht
          · exact Or.inr hfar)
        rw [← Finset.mul_prod_erase R BW hq]
        apply mul_le_mul (B_anti hy.1 hyq) hnext _ (bw_pos hy.1).le
        apply Finset.prod_nonneg
        intro p hp
        rcases hcover p (Finset.mem_of_mem_erase hp) with hh | hh
        · exact (bw_pos (he p hh).1).le
        · exact (bw_pos (hf.trans hh)).le
      · have hr : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnon
        rw [hr, Finset.prod_empty]
        exact rootCap_one hf _ _ fun p hp => (he p hp).1


end ElevenForest

namespace ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

theorem geometric_far_weight (O T : Finset ℕ) (C b : ℕ) (c4 : 4≤C)
    (hO : ∀ p ∈ O, p.Prime ∧ 5 ≤ p) (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p)
    (hdis : Disjoint O T)
    (hchildren : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ O ∪ T)
    (hunique : ∀ p ∈ T, ∀ p' ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∣ p'+1 → p=p')
    (hcost : (T.filter (fun p => 3 ∣ p+1)).card ≤ b) (far : ∀ p ∈ T, C<p) :
    (∏ p ∈ T, AW p) ≤ (((C:ℚ)+2)/(C:ℚ))^(O.card+b) * (((C:ℚ)+1)/((C:ℚ)-3)) := by
  classical
  let X := C+1
  let M := ((C:ℚ)+1)/((C:ℚ)-3)
  have x2 : 2≤X := by dsimp [X]; omega
  have graph := weight_by_roots O T (fun _ => X) ((BW X)^b) M hO hT hdis hchildren hunique
    (fun _ _ => x2) (fun _ _ p hp _ => by have := far p hp; dsimp [X]; omega) (by
      intro R hr smooth
      apply prod_le_pow_of_card (bw_ge x2)
      · intro p hp
        have hle : X≤p := by have := far p (hr hp); dsimp [X]; omega
        exact ⟨(bw_pos (x2.trans hle)).le,B_anti x2 hle⟩
      · refine (Finset.card_le_card ?_).trans hcost
        intro p hp
        exact Finset.mem_filter.mpr ⟨hr hp,(smooth p hp).1⟩) (by
      intro R hr mers
      apply tail_bound R.card R C rfl c4 (fun p hp => (far p (hr hp)).le)
      intro p hp q hq lt
      obtain ⟨k,hk⟩ := mers p hp
      obtain ⟨l,hl⟩ := mers q hq
      have kl : k<l := by
        by_contra! hn
        have := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hn
        omega
      have pw := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : k+1≤l)
      rw [pow_succ] at pw
      omega)
  have bval : BW X = ((C:ℚ)+2)/(C:ℚ) := by
    unfold BW X
    push_cast
    congr 1 <;> ring
  simpa only [Finset.prod_const, bval, ←mul_assoc, ←pow_add, M] using graph

end ElevenForest

/- The integer horizon in the exponent-eleven partition search. -/
namespace ElevenHorizon

def horizon (H D N h : ℕ) : ℕ :=
  let G := 2*H*D - (H+1)*N
  let A := (2*h+4)*(2*H*D)
  (A+G-1)/G+1

theorem horizon_mul (H D N h : ℕ) (hg : (H+1)*N < 2*H*D) :
    (2*h+4)*(2*H*D) < (horizon H D N h + 1)*(2*H*D - (H+1)*N) := by
  let G := 2*H*D - (H+1)*N
  let A := (2*h+4)*(2*H*D)
  have pos : 0<G := Nat.sub_pos_of_lt hg
  have hle : A ≤ A+G-1 := by omega
  have hdiv : A/G ≤ (A+G-1)/G := Nat.div_le_div_right hle
  have hlt : A < G*(A/G+1) := Nat.lt_mul_div_succ _ pos
  change A < ((A+G-1)/G+1+1)*G
  rw [Nat.mul_comm _ G]
  exact hlt.trans_le (Nat.mul_le_mul_left G (by omega))

theorem path_cap (X : ℚ) (h : ℕ) (hx : 4<X) :
    (X-(2*(h:ℚ)+4))*((X+1)/(X-1))^h ≤ X-4 := by
  have step (A : ℚ) (ha : 0≤A) : (X-A-2)*((X+1)/(X-1)) ≤ X-A := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by linarith : 0<X-1)).mpr
    nlinarith
  have hp : 0≤(X+1)/(X-1) := div_nonneg (by linarith) (by linarith)
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.cast_succ, pow_succ]
    calc
      _ = ((X-(2*(h:ℚ)+4)-2)*((X+1)/(X-1)))*((X+1)/(X-1))^h := by ring
      _ ≤ (X-(2*(h:ℚ)+4))*((X+1)/(X-1))^h :=
        mul_le_mul_of_nonneg_right (step _ (by positivity)) (pow_nonneg hp _)
      _ ≤ X-4 := ih

theorem no_solution_beyond (H D N h : ℕ) (hd : 0<D) (hH : 0<H) (hn : 0<N)
    (gap : (H+1)*N < 2*H*D) (W : ℚ)
    (hcap : let X : ℚ := horizon H D N h+1
        W ≤ ((X+1)/(X-1))^h * (X/(X-4))) :
    (N:ℚ)*W < 2*D*(H:ℚ)/((H:ℚ)+1) := by
  let X : ℚ := (horizon H D N h : ℚ)+1
  let A : ℚ := 2*(h:ℚ)+4
  let B : ℚ := 2*(H:ℚ)*(D:ℚ)
  let Y : ℚ := ((H:ℚ)+1)*(N:ℚ)
  have hx : 0<X := by dsimp [X]; positivity
  have hy : 0<Y := by dsimp [Y]; positivity
  have hb : 0<B := by dsimp [B]; positivity
  have hh := horizon_mul H D N h gap
  have cast : (2*(h:ℚ)+4)*(2*(H:ℚ)*D) < ((horizon H D N h:ℚ)+1)*((2*(H:ℚ)*D)-((H:ℚ)+1)*N) := by
    have hh' : (((2*h+4)*(2*H*D) : ℕ) : ℚ) <
      (((horizon H D N h+1)*(2*H*D-(H+1)*N) : ℕ) : ℚ) := by exact_mod_cast hh
    push_cast [Nat.cast_sub gap.le] at hh'
    exact hh'
  have gap' : A*B < X*(B-Y) := cast
  have xy : X*Y>0 := mul_pos hx hy
  have hab : A*B < X*B := by nlinarith only [gap',xy]
  have xa : A < X := (mul_lt_mul_iff_left₀ hb).mp hab
  have ax4 : 4≤A := by dsimp [A]; linarith [show (0:ℚ) ≤ (h:ℚ) by positivity]
  have x4 : 4<X := ax4.trans_lt xa
  have cp : (X-A)*((X+1)/(X-1))^h ≤ X-4 := path_cap X h x4
  have wpre : W ≤ ((X+1)/(X-1))^h * (X/(X-4)) := hcap
  have wp : (X-A)*W ≤ X := calc
    _ ≤ (X-A)*(((X+1)/(X-1))^h*(X/(X-4))) := mul_le_mul_of_nonneg_left wpre (sub_nonneg.mpr xa.le)
    _ = ((X-A)*((X+1)/(X-1))^h)*(X/(X-4)) := (mul_assoc _ _ _).symm
    _ ≤ (X-4)*(X/(X-4)) := mul_le_mul_of_nonneg_right cp (div_nonneg hx.le (by linarith))
    _ = X := by field_simp [ne_of_gt (sub_pos.mpr x4)]
  have help := mul_le_mul_of_nonneg_left wp hy.le
  have cmp : (Y*W)*(X-A) < B*(X-A) := by nlinarith only [gap',help]
  have final : Y*W < B := (mul_lt_mul_iff_left₀ (sub_pos.mpr xa)).mp cmp
  apply (lt_div_iff₀ (by positivity : 0<(H:ℚ)+1)).mpr
  dsimp [Y,B] at final
  linarith only [final,show (N:ℚ)*W*((H:ℚ)+1) = ((H:ℚ)+1)*N*W by ring,
    show 2*(D:ℚ)*(H:ℚ) = 2*(H:ℚ)*D by ring]

end ElevenHorizon

/- The dyadic Mersenne tail used in the whole-branch integer census. -/
namespace Core243Large
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

def dyadicCeiling (x : ℕ) := 2^((x+1).log2+1)

def mtDynamic (x : ℕ) : Frac :=
  if x<2^61-1 then mt x else ⟨dyadicCeiling x,dyadicCeiling x-4⟩

private theorem ceiling_ge {x : ℕ} (h : ¬x<2^61-1) : 8≤dyadicCeiling x := by
  have hx : 2^3≤x+1 := by omega
  have ht : 3≤(x+1).log2 := (Nat.le_log2 (by omega)).mpr hx
  exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 3≤(x+1).log2+1)

theorem dynamic_tail {x : ℕ} (large : ¬x<2^61-1) {R : Finset ℕ}
    (mers : ∀ p∈R, ∃ k : ℕ, p+1=2^k) (future : ∀ p∈R, x<p) :
    ∏ p∈R, (((p:ℚ)+1)/((p:ℚ)-1)) ≤ (dyadicCeiling x : ℚ)/((dyadicCeiling x : ℚ)-4) := by
  let n := dyadicCeiling x
  have n8 : 8≤n := ceiling_ge large
  have ge (p : ℕ) (hp : p∈R) : n-1≤p := by
    obtain ⟨k,hk⟩ := mers p hp
    have lt : x+1<2^k := by have := future p hp; omega
    have kl := (Nat.log2_lt (by omega : x+1≠0)).mpr lt
    have dv : n ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have sparse (p : ℕ) (hp : p∈R) (q : ℕ) (hq : q∈R) (lt : p<q) : 2*p+1≤q := by
    obtain ⟨k,hk⟩ := mers p hp
    obtain ⟨l,hl⟩ := mers q hq
    have order : k<l := by
      by_contra! bo
      have := Nat.pow_le_pow_right (by decide : 0<2) bo
      omega
    have pw : 2^(k+1)≤2^l := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at pw
    omega
  have ht := tail_bound R.card R (n-1) rfl (by omega) ge sparse
  rw [Nat.cast_sub (by omega : 1≤n), Nat.cast_one] at ht
  convert ht using 1
  ring

theorem mersenne_dynamic (x : ℕ) (R : Finset ℕ) (hp : ∀p∈R,p.Prime)
    (hm : ∀p∈R,∃k : ℕ,p+1=2^k) (hx : ∀p∈R,x<p) :
    ∏p∈R, (((p:ℚ)+1)/((p:ℚ)-1)) ≤ (mtDynamic x).val := by
  by_cases h : x<2^61-1
  · rw [mtDynamic,if_pos h]
    exact mersenne_large x R hp hm hx
  · rw [mtDynamic,if_neg h]
    change _ ≤ (dyadicCeiling x : ℚ)/((dyadicCeiling x-4 : ℕ) : ℚ)
    rw [Nat.cast_sub (by have := ceiling_ge h; omega : 4≤dyadicCeiling x), Nat.cast_ofNat]
    exact dynamic_tail h hm hx

end Core243Large

/- A computational replay of the exponent-eleven census. No external primality oracle is used. -/
namespace OMA.ElevenCensusReplay

structure Node where
  openPrimes : List ℕ
  parts : List ℕ
  denominator : ℕ
  twos : ℕ
  first : ℕ
  deriving Repr

structure Ratio where
  numerator : ℕ
  denominator : ℕ
  deriving Repr

def threshold : ℕ := 2^262

def includePath (v : Ratio) (p : ℕ) : Ratio :=
  ⟨v.numerator*(p+1),v.denominator*(p-1)⟩

def mersennes : List ℕ := [3,7,31,127,8191,131071,524287,2147483647,2305843009213693951]

def mersenneTail (first : ℕ) : Ratio :=
  if first>2305843009213693951 then
    let z := 2^(first.log2+1)
    ⟨z,z-4⟩
  else
    (mersennes.filter (fun p => first≤p)).foldl includePath ⟨2^60,2^60-1⟩

def valuation (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, n => if n%p=0 then 1+valuation p k (n/p) else 0

theorem valuation_correct {p : ℕ} (hp : p.Prime) (fuel n : ℕ) (hn : 0<n)
    (bound : n<p^fuel) : valuation p fuel n = n.factorization p := by
  induction fuel generalizing n with
  | zero => simp at bound; omega
  | succ k ih =>
    by_cases h : n%p=0
    · have d : p∣n := Nat.dvd_of_mod_eq_zero h
      have pos : 0<n/p := Nat.div_pos (Nat.le_of_dvd hn d) hp.pos
      have smaller : n/p<p^k := (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa [pow_succ] using bound)
      have shape : p*(n/p)=n := Nat.mul_div_cancel' d
      have factor : n.factorization p = 1+(n/p).factorization p := by
        conv_lhs => rw [←shape,Nat.factorization_mul hp.ne_zero pos.ne',Finsupp.add_apply]
        simp [hp.factorization]
      rw [valuation,if_pos h,ih _ pos smaller,factor]
    · rw [valuation,if_neg h,Nat.factorization_eq_zero_of_not_dvd (fun d => h (Nat.mod_eq_zero_of_dvd d))]

def ceiling (s : Node) : ℕ :=
  let N := 2^s.twos
  let G := threshold*(2*s.denominator-N)-N
  let A := (2*(s.openPrimes.length+s.parts.length)+4)*2*threshold*s.denominator
  (A+G-1)/G+1

def floor (s : Node) : ℕ :=
  let N := 2^s.twos
  max s.first (N/(2*s.denominator-N)+1)

def excluded (present : Bool) : List ℕ :=
  [5,7,11,17,19,37,43,67,83,257,331,661] ++ (if present then [] else [23,31])

def validShape (parts : List ℕ) (p : ℕ) : Bool :=
  let j := valuation 3 128 (p+1)
  j==0 || parts.contains j

def excludesComposite (p : ℕ) : Bool :=
  Core243Event.trialReject p || Core243Event.fermatReject 128 p 2 || Core243Event.fermatReject 128 p 3

theorem excludesComposite_sound {p : ℕ} (h : excludesComposite p = true) : ¬p.Prime := by
  simp only [excludesComposite,Bool.or_eq_true] at h
  rcases h with (ha|hb)|hc
  · exact Core243Event.trialReject_sound ha
  · exact Core243Event.fermatReject_sound hb
  · exact Core243Event.fermatReject_sound hc

def choices (present : Bool) (s : Node) (lo hi : ℕ) : List ℕ :=
  let ps := Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes
  (ps.filter (fun p => !(excluded present).contains p && validShape s.parts p && !excludesComposite p)).insertionSort (· ≤ ·)

def slotFloor (choices : List ℕ) (first hi child : ℕ) : ℕ :=
  let known := (choices.find? (fun p => (p+1)%child==0)).getD (max (2*child-1) (hi+1))
  min known (2*child*first-1)

def smoothList (choices : List ℕ) (openPrimes : List ℕ) (j : ℕ) : List ℕ :=
  choices.filter (fun p => valuation 3 128 (p+1)==j && !openPrimes.any (fun r => (p+1)%r==0))

def smoothCap (choices : List ℕ) (s : Node) (hi : ℕ) (v : Ratio) (j : ℕ) : Ratio :=
  let needed := s.parts.count j
  if needed==0 then v else
    let used := (smoothList choices s.openPrimes j).take needed
    let far := max (hi+1) (2*3^j-1)
    let after := used.foldl includePath v
    (List.replicate (needed-used.length) far).foldl includePath after

def cap (ps : List ℕ) (s : Node) (first hi : ℕ) : Ratio :=
  let start := mersenneTail first
  let slots := s.openPrimes.foldl (fun v r => includePath v (slotFloor ps first hi r)) start
  [1,2,3,4,5].foldl (smoothCap ps s hi) slots

def after (s : Node) (p : ℕ) : Node :=
  let k := valuation 2 128 (p+1)
  let j := valuation 3 128 (p+1)
  let d := (p+1)/2^k
  ⟨(s.openPrimes.filter (fun r => (p+1)%r != 0)) ++ [p], s.parts.erase j,
    s.denominator/d*p, s.twos+k, p+1⟩

def run (present : Bool) : ℕ → Node → Bool
  | 0, _ => false
  | fuel+1, s =>
    let N := 2^s.twos
    let D := s.denominator
    if 2*D≤N then true else
    if threshold*(2*D-N)≤N then false else
    let hi := ceiling s
    let lo := floor s
    if hi+1 ≥ 2^128 then false else
    if hi<lo then true else
    let ps := choices present s lo hi
    match ps with
    | [] => true
    | first::_ =>
      let v := cap ps s first hi
      if N*v.numerator*(threshold+1) < D*v.denominator*(2*threshold) then true else
      ps.all (fun p => run present fuel (after s p))

def start (present : Bool) (parts : List ℕ) : Node :=
  if present then ⟨[37],parts,2310687,22,4⟩ else ⟨[19,23,31],parts,282007899,29,4⟩

end OMA.ElevenCensusReplay

/- The exact C++ finite search interval for any genuine remaining set.

The horizon and its analytic proof are the census team's geometric forest
bound, based on the path method in PR #42675.
The final theorem specializes it to the integer state invariant and proves
the lower endpoint from the same state equation.
-/

namespace OMA.ElevenPartitionWindow
open ElevenHorizon
open ElevenForest

theorem next_prime_le_horizon (H D N b : ℕ) (O T : Finset ℕ)
    (hd : 0<D) (hH : 0<H) (hn : 0<N) (gap : (H+1)*N < 2*H*D)
    (hO : ∀ p ∈ O, p.Prime ∧ 5 ≤ p) (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p)
    (hdis : Disjoint O T)
    (hchildren : ∀ p ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∈ O ∪ T)
    (hunique : ∀ p ∈ T, ∀ p' ∈ T, ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ∣ p+1 → c ∣ p'+1 → p=p')
    (hcost : (T.filter (fun p => 3 ∣ p+1)).card ≤ b)
    (weight : 2*(D:ℚ)*(H:ℚ)/((H:ℚ)+1) ≤ N*∏ p∈T, AW p) :
    ∃ p∈T, p ≤ horizon H D N (O.card+b) := by
  classical
  let h := O.card+b
  let C := horizon H D N h
  let G := 2*H*D-(H+1)*N
  have big : 4*G < (C+1)*G := calc
    _ ≤ 4*(2*H*D) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ ≤ (2*h+4)*(2*H*D) := Nat.mul_le_mul_right _ (by omega)
    _ < (C+1)*G := horizon_mul H D N h gap
  have bound : 4<C+1 := Nat.lt_of_mul_lt_mul_right big
  by_contra! none
  have cap := geometric_far_weight O T C b (by omega) hO hT hdis hchildren hunique hcost none
  apply (not_lt_of_ge weight) (no_solution_beyond H D N h hd hH hn gap _ ?_)
  change _ ≤ (((C:ℚ)+1+1)/((C:ℚ)+1-1))^h * (((C:ℚ)+1)/((C:ℚ)+1-4))
  rw [show (C:ℚ)+1-1 = C by ring,show (C:ℚ)+1+1 = C+2 by ring,
    show (C:ℚ)+1-4 = C-3 by ring]
  exact cap

end OMA.ElevenPartitionWindow

namespace OMA.ElevenPartitionBridge
open Finset

theorem least_in_window {a z b H : ℕ} {O S : Finset ℕ} (state : State a z b O S)
    (Hpos : 0<H) (Hle : H≤2^a) (small : b≤5)
    (gap : (H+1)*2^z < 2*H*denominator b O) :
    ∃ p∈S, (∀ q∈S,p≤q) ∧ 2^z/(2*denominator b O-2^z) < p ∧
    p ≤ ElevenHorizon.horizon H (denominator b O) (2^z) (O.card + recipients (partition S)) := by
  let D := denominator b O
  let N := 2^z
  have hd : 0<D := by
    exact Nat.mul_pos (by positivity) (Finset.prod_pos fun q hq => (state.old q hq).1.pos)
  have hn : 0<N := by dsimp [N]; positivity
  have nexp : (2:ℕ)^(a+1)=2*2^a := by rw [pow_succ,Nat.mul_comm]
  have E : (2^a+1)*N*(∏ q∈S,(q+1)) = 2*2^a*D*(∏ q∈S,q) := by
    simpa only [nexp] using state.balance
  obtain ⟨lo,hi⟩ := ElevenCensusState.from_integer_balance H (2^a) N D S Hle hd
    (fun q hq => (state.future q hq).1.pos) E
  have same : ∏ q∈S,ElevenCensusState.W q = ∏ q∈S,ElevenForest.AW q := by
    apply Finset.prod_congr rfl
    intro q hq
    have qpos : (0:ℚ)<q := by exact_mod_cast (state.future q hq).1.pos
    unfold ElevenCensusState.W ElevenForest.AW
    field_simp
  have costs := recipient_count S (bounded_cost (state.total.le.trans small))
  have gr := graph state
  rw [same] at lo
  obtain ⟨q,hq,qhi⟩ := OMA.ElevenPartitionWindow.next_prime_le_horizon H D N (recipients (partition S)) O S
    hd Hpos hn gap state.old state.future state.disjoint gr.1 gr.2.1 costs.symm.le lo
  have nonempty : S.Nonempty := ⟨q,hq⟩
  let p := S.min' nonempty
  have hp : p∈S := S.min'_mem nonempty
  have lq : ∀r∈S,p≤r := fun _ hr => S.min'_le _ hr
  refine ⟨p,hp,lq,?_,(lq q hq).trans qhi⟩
  have wp (r : ℕ) (hr : r∈S) : 1≤ElevenCensusState.W r := by
    have rp : (0:ℚ)<r := by exact_mod_cast (state.future r hr).1.pos
    unfold ElevenCensusState.W
    apply (le_div_iff₀ rp).mpr
    linarith
  have tail : 1 ≤ ∏r∈S.erase p,ElevenCensusState.W r :=
    Finset.one_le_prod fun r hr => wp r (mem_of_mem_erase hr)
  have N0 : 0≤(N:ℚ) := by positivity
  have weight : (N:ℚ)*ElevenCensusState.W p < 2*D := by
    rw [← Finset.mul_prod_erase S ElevenCensusState.W hp,←mul_assoc] at hi
    exact (le_mul_of_one_le_right (mul_nonneg N0 (by linarith [wp p hp])) tail).trans_lt hi
  have pp : (0:ℚ)<p := by exact_mod_cast (state.future p hp).1.pos
  unfold ElevenCensusState.W at weight
  rw [←mul_div_assoc] at weight
  have bound := (div_lt_iff₀ pp).mp weight
  apply ElevenCensusState.lower_prime
  exact_mod_cast bound

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

def fixedPresent : Finset ℕ := {5,7,11,17,19,37,43,67,83,257,331,661}
def fixedAbsent : Finset ℕ := insert 23 (insert 31 fixedPresent)

theorem present_exclusions {T : Finset ℕ} (h : InitialPrime T) :
    Disjoint fixedPresent (T.erase 37) := by
  apply Finset.disjoint_left.mpr
  intro p fixed hs
  have hx := (h p (mem_of_mem_erase hs)).2.2
  have n37 := (mem_erase.mp hs).1
  simp only [fixedPresent,mem_insert,mem_singleton,not_or] at fixed hx
  tauto

theorem absent_exclusions {T : Finset ℕ} (h : InitialPrime T) (no37 : 37∉T) :
    Disjoint fixedAbsent ((T.erase 23).erase 31) := by
  apply Finset.disjoint_left.mpr
  intro p fixed hs
  have ht := mem_of_mem_erase (mem_of_mem_erase hs)
  have hx := (h p ht).2.2
  have n31 := (mem_erase.mp hs).1
  have n23 := (mem_erase.mp (mem_of_mem_erase hs)).1
  have n37 : p≠37 := fun e => no37 (e ▸ ht)
  simp only [fixedAbsent,fixedPresent,mem_insert,mem_singleton,not_or] at fixed hx
  tauto

/-- Every genuine state with positive gap has a genuine next choice. It passes the
interval, fixed-prime, exact partition, factorization, and exact-division tests.
The final conjunct preserves the lower endpoint for the recursive call. -/
theorem next_choice {a z b H first : ℕ} {O S fixed : Finset ℕ} (state : State a z b O S)
    (Hpos : 0<H) (Hle : H≤2^a) (small : b≤5) (gap : (H+1)*2^z < 2*H*denominator b O)
    (floor : ∀p∈S, first≤p) (exc : Disjoint fixed S) :
    ∃ p∈S, p.Prime ∧ p∉fixed ∧
      max first (2^z/(2*denominator b O-2^z)+1) ≤ p ∧
      p ≤ ElevenHorizon.horizon H (denominator b O) (2^z) (O.card+recipients (partition S)) ∧
      0<(p+1).factorization 2 ∧ used p ⊆ O ∧
      p+1=2^(p+1).factorization 2 * oddPart p ∧ cost p≤5 ∧
      (cost p=0 ∨ 0<count S (cost p)) ∧
      (∀ j, count (S.erase p) j = count S j - if cost p=j then 1 else 0) ∧
      oddPart p∣denominator b O ∧
      (denominator b O/oddPart p)*p = denominator (b-cost p) (insert p (O \ used p)) ∧
      State a (z+(p+1).factorization 2) (b-cost p) (insert p (O \ used p)) (S.erase p) ∧
      Disjoint fixed (S.erase p) ∧ (∀ q∈S.erase p,p+1≤q) := by
  obtain ⟨p,hp,least,lo,hi⟩ := least_in_window state Hpos Hle small gap
  obtain ⟨two,sub,shape,div,den,next⟩ := advance state hp least
  refine ⟨p,hp,(state.future p hp).1,fun hh => Finset.disjoint_left.mp exc hh hp,
    max_le (floor p hp) (by omega),hi,two,sub,shape,bounded_cost (state.total.le.trans small) p hp,
    Or.inr (count_pos hp),erase_count hp,div,den,next,?_,?_⟩
  · exact Finset.disjoint_left.mpr fun _ hf hs => Finset.disjoint_left.mp exc hf (mem_of_mem_erase hs)
  · intro q hq
    obtain ⟨ne,hqs⟩ := mem_erase.mp hq
    have := least q hqs
    omega

end OMA.ElevenPartitionBridge

namespace OMA.ElevenPartitionBridge
open Finset

/-- The finite supplier list contains the least genuine remaining prime.
The list may use any duplicate-free enumeration of the open set. -/
theorem mem_candidates {a z b p lo hi K : ℕ} {O S : Finset ℕ}
    (state : State a z b O S) (hp : p∈S) (least : ∀q∈S,p≤q)
    (opens : List ℕ) (nd : opens.Nodup) (rep : opens.toFinset=O)
    (low : lo≤p) (high : p≤hi) (hk : hi+1≤2^K) :
    p∈Core243Event.candidates K b (lo-1) hi opens := by
  obtain ⟨two,sub,shape,_,_,_⟩ := advance state hp least
  let choose := fun c => decide (c∈used p)
  have selected : (opens.filter choose).toFinset=used p := by
    ext c
    simp only [List.mem_toFinset,List.mem_filter,choose,decide_eq_true_eq]
    refine ⟨And.right,fun hc => ⟨?_,hc⟩⟩
    exact List.mem_toFinset.mp (rep ▸ sub hc)
  have prodEq : (opens.filter choose).prod = ∏c∈used p,c := by
    have h := List.prod_toFinset id (List.Nodup.filter choose nd)
    simpa only [selected,List.map_id_fun,id_eq] using h.symm
  have p5 := (state.future p hp).2
  have max2 : (p+1).factorization 2≤K :=
    Nat.factorization_le_of_le_pow ((Nat.succ_le_succ high).trans hk)
  have max3 := (Finset.single_le_sum (f:=cost) (fun _ _ => Nat.zero_le _) hp).trans state.total.le
  have positive (c : ℕ) (hc : c∈opens) : 0<c := by
    have ho : c∈O := rep ▸ List.mem_toFinset.mpr hc
    exact (state.old c ho).1.pos
  apply Core243Event.candidate_of_form choose positive two max2 max3 (by omega) high
  simpa only [oddPart,mul_assoc,prodEq] using shape

/-- Interface for a finite certificate at the C++ floor and horizon. A
genuine successor survives fixed-prime exclusions, has a valid updated state,
and gives the lower endpoint for the next recursive call. -/
theorem next_listed {a z b H first K lo hi : ℕ} {O S fixed : Finset ℕ}
    (state : State a z b O S) (Hpos : 0<H) (Hle : H≤2^a) (small : b≤5)
    (gap : (H+1)*2^z < 2*H*denominator b O) (floor : ∀p∈S,first≤p)
    (exc : Disjoint fixed S) (opens : List ℕ) (nd : opens.Nodup) (rep : opens.toFinset=O)
    (lower : lo=max first (2^z/(2*denominator b O-2^z)+1))
    (upper : hi=ElevenHorizon.horizon H (denominator b O) (2^z) (O.card+recipients (partition S)))
    (hk : hi+1≤2^K) :
    ∃ p ∈ Core243Event.candidates K b (lo-1) hi opens, p∈S ∧ p.Prime ∧ p∉fixed ∧
      (cost p=0 ∨ 0<count S (cost p)) ∧
      State a (z+(p+1).factorization 2) (b-cost p) (insert p (O \ used p)) (S.erase p) ∧
      Disjoint fixed (S.erase p) ∧ (∀ q∈S.erase p,p+1≤q) := by
  obtain ⟨p,hp,pr,allowed,loP,hiP,_,_,_,_,slot,_,_,_,step,still,ordered⟩ :=
    next_choice state Hpos Hle small gap floor exc
  have least (q : ℕ) (hq : q∈S) : p≤q := by
    by_cases e : q=p
    · omega
    · have := ordered q (mem_erase.mpr ⟨e,hq⟩)
      omega
  refine ⟨p,mem_candidates state hp least opens nd rep (lower ▸ loP) (upper ▸ hiP) hk,
    hp,pr,allowed,slot,step,still,ordered⟩

end OMA.ElevenPartitionBridge

/- Per-node soundness of the numerical remaining-weight test in the two exponent-eleven
censuses. Candidate records retain the successor's exact power of three and spent ordinary
primes. The primality filter may admit composites. -/
namespace OMA.ElevenRemainingWeight
open Finset ElevenForest ElevenPartitionBridge
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

structure Entry where
  p : ℕ
  j : ℕ
  spent : Finset ℕ
deriving DecidableEq

def entry (p : ℕ) : Entry := ⟨p,cost p,used p⟩
def ordered (es : List Entry) := es.Pairwise fun e f => e.p ≤ f.p

/-- Sorting and interval facts plus completeness only for future primes with no future child. -/
structure Catalog (O S : Finset ℕ) (es : List Entry) (C : ℕ) : Prop where
  order : ordered es
  bounds : ∀ e∈es, 2≤e.p ∧ e.p≤C
  cover : ∀ p∈S, p≤C → used p ⊆ O → entry p ∈ es

def supplier (es : List Entry) (r m C : ℕ) :=
  let default := max (2*r-1) (C+1)
  let found := ((es.find? (fun e => decide (r∈e.spent))).map Entry.p).getD default
  min (2*r*m-1) (min default found)

def smoothList (es : List Entry) (j : ℕ) :=
  (es.filter fun e => decide (e.spent=∅ ∧ e.j=j)).map Entry.p

def smoothFloor (C j : ℕ) := max (C+1) (2*3^j-1)

def remainingWeight (es : List Entry) (O : Finset ℕ) (n : ℕ → ℕ) (m C : ℕ) : ℚ :=
  (∏r∈O, BW (supplier es r m C)) *
    ((∏j∈Icc 1 5, rootCap (smoothFloor C j) (n j) (smoothList es j)) *
      (Core243Large.mtDynamic (m-1)).val)

private theorem first_match {es : List Entry} {pred : Entry → Bool} (ord : ordered es)
    {e : Entry} (mem : e∈es) (yes : pred e = true) :
    ∃ f, es.find? pred = some f ∧ f.p≤e.p := by
  induction es with
  | nil => simp at mem
  | cons a es ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp ord
    by_cases hit : pred a = true
    · refine ⟨a,by simp [List.find?,hit],?_⟩
      rcases List.mem_cons.mp mem with rfl|h
      · exact le_rfl
      · exact head _ h
    · have af : pred a = false := Bool.eq_false_iff.mpr hit
      have m : e∈es := (List.mem_cons.mp mem).resolve_left (fun he => hit (he ▸ yes))
      obtain ⟨f,hf,bound⟩ := ih tail m
      exact ⟨f,by simpa [List.find?,af] using hf,bound⟩

theorem supplier_two {O S : Finset ℕ} {es : List Entry} {C r m : ℕ}
    (cat : Catalog O S es C) (hr : 5 ≤ r) (hm : 2 ≤ m) : 2 ≤ supplier es r m C := by
  have mul : 2*r*2≤2*r*m := Nat.mul_le_mul_left _ hm
  have d : 2 ≤ max (2*r-1) (C+1) := (show 2≤2*r-1 by omega).trans (le_max_left _ _)
  unfold supplier
  apply le_min (by omega)
  apply le_min d
  cases he : es.find? (fun e => decide (r∈e.spent)) with
  | none => exact d
  | some e => exact (cat.bounds _ (List.mem_of_find?_eq_some he)).1

private theorem supplier_le {a z b : ℕ} {O S : Finset ℕ} {es : List Entry} {C m : ℕ}
    (st : State a z b O S) (cat : Catalog O S es C) (low : ∀ q∈S,m≤q)
    {r p : ℕ} (hr : r∈O) (hp : p∈S) (dv : r∣p+1) : supplier es r m C ≤ p := by
  obtain ⟨rpr,r5⟩ := st.old _ hr
  obtain ⟨ppr,p5⟩ := st.future _ hp
  have step := two_mul_le rpr (by omega) ppr (by omega) dv
  unfold supplier
  by_cases hi : p≤C
  · by_cases old : used p⊆O
    · have yes : (decide (r∈(entry p).spent)) = true :=
        decide_eq_true (used_iff.mpr ⟨rpr,by omega,by omega,dv⟩)
      obtain ⟨f,hf,le⟩ := first_match (pred:=fun e => decide (r∈e.spent)) cat.order
        (cat.cover _ hp hi old) yes
      rw [hf]
      exact (min_le_right _ _).trans ((min_le_right _ _).trans le)
    · obtain ⟨c,hc,hn⟩ := Finset.not_subset.mp old
      obtain ⟨pr,c2,c3,dc⟩ := used_iff.mp hc
      have cS := (mem_union.mp ((graph st).1 _ hp _ pr c2 c3 dc)).resolve_left hn
      have rc : r≠c := fun e => hn (e ▸ hr)
      have tr := (Nat.coprime_primes Nat.prime_two rpr).mpr (by omega)
      have tc := (Nat.coprime_primes Nat.prime_two pr).mpr (by omega)
      have rc' := (Nat.coprime_primes rpr pr).mpr rc
      have odd := Nat.odd_iff.mp (ppr.odd_of_ne_two (by omega))
      have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
      have both : 2*r*c ∣ p+1 := (Nat.coprime_mul_iff_left.mpr ⟨tc,rc'⟩).mul_dvd_of_dvd_of_dvd
        (tr.mul_dvd_of_dvd_of_dvd even dv) dc
      have size := (Nat.mul_le_mul_left (2*r) (low _ cS)).trans (Nat.le_of_dvd (by omega) both)
      exact (min_le_left _ _).trans (by omega)
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans (max_le (by omega) (by omega)))

private theorem smooth_empty {p k j : ℕ} (h : p+1=2^k*3^j) : used p=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro c hc
  obtain ⟨pr,c2,c3,dv⟩ := used_iff.mp hc
  rw [h] at dv
  rcases pr.dvd_mul.mp dv with d|d
  · exact c2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow d))
  · exact c3 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow d))

private theorem smooth_bound {a z b : ℕ} {O S R : Finset ℕ} {es : List Entry} {C : ℕ}
    (st : State a z b O S) (cat : Catalog O S es C) (C1 : 1≤C)
    (small : ∀p∈S,cost p≤5) (sub : R⊆S)
    (smooth : ∀p∈R, 3∣p+1 ∧ ∃ k j : ℕ, p+1=2^k*3^j) :
    (∏p∈R,BW p) ≤ ∏j∈Icc 1 5, rootCap (smoothFloor C j) (count S j) (smoothList es j) := by
  classical
  have maps (p : ℕ) (hp : p∈R) : cost p∈Icc 1 5 :=
    mem_Icc.mpr ⟨Nat.prime_three.factorization_pos_of_dvd (by omega) (smooth _ hp).1,small _ (sub hp)⟩
  rw [← Finset.prod_fiberwise_of_maps_to maps BW]
  apply Finset.prod_le_prod
  · intro j hj
    apply Finset.prod_nonneg
    intro p hp
    obtain ⟨_,p5⟩ := st.future _ (sub (mem_filter.mp hp).1)
    unfold BW
    apply div_nonneg (by positivity)
    exact sub_nonneg.mpr (by exact_mod_cast (show 1≤p by omega))
  · intro j hj
    apply rootCap_sound (floor:=smoothFloor C j) ((by omega : 2≤C+1).trans (le_max_left _ _))
    · intro p hp
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
      have hh := cat.bounds _ (List.mem_filter.mp he).1
      exact ⟨hh.1,hh.2.trans ((Nat.le_succ C).trans (le_max_left _ _))⟩
    · exact List.pairwise_map.mpr (cat.order.filter _)
    · apply Finset.card_le_card
      intro p hp
      obtain ⟨hr,eq⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨sub hr,eq⟩
    · intro p hp
      obtain ⟨hr,hj'⟩ := mem_filter.mp hp
      obtain ⟨_,k,t,shape⟩ := smooth _ hr
      have empty := smooth_empty shape
      by_cases hi : p≤C
      · left
        apply List.mem_map.mpr
        refine ⟨entry p,List.mem_filter.mpr ⟨cat.cover _ (sub hr) hi (by simp [empty]),?_⟩,rfl⟩
        simp [entry,empty,hj']
      · right
        have odd := Nat.odd_iff.mp ((st.future p (sub hr)).1.odd_of_ne_two (by have := (st.future p (sub hr)).2; omega))
        have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
        have twos := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
        have two : 2≤2^(p+1).factorization 2 := Nat.pow_le_pow_right (n:=2) (by decide) twos
        have form := candidate_shape ((graph st).2.2 _ (sub hr))
        rw [empty,Finset.prod_empty,mul_one,hj'] at form
        have bound := Nat.mul_le_mul_right (3^j) two
        exact max_le (by omega) (by omega)

/-- The smallest retained entry is a lower bound for every future prime: the actual
least prime has only old children and the global horizon places it in the catalog. -/
theorem first_lower {a z b : ℕ} {O S : Finset ℕ} {e : Entry} {es : List Entry} {C : ℕ}
    (st : State a z b O S) (cat : Catalog O S (e::es) C) (within : ∃p∈S,p≤C) :
    ∀q∈S,e.p≤q := by
  obtain ⟨p,hp,hi⟩ := within
  let u := S.min' ⟨p,hp⟩
  have hu : u∈S := S.min'_mem _
  have least (q) (hq : q∈S) : u≤q := S.min'_le _ hq
  obtain ⟨pr,p5⟩ := st.future _ hu
  have listed := cat.cover _ hu ((least _ hp).trans hi) (least_consumes_open hu least pr p5 (graph st).1)
  have eu : e.p≤u := by
    rcases List.mem_cons.mp listed with eq|mem
    · exact le_of_eq (congrArg Entry.p eq.symm)
    · exact (List.pairwise_cons.mp cat.order).1 _ mem
  exact fun q hq => eu.trans (least _ hq)

/-- The exact three factors in the C++ per-node comparison, with the real multiplicities,
including missing recipients and suppliers beyond the horizon. -/
theorem remainingWeight_sound {a z b : ℕ} {O S : Finset ℕ} {e : Entry} {es : List Entry} {C : ℕ}
    (st : State a z b O S) (cat : Catalog O S (e::es) C) (small : ∀q∈S,cost q≤5)
    (within : ∃p∈S,p≤C) :
    (∏p∈S, AW p) ≤ remainingWeight (e::es) O (count S) e.p C := by
  classical
  have low := first_lower st cat within
  have bounds := cat.bounds e (by simp)
  have g := graph st
  apply weight_by_roots O S _ _ _ st.old st.future st.disjoint g.1 g.2.1
  · intro r hr
    exact supplier_two cat (st.old _ hr).2 bounds.1
  · intro r hr p hp hv
    exact supplier_le st cat low hr hp hv
  · intro R sub h
    exact smooth_bound st cat (by omega) small sub h
  · intro R sub h
    apply Core243Large.mersenne_dynamic (e.p-1) R (fun p hp => (st.future _ (sub hp)).1) h
    intro p hp
    have := low p (sub hp)
    omega

end OMA.ElevenRemainingWeight

/- Equality of the executable per-node rational weight and the graph bound. -/
namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge
open ElevenCensusReplay
abbrev E := ElevenRemainingWeight.Entry
abbrev Cata := ElevenRemainingWeight.Catalog

def tag (s : Node) (p : ℕ) : E :=
  ⟨p,valuation 3 128 (p+1),(s.openPrimes.filter (fun r => (p+1)%r==0)).toFinset⟩

def val (v : Ratio) : ℚ := (v.numerator:ℚ)/v.denominator
def frac (v : Ratio) : Core243Large.Frac := ⟨v.numerator,v.denominator⟩

private theorem inc_val (v : Ratio) {p : ℕ} (hp : 1≤p) :
    val (includePath v p)=val v * BW p := by
  simp [val,includePath,BW,Nat.cast_sub hp,div_mul_div_comm]

private theorem fold_factor {α : Type} (xs : List α) (step : Ratio → α → Ratio) (f : α → ℚ)
    (h : ∀v,∀x∈xs,val (step v x)=val v*f x) (v : Ratio) :
    val (xs.foldl step v)=val v*(xs.map f).prod := by
  induction xs generalizing v with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih (fun v y hy => h v y (by simp [hy])),h v x (by simp)]
    simp [mul_assoc]

private theorem tail_frac (first : ℕ) (hfirst : 1≤first) :
    frac (mersenneTail first)=Core243Large.mtDynamic (first-1) := by
  let start : Ratio := ⟨2^60,2^60-1⟩
  have same (l : List ℕ) (v : Ratio) :
      frac ((l.filter (fun p => decide (first≤p))).foldl includePath v) =
      l.foldl (fun acc p => acc.mul (if first-1<p then Core243Large.bWeight p else ⟨1,1⟩))
        (frac v) := by
    induction l generalizing v with
    | nil => rfl
    | cons p l ih =>
      by_cases yes : first≤p
      · have pos : first-1<p := by omega
        simp only [List.filter_cons,decide_eq_true yes,ite_true,List.foldl_cons,if_pos pos]
        exact ih (includePath v p)
      · have neg : ¬first-1<p := by omega
        simpa [List.filter_cons,yes,neg,Core243Large.Frac.mul,frac] using ih v
  by_cases big : first>2305843009213693951
  · have test : ¬first-1<2^61-1 := by norm_num; omega
    rw [mersenneTail,if_pos big,Core243Large.mtDynamic,if_neg test]
    simp [frac,Core243Large.dyadicCeiling,
      show first-1+1=first by omega]
  · have test : first-1<2^61-1 := by norm_num; omega
    rw [mersenneTail,if_neg big,Core243Large.mtDynamic,if_pos test]
    exact same mersennes start

private theorem smooth_tags (xs : List ℕ) (s : Node) (j : ℕ) :
    ElevenRemainingWeight.smoothList (xs.map (tag s)) j = smoothList xs s.openPrimes j := by
  simp only [ElevenRemainingWeight.smoothList,List.filter_map,List.map_map]
  change (List.map id _)=_
  rw [List.map_id]
  apply List.filter_congr
  intro p hp
  simp only [Function.comp_apply,tag,List.toFinset_eq_empty_iff,List.filter_eq_nil_iff,beq_iff_eq]
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_false, and_comm]

private theorem slot_tags (xs : List ℕ) (s : Node) {r first hi : ℕ}
    (hr : r∈s.openPrimes) (bounded : ∀p∈xs,p≤hi) :
    ElevenRemainingWeight.supplier (xs.map (tag s)) r first hi = slotFloor xs first hi r := by
  unfold ElevenRemainingWeight.supplier slotFloor
  rw [List.find?_map]
  have same : (fun e : E => decide (r∈e.spent)) ∘ tag s =
      (fun p => (p+1)%r==0) := by
    funext p
    apply Bool.eq_iff_iff.mpr
    simp [tag,hr]
  rw [same]
  cases h : xs.find? (fun p => (p+1)%r==0) with
  | none => simp [min_comm]
  | some p =>
    have b := bounded _ (List.mem_of_find?_eq_some h)
    have le : p ≤ max (2*r-1) (hi+1) := b.trans ((Nat.le_succ _).trans (le_max_right _ _))
    simp [tag,min_eq_right le,min_comm]

private theorem cap_take (f n : ℕ) (l : List ℕ) :
    ((l.take n).map BW).prod * BW f^(n-(l.take n).length)=rootCap f n l := by
  induction n generalizing l with
  | zero => simp [rootCap]
  | succ n ih =>
    cases l with
    | nil => simp [rootCap]
    | cons x l => simpa [rootCap,mul_assoc] using congrArg (BW x * ·) (ih l)

private theorem smooth_value (xs : List ℕ) (s : Node) (hi j : ℕ) (v : Ratio)
    (bounded : ∀p∈xs,2≤p) (C1 : 1≤hi) :
    val (smoothCap xs s hi v j) = val v *
      rootCap (ElevenRemainingWeight.smoothFloor hi j) (s.parts.count j) (smoothList xs s.openPrimes j) := by
  let n := s.parts.count j
  let l := smoothList xs s.openPrimes j
  let f := ElevenRemainingWeight.smoothFloor hi j
  have fl : 1≤f := (show 1≤hi+1 by omega).trans (le_max_left _ _)
  by_cases zero : n=0
  · simp [smoothCap,show s.parts.count j=0 from zero,rootCap]
  · have nn : (s.parts.count j==0)=false := by simpa [n] using zero
    simp only [smoothCap,nn,Bool.false_eq_true,if_false]
    change val ((List.replicate (n-(l.take n).length) f).foldl includePath
      ((l.take n).foldl includePath v)) = val v * rootCap f n l
    rw [fold_factor _ includePath BW (by
      intro a p hp
      have eq := (List.mem_replicate.mp hp).2
      exact inc_val a (eq ▸ fl))]
    rw [fold_factor _ includePath BW (by
      intro a p hp
      have mem := List.mem_of_mem_take hp
      exact inc_val a ((by decide : 1≤2).trans (bounded _ (List.mem_filter.mp mem).1)))]
    rw [List.map_replicate,List.prod_replicate,mul_assoc,cap_take]

private theorem cap_value {a z b : ℕ} {O S : Finset ℕ} {s : Node} {h : ℕ} {t : List ℕ} {C : ℕ}
    (st : State a z b O S) (cat : Cata O S ((h::t).map (tag s)) C)
    (nd : s.openPrimes.Nodup) (rep : s.openPrimes.toFinset=O)
    (parts : ∀j∈Icc 1 5,s.parts.count j=count S j) :
    val (cap (h::t) s h C)=ElevenRemainingWeight.remainingWeight
      ((h::t).map (tag s)) O (count S) h C := by
  let xs := h::t
  let rs := xs.map (tag s)
  have bounds (p : ℕ) (hp : p∈xs) : 2≤p ∧ p≤C :=
    cat.bounds _ (List.mem_map_of_mem (f:=tag s) hp)
  have hh := bounds h (by simp [xs])
  have floors (r : ℕ) (hr : r∈s.openPrimes) :
      2 ≤ ElevenRemainingWeight.supplier rs r h C := by
    have ho : r∈O := rep ▸ List.mem_toFinset.mpr hr
    exact ElevenRemainingWeight.supplier_two cat (st.old _ ho).2 hh.1
  let slot := fun r => ElevenRemainingWeight.supplier rs r h C
  let smooth := fun j => rootCap (ElevenRemainingWeight.smoothFloor C j) (count S j)
      (ElevenRemainingWeight.smoothList rs j)
  have jset : ([1,2,3,4,5]:List ℕ).toFinset = Icc 1 5 := by decide
  have proveJ (j : ℕ) (hj : j∈([1,2,3,4,5]:List ℕ)) (v : Ratio) :
      val (smoothCap xs s C v j) = val v * smooth j := by
    have jmem : j∈Icc 1 5 := jset ▸ List.mem_toFinset.mpr hj
    rw [smooth_value xs s C j v (fun p hp => (bounds _ hp).1) (by omega)]
    simp only [smooth,rs,smooth_tags,parts j jmem]
  have jint := List.prod_toFinset smooth (l:=[1,2,3,4,5]) (by decide)
  rw [jset] at jint
  have sint := List.prod_toFinset (fun r => BW (slot r)) nd
  rw [rep] at sint
  unfold cap
  rw [fold_factor _ (smoothCap xs s C) smooth (fun v j hj => proveJ _ hj v),←jint]
  rw [fold_factor _ _ (fun r => BW (slot r)) (by
    intro v r hr
    rw [←slot_tags xs s hr (fun p hp => (bounds _ hp).2)]
    exact inc_val _ ((by decide : 1≤2).trans (floors _ hr))),←sint]
  have mt := congrArg Core243Large.Frac.val (tail_frac h ((by decide : 1≤2).trans hh.1))
  change val (mersenneTail h)=_ at mt
  rw [mt]
  unfold ElevenRemainingWeight.remainingWeight
  change _ = (∏r∈O,BW (slot r))*((∏j∈Icc 1 5,smooth j)*_)
  ring

theorem cap_sound {a z b : ℕ} {O S : Finset ℕ} {s : Node} {h : ℕ} {t : List ℕ} {C : ℕ}
    (st : State a z b O S) (cat : Cata O S ((h::t).map (tag s)) C)
    (nd : s.openPrimes.Nodup) (rep : s.openPrimes.toFinset=O)
    (parts : ∀j∈Icc 1 5,s.parts.count j=count S j)
    (small : ∀p∈S,cost p≤5) (within : ∃p∈S,p≤C) :
    (∏p∈S,AW p) ≤ val (cap (h::t) s h C) := by
  rw [cap_value st cat nd rep parts]
  exact ElevenRemainingWeight.remainingWeight_sound st cat small within

end OMA.ElevenReplayCap

/- Soundness of the sorted candidate catalog at every admissible search node. -/
namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay

private theorem old_shape {a z b : ℕ} {s : Node} {S : Finset ℕ}
    {p lo hi : ℕ} (st : State a z b s.openPrimes.toFinset S)
    (nd : s.openPrimes.Nodup) (hp : p∈S) (old : used p ⊆ s.openPrimes.toFinset)
    (lp : lo≤p) (high : p≤hi) (limit : hi+1<2^128) :
    p∈Core243Event.candidates 128 b (lo-1) hi s.openPrimes := by
  let choose := fun c => decide (c∈used p)
  have selected : (s.openPrimes.filter choose).toFinset=used p := by
    ext c
    simp only [List.mem_toFinset,List.mem_filter,choose,decide_eq_true_eq]
    exact ⟨And.right,fun hc => ⟨List.mem_toFinset.mp (old hc),hc⟩⟩
  have prodEq : (s.openPrimes.filter choose).prod = ∏c∈used p,c := by
    have h := List.prod_toFinset id (List.Nodup.filter choose nd)
    simpa only [selected,List.map_id_fun,id_eq] using h.symm
  obtain ⟨pr,p5⟩ := st.future p hp
  have odd := Nat.odd_iff.mp (pr.odd_of_ne_two (by omega))
  have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
  have twos := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
  have max2 : (p+1).factorization 2≤128 :=
    Nat.factorization_le_of_le_pow ((Nat.succ_le_succ high).trans limit.le)
  have max3 := (Finset.single_le_sum (f:=cost) (fun _ _ => Nat.zero_le _) hp).trans st.total.le
  apply Core243Event.candidate_of_form choose (fun c hc => (st.old c (List.mem_toFinset.mpr hc)).1.pos)
    twos max2 max3 (by omega) high
  simpa only [prodEq] using candidate_shape ((graph st).2.2 p hp)

private theorem true_tag {a z b : ℕ} {s : Node} {S : Finset ℕ} {p : ℕ}
    (st : State a z b s.openPrimes.toFinset S) (limit : p+1<2^128)
    (old : used p ⊆ s.openPrimes.toFinset) : tag s p = ElevenRemainingWeight.entry p := by
  have k : valuation 3 128 (p+1) = cost p :=
    valuation_correct Nat.prime_three _ _ (by omega) (limit.trans_le (Nat.pow_le_pow_left (by decide) 128))
  have spent : (s.openPrimes.filter (fun r => (p+1)%r==0)).toFinset = used p := by
    ext c
    simp only [List.mem_toFinset,List.mem_filter,beq_iff_eq]
    constructor
    · rintro ⟨ho,d⟩
      obtain ⟨pr,c5⟩ := st.old c (List.mem_toFinset.mpr ho)
      exact used_iff.mpr ⟨pr,by omega,by omega,Nat.dvd_of_mod_eq_zero d⟩
    · intro hc
      exact ⟨List.mem_toFinset.mp (old hc),Nat.mod_eq_zero_of_dvd (used_iff.mp hc).2.2.2⟩
  simp [tag,ElevenRemainingWeight.entry,k,spent]

theorem choices_catalog {present : Bool} {a z lo hi : ℕ} {s : Node} {S : Finset ℕ}
    (st : State a z s.parts.sum s.openPrimes.toFinset S) (nd : s.openPrimes.Nodup)
    (lo2 : 2≤lo) (lower : ∀p∈S,lo≤p) (limit : hi+1<2^128)
    (survives : ∀p∈S, p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes →
      p+1<2^128 → p∈choices present s lo hi) :
    Cata s.openPrimes.toFinset S ((choices present s lo hi).map (tag s)) hi := by
  constructor
  · apply List.pairwise_map.mpr
    apply List.pairwise_insertionSort
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    simp only [choices,List.mem_insertionSort,List.mem_filter] at hp
    have range := of_decide_eq_true (List.mem_filter.mp hp.1).2
    change 2≤p ∧ p≤hi
    omega
  · intro p hp hhi old
    have short : p+1<2^128 := by omega
    rw [←true_tag st short old]
    exact List.mem_map_of_mem (survives p hp (old_shape st nd hp old (lower _ hp) hhi limit) short)

theorem choices_cap_cross {present : Bool} {a z lo hi : ℕ} {s : Node} {S : Finset ℕ}
    {h : ℕ} {t : List ℕ} (st : State a z s.parts.sum s.openPrimes.toFinset S)
    (nd : s.openPrimes.Nodup) (lo2 : 2≤lo) (lower : ∀p∈S,lo≤p)
    (limit : hi+1<2^128) (within : ∃p∈S,p≤hi) (small : ∀p∈S,cost p≤5)
    (parts : ∀j∈Icc 1 5,s.parts.count j=count S j)
    (survives : ∀p∈S,p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes →
      p+1<2^128 → p∈choices present s lo hi) (head : choices present s lo hi=h::t) :
    let v := cap (h::t) s h hi
    (v.denominator:ℚ)*(∏p∈S,AW p) ≤ v.numerator := by
  let v := cap (h::t) s h hi
  have cat := choices_catalog st nd lo2 lower limit survives
  rw [head] at cat
  have bound := cap_sound st cat nd rfl parts small within
  change (∏p∈S,AW p) ≤ (v.numerator:ℚ)/v.denominator at bound
  change (v.denominator:ℚ)*(∏p∈S,AW p) ≤ v.numerator
  by_cases zero : v.denominator=0
  · simp [zero]
  · have pos : (0:ℚ)<v.denominator := by exact_mod_cast Nat.pos_of_ne_zero zero
    simpa only [mul_comm] using (le_div_iff₀ pos).mp bound

end OMA.ElevenReplayCap

/- Soundness of the exact integer replay for the exponent-eleven balance. -/
namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

/-- Connect the executable node to the actual finite set of unexpanded primes. -/
structure Realizes (present : Bool) (a : ℕ) (s : Node) (S : Finset ℕ) : Prop where
  state : State a s.twos s.parts.sum s.openPrimes.toFinset S
  den : s.denominator = denominator s.parts.sum s.openPrimes.toFinset
  nodup : s.openPrimes.Nodup
  noZero : 0∉s.parts
  counts : ∀ j, 0<j → s.parts.count j = count S j
  small : s.parts.sum≤5
  lower : ∀p∈S,s.first≤p
  fixed : Disjoint (excluded present).toFinset S
  first_two : 2 ≤ s.first

private theorem parts_length (l : List ℕ) (noZero : 0∉l) (small : l.sum≤5) :
    l.length = l.count 1 + l.count 2 + l.count 3 + l.count 4 + l.count 5 := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have hit : p∈p::l := by simp
    have pos : p≠0 := fun h => noZero (h ▸ hit)
    have le := (List.le_sum_of_mem hit).trans small
    have rest := ih (fun h => noZero (List.mem_cons_of_mem _ h)) (by simpa using
      (show p+l.sum≤5 from small) |> fun h => (by omega : l.sum≤5))
    have cases : p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl <;> simp [rest] <;> omega

theorem length_eq {present a s S} (r : Realizes present a s S) :
    s.parts.length = recipients (partition S) := by
  rw [parts_length s.parts r.noZero r.small]
  simp only [recipients,partition]
  rw [r.counts 1 (by decide),r.counts 2 (by decide),r.counts 3 (by decide),r.counts 4 (by decide),
      r.counts 5 (by decide)]

private theorem open_length {xs : List ℕ} (h : xs.Nodup) : xs.toFinset.card = xs.length := by
  rw [List.card_toFinset,List.Nodup.dedup h]

theorem cap_gap {N D : ℕ} (gap : N<threshold*(2*D-N)) :
    (threshold+1)*N<2*threshold*D := by
  have eq : threshold*(2*D-N) = threshold*(2*D)-threshold*N := Nat.mul_sub _ _ _
  rw [eq] at gap
  have same : 2*threshold*D=threshold*(2*D) := by ring
  rw [same, Nat.add_mul, one_mul]
  omega

theorem interval_ceiling {present a s S} (r : Realizes present a s S) :
    ceiling s = ElevenHorizon.horizon threshold (denominator s.parts.sum s.openPrimes.toFinset)
      (2^s.twos) (s.openPrimes.toFinset.card + recipients (partition S)) := by
  have balance : threshold*(2*s.denominator-2^s.twos)-2^s.twos =
      2*threshold*s.denominator-(threshold+1)*2^s.twos := by
    rw [Nat.mul_sub,Nat.add_mul,one_mul]
    have eq : 2*threshold*s.denominator=threshold*(2*s.denominator) := by ring
    omega
  rw [← r.den,open_length r.nodup,←length_eq r]
  simp only [ceiling,ElevenHorizon.horizon,balance]
  ac_rfl

private theorem shape_ok {present a s S p} (r : Realizes present a s S) (hp : p∈S)
    (limit : p+1<2^128) : validShape s.parts p=true := by
  have large : p+1<3^128 := limit.trans_le (Nat.pow_le_pow_left (by decide : 2≤3) _)
  have v := valuation_correct Nat.prime_three 128 (p+1) (by omega) large
  simp only [validShape,v]
  by_cases e : cost p=0
  · simp [cost] at e
    simp [e]
  · have n := count_pos hp
    have mem := List.count_pos_iff.mp (by rw [r.counts (cost p) (by omega)]; exact n)
    simp [show (p+1).factorization 3 ∈ s.parts from mem]

theorem choice_mem {present a s S p lo hi} (r : Realizes present a s S) (hp : p∈S)
    (raw : p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes)
    (limit : p+1<2^128) : p∈choices present s lo hi := by
  have excludedP : p∉excluded present := fun hx => Finset.disjoint_left.mp r.fixed (List.mem_toFinset.mpr hx) hp
  have composite : excludesComposite p=false := Bool.eq_false_iff.mpr fun bad =>
    excludesComposite_sound bad (r.state.future p hp).1
  have ef : (excluded present).contains p=false := by simpa using excludedP
  simpa only [choices,List.mem_insertionSort,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true'] using
    (show p∈Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes ∧
      ((excluded present).contains p=false ∧ validShape s.parts p=true) ∧ excludesComposite p=false from
      ⟨raw,⟨ef,shape_ok r hp limit⟩,composite⟩)

theorem next_live {present a s S} (r : Realizes present a s S) (ha : 262≤a)
    (_upper : 2^s.twos<2*s.denominator) (gap : 2^s.twos<threshold*(2*s.denominator-2^s.twos))
    (limit : ceiling s+1<2^128) :
    ∃p∈choices present s (floor s) (ceiling s), p∈S ∧ (∀q∈S,p≤q) ∧ p+1<2^128 := by
  have Hle : threshold≤2^a := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ha
  obtain ⟨p,raw,hp,_,_,_,_,_,ordered⟩ := next_listed r.state (Nat.two_pow_pos _ : 0<threshold) Hle r.small
    (r.den ▸ cap_gap gap) r.lower r.fixed s.openPrimes r.nodup rfl
    (show floor s = _ by simp only [floor,r.den]) (interval_ceiling r) limit.le
  have high : p≤ceiling s := (of_decide_eq_true (List.mem_filter.mp raw).2).2
  have short : p+1<2^128 := by omega
  refine ⟨p,choice_mem r hp raw short,hp,?_,short⟩
  intro q hq
  by_cases e : q=p
  · omega
  · have := ordered q (mem_erase.mpr ⟨e,hq⟩)
    omega

end OMA.ElevenReplaySound

namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

/-- The only analytic pruning input to the recursive soundness theorem.
The cap ratio is cross-multiplied to allow a zero denominator. -/
def CapSound : Prop :=
  ∀ {present : Bool} {a : ℕ} {s : Node} {S : Finset ℕ} {first : ℕ} {rest : List ℕ},
    Realizes present a s S → 262≤a →
    2^s.twos<2*s.denominator → 2^s.twos<threshold*(2*s.denominator-2^s.twos) →
    ceiling s+1<2^128 → floor s≤ceiling s →
    choices present s (floor s) (ceiling s)=first::rest →
    let v := cap (first::rest) s first (ceiling s)
    (v.denominator:ℚ)*(∏p∈S,ElevenForest.AW p) ≤ v.numerator

private theorem erase_sum {present a s S p} (r : Realizes present a s S) (hp : p∈S) :
    (s.parts.erase (cost p)).sum = s.parts.sum-cost p := by
  by_cases z : cost p=0
  · simp [z,List.erase_of_not_mem r.noZero]
  · have mem := List.count_pos_iff.mp (by rw [r.counts (cost p) (by omega)]; exact count_pos hp)
    have h := (List.perm_cons_erase mem).sum_eq
    simp only [List.sum_cons] at h
    omega

theorem after_realizes {present a s S p} (r : Realizes present a s S) (hp : p∈S)
    (least : ∀q∈S,p≤q) (limit : p+1<2^128) :
    Realizes present a (after s p) (S.erase p) := by
  have v2 := valuation_correct Nat.prime_two 128 (p+1) (by omega) limit
  have v3 := valuation_correct Nat.prime_three 128 (p+1) (by omega)
    (limit.trans_le (Nat.pow_le_pow_left (by decide : 2≤3) _))
  obtain ⟨_,_,shape,_,denStep,step⟩ := advance r.state hp least
  have dEq : (p+1)/2^((p+1).factorization 2) = oddPart p :=
    Nat.div_eq_of_eq_mul_right (by positivity) shape
  let keep := fun q => (p+1)%q != 0
  have openSet :
      ((s.openPrimes.filter keep) ++ [p]).toFinset = insert p (s.openPrimes.toFinset \ used p) := by
    ext q
    simp only [List.mem_toFinset,List.mem_append,List.mem_filter,List.mem_singleton,
      mem_insert,mem_sdiff,keep,bne_iff_ne]
    by_cases hq : q∈s.openPrimes
    · obtain ⟨pr,q5⟩ := r.state.old q (List.mem_toFinset.mpr hq)
      have eq : q∈used p ↔ (p+1)%q=0 := by
        rw [used_iff]
        exact ⟨fun h => Nat.mod_eq_zero_of_dvd h.2.2.2,
          fun h => ⟨pr,by omega,by omega,Nat.dvd_of_mod_eq_zero h⟩⟩
      simp [hq,eq,or_comm]
    · simp [hq]
  have nextSum : ((after s p).parts).sum = s.parts.sum-cost p := by
    simpa only [after,v3] using erase_sum r hp
  have nextOpens : (after s p).openPrimes.toFinset = insert p (s.openPrimes.toFinset \ used p) := openSet
  have nextTwos : (after s p).twos = s.twos+(p+1).factorization 2 := by simp only [after,v2]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [nextTwos,nextSum,nextOpens] using step
  · rw [nextSum,nextOpens]
    simpa only [after,v2,dEq,r.den] using denStep
  · change (s.openPrimes.filter keep ++ [p]).Nodup
    rw [List.nodup_append_comm]
    simp only [List.singleton_append,List.nodup_cons,List.mem_filter,not_and]
    exact ⟨fun hx => (Finset.disjoint_left.mp r.state.disjoint (List.mem_toFinset.mpr hx) hp).elim,
      r.nodup.filter keep⟩
  · exact fun h => r.noZero (List.mem_of_mem_erase h)
  · intro j hj
    simp only [after,v3,List.count_erase,beq_iff_eq,r.counts j hj,erase_count hp]
  · rw [nextSum]
    exact (Nat.sub_le _ _).trans r.small
  · intro q hq
    change p+1≤q
    obtain ⟨ne,mem⟩ := mem_erase.mp hq
    have := least q mem
    omega
  · exact Finset.disjoint_left.mpr fun _ hf hs => Finset.disjoint_left.mp r.fixed hf (mem_of_mem_erase hs)
  · change 2≤p+1
    have := (r.state.future p hp).2
    omega

end OMA.ElevenReplaySound

namespace OMA.ElevenReplaySound
open Finset ElevenCensusReplay ElevenPartitionBridge

theorem weight_bounds {present a s S} (r : Realizes present a s S) (ha : 262≤a) :
    2*(s.denominator:ℚ)*threshold/((threshold:ℚ)+1) ≤
        (2^s.twos:ℕ)*(∏p∈S,ElevenForest.AW p) ∧
    (2^s.twos:ℕ)*(∏p∈S,ElevenForest.AW p) < 2*s.denominator := by
  have Hle : threshold≤2^a := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) ha
  have Dpos : 0<s.denominator := by
    rw [r.den]
    exact Nat.mul_pos (by positivity) (Finset.prod_pos (fun c hc => (r.state.old c hc).1.pos))
  have nexp : (2:ℕ)^(a+1)=2*2^a := by rw [pow_succ,Nat.mul_comm]
  have E : (2^a+1)*2^s.twos*(∏q∈S,(q+1))=2*2^a*s.denominator*(∏q∈S,q) := by
    simpa only [r.den,nexp] using r.state.balance
  have w := ElevenCensusState.from_integer_balance threshold (2^a) (2^s.twos) s.denominator S Hle Dpos
    (fun q hq => (r.state.future q hq).1.pos) E
  have same : ∏q∈S,ElevenCensusState.W q = ∏q∈S,ElevenForest.AW q := by
    apply Finset.prod_congr rfl
    intro q hq
    have qpos : (0:ℚ)<q := by exact_mod_cast (r.state.future q hq).1.pos
    unfold ElevenCensusState.W ElevenForest.AW
    field_simp
  simpa only [same] using w

theorem below_two {present a s S} (r : Realizes present a s S) (ha : 262≤a) :
    2^s.twos<2*s.denominator := by
  have weight : (1:ℚ)≤∏p∈S,ElevenForest.AW p := by
    apply Finset.one_le_prod
    intro p _
    unfold ElevenForest.AW
    exact le_add_of_nonneg_right (by positivity)
  have h := (le_mul_of_one_le_right (show (0:ℚ)≤((2^s.twos:ℕ):ℚ) by positivity) weight).trans_lt
    (weight_bounds r ha).2
  exact_mod_cast h

end OMA.ElevenReplaySound

/-! A faster rational upper bound for each of the four remaining distributions. -/
namespace OMA.ElevenRemainingWeight
open Finset ElevenForest ElevenPartitionBridge
private theorem rapid_smooth_empty {p k j : ℕ} (h : p+1=2^k*3^j) : used p=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro c hc
  obtain ⟨pr,c2,c3,dv⟩ := used_iff.mp hc
  rw [h] at dv
  rcases pr.dvd_mul.mp dv with d|d
  · exact c2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow d))
  · exact c3 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow d))

private theorem rapid_smooth_bound {a z b : ℕ} {O S R : Finset ℕ} {es : List Entry} {C : ℕ}
    (st : State a z b O S) (cat : Catalog O S es C) (C1 : 1≤C)
    (small : ∀p∈S,cost p≤5) (sub : R⊆S)
    (smooth : ∀p∈R, 3∣p+1 ∧ ∃ k j : ℕ, p+1=2^k*3^j) :
    (∏p∈R,BW p) ≤ ∏j∈Icc 1 5, rootCap (smoothFloor C j) (count S j) (smoothList es j) := by
  classical
  have maps (p : ℕ) (hp : p∈R) : cost p∈Icc 1 5 :=
    mem_Icc.mpr ⟨Nat.prime_three.factorization_pos_of_dvd (by omega) (smooth _ hp).1,small _ (sub hp)⟩
  rw [← Finset.prod_fiberwise_of_maps_to maps BW]
  apply Finset.prod_le_prod
  · intro j hj
    apply Finset.prod_nonneg
    intro p hp
    obtain ⟨_,p5⟩ := st.future _ (sub (mem_filter.mp hp).1)
    unfold BW
    apply div_nonneg (by positivity)
    exact sub_nonneg.mpr (by exact_mod_cast (show 1≤p by omega))
  · intro j hj
    apply rootCap_sound (floor:=smoothFloor C j) ((by omega : 2≤C+1).trans (le_max_left _ _))
    · intro p hp
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
      have hh := cat.bounds _ (List.mem_filter.mp he).1
      exact ⟨hh.1,hh.2.trans ((Nat.le_succ C).trans (le_max_left _ _))⟩
    · exact List.pairwise_map.mpr (cat.order.filter _)
    · apply Finset.card_le_card
      intro p hp
      obtain ⟨hr,eq⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨sub hr,eq⟩
    · intro p hp
      obtain ⟨hr,hj'⟩ := mem_filter.mp hp
      obtain ⟨_,k,t,shape⟩ := smooth _ hr
      have empty := rapid_smooth_empty shape
      by_cases hi : p≤C
      · left
        apply List.mem_map.mpr
        refine ⟨entry p,List.mem_filter.mpr ⟨cat.cover _ (sub hr) hi (by simp [empty]),?_⟩,rfl⟩
        simp [entry,empty,hj']
      · right
        have odd := Nat.odd_iff.mp ((st.future p (sub hr)).1.odd_of_ne_two (by have := (st.future p (sub hr)).2; omega))
        have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
        have twos := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
        have two : 2≤2^(p+1).factorization 2 := Nat.pow_le_pow_right (n:=2) (by decide) twos
        have form := candidate_shape ((graph st).2.2 _ (sub hr))
        rw [empty,Finset.prod_empty,mul_one,hj'] at form
        have bound := Nat.mul_le_mul_right (3^j) two
        exact max_le (by omega) (by omega)

end OMA.ElevenRemainingWeight
namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay
private theorem rapid_inc_val (v : Ratio) {p : ℕ} (hp : 1≤p) :
    val (includePath v p)=val v * BW p := by
  simp [val,includePath,BW,Nat.cast_sub hp,div_mul_div_comm]

private theorem rapid_fold_factor {α : Type} (xs : List α) (step : Ratio → α → Ratio) (f : α → ℚ)
    (h : ∀v,∀x∈xs,val (step v x)=val v*f x) (v : Ratio) :
    val (xs.foldl step v)=val v*(xs.map f).prod := by
  induction xs generalizing v with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih (fun v y hy => h v y (by simp [hy])),h v x (by simp)]
    simp [mul_assoc]

private theorem rapid_tail_frac (first : ℕ) (hfirst : 1≤first) :
    frac (mersenneTail first)=Core243Large.mtDynamic (first-1) := by
  let start : Ratio := ⟨2^60,2^60-1⟩
  have same (l : List ℕ) (v : Ratio) :
      frac ((l.filter (fun p => decide (first≤p))).foldl includePath v) =
      l.foldl (fun acc p => acc.mul (if first-1<p then Core243Large.bWeight p else ⟨1,1⟩))
        (frac v) := by
    induction l generalizing v with
    | nil => rfl
    | cons p l ih =>
      by_cases yes : first≤p
      · have pos : first-1<p := by omega
        simp only [List.filter_cons,decide_eq_true yes,ite_true,List.foldl_cons,if_pos pos]
        exact ih (includePath v p)
      · have neg : ¬first-1<p := by omega
        simpa [List.filter_cons,yes,neg,Core243Large.Frac.mul,frac] using ih v
  by_cases big : first>2305843009213693951
  · have test : ¬first-1<2^61-1 := by norm_num; omega
    rw [mersenneTail,if_pos big,Core243Large.mtDynamic,if_neg test]
    simp [frac,Core243Large.dyadicCeiling,
      show first-1+1=first by omega]
  · have test : first-1<2^61-1 := by norm_num; omega
    rw [mersenneTail,if_neg big,Core243Large.mtDynamic,if_pos test]
    exact same mersennes start

private theorem rapid_smooth_tags (xs : List ℕ) (s : Node) (j : ℕ) :
    ElevenRemainingWeight.smoothList (xs.map (tag s)) j = smoothList xs s.openPrimes j := by
  simp only [ElevenRemainingWeight.smoothList,List.filter_map,List.map_map]
  change (List.map id _)=_
  rw [List.map_id]
  apply List.filter_congr
  intro p hp
  simp only [Function.comp_apply,tag,List.toFinset_eq_empty_iff,List.filter_eq_nil_iff,beq_iff_eq]
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_false, and_comm]

private theorem rapid_cap_take (f n : ℕ) (l : List ℕ) :
    ((l.take n).map BW).prod * BW f^(n-(l.take n).length)=rootCap f n l := by
  induction n generalizing l with
  | zero => simp [rootCap]
  | succ n ih =>
    cases l with
    | nil => simp [rootCap]
    | cons x l => simpa [rootCap,mul_assoc] using congrArg (BW x * ·) (ih l)

private theorem rapid_smooth_value (xs : List ℕ) (s : Node) (hi j : ℕ) (v : Ratio)
    (bounded : ∀p∈xs,2≤p) (C1 : 1≤hi) :
    val (smoothCap xs s hi v j) = val v *
      rootCap (ElevenRemainingWeight.smoothFloor hi j) (s.parts.count j) (smoothList xs s.openPrimes j) := by
  let n := s.parts.count j
  let l := smoothList xs s.openPrimes j
  let f := ElevenRemainingWeight.smoothFloor hi j
  have fl : 1≤f := (show 1≤hi+1 by omega).trans (le_max_left _ _)
  by_cases zero : n=0
  · simp [smoothCap,show s.parts.count j=0 from zero,rootCap]
  · have nn : (s.parts.count j==0)=false := by simpa [n] using zero
    simp only [smoothCap,nn,Bool.false_eq_true,if_false]
    change val ((List.replicate (n-(l.take n).length) f).foldl includePath
      ((l.take n).foldl includePath v)) = val v * rootCap f n l
    rw [rapid_fold_factor _ includePath BW (by
      intro a p hp
      have eq := (List.mem_replicate.mp hp).2
      exact rapid_inc_val a (eq ▸ fl))]
    rw [rapid_fold_factor _ includePath BW (by
      intro a p hp
      have mem := List.mem_of_mem_take hp
      exact rapid_inc_val a ((by decide : 1≤2).trans (bounded _ (List.mem_filter.mp mem).1)))]
    rw [List.map_replicate,List.prod_replicate,mul_assoc,rapid_cap_take]

end OMA.ElevenReplayCap

/- Adapted from the 23-and-47 estimate. Each minimal future prime is charged to one ordinary open child. When every
ordinary prime is at least 23 and the ternary budget is spent, only the five
dyadic multipliers below 23 can lead to another future prime. The exact
integer effective floor applies @studer's Graham path bound to this restricted
set of multipliers. The full forest decomposition uses the earlier path
inequality and ordinary-prime uniqueness from the accepted reductions. -/
namespace OMA.ElevenParentRapid
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

/-- If some ternary factors remain, any multiplier smaller than 23 is 3-smooth.
When none remain the multiplier is dyadic. -/
def factors (remaining : Bool) : List Nat :=
  if remaining then [1,2,3,4,6,8,9,12,16,18] else [1,2,4,8,16]
def parentReject (p : Nat) := (excluded true).contains p || excludesComposite p
def floorReference (remaining : Bool) (p : Nat) : Nat :=
  (((factors remaining).filter (fun k=> !parentReject (2*k*p-1))).foldr min 23)

/- Repeated candidate primes share the same two multiplier bounds. The table validates both against the reference predicate. -/
namespace MultiplierTable
inductive Memo where
  | nil
  | branch (p dyadic smooth : Nat) (left right : Memo)

def find (p : Nat) : Memo → Option (Nat × Nat)
  | .nil => none
  | .branch q u v left right =>
      if p<q then find p left else if q<p then find p right else some (u,v)

def valid : Memo → Bool
  | .nil => true
  | .branch p u v left right =>
      (u==floorReference false p && v==floorReference true p) && valid left && valid right

theorem valid_branch {p u v left right}
    (values : (u==floorReference false p && v==floorReference true p)=true)
    (hl : valid left=true) (hr : valid right=true) : valid (.branch p u v left right)=true := by
  simp only [valid,values,hl,hr,Bool.true_and]

theorem find_valid (p : Nat) (t : Memo) (ok : valid t=true) {u v}
    (found : find p t=some (u,v)) : u=floorReference false p ∧ v=floorReference true p := by
  induction t with
  | nil => simp [find] at found
  | branch q a b left right il ir =>
    simp only [valid,Bool.and_eq_true,beq_iff_eq] at ok
    unfold find at found
    split at found
    · exact il ok.1.2 found
    · split at found
      · exact ir ok.2 found
      · have eq : p=q := by omega
        cases eq
        cases found
        exact ok.1.1
private def block64 : Memo := (.branch 21023 23 23 (.branch 11743 23 3 (.branch 9343 23 23 (.branch 8191 1 1 .nil .nil) .nil) (.branch 16381 23 12 .nil .nil)) (.branch 28031 23 12 (.branch 24571 16 16 .nil .nil) (.branch 48991 23 6 .nil .nil)))
private def block65 : Memo := (.branch 97927 23 6 (.branch 74167 23 3 (.branch 73727 23 23 (.branch 63487 23 23 .nil .nil) .nil) (.branch 94207 23 3 .nil .nil)) (.branch 126943 23 23 (.branch 98047 23 23 .nil .nil) (.branch 131071 16 16 .nil .nil)))
private def block32 : Memo := (.branch 63463 23 3 block64 block65)
private def block66 : Memo := (.branch 262111 1 1 (.branch 223087 23 3 (.branch 196583 8 8 (.branch 195967 23 6 .nil .nil) .nil) (.branch 253951 1 1 .nil .nil)) (.branch 294911 23 23 (.branch 282487 1 1 .nil .nil) (.branch 391711 1 1 .nil .nil)))
private def block67 : Memo := (.branch 524287 1 1 (.branch 501947 23 6 (.branch 441887 8 8 .nil .nil) (.branch 524221 23 9 .nil .nil)) (.branch 562943 2 2 (.branch 547087 23 12 .nil .nil) (.branch 563663 23 23 .nil .nil)))
private def block33 : Memo := (.branch 393143 23 23 block66 block67)
private def block16 : Memo := (.branch 149503 23 9 block32 block33)
private def block68 : Memo := (.branch 783421 4 4 (.branch 761087 2 2 (.branch 672767 2 2 (.branch 589751 23 23 .nil .nil) .nil) (.branch 780287 23 6 .nil .nil)) (.branch 786271 23 9 (.branch 783487 23 23 .nil .nil) (.branch 786431 23 6 .nil .nil)))
private def block69 : Memo := (.branch 896927 2 2 (.branch 884591 23 23 (.branch 880127 2 2 .nil .nil) (.branch 892351 23 23 .nil .nil)) (.branch 1048447 1 1 (.branch 1015423 4 4 .nil .nil) (.branch 1048573 23 3 .nil .nil)))
private def block34 : Memo := (.branch 847103 23 3 block68 block69)
private def block70 : Memo := (.branch 1158217 23 6 (.branch 1142333 8 3 (.branch 1141631 23 12 (.branch 1129951 4 4 .nil .nil) .nil) (.branch 1157341 23 12 .nil .nil)) (.branch 1178623 23 23 (.branch 1169683 23 3 .nil .nil) (.branch 1270651 23 23 .nil .nil)))
private def block71 : Memo := (.branch 1568767 16 16 (.branch 1521983 2 2 (.branch 1345471 23 23 .nil .nil) (.branch 1566847 23 12 .nil .nil)) (.branch 1694207 23 18 (.branch 1572607 23 3 .nil .nil) (.branch 1712287 1 1 .nil .nil)))
private def block35 : Memo := (.branch 1335023 23 3 block70 block71)
private def block17 : Memo := (.branch 1127311 4 4 block34 block35)
private def block8 : Memo := (.branch 564973 23 18 block16 block17)
private def block72 : Memo := (.branch 1793983 4 4 (.branch 1769111 23 23 (.branch 1767487 23 3 (.branch 1758727 23 3 .nil .nil) .nil) (.branch 1769167 16 16 .nil .nil)) (.branch 2029567 16 3 (.branch 2007791 23 6 .nil .nil) (.branch 2031103 4 4 .nil .nil)))
private def block73 : Memo := (.branch 2283583 23 3 (.branch 2259871 23 9 (.branch 2259847 23 6 (.branch 2251771 4 4 .nil .nil) .nil) (.branch 2259967 23 3 .nil .nil)) (.branch 2338603 23 23 (.branch 2284703 8 3 .nil .nil) (.branch 2350463 8 8 .nil .nil)))
private def block36 : Memo := (.branch 2096893 23 3 block72 block73)
private def block74 : Memo := (.branch 2669903 23 3 (.branch 2542391 2 2 (.branch 2541151 23 6 (.branch 2373247 1 1 .nil .nil) .nil) (.branch 2568431 2 2 .nil .nil)) (.branch 2690783 23 9 (.branch 2670011 23 6 .nil .nil) (.branch 2691053 2 2 .nil .nil)))
private def block75 : Memo := (.branch 3047423 23 23 (.branch 3042943 23 23 (.branch 3036511 1 1 .nil .nil) (.branch 3047411 23 9 .nil .nil)) (.branch 3121087 23 12 (.branch 3120643 23 23 .nil .nil) (.branch 3135487 16 3 .nil .nil)))
private def block37 : Memo := (.branch 2691067 16 3 block74 block75)
private def block18 : Memo := (.branch 2350847 23 3 block36 block37)
private def block76 : Memo := (.branch 3438223 23 23 (.branch 3374731 23 23 (.branch 3317557 16 3 (.branch 3145721 23 6 .nil .nil) .nil) (.branch 3424573 23 18 .nil .nil)) (.branch 3520507 23 18 (.branch 3438583 23 9 .nil .nil) (.branch 3520511 2 2 .nil .nil)))
private def block77 : Memo := (.branch 4505791 4 4 (.branch 3587711 23 23 (.branch 3587707 16 16 .nil .nil) (.branch 4194271 4 4 .nil .nil)) (.branch 4681471 23 23 (.branch 4632871 1 1 .nil .nil) (.branch 4681727 8 8 .nil .nil)))
private def block38 : Memo := (.branch 3587657 23 12 block76 block77)
private def block78 : Memo := (.branch 5136863 23 3 (.branch 5062097 23 23 (.branch 4923791 23 23 (.branch 4746493 23 23 .nil .nil) .nil) (.branch 5136847 1 1 .nil .nil)) (.branch 6086623 23 23 (.branch 5382107 23 12 .nil .nil) (.branch 6241033 23 9 .nil .nil)))
private def block79 : Memo := (.branch 6849151 23 23 (.branch 6291437 23 23 (.branch 6290681 23 23 .nil .nil) (.branch 6755071 23 23 .nil .nil)) (.branch 7070191 1 1 (.branch 7052543 8 8 .nil .nil) (.branch 7070207 23 3 .nil .nil)))
private def block39 : Memo := (.branch 6267367 16 3 block78 block79)
private def block19 : Memo := (.branch 4717997 23 18 block38 block39)
private def block9 : Memo := (.branch 3145327 23 23 block18 block19)
private def block4 : Memo := (.branch 1714477 23 18 block8 block9)
private def block80 : Memo := (.branch 8996863 23 23 (.branch 8126401 1 1 (.branch 8123383 23 23 (.branch 8071901 23 6 .nil .nil) .nil) (.branch 8126431 1 1 .nil .nil)) (.branch 9007087 23 23 (.branch 9004927 23 23 .nil .nil) (.branch 9018487 23 18 .nil .nil)))
private def block81 : Memo := (.branch 10764211 16 12 (.branch 9435977 2 2 (.branch 9388031 23 23 (.branch 9039607 23 3 .nil .nil) .nil) (.branch 9492991 23 9 .nil .nil)) (.branch 12050431 1 1 (.branch 11629777 23 3 .nil .nil) (.branch 12058531 23 12 .nil .nil)))
private def block40 : Memo := (.branch 9039487 23 23 block80 block81)
private def block82 : Memo := (.branch 12534271 23 12 (.branch 12189623 2 2 (.branch 12189503 23 3 (.branch 12144031 23 12 .nil .nil) .nil) (.branch 12189647 8 8 .nil .nil)) (.branch 12581357 23 23 (.branch 12535807 23 12 .nil .nil) (.branch 13551457 23 12 .nil .nil)))
private def block83 : Memo := (.branch 14349463 23 12 (.branch 14152877 23 23 (.branch 14143487 23 3 .nil .nil) (.branch 14153311 23 9 .nil .nil)) (.branch 16123903 23 3 (.branch 16121887 1 1 .nil .nil) (.branch 16248703 23 23 .nil .nil)))
private def block41 : Memo := (.branch 14082043 4 4 block82 block83)
private def block20 : Memo := (.branch 12144007 1 1 block40 block41)
private def block84 : Memo := (.branch 17944831 4 4 (.branch 16252861 23 12 (.branch 16252801 23 23 (.branch 16249951 23 23 .nil .nil) .nil) (.branch 16777183 23 3 .nil .nil)) (.branch 17981503 23 23 (.branch 17949703 23 18 .nil .nil) (.branch 18014167 23 18 .nil .nil)))
private def block85 : Memo := (.branch 18874111 16 12 (.branch 18277327 1 1 (.branch 18040831 23 23 .nil .nil) (.branch 18279791 23 23 .nil .nil)) (.branch 18874367 2 2 (.branch 18874313 2 2 .nil .nil) (.branch 20338631 23 23 .nil .nil)))
private def block42 : Memo := (.branch 18023167 23 3 block84 block85)
private def block86 : Memo := (.branch 25083391 16 16 (.branch 24292087 23 23 (.branch 20612863 23 9 (.branch 20339027 8 8 .nil .nil) .nil) (.branch 24379391 23 6 .nil .nil)) (.branch 25161727 23 23 (.branch 25100287 1 1 .nil .nil) (.branch 27021311 23 6 .nil .nil)))
private def block87 : Memo := (.branch 28601983 4 3 (.branch 28280831 23 23 (.branch 27131903 23 3 .nil .nil) (.branch 28305791 23 23 .nil .nil)) (.branch 32251903 23 23 (.branch 28703743 23 23 .nil .nil) (.branch 32505727 23 23 .nil .nil)))
private def block43 : Memo := (.branch 27034687 23 23 block86 block87)
private def block21 : Memo := (.branch 20338847 23 23 block42 block43)
private def block10 : Memo := (.branch 16248823 23 23 block20 block21)
private def block88 : Memo := (.branch 36046327 1 1 (.branch 33554167 16 3 (.branch 33548287 23 23 (.branch 33292033 23 23 .nil .nil) .nil) (.branch 36024017 2 2 .nil .nil)) (.branch 36157951 23 23 (.branch 36138691 23 9 .nil .nil) (.branch 36529663 23 18 .nil .nil)))
private def block89 : Memo := (.branch 37067647 1 1 (.branch 36559583 23 12 (.branch 36555263 8 8 (.branch 36555247 23 3 .nil .nil) .nil) (.branch 37062967 23 3 .nil .nil)) (.branch 37743907 23 3 (.branch 37429123 23 9 .nil .nil) (.branch 37743983 23 23 .nil .nil)))
private def block44 : Memo := (.branch 36555227 23 23 block88 block89)
private def block90 : Memo := (.branch 41243101 23 6 (.branch 40487987 23 23 (.branch 38273023 23 18 (.branch 37748663 23 23 .nil .nil) .nil) (.branch 40677407 8 8 .nil .nil)) (.branch 46519111 23 23 (.branch 43057151 23 9 .nil .nil) (.branch 48758783 23 3 .nil .nil)))
private def block91 : Memo := (.branch 50200543 23 12 (.branch 50138623 23 23 (.branch 49938431 23 9 .nil .nil) (.branch 50145301 4 4 .nil .nil)) (.branch 53849111 23 6 (.branch 50200573 23 12 .nil .nil) (.branch 54042623 23 23 .nil .nil)))
private def block45 : Memo := (.branch 49930303 23 18 block90 block91)
private def block22 : Memo := (.branch 37744073 23 3 block44 block45)
private def block92 : Memo := (.branch 65011447 16 6 (.branch 64946143 23 18 (.branch 57110527 23 23 (.branch 56561663 23 23 .nil .nil) .nil) (.branch 65003713 23 23 .nil .nil)) (.branch 67108351 4 4 (.branch 66572383 23 3 .nil .nil) (.branch 71779327 23 23 .nil .nil)))
private def block93 : Memo := (.branch 72315391 23 23 (.branch 72147967 16 12 (.branch 72056671 23 6 .nil .nil) (.branch 72272971 1 1 .nil .nil)) (.branch 73056271 1 1 (.branch 72975961 1 1 .nil .nil) (.branch 73566781 1 1 .nil .nil)))
private def block46 : Memo := (.branch 71781223 23 3 block92 block93)
private def block94 : Memo := (.branch 75214847 8 3 (.branch 74907631 16 16 (.branch 74903551 23 23 (.branch 74125927 16 16 .nil .nil) .nil) (.branch 74907907 23 3 .nil .nil)) (.branch 75487823 23 23 (.branch 75483647 23 23 .nil .nil) (.branch 75487967 23 3 .nil .nil)))
private def block95 : Memo := (.branch 82189823 23 18 (.branch 75497467 23 3 (.branch 75497327 2 2 .nil .nil) (.branch 81356111 23 23 .nil .nil)) (.branch 86011657 23 23 (.branch 85436891 2 2 .nil .nil) (.branch 86114143 23 9 .nil .nil)))
private def block47 : Memo := (.branch 75497251 23 9 block94 block95)
private def block23 : Memo := (.branch 74069887 16 16 block46 block47)
private def block11 : Memo := (.branch 55015423 23 3 block22 block23)
private def block5 : Memo := (.branch 32505793 23 18 block10 block11)
private def block2 : Memo := (.branch 7157503 4 3 block4 block5)
private def block96 : Memo := (.branch 100278271 23 12 (.branch 97152511 16 12 (.branch 96195103 23 12 (.branch 93071941 23 6 .nil .nil) .nil) (.branch 97385983 23 23 .nil .nil)) (.branch 100646911 23 9 (.branch 100335583 23 23 .nil .nil) (.branch 100650623 8 8 .nil .nil)))
private def block97 : Memo := (.branch 113124883 23 18 (.branch 113123071 16 16 (.branch 112338593 2 2 (.branch 104594701 23 23 .nil .nil) .nil) (.branch 113123327 23 6 .nil .nil)) (.branch 114220927 23 12 (.branch 114220543 4 3 .nil .nil) (.branch 114806623 23 23 .nil .nil)))
private def block48 : Memo := (.branch 100663097 23 23 block96 block97)
private def block98 : Memo := (.branch 148158463 23 18 (.branch 140054527 23 23 (.branch 129006853 23 23 (.branch 128958847 16 16 .nil .nil) .nil) (.branch 144185311 16 9 .nil .nil)) (.branch 150975647 2 2 (.branch 149814787 23 3 .nil .nil) (.branch 150976367 23 3 .nil .nil)))
private def block99 : Memo := (.branch 164379503 23 23 (.branch 153064063 4 4 (.branch 151895047 23 3 .nil .nil) (.branch 162712223 23 23 .nil .nil)) (.branch 186076447 23 23 (.branch 172078957 23 23 .nil .nil) (.branch 186908671 23 23 .nil .nil)))
private def block49 : Memo := (.branch 151887871 1 1 block98 block99)
private def block24 : Memo := (.branch 114818303 8 8 block48 block49)
private def block100 : Memo := (.branch 200800771 16 16 (.branch 200555743 4 4 (.branch 200548351 23 9 (.branch 199753471 23 23 .nil .nil) .nil) (.branch 200581207 23 23 .nil .nil)) (.branch 215982847 1 1 (.branch 201326143 23 23 .nil .nil) (.branch 219149407 23 23 .nil .nil)))
private def block101 : Memo := (.branch 229637851 1 1 (.branch 229600621 1 1 (.branch 227807011 1 1 .nil .nil) (.branch 229636607 23 6 .nil .nil)) (.branch 259979263 23 18 (.branch 257917441 23 9 .nil .nil) (.branch 260045791 16 16 .nil .nil)))
private def block50 : Memo := (.branch 226492127 23 23 block100 block101)
private def block102 : Memo := (.branch 292253827 1 1 (.branch 288227327 23 23 (.branch 287896591 23 23 (.branch 277920703 23 3 .nil .nil) .nil) (.branch 291903847 16 12 .nil .nil)) (.branch 296503807 16 16 (.branch 292437503 2 2 .nil .nil) (.branch 300859367 2 2 .nil .nil)))
private def block103 : Memo := (.branch 341729567 23 23 (.branch 306151423 23 23 (.branch 303792127 23 3 .nil .nil) (.branch 328759103 8 8 .nil .nil)) (.branch 344454911 2 2 (.branch 344046631 4 4 .nil .nil) (.branch 370991843 23 23 .nil .nil)))
private def block51 : Memo := (.branch 301989307 23 3 block102 block103)
private def block25 : Memo := (.branch 260046847 23 23 block50 block51)
private def block12 : Memo := (.branch 194336767 23 23 block24 block25)
private def block104 : Memo := (.branch 402603647 23 3 (.branch 401162407 1 1 (.branch 400504843 23 23 (.branch 384826657 23 6 .nil .nil) .nil) (.branch 401554051 23 23 .nil .nil)) (.branch 438345343 23 23 (.branch 402650111 23 23 .nil .nil) (.branch 438906367 23 18 .nil .nil)))
private def block105 : Memo := (.branch 578527231 23 23 (.branch 532610821 16 6 (.branch 520029463 23 23 (.branch 519962623 4 4 .nil .nil) .nil) (.branch 536866807 23 23 .nil .nil)) (.branch 584883647 8 8 (.branch 584875007 23 23 .nil .nil) (.branch 593007031 16 16 .nil .nil)))
private def block52 : Memo := (.branch 459182263 23 23 block104 block105)
private def block106 : Memo := (.branch 607551103 23 9 (.branch 603971551 23 6 (.branch 603906047 2 2 (.branch 603213943 23 9 .nil .nil) .nil) (.branch 603978587 23 6 .nil .nil)) (.branch 607576063 4 4 (.branch 607551487 23 3 .nil .nil) (.branch 612228103 23 23 .nil .nil)))
private def block107 : Memo := (.branch 779353727 23 23 (.branch 688840703 23 23 (.branch 688166911 4 4 .nil .nil) (.branch 743742847 23 12 .nil .nil)) (.branch 802224127 23 23 (.branch 802193407 23 23 .nil .nil) (.branch 802668511 16 16 .nil .nil)))
private def block53 : Memo := (.branch 612366631 23 23 block106 block107)
private def block26 : Memo := (.branch 599261183 23 23 block52 block53)
private def block108 : Memo := (.branch 905182463 23 3 (.branch 867661891 23 6 (.branch 805304831 23 23 (.branch 805300211 23 23 .nil .nil) .nil) (.branch 900273151 23 23 .nil .nil)) (.branch 911228047 23 6 (.branch 905785343 23 23 .nil .nil) (.branch 916151167 1 1 .nil .nil)))
private def block109 : Memo := (.branch 1177068511 4 4 (.branch 1073733343 23 23 (.branch 1039917313 23 23 .nil .nil) (.branch 1167615391 23 23 .nil .nil)) (.branch 1224734431 23 23 (.branch 1207956031 23 6 .nil .nil) (.branch 1301086207 23 3 .nil .nil)))
private def block54 : Memo := (.branch 916159927 23 12 block108 block109)
private def block110 : Memo := (.branch 1610600063 23 23 (.branch 1610283007 23 23 (.branch 1604452351 23 23 (.branch 1377828827 2 2 .nil .nil) .nil) (.branch 1610416127 2 2 .nil .nil)) (.branch 1800937471 23 6 (.branch 1753061857 16 16 .nil .nil) (.branch 1836806143 23 23 .nil .nil)))
private def block111 : Memo := (.branch 2147205121 23 23 (.branch 2080366303 23 9 (.branch 2079833983 23 9 .nil .nil) (.branch 2130434143 23 23 .nil .nil)) (.branch 2147483647 23 23 (.branch 2147477503 23 18 .nil .nil) (.branch 2305818617 23 18 .nil .nil)))
private def block55 : Memo := (.branch 2063339281 16 16 block110 block111)
private def block27 : Memo := (.branch 1377819647 2 2 block54 block55)
private def block13 : Memo := (.branch 805300007 23 3 block26 block27)
private def block6 : Memo := (.branch 384303103 23 3 block12 block13)
private def block112 : Memo := (.branch 2370535423 23 23 (.branch 2370220561 23 23 (.branch 2369982751 23 23 (.branch 2314139647 23 23 .nil .nil) .nil) (.branch 2370236383 23 3 .nil .nil)) (.branch 2413817347 16 16 (.branch 2396913151 23 23 .nil .nil) (.branch 2430205951 1 1 .nil .nil)))
private def block113 : Memo := (.branch 3108905983 23 12 (.branch 2753247247 23 6 (.branch 2752373047 23 3 (.branch 2638164223 4 4 .nil .nil) .nil) (.branch 3074031943 23 23 .nil .nil)) (.branch 3209166847 1 1 (.branch 3204439087 23 23 .nil .nil) (.branch 3210739711 4 4 .nil .nil)))
private def block56 : Memo := (.branch 2449165183 23 23 block112 block113)
private def block114 : Memo := (.branch 3623136767 2 2 (.branch 3455725543 4 3 (.branch 3221219327 2 2 (.branch 3221200127 23 23 .nil .nil) .nil) (.branch 3460145407 23 23 .nil .nil)) (.branch 3673462783 23 23 (.branch 3655073791 23 9 .nil .nil) (.branch 4126679071 4 4 .nil .nil)))
private def block115 : Memo := (.branch 4260888607 23 18 (.branch 4160716831 23 23 (.branch 4159700983 23 23 .nil .nil) (.branch 4160741383 23 3 .nil .nil)) (.branch 4294148101 16 16 (.branch 4261412863 23 9 .nil .nil) (.branch 4595124223 23 23 .nil .nil)))
private def block57 : Memo := (.branch 4159668223 23 23 block114 block115)
private def block28 : Memo := (.branch 3220676611 1 1 block56 block57)
private def block116 : Memo := (.branch 4898342047 23 3 (.branch 4831800047 2 2 (.branch 4827630091 4 4 (.branch 4793827327 1 1 .nil .nil) .nil) (.branch 4898049901 1 1 .nil .nil)) (.branch 4898937727 23 23 (.branch 4898908381 16 16 .nil .nil) (.branch 5510725631 23 6 .nil .nil)))
private def block117 : Memo := (.branch 6418333693 23 23 (.branch 6417809407 23 23 (.branch 6408105007 23 23 .nil .nil) (.branch 6418333183 23 23 .nil .nil)) (.branch 6909949951 4 4 (.branch 6442432511 2 2 .nil .nil) (.branch 7013531647 23 23 .nil .nil)))
private def block58 : Memo := (.branch 6391074847 23 3 block116 block117)
private def block118 : Memo := (.branch 8522758417 23 23 (.branch 8312046097 23 23 (.branch 7329279277 1 1 (.branch 7241459711 23 23 .nil .nil) .nil) (.branch 8321465311 1 1 .nil .nil)) (.branch 8588877823 23 23 (.branch 8522760703 23 18 .nil .nil) (.branch 8963489791 23 23 .nil .nil)))
private def block119 : Memo := (.branch 9662459903 8 8 (.branch 9479931007 23 6 (.branch 9340923103 23 9 .nil .nil) (.branch 9480882247 23 23 .nil .nil)) (.branch 9796632583 23 3 (.branch 9720307711 23 6 .nil .nil) (.branch 11022480823 23 9 .nil .nil)))
private def block59 : Memo := (.branch 9223262767 1 1 block118 block119)
private def block29 : Memo := (.branch 7239892991 23 23 block58 block59)
private def block14 : Memo := (.branch 4625470207 23 6 block28 block29)
private def block120 : Memo := (.branch 12882804607 16 12 (.branch 12851249407 23 3 (.branch 12838666591 23 12 (.branch 12834316927 23 23 .nil .nil) .nil) (.branch 12882796543 23 3 .nil .nil)) (.branch 14492547071 23 23 (.branch 14482931711 23 9 .nil .nil) (.branch 14641823743 23 23 .nil .nil)))
private def block121 : Memo := (.branch 19324919807 2 2 (.branch 18704244991 23 23 (.branch 17042530303 23 23 .nil .nil) (.branch 19306344487 23 23 .nil .nil)) (.branch 22026125311 16 16 (.branch 19327351807 23 12 .nil .nil) (.branch 22042902527 23 12 .nil .nil)))
private def block60 : Memo := (.branch 16624123903 23 23 block120 block121)
private def block122 : Memo := (.branch 25769752831 16 9 (.branch 25677455623 23 23 (.branch 25632420031 23 23 (.branch 24595350277 23 23 .nil .nil) .nil) (.branch 25769730047 2 2 .nil .nil)) (.branch 29283645151 23 23 (.branch 28882109887 16 16 .nil .nil) (.branch 33277345663 23 3 .nil .nil)))
private def block123 : Memo := (.branch 38883294847 16 16 (.branch 36736072831 1 1 (.branch 33285865471 23 23 .nil .nil) (.branch 37025742847 23 3 .nil .nil)) (.branch 47599542271 23 23 (.branch 39186755071 23 23 .nil .nil) (.branch 47635517911 23 23 .nil .nil)))
private def block61 : Memo := (.branch 33285860863 4 4 block122 block123)
private def block30 : Memo := (.branch 24595328287 23 6 block60 block61)
private def block124 : Memo := (.branch 68718952447 23 23 (.branch 56108253037 23 23 (.branch 51539607551 23 23 (.branch 51371835391 1 1 .nil .nil) .nil) (.branch 66496305367 23 23 .nil .nil)) (.branch 102693339103 23 9 (.branch 74051485567 23 23 .nil .nil) (.branch 103058112511 4 4 .nil .nil)))
private def block125 : Memo := (.branch 155524923391 23 23 (.branch 148101398527 1 1 (.branch 137437872127 23 3 .nil .nil) (.branch 154432049311 23 23 .nil .nil)) (.branch 206158430111 23 23 (.branch 206116487167 23 23 .nil .nil) (.branch 265985982463 4 4 .nil .nil)))
private def block62 : Memo := (.branch 137422045183 4 4 block124 block125)
private def block126 : Memo := (.branch 549686607871 23 23 (.branch 274842779647 23 6 (.branch 272729643007 23 3 (.branch 266287972351 23 23 .nil .nil) .nil) (.branch 313532612461 1 1 .nil .nil)) (.branch 821546712703 23 23 (.branch 617937895423 23 12 .nil .nil) (.branch 824633720831 23 23 .nil .nil)))
private def block127 : Memo := (.branch 2199006445567 23 12 (.branch 1236933804031 23 23 (.branch 1099503239167 23 23 .nil .nil) (.branch 1254122061823 23 23 .nil .nil)) (.branch 8796067856383 23 23 (.branch 2508253724671 23 23 .nil .nil) (.branch 9887006326783 23 23 .nil .nil)))
private def block63 : Memo := (.branch 1099376361463 4 4 block126 block127)
private def block31 : Memo := (.branch 266286399487 16 16 block62 block63)
private def block15 : Memo := (.branch 51342474751 16 9 block30 block31)
private def block7 : Memo := (.branch 12314476543 23 23 block14 block15)
private def block3 : Memo := (.branch 2313154243 23 23 block6 block7)
private def block1 : Memo := (.branch 92757887 23 23 block2 block3)
set_option maxRecDepth 6000 in
private theorem valid64 : valid block64=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid65 : valid block65=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid32 : valid block32=true := by
  apply valid_branch (by decide +kernel) valid64 valid65
set_option maxRecDepth 6000 in
private theorem valid66 : valid block66=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid67 : valid block67=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid33 : valid block33=true := by
  apply valid_branch (by decide +kernel) valid66 valid67
set_option maxRecDepth 6000 in
private theorem valid16 : valid block16=true := by
  apply valid_branch (by decide +kernel) valid32 valid33
set_option maxRecDepth 6000 in
private theorem valid68 : valid block68=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid69 : valid block69=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid34 : valid block34=true := by
  apply valid_branch (by decide +kernel) valid68 valid69
set_option maxRecDepth 6000 in
private theorem valid70 : valid block70=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid71 : valid block71=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid35 : valid block35=true := by
  apply valid_branch (by decide +kernel) valid70 valid71
set_option maxRecDepth 6000 in
private theorem valid17 : valid block17=true := by
  apply valid_branch (by decide +kernel) valid34 valid35
set_option maxRecDepth 6000 in
private theorem valid8 : valid block8=true := by
  apply valid_branch (by decide +kernel) valid16 valid17
set_option maxRecDepth 6000 in
private theorem valid72 : valid block72=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid73 : valid block73=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid36 : valid block36=true := by
  apply valid_branch (by decide +kernel) valid72 valid73
set_option maxRecDepth 6000 in
private theorem valid74 : valid block74=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid75 : valid block75=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid37 : valid block37=true := by
  apply valid_branch (by decide +kernel) valid74 valid75
set_option maxRecDepth 6000 in
private theorem valid18 : valid block18=true := by
  apply valid_branch (by decide +kernel) valid36 valid37
set_option maxRecDepth 6000 in
private theorem valid76 : valid block76=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid77 : valid block77=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid38 : valid block38=true := by
  apply valid_branch (by decide +kernel) valid76 valid77
set_option maxRecDepth 6000 in
private theorem valid78 : valid block78=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid79 : valid block79=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid39 : valid block39=true := by
  apply valid_branch (by decide +kernel) valid78 valid79
set_option maxRecDepth 6000 in
private theorem valid19 : valid block19=true := by
  apply valid_branch (by decide +kernel) valid38 valid39
set_option maxRecDepth 6000 in
private theorem valid9 : valid block9=true := by
  apply valid_branch (by decide +kernel) valid18 valid19
set_option maxRecDepth 6000 in
private theorem valid4 : valid block4=true := by
  apply valid_branch (by decide +kernel) valid8 valid9
set_option maxRecDepth 6000 in
private theorem valid80 : valid block80=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid81 : valid block81=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid40 : valid block40=true := by
  apply valid_branch (by decide +kernel) valid80 valid81
set_option maxRecDepth 6000 in
private theorem valid82 : valid block82=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid83 : valid block83=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid41 : valid block41=true := by
  apply valid_branch (by decide +kernel) valid82 valid83
set_option maxRecDepth 6000 in
private theorem valid20 : valid block20=true := by
  apply valid_branch (by decide +kernel) valid40 valid41
set_option maxRecDepth 6000 in
private theorem valid84 : valid block84=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid85 : valid block85=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid42 : valid block42=true := by
  apply valid_branch (by decide +kernel) valid84 valid85
set_option maxRecDepth 6000 in
private theorem valid86 : valid block86=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid87 : valid block87=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid43 : valid block43=true := by
  apply valid_branch (by decide +kernel) valid86 valid87
set_option maxRecDepth 6000 in
private theorem valid21 : valid block21=true := by
  apply valid_branch (by decide +kernel) valid42 valid43
set_option maxRecDepth 6000 in
private theorem valid10 : valid block10=true := by
  apply valid_branch (by decide +kernel) valid20 valid21
set_option maxRecDepth 6000 in
private theorem valid88 : valid block88=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid89 : valid block89=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid44 : valid block44=true := by
  apply valid_branch (by decide +kernel) valid88 valid89
set_option maxRecDepth 6000 in
private theorem valid90 : valid block90=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid91 : valid block91=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid45 : valid block45=true := by
  apply valid_branch (by decide +kernel) valid90 valid91
set_option maxRecDepth 6000 in
private theorem valid22 : valid block22=true := by
  apply valid_branch (by decide +kernel) valid44 valid45
set_option maxRecDepth 6000 in
private theorem valid92 : valid block92=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid93 : valid block93=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid46 : valid block46=true := by
  apply valid_branch (by decide +kernel) valid92 valid93
set_option maxRecDepth 6000 in
private theorem valid94 : valid block94=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid95 : valid block95=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid47 : valid block47=true := by
  apply valid_branch (by decide +kernel) valid94 valid95
set_option maxRecDepth 6000 in
private theorem valid23 : valid block23=true := by
  apply valid_branch (by decide +kernel) valid46 valid47
set_option maxRecDepth 6000 in
private theorem valid11 : valid block11=true := by
  apply valid_branch (by decide +kernel) valid22 valid23
set_option maxRecDepth 6000 in
private theorem valid5 : valid block5=true := by
  apply valid_branch (by decide +kernel) valid10 valid11
set_option maxRecDepth 6000 in
private theorem valid2 : valid block2=true := by
  apply valid_branch (by decide +kernel) valid4 valid5
set_option maxRecDepth 6000 in
private theorem valid96 : valid block96=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid97 : valid block97=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid48 : valid block48=true := by
  apply valid_branch (by decide +kernel) valid96 valid97
set_option maxRecDepth 6000 in
private theorem valid98 : valid block98=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid99 : valid block99=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid49 : valid block49=true := by
  apply valid_branch (by decide +kernel) valid98 valid99
set_option maxRecDepth 6000 in
private theorem valid24 : valid block24=true := by
  apply valid_branch (by decide +kernel) valid48 valid49
set_option maxRecDepth 6000 in
private theorem valid100 : valid block100=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid101 : valid block101=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid50 : valid block50=true := by
  apply valid_branch (by decide +kernel) valid100 valid101
set_option maxRecDepth 6000 in
private theorem valid102 : valid block102=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid103 : valid block103=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid51 : valid block51=true := by
  apply valid_branch (by decide +kernel) valid102 valid103
set_option maxRecDepth 6000 in
private theorem valid25 : valid block25=true := by
  apply valid_branch (by decide +kernel) valid50 valid51
set_option maxRecDepth 6000 in
private theorem valid12 : valid block12=true := by
  apply valid_branch (by decide +kernel) valid24 valid25
set_option maxRecDepth 6000 in
private theorem valid104 : valid block104=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid105 : valid block105=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid52 : valid block52=true := by
  apply valid_branch (by decide +kernel) valid104 valid105
set_option maxRecDepth 6000 in
private theorem valid106 : valid block106=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid107 : valid block107=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid53 : valid block53=true := by
  apply valid_branch (by decide +kernel) valid106 valid107
set_option maxRecDepth 6000 in
private theorem valid26 : valid block26=true := by
  apply valid_branch (by decide +kernel) valid52 valid53
set_option maxRecDepth 6000 in
private theorem valid108 : valid block108=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid109 : valid block109=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid54 : valid block54=true := by
  apply valid_branch (by decide +kernel) valid108 valid109
set_option maxRecDepth 6000 in
private theorem valid110 : valid block110=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid111 : valid block111=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid55 : valid block55=true := by
  apply valid_branch (by decide +kernel) valid110 valid111
set_option maxRecDepth 6000 in
private theorem valid27 : valid block27=true := by
  apply valid_branch (by decide +kernel) valid54 valid55
set_option maxRecDepth 6000 in
private theorem valid13 : valid block13=true := by
  apply valid_branch (by decide +kernel) valid26 valid27
set_option maxRecDepth 6000 in
private theorem valid6 : valid block6=true := by
  apply valid_branch (by decide +kernel) valid12 valid13
set_option maxRecDepth 6000 in
private theorem valid112 : valid block112=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid113 : valid block113=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid56 : valid block56=true := by
  apply valid_branch (by decide +kernel) valid112 valid113
set_option maxRecDepth 6000 in
private theorem valid114 : valid block114=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid115 : valid block115=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid57 : valid block57=true := by
  apply valid_branch (by decide +kernel) valid114 valid115
set_option maxRecDepth 6000 in
private theorem valid28 : valid block28=true := by
  apply valid_branch (by decide +kernel) valid56 valid57
set_option maxRecDepth 6000 in
private theorem valid116 : valid block116=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid117 : valid block117=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid58 : valid block58=true := by
  apply valid_branch (by decide +kernel) valid116 valid117
set_option maxRecDepth 6000 in
private theorem valid118 : valid block118=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid119 : valid block119=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid59 : valid block59=true := by
  apply valid_branch (by decide +kernel) valid118 valid119
set_option maxRecDepth 6000 in
private theorem valid29 : valid block29=true := by
  apply valid_branch (by decide +kernel) valid58 valid59
set_option maxRecDepth 6000 in
private theorem valid14 : valid block14=true := by
  apply valid_branch (by decide +kernel) valid28 valid29
set_option maxRecDepth 6000 in
private theorem valid120 : valid block120=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid121 : valid block121=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid60 : valid block60=true := by
  apply valid_branch (by decide +kernel) valid120 valid121
set_option maxRecDepth 6000 in
private theorem valid122 : valid block122=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid123 : valid block123=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid61 : valid block61=true := by
  apply valid_branch (by decide +kernel) valid122 valid123
set_option maxRecDepth 6000 in
private theorem valid30 : valid block30=true := by
  apply valid_branch (by decide +kernel) valid60 valid61
set_option maxRecDepth 6000 in
private theorem valid124 : valid block124=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid125 : valid block125=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid62 : valid block62=true := by
  apply valid_branch (by decide +kernel) valid124 valid125
set_option maxRecDepth 6000 in
private theorem valid126 : valid block126=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid127 : valid block127=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid63 : valid block63=true := by
  apply valid_branch (by decide +kernel) valid126 valid127
set_option maxRecDepth 6000 in
private theorem valid31 : valid block31=true := by
  apply valid_branch (by decide +kernel) valid62 valid63
set_option maxRecDepth 6000 in
private theorem valid15 : valid block15=true := by
  apply valid_branch (by decide +kernel) valid30 valid31
set_option maxRecDepth 6000 in
private theorem valid7 : valid block7=true := by
  apply valid_branch (by decide +kernel) valid14 valid15
set_option maxRecDepth 6000 in
private theorem valid3 : valid block3=true := by
  apply valid_branch (by decide +kernel) valid6 valid7
set_option maxRecDepth 6000 in
private theorem valid1 : valid block1=true := by
  apply valid_branch (by decide +kernel) valid2 valid3
def table : Memo := block1
theorem table_valid : valid table=true := valid1
end MultiplierTable

def multFloor (s : Node) (p : Nat) : Nat :=
  match MultiplierTable.find p MultiplierTable.table with
  | none => floorReference (!s.parts.isEmpty) p
  | some (u,v) => if s.parts.isEmpty then u else v

theorem multFloor_spec (s : Node) (p : Nat) :
    multFloor s p = floorReference (!s.parts.isEmpty) p := by
  unfold multFloor
  cases e : MultiplierTable.find p MultiplierTable.table with
  | none => rfl
  | some pair =>
    obtain ⟨u,v⟩ := pair
    obtain ⟨hu,hv⟩ := MultiplierTable.find_valid p _ MultiplierTable.table_valid e
    cases t : s.parts.isEmpty <;> simp [t,hu,hv]
def shifted (p t : Nat) := 1 + 2*(t*p-1)/(t+1)
def enabled (s : Node) : Bool := 23 ≤ s.first && s.openPrimes.all (fun p=>23 ≤ p)
def effect (s : Node) (p : Nat) : Nat := if enabled s then shifted p (multFloor s p) else p

private theorem factors_ok (remaining : Bool) : ∀ k : Fin 23, k.val=0 ∨ k.val∈factors remaining ∨
    ∃c : Fin 23, 3 ≤ c.val ∧ c.val.Prime ∧ c.val ∣ k.val ∧ (c.val ≠ 3 ∨ remaining=false) := by
  cases remaining <;> decide

private theorem default_lo (xs : List Nat) (pos : ∀x∈xs,1 ≤ x) : 1 ≤ xs.foldr min 23 := by
  induction xs with
  | nil => decide
  | cons x xs ih => exact le_min (pos _ (by simp)) (ih (fun y h=>pos _ (by simp [h])))
private theorem default_hi (xs : List Nat) : xs.foldr min 23  ≤  23 := by
  induction xs with
  | nil => decide
  | cons x xs ih => exact (min_le_right _ _).trans ih
private theorem item_hi (xs : List Nat) {k} (hk : k∈xs) : xs.foldr min 23  ≤  k := by
  induction xs with
  | nil => simp at hk
  | cons x xs ih =>
    rcases List.mem_cons.mp hk with rfl|h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih h)
theorem multi_pos (s : Node) (p : Nat) : 1 ≤ multFloor s p := by
  rw [multFloor_spec]
  apply default_lo
  intro x hx
  have h := (List.mem_filter.mp hx).1
  cases he : (!s.parts.isEmpty) <;> simp [factors,he] at h <;> omega

private theorem mult_max (s : Node) (p : Nat) : multFloor s p ≤ 23 := by
  rw [multFloor_spec]; exact default_hi _
private theorem first_le {s : Node} {p k : Nat} (mem : k∈factors (!s.parts.isEmpty))
    (h : parentReject (2*k*p-1)=false) : multFloor s p ≤ k := by
  rw [multFloor_spec]
  exact item_hi _ (List.mem_filter.mpr ⟨mem, by simp [h]⟩)

private theorem parent_possible {a s S p} (r : Realizes side a s S) (hp : p∈S) :
    parentReject p=false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rcases Bool.or_eq_true_iff.mp h with fixed|bad
  · have incl : (excluded true).toFinset ⊆ (excluded side).toFinset := by cases side <;> decide
    exact Finset.disjoint_left.mp r.fixed (incl (List.mem_toFinset.mpr (List.contains_iff_mem.mp fixed))) hp
  · exact excludesComposite_sound bad (r.state.future _ hp).1

theorem edge_mult {a s S r p} (st : Realizes side a s S) (en : enabled s=true)
    (hr : r∈S) (hp : p∈S) (dv : r∣p+1) : 2*multFloor s r*r  ≤  p+1 := by
  simp only [enabled,Bool.and_eq_true,List.isEmpty_iff,decide_eq_true_eq,List.all_eq_true] at en
  obtain ⟨lower,old⟩ := en
  obtain ⟨rpr,r5⟩ := st.state.future _ hr
  obtain ⟨ppr,p5⟩ := st.state.future _ hp
  have odd := Nat.odd_iff.mp (ppr.odd_of_ne_two (by omega))
  have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
  have co := (Nat.coprime_primes Nat.prime_two rpr).mpr (by omega)
  obtain ⟨k,form⟩ := co.mul_dvd_of_dvd_of_dvd even dv
  have kpos : 0  <  k := by by_contra! no; simp [Nat.eq_zero_of_le_zero no] at form
  have mult : multFloor s r  ≤  k := by
    by_cases kbig : 23  ≤  k
    · exact (mult_max s r).trans kbig
    rcases factors_ok (!s.parts.isEmpty) ⟨k,by omega⟩ with zer|good|⟨c,lc,prime,dc,ternary⟩
    · exact False.elim (kpos.ne' zer)
    · apply first_le good
      have e : 2*k*r-1=p := by rw [mul_right_comm,←form]; omega
      rw [e]
      exact parent_possible st hp
    · have dp : c.val∣p+1 := form ▸ dvd_trans dc (dvd_mul_left k (2*r))
      have small := c.isLt
      by_cases c3 : c.val=3
      · have none := ternary.resolve_left (fun h => h c3)
        have zero : s.parts=[] := by
          cases e : s.parts with
          | nil => rfl
          | cons x xs => simp [e] at none
        rw [c3] at dp
        have costpos := Nat.prime_three.factorization_pos_of_dvd (by omega : p+1≠0) dp
        have limit := (Finset.single_le_sum (f:=cost) (fun _ _=>Nat.zero_le _) hp).trans st.state.total.le
        simp [zero,cost] at limit
        omega
      · have live := (graph st.state).1 p hp _ prime (by omega) c3 dp
        rcases Finset.mem_union.mp live with ho|hs
        · have h := old c.val (List.mem_toFinset.mp ho); omega
        · have h := st.lower _ hs; omega
  rw [form,mul_right_comm 2 r k]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 mult)

theorem shifted_ge {p t : Nat} (hp : 2 ≤ p) (ht : 1 ≤ t) : p  ≤  shifted p t := by
  have h : (p-1)*(t+1)  ≤  2*(t*p-1) := by
    have zp : 0  <  t*p := Nat.mul_pos (by omega) (by omega)
    have e1 : p-1+1=p := by omega
    have e2 : t*p-1+1=t*p := by omega
    have h := Nat.mul_le_mul_left (p+1) ht
    nlinarith only [e1,e2,h]
  have hl := (Nat.le_div_iff_mul_le (by omega : 0 < t+1)).2 h
  unfold shifted
  omega

theorem effect_ge (s : Node) {p : Nat} (hp : 2 ≤ p) : p  ≤  effect s p := by
  unfold effect
  split
  · exact shifted_ge hp (multi_pos s _)
  · exact le_rfl

theorem shifted_cap {p t : Nat} (hp : 2 ≤ p) (ht : 1 ≤ t) :
    AW p * BW (2*t*p-1)  ≤  BW (shifted p t) := by
  let E := shifted p t
  have e2 : 2 ≤ E := hp.trans (shifted_ge hp ht)
  have tp : 2 ≤ t*p := (Nat.mul_le_mul_right p ht) |> fun h=> by simpa using hp.trans (by simpa using h)
  have hn : (E-1)*(t+1)  ≤  2*(t*p-1) := by
    simpa only [E,shifted,Nat.add_sub_cancel_left] using Nat.div_mul_le_self (2*(t*p-1)) (t+1)
  have hq : ((E:ℚ)-1)*(t+1)  ≤  2*((t:ℚ)*p-1) := by
    have h : (((E-1)*(t+1):ℕ):ℚ)  ≤  ((2*(t*p-1):ℕ):ℚ) := by exact_mod_cast hn
    push_cast [Nat.cast_sub (show 1  ≤  E by omega),Nat.cast_sub (show 1  ≤  t*p by omega)] at h
    exact h
  have pp : (0:ℚ) < p := by exact_mod_cast (show 0 < p by omega)
  have tq : (1:ℚ) < (t:ℚ)*p := by exact_mod_cast (show 1 < t*p by omega)
  have eq : (1:ℚ) < E := by exact_mod_cast (show 1 < E by omega)
  have height : 1 ≤ 2*t*p := by nlinarith
  change AW p * BW (2*t*p-1)  ≤  BW E
  unfold AW BW
  push_cast [Nat.cast_sub height]
  have rewrite : (1+1/(p:ℚ))*(((2*(t:ℚ)*p-1)+1)/((2*t*p-1)-1)) =
      1+((t:ℚ)+1)/((t:ℚ)*p-1) := by
    have nz : 2*(t:ℚ)*p-1-1≠0 := by linarith
    have h1 : 1+1/(p:ℚ)=((p:ℚ)+1)/p := by field_simp [ne_of_gt pp]
    have h2 : 1+((t:ℚ)+1)/((t:ℚ)*p-1) =
        (((t:ℚ)*p-1)+(t+1))/((t:ℚ)*p-1) := by
      conv_rhs => rw [add_div,div_self (sub_ne_zero.mpr (ne_of_gt tq))]
    rw [h1,h2,div_mul_div_comm]
    apply (div_eq_div_iff (mul_ne_zero (ne_of_gt pp) nz) (sub_ne_zero.mpr (ne_of_gt tq))).mpr
    ring
  rw [rewrite]
  have rhs : ((E:ℚ)+1)/((E:ℚ)-1)=1+2/((E:ℚ)-1) := by field_simp [sub_ne_zero.mpr (ne_of_gt eq)]; ring
  rw [rhs,add_le_add_iff_left]
  exact (div_le_div_iff₀ (by linarith) (by linarith)).mpr (by linarith)

end OMA.ElevenParentRapid

namespace ElevenMinimalRoots
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

def roots (T : Finset ℕ) := T.filter (fun p => ∀ c ∈ T, ¬ c ∣ p+1)
def sockets (O : Finset ℕ) (p : ℕ) := O.filter (fun c => c ∣ p+1)
def W (p : ℕ) : ℚ := 1+1/(p:ℚ)
def B (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)

/-- Use a child in T whenever possible. Every starting vertex then has all its
ordinary children in the already open set, independent of the first-prime cutoff. -/
theorem path_roots (T : Finset ℕ) (β : ℕ → ℚ)
    (hp : ∀ r ∈ T, r.Prime ∧ 5≤r)
    (uniq : ∀ r ∈ T, ∀ p ∈ T, ∀ q ∈ T, r∣p+1 → r∣q+1 → p=q)
    (solo : ∀ p ∈ T, W p ≤ β p)
    (step : ∀ r ∈ T, ∀ p ∈ T, r∣p+1 → W r * β p ≤ β r) :
    (∏ p ∈ T, W p) ≤ ∏ p ∈ roots T, β p := by
  classical
  let g : ℕ → ℕ := fun p =>
    if h : ∃ c ∈ T, c∣p+1 then h.choose else 1
  have one : 1 ∉ T := fun h => by have := (hp _ h).2; omega
  have ga (p : ℕ) (hg : g p ∈ T) : g p ∣ p+1 := by
    by_cases h : ∃ c ∈ T, c∣p+1
    · simpa [g,h] using h.choose_spec.2
    · exact (one (by simpa [g,h] using hg)).elim
  have hf : T.filter (fun q => g q ∉ T) = roots T := by
    ext p
    simp only [roots,Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    by_cases h : ∃ c ∈ T, c∣p+1
    · have hg : g p ∈ T := by simpa [g,h] using h.choose_spec.1
      obtain ⟨c,hc,hd⟩ := h
      exact ⟨fun h => (h hg).elim, fun h => (h c hc hd).elim⟩
    · have hg : g p ∉ T := by simpa [g,h] using one
      exact ⟨fun _ c hc hd => h ⟨c,hc,hd⟩,fun _ => hg⟩
  rw [← hf]
  apply path_bound g β T.card T rfl
  · intro p h; have := (hp _ h).2; omega
  · intro p h hg
    have le := two_mul_le (hp _ hg).1 (by have := (hp _ hg).2; omega)
      (hp _ h).1 (by have := (hp _ h).2; omega) (ga p hg)
    have := (hp _ hg).2
    omega
  · intro p hp' q hq hg he
    exact uniq _ hg p hp' q hq (ga p hg) (by rw [he]; exact ga q (he ▸ hg))
  · exact solo
  · intro p h hg; exact step _ hg _ h (ga p hg)

end ElevenMinimalRoots

namespace OMA.ElevenParentRapid
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound ElevenForest
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

private theorem apos (p : Nat) : 0 < AW p := by unfold AW; positivity
private theorem bpos {n : Nat} (h : 2 ≤ n) : 0 < BW n :=
  (apos n).trans_le (one_add_le_B h)
private theorem bone {n : Nat} (hn : 2 ≤ n) : 1  ≤  BW n :=
  (le_add_of_nonneg_right (by positivity : 0  ≤  1/(n:ℚ))).trans (one_add_le_B hn)

theorem path_effect {a s S} (r : Realizes side a s S) :
    (∏p∈S,AW p)  ≤  ∏p∈ElevenMinimalRoots.roots S,BW (effect s p) := by
  apply ElevenMinimalRoots.path_roots S (fun p=>BW (effect s p)) r.state.future
  · intro x hx p hp q hq vp vq
    obtain ⟨pr,ge⟩ := r.state.future _ hx
    exact (graph r.state).2.1 p hp q hq x pr (by omega) (by omega) vp vq
  · intro p hp
    have p5 := (r.state.future _ hp).2
    by_cases en : enabled s=true
    · have mp := multi_pos s p
      have step := shifted_cap (p:=p) (by omega) mp
      have h : 2  ≤  2*multFloor s p*p-1 := by rw [Nat.mul_assoc]; have h:=Nat.mul_le_mul_right p mp; omega
      change AW p  ≤  _
      rw [effect,if_pos en]
      exact (le_mul_of_one_le_right (apos _).le (bone h)).trans step
    · simpa [effect,en,ElevenMinimalRoots.W,AW,BW] using (one_add_le_B (p:=p) (by omega))
  · intro x hx p hp dvd
    obtain ⟨xp,x5⟩ := r.state.future _ hx
    obtain ⟨pp,p5⟩ := r.state.future _ hp
    have ordinary := two_mul_le xp (by omega) pp (by omega) dvd
    have height := effect_ge s (p:=p) (by omega)
    have small := B_anti (a:=p) (by omega : 2 ≤ p) height
    change AW x * BW (effect s p)  ≤  BW (effect s x)
    apply (mul_le_mul_of_nonneg_left small (apos _).le).trans
    by_cases en : enabled s=true
    · have m := edge_mult r en hx hp dvd
      have t := multi_pos s x
      have h : 2  ≤  2*multFloor s x*x-1 := by rw [Nat.mul_assoc]; have h:=Nat.mul_le_mul_right x t; omega
      have hB := B_anti h (show 2*multFloor s x*x-1 ≤ p by omega)
      rw [effect,if_pos en]
      exact (mul_le_mul_of_nonneg_left hB (apos _).le).trans (shifted_cap (by omega) t)
    · rw [effect,if_neg en]
      apply B_step (by omega) ordinary

theorem root_old {a s S} (st : Realizes side a s S) {p} (hp : p∈ElevenMinimalRoots.roots S) :
    used p ⊆ s.openPrimes.toFinset := by
  obtain ⟨mem,leaf⟩ := mem_filter.mp hp
  intro c hc
  obtain ⟨pr,c2,c3,dv⟩ := used_iff.mp hc
  exact (mem_union.mp ((graph st.state).1 p mem _ pr c2 c3 dv)).resolve_right fun hh => leaf _ hh dv

set_option maxHeartbeats 1000000 in
theorem owned_forest {a s S} (st : Realizes side a s S) (F : Nat→Nat) (smooth mers : ℚ)
    (hf : ∀r∈s.openPrimes.toFinset, 2 ≤ F r)
    (charge : ∀p∈ElevenMinimalRoots.roots S,(used p).Nonempty →
      ∃r∈used p,F r ≤ effect s p)
    (hsmooth : ∀R⊆S,(∀p∈R,3∣p+1 ∧ ∃k j:Nat,p+1=2^k*3^j)→(∏p∈R,BW (effect s p)) ≤ smooth)
    (hmers : ∀R⊆S,(∀p∈R,∃k:Nat,p+1=2^k)→(∏p∈R,BW (effect s p)) ≤ mers) :
    (∏p∈S,AW p)  ≤  (∏r∈s.openPrimes.toFinset,BW (F r))*(smooth*mers) := by
  classical
  let roots:=ElevenMinimalRoots.roots S
  let A:=roots.filter (fun p=>(used p).Nonempty)
  let E:=roots.filter (fun p=>¬(used p).Nonempty)
  let E3:=E.filter (fun p=>3∣p+1)
  let EM:=E.filter (fun p=>¬3∣p+1)
  let wt:=fun p=>BW (effect s p)
  have rootmem : ∀p∈roots,p∈S := fun p h=>(Finset.mem_filter.mp h).1
  have eb : ∀p∈E,used p=∅ := fun p h=>Finset.not_nonempty_iff_eq_empty.mp (Finset.mem_filter.mp h).2
  have esub : E⊆S := fun p h=>rootmem _ (Finset.mem_filter.mp h).1
  have e3sub : E3⊆S := fun p h=>esub (Finset.mem_filter.mp h).1
  have emsub : EM⊆S := fun p h=>esub (Finset.mem_filter.mp h).1
  have eform : ∀p∈E,p+1=2^(p+1).factorization 2*3^(cost p) := by
    intro p hp
    simpa [eb p hp] using candidate_shape ((graph st.state).2.2 p (esub hp))
  have bound3 := hsmooth E3 e3sub (by
    intro p hp
    exact ⟨(mem_filter.mp hp).2,_,_,eform p (mem_filter.mp hp).1⟩)
  have boundM := hmers EM emsub (by
    intro p hp
    obtain ⟨he,n⟩:=mem_filter.mp hp
    use (p+1).factorization 2
    have zero : cost p=0 := Nat.factorization_eq_zero_of_not_dvd n
    simpa [zero] using eform p he)
  have effnonneg {p} (h : p∈S) : 0  ≤  wt p := by
    have p5:=(st.state.future _ h).2
    apply (bpos _).le
    exact (show 2 ≤ p by omega).trans (effect_ge s (by omega))
  have effle {p} (h : p∈S) : wt p ≤ BW p := by
    have p5:=(st.state.future _ h).2
    exact B_anti (by omega : 2 ≤ p) (effect_ge s (by omega))
  have e_bound : (∏p∈E,wt p)  ≤  smooth*mers := by
    have decomp := (Finset.prod_filter_mul_prod_filter_not E (fun p=>3∣p+1) wt).symm
    change (∏p∈E,wt p)=(∏p∈E3,wt p)*(∏p∈EM,wt p) at decomp
    rw [decomp]
    have le3 := bound3
    have leM := boundM
    exact mul_le_mul le3 leM (Finset.prod_nonneg fun p hp=>effnonneg (emsub hp))
      ((Finset.prod_nonneg fun p hp=>effnonneg (e3sub hp)).trans le3)
  have assign : ∀p∈A,∃r∈used p,F r ≤ effect s p := fun p h=>
    charge p (mem_filter.mp h).1 (mem_filter.mp h).2
  let g:=fun p=>if h:p∈A then (assign p h).choose else 0
  have info (p) (hp : p∈A) : g p∈used p ∧ F (g p) ≤ effect s p := by
    simpa [g,hp] using (assign p hp).choose_spec
  have gold (p) (hp : p∈A) : g p∈s.openPrimes.toFinset :=
    root_old st (mem_filter.mp hp).1 (info p hp).1
  have inj : Set.InjOn g (A:Set Nat) := by
    intro p hp q hq same
    obtain ⟨pr,nt,nh,dv⟩ := used_iff.mp (info p hp).1
    have eq2 := (used_iff.mp (info q hq).1).2.2.2
    exact (graph st.state).2.1 p (rootmem _ (mem_filter.mp hp).1) q (rootmem _ (mem_filter.mp hq).1)
      _ pr nt nh dv (same ▸ eq2)
  have hA : (∏p∈A,wt p) ≤ ∏r∈s.openPrimes.toFinset,BW (F r) := by
    calc _  ≤  ∏p∈A,BW (F (g p)) := Finset.prod_le_prod (fun p hp=>effnonneg (rootmem _ (mem_filter.mp hp).1))
           (fun p hp=>B_anti (hf _ (gold p hp)) (info p hp).2)
         _ = ∏r∈A.image g,BW (F r) := (Finset.prod_image (f:=fun r=>BW (F r)) (s:=A) (g:=g) inj).symm
         _  ≤  _ := by
           apply Finset.prod_le_prod_of_subset_of_one_le
           · intro z hz
             obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
             exact gold p hp
           · intro z hz
             obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
             exact (bpos (hf _ (gold _ hp))).le
           · exact fun z hz _=>bone (hf _ hz)
  have first := path_effect st
  change (∏p∈S, AW p)  ≤  ∏p∈roots,wt p at first
  apply first.trans
  rw [←Finset.prod_filter_mul_prod_filter_not roots (fun p=>(used p).Nonempty) wt]
  exact mul_le_mul hA e_bound (Finset.prod_nonneg (fun p hp=>effnonneg (esub hp)))
    (Finset.prod_nonneg (fun p hp=>(bpos (hf _ hp)).le))

end OMA.ElevenParentRapid


/-! The charge is attached to the root prime. Distinct roots can have the same certified path bound. -/
namespace PP77RootHeight
open Finset ElevenForest OMA.ElevenParentRapid
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

private theorem one_le_weight {n : Nat} (h : 2≤n) : 1 ≤ ElevenForest.BW n := by
  unfold ElevenForest.BW
  have hn : (1:ℚ)<n := by exact_mod_cast (show 1<n by omega)
  exact (le_div_iff₀ (by linarith)).mpr (by linarith)

private theorem one_le_cap {F : Nat} (h : 2 ≤ F) (b : Nat) (xs : List Nat)
    (hs : ∀ n∈xs,2≤n) : 1 ≤ rootCap F b xs := by
  induction b generalizing xs with
  | zero => simp [rootCap]
  | succ k ih =>
    cases xs with
    | nil => exact one_le_pow₀ (one_le_weight h)
    | cons y ys =>
      exact one_le_mul_of_one_le_of_one_le (one_le_weight (hs y (by simp)))
        (ih ys (fun q hq=>hs q (by simp [hq])))

theorem indexed_cap (value price : Nat → Nat) {F : Nat} (hf : 2 ≤ F)
    (b : Nat) (keys : List Nat) (R : Finset Nat)
    (bounds : ∀ p∈keys, 2≤price p ∧ price p≤F ∧ price p≤value p)
    (ordered : keys.Pairwise (fun p q=>price p≤price q)) (card : R.card≤b)
    (cover : ∀ p∈R, p∈keys ∨ F≤value p) :
    (∏p∈R,ElevenForest.BW (value p)) ≤ rootCap F b (keys.map price) := by
  classical
  induction b generalizing keys R with
  | zero =>
    have empty : R=∅ := Finset.card_eq_zero.mp (by omega)
    simp [empty,rootCap]
  | succ b ih =>
    cases keys with
    | nil =>
      apply prod_le_pow_of_card (one_le_weight hf) _ card
      intro p hp
      have low : F≤value p := by simpa using cover p hp
      exact ⟨zero_le_one.trans (one_le_weight (hf.trans low)),B_anti hf low⟩
    | cons y ys =>
      obtain ⟨ord,tail⟩ := List.pairwise_cons.mp ordered
      have hy := bounds y (by simp)
      have inTail : ∀p∈ys,2≤price p ∧ price p≤F ∧ price p≤value p :=
        fun p hp => bounds p (List.mem_cons_of_mem _ hp)
      by_cases nonempty : R.Nonempty
      · obtain ⟨q,hq,pick⟩ : ∃q∈R,y∈R → q=y := by
          by_cases yes : y∈R
          · exact ⟨y,yes,fun _=>rfl⟩
          · obtain ⟨q,hq⟩:=nonempty; exact ⟨q,hq,fun h=>(yes h).elim⟩
        have low : price y≤value q := by
          rcases cover q hq with eq|far
          · rcases List.mem_cons.mp eq with eq|tail
            · exact eq ▸ hy.2.2
            · exact (ord q tail).trans (inTail q tail).2.2
          · exact hy.2.1.trans far
        have rest := ih ys (R.erase q) inTail tail (by rw [Finset.card_erase_of_mem hq]; omega)
          (by
            intro p hp
            obtain ⟨ne,hr⟩:=Finset.mem_erase.mp hp
            rcases cover p hr with found|far
            · rcases List.mem_cons.mp found with eq|mem
              · subst p; exact (ne (pick hr).symm).elim
              · exact Or.inl mem
            · exact Or.inr far)
        rw [←Finset.mul_prod_erase R (fun p=>ElevenForest.BW (value p)) hq]
        apply mul_le_mul (B_anti hy.1 low) rest _ (zero_le_one.trans (one_le_weight hy.1))
        apply Finset.prod_nonneg
        intro p hp
        rcases cover p (Finset.mem_of_mem_erase hp) with mem|far
        · exact zero_le_one.trans (one_le_weight ((bounds p mem).1.trans (bounds p mem).2.2))
        · exact zero_le_one.trans (one_le_weight (hf.trans far))
      · have empty := Finset.not_nonempty_iff_eq_empty.mp nonempty
        rw [empty,Finset.prod_empty]
        apply one_le_cap hf
        intro p hp
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
        exact (bounds q hq).1
end PP77RootHeight

namespace PP77RootHeight
open Finset ElevenForest OMA.ElevenParentRapid Core243Large
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

/- Finite Mersenne classification from the existing Core243Large census. -/
private theorem mCheck_all : (List.range 62).all mCheck = true := by decide
private theorem mExp_allowed {q k : Nat} (hq : q.Prime)
    (hk : q+1=2^k) (h62 : k<62) : k ∈ mExponents := by
  have hm := (List.all_eq_true.mp mCheck_all) k (List.mem_range.mpr h62)
  have heq : 2^k-1=q := by omega
  simp only [mCheck, Bool.or_eq_true, decide_eq_true_eq, or_assoc] at hm
  rcases hm with hlt | hmem | h
  · have hp := hq.two_le
    interval_cases k <;> norm_num at hk <;> omega
  · simpa using hmem
  · rw [heq] at h
    exact False.elim (Core243Event.divisorReject_sound h hq)
private theorem mValues_map :
    mExponents.map (fun k => 2^k-1) = mValues := by decide
private theorem mValues_nodup : mValues.Nodup := by decide
private theorem mValues_ge (p : Nat) (hp : p ∈ mValues) : 2 ≤ p := by
  simp only [mValues,List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with h|h|h|h|h|h|h|h|h <;> omega
private theorem mSmall {q k : Nat} (hq : q.Prime) (hk : q+1=2^k)
    (hsmall : q<2^62-1) : q ∈ mValues := by
  have hk62 : k<62 := by
    by_contra! hn
    have hp : 2^62 ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hn
    omega
  rw [← mValues_map]
  exact List.mem_map.mpr ⟨k,mExp_allowed hq hk hk62,by omega⟩

theorem shifted_mersennes (s : OMA.ElevenCensusReplay.Node) (L : Nat) (R : Finset Nat)
    (prime : ∀ p∈R,p.Prime) (shape : ∀ p∈R,∃ k : Nat,p+1=2^k) (least : ∀ p∈R,L≤p) :
    (∏p∈R,ElevenForest.BW (effect s p)) ≤
      (∏p∈mValues.toFinset.filter (fun p=>L≤p),ElevenForest.BW (effect s p)) * ((2^60 : ℚ)/(2^60-1)) := by
  classical
  let S := R.filter (fun p=>p<2^62-1)
  let Q := R.filter (fun p=>¬p<2^62-1)
  have ss : S⊆R := Finset.filter_subset _ _
  have qs : Q⊆R := Finset.filter_subset _ _
  have sub : S⊆mValues.toFinset.filter (fun p=>L≤p) := by
    intro p hp
    obtain ⟨k,eq⟩ := shape p (ss hp)
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (mSmall (prime p (ss hp)) eq
       (Finset.mem_filter.mp hp).2),least p (ss hp)⟩
  have small : (∏p∈S,ElevenForest.BW (effect s p)) ≤
      ∏p∈mValues.toFinset.filter (fun p=>L≤p), ElevenForest.BW (effect s p) := by
    apply Finset.prod_le_prod_of_subset_of_one_le sub
    · intro p hp
      have h:= (prime p (ss hp)).two_le
      exact zero_le_one.trans (one_le_weight (h.trans (effect_ge s h)))
    · intro p hp _
      have h:=mValues_ge _ (List.mem_toFinset.mp (Finset.mem_filter.mp hp).1)
      exact one_le_weight (h.trans (effect_ge s h))
  have far (p : Nat) (hp : p∈Q) : 2^62-2 < p := by
    have h := (Finset.mem_filter.mp hp).2
    omega
  have tail := Core243Large.dynamic_tail (x:=2^62-2) (R:=Q) (by decide)
    (fun p hp=>shape p (qs hp)) far
  have cv : (Core243Large.dyadicCeiling (2^62-2) : ℚ) /
      ((Core243Large.dyadicCeiling (2^62-2) : ℚ)-4) = (2^60 : ℚ)/(2^60-1) := by
    rw [show Core243Large.dyadicCeiling (2^62-2)=2^62 by decide +kernel]
    norm_num
  rw [cv] at tail
  have large : (∏p∈Q,ElevenForest.BW (effect s p)) ≤ ((2^60 : ℚ)/(2^60-1)) := by
    apply le_trans _ tail
    apply Finset.prod_le_prod
    · intro p hp
      have h := (prime p (qs hp)).two_le
      exact zero_le_one.trans (one_le_weight (h.trans (effect_ge s h)))
    · intro p hp
      have h := (prime p (qs hp)).two_le
      exact B_anti h (effect_ge s h)
  rw [←Finset.prod_filter_mul_prod_filter_not R (fun p=>p<2^62-1) (fun p=>ElevenForest.BW (effect s p))]
  apply mul_le_mul small large
  · apply Finset.prod_nonneg
    intro p hp
    have h := (prime p (qs hp)).two_le
    exact zero_le_one.trans (one_le_weight (h.trans (effect_ge s h)))
  · apply Finset.prod_nonneg
    intro p hp
    have h:=mValues_ge _ (List.mem_toFinset.mp (Finset.mem_filter.mp hp).1)
    exact zero_le_one.trans (one_le_weight (h.trans (effect_ge s h)))
end PP77RootHeight

namespace PP77RootHeight
open Finset ElevenForest OMA.ElevenPartitionBridge OMA.ElevenRemainingWeight OMA.ElevenCensusReplay
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
private theorem empty_support {p k j : ℕ} (h : p+1=2^k*3^j) : used p=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro c hc
  obtain ⟨pr,c2,c3,dv⟩ := used_iff.mp hc
  rw [h] at dv
  rcases pr.dvd_mul.mp dv with d|d
  · exact c2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow d))
  · exact c3 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_three).mp (pr.dvd_of_dvd_pow d))


def boundPrice (F : Nat) (E : Nat → Nat) (p : Nat) : Nat := min F (E p)
def sortedKeys (F : Nat) (E : Nat → Nat) (keys : List Nat) : List Nat :=
  keys.insertionSort (fun p q=>decide (boundPrice F E p ≤ boundPrice F E q))
def heights (F : Nat) (E : Nat → Nat) (keys : List Nat) : List Nat :=
  (sortedKeys F E keys).map (boundPrice F E)

theorem shifted_smooth {a z b : Nat} {O S R : Finset Nat} {es : List Entry} {C : Nat}
    (st : State a z b O S) (cat : Catalog O S es C) (C1 : 1≤C)
    (small : ∀p∈S,cost p≤5) (sub : R⊆S)
    (smooth : ∀p∈R, 3∣p+1 ∧ ∃ k j : Nat, p+1=2^k*3^j)
    (E : Nat → Nat) (major : ∀p,2≤p → p≤E p) :
    (∏p∈R,ElevenForest.BW (E p)) ≤ ∏j∈Icc 1 5,
      rootCap (smoothFloor C j) (count S j) (heights (smoothFloor C j) E (smoothList es j)) := by
  classical
  have maps (p : ℕ) (hp : p∈R) : cost p∈Icc 1 5 :=
    mem_Icc.mpr ⟨Nat.prime_three.factorization_pos_of_dvd (by omega) (smooth _ hp).1,small _ (sub hp)⟩
  rw [← Finset.prod_fiberwise_of_maps_to maps (fun p=>ElevenForest.BW (E p))]
  apply Finset.prod_le_prod
  · intro j hj
    apply Finset.prod_nonneg
    intro p hp
    have hp5 := (st.future _ (sub (mem_filter.mp hp).1)).2
    have h:=major p (by omega)
    exact zero_le_one.trans (one_le_weight (by omega))
  · intro j hj
    let F:=smoothFloor C j
    have hf : 2≤F := ((by omega : 2≤C+1).trans (le_max_left _ _))
    let ks:=smoothList es j
    let sorted:=sortedKeys F E ks
    change _ ≤ rootCap F (count S j) (sorted.map (boundPrice F E))
    apply indexed_cap E (boundPrice F E) hf
    · intro p hp
      have raw : p∈ks := by simpa [sorted,sortedKeys] using hp
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp raw
      have lo := (cat.bounds _ (List.mem_filter.mp he).1).1
      exact ⟨le_min hf (lo.trans (major _ lo)), min_le_left _ _,min_le_right _ _⟩
    · unfold sorted sortedKeys
      simpa only [decide_eq_true_eq] using List.pairwise_insertionSort
        (r:=fun p q : Nat=>decide (boundPrice F E p≤boundPrice F E q)) ks
    · apply Finset.card_le_card
      intro p hp
      obtain ⟨hr,eq⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨sub hr,eq⟩
    · intro p hp
      obtain ⟨hr,hj'⟩ := mem_filter.mp hp
      obtain ⟨_,k,t,shape⟩ := smooth _ hr
      have empty := empty_support shape
      by_cases hi : p≤C
      · left
        suffices mem : p∈ks by simpa [sorted,sortedKeys] using mem
        apply List.mem_map.mpr
        refine ⟨entry p,List.mem_filter.mpr ⟨cat.cover _ (sub hr) hi (by simp [empty]),?_⟩,rfl⟩
        simp [entry,empty,hj']
      · right
        have odd := Nat.odd_iff.mp ((st.future p (sub hr)).1.odd_of_ne_two (by have := (st.future p (sub hr)).2; omega))
        have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
        have twos := Nat.prime_two.factorization_pos_of_dvd (by omega : p+1≠0) even
        have two : 2≤2^(p+1).factorization 2 := Nat.pow_le_pow_right (n:=2) (by decide) twos
        have form := candidate_shape ((graph st).2.2 _ (sub hr))
        rw [empty,Finset.prod_empty,mul_one,hj'] at form
        have bound := Nat.mul_le_mul_right (3^j) two
        apply le_trans (b:=p) (max_le (by omega) (by omega))
        exact major _ ((st.future _ (sub hr)).1.two_le)

end PP77RootHeight

namespace PP77RootHeight
open Finset ElevenForest OMA.ElevenCensusReplay OMA.ElevenParentRapid OMA.ElevenReplayCap
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

def finiteTail (s : Node) (L : Nat) : Ratio :=
  let ps := Core243Large.mValues.filter (fun p=>L≤p)
  ps.foldl (fun v p=>includePath v (effect s p)) ⟨2^60,2^60-1⟩

def tail (s : Node) (L : Nat) : Ratio :=
  if L>2305843009213693951 then
    let v:=Core243Large.mtDynamic (L-1)
    ⟨v.n,v.d⟩
  else finiteTail s L

private theorem path_value (v : Ratio) {p : ℕ} (hp : 1≤p) :
    val (includePath v p)=val v * ElevenForest.BW p := by
  simp [OMA.ElevenReplayCap.val,includePath,ElevenForest.BW,Nat.cast_sub hp,div_mul_div_comm]

private theorem fold_value {α : Type} (xs : List α) (step : Ratio → α → Ratio) (f : α → ℚ)
    (h : ∀v,∀x∈xs,val (step v x)=val v*f x) (v : Ratio) :
    val (xs.foldl step v)=val v*(xs.map f).prod := by
  induction xs generalizing v with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih (fun v y hy => h v y (by simp [hy])),h v x (by simp)]
    simp [mul_assoc]

set_option maxHeartbeats 1000000 in
theorem tail_bound (s : Node) (L : Nat) (R : Finset Nat)
    (prime : ∀p∈R,p.Prime) (shape : ∀p∈R,∃ k : Nat,p+1=2^k)
    (least : ∀p∈R,L≤p) :
    (∏p∈R,ElevenForest.BW (effect s p)) ≤ val (tail s L) := by
  unfold tail
  split
  · rename_i h
    change _ ≤ (Core243Large.mtDynamic (L-1)).val
    apply le_trans _ (Core243Large.mersenne_dynamic (L-1) R prime shape (fun p hp=>by have := least p hp; omega))
    apply Finset.prod_le_prod
    · intro p hp; exact zero_le_one.trans (one_le_weight ((prime p hp).two_le.trans (effect_ge _ (prime p hp).two_le)))
    · intro p hp; exact B_anti (prime p hp).two_le (effect_ge _ (prime p hp).two_le)
  · unfold finiteTail
    let xs:=Core243Large.mValues.filter (fun p=>decide (L≤p))
    change _ ≤ OMA.ElevenReplayCap.val (xs.foldl (fun v p=>includePath v (effect s p)) ⟨2^60,2^60-1⟩)
    rw [fold_value xs _ (fun p=>ElevenForest.BW (effect s p)) (by
      intro v p hp
      have gt:=mValues_ge p (List.mem_filter.mp hp).1
      exact path_value _ ((show 1≤p by omega).trans (effect_ge s gt)))]
    have nd : xs.Nodup := mValues_nodup.filter _
    rw [← List.prod_toFinset _ nd]
    have members : xs.toFinset=Core243Large.mValues.toFinset.filter (fun p=>L≤p) := by
      ext p; simp [xs]
    rw [members,mul_comm]
    have c : OMA.ElevenReplayCap.val (⟨2^60,2^60-1⟩ : Ratio) = (2^60 : ℚ)/(2^60-1) := by norm_num [OMA.ElevenReplayCap.val]
    rw [c]
    exact shifted_mersennes s _ _ prime shape least

def heightCap (ps : List Nat) (s : Node) (C : Nat) (v : Ratio) (j : Nat) : Ratio :=
  let b:=s.parts.count j
  if b=0 then v else
    let F:=max (C+1) (2*3^j-1)
    let keys:=OMA.ElevenCensusReplay.smoothList ps s.openPrimes j
    let hs:=heights F (effect s) keys
    let us:=hs.take b
    (List.replicate (b-us.length) F).foldl includePath (us.foldl includePath v)

private theorem cap_take (f n : ℕ) (l : List ℕ) :
    ((l.take n).map ElevenForest.BW).prod * ElevenForest.BW f^(n-(l.take n).length)=rootCap f n l := by
  induction n generalizing l with
  | zero => simp [rootCap]
  | succ n ih =>
    cases l with
    | nil => simp [rootCap]
    | cons x l => simpa [rootCap,mul_assoc] using congrArg (ElevenForest.BW x * ·) (ih l)

theorem height_value (ps : List Nat) (s : Node) (C j : Nat) (v : Ratio)
    (bound : ∀p∈ps,2≤p) (c1 : 1≤C) :
    val (heightCap ps s C v j)=val v * rootCap (max (C+1) (2*3^j-1)) (s.parts.count j)
        (heights (max (C+1) (2*3^j-1)) (effect s) (OMA.ElevenCensusReplay.smoothList ps s.openPrimes j)) := by
  let b:=s.parts.count j
  let F:=max (C+1) (2*3^j-1)
  let ks:=OMA.ElevenCensusReplay.smoothList ps s.openPrimes j
  let hs:=heights F (effect s) ks
  have f2 : 2≤F := (by omega : 2≤C+1).trans (le_max_left _ _)
  by_cases zero : b=0
  · simp [heightCap,show s.parts.count j=0 from zero,rootCap]
  · have nonzero : s.parts.count j≠0 := zero
    simp only [heightCap,nonzero,if_false]
    change val ((List.replicate (b-(hs.take b).length) F).foldl includePath
         ((hs.take b).foldl includePath v)) = val v*rootCap F b hs
    rw [fold_value _ includePath ElevenForest.BW (by
      intro a p hp
      have eq := (List.mem_replicate.mp hp).2
      exact path_value a (eq ▸ (by omega : 1≤F)))]
    rw [fold_value _ includePath ElevenForest.BW (by
      intro a p hp
      have m : p∈hs := List.mem_of_mem_take hp
      obtain ⟨key,hk,rfl⟩:=List.mem_map.mp m
      have raw : key∈ks := by simpa [sortedKeys] using hk
      have lo := bound key (List.mem_filter.mp raw).1
      exact path_value a ((show 1≤2 by decide).trans (le_min f2 (lo.trans (effect_ge s lo)))))]
    rw [List.map_replicate,List.prod_replicate,mul_assoc,cap_take]

end PP77RootHeight


namespace PP77RootHeight
open OMA.ElevenCensusReplay OMA.ElevenReplayCap OMA.ElevenParentRapid
private def band (L : Nat) : Nat :=
  if L≤3 then 0 else
  if L≤7 then 1 else
  if L≤31 then 2 else
  if L≤127 then 3 else
  if L≤8191 then 4 else
  if L≤131071 then 5 else
  if L≤524287 then 6 else
  if L≤2147483647 then 7 else
  if L≤2305843009213693951 then 8 else
  9
private def sample (m : Nat) : Node :=
  ⟨[],if m=2 then [1] else [],1,0,if m=0 then 0 else 23⟩
private def mode (s : Node) := if enabled s then (if s.parts.isEmpty then 1 else 2) else 0

private theorem sample_effect (s : Node) (p : Nat) : effect (sample (mode s)) p = effect s p := by
  cases h : enabled s <;> cases k : s.parts.isEmpty <;>
    simp only [mode,effect,h,k,Bool.false_eq_true,if_false,if_true] <;> simp [sample,enabled,multFloor_spec,floorReference,k]

private def cachedEntry (m i : Nat) : Ratio :=
  if m=0 then
    if i=0 then ⟨421249166674228746791672110734681729275580381602196445017243910144,145743048200023974853141302989231456064276449917809119449560000000⟩ else
    if i=1 then ⟨105312291668557186697918027683670432318895095400549111254310977536,72871524100011987426570651494615728032138224958904559724780000000⟩ else
    if i=2 then ⟨13164036458569648337239753460458804039861886925068638906788872192,12145254016668664571095108582435954672023037493150759954130000000⟩ else
    if i=3 then ⟨411376139330301510538742295639337626245683966408394965837152256,404841800555622152369836952747865155734101249771691998471000000⟩ else
    if i=4 then ⟨3213876088517980551083924184682325205044405987565585670602752,3213030163139858352141563117046548855032549601362634908500000⟩ else
    if i=5 then ⟨392318858461667547739736838950479151006397215279002157056,392311375230751935548420405011788626988101294427672150000⟩ else
    if i=6 then ⟨2993155353253689176481146537402947624255349848014848,2993143932484565007617459411091696246189832108245000⟩ else
    if i=7 then ⟨5708990770823839524233143877797980545530986496,5708990765506927531189960081123082146366357500⟩ else
    if i=8 then ⟨2658455991569831745807614120560689152,2658455991569831741195928102133301250⟩ else
    ⟨1152921504606846976,1152921504606846975⟩
  else
  if m=1 then
    if i=0 then ⟨8363331652158050033157238457131779158207231461181259665387814912000,3887313530324227687983133908384629477586441919918299598320688680000⟩ else
    if i=1 then ⟨1393888608693008338859539742855296526367871910196876610897969152000,971828382581056921995783477096157369396610479979574899580172170000⟩ else
    if i=2 then ⟨174236076086626042357442467856912065795983988774609576362246144000,161971397096842820332630579516026228232768413329929149930028695000⟩ else
    if i=3 then ⟨5444877377707063823670077120528502056124499649206549261320192000,5399046569894760677754352650534207607758947110997638331000956500⟩ else
    if i=4 then ⟨22223989296763525810898273961340824718875508772271629638041600,22218298641542225011334784570099619785016243255134314119345500⟩ else
    if i=5 then ⟨2712889318452578834338168208171487392440858004427689164800,2712856976989282663166640362649526225276708578160477914450⟩ else
    if i=6 then ⟨10995688762103974231580226440872911696278247283097600,10995646811537253266510108027486619401172614322090450⟩ else
    if i=7 then ⟨20972611927230785811577275163408110992962355200,20972611917040037816211205386919771653587191575⟩ else
    if i=8 then ⟨5095373983842177512413619896205705216,5095373983842177505688244452665764525⟩ else
    ⟨1152921504606846976,1152921504606846975⟩
  else
  if i=0 then ⟨6155174627831386884669335397566018746567490391455189879662156185600,2854452447387838688479488151854260083156291094784233177289195600000⟩ else
  if i=1 then ⟨1025862437971897814111555899594336457761248398575864979943692697600,713613111846959672119872037963565020789072773696058294322298900000⟩ else
  if i=2 then ⟨128232804746487226763944487449292057220156049821983122492961587200,118935518641159945353312006327260836798178795616009715720383150000⟩ else
  if i=3 then ⟨4007275148327725836373265232790376788129876556936972577905049600,3964517288038664845110400210908694559939293187200323857346105000⟩ else
  if i=4 then ⟨20871224730873572064444089754116545771509773734046732176588800,20865880463361393921633685320572076631259437827370125564979500⟩ else
  if i=5 then ⟨2547756925155465339897960175063054903748751676519376486400,2547726552302978500809973787615638172314949673671566003050⟩ else
  if i=6 then ⟨10326385967888949712422271839524709507215588641996800,10326346570834985675357889225544798263280992188227050⟩ else
  if i=7 then ⟨19696018157747172760815185240792674078398873600,19696018148176731164589344795674113486305169675⟩ else
  if i=8 then ⟨4785220784825697141761952514245132288,4785220784825697135305592088446789225⟩ else
  ⟨1152921504606846976,1152921504606846975⟩
private theorem filter_band (L : Nat) :
    Core243Large.mValues.filter (fun p=>decide (L≤p)) = Core243Large.mValues.drop (band L) := by
  by_cases h0 : L≤3
  · have b : band L=0 := by simp [band,h0]
    rw [b]
    simp [Core243Large.mValues,h0,(show L≤7 by omega),(show L≤31 by omega),(show L≤127 by omega),(show L≤8191 by omega),(show L≤131071 by omega),(show L≤524287 by omega),(show L≤2147483647 by omega),(show L≤2305843009213693951 by omega)]
  by_cases h1 : L≤7
  · have b : band L=1 := by simp [band,h0,h1]
    rw [b]
    simp [Core243Large.mValues,(show ¬L≤3 by omega),h1,(show L≤31 by omega),(show L≤127 by omega),(show L≤8191 by omega),(show L≤131071 by omega),(show L≤524287 by omega),(show L≤2147483647 by omega),(show L≤2305843009213693951 by omega)]
  by_cases h2 : L≤31
  · have b : band L=2 := by simp [band,h0,h1,h2]
    rw [b]
    simp [Core243Large.mValues,(show ¬L≤3 by omega),(show ¬L≤7 by omega),h2,(show L≤127 by omega),(show L≤8191 by omega),(show L≤131071 by omega),(show L≤524287 by omega),(show L≤2147483647 by omega),(show L≤2305843009213693951 by omega)]
  by_cases h3 : L≤127
  · have b : band L=3 := by simp [band,h0,h1,h2,h3]
    rw [b]
    simp [Core243Large.mValues,(show ¬L≤3 by omega),(show ¬L≤7 by omega),(show ¬L≤31 by omega),h3,(show L≤8191 by omega),(show L≤131071 by omega),(show L≤524287 by omega),(show L≤2147483647 by omega),(show L≤2305843009213693951 by omega)]
  by_cases h4 : L≤8191
  · have b : band L=4 := by simp [band,h0,h1,h2,h3,h4]
    rw [b]
    simp [Core243Large.mValues,(show ¬L≤3 by omega),(show ¬L≤7 by omega),(show ¬L≤31 by omega),(show ¬L≤127 by omega),h4,(show L≤131071 by omega),(show L≤524287 by omega),(show L≤2147483647 by omega),(show L≤2305843009213693951 by omega)]
  by_cases h5 : L≤131071
  · have b : band L=5 := by simp [band,h0,h1,h2,h3,h4,h5]
    rw [b]
    simp [Core243Large.mValues,(show ¬L≤3 by omega),(show ¬L≤7 by omega),(show ¬L≤31 by omega),(show ¬L≤127 by omega),(show ¬L≤8191 by omega),h5,(show L≤524287 by omega),(show L≤2147483647 by omega),(show L≤2305843009213693951 by omega)]
  by_cases h6 : L≤524287
  · have b : band L=6 := by simp [band,h0,h1,h2,h3,h4,h5,h6]
    rw [b]
    simp [Core243Large.mValues,(show ¬L≤3 by omega),(show ¬L≤7 by omega),(show ¬L≤31 by omega),(show ¬L≤127 by omega),(show ¬L≤8191 by omega),(show ¬L≤131071 by omega),h6,(show L≤2147483647 by omega),(show L≤2305843009213693951 by omega)]
  by_cases h7 : L≤2147483647
  · have b : band L=7 := by simp [band,h0,h1,h2,h3,h4,h5,h6,h7]
    rw [b]
    simp [Core243Large.mValues,(show ¬L≤3 by omega),(show ¬L≤7 by omega),(show ¬L≤31 by omega),(show ¬L≤127 by omega),(show ¬L≤8191 by omega),(show ¬L≤131071 by omega),(show ¬L≤524287 by omega),h7,(show L≤2305843009213693951 by omega)]
  by_cases h8 : L≤2305843009213693951
  · have b : band L=8 := by simp [band,h0,h1,h2,h3,h4,h5,h6,h7,h8]
    rw [b]
    simp [Core243Large.mValues,(show ¬L≤3 by omega),(show ¬L≤7 by omega),(show ¬L≤31 by omega),(show ¬L≤127 by omega),(show ¬L≤8191 by omega),(show ¬L≤131071 by omega),(show ¬L≤524287 by omega),(show ¬L≤2147483647 by omega),h8]
  simp [band,Core243Large.mValues,h0,h1,h2,h3,h4,h5,h6,h7,h8]
private theorem band_lt (L : Nat) : band L<10 := by
  unfold band
  split_ifs <;> decide
private theorem mode_lt (s : Node) : mode s<3 := by
  unfold mode
  split_ifs <;> decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem entry_sound (m : Fin 3) (i : Fin 10) :
    (Core243Large.mValues.drop i.val).foldl
      (fun v p=>includePath v (effect (sample m.val) p)) ⟨2^60,2^60-1⟩ =
    cachedEntry m.val i.val := by
  fin_cases m <;> fin_cases i <;> rfl

def cachedFinite (s : Node) (L : Nat) : Ratio := cachedEntry (mode s) (band L)

theorem cachedFinite_eq (s : Node) (L : Nat) : cachedFinite s L=finiteTail s L := by
  unfold cachedFinite finiteTail
  rw [filter_band]
  have same : (fun v p=>includePath v (effect s p)) =
      (fun v p=>includePath v (effect (sample (mode s)) p)) := by
    funext v p; rw [sample_effect]
  rw [same]
  exact (entry_sound ⟨_,mode_lt s⟩ ⟨_,band_lt L⟩).symm

end PP77RootHeight

namespace PP77RootHeight
open OMA.ElevenCensusReplay

def fastTail (s : Node) (L : Nat) : Ratio :=
  if L>2305843009213693951 then tail s L else cachedFinite s L

theorem fastTail_eq (s : Node) (L : Nat) : fastTail s L=tail s L := by
  unfold fastTail
  split
  · rfl
  · rename_i h
    simpa only [tail,if_neg h] using cachedFinite_eq s L

end PP77RootHeight

namespace OMA.ElevenParentRapid
open ElevenCensusReplay

abbrev Prices := List (Nat×Nat)

def spent (s : Node) (p : Nat) := s.openPrimes.filter (fun r => (p+1)%r==0)

def lowerAt (xs : Prices) (r n : Nat) :=
  xs.map (fun (q,L)=>if r==q then (q,min L n) else (q,L))

def bestSlot (D : List Nat) (xs : Prices) : Option (Nat×Nat) :=
  xs.foldl (fun best x => if D.contains x.1 then
    match best with
    | none => some x
    | some y => if x.2 < y.2 then some x else best
    else best) none

def prices (s : Node) (ps : List Nat) (C : Nat) : Prices :=
  let rs:=ps.map (fun p=>(spent s p,effect s p))
  let base:=s.openPrimes.map (fun r=>(r,C+1))
  let unary:=rs.foldl (fun acc x=>match x.1 with
    | [r]=>lowerAt acc r x.2 | _=>acc) base
  rs.foldl (fun acc x=>match x.1 with
    | _::_::_ => match bestSlot x.1 acc with
                  | some (r,_)=>lowerAt acc r x.2
                  | none=>acc
    | _=>acc) unary

def coverage (s : Node) (ps : List Nat) (C : Nat) (P : Prices) : Bool :=
  P.map Prod.fst==s.openPrimes && P.all (fun (_,L)=>2 ≤ L && L ≤ C+1) &&
  ps.all (fun p=> (spent s p).isEmpty ||
    P.any (fun (r,L)=>(p+1)%r==0 && L ≤ effect s p))

def upper (s : Node) (ps : List Nat) (first C : Nat) (P : Prices) : Ratio :=
  let start:=P.foldl (fun v x=>includePath v x.2) (PP77RootHeight.fastTail s first)
  [1,2,3,4,5].foldl (PP77RootHeight.heightCap ps s C) start

def cut (s : Node) (x C : Nat) (xs : List Nat) : Bool :=
  let ps:=x::xs
  let P:=prices s ps C
  let v:=upper s ps x C P
  2^s.twos*v.numerator*(threshold+1) < s.denominator*v.denominator*(2*threshold) &&
    coverage s ps C P

def keep (s : Node) (hi C : Nat) : List Nat→List Nat
  | []=>[]
  | x::xs=>if hi < x || cut s x C xs then [] else x::keep s hi C xs

def run (side : Bool) (scale : Nat) : Nat→Node→Bool
  | 0,_=>false
  | k+1,s=>
    let N:=2^s.twos
    let hi:=ceiling s
    let C:=max hi (scale*hi)
    if 2*s.denominator ≤ N then true else
    if threshold*(2*s.denominator-N) ≤ N || 2^128 ≤ C+1 then false else
    (keep s hi C (ElevenCensusReplay.choices side s (floor s) C)).all (fun p=>run side scale k (after s p))

end OMA.ElevenParentRapid

namespace OMA.ElevenReplayCap
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenParentRapid
theorem rapid_upper_value {a s S x xs C} (r : ElevenReplaySound.Realizes side a s S)
    (cat : Cata s.openPrimes.toFinset S ((x::xs).map (tag s)) C)
    (P : Prices) (F : Nat→Nat) (hP : P.map Prod.fst=s.openPrimes)
    (hF : ∀w∈P,F w.1=w.2) (pos : ∀w∈P,2 ≤ w.2) :
    val (upper s (x::xs) x C P)=(∏r∈s.openPrimes.toFinset,BW (F r))*
      ((∏ j ∈ Icc 1 5,rootCap (ElevenRemainingWeight.smoothFloor C j) (ElevenPartitionBridge.count S j)
        (PP77RootHeight.heights (ElevenRemainingWeight.smoothFloor C j) (effect s) (ElevenRemainingWeight.smoothList ((x::xs).map (tag s)) j)))*val (PP77RootHeight.tail s x)) := by
  let vs:=x::xs
  let rs:=vs.map (tag s)
  have bounds (p : Nat) (hp : p∈vs) : 2 ≤ p ∧ p ≤ C := cat.bounds _ (List.mem_map_of_mem (f:=tag s) hp)
  have hh := bounds x (by simp [vs])
  let sm:=fun j=>rootCap (ElevenRemainingWeight.smoothFloor C j) (ElevenPartitionBridge.count S j)
    (PP77RootHeight.heights (ElevenRemainingWeight.smoothFloor C j) (effect s) (ElevenRemainingWeight.smoothList rs j))
  have jset : ([1,2,3,4,5]:List Nat).toFinset=Icc 1 5 := by decide
  have valJ (j : Nat) (hj : j∈([1,2,3,4,5]:List Nat)) (v : Ratio) :
      val (PP77RootHeight.heightCap vs s C v j)=val v*sm j := by
    have jmem : j∈Icc 1 5 := jset ▸ List.mem_toFinset.mpr hj
    rw [PP77RootHeight.height_value vs s C j v (fun p hp=>(bounds _ hp).1) (by omega)]
    simp only [sm,rs,rapid_smooth_tags,r.counts j (mem_Icc.mp jmem).1,ElevenRemainingWeight.smoothFloor]
  have jint:=List.prod_toFinset sm (l:=[1,2,3,4,5]) (by decide)
  rw [jset] at jint
  have ws : P.map (fun q=>BW q.2)=s.openPrimes.map (fun r=>BW (F r)) := by
    rw [←hP,List.map_map]
    apply List.map_congr_left
    intro q hq
    simp [hF q hq]
  have sint:=List.prod_toFinset (fun r=>BW (F r)) r.nodup
  unfold upper
  rw [PP77RootHeight.fastTail_eq]
  rw [rapid_fold_factor _ (PP77RootHeight.heightCap vs s C) sm (fun v j hj=>valJ j hj v),←jint]
  rw [rapid_fold_factor _ _ (fun w : Nat×Nat => BW w.2) (fun v w hw=>rapid_inc_val v (by have h:=pos w hw; omega)),
    ws,←sint]
  change _ = (∏r∈s.openPrimes.toFinset,BW (F r))*((∏j∈Icc 1 5,sm j)*_)
  ring
end OMA.ElevenReplayCap

namespace OMA.ElevenParentRapid
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplayCap ElevenReplaySound

private theorem lift_prices (xs : List (Nat×Nat)) (nd : (xs.map Prod.fst).Nodup) :
    ∃F : Nat→Nat, ∀x ∈ xs,F x.1=x.2 := by
  induction xs with
  | nil => exact ⟨fun _=>0,by simp⟩
  | cons x xs ih =>
    have hh := List.nodup_cons.mp nd
    obtain ⟨F,H⟩ := ih hh.2
    refine ⟨fun r => if r=x.1 then x.2 else F r,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · simp
    · have ne : y.1≠x.1 := fun h=> hh.1 (List.mem_map.mpr ⟨y,hy,h⟩)
      simpa [ne] using H y hy

theorem coverage_bound {a s S x xs C} (r : Realizes side a s S)
    (cat : Cata s.openPrimes.toFinset S ((x::xs).map (tag s)) C)
    (within : ∃p∈S,p ≤ C) (P : Prices) (guard : coverage s (x::xs) C P=true) :
    (∏p∈S,AW p)  ≤  ElevenReplayCap.val (upper s (x::xs) x C P) := by
  classical
  simp only [coverage,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at guard
  obtain ⟨⟨rep,good⟩,cover⟩:=guard
  obtain ⟨F,desc⟩:=lift_prices P (rep ▸ r.nodup)
  have pos (w) (hw : w∈P) : 2 ≤ w.2 ∧ w.2 ≤ C+1 := by simpa using good w hw
  have get {t} (ht : t∈s.openPrimes.toFinset) : ∃w∈P,w.1=t :=
    List.mem_map.mp (rep ▸ List.mem_toFinset.mp ht)
  have lower (t) (ht : t∈s.openPrimes.toFinset) : 2 ≤ F t := by
    obtain ⟨w,hw,rfl⟩:=get ht
    rw [desc _ hw]; exact (pos _ hw).1
  have ch {p} (hp : p∈ElevenMinimalRoots.roots S) (hn : (used p).Nonempty) :
      ∃t∈used p,F t ≤ effect s p := by
    have mem := (mem_filter.mp hp).1
    have old := root_old r hp
    obtain ⟨t,ht⟩:=hn
    have ot := old ht
    obtain ⟨w,hw,wt⟩:=get ot
    by_cases hi : p ≤ C
    · have v:=cat.cover _ mem hi old
      obtain ⟨q,hq,eq⟩:=List.mem_map.mp v
      have equ : q=p := congrArg ElevenRemainingWeight.Entry.p eq
      subst q
      have ok := cover p hq
      have spentt : t∈spent s p := List.mem_filter.mpr ⟨List.mem_toFinset.mp ot,
        beq_iff_eq.mpr (Nat.mod_eq_zero_of_dvd (used_iff.mp ht).2.2.2)⟩
      have ne : ¬(spent s p).isEmpty=true := by
        intro hh
        rw [List.isEmpty_iff.mp hh] at spentt
        simp at spentt
      have alt := (Bool.or_eq_true_iff.mp ok).resolve_left ne
      obtain ⟨u,hu,check⟩:=List.any_eq_true.mp alt
      have ck : (p+1)%u.1=0 ∧ u.2 ≤ effect s p := by simpa using check
      have ho : u.1∈s.openPrimes.toFinset := List.mem_toFinset.mpr (rep ▸ List.mem_map.mpr ⟨u,hu,rfl⟩)
      obtain ⟨prime,gt⟩:=r.state.old _ ho
      exact ⟨u.1,used_iff.mpr ⟨prime,by omega,by omega,Nat.dvd_of_mod_eq_zero ck.1⟩,
        (desc _ hu).trans_le ck.2⟩
    · have eq := desc _ hw
      have large:= (r.state.future _ mem).2
      have ef:=effect_ge s (p:=p) (by omega)
      exact ⟨t,ht,by rw [←wt,desc _ hw]; have h:=(pos _ hw).2; omega⟩
  have hh:=cat.bounds (tag s x) (List.mem_map.mpr ⟨x,by simp,rfl⟩)
  have lo := ElevenRemainingWeight.first_lower r.state cat within
  rw [rapid_upper_value r cat P F rep desc (fun _ h=>(pos _ h).1)]
  apply owned_forest r F _ _ lower (fun _ hp use=>ch hp use)
  · intro R sub sm
    exact PP77RootHeight.shifted_smooth r.state cat (by omega)
      (bounded_cost (r.state.total.le.trans r.small)) sub sm (effect s) (fun _ hp=>effect_ge s hp)
  · intro R sub h
    apply PP77RootHeight.tail_bound s x R (fun p hp=>(r.state.future _ (sub hp)).1) h
    intro p hp
    exact lo p (sub hp)

end OMA.ElevenParentRapid

/-! The guided prefix and chunk proofs are adapted from the registered
37/23/31 two-and-two certificate. The candidate catalogue may retain
composites, and any rejected candidate must pass a sound compositeness check.
The original cut uses the unshifted weight when the parent estimate is
disabled, including states with an open 19. -/


namespace OMA.ElevenParentRapid.GuidedFull
open Finset ElevenCensusReplay ElevenReplayCap ElevenReplaySound

private theorem choice_bounds {present s lo hi p} (h : p∈choices present s lo hi) :
    lo ≤ p ∧ p ≤ hi := by
  have raw := (List.mem_filter.mp ((List.mem_insertionSort _).mp h)).1
  have limits : lo-1<p ∧ p≤hi := of_decide_eq_true (List.mem_filter.mp raw).2
  omega

/-- Zero requests the reference test, one keeps the candidate, and a larger
value proposes a proper divisor. Keeping an extra number merely adds a case. -/
def hintedReject (hint : Nat → Nat) (p : Nat) : Bool :=
  match hint p with
  | 0 => excludesComposite p
  | 1 => false
  | d+2 => Core243Event.divisorReject p (d+2)

theorem hintedReject_sound (hint : Nat → Nat) {p : Nat} (hp : p.Prime) :
    hintedReject hint p = false := by
  unfold hintedReject
  split
  · exact Bool.eq_false_iff.mpr (fun h => excludesComposite_sound h hp)
  · rfl
  · exact Bool.eq_false_iff.mpr (fun h => Core243Event.divisorReject_sound h hp)

/-- A certificate can replace this lookup with numeric hints. The proof of
catalogue completeness holds for every possible lookup function. -/
def hints (_p : Nat) : Nat := 0

def choicesWith (hint : Nat → Nat) (side : Bool) (s : Node) (lo hi : Nat) : List Nat :=
  let ps := Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes
  (ps.filter (fun p => !(excluded side).contains p && validShape s.parts p &&
    !hintedReject hint p)).insertionSort (· ≤ ·)

private theorem transfer_mem (hint : Nat → Nat) {side a s S p lo hi}
    (r : Realizes side a s S) (hp : p ∈ S) (old : p ∈ choices side s lo hi) :
    p ∈ choicesWith hint side s lo hi := by
  simp only [choices, List.mem_insertionSort, List.mem_filter, Bool.and_eq_true] at old
  simp only [choicesWith, List.mem_insertionSort, List.mem_filter, Bool.and_eq_true]
  exact ⟨old.1, old.2.1, by simp [hintedReject_sound hint (r.state.future _ hp).1]⟩

private theorem transfer_catalog (hint : Nat → Nat) {side a s S lo hi}
    (r : Realizes side a s S) (lo2 : 2 ≤ lo)
    (old : Cata s.openPrimes.toFinset S ((choices side s lo hi).map (tag s)) hi) :
    Cata s.openPrimes.toFinset S ((choicesWith hint side s lo hi).map (tag s)) hi := by
  constructor
  · apply List.pairwise_map.mpr
    apply List.pairwise_insertionSort
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    simp only [choicesWith,List.mem_insertionSort,List.mem_filter] at hp
    have range := of_decide_eq_true (List.mem_filter.mp hp.1).2
    change 2 ≤ p ∧ p ≤ hi
    omega
  · intro p hp small used
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp (old.cover p hp small used)
    have same : q=p := congrArg ElevenRemainingWeight.Entry.p eq
    subst q
    exact List.mem_map.mpr ⟨p,transfer_mem hint r hp hq,eq⟩

inductive Plan where
  | node (scale : Nat) (rich : Bool) (codes : List Nat) (kids : List Plan)

def decode (C : Nat) (suff : List Nat) (x : Nat) : Nat :=
  if x==0 then C+1 else
  let v:=x-1
  let p:=suff[v/6]?.getD 0
  let t:=[1,2,4,8,16,23][v%6]?.getD 1
  shifted p t
def getPrices (s : Node) (xs : List Nat) (C : Nat) (codes : List Nat) : Prices :=
  if codes.isEmpty then prices s xs C else s.openPrimes.zip (codes.map (decode C xs))

def valid (s : Node) (xs : List Nat) (C : Nat) (P : Prices) (rich : Bool) : Bool :=
  P.map Prod.fst==s.openPrimes && P.all (fun (_,L)=>2 ≤ L && L ≤ C+1) &&
  xs.all (fun p=>(spent s p).isEmpty ||
    P.any (fun (r,L)=>(p+1)%r==0 && (L ≤ p || (rich && L ≤ effect s p))))

def failure (s : Node) (scan : Nat) (rich : Bool) (codes : List Nat) (x : Nat) (xs : List Nat) : Bool :=
  let ps:=x::xs
  let P:=getPrices s ps scan codes
  let v:=upper s ps x scan P
  2^s.twos*v.numerator*(threshold+1) < s.denominator*v.denominator*(2*threshold) &&
    valid s ps scan P rich

def run (side : Bool) : Nat→Node→Plan→Bool
  | 0,_,_=>false
  | k+1,s,.node scale rich codes kids=>
    let N:=2^s.twos
    let hi:=ceiling s
    let scan:=max hi (scale*hi)
    if 2*s.denominator ≤ N then true else
    if threshold*(2*s.denominator-N) ≤ N || 2^128 ≤ scan+1 then false else
    let ps:=choicesWith hints side s (floor s) scan
    let n:=kids.length
    let suff:=ps.drop n
    (match suff with | []=>true | q::qs=>hi < q || failure s scan rich codes q qs) &&
      n ≤ ps.length && (kids.zip ps).all (fun (t,p)=>run side k (after s p) t)
end OMA.ElevenParentRapid.GuidedFull
namespace OMA.ElevenParentRapid.GuidedFull
open Finset ElevenCensusReplay ElevenPartitionBridge ElevenReplaySound ElevenReplayCap

private theorem checked {s ps C P rich} (pos : ∀p∈ps,2  ≤  p) (h : valid s ps C P rich=true) :
    coverage s ps C P=true := by
  simp only [valid,Bool.and_eq_true,List.all_eq_true] at h
  simp only [coverage,Bool.and_eq_true,List.all_eq_true]
  refine ⟨h.1,?_⟩
  intro p hp
  rcases Bool.or_eq_true_iff.mp (h.2 _ hp) with e|a
  · exact Bool.or_eq_true_iff.mpr (.inl e)
  · apply Bool.or_eq_true_iff.mpr ∘ Or.inr
    obtain ⟨x,hx,hc⟩:=List.any_eq_true.mp a
    obtain ⟨d,room⟩:=Bool.and_eq_true_iff.mp hc
    apply List.any_eq_true.mpr
    refine ⟨x,hx,Bool.and_eq_true_iff.mpr ⟨d,?_⟩⟩
    rcases Bool.or_eq_true_iff.mp room with small|eff
    · exact decide_eq_true ((of_decide_eq_true small).trans (effect_ge s (pos _ hp)))
    · exact (Bool.and_eq_true_iff.mp eff).2

private theorem no_failure {side : Bool} {a s S x xs scan rich codes} (r : Realizes side a s S)
    (ha : 262   ≤   a) (cat : Cata s.openPrimes.toFinset S ((x::xs).map (tag s)) scan)
    (within : ∃p∈S,p   ≤   scan) : failure s scan rich codes x xs=false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have yesParts:=Bool.and_eq_true_iff.mp yes
  let P:=getPrices s (x::xs) scan codes
  let v:=upper s (x::xs) x scan P
  let W:=(∏p∈S,ElevenForest.AW p)
  have h:=coverage_bound r cat within P (checked (fun p hp=>(cat.bounds _ (List.mem_map_of_mem (f:=tag s) hp)).1) yesParts.2)
  change W    ≤    (v.numerator:ℚ)/v.denominator at h
  have hQ : (v.denominator:ℚ)*W    ≤    v.numerator := by
    by_cases zero : v.denominator=0
    · simp [zero]
    · exact (mul_comm _ _).trans_le ((le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero zero)).mp h)
  have low := (div_le_iff₀ (by positivity : 0 < (threshold:ℚ)+1)).mp (weight_bounds r ha).1
  let N : ℚ := ((2^s.twos:ℕ):ℚ)
  change 2*(s.denominator:ℚ)*threshold    ≤    N*W*((threshold:ℚ)+1) at low
  have rat : (s.denominator:ℚ)*v.denominator*(2*threshold)    ≤    N*v.numerator*((threshold:ℚ)+1) := calc
    _ = (v.denominator:ℚ)*(2*s.denominator*threshold) := by ring
    _    ≤    (v.denominator:ℚ)*(N*W*((threshold:ℚ)+1)) :=
      mul_le_mul_of_nonneg_left low (Nat.cast_nonneg _)
    _ = (N*((threshold:ℚ)+1))*((v.denominator:ℚ)*W) := by ring
    _    ≤    (N*((threshold:ℚ)+1))*v.numerator :=
      mul_le_mul_of_nonneg_left hQ (by dsimp [N]; positivity)
    _ = _ := by ring
  have natural : s.denominator*v.denominator*(2*threshold)   ≤   2^s.twos*v.numerator*(threshold+1) := by
    dsimp only [N] at rat
    exact_mod_cast rat
  exact (not_lt_of_ge natural) (of_decide_eq_true yesParts.1)

private theorem take_covers {side : Bool} {a s S hi C p rich codes} (r : Realizes side a s S)
    (ha : 262  ≤  a) (hp : p∈S) (least : ∀q∈S,p ≤ q) (hhi : p ≤ hi) (wide : hi ≤ C)
    (n : Nat) (xs : List Nat) (mem : p∈xs)
    (cat : Cata s.openPrimes.toFinset S (xs.map (tag s)) C)
    (ok : (match xs.drop n with | []=>true | x::rest=>hi < x || failure s C rich codes x rest)=true) :
    p∈xs.take n := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at mem
    | cons x xs =>
      have ord := (List.pairwise_cons.mp cat.order).1
      have xp : x ≤ p := by
        rcases List.mem_cons.mp mem with eq|tl
        · exact eq.ge
        · exact ord _ (List.mem_map_of_mem tl)
      have no := no_failure (rich:=rich) (codes:=codes) r ha cat ⟨p,hp,hhi.trans wide⟩
      simp only [List.drop_zero,no,Bool.or_false,decide_eq_true_eq] at ok
      omega
  | succ n ih =>
    cases xs with
    | nil => simp at mem
    | cons x xs =>
      by_cases eq : p=x
      · exact List.mem_cons.mpr (.inl eq)
      have tail := (List.mem_cons.mp mem).resolve_left eq
      have ord:=List.pairwise_cons.mp cat.order
      have subcat : Cata s.openPrimes.toFinset S (xs.map (tag s)) C := by
        refine ⟨ord.2,fun e he=>cat.bounds e (List.mem_cons_of_mem _ he),?_⟩
        intro q hq upper old
        apply (List.mem_cons.mp (cat.cover q hq upper old)).resolve_left
        intro eqtag
        have qx : q=x := congrArg ElevenRemainingWeight.Entry.p eqtag
        have xp : x ≤ p := ord.1 _ (List.mem_map_of_mem tail)
        have := least q hq
        omega
      exact List.mem_cons_of_mem _ (ih xs tail subcat ok)

private theorem zip_cover {α : Type} (xs : List α) (ps : List Nat) {p} (h : p∈ps.take xs.length) :
    ∃x∈xs.zip ps,x.2=p := by
  induction xs generalizing ps with
  | nil => simp at h
  | cons x xs ih =>
    cases ps with
    | nil => simp at h
    | cons q qs =>
      rcases List.mem_cons.mp h with eq|h
      · exact ⟨(x,q),List.mem_cons_self,eq.symm⟩
      · obtain ⟨z,hz,e⟩:=ih qs h
        exact ⟨z,List.mem_cons_of_mem _ hz,e⟩

theorem run_sound {side : Bool} {a} (ha : 262 ≤ a) (fuel : Nat) (s : Node) (t : Plan) (S : Finset Nat)
    (real : Realizes side a s S) : run side fuel s t≠true := by
  induction fuel generalizing s S t with
  | zero => rintro e; cases e
  | succ k ih =>
    obtain ⟨scale,rich,codes,kids⟩:=t
    intro h
    have below:=below_two real ha
    simp only [run,not_le_of_gt below,if_false] at h
    let hi:=ceiling s
    let C:=max hi (scale*hi)
    have wide : hi ≤ C := le_max_left _ _
    let ps:=choicesWith hints side s (floor s) C
    change (if decide (threshold*(2*s.denominator-2^s.twos)  ≤  2^s.twos) || decide (2^128  ≤  C+1)
      then false else
        (((match ps.drop kids.length with | []=>true | q::qs=>hi < q || failure s C rich codes q qs) &&
        kids.length ≤ ps.length) && (kids.zip ps).all (fun (t,p)=>run side k (after s p) t)))=true at h
    split at h
    · cases h
    rename_i good
    simp only [Bool.or_eq_true,decide_eq_true_eq,not_or] at good
    have gap:=Nat.lt_of_not_ge good.1
    have limit:=Nat.lt_of_not_ge good.2
    obtain ⟨p,hchoice,hp,least,short⟩:=next_live real ha below gap (show hi+1 < 2^128 by omega)
    obtain ⟨low,top⟩:=choice_bounds hchoice
    have raw:=mem_candidates real.state hp least s.openPrimes real.nodup rfl low (top.trans wide) limit.le
    have mem:=choice_mem real hp raw short
    have cat:=choices_catalog (present:=side) real.state real.nodup (real.first_two.trans (le_max_left _ _))
      (fun q hq=>low.trans (least q hq)) limit (fun q hq rw lim=>choice_mem real hq rw lim)
    obtain ⟨pair,next⟩:=Bool.and_eq_true_iff.mp h
    have cover:=(Bool.and_eq_true_iff.mp pair).1
    have member := take_covers real ha hp least top wide kids.length ps (transfer_mem hints real hp mem)
      (transfer_catalog hints real (real.first_two.trans (le_max_left _ _)) cat) cover
    obtain ⟨⟨t,q⟩,mq,e⟩:=zip_cover kids ps member
    change q=p at e
    subst q
    exact ih _ t (S.erase p) (after_realizes real hp least short) (List.all_eq_true.mp next _ mq)

end OMA.ElevenParentRapid.GuidedFull

namespace OMA.ElevenGuidedFullChunks
open ElevenCensusReplay ElevenParentRapid ElevenParentRapid.GuidedFull

abbrev Point := Nat × Node

inductive Tree where
  | ref (index : Nat)
  | step (scale : Nat) (rich : Bool) (codes : List Nat) (kids : List Tree)

def decodeCodes : Nat → Nat → List Nat × Nat
  | 0,b => ([],b)
  | k+1,b =>
    let digit := b%16
    let (x,t) := if b%2==0 then (0,b/2) else if digit==15 then ((b/16)%256,b/4096)
      else (([1,7,6,13,12,18,19][digit/2]?).getD 0,b/16)
    let (xs,tail) := decodeCodes k t
    (x::xs,tail)

def decodeNodes : Nat → Nat → List Tree → List Tree
  | 0,_,stack => stack
  | k+1,b,stack =>
    let n:=b%32
    if n==31 then decodeNodes k (b/8192) (.ref ((b/32)%256)::stack) else
    let mode:=(b/32)%16
    let scale:=([0,1,2,4,8,16,32,64][mode%8]?).getD 0
    let (codes,t):=decodeCodes ((b/512)%16) (b/8192)
    decodeNodes k t (.step scale (8 ≤ mode) codes (stack.take n)::stack.drop n)

def unpack (n b : Nat) : Tree := (decodeNodes n b []).headD (.ref 0)

def same (p q : Point) : Bool :=
  p.1==q.1 && p.2.first==q.2.first && p.2.twos==q.2.twos &&
  p.2.denominator==q.2.denominator && p.2.parts==q.2.parts && p.2.openPrimes==q.2.openPrimes

private theorem same_sound {p q : Point} (eq : same p q=true) : p=q := by
  rcases p with ⟨k,⟨O,ps,D,z,f⟩⟩
  rcases q with ⟨k',⟨O',ps',D',z',f'⟩⟩
  simp only [same,Bool.and_eq_true,beq_iff_eq] at eq
  obtain ⟨⟨⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩,rfl⟩,rfl⟩ := eq
  rfl

def refMatch (refs : List Point) (i : Nat) (p : Point) : Bool :=
  match refs[i]? with | some q=>same p q | none=>false

def fill (witness : Nat → Plan) : Nat → Tree → Plan
  | 0,.ref i => witness i
  | 0,.step _ _ _ _ => .node 0 false [] []
  | _+1,.ref i => witness i
  | k+1,.step scale rich codes kids => .node scale rich codes (kids.map (fill witness k))

abbrev Pool := Bool → Node → Nat → Nat → List Nat

def checkWith (pool : Pool) (side : Bool) (refs : List Point) : Nat → Node → Tree → Bool
  | 0,s,.ref i => refMatch refs i (0,s)
  | 0,_,.step _ _ _ _ => false
  | k+1,s,.ref i => refMatch refs i (k+1,s)
  | k+1,s,.step scale rich codes kids =>
    let N:=2^s.twos
    let hi:=ceiling s
    let scan:=max hi (scale*hi)
    if 2*s.denominator ≤ N then true else
    if threshold*(2*s.denominator-N) ≤ N || 2^128 ≤ scan+1 then false else
    let ps:=pool side s (floor s) scan
    let n:=kids.length
    let suff:=ps.drop n
    (match suff with | []=>true | q::qs=>hi < q || failure s scan rich codes q qs) &&
      n ≤ ps.length && (kids.zip ps).all (fun (t,p)=>checkWith pool side refs k (after s p) t)

abbrev check := checkWith (choicesWith hints)

/-- A table or specialized enumerator can prove the same subtree claim by
agreeing with the reference catalogue on every input. -/
theorem useExact {pool : Pool}
    (same : ∀ side s lo hi, pool side s lo hi = choicesWith hints side s lo hi)
    {side refs k s t} (ok : checkWith pool side refs k s t = true) :
    check side refs k s t = true := by
  have eq : pool = choicesWith hints := funext fun side => funext fun s =>
    funext fun lo => funext fun hi => same side s lo hi
  subst pool
  exact ok

private theorem all_zip {α β γ : Type} (f : α→β) (a : α→γ→Bool) (b : β→γ→Bool)
    (step : ∀x y,a x y=true → b (f x) y=true) (xs : List α) (ys : List γ)
    (yes : (xs.zip ys).all (fun (x,y)=>a x y)=true) :
    ((xs.map f).zip ys).all (fun (x,y)=>b x y)=true := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      simp only [List.zip_cons_cons,List.all_cons,Bool.and_eq_true] at yes
      simpa only [List.map_cons,List.zip_cons_cons,List.all_cons,Bool.and_eq_true]
        using And.intro (step x y yes.1) (ih ys yes.2)

theorem sound {side : Bool} (refs : List Point) (witness : Nat→Plan)
    (known : ∀i q,refs[i]?=some q → ElevenParentRapid.GuidedFull.run side q.1 q.2 (witness i)=true) :
    ∀k s t,check side refs k s t=true → ElevenParentRapid.GuidedFull.run side k s (fill witness k t)=true := by
  have hit (i k s) (h : refMatch refs i (k,s)=true) :
      ElevenParentRapid.GuidedFull.run side k s (witness i)=true := by
    unfold refMatch at h
    cases e : refs[i]? with
    | none => simp [e] at h
    | some q =>
      rw [e] at h
      have eq := same_sound h
      subst q
      exact known i (k,s) e
  intro k
  induction k with
  | zero =>
    intro s t h
    cases t with
    | ref i => exact hit i 0 s h
    | step => simp [check,checkWith] at h
  | succ k ih =>
    intro s t h
    cases t with
    | ref i => exact hit i (k+1) s h
    | step scale rich codes kids =>
      simp only [check,checkWith] at h
      simp only [fill,ElevenParentRapid.GuidedFull.run,List.length_map]
      split
      · rfl
      · rename_i alive
        simp only [alive,if_false] at h
        split
        · rename_i bad
          simp only [bad,if_true,Bool.false_eq_true] at h
        · rename_i good
          simp only [good,Bool.false_eq_true,if_false,Bool.and_eq_true] at h
          apply Bool.and_eq_true_iff.mpr
          refine ⟨Bool.and_eq_true_iff.mpr h.1,?_⟩
          apply all_zip (fill witness k) (fun t p=>check side refs k (after s p) t)
            (fun t p=>ElevenParentRapid.GuidedFull.run side k (after s p) t) (fun t p=>ih (after s p) t)
          exact h.2

abbrev Closed (side : Bool) (p : Point) := ∃t,ElevenParentRapid.GuidedFull.run side p.1 p.2 t=true

theorem join {side : Bool} (p : Point) (refs : List {q : Point // Closed side q}) (tree : Tree)
    (yes : check side (refs.map Subtype.val) p.1 p.2 tree=true) : Closed side p := by
  classical
  let witness : Nat → Plan := fun (i : Nat) => match refs[i]? with
    | some q=>Classical.choose q.property
    | none=>Plan.node 0 false [] []
  refine ⟨fill witness p.1 tree,sound _ witness ?_ p.1 p.2 tree yes⟩
  intro i q h
  cases e : refs[i]? with
  | none => simp [List.getElem?_map,e] at h
  | some r =>
    have eq : r.val=q := by simpa [List.getElem?_map,e] using h
    subst q
    simpa only [witness,e] using Classical.choose_spec r.property

theorem atRoot {side : Bool} {p : Point} {fuel : Nat} {s : Node} (eq : p=(fuel,s)) (done : Closed side p) :
    ∃t,ElevenParentRapid.GuidedFull.run side fuel s t=true := by
  subst p
  exact done

end OMA.ElevenGuidedFullChunks


namespace OMA.ElevenGuidedFullChunks
open Finset ElevenCensusReplay ElevenReplaySound
theorem close {side : Bool} {fuel : Nat} {s : Node} (done : Closed side (fuel,s)) :
    ∀ (a : Nat) (S : Finset Nat), 262 ≤ a → ¬Realizes side a s S := by
  obtain ⟨plan,hplan⟩ := done
  intro a S ha real
  exact ElevenParentRapid.GuidedFull.run_sound ha fuel s plan S real hplan

abbrev Box := Point × Tree
abbrev Ticket (side : Bool) := {x : Box // Closed side x.1}
abbrev good (side : Bool) (x : Box) (rs : List Box) := check side (rs.map Prod.fst) x.1.1 x.1.2 x.2=true
def give {side : Bool} (x : Box) (rs : List (Ticket side)) (ok : good side x (rs.map Subtype.val)) : Ticket side := by
  refine ⟨x,join x.1 (rs.map (fun r=>⟨r.val.1,r.property⟩)) x.2 ?_⟩
  simpa only [good,List.map_map,Function.comp_def] using ok
end OMA.ElevenGuidedFullChunks

/-! Extract a short, exhaustive list of possible minima after a verified tail cut. -/
namespace OMA.Eleven283Prefix
open Finset ElevenCensusReplay ElevenReplayCap ElevenPartitionBridge ElevenReplaySound
  ElevenParentRapid ElevenParentRapid.GuidedFull
private theorem choice_bounds {present s lo hi p} (h : p∈choices present s lo hi) :
    lo ≤ p ∧ p ≤ hi := by
  have raw := (List.mem_filter.mp ((List.mem_insertionSort _).mp h)).1
  have limits : lo-1<p ∧ p≤hi := of_decide_eq_true (List.mem_filter.mp raw).2
  omega

private theorem checked {s ps C P rich} (pos : ∀p∈ps,2  ≤  p) (h : valid s ps C P rich=true) :
    coverage s ps C P=true := by
  simp only [valid,Bool.and_eq_true,List.all_eq_true] at h
  simp only [coverage,Bool.and_eq_true,List.all_eq_true]
  refine ⟨h.1,?_⟩
  intro p hp
  rcases Bool.or_eq_true_iff.mp (h.2 _ hp) with e|a
  · exact Bool.or_eq_true_iff.mpr (.inl e)
  · apply Bool.or_eq_true_iff.mpr ∘ Or.inr
    obtain ⟨x,hx,hc⟩:=List.any_eq_true.mp a
    obtain ⟨d,room⟩:=Bool.and_eq_true_iff.mp hc
    apply List.any_eq_true.mpr
    refine ⟨x,hx,Bool.and_eq_true_iff.mpr ⟨d,?_⟩⟩
    rcases Bool.or_eq_true_iff.mp room with small|eff
    · exact decide_eq_true ((of_decide_eq_true small).trans (effect_ge s (pos _ hp)))
    · exact (Bool.and_eq_true_iff.mp eff).2

private theorem no_failure {side : Bool} {a s S x xs scan rich codes} (r : Realizes side a s S)
    (ha : 262   ≤   a) (cat : Cata s.openPrimes.toFinset S ((x::xs).map (tag s)) scan)
    (within : ∃p∈S,p   ≤   scan) : failure s scan rich codes x xs=false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have yesParts:=Bool.and_eq_true_iff.mp yes
  let P:=getPrices s (x::xs) scan codes
  let v:=upper s (x::xs) x scan P
  let W:=(∏p∈S,ElevenForest.AW p)
  have h:=coverage_bound r cat within P (checked (fun p hp=>(cat.bounds _ (List.mem_map_of_mem (f:=tag s) hp)).1) yesParts.2)
  change W    ≤    (v.numerator:ℚ)/v.denominator at h
  have hQ : (v.denominator:ℚ)*W    ≤    v.numerator := by
    by_cases zero : v.denominator=0
    · simp [zero]
    · exact (mul_comm _ _).trans_le ((le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero zero)).mp h)
  have low := (div_le_iff₀ (by positivity : 0 < (threshold:ℚ)+1)).mp (weight_bounds r ha).1
  let N : ℚ := ((2^s.twos:ℕ):ℚ)
  change 2*(s.denominator:ℚ)*threshold    ≤    N*W*((threshold:ℚ)+1) at low
  have rat : (s.denominator:ℚ)*v.denominator*(2*threshold)    ≤    N*v.numerator*((threshold:ℚ)+1) := calc
    _ = (v.denominator:ℚ)*(2*s.denominator*threshold) := by ring
    _    ≤    (v.denominator:ℚ)*(N*W*((threshold:ℚ)+1)) :=
      mul_le_mul_of_nonneg_left low (Nat.cast_nonneg _)
    _ = (N*((threshold:ℚ)+1))*((v.denominator:ℚ)*W) := by ring
    _    ≤    (N*((threshold:ℚ)+1))*v.numerator :=
      mul_le_mul_of_nonneg_left hQ (by dsimp [N]; positivity)
    _ = _ := by ring
  have natural : s.denominator*v.denominator*(2*threshold)   ≤   2^s.twos*v.numerator*(threshold+1) := by
    dsimp only [N] at rat
    exact_mod_cast rat
  exact (not_lt_of_ge natural) (of_decide_eq_true yesParts.1)

private theorem take_covers {side : Bool} {a s S hi C p rich codes} (r : Realizes side a s S)
    (ha : 262  ≤  a) (hp : p∈S) (least : ∀q∈S,p ≤ q) (hhi : p ≤ hi) (wide : hi ≤ C)
    (n : Nat) (xs : List Nat) (mem : p∈xs)
    (cat : Cata s.openPrimes.toFinset S (xs.map (tag s)) C)
    (ok : (match xs.drop n with | []=>true | x::rest=>hi < x || failure s C rich codes x rest)=true) :
    p∈xs.take n := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at mem
    | cons x xs =>
      have ord := (List.pairwise_cons.mp cat.order).1
      have xp : x ≤ p := by
        rcases List.mem_cons.mp mem with eq|tl
        · exact eq.ge
        · exact ord _ (List.mem_map_of_mem tl)
      have no := no_failure (rich:=rich) (codes:=codes) r ha cat ⟨p,hp,hhi.trans wide⟩
      simp only [List.drop_zero,no,Bool.or_false,decide_eq_true_eq] at ok
      omega
  | succ n ih =>
    cases xs with
    | nil => simp at mem
    | cons x xs =>
      by_cases eq : p=x
      · exact List.mem_cons.mpr (.inl eq)
      have tail := (List.mem_cons.mp mem).resolve_left eq
      have ord:=List.pairwise_cons.mp cat.order
      have subcat : Cata s.openPrimes.toFinset S (xs.map (tag s)) C := by
        refine ⟨ord.2,fun e he=>cat.bounds e (List.mem_cons_of_mem _ he),?_⟩
        intro q hq upper old
        apply (List.mem_cons.mp (cat.cover q hq upper old)).resolve_left
        intro eqtag
        have qx : q=x := congrArg ElevenRemainingWeight.Entry.p eqtag
        have xp : x ≤ p := ord.1 _ (List.mem_map_of_mem tail)
        have := least q hq
        omega
      exact List.mem_cons_of_mem _ (ih xs tail subcat ok)


theorem next_in_prefix {s : Node} {a C n : Nat} {S : Finset Nat} {rich : Bool} {codes : List Nat}
    (real : Realizes true a s S) (ha : 262≤a) (below : 2^s.twos<2*s.denominator)
    (gap : 2^s.twos<threshold*(2*s.denominator-2^s.twos)) (wide : ceiling s≤C)
    (lim : C+1<2^128)
    (cut : (match (choices true s (floor s) C).drop n with
            | []=>true | x::xs=>ceiling s<x || ElevenParentRapid.GuidedFull.failure s C rich codes x xs)=true) :
    ∃p∈(choices true s (floor s) C).take n,p∈S ∧ (∀q∈S,p≤q) ∧ p+1<2^128 := by
  obtain ⟨p,hm,hp,least,short⟩ := next_live real ha below gap (by omega)
  obtain ⟨low,hi⟩ := choice_bounds hm
  have raw := mem_candidates real.state hp least s.openPrimes real.nodup rfl low (hi.trans wide) lim.le
  have mem := choice_mem real hp raw short
  have cat := choices_catalog (present:=true) real.state real.nodup (real.first_two.trans (le_max_left _ _))
    (fun q hq=>low.trans (least q hq)) lim (fun q hq rw bound=>choice_mem real hq rw bound)
  exact ⟨p,take_covers real ha hp least hi wide n _ mem cat cut,hp,least,short⟩

end OMA.Eleven283Prefix

/- The complete dyadic row enumerator and its equivalence proof are from the merged two-and-two prime-forest certificate, PR 67114. Each row below has been recomputed for the new residual state. -/
namespace OMA.ElevenCensusReplay
def choicesReference (present : Bool) (s : Node) (lo hi : ℕ) : List ℕ :=
  let ps := Core243Event.candidates 128 s.parts.sum (lo-1) hi s.openPrimes
  (ps.filter (fun p => !(excluded present).contains p && validShape s.parts p && !excludesComposite p)).insertionSort (· ≤ ·)

section
open Core243Event

def scan (lo hi : ℕ) (accept : ℕ → Bool) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1,z =>
    if z≤hi+1 then
      let tail := scan lo hi accept k (2*z)
      let p := z-1
      if lo<p && accept p then p::tail else tail
    else []

private theorem scan_eq (lo hi : ℕ) (accept : ℕ → Bool) (k z : ℕ) :
    scan lo hi accept k z = ((doubles (hi+1) k z).map (fun z=>z-1)).filter
      (fun p=>decide (lo<p ∧ p≤hi) && accept p) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    by_cases h : z≤hi+1
    · have hle : z-1≤hi := by omega
      simp only [scan,doubles,h,if_true,List.map_cons,List.filter_cons,hle,and_true,ih]
    · simp only [scan,doubles,h,if_false,List.map_nil,List.filter_nil]

def baseline (present : Bool) (s : Node) (lo hi : ℕ) : List ℕ :=
  let accept := fun p=> !(excluded present).contains p && validShape s.parts p && !excludesComposite p
  let all := (products (hi+1) s.openPrimes).flatMap (fun d=>(List.range (s.parts.sum+1)).flatMap
    (fun j=>scan (lo-1) hi accept 128 (2*(3^j*d))))
  all.insertionSort (·≤·)

theorem baseline_eq_reference (present : Bool) (s : Node) (lo hi : ℕ) :
    baseline present s lo hi=choicesReference present s lo hi := by
  simp only [baseline,choicesReference,candidates,shifts,List.filter_filter,List.map_flatMap,List.filter_flatMap,scan_eq,Bool.and_comm]

/- Check common finite rows of dyadic multiples once. The cached list equals the
unmodified compositeness filter on its certified range. All other rows and
larger bounds use the original scan. -/
namespace RowCache
inductive Cache where
  | nil
  | node (d hi : Nat) (keep : List Nat) (left right : Cache)

def lookup (d : Nat) : Cache → Option (Nat×List Nat)
  | .nil => none
  | .node v hi ps left right =>
    if d < v then lookup d left else if v < d then lookup d right else some (hi,ps)

private def row (d k : Nat) (exps : List Nat) (left right : Cache) : Cache :=
  .node d (2^(k+1)*d-2) (exps.map (fun j => 2^j*d-1)) left right

private def leaf (d k : Nat) (exps : List Nat) : Cache := row d k exps .nil .nil

private def block128 : Cache := (row 31 44 [1, 5, 7, 11, 13, 23, 33, 35, 37] (row 9 43 [1, 3, 7, 13, 15, 21, 43] (row 3 50 [1, 2, 3, 4, 6, 7, 11, 18, 34, 38, 43] (row 1 58 [1, 2, 3, 5, 7, 13, 17, 19, 31] .nil .nil) .nil) (row 23 39 [4, 6, 12] .nil .nil)) (row 93 34 [3, 4, 7, 10, 15, 18, 19, 24, 27] (row 73 49 [7, 11, 19] .nil .nil) (row 127 48 [25] .nil .nil)))
private def block129 : Cache := (row 279 35 [1, 4, 12, 29, 35] (row 207 27 [2, 9, 12, 17, 20, 21] (row 191 40 [] .nil .nil) (row 219 38 [7] .nil .nil)) (row 381 26 [1, 2, 7, 9, 11, 17, 21] (row 367 42 [1, 5, 25] .nil .nil) (row 383 38 [2, 8, 12, 16, 38] .nil .nil)))
private def block64 : Cache := (row 137 32 [2, 18] block128 block129)
private def block130 : Cache := (row 743 29 [2, 4, 8, 22] (row 713 28 [2, 6, 10, 18] (row 657 30 [5, 10, 16, 29, 30] .nil .nil) (row 733 46 [19] .nil .nil)) (row 991 39 [3, 11] (row 821 36 [6, 10, 22] .nil .nil) (row 1101 27 [3, 15] .nil .nil)))
private def block131 : Cache := (row 1471 30 [13] (row 1149 30 [1, 5, 23, 25] (row 1143 33 [4, 12, 19, 31] .nil .nil) (row 1151 41 [2, 10] .nil .nil)) (row 1531 31 [1, 5, 7, 11, 21, 25] (row 1487 22 [12, 16] .nil .nil) (row 1679 25 [4, 8, 20] .nil .nil)))
private def block65 : Cache := (row 1103 41 [] block130 block131)
private def block32 : Cache := (row 573 29 [3, 6, 14] block64 block65)
private def block132 : Cache := (row 2971 23 [3, 5, 7, 15] (row 2263 35 [] (row 2207 30 [4, 10, 24, 28, 30] (row 2199 33 [1, 8, 17] .nil .nil) .nil) (row 2851 26 [1, 3] .nil .nil)) (row 3061 41 [1, 33] (row 2973 35 [6, 8, 23] .nil .nil) (row 3309 28 [8, 9, 21] .nil .nil)))
private def block133 : Cache := (row 4397 26 [4, 22] (row 3967 35 [1, 5, 9, 17] (row 3937 37 [1, 13] .nil .nil) (row 4393 26 [11] .nil .nil)) (row 4603 44 [] (row 4463 20 [2, 6, 12, 14] .nil .nil) (row 5921 28 [] .nil .nil)))
private def block66 : Cache := (row 3453 34 [12, 22, 24, 30] block132 block133)
private def block134 : Cache := (row 7873 24 [3, 11] (row 6597 34 [2, 12, 13, 21, 22, 30] (row 6143 39 [2, 8, 12, 14, 38] .nil .nil) (row 6789 21 [1, 3, 12, 13, 21] .nil .nil)) (row 7933 41 [3, 7] (row 7927 38 [21, 25] .nil .nil) (row 8191 38 [1, 5, 7, 37] .nil .nil)))
private def block135 : Cache := (row 9271 36 [1, 3, 15, 31] (row 8919 23 [1, 7] (row 8809 23 [5, 11, 19] .nil .nil) (row 9183 32 [6, 8, 32] .nil .nil)) (row 9927 29 [1, 5, 25, 29] (row 9343 40 [15] .nil .nil) (row 11377 26 [] .nil .nil)))
private def block67 : Cache := (row 8807 16 [2, 10] block134 block135)
private def block33 : Cache := (row 6121 40 [1, 7, 11, 19, 33, 35, 37] block66 block67)
private def block16 : Cache := (row 1719 27 [3, 9, 11, 27] block32 block33)
private def block136 : Cache := (row 11903 23 [8] (row 11887 18 [1, 5] (row 11873 22 [2, 4, 20] (row 11811 18 [6, 9] .nil .nil) .nil) (row 11901 23 [1, 11, 23] .nil .nil)) (row 13239 21 [] (row 12241 27 [1, 3, 5, 7, 13, 17, 19] .nil .nil) (row 13241 24 [2, 6] .nil .nil)))
private def block137 : Cache := (row 16381 41 [11] (row 13809 27 [1, 5, 9, 11, 12, 13, 19] (row 13779 17 [] .nil .nil) (row 13943 28 [4, 6, 12, 18] .nil .nil)) (row 17851 15 [5] (row 17837 25 [2, 8] .nil .nil) (row 18287 33 [8, 12, 18] .nil .nil)))
private def block68 : Cache := (row 13751 29 [18] block136 block137)
private def block138 : Cache := (row 21023 32 [6, 18] (row 19853 28 [2, 16] (row 18541 28 [7, 9, 13, 15, 17, 23, 27] .nil .nil) (row 19863 14 [2, 8, 11, 14] .nil .nil)) (row 22793 27 [4, 8, 16] (row 22723 25 [23] .nil .nil) (row 23773 24 [7, 11] .nil .nil)))
private def block139 : Cache := (row 24573 26 [3, 16, 24] (row 24481 36 [9, 13, 15] (row 23799 28 [3, 5, 13] .nil .nil) (row 24571 32 [5, 23] .nil .nil)) (row 26791 24 [19] (row 26387 24 [8] .nil .nil) (row 26863 23 [11] .nil .nil)))
private def block69 : Cache := (row 23781 25 [6] block138 block139)
private def block34 : Cache := (row 18363 27 [7, 12, 19] block68 block69)
private def block140 : Cache := (row 34193 27 [4, 12, 18] (row 28029 29 [5, 7, 25] (row 27959 27 [8] (row 27617 24 [6, 22] .nil .nil) .nil) (row 28031 25 [6, 10, 14] .nil .nil)) (row 35227 15 [5] (row 35213 18 [8, 18] .nil .nil) (row 35229 23 [1, 4, 15, 17, 19] .nil .nil)))
private def block141 : Cache := (row 36723 21 [2, 10, 20] (row 35681 24 [6, 18] (row 35433 22 [2, 3, 10, 16] .nil .nil) (row 35703 16 [2] .nil .nil)) (row 41829 19 [15] (row 39537 17 [4, 16, 17] .nil .nil) (row 45613 24 [19] .nil .nil)))
private def block70 : Cache := (row 35311 28 [1, 3, 5] block140 block141)
private def block142 : Cache := (row 54861 18 [1, 3, 6, 10] (row 49143 31 [3, 23, 24] (row 48991 30 [9, 21] .nil .nil) (row 53509 30 [5, 7, 17] .nil .nil)) (row 59559 21 [4, 11] (row 55287 26 [1, 4, 26] .nil .nil) (row 63463 30 [] .nil .nil)))
private def block143 : Cache := (row 70403 28 [6, 8] (row 70097 24 [8, 10, 14] (row 68169 18 [1, 7, 8, 15, 16] .nil .nil) (row 70351 23 [7, 19] .nil .nil)) (row 70621 30 [1, 5, 7, 9, 13, 19, 25, 29] (row 70457 19 [4, 10] .nil .nil) (row 71343 22 [3, 19, 22] .nil .nil)))
private def block71 : Cache := (row 63487 30 [] block142 block143)
private def block35 : Cache := (row 48767 18 [6] block70 block71)
private def block17 : Cache := (row 27549 28 [3, 8, 24] block34 block35)
private def block8 : Cache := (row 11743 34 [23] block16 block17)
private def block144 : Cache := (row 73727 39 [8, 24] (row 73153 26 [] (row 72343 27 [11, 15] (row 71397 24 [5, 9, 17, 20] .nil .nil) .nil) (row 73719 27 [3, 13] .nil .nil)) (row 79411 21 [3, 5, 21] (row 74167 34 [13, 21] .nil .nil) (row 79451 22 [22] .nil .nil)))
private def block145 : Cache := (row 94207 29 [] (row 84023 29 [18] (row 83439 20 [4] .nil .nil) (row 84087 30 [5, 13, 16, 18, 26] .nil .nil)) (row 95071 18 [3, 9, 17] (row 94891 28 [5, 11, 19] .nil .nil) (row 95231 18 [] .nil .nil)))
private def block72 : Cache := (row 80519 29 [8] block144 block145)
private def block146 : Cache := (row 107383 21 [] (row 105869 23 [] (row 98047 26 [] .nil .nil) (row 105983 16 [2, 6, 10] .nil .nil)) (row 110573 26 [2, 4, 14] (row 110169 19 [3, 7] .nil .nil) (row 111763 12 [] .nil .nil)))
private def block147 : Cache := (row 140081 33 [30] (row 131071 35 [5, 9, 19, 23] (row 126943 35 [7, 11, 15] .nil .nil) (row 136183 19 [3, 15] .nil .nil)) (row 142693 23 [] (row 141241 34 [1, 9, 27, 33] .nil .nil) (row 142811 17 [] .nil .nil)))
private def block73 : Cache := (row 125487 15 [2, 4, 8, 10, 14] block146 block147)
private def block36 : Cache := (row 97927 25 [9, 21] block72 block73)
private def block148 : Cache := (row 188393 17 [] (row 166869 22 [1, 4, 16] (row 160527 24 [1, 4, 5, 9, 24] (row 149503 36 [23] .nil .nil) .nil) (row 182459 16 [] .nil .nil)) (row 189751 20 [1, 3, 9, 13] (row 189281 21 [] .nil .nil) (row 190207 19 [5, 9] .nil .nil)))
private def block149 : Cache := (row 195967 23 [] (row 190461 26 [6, 10, 18] (row 190433 25 [2, 14] .nil .nil) (row 195071 21 [6] .nil .nil)) (row 210291 17 [6] (row 196583 29 [4, 12, 24] .nil .nil) (row 214041 20 [10, 13] .nil .nil)))
private def block74 : Cache := (row 190271 18 [6] block148 block149)
private def block150 : Cache := (row 221139 25 [3, 7, 12, 19] (row 219841 27 [3, 13, 23] (row 217029 19 [4] .nil .nil) (row 220391 20 [14, 18] .nil .nil)) (row 223087 27 [9, 17] (row 221181 27 [19, 27] .nil .nil) (row 223453 26 [7] .nil .nil)))
private def block151 : Cache := (row 262111 39 [1, 21, 31] (row 253921 23 [23] (row 252069 22 [3, 5, 16] .nil .nil) (row 253951 26 [1, 5, 7, 17, 25] .nil .nil)) (row 280739 26 [] (row 280289 20 [12] .nil .nil) (row 280961 21 [6, 10] .nil .nil)))
private def block75 : Cache := (row 241767 19 [5] block150 block151)
private def block37 : Cache := (row 214889 20 [4, 12] block74 block75)
private def block18 : Cache := (row 147429 23 [9] block36 block37)
private def block152 : Cache := (row 289633 24 [] (row 287401 17 [1] (row 282487 39 [1] (row 282481 26 [3, 19] .nil .nil) .nil) (row 289591 22 [7] .nil .nil)) (row 293781 21 [2] (row 292421 17 [2] .nil .nil) (row 294911 27 [] .nil .nil)))
private def block153 : Cache := (row 320689 17 [] (row 317663 33 [2, 18, 20] (row 316273 23 [7, 15] .nil .nil) (row 317799 22 [3, 11] .nil .nil)) (row 321053 15 [2, 4, 10] (row 320981 11 [] .nil .nil) (row 336019 28 [11, 25, 27] .nil .nil)))
private def block76 : Cache := (row 307737 21 [1, 4, 18] block152 block153)
private def block154 : Cache := (row 379553 14 [8] (row 376763 15 [12] (row 364687 18 [1] .nil .nil) (row 379501 13 [1, 5, 7] .nil .nil)) (row 380383 29 [3, 7, 11, 15, 27] (row 380287 24 [] .nil .nil) (row 391711 24 [1, 11, 17] .nil .nil)))
private def block155 : Cache := (row 428079 17 [13] (row 422417 21 [6] (row 393213 25 [10, 18, 19] .nil .nil) (row 423931 25 [17, 21] .nil .nil)) (row 432233 16 [6, 8, 12, 14] (row 429823 13 [3] .nil .nil) (row 440833 28 [] .nil .nil)))
private def block77 : Cache := (row 393143 25 [] block154 block155)
private def block38 : Cache := (row 363697 19 [5, 13] block76 block77)
private def block156 : Cache := (row 448439 25 [12, 16] (row 442291 15 [5, 9] (row 441887 22 [4, 8, 12, 20] .nil .nil) (row 446833 29 [15, 27] .nil .nil)) (row 481581 17 [15] (row 448509 24 [8, 9, 23] .nil .nil) (row 503809 24 [5] .nil .nil)))
private def block157 : Cache := (row 547087 22 [] (row 524221 37 [19, 27] (row 507901 28 [19] .nil .nil) (row 524287 36 [1, 5, 29] .nil .nil)) (row 563393 18 [4, 14] (row 562943 19 [2, 4, 12, 18] .nil .nil) (row 563663 24 [6] .nil .nil)))
private def block78 : Cache := (row 507811 28 [5, 19] block156 block157)
private def block158 : Cache := (row 574801 15 [1] (row 571167 22 [1, 9, 10, 13] (row 570743 12 [2] .nil .nil) (row 571231 17 [15] .nil .nil)) (row 579109 25 [1, 3, 9] (row 578671 25 [1, 7] .nil .nil) (row 584651 29 [2] .nil .nil)))
private def block159 : Cache := (row 635589 19 [3, 5, 11, 16, 17] (row 597943 26 [] (row 589751 21 [10] .nil .nil) (row 635287 20 [1] .nil .nil)) (row 659523 18 [14, 15] (row 651087 16 [1, 2, 4, 8, 10, 16] .nil .nil) (row 667503 19 [2, 18] .nil .nil)))
private def block79 : Cache := (row 587711 27 [] block158 block159)
private def block39 : Cache := (row 564973 26 [] block78 block79)
private def block19 : Cache := (row 440919 18 [7, 9, 12] block38 block39)
private def block9 : Cache := (row 281887 19 [17] block18 block19)
private def block4 : Cache := (row 71347 32 [9] block8 block9)
private def block160 : Cache := (row 759001 17 [1, 13] (row 726403 20 [] (row 724671 17 [2, 7, 14] (row 672767 24 [2, 24] .nil .nil) .nil) (row 730111 21 [5, 9] .nil .nil)) (row 761731 18 [9] (row 761087 15 [2, 6, 10] .nil .nil) (row 761853 16 [2, 4, 7] .nil .nil)))
private def block161 : Cache := (row 786271 33 [11, 17, 25] (row 783421 19 [3, 19] (row 780287 22 [8, 18] .nil .nil) (row 783487 29 [] .nil .nil)) (row 786431 28 [] (row 786333 20 [7, 15] .nil .nil) (row 842217 19 [13] .nil .nil)))
private def block80 : Cache := (row 780161 23 [2, 6] block160 block161)
private def block162 : Cache := (row 857239 22 [1, 9, 17] (row 847863 16 [3, 4, 7, 10, 15] (row 847103 17 [] .nil .nil) (row 855193 16 [3, 15] .nil .nil)) (row 879173 19 [10] (row 868899 18 [8, 9, 12] .nil .nil) (row 880127 23 [2, 16] .nil .nil)))
private def block163 : Cache := (row 893593 16 [] (row 884733 21 [4, 19, 20] (row 884591 20 [14] .nil .nil) (row 892351 25 [7] .nil .nil)) (row 1003823 21 [6, 12, 18] (row 896927 22 [2, 20] .nil .nil) (row 1007491 32 [7, 21, 31] .nil .nil)))
private def block81 : Cache := (row 882423 15 [11, 15] block162 block163)
private def block40 : Cache := (row 843683 24 [2, 8, 22] block80 block81)
private def block164 : Cache := (row 1122223 19 [] (row 1048447 32 [1, 13, 17] (row 1040257 25 [17] (row 1015423 25 [3] .nil .nil) .nil) (row 1048573 37 [11, 23] .nil .nil)) (row 1127311 21 [3, 15, 17] (row 1127263 20 [15] .nil .nil) (row 1129951 25 [3, 11, 21] .nil .nil)))
private def block165 : Cache := (row 1158217 19 [] (row 1142783 24 [4, 12] (row 1142487 19 [4, 5, 12, 18] .nil .nil) (row 1157341 15 [] .nil .nil)) (row 1175133 20 [8, 10, 14, 19] (row 1169683 17 [15] .nil .nil) (row 1178623 35 [19, 23] .nil .nil)))
private def block82 : Cache := (row 1142333 17 [4, 12] block164 block165)
private def block166 : Cache := (row 1270573 23 [7] (row 1195813 26 [7, 23] (row 1186561 33 [13, 17, 23, 25] .nil .nil) (row 1260729 19 [19] .nil .nil)) (row 1271169 23 [5, 9] (row 1270651 21 [] .nil .nil) (row 1334951 19 [] .nil .nil)))
private def block167 : Cache := (row 1515203 13 [] (row 1345471 22 [17, 19] (row 1340499 21 [7, 12, 17] .nil .nil) (row 1345527 23 [1, 2, 8, 10, 14, 17, 22] .nil .nil)) (row 1521133 20 [] (row 1518001 13 [1, 3] .nil .nil) (row 1521983 25 [2, 4, 14, 16] .nil .nil)))
private def block83 : Cache := (row 1335023 15 [] block166 block167)
private def block41 : Cache := (row 1179639 20 [] block82 block83)
private def block20 : Cache := (row 1008057 20 [8, 14] block40 block41)
private def block168 : Cache := (row 1572663 26 [20, 22, 26] (row 1568767 26 [5, 17] (row 1566847 21 [] (row 1564481 24 [22] .nil .nil) .nil) (row 1572607 30 [13] .nil .nil)) (row 1658779 18 [1, 11, 17] (row 1572861 26 [1, 9, 11, 19, 25] .nil .nil) (row 1682519 14 [8] .nil .nil)))
private def block169 : Cache := (row 1714477 27 [] (row 1695721 21 [1, 3, 5, 13] (row 1694207 31 [8, 12] .nil .nil) (row 1712287 25 [1, 21] .nil .nil)) (row 1758727 26 [] (row 1737327 19 [17] .nil .nil) (row 1762949 21 [16] .nil .nil)))
private def block84 : Cache := (row 1689301 20 [19] block168 block169)
private def block170 : Cache := (row 1784513 27 [18, 24] (row 1769111 21 [] (row 1767487 25 [] .nil .nil) (row 1769167 17 [5, 13] .nil .nil)) (row 1793829 19 [1, 3, 16] (row 1793683 22 [3, 11] .nil .nil) (row 1793983 16 [3] .nil .nil)))
private def block171 : Cache := (row 2096893 27 [] (row 2031103 28 [3] (row 2029567 34 [5] .nil .nil) (row 2080387 25 [5, 13] .nil .nil)) (row 2179209 16 [12] (row 2173007 19 [2, 6] .nil .nil) (row 2182493 16 [8] .nil .nil)))
private def block85 : Cache := (row 1934001 14 [5, 7, 11] block170 block171)
private def block42 : Cache := (row 1763703 18 [2, 8, 15] block84 block85)
private def block172 : Cache := (row 2259871 26 [15, 25] (row 2254481 20 [6] (row 2251771 25 [3, 5, 17] (row 2243713 28 [3, 11] .nil .nil) .nil) (row 2259847 28 [] .nil .nil)) (row 2283583 17 [7] (row 2259967 25 [] .nil .nil) (row 2284703 16 [4, 16] .nil .nil)))
private def block173 : Cache := (row 2350463 18 [4] (row 2350263 15 [4, 6] (row 2338603 17 [] .nil .nil) (row 2350461 22 [5, 7, 11, 17, 19] .nil .nil)) (row 2358999 25 [1, 4, 5, 12, 13, 17, 24] (row 2350847 18 [6, 10, 12] .nil .nil) (row 2373247 26 [1] .nil .nil)))
private def block86 : Cache := (row 2285559 18 [7, 12, 13] block172 block173)
private def block174 : Cache := (row 2542383 18 [15] (row 2531049 19 [1, 9, 11] (row 2521331 13 [] .nil .nil) (row 2542329 22 [3, 12, 13, 16, 19] .nil .nil)) (row 2568431 23 [2, 10, 22] (row 2542391 17 [2] .nil .nil) (row 2577703 18 [] .nil .nil)))
private def block175 : Cache := (row 2691053 17 [2] (row 2669921 19 [] (row 2669903 20 [] .nil .nil) (row 2690783 23 [] .nil .nil)) (row 2907811 16 [] (row 2691067 19 [5, 13] .nil .nil) (row 2909209 22 [13] .nil .nil)))
private def block87 : Cache := (row 2606697 17 [4] block174 block175)
private def block43 : Cache := (row 2496089 14 [] block86 block87)
private def block21 : Cache := (row 2242913 23 [22] block42 block43)
private def block10 : Cache := (row 1523703 14 [3, 4, 7, 10, 12] block20 block21)
private def block176 : Cache := (row 3036511 24 [1, 3] (row 3036001 18 [3, 5, 17] (row 3033451 16 [] (row 3014633 21 [2, 10] .nil .nil) .nil) (row 3036041 20 [10, 14] .nil .nil)) (row 3046269 11 [] (row 3043063 18 [15] .nil .nil) (row 3120517 25 [1] .nil .nil)))
private def block177 : Cache := (row 3145327 19 [9] (row 3135487 26 [5] (row 3128771 25 [] .nil .nil) (row 3137153 23 [6, 10, 14, 20] .nil .nil)) (row 3145719 26 [1, 11, 13] (row 3145341 20 [1, 7, 18] .nil .nil) (row 3145721 23 [6] .nil .nil)))
private def block88 : Cache := (row 3120643 22 [] block176 block177)
private def block178 : Cache := (row 3428881 22 [17] (row 3374731 30 [29] (row 3373999 22 [11] .nil .nil) (row 3424573 22 [7] .nil .nil)) (row 3438569 21 [8] (row 3438223 23 [11] .nil .nil) (row 3438583 19 [] .nil .nil)))
private def block179 : Cache := (row 3559683 12 [] (row 3523211 22 [14, 22] (row 3520511 22 [2, 10] .nil .nil) (row 3535869 19 [8, 11] .nil .nil)) (row 3587439 24 [15] (row 3576343 16 [] .nil .nil) (row 3587707 24 [5, 17] .nil .nil)))
private def block89 : Cache := (row 3520507 17 [9] block178 block179)
private def block44 : Cache := (row 3281939 16 [4, 8] block88 block89)
private def block180 : Cache := (row 4342511 15 [6] (row 4063201 17 [1] (row 4035951 16 [1, 5, 9] (row 4015393 24 [] .nil .nil) .nil) (row 4194271 27 [3, 15] .nil .nil)) (row 4486693 21 [] (row 4484497 16 [13] .nil .nil) (row 4492447 18 [] .nil .nil)))
private def block181 : Cache := (row 4571109 15 [] (row 4561573 19 [] (row 4505791 24 [3, 5, 7, 15] .nil .nil) (row 4566017 14 [4] .nil .nil)) (row 4632871 17 [1, 3, 15] (row 4632799 24 [] .nil .nil) (row 4634551 15 [5, 9] .nil .nil)))
private def block90 : Cache := (row 4502819 21 [12] block180 block181)
private def block182 : Cache := (row 4717997 19 [12] (row 4681727 18 [4, 14, 16] (row 4681471 18 [9, 15, 17] .nil .nil) (row 4717989 18 [1, 4, 5, 11, 17] .nil .nil)) (row 4746493 23 [7] (row 4718583 21 [3, 4, 19] .nil .nil) (row 5084757 21 [2, 4, 5, 16, 18] .nil .nil)))
private def block183 : Cache := (row 5208331 14 [] (row 5136861 16 [6, 9] (row 5131001 11 [2, 10] .nil .nil) (row 5155333 18 [] .nil .nil)) (row 5381487 13 [6, 12] (row 5340169 20 [] .nil .nil) (row 5382071 21 [18] .nil .nil)))
private def block91 : Cache := (row 5130833 15 [] block182 block183)
private def block45 : Cache := (row 4634593 17 [] block90 block91)
private def block22 : Cache := (row 3587711 23 [] block44 block45)
private def block184 : Cache := (row 6028553 15 [] (row 6004003 22 [] (row 5814889 22 [1, 3, 5] (row 5810491 20 [7, 13, 19] .nil .nil) .nil) (row 6011827 12 [] .nil .nil)) (row 6087713 15 [12] (row 6065911 21 [15, 17] .nil .nil) (row 6088701 19 [1, 7, 10, 13, 17] .nil .nil)))
private def block185 : Cache := (row 6290679 17 [1, 9, 11] (row 6267367 18 [5] (row 6241033 23 [] .nil .nil) (row 6273923 22 [4, 12, 22] .nil .nil)) (row 6661559 11 [4] (row 6291437 17 [6, 10] .nil .nil) (row 6731139 18 [3, 4] .nil .nil)))
private def block92 : Cache := (row 6093309 18 [7, 11, 13, 17] block184 block185)
private def block186 : Cache := (row 7021449 15 [8] (row 6849151 23 [] (row 6848419 24 [5] .nil .nil) (row 6877111 19 [3, 9, 19] .nil .nil)) (row 7047193 19 [] (row 7045271 16 [] .nil .nil) (row 7070191 11 [1, 7] .nil .nil)))
private def block187 : Cache := (row 7148671 15 [3] (row 7076439 20 [1, 9, 11] (row 7070593 22 [3, 7] .nil .nil) (row 7077879 16 [3, 5] .nil .nil)) (row 7157503 19 [3] (row 7157431 16 [7] .nil .nil) (row 7728437 12 [2] .nil .nil)))
private def block93 : Cache := (row 7070207 21 [8] block186 block187)
private def block46 : Cache := (row 6775729 21 [1] block92 block93)
private def block188 : Cache := (row 8126401 17 [1] (row 8123383 25 [] (row 8117281 18 [17] .nil .nil) (row 8125441 20 [] .nil .nil)) (row 8968867 13 [13] (row 8126431 29 [1, 3, 5, 15, 17, 19, 25, 27, 29] .nil .nil) (row 8972653 13 [3] .nil .nil)))
private def block189 : Cache := (row 9034673 25 [2] (row 9007087 16 [] (row 9004927 17 [] .nil .nil) (row 9018487 17 [9, 13] .nil .nil)) (row 9039607 25 [] (row 9039487 17 [] .nil .nil) (row 9067419 12 [9] .nil .nil)))
private def block94 : Cache := (row 8996863 15 [11] block188 block189)
private def block190 : Cache := (row 9265741 20 [3, 13, 15] (row 9138807 13 [2, 6, 8] (row 9130883 21 [6, 14, 16, 20] .nil .nil) (row 9258913 14 [7] .nil .nil)) (row 9357281 23 [2, 14, 22] (row 9266839 14 [7] .nil .nil) (row 9362313 14 [7, 12] .nil .nil)))
private def block191 : Cache := (row 9436023 19 [4, 16, 19] (row 9427841 23 [] (row 9406461 18 [1, 2, 7, 17] .nil .nil) (row 9435977 18 [2, 8] .nil .nil)) (row 9492991 18 [15] (row 9437157 20 [1, 16] .nil .nil) (row 9568183 22 [] .nil .nil)))
private def block95 : Cache := (row 9363329 18 [] block190 block191)
private def block47 : Cache := (row 9123977 23 [] block94 block95)
private def block23 : Cache := (row 8059801 20 [] block46 block47)
private def block11 : Cache := (row 5382107 16 [] block22 block23)
private def block5 : Cache := (row 3006097 29 [5, 25] block10 block11)
private def block2 : Cache := (row 670359 21 [8] block4 block5)
private def block192 : Cache := (row 10305329 22 [8] (row 10225913 22 [10, 12, 18, 20, 22] (row 10169559 19 [7, 16] (row 10124193 21 [6] .nil .nil) .nil) (row 10273719 16 [4, 5] .nil .nil)) (row 10416589 15 [5, 7] (row 10310593 17 [] .nil .nil) (row 10569633 18 [11] .nil .nil)))
private def block193 : Cache := (row 11638303 21 [7] (row 11629777 24 [] (row 10753793 18 [] .nil .nil) (row 11637313 17 [7] .nil .nil)) (row 12050431 14 [1] (row 12007273 26 [] .nil .nil) (row 12057083 14 [2, 10] .nil .nil)))
private def block96 : Cache := (row 10679049 18 [5, 8, 12] block192 block193)
private def block194 : Cache := (row 12130831 15 [] (row 12121433 19 [] (row 12058601 16 [] .nil .nil) (row 12126017 21 [16] .nil .nil)) (row 12534271 20 [13, 17] (row 12177401 23 [] .nil .nil) (row 12535807 29 [9] .nil .nil)))
private def block195 : Cache := (row 13551457 21 [21] (row 13460079 17 [5, 7] (row 12582813 18 [7, 8, 18] .nil .nil) (row 13516193 22 [8] .nil .nil)) (row 14089783 17 [] (row 14081857 16 [] .nil .nil) (row 14140381 18 [1, 3] .nil .nil)))
private def block97 : Cache := (row 12540421 18 [3, 13, 15] block194 block195)
private def block48 : Cache := (row 12058531 17 [15] block96 block97)
private def block196 : Cache := (row 16121761 23 [9] (row 14304133 17 [11, 15] (row 14153463 19 [12, 19] (row 14152877 19 [12] .nil .nil) .nil) (row 14349463 20 [] .nil .nil)) (row 16248703 21 [7] (row 16233571 25 [] .nil .nil) (row 16248823 29 [] .nil .nil)))
private def block197 : Cache := (row 16252897 25 [1] (row 16252801 23 [17] (row 16250851 15 [] .nil .nil) (row 16252861 25 [] .nil .nil)) (row 16777183 34 [] (row 16646017 23 [1, 9] .nil .nil) (row 17431473 14 [4, 6] .nil .nil)))
private def block98 : Cache := (row 16249951 16 [9, 11] block196 block197)
private def block198 : Cache := (row 18010543 16 [11] (row 17949703 18 [] (row 17937607 16 [9, 13] .nil .nil) (row 17993537 18 [4, 16] .nil .nil)) (row 18014167 20 [13] (row 18012009 16 [1, 13, 16] .nil .nil) (row 18068243 15 [2, 8, 14] .nil .nil)))
private def block199 : Cache := (row 18538423 19 [7, 11] (row 18279791 18 [] (row 18266103 14 [] .nil .nil) (row 18279927 18 [5, 13] .nil .nil)) (row 18726977 15 [2] (row 18723483 10 [7] .nil .nil) (row 18803723 24 [4, 14] .nil .nil)))
private def block99 : Cache := (row 18124181 15 [] block198 block199)
private def block49 : Cache := (row 17444667 17 [1, 6] block98 block99)
private def block24 : Cache := (row 14143487 19 [14] block48 block49)
private def block200 : Cache := (row 18986881 27 [3] (row 18874313 24 [2, 6, 10, 16, 24] (row 18874111 26 [5] (row 18872037 19 [1, 12] .nil .nil) .nil) (row 18874367 27 [2, 10] .nil .nil)) (row 20170561 21 [3, 11] (row 19134103 20 [7] .nil .nil) (row 20220979 14 [1] .nil .nil)))
private def block201 : Cache := (row 20547453 12 [] (row 20493947 16 [] (row 20338839 10 [1] .nil .nil) (row 20545257 15 [5, 6] .nil .nil)) (row 20621551 21 [1, 3] (row 20612863 23 [] .nil .nil) (row 21359223 12 [2, 8] .nil .nil)))
private def block100 : Cache := (row 20338623 18 [2, 3, 12] block200 block201)
private def block202 : Cache := (row 24264547 21 [] (row 24114281 17 [] (row 24100861 20 [17] .nil .nil) (row 24117179 19 [] .nil .nil)) (row 24288097 18 [5, 13] (row 24282913 20 [] .nil .nil) (row 24370149 17 [11] .nil .nil)))
private def block203 : Cache := (row 25100287 20 [1] (row 25072651 16 [1, 3] (row 25034561 18 [18] .nil .nil) (row 25083391 21 [5] .nil .nil)) (row 26917959 11 [1, 4] (row 25161727 31 [] .nil .nil) (row 27254363 13 [6, 10] .nil .nil)))
private def block101 : Cache := (row 24379361 19 [6] block202 block203)
private def block50 : Cache := (row 21528503 20 [] block100 block101)
private def block204 : Cache := (row 28281221 16 [2] (row 28280761 17 [1, 3, 5, 7] (row 28276229 21 [] (row 28174963 19 [] .nil .nil) .nil) (row 28280831 18 [6] .nil .nil)) (row 28555073 18 [10, 14] (row 28305791 19 [6, 14] .nil .nil) (row 28598923 24 [] .nil .nil)))
private def block205 : Cache := (row 32501857 16 [1] (row 32251777 12 [] (row 28704549 17 [5, 15, 17] .nil .nil) (row 32251903 13 [] .nil .nil)) (row 32505763 18 [] (row 32505727 23 [] .nil .nil) (row 32505793 22 [] .nil .nil)))
private def block102 : Cache := (row 28601983 23 [3, 15, 23] block204 block205)
private def block206 : Cache := (row 35875087 17 [] (row 33548287 30 [] (row 33292033 21 [] .nil .nil) (row 33554167 28 [5] .nil .nil)) (row 36046327 16 [1] (row 35875849 20 [15, 19] .nil .nil) (row 36138691 25 [17, 23] .nil .nil)))
private def block207 : Cache := (row 37062967 19 [] (row 36529663 24 [19] (row 36487981 20 [1, 3, 5, 13] .nil .nil) (row 36783391 17 [1, 5] .nil .nil)) (row 37076773 14 [] (row 37063681 15 [] .nil .nil) (row 37429697 13 [6] .nil .nil)))
private def block103 : Cache := (row 36157951 21 [] block206 block207)
private def block51 : Cache := (row 33288097 19 [] block102 block103)
private def block25 : Cache := (row 28084653 16 [10, 16] block50 block51)
private def block12 : Cache := (row 18854531 23 [10, 14] block24 block25)
private def block208 : Cache := (row 37748439 21 [16] (row 37743983 18 [8, 14] (row 37703173 20 [15] (row 37607421 22 [3, 19, 21] .nil .nil) .nil) (row 37744073 13 [] .nil .nil)) (row 38268133 30 [] (row 37748663 23 [16] .nil .nil) (row 38272951 17 [5, 7, 15] .nil .nil)))
private def block209 : Cache := (row 42718437 11 [10] (row 41043799 13 [3, 13] (row 40343201 17 [2] .nil .nil) (row 41243029 19 [13, 19] .nil .nil)) (row 43057151 18 [] (row 43005829 16 [1, 3] .nil .nil) (row 46535971 16 [1, 11] .nil .nil)))
private def block104 : Cache := (row 38273023 29 [19, 23] block208 block209)
private def block210 : Cache := (row 49930303 17 [] (row 48695561 17 [14] (row 48228539 18 [] .nil .nil) (row 48732419 12 [8] .nil .nil)) (row 50137111 21 [3, 11, 13, 15, 21] (row 50063201 20 [18] .nil .nil) (row 50142241 17 [15] .nil .nil)))
private def block211 : Cache := (row 50317313 15 [] (row 50200543 22 [] (row 50200193 19 [2, 8] .nil .nil) (row 50200573 26 [] .nil .nil)) (row 52297351 23 [1] (row 50331549 21 [1, 16] .nil .nil) (row 54041891 30 [] .nil .nil)))
private def block105 : Cache := (row 50145301 22 [3, 9, 21] block210 block211)
private def block52 : Cache := (row 48103057 18 [] block104 block105)
private def block212 : Cache := (row 56345323 14 [7] (row 56169297 14 [1, 9, 12] (row 55319903 15 [] (row 54867601 18 [5, 11] .nil .nil) .nil) (row 56328001 13 [9] .nil .nil)) (row 56951753 10 [2, 4] (row 56561663 19 [12] .nil .nil) (row 57110527 13 [13] .nil .nil)))
private def block213 : Cache := (row 57409463 12 [2, 8, 12] (row 57394049 15 [] (row 57259649 14 [] .nil .nil) (row 57397783 24 [3] .nil .nil)) (row 64179629 11 [] (row 61588859 16 [12] .nil .nil) (row 64491997 14 [] .nil .nil)))
private def block106 : Cache := (row 57194551 15 [] block212 block213)
private def block214 : Cache := (row 65003683 19 [3] (row 64946143 22 [15] (row 64930057 16 [1, 5] .nil .nil) (row 64979203 15 [15] .nil .nil)) (row 66572383 16 [] (row 65011447 19 [5, 9] .nil .nil) (row 66576067 21 [5] .nil .nil)))
private def block215 : Cache := (row 71780491 12 [1, 3] (row 69480049 15 [3] (row 67108351 30 [3, 15] .nil .nil) (row 71751571 18 [] .nil .nil)) (row 72272971 15 [1] (row 72056671 22 [11, 19] .nil .nil) (row 72315391 16 [13] .nil .nil)))
private def block107 : Cache := (row 66584449 25 [23] block214 block215)
private def block53 : Cache := (row 64503427 16 [1, 13] block106 block107)
private def block26 : Cache := (row 54053029 15 [] block52 block53)
private def block216 : Cache := (row 73110447 17 [14] (row 73063457 23 [2, 8, 14] (row 72975961 20 [1, 9, 13] (row 72848739 16 [7, 8] .nil .nil) .nil) (row 73073537 20 [] .nil .nil)) (row 74069887 18 [5] (row 74061961 19 [5, 7] .nil .nil) (row 74118019 11 [9] .nil .nil)))
private def block217 : Cache := (row 75401743 18 [3] (row 74907631 16 [5, 11] (row 74903551 18 [] .nil .nil) (row 74907907 13 [] .nil .nil)) (row 75487823 20 [12, 16] (row 75483647 21 [10, 20] .nil .nil) (row 75497251 24 [21] .nil .nil)))
private def block108 : Cache := (row 74125879 14 [3, 7] block216 block217)
private def block218 : Cache := (row 76536631 18 [9] (row 75938761 19 [9] (row 75497467 26 [] .nil .nil) (row 76528513 19 [3, 19] .nil .nil)) (row 86011657 17 [] (row 76545829 23 [3, 15, 19] .nil .nil) (row 86039479 29 [1, 17] .nil .nil)))
private def block219 : Cache := (row 96468233 13 [] (row 93354073 14 [11] (row 92747961 11 [2] .nil .nil) (row 96075043 19 [11] .nil .nil)) (row 99876737 16 [] (row 99856417 20 [] .nil .nil) (row 100126211 15 [2, 10] .nil .nil)))
private def block109 : Cache := (row 86114143 18 [7, 11] block218 block219)
private def block54 : Cache := (row 75497327 17 [2] block108 block109)
private def block220 : Cache := (row 100335583 20 [11] (row 100268101 17 [7] (row 100266031 13 [] .nil .nil) (row 100278271 14 [9] .nil .nil)) (row 100628483 16 [14] (row 100388513 13 [2] .nil .nil) (row 100644861 14 [6] .nil .nil)))
private def block221 : Cache := (row 112713977 14 [2, 14] (row 100663097 22 [8, 12] (row 100662501 20 [1, 3, 15, 18] .nil .nil) (row 109585699 19 [] .nil .nil)) (row 114379831 9 [] (row 113123327 15 [] .nil .nil) (row 114519991 13 [3] .nil .nil)))
private def block110 : Cache := (row 100646911 24 [7] block220 block221)
private def block222 : Cache := (row 129006853 19 [] (row 128958721 15 [1, 5, 13] (row 114819069 20 [13, 17] .nil .nil) (row 128958847 13 [5] .nil .nil)) (row 129891361 21 [13, 17] (row 129852187 24 [] .nil .nil) (row 129950473 11 [3] .nil .nil)))
private def block223 : Cache := (row 143643811 13 [1] (row 133168771 22 [11] (row 133152769 20 [5, 11] .nil .nil) (row 143503777 14 [] .nil .nil)) (row 144571313 13 [12] (row 144227137 13 [] .nil .nil) (row 145951921 19 [11] .nil .nil)))
private def block111 : Cache := (row 130022401 15 [5, 7] block222 block223)
private def block55 : Cache := (row 114800311 19 [1, 17, 19] block110 block111)
private def block27 : Cache := (row 100138817 19 [12, 16] block54 block55)
private def block13 : Cache := (row 72793641 12 [6] block26 block27)
private def block6 : Cache := (row 37453697 17 [2] block12 block13)
private def block224 : Cache := (row 150975647 14 [2] (row 149814153 10 [3] (row 148158391 13 [11] (row 148157473 14 [] .nil .nil) .nil) (row 150862721 24 [] .nil .nil)) (row 151887871 13 [1] (row 150994647 12 [2] .nil .nil) (row 151895047 20 [] .nil .nil)))
private def block225 : Cache := (row 164901809 19 [] (row 153073189 18 [5] (row 153064063 19 [3, 7, 11, 15] .nil .nil) (row 163791049 17 [13] .nil .nil)) (row 170881929 16 [7, 13] (row 170855441 20 [] .nil .nil) (row 172077953 17 [4, 8, 16] .nil .nil)))
private def block112 : Cache := (row 153047683 17 [] block224 block225)
private def block226 : Cache := (row 194838429 16 [9, 12, 15] (row 192127363 19 [11] (row 186146083 14 [] .nil .nil) (row 192413329 17 [1] .nil .nil)) (row 199721089 15 [5] (row 194921743 18 [] .nil .nil) (row 200253377 10 [] .nil .nil)))
private def block227 : Cache := (row 200777791 18 [3] (row 200581207 17 [] (row 200555743 24 [3] .nil .nil) (row 200776643 18 [14] .nil .nil)) (row 200801921 18 [14, 18] (row 200800771 18 [5, 9, 13] .nil .nil) (row 201261061 17 [17] .nil .nil)))
private def block113 : Cache := (row 200277443 19 [4] block226 block227)
private def block56 : Cache := (row 172078957 15 [13] block112 block113)
private def block228 : Cache := (row 216915473 10 [2, 4, 10] (row 215982847 18 [1] (row 201326143 20 [] (row 201325053 24 [2, 12, 23] .nil .nil) .nil) (row 216169763 17 [14] .nil .nil)) (row 226455543 13 [4, 8] (row 219149407 24 [] .nil .nil) (row 229566853 18 [] .nil .nil)))
private def block229 : Cache := (row 257950081 17 [17] (row 246301927 13 [] (row 229637487 13 [] .nil .nil) (row 257917441 24 [9, 15, 17] .nil .nil)) (row 260045791 18 [5, 9, 11, 17] (row 259979263 20 [7, 19] .nil .nil) (row 260046847 21 [] .nil .nil)))
private def block114 : Cache := (row 229600621 22 [1, 5, 15] block228 block229)
private def block230 : Cache := (row 288225129 13 [9, 12] (row 280122163 12 [7] (row 280107953 15 [4, 10] .nil .nil) (row 287000569 17 [7] .nil .nil)) (row 289108433 17 [16] (row 288227327 21 [10] .nil .nil) (row 291903847 13 [5] .nil .nil)))
private def block231 : Cache := (row 301987503 18 [4, 14] (row 301689761 13 [] (row 292297601 13 [] .nil .nil) (row 301934583 18 [18] .nil .nil)) (row 303720121 11 [] (row 301989307 15 [] .nil .nil) (row 303775741 16 [3, 7, 11] .nil .nil)))
private def block115 : Cache := (row 292253827 18 [1] block230 block231)
private def block57 : Cache := (row 266305411 15 [1] block114 block115)
private def block28 : Cache := (row 201325001 18 [2] block56 block57)
private def block232 : Cache := (row 344046631 13 [3] (row 327528589 15 [13] (row 306181783 18 [] (row 306151423 24 [] .nil .nil) .nil) (row 329910673 10 [7] .nil .nil)) (row 384253993 17 [3] (row 344457207 14 [2, 5, 14] .nil .nil) (row 384302371 20 [] .nil .nil)))
private def block233 : Cache := (row 400506563 19 [4, 6, 12] (row 384826291 12 [] (row 384780049 14 [3, 7] .nil .nil) (row 400504843 12 [] .nil .nil)) (row 401208331 14 [5, 11] (row 401162407 11 [1] .nil .nil) (row 401603459 16 [16] .nil .nil)))
private def block116 : Cache := (row 384303103 27 [] block232 block233)
private def block234 : Cache := (row 438345343 24 [] (row 424165843 12 [] (row 402650111 20 [10] .nil .nil) (row 431965693 19 [3, 19] .nil .nil)) (row 459182263 13 [] (row 451282967 16 [6] .nil .nil) (row 519568417 17 [] .nil .nil)))
private def block235 : Cache := (row 532672417 19 [] (row 519962623 16 [3, 11] (row 519958657 12 [1] .nil .nil) (row 520092673 17 [3, 15] .nil .nil)) (row 560214803 14 [] (row 536866807 22 [17] .nil .nil) (row 574295971 18 [] .nil .nil)))
private def block117 : Cache := (row 519825433 12 [7] block234 block235)
private def block58 : Cache := (row 402497551 12 [5, 11] block116 block117)
private def block236 : Cache := (row 578429491 11 [5] (row 578215763 22 [14] (row 576453923 12 [4] .nil .nil) (row 578288561 16 [2] .nil .nil)) (row 593229463 22 [7] (row 578527231 22 [7, 19] .nil .nil) (row 599261183 18 [] .nil .nil)))
private def block237 : Cache := (row 603975159 14 [] (row 603454337 16 [2] (row 603378371 15 [10] .nil .nil) (row 603971551 18 [] .nil .nil)) (row 607551487 13 [] (row 607551103 19 [7] .nil .nil) (row 612366631 16 [] .nil .nil)))
private def block118 : Cache := (row 603319813 15 [] block236 block237)
private def block238 : Cache := (row 768604009 14 [5] (row 743742847 17 [13] (row 688166911 17 [3, 11] .nil .nil) (row 768511651 19 [15, 19] .nil .nil)) (row 802224127 15 [] (row 801105761 16 [10] .nil .nil) (row 802285591 15 [9, 13] .nil .nil)))
private def block239 : Cache := (row 867433393 9 [] (row 805304831 17 [6] (row 805300211 16 [] .nil .nil) (row 863930659 16 [5] .nil .nil)) (row 904997921 11 [] (row 876530929 14 [1] .nil .nil) (row 915113911 16 [5, 15] .nil .nil)))
private def block119 : Cache := (row 805169153 17 [2] block238 block239)
private def block59 : Cache := (row 688162309 15 [9, 13] block118 block119)
private def block29 : Cache := (row 576336643 14 [] block58 block59)
private def block14 : Cache := (row 303792127 12 [] block28 block29)
private def block240 : Cache := (row 1040179177 19 [13] (row 1039135843 18 [] (row 1038999817 15 [] (row 1031669641 13 [1, 3, 7] .nil .nil) .nil) (row 1039786243 15 [] .nil .nil)) (row 1073733343 28 [15] (row 1073602561 15 [1] .nil .nil) (row 1152907113 11 [7] .nil .nil)))
private def block241 : Cache := (row 1167615391 10 [] (row 1156576019 18 [] (row 1156437041 15 [6, 14] .nil .nil) (row 1156842601 11 [11] .nil .nil)) (row 1186007299 23 [19] (row 1185110281 11 [1, 3] .nil .nil) (row 1186458853 13 [3] .nil .nil)))
private def block120 : Cache := (row 1152909309 12 [1, 11] block240 block241)
private def block242 : Cache := (row 1224579073 17 [3] (row 1206907523 14 [2] (row 1206762497 14 [] .nil .nil) (row 1207721987 19 [18] .nil .nil)) (row 1224734359 19 [] (row 1224596353 16 [] .nil .nil) (row 1224734431 16 [] .nil .nil)))
private def block243 : Cache := (row 1604452351 12 [] (row 1537022569 11 [3] (row 1487672611 25 [11] .nil .nil) (row 1604445943 13 [] .nil .nil)) (row 1604842507 18 [] (row 1604640481 12 [] .nil .nil) (row 1610283007 27 [] .nil .nil)))
private def block121 : Cache := (row 1377810103 9 [3] block242 block243)
private def block60 : Cache := (row 1206496933 15 [] block120 block121)
private def block244 : Cache := (row 2080366303 17 [7] (row 2079453283 10 [] (row 2077753897 11 [] (row 1734585521 20 [6] .nil .nil) .nil) (row 2079833983 17 [11] .nil .nil)) (row 2147074051 17 [1] (row 2130702241 14 [] .nil .nil) (row 2147205121 14 [7] .nil .nil)))
private def block245 : Cache := (row 2312872979 16 [8] (row 2298311971 17 [] (row 2147483647 25 [] .nil .nil) (row 2305812027 10 [10] .nil .nil)) (row 2397044609 18 [4] (row 2313801871 13 [7, 11] .nil .nil) (row 2412989263 12 [] .nil .nil)))
private def block122 : Cache := (row 2147477503 24 [15] block244 block245)
private def block246 : Cache := (row 2449454191 18 [1, 13] (row 2449008643 13 [] (row 2448903073 17 [] .nil .nil) (row 2449024951 10 [1] .nil .nil)) (row 2752373047 16 [] (row 2639219983 11 [] .nil .nil) (row 2755362807 12 [] .nil .nil)))
private def block247 : Cache := (row 3209166847 14 [1, 5] (row 3204441953 16 [10, 16] (row 3074400643 17 [] .nil .nil) (row 3208756741 21 [13] .nil .nil)) (row 3209681953 12 [3] (row 3209296267 17 [] .nil .nil) (row 3220695041 14 [] .nil .nil)))
private def block123 : Cache := (row 3074031943 15 [] block246 block247)
private def block61 : Cache := (row 2413293061 15 [3, 11] block122 block123)
private def block30 : Cache := (row 1610600421 11 [7] block60 block61)
private def block248 : Cache := (row 4159168771 19 [3, 7] (row 4155499867 14 [5] (row 3673438213 15 [] (row 3664639639 13 [1] .nil .nil) .nil) (row 4156023049 14 [1] .nil .nil)) (row 4260632449 13 [] (row 4159668223 16 [] .nil .nil) (row 4261379209 17 [1, 11] .nil .nil)))
private def block249 : Cache := (row 4626280913 17 [] (row 4294434817 14 [] (row 4294148101 14 [5, 13] .nil .nil) (row 4595124223 19 [] .nil .nil)) (row 4826581519 13 [] (row 4826001541 14 [5] .nil .nil) (row 4827630091 13 [3, 11] .nil .nil)))
private def block124 : Cache := (row 4261412863 20 [] block248 block249)
private def block250 : Cache := (row 6418333183 14 [] (row 4898909623 14 [] (row 4898413441 14 [] .nil .nil) (row 5954439739 15 [3] .nil .nil)) (row 6440345761 11 [5, 11] (row 6418333693 16 [7] .nil .nil) (row 6440609921 13 [6] .nil .nil)))
private def block251 : Cache := (row 8312038171 13 [3] (row 6909949951 14 [3, 7] (row 6442450941 19 [5, 9, 17] .nil .nil) (row 7013531647 12 [] .nil .nil)) (row 8318329609 21 [] (row 8317330051 12 [] .nil .nil) (row 8522760577 20 [] .nil .nil)))
private def block125 : Cache := (row 6441383939 10 [] block250 block251)
private def block62 : Cache := (row 4897796803 12 [3] block124 block125)
private def block252 : Cache := (row 9487908889 11 [3] (row 8588877823 15 [] (row 8588861443 11 [] .nil .nil) (row 9188746531 13 [11] .nil .nil)) (row 9795640321 12 [] (row 9663471617 15 [6] .nil .nil) (row 9796817539 11 [5] .nil .nil)))
private def block253 : Cache := (row 12882804607 15 [5] (row 12879905251 12 [7, 11] (row 12782157697 11 [] .nil .nil) (row 12882796543 17 [11] .nil .nil)) (row 17176674313 18 [11] (row 16624123903 13 [] .nil .nil) (row 19310537633 13 [6] .nil .nil)))
private def block126 : Cache := (row 12297675139 14 [1, 13] block252 block253)
private def block254 : Cache := (row 33285860863 14 [3] (row 28054125859 14 [11] (row 24595328287 15 [] .nil .nil) (row 28054126519 20 [1, 5] .nil .nil)) (row 49190421283 13 [] (row 38881230721 12 [5] .nil .nil) (row 68718821377 10 [9] .nil .nil)))
private def block255 : Cache := (row 137437511683 11 [3] (row 103058112511 18 [3, 11, 15] (row 78382479361 15 [] .nil .nil) (row 137422045183 14 [3] .nil .nil)) (row 156766306231 12 [1] (row 137437872127 15 [13] .nil .nil) (row 272730423169 17 [] .nil .nil)))
private def block127 : Cache := (row 68718952447 17 [] block254 block255)
private def block63 : Cache := (row 19327352823 9 [] block126 block127)
private def block31 : Cache := (row 8588345347 22 [] block62 block63)
private def block15 : Cache := (row 3619941893 13 [] block30 block31)
private def block7 : Cache := (row 918454269 14 [5] block14 block15)
private def block3 : Cache := (row 146239407 16 [4, 9, 12, 13, 14] block6 block7)
private def block1 : Cache := (row 10121997 17 [2, 9] block2 block3)
def table : Cache := block1
def cached (present : Bool) (s : Node) (lo hi d : Nat) : List Nat :=
  let ok := fun p => !(excluded present).contains p && validShape s.parts p
  let fallback := fun _ : Unit=>scan (lo-1) hi (fun p=>ok p && !excludesComposite p) 128 (2*d)
  if hi+1 < 2*d then [] else
  match lookup d table with
  | some (H,ps) => if hi≤H then ps.filter (fun p=>lo-1 < p && p ≤ hi && ok p) else fallback ()
  | none => fallback ()

def choicesRow (present : Bool) (s : Node) (lo hi : Nat) : List Nat :=
  let all := (Core243Event.products (hi+1) s.openPrimes).flatMap (fun d=>(List.range (s.parts.sum+1)).flatMap
    (fun j=>cached present s lo hi (3^j*d)))
  all.insertionSort (·≤·)

def validate : Cache → Bool
 | .nil => true
 | .node d hi ps l r =>
   (0 < d && ps==scan 0 hi (fun p => !excludesComposite p) 128 (2*d)) && validate l && validate r

theorem lookup_sound (d : Nat) (t : Cache) (yes : validate t=true) {hi ps} :
    lookup d t=some (hi,ps) → 0 < d ∧ ps=scan 0 hi (fun p=> !excludesComposite p) 128 (2*d) := by
  induction t with
  | nil => simp [lookup]
  | node v H qs l r il ir =>
    simp only [validate,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at yes
    unfold lookup
    split <;> rename_i h
    · exact il yes.1.2
    · split <;> rename_i h2
      · exact ir yes.2
      · have eq : v=d := by omega
        rintro e
        cases e
        simpa [←eq] using yes.1.1

theorem scan_filter {lo hi H : Nat} (le : hi  ≤  H) (ok : Nat → Bool) (k z : Nat)
    (pos : 2  ≤  z) :
    scan lo hi (fun p=>ok p && !excludesComposite p) k z =
     (scan 0 H (fun p=> !excludesComposite p) k z).filter (fun p=>lo < p && p  ≤  hi && ok p) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    have pos' : 2 ≤ 2*z := by omega
    have posp : 0 < z-1 := by omega
    by_cases hz : z ≤ hi+1
    · have hzH : z ≤ H+1 := by omega
      have top : z-1 ≤ hi := by omega
      cases he : excludesComposite (z-1) <;> cases ho : ok (z-1) <;> by_cases hl : lo < z-1 <;>
        simp [scan,hz,hzH,posp,he,ho,hl,top,ih _ pos']
    · by_cases hzH : z ≤ H+1
      · have n : ¬z-1 ≤ hi := by omega
        have nz : ¬2*z ≤ hi+1 := by omega
        have stay : scan lo hi (fun p=>ok p && !excludesComposite p) k (2*z)=[] := by
          cases k <;> simp [scan,nz]
        cases he : excludesComposite (z-1) <;>
          simp [scan,hz,hzH,posp,he,n,←ih _ pos',stay]
      · simp [scan,hz,hzH]

theorem cached_eq (valid : validate table=true) (present : Bool) (s : Node) (lo hi d : Nat) :
    cached present s lo hi d=scan (lo-1) hi
      (fun p=>(!(excluded present).contains p && validShape s.parts p) && !excludesComposite p)
      128 (2*d) := by
  let ok := fun p => !(excluded present).contains p && validShape s.parts p
  by_cases outside : hi+1 < 2*d
  · unfold cached
    rw [if_pos outside]
    rw [scan,if_neg (by omega)]
  · unfold cached
    rw [if_neg outside]
    cases h : lookup d table with
    | none => rfl
    | some entry =>
      obtain ⟨H,ps⟩ := entry
      obtain ⟨pos,eq⟩ := lookup_sound d table valid h
      by_cases fit : hi ≤ H
      · simp only [fit,if_true,eq]
        exact (scan_filter (lo:=lo-1) fit ok 128 (2*d) (by omega)).symm
      · simp only [fit,if_false]

private theorem checked_row {d k : Nat} {es : List Nat} {l r : Cache}
    (ok : (0 < d && es.map (fun j => 2^j*d-1) ==
      scan 0 (2^(k+1)*d-2) (fun p => !excludesComposite p) 128 (2*d)) = true)
    (left : validate l = true) (right : validate r = true) : validate (row d k es l r) = true := by
  simp only [row, validate, ok, left, right, Bool.true_and]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified128 : validate block128 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified129 : validate block129 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified64 : validate block64 = true :=
  checked_row (by decide +kernel) verified128 verified129
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified130 : validate block130 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified131 : validate block131 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified65 : validate block65 = true :=
  checked_row (by decide +kernel) verified130 verified131
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified32 : validate block32 = true :=
  checked_row (by decide +kernel) verified64 verified65
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified132 : validate block132 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified133 : validate block133 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified66 : validate block66 = true :=
  checked_row (by decide +kernel) verified132 verified133
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified134 : validate block134 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified135 : validate block135 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified67 : validate block67 = true :=
  checked_row (by decide +kernel) verified134 verified135
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified33 : validate block33 = true :=
  checked_row (by decide +kernel) verified66 verified67
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified16 : validate block16 = true :=
  checked_row (by decide +kernel) verified32 verified33
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified136 : validate block136 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified137 : validate block137 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified68 : validate block68 = true :=
  checked_row (by decide +kernel) verified136 verified137
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified138 : validate block138 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified139 : validate block139 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified69 : validate block69 = true :=
  checked_row (by decide +kernel) verified138 verified139
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified34 : validate block34 = true :=
  checked_row (by decide +kernel) verified68 verified69
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified140 : validate block140 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified141 : validate block141 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified70 : validate block70 = true :=
  checked_row (by decide +kernel) verified140 verified141
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified142 : validate block142 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified143 : validate block143 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified71 : validate block71 = true :=
  checked_row (by decide +kernel) verified142 verified143
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified35 : validate block35 = true :=
  checked_row (by decide +kernel) verified70 verified71
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified17 : validate block17 = true :=
  checked_row (by decide +kernel) verified34 verified35
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified8 : validate block8 = true :=
  checked_row (by decide +kernel) verified16 verified17
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified144 : validate block144 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified145 : validate block145 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified72 : validate block72 = true :=
  checked_row (by decide +kernel) verified144 verified145
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified146 : validate block146 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified147 : validate block147 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified73 : validate block73 = true :=
  checked_row (by decide +kernel) verified146 verified147
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified36 : validate block36 = true :=
  checked_row (by decide +kernel) verified72 verified73
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified148 : validate block148 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified149 : validate block149 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified74 : validate block74 = true :=
  checked_row (by decide +kernel) verified148 verified149
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified150 : validate block150 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified151 : validate block151 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified75 : validate block75 = true :=
  checked_row (by decide +kernel) verified150 verified151
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified37 : validate block37 = true :=
  checked_row (by decide +kernel) verified74 verified75
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified18 : validate block18 = true :=
  checked_row (by decide +kernel) verified36 verified37
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified152 : validate block152 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified153 : validate block153 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified76 : validate block76 = true :=
  checked_row (by decide +kernel) verified152 verified153
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified154 : validate block154 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified155 : validate block155 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified77 : validate block77 = true :=
  checked_row (by decide +kernel) verified154 verified155
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified38 : validate block38 = true :=
  checked_row (by decide +kernel) verified76 verified77
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified156 : validate block156 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified157 : validate block157 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified78 : validate block78 = true :=
  checked_row (by decide +kernel) verified156 verified157
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified158 : validate block158 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified159 : validate block159 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified79 : validate block79 = true :=
  checked_row (by decide +kernel) verified158 verified159
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified39 : validate block39 = true :=
  checked_row (by decide +kernel) verified78 verified79
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified19 : validate block19 = true :=
  checked_row (by decide +kernel) verified38 verified39
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified9 : validate block9 = true :=
  checked_row (by decide +kernel) verified18 verified19
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified4 : validate block4 = true :=
  checked_row (by decide +kernel) verified8 verified9
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified160 : validate block160 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified161 : validate block161 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified80 : validate block80 = true :=
  checked_row (by decide +kernel) verified160 verified161
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified162 : validate block162 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified163 : validate block163 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified81 : validate block81 = true :=
  checked_row (by decide +kernel) verified162 verified163
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified40 : validate block40 = true :=
  checked_row (by decide +kernel) verified80 verified81
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified164 : validate block164 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified165 : validate block165 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified82 : validate block82 = true :=
  checked_row (by decide +kernel) verified164 verified165
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified166 : validate block166 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified167 : validate block167 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified83 : validate block83 = true :=
  checked_row (by decide +kernel) verified166 verified167
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified41 : validate block41 = true :=
  checked_row (by decide +kernel) verified82 verified83
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified20 : validate block20 = true :=
  checked_row (by decide +kernel) verified40 verified41
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified168 : validate block168 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified169 : validate block169 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified84 : validate block84 = true :=
  checked_row (by decide +kernel) verified168 verified169
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified170 : validate block170 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified171 : validate block171 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified85 : validate block85 = true :=
  checked_row (by decide +kernel) verified170 verified171
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified42 : validate block42 = true :=
  checked_row (by decide +kernel) verified84 verified85
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified172 : validate block172 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified173 : validate block173 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified86 : validate block86 = true :=
  checked_row (by decide +kernel) verified172 verified173
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified174 : validate block174 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified175 : validate block175 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified87 : validate block87 = true :=
  checked_row (by decide +kernel) verified174 verified175
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified43 : validate block43 = true :=
  checked_row (by decide +kernel) verified86 verified87
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified21 : validate block21 = true :=
  checked_row (by decide +kernel) verified42 verified43
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified10 : validate block10 = true :=
  checked_row (by decide +kernel) verified20 verified21
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified176 : validate block176 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified177 : validate block177 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified88 : validate block88 = true :=
  checked_row (by decide +kernel) verified176 verified177
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified178 : validate block178 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified179 : validate block179 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified89 : validate block89 = true :=
  checked_row (by decide +kernel) verified178 verified179
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified44 : validate block44 = true :=
  checked_row (by decide +kernel) verified88 verified89
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified180 : validate block180 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified181 : validate block181 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified90 : validate block90 = true :=
  checked_row (by decide +kernel) verified180 verified181
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified182 : validate block182 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified183 : validate block183 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified91 : validate block91 = true :=
  checked_row (by decide +kernel) verified182 verified183
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified45 : validate block45 = true :=
  checked_row (by decide +kernel) verified90 verified91
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified22 : validate block22 = true :=
  checked_row (by decide +kernel) verified44 verified45
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified184 : validate block184 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified185 : validate block185 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified92 : validate block92 = true :=
  checked_row (by decide +kernel) verified184 verified185
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified186 : validate block186 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified187 : validate block187 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified93 : validate block93 = true :=
  checked_row (by decide +kernel) verified186 verified187
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified46 : validate block46 = true :=
  checked_row (by decide +kernel) verified92 verified93
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified188 : validate block188 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified189 : validate block189 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified94 : validate block94 = true :=
  checked_row (by decide +kernel) verified188 verified189
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified190 : validate block190 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified191 : validate block191 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified95 : validate block95 = true :=
  checked_row (by decide +kernel) verified190 verified191
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified47 : validate block47 = true :=
  checked_row (by decide +kernel) verified94 verified95
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified23 : validate block23 = true :=
  checked_row (by decide +kernel) verified46 verified47
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified11 : validate block11 = true :=
  checked_row (by decide +kernel) verified22 verified23
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified5 : validate block5 = true :=
  checked_row (by decide +kernel) verified10 verified11
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified2 : validate block2 = true :=
  checked_row (by decide +kernel) verified4 verified5
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified192 : validate block192 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified193 : validate block193 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified96 : validate block96 = true :=
  checked_row (by decide +kernel) verified192 verified193
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified194 : validate block194 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified195 : validate block195 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified97 : validate block97 = true :=
  checked_row (by decide +kernel) verified194 verified195
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified48 : validate block48 = true :=
  checked_row (by decide +kernel) verified96 verified97
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified196 : validate block196 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified197 : validate block197 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified98 : validate block98 = true :=
  checked_row (by decide +kernel) verified196 verified197
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified198 : validate block198 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified199 : validate block199 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified99 : validate block99 = true :=
  checked_row (by decide +kernel) verified198 verified199
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified49 : validate block49 = true :=
  checked_row (by decide +kernel) verified98 verified99
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified24 : validate block24 = true :=
  checked_row (by decide +kernel) verified48 verified49
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified200 : validate block200 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified201 : validate block201 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified100 : validate block100 = true :=
  checked_row (by decide +kernel) verified200 verified201
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified202 : validate block202 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified203 : validate block203 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified101 : validate block101 = true :=
  checked_row (by decide +kernel) verified202 verified203
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified50 : validate block50 = true :=
  checked_row (by decide +kernel) verified100 verified101
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified204 : validate block204 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified205 : validate block205 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified102 : validate block102 = true :=
  checked_row (by decide +kernel) verified204 verified205
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified206 : validate block206 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified207 : validate block207 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified103 : validate block103 = true :=
  checked_row (by decide +kernel) verified206 verified207
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified51 : validate block51 = true :=
  checked_row (by decide +kernel) verified102 verified103
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified25 : validate block25 = true :=
  checked_row (by decide +kernel) verified50 verified51
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified12 : validate block12 = true :=
  checked_row (by decide +kernel) verified24 verified25
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified208 : validate block208 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified209 : validate block209 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified104 : validate block104 = true :=
  checked_row (by decide +kernel) verified208 verified209
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified210 : validate block210 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified211 : validate block211 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified105 : validate block105 = true :=
  checked_row (by decide +kernel) verified210 verified211
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified52 : validate block52 = true :=
  checked_row (by decide +kernel) verified104 verified105
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified212 : validate block212 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified213 : validate block213 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified106 : validate block106 = true :=
  checked_row (by decide +kernel) verified212 verified213
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified214 : validate block214 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified215 : validate block215 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified107 : validate block107 = true :=
  checked_row (by decide +kernel) verified214 verified215
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified53 : validate block53 = true :=
  checked_row (by decide +kernel) verified106 verified107
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified26 : validate block26 = true :=
  checked_row (by decide +kernel) verified52 verified53
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified216 : validate block216 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified217 : validate block217 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified108 : validate block108 = true :=
  checked_row (by decide +kernel) verified216 verified217
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified218 : validate block218 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified219 : validate block219 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified109 : validate block109 = true :=
  checked_row (by decide +kernel) verified218 verified219
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified54 : validate block54 = true :=
  checked_row (by decide +kernel) verified108 verified109
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified220 : validate block220 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified221 : validate block221 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified110 : validate block110 = true :=
  checked_row (by decide +kernel) verified220 verified221
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified222 : validate block222 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified223 : validate block223 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified111 : validate block111 = true :=
  checked_row (by decide +kernel) verified222 verified223
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified55 : validate block55 = true :=
  checked_row (by decide +kernel) verified110 verified111
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified27 : validate block27 = true :=
  checked_row (by decide +kernel) verified54 verified55
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified13 : validate block13 = true :=
  checked_row (by decide +kernel) verified26 verified27
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified6 : validate block6 = true :=
  checked_row (by decide +kernel) verified12 verified13
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified224 : validate block224 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified225 : validate block225 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified112 : validate block112 = true :=
  checked_row (by decide +kernel) verified224 verified225
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified226 : validate block226 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified227 : validate block227 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified113 : validate block113 = true :=
  checked_row (by decide +kernel) verified226 verified227
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified56 : validate block56 = true :=
  checked_row (by decide +kernel) verified112 verified113
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified228 : validate block228 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified229 : validate block229 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified114 : validate block114 = true :=
  checked_row (by decide +kernel) verified228 verified229
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified230 : validate block230 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified231 : validate block231 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified115 : validate block115 = true :=
  checked_row (by decide +kernel) verified230 verified231
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified57 : validate block57 = true :=
  checked_row (by decide +kernel) verified114 verified115
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified28 : validate block28 = true :=
  checked_row (by decide +kernel) verified56 verified57
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified232 : validate block232 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified233 : validate block233 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified116 : validate block116 = true :=
  checked_row (by decide +kernel) verified232 verified233
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified234 : validate block234 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified235 : validate block235 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified117 : validate block117 = true :=
  checked_row (by decide +kernel) verified234 verified235
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified58 : validate block58 = true :=
  checked_row (by decide +kernel) verified116 verified117
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified236 : validate block236 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified237 : validate block237 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified118 : validate block118 = true :=
  checked_row (by decide +kernel) verified236 verified237
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified238 : validate block238 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified239 : validate block239 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified119 : validate block119 = true :=
  checked_row (by decide +kernel) verified238 verified239
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified59 : validate block59 = true :=
  checked_row (by decide +kernel) verified118 verified119
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified29 : validate block29 = true :=
  checked_row (by decide +kernel) verified58 verified59
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified14 : validate block14 = true :=
  checked_row (by decide +kernel) verified28 verified29
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified240 : validate block240 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified241 : validate block241 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified120 : validate block120 = true :=
  checked_row (by decide +kernel) verified240 verified241
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified242 : validate block242 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified243 : validate block243 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified121 : validate block121 = true :=
  checked_row (by decide +kernel) verified242 verified243
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified60 : validate block60 = true :=
  checked_row (by decide +kernel) verified120 verified121
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified244 : validate block244 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified245 : validate block245 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified122 : validate block122 = true :=
  checked_row (by decide +kernel) verified244 verified245
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified246 : validate block246 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified247 : validate block247 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified123 : validate block123 = true :=
  checked_row (by decide +kernel) verified246 verified247
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified61 : validate block61 = true :=
  checked_row (by decide +kernel) verified122 verified123
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified30 : validate block30 = true :=
  checked_row (by decide +kernel) verified60 verified61
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified248 : validate block248 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified249 : validate block249 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified124 : validate block124 = true :=
  checked_row (by decide +kernel) verified248 verified249
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified250 : validate block250 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified251 : validate block251 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified125 : validate block125 = true :=
  checked_row (by decide +kernel) verified250 verified251
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified62 : validate block62 = true :=
  checked_row (by decide +kernel) verified124 verified125
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified252 : validate block252 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified253 : validate block253 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified126 : validate block126 = true :=
  checked_row (by decide +kernel) verified252 verified253
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified254 : validate block254 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified255 : validate block255 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified127 : validate block127 = true :=
  checked_row (by decide +kernel) verified254 verified255
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified63 : validate block63 = true :=
  checked_row (by decide +kernel) verified126 verified127
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified31 : validate block31 = true :=
  checked_row (by decide +kernel) verified62 verified63
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified15 : validate block15 = true :=
  checked_row (by decide +kernel) verified30 verified31
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified7 : validate block7 = true :=
  checked_row (by decide +kernel) verified14 verified15
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified3 : validate block3 = true :=
  checked_row (by decide +kernel) verified6 verified7
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified1 : validate block1 = true :=
  checked_row (by decide +kernel) verified2 verified3
theorem all_checked : validate table = true := verified1
namespace Fast
open Core243Event

def window (lo hi : Nat) (ps : List Nat) : List Nat :=
  ps.filter (fun p=>lo-1<p && p≤hi)

def rowShape (parts : List Nat) (d : Nat) : Bool :=
  match parts with
  | [] => d%3!=0
  | _::_ => validShape parts (2*d-1)

def row (present : Bool) (s : Node) (lo hi d : Nat) : List Nat :=
  if hi+1<2*d then [] else
  if d=0 then cached present s lo hi d else
  let shape := rowShape s.parts d
  if !shape then [] else
  let fixedOK := fun p=> !(excluded present).contains p
  let fallback := fun (_ : Unit) =>
    if 661<lo then scan (lo-1) hi (fun p=> !excludesComposite p) 128 (2*d)
    else scan (lo-1) hi (fun p=> fixedOK p && !excludesComposite p) 128 (2*d)
  match lookup d table with
  | some (H,ps) =>
    if hi≤H then
      if 661<lo then window lo hi ps
      else ps.filter (fun p=>lo-1<p && p≤hi && fixedOK p)
    else fallback ()
  | none => fallback ()

def walk (emitRow : Nat → List Nat) (H : Nat) : List Nat → Nat → List Nat
  | [],d => emitRow d
  | c::cs,d =>
    let left := walk emitRow H cs d
    let z := c*d
    if z≤H then left ++ walk emitRow H cs z else left

private theorem val_double (k n : Nat) : valuation 3 k (2*n)=valuation 3 k n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [valuation]
    by_cases e : n%3=0
    · have f : (2*n)%3=0 := by omega
      simp only [e,f,if_pos,show 2*n/3=2*(n/3) by omega,ih]
    · have f : (2*n)%3≠0 := by omega
      simp only [e,f,if_false]

private theorem shape_double (parts : List Nat) (z : Nat) :
    validShape parts (2*z-1) = validShape parts (z-1) := by
  by_cases h : z=0
  · simp [h]
  · simp only [validShape,Nat.sub_add_cancel (by omega : 1≤2*z),Nat.sub_add_cancel (by omega : 1≤z),val_double]

private theorem row_shape {lo hi z k : Nat} {test : Nat → Bool} {p : Nat}
    (parts : List Nat) (mem : p∈scan lo hi test k z) :
    validShape parts p = validShape parts (z-1) := by
  induction k generalizing z with
  | zero => simp [scan] at mem
  | succ k ih =>
    rw [scan] at mem
    split at mem
    · dsimp only at mem
      split at mem
      · rcases List.mem_cons.mp mem with h | h
        · rw [h]
        · exact (ih h).trans (shape_double _ _)
      · exact (ih mem).trans (shape_double _ _)
    · simp at mem

private theorem far_fixed (present : Bool) {p : Nat} (large : 661<p) :
    (excluded present).contains p = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have hm := List.contains_iff_mem.mp h
  have all : ((excluded present).all (fun r => decide (r≤661)))=true := by
    cases present <;> decide
  have hs := of_decide_eq_true (List.all_eq_true.mp all p hm)
  omega

private theorem shape_at (d : Nat) (pos : d≠0) (parts : List Nat) :
    rowShape parts d = validShape parts (2*d-1) := by
  unfold rowShape
  cases parts with
  | cons => rfl
  | nil =>
    simp only [validShape,Nat.sub_add_cancel (by omega : 1≤2*d),val_double]
    change (d%3!=0)=(valuation 3 (127+1) d == 0 || ([] : List Nat).contains (valuation 3 (127+1) d))
    rw [valuation]
    by_cases e : d%3=0 <;> simp [e]

private theorem filter_rows (present : Bool) (parts : List Nat) (lo hi H k z : Nat)
    (shape : validShape parts (z-1)=true) :
    let ps := scan 0 H (fun p=> !excludesComposite p) k z
    (if 661<lo then window lo hi ps else ps.filter (fun p=>lo-1<p && p≤hi && !(excluded present).contains p)) =
    ps.filter (fun p=>lo-1<p && p≤hi && ((!(excluded present).contains p) && validShape parts p)) := by
  dsimp only
  split
  · rename_i far
    unfold window
    apply List.filter_congr
    intro p hp
    rw [row_shape parts hp,shape]
    by_cases le : lo-1<p
    · rw [far_fixed present (by omega : 661<p)]
      simp
    · simp [le]
  · apply List.filter_congr
    intro p hp
    rw [row_shape parts hp,shape]
    simp

private theorem no_rows (present : Bool) (parts : List Nat) (lo hi H k z : Nat)
    (shape : validShape parts (z-1)=false) :
    (scan 0 H (fun p=> !excludesComposite p) k z).filter
      (fun p=>lo-1<p && p≤hi && ((!(excluded present).contains p) && validShape parts p))=[] := by
  apply List.filter_eq_nil_iff.mpr
  intro p hp
  simp [row_shape parts hp,shape]

private theorem fallback (present : Bool) (parts : List Nat) (lo hi d : Nat) (pos : 0<d)
    (shape : validShape parts (2*d-1)=true) :
    (if 661<lo then scan (lo-1) hi (fun p=> !excludesComposite p) 128 (2*d)
    else scan (lo-1) hi (fun p=> !(excluded present).contains p && !excludesComposite p) 128 (2*d)) =
    scan (lo-1) hi (fun p=> (!(excluded present).contains p && validShape parts p) && !excludesComposite p) 128 (2*d) := by
  rw [scan_filter (lo:=lo-1) (H:=hi) le_rfl (fun p=> !(excluded present).contains p && validShape parts p) 128 (2*d) (by omega)]
  rw [← filter_rows present parts lo hi hi 128 (2*d) shape]
  split
  · simpa only [window,Bool.and_true,Bool.true_and] using
      (scan_filter (lo:=lo-1) (H:=hi) le_rfl (fun _=>true) 128 (2*d) (by omega))
  · exact scan_filter (lo:=lo-1) (H:=hi) le_rfl (fun p=> !(excluded present).contains p) 128 (2*d) (by omega)

theorem row_eq (present : Bool) (s : Node) (lo hi d : Nat) :
    row present s lo hi d=cached present s lo hi d := by
  unfold row
  by_cases out : hi+1<2*d
  · simp only [out,if_true,cached]
  simp only [out,if_false]
  by_cases zd : d=0
  · simp [zd]
  rw [if_neg zd,shape_at d zd s.parts]
  cases hs : validShape s.parts (2*d-1) with
  | false =>
    simp only [Bool.not_false,if_true]
    rw [cached_eq all_checked,scan_filter (lo:=lo-1) (H:=hi) le_rfl _ 128 (2*d) (by omega)]
    exact (no_rows present s.parts lo hi hi 128 (2*d) hs).symm
  | true =>
    simp only [Bool.not_true,Bool.false_eq_true,if_false]
    cases h : lookup d table with
    | none => rw [cached_eq all_checked]; exact fallback present s.parts lo hi d (by omega) hs
    | some ent =>
      obtain ⟨H,ps⟩ := ent
      by_cases inside : hi≤H
      · have he := (lookup_sound d table all_checked h).2
        simp only [inside,if_true,cached,out,if_false,h]
        rw [he]
        exact filter_rows present s.parts lo hi H 128 (2*d) hs
      · simp only [inside,if_false]
        rw [cached_eq all_checked]
        exact fallback present s.parts lo hi d (by omega) hs

private theorem products_pos {U : Nat} {xs : List Nat} (positive : ∀c∈xs,0<c) {u : Nat} (mem : u∈products U xs) : 0<u := by
  induction xs generalizing u with
  | nil =>
    by_cases hu : 1≤U
    · simp [products,hu] at mem
      omega
    · simp [products,hu] at mem
  | cons c cs ih =>
    rw [products,List.mem_append] at mem
    have tail : ∀r∈cs,0<r := fun r hr=>positive r (List.mem_cons_of_mem _ hr)
    rcases mem with left|right
    · exact ih tail left
    · obtain ⟨v,hv,eq⟩ := List.mem_map.mp (List.mem_filter.mp right).1
      rw [←eq]
      exact Nat.mul_pos (positive c (by simp)) (ih tail hv)

private theorem flat_filter {α β : Type} (xs : List α) (check : α → Bool) (f : α → List β)
    (empty : ∀x,check x=false → f x=[]) :
    (xs.filter check).flatMap f=xs.flatMap f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : check x <;> simp [h,ih,empty]

private theorem walk_eq (emitRow : Nat → List Nat) (H U : Nat) (upper : H≤U) (up : 0<U)
    (dead : ∀k,H<k → emitRow k=[]) (xs : List Nat) (positive : ∀c∈xs,0<c)
    (d : Nat) (dpos : 0<d) :
    walk emitRow H xs d=(products U xs).flatMap (fun u=>emitRow (d*u)) := by
  induction xs generalizing d with
  | nil => simp [walk,products,show 1≤U by omega]
  | cons c cs ih =>
    have tail : ∀r∈cs,0<r := fun r hr=>positive r (List.mem_cons_of_mem _ hr)
    have cp := positive c (by simp)
    rw [walk,products,List.flatMap_append,ih tail d dpos]
    have ignored (x : Nat) (no : decide (x≤U)=false) : emitRow (d*x)=[] := by
      apply dead
      have big := of_decide_eq_false no
      have le : x≤d*x := by simpa only [one_mul] using Nat.mul_le_mul_right x (show 1≤d by omega)
      omega
    rw [flat_filter _ _ _ ignored,List.flatMap_map]
    by_cases yes : c*d≤H
    · rw [if_pos yes,ih tail (c*d) (Nat.mul_pos cp dpos)]
      simp only [Nat.mul_left_comm,Nat.mul_comm]
    · rw [if_neg yes]
      have empty : (products U cs).flatMap (fun x=>emitRow (d*(c*x)))=[] := by
        apply List.flatMap_eq_nil_iff.mpr
        intro x hx
        apply dead
        have xp := products_pos tail hx
        have le := Nat.mul_le_mul_left (c*d) (show 1≤x by omega)
        calc
          H < c*d := Nat.lt_of_not_ge yes
          _ ≤ (c*d)*x := by simpa only [mul_one] using le
          _ = d*(c*x) := by ac_rfl
      rw [empty,List.append_nil]

def emit (present : Bool) (s : Node) (lo hi d : Nat) : List Nat :=
  match s.parts with
  | [] => row present s lo hi d
  | _::_ => (List.range (s.parts.sum+1)).flatMap (fun j=>row present s lo hi (3^j*d))

private theorem emit_eq (present : Bool) (s : Node) (lo hi d : Nat) :
    emit present s lo hi d=(List.range (s.parts.sum+1)).flatMap (fun j=>cached present s lo hi (3^j*d)) := by
  unfold emit
  cases hp : s.parts with
  | nil => simp [row_eq]
  | cons j js => simp only [row_eq]

private theorem emit_dead (present : Bool) (s : Node) (lo hi d : Nat) (large : (hi+1)/2<d) :
    emit present s lo hi d=[] := by
  have out : hi+1<2*d := by omega
  unfold emit
  split
  · simp only [row,out,if_true]
  · apply List.flatMap_eq_nil_iff.mpr
    intro x _
    have positive : 1≤3^x := Nat.one_le_pow x 3 (by decide)
    have le : d≤3^x*d := by simpa only [one_mul] using Nat.mul_le_mul_right d positive
    simp only [row,show hi+1<2*(3^x*d) by omega,if_true]

def choices (present : Bool) (s : Node) (lo hi : Nat) : List Nat :=
  if s.openPrimes.contains 0 then choicesRow present s lo hi else
  (walk (emit present s lo hi) ((hi+1)/2) s.openPrimes 1).insertionSort (·≤·)

theorem choices_eq (present : Bool) (s : Node) (lo hi : Nat) :
    choices present s lo hi=choicesRow present s lo hi := by
  unfold choices
  split
  · rfl
  · rename_i h
    have positive : ∀r∈s.openPrimes,0<r := by
      intro r hr
      by_contra! no
      have eq : r=0 := by omega
      exact h (List.contains_iff_mem.mpr (eq ▸ hr))
    rw [walk_eq _ _ (hi+1) (by omega) (by omega) (emit_dead _ _ _ _) _ positive 1 (by decide)]
    simp only [one_mul,choicesRow,emit_eq]

end Fast


end RowCache
def tableChoices (present : Bool) (s : Node) (lo hi : Nat) : List Nat :=
  RowCache.Fast.choices present s lo hi

theorem tableChoices_correct (present : Bool) (s : Node) (lo hi : Nat) :
    tableChoices present s lo hi=choicesReference present s lo hi := by
  rw [←baseline_eq_reference]
  simp only [tableChoices,RowCache.Fast.choices_eq,RowCache.choicesRow,baseline,RowCache.cached_eq RowCache.all_checked]

end

end OMA.ElevenCensusReplay

namespace OMA.ElevenGuidedFullChunks
open ElevenCensusReplay ElevenParentRapid.GuidedFull
theorem samePool (side : Bool) (s : Node) (lo hi : Nat) :
    tableChoices side s lo hi = choicesWith hints side s lo hi := by
  rw [tableChoices_correct]
  rfl

abbrev rowGood (side : Bool) (x : Box) (rs : List Box) :=
  checkWith tableChoices side (rs.map Prod.fst) x.1.1 x.1.2 x.2 = true

def giveRows {side : Bool} (x : Box) (rs : List (Ticket side))
    (ok : rowGood side x (rs.map Subtype.val)) : Ticket side :=
  give x rs (useExact samePool ok)
end OMA.ElevenGuidedFullChunks

/- Short prefix codes store subtree shapes. The verified enumerator checks the reconstructed trees. -/
namespace PP77Packing
open OMA.ElevenGuidedFullChunks

private def readCount (b : ℕ) : ℕ × ℕ :=
  if b%2=0 then (0,b/2) else
  if b%4=1 then (1,b/4) else
  if b%8=3 then (2,b/8) else
  ((b/8)%32,b/256)

private def readScale (b : ℕ) : ℕ × ℕ := (2^(b%8),b/8)

private def decode : ℕ → ℕ → List Tree → List Tree
  | 0, _, stack => stack
  | fuel+1, b, stack =>
      let (n,tail) := readCount b
      if n=31 then decode fuel (tail/256) (.ref (tail%256)::stack) else
      let (scale,rest) := readScale tail
      decode fuel rest (.step scale true [] (stack.take n)::stack.drop n)

def unpack (fuel bits : ℕ) : Tree := (decode fuel bits []).headD (.ref 0)
end PP77Packing

namespace PP77TwoOneOne
open Finset OMA.ElevenCensusReplay OMA.ElevenPartitionBridge OMA.ElevenReplaySound
open OMA.ElevenGuidedFullChunks

theorem profile_counts {S : Finset ℕ} (total : ∑ p ∈ S,cost p = 4)
    (small : ∀ p ∈ S, cost p ≤ 2) (two : count S 2 = 1) (j : ℕ) (hj : 0 < j) :
    ([1,1,2] : List ℕ).count j = count S j := by
  have high (k : ℕ) (hk : 2 < k) : count S k = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨inS,e⟩ := Finset.mem_filter.mp hp
    have h := small p inS
    omega
  have sum := (partition_value S (fun p hp => (small p hp).trans (by decide))).trans total
  change count S 1 + 2*count S 2 + 3*count S 3 + 4*count S 4 + 5*count S 5 = 4 at sum
  rw [two, high 3 (by decide), high 4 (by decide), high 5 (by decide)] at sum
  have one : count S 1 = 2 := by omega
  by_cases h1 : j=1
  · subst j; rw [one]; decide
  by_cases h2 : j=2
  · subst j; rw [two]; decide
  rw [high j (by omega)]
  simp [Ne.symm h1,Ne.symm h2]

theorem realize_profile {a : ℕ} {S : Finset ℕ} (s : Node)
    (parts : s.parts = [1,1,2]) (den : s.denominator = denominator 4 s.openPrimes.toFinset)
    (nd : s.openPrimes.Nodup)
    (slots : ∀ q ∈ s.openPrimes.toFinset, q.Prime ∧ 5 ≤ q ∧ q < s.first)
    (sf : 2 ≤ s.first)
    (pr : ∀ p ∈ S,s.first ≤ p ∧ p.Prime ∧ 5 ≤ p ∧ p ∉ (excluded true).toFinset)
    (bal : (2^a+1)*2^s.twos*(∏ p∈S,(p+1)) = 2^(a+1)*s.denominator*(∏ p∈S,p))
    (no : ∀ p∈S, ¬257∣p+1) (total : ∑ p ∈ S,cost p = 4)
    (small : ∀ p ∈ S, cost p ≤ 2) (two : count S 2 = 1) : Realizes true a s S := by
  have sum : s.parts.sum=4 := by rw [parts]; decide
  have disj : Disjoint s.openPrimes.toFinset S := by
    apply Finset.disjoint_left.mpr
    intro p slot hp
    exact (not_lt_of_ge (pr p hp).1) (slots p slot).2.2
  have state : State a s.twos 4 s.openPrimes.toFinset S :=
    ⟨fun q h=>⟨(slots q h).1,(slots q h).2.1⟩,fun q h=>⟨(pr q h).2.1,(pr q h).2.2.1⟩,
     disj,no,total,by simpa only [←den] using bal⟩
  refine ⟨sum.symm ▸ state,?_,nd,?_,?_,sum ▸ (by decide : 4≤5),fun q h=>(pr q h).1,?_,sf⟩
  · simpa only [sum] using den
  · rw [parts]; decide
  · rw [parts]; exact profile_counts total small two
  · exact Finset.disjoint_left.mpr (fun {q} old h => (pr q h).2.2.2 old)

def residual73 : Node := ⟨[23,31,73],[1,1,2],1083504033,31,74⟩


private theorem first_pair {S : Finset Nat} (p q : Nat) (hp : p∈S) (hq : q∈S.erase p)
    (le : p≤q) (least : ∀x∈S.erase p,q≤x) : S.filter (·≤q)={p,q} := by
  ext x
  constructor
  · intro hx
    obtain ⟨mem,small⟩:=Finset.mem_filter.mp hx
    by_cases eq : x=p
    · simp [eq]
    · have lo:=least x (Finset.mem_erase.mpr ⟨eq,mem⟩)
      simp [show x=q by omega]
  · intro hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact Finset.mem_filter.mpr ⟨hp,le⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hq,le_rfl⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem classify_minima
    (c137 : Closed true (80,after residual73 137))
    (c191 : Closed true (80,after residual73 191))
    (c367 : Closed true (80,after residual73 367))
    (c383 : Closed true (80,after residual73 383))
    (cc1103 : Closed true (79,after (after residual73 127) 1103))
    (cc1487 : Closed true (79,after (after residual73 127) 1487))
    (cc2207 : Closed true (79,after (after residual73 127) 2207))
    (cc2851 : Closed true (79,after (after residual73 127) 2851))
    (cc3967 : Closed true (79,after (after residual73 127) 3967))
    (cc4463 : Closed true (79,after (after residual73 127) 4463)) : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1_H3_R1_H4_R1.H1 := by
  intro a S ha pr bal no total small two
  have real : Realizes true a residual73 S := by
    apply realize_profile _ rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    · intro q h
      obtain ⟨low,prime,_,free⟩ := pr q h
      exact ⟨low,prime,by omega,fun bad => free
        ((show (excluded true).toFinset ⊆ ({3,5,7,11,17,19,37,43,67,83,257,331,661}:Finset ℕ) by decide) bad)⟩
    · exact bal
    · exact no
    · exact total
    · exact small
    · exact two
  obtain ⟨p,mem,hp,least,short⟩ := OMA.Eleven283Prefix.next_in_prefix
    (C:=1777) (n:=5) (rich:=true) (codes:=[]) real ha
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
  have ls : (choices true residual73 (floor residual73) 1777).take 5 = [127,137,191,367,383] := by decide +kernel
  rw [ls] at mem
  have next := after_realizes real hp least short
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl
  · let state:=after residual73 127
    obtain ⟨q,sec,hq,nextLeast,shortQ⟩ := OMA.Eleven283Prefix.next_in_prefix
      (C:=29834) (n:=10) (rich:=true) (codes:=[]) next ha
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
    have items : (choices true state (floor state) 29834).take 10 = [991,1103,1151,1471,1487,1523,2207,2851,3967,4463] := by decide +kernel
    rw [items] at sec
    have finalState := after_realizes next hq nextLeast shortQ
    have cut := first_pair 127 q hp hq (least _ (Finset.mem_of_mem_erase hq)) nextLeast
    simp only [List.mem_cons,List.not_mem_nil,or_false] at sec
    rcases sec with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨991,by decide,cut⟩
    · exact (close cc1103 a _ ha finalState).elim
    · exact ⟨1151,by decide,cut⟩
    · exact ⟨1471,by decide,cut⟩
    · exact (close cc1487 a _ ha finalState).elim
    · exact ⟨1523,by decide,cut⟩
    · exact (close cc2207 a _ ha finalState).elim
    · exact (close cc2851 a _ ha finalState).elim
    · exact (close cc3967 a _ ha finalState).elim
    · exact (close cc4463 a _ ha finalState).elim
  · exact (close c137 a _ ha next).elim
  · exact (close c191 a _ ha next).elim
  · exact (close c367 a _ ha next).elim
  · exact (close c383 a _ ha next).elim
end PP77TwoOneOne

namespace PP77TwoOneOne
open OMA.ElevenGuidedFullChunks OMA.ElevenCensusReplay

private def box0 : Box := ((80,⟨[31, 73, 137],[1, 2],2151305109,32,138⟩),PP77Packing.unpack 356 0x9391f03e10c082416c165840ad8a618062012080652cb6e121023e1094209865a2842084c5281618647c323e584188fb607d08212816104496c50858a528142445a7196452942100c10ba97d0860289ccc52a1f0c24a1a3f60904b2c214c1a687c21429160542da2d0294a140cb23e10284250a816496a24ad0d11254c930028434924a0490948214a1690c250b601940a0450911f2ca5486ac544e9b6045004e0100a3043410ca9424c0f961c5b0cb048686450294b204940fa750a418b0d32209442509490ad91f4c0f8060832a60052850b05e47c24128361284b0004428491225249084b054)
private def box1 : Box := ((75,⟨[31, 73, 191, 1151, 8191, 70457],[],73788289234817500897,67,70458⟩),PP77Packing.unpack 277 0x49d1396c7f0fa1f094214d0829428508f849a09b485a405d592c54ca5a5211f4ca9295a0502a5b04961024965b6d82605b512a052840ac47c97a14345096d2c00b14806d0ca524914292814b1592704e12804a050c04893a653002a48a12a4928c52958b2d34e2194a4922852504a6d249654291425294a892965d525054a4b0950a100cad91f2cb620b34210948a12696591148b8581f23e5049264456969842121284242859607c328160012c02081422a5218)
private def box2 : Box := ((76,⟨[31, 191, 367, 1151, 8191, 9343],[1],147575445110563073811,68,9344⟩),PP77Packing.unpack 422 0x9f93f2ae93ca9082d8a05f1152089c8f84ac59500a498604450063e87ca0440152247e52a4a1020a4a85a14b487cb23e9a311f42a6a6142294ac12942100a001605095250295687c30594112d449508fa2f6c0241006c84a158a023f2429100120311f8c8f904a4504948b6811143094210423e47c8fa1401240d6c8a10247e5801411392f63e454100020b165202a2747c02858011270c210b21111021065020cb0942050a112725f5c012f242940250cdc9a52816529589328148250841f2204852106a588f92723e58524452443e4412932f84f004449cb2c8b00022003ec7c000008f800011f883050488f9525952149150a94d2c90a1532a40898f86502821f26ed62842447ca92094809bd01604c00440047c8082892)
private def box3 : Box := ((77,⟨[31, 73, 191, 367, 1151, 8191],[1],1153056565671744021,61,8192⟩),PP77Packing.unpack 399 0x13f23e49c2504d25958f81004112885ca2007fa3723e10b164094c8fa00141a196045626f87caa047c80344bc9393724e19021fa6a6405049158000000a047c3022cb220491f0002a274911f028691524c9cb0b012f42c42724e8000c7c13429480a459140b2da80452294a81443e49c9ba2746924744e902a0425006ca4c59140897b65c408f800221f23e00092813644008d682111f2a41a12921f6a1111f043e85028016487d2450924a1094a128212430d9140893a601683e8581149a847ca92c0028089a4ad007c2859647c82818601045b2621432968450401ff4f710d1245684a449c8f951299652d90a45292314a9484a0884996162a46db335a92ca124cb23e40058014b0c925940a96a0)
private def box4 : Box := ((78,⟨[73, 191, 367, 991],[1, 2],35187858233469,46,992⟩),PP77Packing.unpack 312 0x9ba3f6a3472c3284a450811270a04b104c1a90425e90a403280422586885085021049c979370c9f801600d9240b06914a0502294a5800425440c002047c0b283016047d08888a12814a09296049827284250860a0504026e49cb0284a052c8fa0060287d801a92cb20968210921f2028ca584a41229601203e5aa60014423e92ca050e1430423e410c450425e191f840023e59608010083649c8982c087d241029031f096011080c383e900c18b0b6082030c8f90103414a524c88f81612801421294a500a0685294a12ca0540)
private def box5 : Box := ((76,⟨[23, 73, 191, 383, 991, 16381],[2],4611821981025533301,63,16382⟩),PP77Packing.unpack 419 0x26e47c241965865898548a102225e1940a5804e49094a58004a548112f2a430294b2c0218284b007c2c162db43ed044ec54846d43f4c588b54b6904825a0c2449ca5294a08194b2c8214284290c0102452a04a52858a94c4a1262d1924d93726e012c08a50c825081652c0a562c80898fb276c82a047e0a0001a00c8a500a1321f6d254c8893965a6182248a890e247d002502b521424e5023e49c252c148f80011f2000222c8808a50484b496092e20a16ea092c21113a1f8d48fa609395254940a04487d244419149212832784e447c8f95113865b10141b0ca85044d12105a11127294b20c2a4a45820261814b05284b20a94a508168502ca84c52da12d247d32949209a4120c509647c25029408a5282d3444)
private def box6 : Box := ((75,⟨[23, 31, 73, 191, 383, 4603, 8191, 131071],[],4835731379769126340539307,83,131072⟩),PP77Packing.unpack 322 0x19fa24b04e583115a52442d2589365b2f0000023e981f208682422447c979659014117848a4cbc8802596058d0948385a50aad8582c4852ca08c4be17c65d30400f94b016423e400cfc025004f498132690c90610223ec45223e04d228224723e99150209225e87ca05020c3295b00804109b0825f44c92063e924091650067e012b06504d304203ed20aa60329211f0249140a0b2b1234a810d01f0d323e529025a542b488250812532db00ca0b23e5294a085c24a985e9685095320921f4cb094a1462d29815a50a4b4582a5b2a351a90c3458)
private def box7 : Box := ((73,⟨[73, 191, 1471, 8191, 63463, 98047],[2],2417889040305850780926039,82,98048⟩),PP77Packing.unpack 311 0x89d9b92f04c9294c8132a41111f03ed91f4e920c8994a0596d2842348f94a0592014a509004917a06122912f44e87d32c43e07cb4280134ad44a8518fa3f2c88a3911f42027e124cb514814a25c4b0083265a4911488fa00010011659690a10222261b83e4140f934a370b08dc9a582db2c002091ad02ca9a20924a9022868804bd25a4112923e496936289a654848a807d0a0847cb481f4965028100508801258652970ac5495247c002528051139211500f91f02d93812f2881656816205004a4252900164502b63530c0828d4)
private def box8 : Box := ((72,⟨[23, 31, 191, 3061, 9343, 131071, 524287, 1048447],[2],649038399177600785431910132083323,110,1048448⟩),PP77Packing.unpack 314 0x2476be07db49142c049921600d02ce8bd3804801025a189c9791248a123e580140a5814120984a4529164404dcb24e49ca582420012b04917951247c0121000a604520a10500020996440087c249cb4d2ca0528550f910560a964a48a7a272cb23ed0d4284a5a0cb4a40a52c8a162c8a059647d8a580165914224582cb8952d4841645c2cb294b442802400825066c000a00982659100003226522cb281412506968c47db084a51a13520549413448316401968584210e1508b23f814915296850a184443e85489421a24)
private def box9 : Box := ((73,⟨[23, 31, 191, 3061, 8191, 9343, 131071, 524287],[2],5070617329882891584861014330619,103,524288⟩),PP77Packing.unpack 267 0x12392724e56d2012491f42b647c09012016281421294118b6a4256b2510fd4b44bd8f92652b4a47d10a8508334a12c040a99050a449ca01409654c3228078a12d3023e10816508142010840b23f5a326850a294a0504c8fc685091f2a114a1852940b42e35207d0b2b140a52c02544c93e2f291588fc5149a5048588f84a0994a12d142508060a19604858632d219609240c8b0f624281223f1c1659600949117292c032b48a948442801fe8dc24580024)
private def box10 : Box := ((75,⟨[23, 31, 191, 3061, 8191, 9343],[2],73787897235094506747,67,9344⟩),PP77Packing.unpack 423 0x48e8dc00a5028e000cfd34a2401320910000403850a01001f0c088f96828049bc8f850a12825e87c21229615814a454fb2042cb2c3020964b428425a40a1009261a4a509528818508b0cb2cb2c0a101b34ad0c25242c3094a04122b049ac59c34c29a1412648580340938480fa4810208d0d190f91f084a418104a124a40329211f42c0092b602044e5284bc8dca9204ca82852e2520c2c9209210650851032c292095216200ff444849091b23e90c065022c521e0ca508812724e549c93960508420450244e07c032a00144880013a2f23e12c11f43e10a14a5d02d31412164c2562285900001385825809650914250821692cb02842285294a50b1513944611f02205e19493940b06900448b90525e452202442)
private def box11 : Box := ((74,⟨[23, 73, 191, 7933, 8191, 48991],[2],2361295724202485420661,72,48992⟩),PP77Packing.unpack 313 0x12f6a699612a1659114030a601222a521224ec7d9391f03ec522ca90fb00413814c15201950f9061484204982831f2d3484a18c4969a425294218c484a5904252c061860c191689296113c84a180b1518fa2723e87c93904a47c0024404bca94bd97a372c02124a6d86b26a087ca05914a08893952509100210242586d0923e012a42029659011f00091101525223e085282607c34494a050c8f927000000240a41f48610a5022a521a47d303e196d2a4828594a500a04a5296404144c43085310244ca5244a534865694a94964085a42)
private def box12 : Box := ((76,⟨[23, 73, 191, 1531, 7933],[2],9008911926061911,54,7934⟩),PP77Packing.unpack 425 0x7d1b95f85e129605200c00889f840210917040300223e59659048b059220421083712822728485244543e19658418a506b48b4cb2cb2940a500284a01802c24012960288bc9252848ac96200044e45860956c8f8204205023e87c32914a5223e520859289a16009a16594a185280654c0f9004212683161965a60014b165840b2d24201292142449d0f82f2c284120ca1283402591f8a327c4cb2a4a48b2c881a441429400f97c922a6920840a41424e52842849d9391f2950139408a80041081692814913811f2c2500b213272c2500b11f23e899002142828052c8f804a522850b047c88a524c0f860052c2010283150b4cb22da5296d04814a0194b4ca512d1410a852a007fa11f4a536a5a12a24ac845965494024542)
private def box13 : Box := ((77,⟨[73, 191, 1531, 2851],[2],140768106266079,48,2852⟩),PP77Packing.unpack 308 0x939707c93901402447d32c93d1610d600993231f083488824d86041242948ad2942849c8fa4132cad48858b852a2689c0938142d4d30a4a10094a59114290524849125a40a144a60991f008882689c9f927028111f00904a92c9013864001281600f8040b40d1272ca03022c9391006000d22a4289089d93953522db0a4a096c0a120916052c0a1886834a41212848b2c0a508242522da18041510f96981f0c02050c250814118a8594a90b1490ac5b647ca18618304484a10a652821522540d8a529421086990502504)
private def box14 : Box := ((77,⟨[23, 31, 73, 191, 3061],[2],70385746266387,47,3062⟩),PP77Packing.unpack 265 0x24e87d0f904032c1a01044e12c8f801f628214a5a20c912194256a040b28647c089294814a12942162c909b9270841b008052102c8a1223e5094250a84a902a60925284a4404bc03fe0f91f0c0fc40b002c8a16e942007c0a5244850a52b25adc86904fc8f87709c9394a0d2815ba3e90481040821281272cb00682658011f02814a058da1a045a12090114245b6920940b6852d0e412703e01242cb20a060c995210852504a424454423e52a4288484052)
private def box15 : Box := ((78,⟨[23, 73, 191, 383, 991],[2],281534825775321,49,992⟩),PP77Packing.unpack 395 0x12723e49c25a0060506c2412942502849089792f8c241a24ad91227204e00085c958216c4f19408fd609c209e408f806d833696820501130c10b24a41a07c2009489c360c16529525821652cb00b24b042806524965a520102850258a0b11f8c3040d3852823164401fe87e1392703e591f0e0813a64bd00018a04851681342452924b200c82910a4ad09d0f8609220950a50e06194a12804a12822618420414c3e07c32c4b0091532c02502ca09482499303e012a27094030864045964452297082164e21491424584d8f91f0960c986563e5b158013994a832e290a418f95001324e5294a5086cac928174a49087121804245485132a42528688544b65484b2103494a1280)
private def box16 : Box := ((78,⟨[31, 73, 191, 383, 1471],[2],563254928714097,50,1472⟩),PP77Packing.unpack 314 0x132c8f91f44e4bc3026cb63e40964c26997126ca50942303e59117a5640ca9242a6510ca9242c8fb1f2a401298b12f8286502cb2cb0023e0009847d0fa58f91f204a11f204a2424454486852954a1929600144c14b52cb4da4580152129168b22b24302c3007f91f4c0f86523e49c82d050c0241536291410a94850a4522f343e581fab1fc4e05482b165b114a9162d12d6d48a96091614694a96ca052d8a14a403291f0c8fa4929b2214b029052591f69141a07d290224a5a1c4225294310a90924a854ca5442c036814a52502943494a54c)
private def box17 : Box := ((78,⟨[23, 31, 73, 191, 1531],[2],35204370314877,46,1532⟩),PP77Packing.unpack 239 0x113807f80ff9605fe9a689ca59610c825e0868a10a4b00cc2c1b143007cad950836c652023e50d4b23e01058001f89408a5285245842a425292372c258111f42443e814095a92c292c0025c412049d30c9394a12c00a50b0000518fa1649c97f274e92528e2d8240b4a0102524929618ac14a438b0040952522850a45a650942520c0921914a5094a094cb09272805a850a14252c11f22244a16a9858a509052d6)
private def box18 : Box := ((79,⟨[23, 31, 73, 191, 383],[2],8806841169561,44,384⟩),PP77Packing.unpack 293 0x65e51ca010c3020b02703e5a1610848b29142012222c25294210c142d487c08326864d22c20162c2108601680696925a5481430812007f8272db04ca8d801430222ca7b68548427063e444181300ff92f08480fc0529940b1024d28991f002c892102a42a5443e52901f0c08a0c1443e49d025084925a4b009214a5294a407c0a52c0a22705e47c02818901f24494a1821650d1612829612c4b00295a94a21692c300282428d094a528051b487189179311f090483022cb2a583022d12142960a1802ff03ff)
private def box19 : Box := ((80,⟨[23, 31, 73, 191],[1, 2],68983090101,37,192⟩),PP77Packing.unpack 190 0x27e4dc03fc9f9276916419148b4c302952584a128005292b43002a425a2d53f0901f2804a05223e010094221282272d02487c8f8050b295a929265120a211f03e1804b452c8a852224a1150252a42c03fe12c258140a50916991f0b1618658285110a45402c00a59690284ca12284a542c8880bfd032094a12942441848a522)
private def box20 : Box := ((76,⟨[73, 733, 743, 1531],[2],140788269875961,48,1532⟩),PP77Packing.unpack 324 0x93b2723e0122c210c210095a8109618085893950b2cb1228165968a119074c181342194190fa1f2c30c802c584a528483002cb028524196050a14a047ca5a6522a865904201084254842502cb2cb0c8b09430128620188112201f2e0a09484a0c194b10c898b2c0f80513b2724e500824a5024000b10114289c0d292814a859687c1796549400832294214a2530940245a14a5483e1858a92901f0084205a4c302960160954b03e19314b0cb2b14a98514a52944a52c1f0c112090462952c991f484a502cb4942c50494a128493f0050304412)
private def box21 : Box := ((69,⟨[73, 383, 733, 4603, 7927, 131071, 524221, 524287],[1],20769208039219210577742882504951849,115,524288⟩),PP77Packing.unpack 406 0x68ed1c88f84130925369041237496102811f02904b0ca9242a0131158b2d3185244e924e580269a1f02c100a047cb000228211f2cb0028111014a18a2687c9783016922840089a907c8fa50b006e4a52911f428168a90a03724e54911f25ec59508a05a142052c44ac12816d96405b140b128112728e12a2534481f0c088b493d287c1344e452822764e000105811f0004242824a52c0a0cdc939650228448f942980490b2a014b058362648991f223e900923136591488893941a5223e5a032688447ca5009688081138365296b23e01028498a00929647c0012502842762d10a0044454861259160445280121f296194930b45ec9d380946094416222b64a166c08fb65023e49ca384005228624)
private def box22 : Box := ((71,⟨[73, 383, 733, 4603, 7927, 131071, 262111],[1],19807135842012864794764805757,95,262112⟩),PP77Packing.unpack 348 0x13f2842990401b4ca8584323e50086a012810614c8252c2504295232a16503e47c9a412948a085e532095ac596991f03e87c24584d20494814b506a50a102ca14a5215117807fb6900f9381f093121f296882902c90a491940a9222849979276e300a4a1dd707c3028498f81688981408830a508b028503e4e07d9090f96082984310992148a5cb619600102930274c93931f45e89cb291f228143524a408b03e5a060445228508a8586885a410b446a5b02c24b291483169271a6452848b4291f000242b62128150a195ad0a2141f296594100bc952092b4a2d696db70962914294c808a1222)
private def box23 : Box := ((71,⟨[383, 733, 4603, 7927, 8191, 131071, 149503],[1],1267653051109696045037879282187,101,149504⟩),PP77Packing.unpack 241 0x97a4723e852c02122f008fb24b422b64923e40142be5a1f668843e4bd0f820321f28164896c002492ca050841256625f849d0f80000011f22a00e5e9840a054934b4283e52816c54463ec9c2447c020087c8fd31244499a29290226524cb22022867e14cb091641091c363e102a4088b24e12805890b2a4a10022708110011f2801492122002b259a8496d0ac523e9a4a19124ad120c11f49692c140b2d380ad66)
private def box24 : Box := ((75,⟨[73, 383, 733, 991, 4603],[1],72076653815244501,57,4604⟩),PP77Packing.unpack 404 0x8f9364fd9b9609226e49c03020006e54a608b02840080207cb2294248018202548f84212024a647c281804b8909524582410f969840f91f622a520d000d8a050925a58311f23e81a202247e01fe504e87f0fa11f46e47c8a45914088f914252811610b042c581f284a1921201f294a1a3114a102cb0c182450926584201091412580065a1f08014a496a1163509649049538c343e580460184a102942094814b4d838a12948b85a6240f97320815ad0c214a1285007fca5696195320804a54b48a9084b080482852953294a10958a529421294a1693658624e1404e19149324e59502810d3682402160d0a044994a1cc82c40c52263e444445c04a447d34ca92a50308508b43f04991588b220)
private def box25 : Box := ((70,⟨[73, 733, 991, 12241, 524287, 1048447],[1, 2],2475881446043271850181935209,92,1048448⟩),PP77Packing.unpack 255 0x48e97d0f921f6d48109258062f2480025248bc8f81480000f864405804009794825043e9a50b449d9a902243f1821148a5a74528015324949382a170d28142045848a4455c8fc4113a488a526914b17b649ca0000581342f2c8f800490b2b14245a6991409b120624e1964052811648004bc0a90912743e4108142c05220814302936412ca14814a109c00b0208d3008034b0043e4448447cb23e18342018a0b0223e182001408ba0)
private def box26 : Box := ((71,⟨[73, 733, 991, 8191, 12241, 524287],[1, 2],19342842246236995980569577,85,524288⟩),PP77Packing.unpack 182 0x57c8f9350a449c8f811420c92e012723e0da2222812f2420400ff47e91d324c898fb11f24f4492202228488f8058a047ca520023e0c1a6984a092860445840a0582e0a447c3a60049140a045223e90222965910627245e4bd256b0493222223e58402c4050835212200824b0c0813a4829a1248fb11f4c1100a48d0)
private def box27 : Box := ((68,⟨[73, 733, 6121, 16381, 73727, 131071, 524287, 2029567],[1],42535315659938313049536237795008482827,126,2029568⟩),PP77Packing.unpack 331 0x9ba27260294b0814130d32c9290a14a18d023ec47ca52c250941681a96903e40492c28102858a5285adb4109796894a4210a69821419391f0816440580240a594a14023f07c8a5294a0d82c0f94b2c2454494ac981f04ca0508324a1083140a5094a54841323e8bc97a152d224e4dd32d908921986c180c208a05294092445226e524c2858241139272d2044584820508d6a23656911664529408f814b42a16040992745e4120911f423e0c520263e492910014a45a4b20481694d13968508125a5023e499011641452d2da6597104c41013002f05925294a16)
private def box28 : Box := ((69,⟨[73, 733, 991, 6121, 16381, 73727, 131071, 524287],[1],20769207332893601557421071418116971,115,524288⟩),PP77Packing.unpack 319 0x11ba4fa3e87d8f9530280650491532e2614b583278503e47ca0b6c291f2822744ecc9022291532485427e4492912f69368502ca001179276d1b927063e800d00880202d2904da85b60052e14b2a24a85b43042023e5862800144b481222f2f1a919111f23e9911645240ca144a4c32851125485310f9252124a424c926cb28294249285888f97054962c49eb88e5816400040001047c97a1601911272f16900c88a98430042c1143412d21647ca4441447c0fa1fe44e010811f222022603e580250fa04a90821412528007f94b92d3222848252a4a908)
private def box29 : Box := ((72,⟨[73, 733, 6121, 8191, 17837],[1],36894559591448155173,66,17838⟩),PP77Packing.unpack 283 0x93a2726e50b680596d96591408acd816450814b0065e185a4487d302a14302948b48bc93814a182da5163e87c93a2200016400096c0b449430224e1295214942c523e41a408a102940b062ca12a4a080149659420052848a1281647c8f901520986569114b28152028c7c32c536c169a114a12943885a4b6a410a522b121f086520911f43e5020911f40ca4484d2850932d050b4c8f8424586c41a694a124c329650804a1095303e00450a3050a548510f91f22a4250824a50046)
private def box30 : Box := ((72,⟨[73, 733, 991, 8191, 12241],[1, 2],36893614082052379671,66,12242⟩),PP77Packing.unpack 262 0x97c938068010871607e2000049c808f9421296888003fc9ba06c5005e59500b2c232094008f9605290016000908148b0a27802d2012408127080165494a052483e502c008f960107c8fb11f2826102022db452a400a59021f0c3024811f0d9794a054d111065202c13816000821280599796484dc800f93742840938001408891794b0292116000058604180040f91f22c00800211081142108248f965022cb02c001093a6994a0900921692948a104)
private def box31 : Box := ((73,⟨[73, 733, 991, 6121, 8191],[1, 2],18448314009986325951,65,8192⟩),PP77Packing.unpack 318 0x1b807f92726ecde29b658420050848323ed0023e1204814a403fe90c0f9272c8a847d0a529126d9114125094a247c03296c52d169081424182952500e061b1f292608145284b24911f4a6492c10ad6829528c9c91791f2628058a07c8b25e5a2f23e0005620022911016580014a500a6d28170ad2815244129428885065e4bc0f804b526948f93f4c092492664e4290a087ca595218fa4b0b142d05a088492590249289911126c52202ff229687ca087cb8805a184a09204e522c0bac00b4196105496850904a52b403294300084252850294a48a142)
private def box32 : Box := ((73,⟨[733, 991, 6121, 9343],[1, 2],288259245104135751,59,9344⟩),PP77Packing.unpack 267 0x164dd13837a906cc0129115278c834926a452c15245684250940009791f23e47c030281114a50a04a418e8ad094201292723e94814a18000024e8bea48c162900011f000025e07ca1285329412c996447ca05202ca4d0a101f094a52c10a523e994258114a981400108fa2745e5940a52e0250a9652d0a0449ca50d699127090001361649508fa1f2927c20c05a859493801143000da50940ac18562914a1629520c45023e40405a1f2952449204824142102)
private def box33 : Box := ((70,⟨[733, 3061, 7927, 9343, 131071, 262111],[1, 2],39614233668935611113949467987,96,262112⟩),PP77Packing.unpack 348 0xa381f095240c4fd1fa37290121f25e41b40a089c010800298260a8594204452801f2a150b444dca7a1488f816502044e51aa96924cbc8a20808a4091d0a089c0130444e852622c0b28026154831f262028294011b9652a2262164c42c47f34d0f811f28102408b224b618b29498a8c9223e50868900a0584a050494b000914763e52c21f442814910f947603e0449284a0168021f2b1110050a0994a0590165b65848216202852744e4de2596d028720452c8a52878a59461f02cb0682692c332580400a0a1096a1b3127296c52a6001910001605042a40a4450911f4284a10b14a12000)
private def box34 : Box := ((74,⟨[73, 733, 991, 3061, 6143],[2],2306322133723807281,62,6144⟩),PP77Packing.unpack 331 0x12703e459436a4110897a1f2ca47c0fe621225ec9da929052528591219644d0bd386a48a98914b494a96914a8dc68f9488f904a45009605223e51449512db1f4924a182c90b23e58040b22842529043e1949259141b49425291242580601249659148a92ca0902a4a94c030629161b49300ca09049272c898fa1f0ca0924dac09243e899692a5309a85284a892cb29650e02824b450dad2c3262da585294a50b0592594a012896c8d4eb484b6c10a5290710d13b274496a088f8150a09c4a5468142c4586926e2b425022c0f916522ca928489908b284a0520)
private def box35 : Box := ((74,⟨[73, 733, 3061, 7927],[1, 2],9009400847590197,54,7928⟩),PP77Packing.unpack 315 0xb07c1f92f00223e929140012387584a85a272c125491652093102430c88a1084a9405e89d0b04494143016094a1229007fb2f27e9294b2f2608b28610b2d25960526290647d30b140b2c98a9022d8a185290444e49c256913650868c58a500a585a4528d088b2200a22233723e591f291614b1536294a450f4b094a8542942929690a52b1274968582a4b0a04a50c152596191014245696520a2c891024591016841c69a1f2811026005043e47e324e44401180016d92401245481408f9647c25263e52942124202294322824a140)
private def box36 : Box := ((76,⟨[73, 383, 733, 991, 1151],[1],18023078110220817,55,1152⟩),PP77Packing.unpack 424 0x22f023e94b5830c8f91140ad6a42122c8a16a15323e8592723e9a641122c258694b2a29424da84a0d0cb4c882529439252c8a1694a904c4b084a50a051216486194a142d2050a48803fcb686583743e4fd17b787ca5281647d32c08a4922cb20282620508a12687d2540b2252582a24a44bc8b63e5852052064a169244845e9a50a942dbad24452249604592762cb404494a045495250b24b4c226969165b488a85a28c3e49d0a5914132cb0ca528048a126a52454624e87ca5422cb428211f0da9222d308815a5a4a052a14a858849616914a89494a847c38d3220c000a05023e142a50b0d0f9488244c5a410a84524e92cb2960a492e8a45b150256a42014952512cb4d2902e29a412852d24a52a68122a152816)
private def box37 : Box := ((70,⟨[73, 733, 1151, 3967, 131071, 391711],[1],9671439453590554383494703,84,391712⟩),PP77Packing.unpack 371 0x44e91c9f84a549403294301246e47d25801659428a08fa264bc93800012f402c0000888a58a5250294a407cb42a5125a1605026d8fb1f23e001023e49228488a5814125b6325e0c7c1121023e45284012514a991590a5424e447d20058509059a0a50db00247e492a2746e47c010b6811f028409a2084529259b8d205948a4541a1f8921f23e502c0a0454958a454444e848520025e192f290650022c0244524cb002927a3e8148c8a4c7c9a500002814a52482647d1300927228324a102d245a284a12a43e450a1026194a012c8b0594a412d30b4a005264e49cb62b15a5023e50294a9628326984a052a1f22c2084594a492a02d2902)
private def box38 : Box := ((69,⟨[73, 733, 3061, 7933, 8191, 131071, 524287, 1178623],[1],664614078301329046007903731110873327,120,1178624⟩),PP77Packing.unpack 143 0x47e89c8f804341643e499001274c00210c2402502cac508410a791f6c08ac087cb2c8ac04bc9a096f11252d4289916920223f0da294a210c12f28227203e194040a1025196548022cb49272cb0002c0088a108158b4c8b694a4405089042)
private def box39 : Box := ((70,⟨[73, 733, 1151, 3061, 7933, 8191, 131071, 524287],[1],649037736515263771328997647685999,110,524288⟩),PP77Packing.unpack 359 0x99d27c3f4ee50f109b81fc24e87c93807432024a23e488044047db046940a4d804811938014092595009fa69b440080080802812824f8002202220000043e0928604409295098a04c581114aa59113257c9e509127809508f801113f0066268034f4427e52848080a0045245e5222002663e000004444c502c120b694210663e47cb04c013811f00c08a0005ea482ea844947c8fb52528578591492509430528420f948b8c92d91f229605052b31007f91f22c30c0212815b0db1f2ca44ccd94b20811692a0a11f0ca4902d258052c448986812d8b452b4a49b04a52c8f91f20294236962084509116520)
private def box40 : Box := ((71,⟨[73, 733, 1151, 3061, 7933, 8191, 131071],[1],1237943600576142020170245777,91,131072⟩),PP77Packing.unpack 249 0x93c03fc979482585808b62c828908525a04288be245a4832144da0108142407d0fa41290d05b0c91a052225e47ca122d48a889c1281904a1094254914a529216052225e91d3494088f8151021282472c30d14034b2c83420942d027e0050e64e410814919088a5022c8a1082b260047f34094247ca41629692b531150009b91f4811f02a26010c9e0f94002489d38447db2c8f84a44992354008925422d250226a4b04c54)
private def box41 : Box := ((73,⟨[73, 733, 1151, 3967, 6121],[1],1153031352232570023,61,6122⟩),PP77Packing.unpack 376 0x164fc978491fa4a1266e568608d8270c0132b1272c81880a5901600810d8829280011f84950252a12740d29a14b102e113430942c07d9025022c08a920ca5022843409db02812725e89e888a847c82445080006c10f8249b4125248508f965d01435940a89d6184882104858a529012723e194212e2050024e12a14b0194301c412140ca05284a12894a1800ffc3ed91f0d32d4a52844362942128316528114292c8a50960122cba940247c8fa64824592148a1294b887c8f91f2b240a50840b2d02c5cc2d2d262a1659650c210c6050091490a4018152d2840b23e49ea9023ec7c08f868a884528413286260050914b2a0b54a94a48a8122)
private def box42 : Box := ((71,⟨[73, 733, 4603, 6121, 8191, 253951],[1],2417861502709230007362237,82,253952⟩),PP77Packing.unpack 363 0x27b2722c38f82004a05a27283e4122c0089322c00b02c252848211965294ad40a26181f022943280069b0c30229269940b20c28414a525265e4fc8b002a34a0c7c193804ab30022881165000851fa3e49c0b000004c890f91002372a6258232723e49c0800a050940808a5814a04fd9b9140a05811f02801659060122816c9c9f921f082409130db2404ca92c035080588b026c892508488f9048a04592419b837003e16a42d248031649c80010a05209604100c110fc435048601281f20b49212941a1960f85250002923370cb0c56c40921c24a100021f44e1280408f940a88440500d2850c16d2944a59148a144)
private def box43 : Box := ((71,⟨[73, 733, 4603, 8191, 379501],[1],590298987431069694447,70,379502⟩),PP77Packing.unpack 189 0x89c0f81f2ca15b368120d0366d024508652948a52861303e07c088210824210814b084302286140841093c6112942089c30d18204bd93800023f4ca9018141139140b2931618648151508fa65087051209800268dc30284e4502a1588918a504cb0c024805968540944b29647c0300a054a4b8840285b5a94c20058)
private def box44 : Box := ((72,⟨[31, 73, 733, 4603, 6121, 8191],[1],295150271446011751197,69,8192⟩),PP77Packing.unpack 382 0x115ea3a11f2c00802164ae8bd0f84008f800409394020d91f2810014810932c30286a5210494a5068e010094b2085032cb02496450a48e52ca44c7da902c1608400400c580011101240a122c212ca0328514a4969041f26e000000047c0823443e45280654294a52b007fa3f0ca1b6c010939692d30c0025c047d0f94a102c0021049701a01465e8dc888fa498f8210216502d104a499605480164c88dc247e249c036c8212042c21062a65f93c0002d23e90940009780000000011f202ca047c0000088f9104a5624ed9011f0a314080a948544c0f85a100c8a10284132ca1222d328284a803fe52e25b6019114a12865492ca9084090fc4b4594a546a)
private def box45 : Box := ((73,⟨[31, 73, 733, 4603, 6121],[1],36033484488586467,56,6122⟩),PP77Packing.unpack 265 0x8bc03fc9381f0a26452028508f901f429411a4008dc9b85210a65e1094a012942d0864502c8893c4254823744e012485363e800928404b8484447c08a000120914113a4b2968450902723e542cb2494142807ca5096944b4a089c2007ca5094a48410850a928111f23e50811f46294a1048165960186814b922a0488fb14a05494a05869ec9210294a5e85b08f8425c23e194245090652c825294a0c52c308058a5086012940a184a90242cad2d0a09220)
private def box46 : Box := ((67,⟨[73, 733, 1151, 6121, 24571, 131071, 253951, 524221],[],41538561045840767192702434334573053,116,524222⟩),PP77Packing.unpack 329 0x9a2724e5a50a9694a009ea16c5221950ac12a1371d418f842900941a500a2525a911f04ed0c348fa658168052b22f4c93942458114a010841252c22f289428126c8f8001642447cb442285ab28161836c4162c350a5942da104ad4d205848c8fb410fa4a5aa425280649c93959a85288610f806d01084a506cb2c240c7ca529211530904921444d363f563e51960162a60122ca47c80f84a01222859249a9698240a142878fc16d8a52cd4924b2c21022a2618124245291f0c23152522a5a51896994b4c300a0528a52958a902cb294a102890ca5842c122)
private def box47 : Box := ((69,⟨[31, 733, 1151, 6121, 8191, 24571, 131071, 149503],[],162260486276358248617090174507033,108,149504⟩),PP77Packing.unpack 352 0x93c2743e12a142596164a42128152d62e82549c0f9412584ad0d14a56d111f292641a4b2811f03e584242c89694b0892ca504c8f81f28412c896b4b0892958a92a11f2d0a9284a522cb481420295a95205b6845942502942452d252cb24c024a129411394893a612083612cb0936180060549028112f4c2502831f0c4b0c09ad02c0a184212486c025028116a195284d91f05e1a148b20b416ac9284b0905132d02528171a59248b4d3443e1294a508043284b28042502942968420520e34a5482712a6b0d30cb2da58624a0c529508fc434c3024a48b2814a162d98a50b1160d4294a58)
private def box48 : Box := ((72,⟨[31, 73, 733, 1151, 6121, 6143, 8191],[],151125167878504639433069,78,8192⟩),PP77Packing.unpack 391 0x5937296190342a5c1410b00ac8821284913a1f84e942e8bc1942128306529502047d0fd1f2c10a01223f19429062a12428991faca9b58b28710205c248512d2942892a42449c03fc0f91f43f07c8f948a9a0316528316568142d87c8f95a92c153028142847da924a6092285285a508b12a4007fcb4c0fb654cb522db468488b2294a87cb0094a098503442a40a594b688052502694a5a4b4a9294a502a65a532da9042a3159932cb4c939272ca0452912726ca487d08ad2c80a58248a14803e5c4ad004c8f94a1000d49214d0a04d491f629482c526865222c4a162a75a61a61629490a5829612560a05132c0f96591f0222d45a5029712d12902850ca56a61824024812)
private def box49 : Box := ((72,⟨[31, 733, 1151, 6121, 8191, 9343],[1],9445849559174395042959,74,9344⟩),PP77Packing.unpack 396 0x9922f25e49e9793f4db284924d3d1386047c10f84088118b0850f821f8220094204bea50806122842991f281429028142044447c0b22043e9209742522e2849244da88524e0f911f03e01209061209052c90284a522695254e098a84991512d0491f2a61c44c00a12948b2da12924a052a311f43e4bcb222914a45c20023e84415005e591f28492528235354b48a52952d0b11f43e87e13a645a64e5915329159b6b2620f91f06c343e1486005a270043e9022c81214c010a500828169324826d0944965c52942c9243e92cb0a14a5285360294a94a2652b14a5285088b4d080a05a6892042a1162a9486528424c49c9395a1323e99647d0882a092c00a0528242844449d0a84520)
private def box50 : Box := ((74,⟨[73, 733, 1151, 3061, 3967],[1],576609862634193243,60,3968⟩),PP77Packing.unpack 342 0x9ba4b2d020529524584a54600ff22e9f80ffa3f43e5a1f08641091648088a3942904228c8fb1f28014250200c12f24fc9860847ca01914a122422db0023e4c049c8a8088b69272ca108444502cb028448b6a1402c594a528420c54a42122c30803532c30680a06a586d620912f4cb22811f422812f48f09da414822509796052ca52a040b2c0a80106a4080f942014084e904c03449225f4bd2c58103011f23e10502028002272d2049d411021288528489917a652a49a502cb0e10245a6225218580a5290104a5683e484591f65f19482418281492049029269281f22cb8c88120c9a)
private def box51 : Box := ((74,⟨[31, 73, 733, 3061, 4603],[1],18019685675471847,55,4604⟩),PP77Packing.unpack 304 0x10f807f960bd1391f4cb004c0a5425f47c322834280d2ca50847c8f94a5094a949140a0c592d3444941b2914280bca1960050847214942926d25821042c918654a629425a23e49f8a584808240980490f965916108148245869b2508329409323e47cb22ca5249050309424892d828c90e1699272a1f8d24512c0b8291269094803492489134840b294a4489286a89c0a10840a14814a5081272d1bc523723e191f08111158a12296d0266e49c0ac45481658053442d1a52a41290a4110000a0801da9618295b10852)
private def box52 : Box := ((69,⟨[733, 1531, 4603, 7933, 8191, 9343, 131071, 524287],[1],166154056820313199577421335290841667,118,524288⟩),PP77Packing.unpack 348 0x8dd0f91f2db29169c14a508114a902cac52e14b087cac8549164544964509699600144942499654b1f22cb68148a5d654860ad660d329175054c521a0b689d0b4d11a96916da61024ca08d6c5a4948488b2295324d1391221641850a09a65950a542cb4084b04581f29432a4b202b534082835a8992f45e9c12f249e996047c00093b1227009000111f43e580160d4594924d4b4a047cb63e49801605094a502ab41252b12f08911f2d11f2c82422a49ba41182411fa1408b0c880b0c8812008809c88924449094a1043e87cb452842522c2c92222c880b4293647ca184db0e16444922)
private def box53 : Box := ((73,⟨[73, 733, 1531, 4603, 7933],[1],2306401079719323291,62,7934⟩),PP77Packing.unpack 321 0x1689c1fa5762ca596005069122f2203e50841408fa684dc9238600447c90a5224e5831410b049c08891b200a65e444509142488819164c51d1f0d2498392cb294b2c0965b408fa0150a122a4a929007fa429294a186410e2684d2018789179491bb03723e5524ed0008410b202000a26e400047ca8fd303e005024e4005802412447c1113821011f84914a092940801208045494a5284a5a142089d252d1331121f4858b24e804409801141139534ca4144c0a047d32cb4484a0452926185294b294a01294132850a1029689c93a22140889248450)
private def box54 : Box := ((75,⟨[73, 733, 1151, 1531, 3967],[1],288399117835004853,59,3968⟩),PP77Packing.unpack 404 0x89c0f81f23e19249308410a5064e5c4925c6452284a1948a049d25b11605490608c47cb48453482430ca522942032d1259640528c2da191410b8a3521428607c8a52a2cb6849a122b5a1294a529311f6ca59659048a52d08a5295a45a1f2ca5044da1943094b49022841252964543e44908b759647ca10a14a12942412695252c5a25a140b2cb2e8a16894ac8801fe47c8f91f69619647c292815bab2e465490402528483096540958b2c8a52804a14941290a16800b0000ca94c34c300c47d363e48908365e5b082152452942447c0f927296c9e25b4a052d252854cb028216dab4ac52c24a5493656c93b4088b09b14913204925b02c0208591f00b78182aa5250684a52814ac814)
private def box55 : Box := ((77,⟨[73, 383, 733, 991],[1, 2],140927630748903,48,992⟩),PP77Packing.unpack 424 0x8f807fa1f25e49d97a612209421386584a52a1418248847c88809b92f23e45020c080f91f202812f06e5886502813f0209032400808900b0002296194b6068051300871320c109782f0c245284a0591f023e807c00008979272222224e52911f29528529100114125a488a596010a140b22a15a128510fa42850961111f2a4245b211317129788217a1f26e49b4411f8168dc98000294224e4fca004012a24a52b400b850005e10c908f8140109792700c00000b280010042001943441c0421224e47c80a18520126801224c8a403fe05fec7c303e591f0c9b8404308002700970a911201294a1048058a548498a928124250971d140252c0fa140a4509400ffc13fcb2c303e07e17911f0a4b66460a0011420a440520c250a4baa1106129525420)
private def box56 : Box := ((77,⟨[31, 73, 383, 733, 1151],[1],563789527161297,50,1152⟩),PP77Packing.unpack 383 0x49ca92a5a90cad696812644ecbc03fc8f906581f0ca14840a1495281906450b16596d0971024548211f23e47c82100b44285284b047db4965486045b687c9250c92525b412894c8f900529044f019206501295a450d03084212c00285a607db08700f850b26a96581152012cb02904a542a82a515807fd0f81f02ff629630a5a18016d4ca528265281f4a1488b2ca8129412195411f03ff294b2cb2c820591f23e12e2c1494082122d0a5904a92914a1284205284a4909521a2a1692cb491618140250b40245a1f6a659711f4cb4960456a48ac47d24412c824d8a114a92448502529534848f94082c52ca98650a40baa240ac5294a56a432604ff2849b052a42c52)
private def box57 : Box := ((75,⟨[73, 367, 743, 1151, 3061],[],18023930940141851,55,3062⟩),PP77Packing.unpack 322 0x47d0f82f6f4b2cb22852508620e0b11fa4965e61a314b2c82522858a90a158a50a3424c7c1391f209647f832d24050f14a948852942b607c34a06523ec987a211943250c2d0acc90c21950a580488b69619647ca9964050c9712d6458026490841a52940a90d58a52951a52c825124f10a521223e924ea529608fd1f282692a412205b25320496502940a54b4ac586d5a9428a854c8fa4252811f2a34a994a5a52506b520500a54a52a4925294b44586523ec1864128204a508104a529432a488f960123ed2281610284b09834a4450a25216)
private def box58 : Box := ((71,⟨[73, 367, 991, 4603, 6121, 6143, 8191],[],9673341005556735975013723,84,8192⟩),PP77Packing.unpack 406 0x47c8f81f42cb294a8502d245094b0c9028849cb2a4a0047d3294a9a4245916412463e49d25914ad02948287c93916014c9a652e1689b43e9283654968529152d4911f2c8fa32742429314a8591f2e0138d80a054294a452f24b054e3042b6924960447ca5294b004091f43e5978a5c0243e89d0b6c9211a1f0446a4132a48ad4926581f2816502e16502e142d02c8f81f002806d02940a52814a16816012941249a4d5165b4b0b01531409411754a52195b4c8f86430a418429652cb6d29062942c5294a81669652950fb65292692d16102842c92c0a4549408fb16594b40e825c42454484a05294a5284b89524bd30c012089c0a30d34a092a6a25802647cb222c882c94924a52c142c5e)
private def box59 : Box := ((71,⟨[73, 367, 4603, 6121, 7927, 8191],[1],37787872465923531254151,76,8192⟩),PP77Packing.unpack 414 0x49db4a4329142c984272c32b224a047cb2f619400a52840a047cb23e5294209a4214d1a5b140881349135209b7197d8690c888a54a400b00696414294a007cb004c8f814212a04a12804210940a890ca596018c47d2d94834840a502d1384b4e32848483281427023e52c800113969a430b20243e9822002959b4483e5843e122d252c1659274a2325129002c8f848b442924a529492194b80b650d25050d28566c2c9383f24e1c014299142092c8a5284a502840b4a5018f97047e90f8481881a8f94b24296528242447d35094a9091650862943e0412a160448885b607c285b425895a1094a52cc2c54d69d41a10b24a502a24328325324d028d4a4ad094992112cb29425294b23e52811f00c2442)
private def box60 : Box := ((78,⟨[73, 367, 383, 991],[1, 2],70559946091197,47,992⟩),PP77Packing.unpack 322 0x286591f43e89e0f82789654e4b2882cb10284a502a4a5093007f8652c9256c4a8449c07fd216a342194a441243e1943295290b491f24e584b0b04ad2d8832c8f8647c1a058094a52858a452b4b48642c93b111600447c88a4092cb82c8fc1650c14a850a5285284308452d14a59400832a5a54c0b691425442a488f965f659647c32ca058022607c8fa65b44b2914a4887cb66a645684824c52970a9d654d662b4a94b4b8c45960012950a92d8b2ca991f222b40b2b168289496312c2528650842540a5294c6049491712d2952542a650d142488520)
private def box61 : Box := ((78,⟨[31, 73, 383, 733],[1, 2],4408432445223,43,734⟩),PP77Packing.unpack 231 0x4bcb03e47c9391f20ca05103e9960898f14a5094080f86081a32065a654905132d254164423e47c343e47d8b0da45a494b29150a52c10b0294a8509419b2c93c614d210c30cb02848210914ac160916529272c088f81042c109142414a40252b3425844941a9940a056286523e07d34ca5046cb45291630512a5252952544a509104b2cb0c82904a40210284a92a4003fc07fc0bfc212858a996c544)
private def box62 : Box := ((80,⟨[31, 73, 367],[1, 1, 2],17288955657,35,368⟩),PP77Packing.unpack 210 0x492f2d0f81f05e1694021120cb202c302801165a421860816284b49148a5092042160a04a1850803fd2523e07c9394a52db03e9260952140c0305284034c832c0022d8064500c120b23e591f00c0b1323e1b14a14943442c0ac909169260cb23e1c62421a4b0a1f494209940a58402054c50915294a59a591f4969b4128962c0b0c5c091428803fe1202ff0d0212)
private def box63 : Box := ((80,⟨[23, 31, 73, 383],[1, 2],138327348213,38,384⟩),PP77Packing.unpack 4 0x26010)
private def box64 : Box := ((73,⟨[73, 127, 1103, 6143, 131071, 253951, 524287, 1048447],[2],2658461360420433730003819505607116223,122,1048448⟩),PP77Packing.unpack 369 0x49c9b8718241093a11f45e87d30c02885c4525006c9394830c7c9b02b4a0092d089b44e99410a909d093934b602cb2948a16894a162d34012994b4852ca4591f0640a96596591f0008690f80043c543e48102d111f284ad4960520969229705068330534c0adae2212c8f850b208542054494287c0fb3240328592500a4a09290370d0ad0c5250a11f24e4fd205a4816040500428688087e8f960182c02d4950a054942094942004bc939647c880a52961940a542965964c450850b2d250b0140b8a624a500c22723e47cb202c80a88887d32c8a12814a164cb248520528692544428005091250948a122926252849a59428546)
private def box65 : Box := ((74,⟨[73, 127, 1103, 6143, 8191, 131071, 507901],[2],79228393210454804751259454787,97,507902⟩),PP77Packing.unpack 259 0x22f46e93e1386d64a1687ca5950800b4281111f0ca128111610f90041302d3913916596500814a50294a102c824909160d29647c2213002d30842040994a524228e93c1380021272c10b26a2c0a12841f228141a94494210244952094d190f9598f83248921243e5b112f622ca0528aa8d24965e1006a2316092d58a522a1488f942449e8fe60a32cb2c300a142c454814a047d0b6b60a122c1518ad228609229b52c01285132940a52)
private def box66 : Box := ((74,⟨[31, 73, 127, 1103, 6143, 131071, 524221],[2],309485967888042762296995107,89,524222⟩),PP77Packing.unpack 248 0x48e53d93934a0d4848ac51e349608182f28110215893969848245ac04a6904b4089b9692911616084e4bc29343e0009803649c18b00008914b02c8b847c8218402012423e1294212047c252804a490844ec7d01ac87c8f81014a08da4a050a22714cc926e49eac8504943128c9494a5029250979520c7d0fa65914a85495b2914ad0a450a50814a541402821680a047c08a5003e0904e47c322481421282801324241000)
private def box67 : Box := ((75,⟨[73, 127, 1103, 6143, 8191, 131071, 253951],[2],39614274601129369938998131137,96,253952⟩),PP77Packing.unpack 403 0x68e8bc38c12080bd1385e92cad4c228506a069a62848c9ca1294bc0b1014a45096544a304b4c0a50cb564494207c01029a6009086c50a124a12914a1469248fa2f494a10814b22a43847ca1090253022816052905a502a656b45a0591f291f0cb296100c47db285a047ca1028421104120d0f9365e410a10695a146284a906d52929007fc2f2c0fa52949c8b222c8a25a6960b087c93d6142c0a59111f24e4d9216012dad23e001c3e445052a4b00a4209284a292c98a1a240a996c5229605623e992f22a61911420d9216014d32d24922a1f2a488a052a4292294a580204a96806385294b4974b8805a5941324495a5b6502b647c93800402c5964522940a582a4a092d00ff970c0122)
private def box68 : Box := ((75,⟨[31, 73, 127, 1103, 6143, 131071, 262111],[2],154743279130562828403340737,88,262112⟩),PP77Packing.unpack 197 0xa794b050968148660401fe53d13a22765e47f0a412c285023e9229048f948a85225e4bd2542ca9029271100112f48148a4508214a052c26808b2c8801381647db08140908b25e1024ec7ca14023e44047ca10492142122a3659104480b0c596c1098488f94b294a041b1f48240b2cb0904a090ce8a5086218b23e04500223e8544092202)
private def box69 : Box := ((76,⟨[31, 73, 127, 1103, 6143, 8191, 131071],[2],4835745921988928841032097,83,131072⟩),PP77Packing.unpack 332 0x95ca584a0523e018140a1029e4fcb05950a04dc0108a908bcac49d36b490a41644a689c192148d8440a18117523e08549236323e9029171900f91f494b491488a484d02c80b82805b0246e58e809b92f2d912014268811f20240465e47cab04814b0683e5200c201f00026604600ff01ff4a6596591f2c3540949254a8284a904b4281623e49cbacada4302814b2c210ad9412d86911f2c025b240a052a40a5096814852050b23e87c93914a10b06208da0621509645049654a141292d0a1d48f964129160102a48821094a451c93914a929410a847d0a85422422420)
private def box70 : Box := ((76,⟨[31, 127, 1103, 6143, 8191, 149503],[2],75558601102749689101977,77,149504⟩),PP77Packing.unpack 203 0x9b92f25e47d212a425008211fa9360590422f2c989396500280409b02c810f92722220043e4481007d0a52c1a08fc2525824125a1420c7d93901274a1644c7d329482c583121658010211f42c24b4c4909781f00223e523e400523e000c9a49292cb88f93f23e56624949201625e449d000088088a004bd382db2024422814a9094a05894a58005a566)
private def box71 : Box := ((73,⟨[31, 127, 1103, 9343, 16381, 131071, 1048573],[1, 2],633825718646268544220575212381,100,1048574⟩),PP77Packing.unpack 300 0x4372be07ca5a612509049093926d22940258111f0b365a2811f88316913917593430084a050942412c021223ed443e52c0121c51420fc41a05d511f80a04b447d340c25062064e45a0ca529214a549408b0d22625e97c000b0043e41b520848fc21420c8f8164904a41244bc03444c0b08070094424e52814932a410a8451000934880b224a0169927222624e444c049c8f9644d2c8a52696452a1621496829179647ca5b16524a420597052c21369698c2110a8ca0d81f064806502202a4258041108a12)
private def box72 : Box := ((73,⟨[31, 127, 1103, 9343, 16381, 131071, 524287, 786431],[2],83076778185124697249877189002070603,117,786432⟩),PP77Packing.unpack 216 0x113b5723e80053cb0243e4d87224767e580112f28140820120223e99000240b22c1274c204502d288529410f93481132801240201804a047e8a52222a4a88cdda4da11612811f60a49893c50bca6904814a012a11f62a5a0128114a9083f5940093848210c05808b2a2430086213a2f028014824040cdc8b009140b0622912111f42954a58a43026886523e12242)
private def box73 : Box := ((75,⟨[31, 127, 1103, 9343, 16381, 131071],[1, 2],604465038339026986409697,80,131072⟩),PP77Packing.unpack 367 0x2be8fd287c202c58068a97861220c18349111428c084dd30494134823372d40252440200a1268495ca49c2807ca47d0a5282284b010c111fa7eda5a5829425064ec7d2904265ec7d0fa2004a90fc420124c98a90622814a54912764e8a49949285696405848f94205022a11f03e47d08a850a0023e120911234329690a40a5901007f92745e9042911f22090409396526da4942cb0498e2890d9252811432a148a4c7d97a16012f11f85e4149149250223e44447cb128214b0d0b4a054b127a3ed02948b22a240a8c528430401ff43e92a1f0c9032409649068292111f0ca4899601462c303e0124e184081a085220801f28140a9204e42)
private def box74 : Box := ((75,⟨[31, 1103, 8191, 9343, 18287, 131071],[1],4835751073166381341836003,83,131072⟩),PP77Packing.unpack 370 0x4dcb4a6245283601865b4a12c14a502a482529409ba370916852c258623e52816984a1a2cb23e0100940a4cc9c32495093b1f24e122a42445e85a12c3e1c4c3242d3990600c52851b2c8252491694942444447d3291f008042162a40a529530a84b45294210a148988a52848b09420928650d20548122726e44d96186a824d9604929489b81f20965008610a40212c1168129127490528944a6528311111f2b110323127295a594b6284b090502850a4b0c0b412294b6c0fa42452a4a051429424d2ca0891396102812726ec9c0a1222868ad23e452a4a108b40a1428610a0424da1006000049c0f940ad2422042a26922)
private def box75 : Box := ((75,⟨[31, 127, 8191, 9343, 79411],[1],18446914405486979961,65,79412⟩),PP77Packing.unpack 302 0x3f86e4bc8f861081101211f6801602100a2492447c830942081426e5023e44409cb46024828742449ca010840b02842100a26142913743e160a14117f2f220921f8c8f82488000b6c001138011647da447c259112702220228050281625e4dc89113a647c250084b22824a05024e04c52024d30840a0058014b0c042892c2850a14b2814a524c6894c120f8421090421090425281112f25e8fc8f92302216180848938060004089c00021000025e0dc0002180240f806584b00b1448111111f0000083e49c910800b00)
private def box76 : Box := ((77,⟨[31, 127, 1103, 8191, 9343],[1, 2],2306009486132516277,62,9344⟩),PP77Packing.unpack 411 0x24e17cb2000ff63e049c0241082400938712ca50263e4bc201920610c019a109420447c8fa612814234558644108e14a5914a090086542d40b200d2140922f26e049c000997911136800004bc893b1f20a48820129482089c250095a459052502a1f00840240018420519274c6408c0830a2644985913a6040001a2600899114724e40907c218429429408f802401218431f203e490284a18106500800ffd058b43e948483491f20048052045228e1282370045e102c82000089c28540a050080bfcb2a4a14424e581f028652860241448425294a05684ad2962580408f92744e89d36800024e160b04a012848010fa2709429295205284a41a879420d525290011f02002c8f911016041948f800214a8412971256)
private def box77 : Box := ((78,⟨[31, 73, 127, 1103, 6143],[2],4504223534530977,53,6144⟩),PP77Packing.unpack 417 0x27e4bc32096450a3f410942449c303e4594205229410134c308420509408b023e87cb094b0002c25480042203007c91a44459d343e59214132b40020c9d3cc8ac99514a59148b20948348fc1792724e81228036586481424e0a498171f284a182e8b02b4305b16050a165029428d28001f020811402500916508612f623e10b52450b165964059647d30082649c281080421082c2140915a1812340a47c8001780158100fb6904c2160242e025294003fcbc84a490943003fe87d13b619150252852c07c366d04b484b4a6001428508b2a1f4a68924522949a913a24b0d2948a99011131f43e1262c2414295214c60cb294392c3609048a52850b4c10532ca52a4245286581f481402c1284a54a4a0452952184)
private def box78 : Box := ((78,⟨[31, 73, 127, 1103, 8191],[1, 2],18017627366763747,55,8192⟩),PP77Packing.unpack 261 0x9f807fa272da45291149a52a4b284a50403e404c9ca52850a49c8f943088050a500942007c939647d0a418025e90b14a92dab0825e047c0fa4205c248a5224e980410fc440a50916589a645e228500f94240b80848b0d2c7fb0a16140925306840b68e2092d348002482991140f96128160504a60584b08158a502d15254a65402a5212c0021a5254b204a52c2100d08b228a2272d21960502294b284a529224a52a4a58065094a88a884122)
private def box79 : Box := ((79,⟨[31, 73, 127, 1103],[1, 2],2199685919517,42,1104⟩),PP77Packing.unpack 334 0x27e4dc9380040a0c7c0f900048284bc13080429903656c9384b8490940a09b51287c88a4503e47c8b0023e001094a8503e110094b00096184024503e01c22243e5948a50c0a526a6584a1208650284a1026a16529612a8168893927004e0140a36580011f63e1008590fc64400445242000ff03e8bc8f802490fa42849cb080161c06c0fc03160c8849c207d91125a6852916502811f04e4d940a010d325f85c2b048802102095825294a528248b2cb2c32b69022a64920861a128152142d25a1116d23e47c2128169b6480db214890a59216302d0fa4320080420190000ffc5a050)
private def box80 : Box := ((79,⟨[23, 73, 127, 1487],[1, 2],2200200571269,42,1488⟩),PP77Packing.unpack 44 0x8f82722d10a9a841adc61b242502a5a45094a1229659685642914a5c)
private def box81 : Box := ((72,⟨[6143, 7933, 18541, 35311, 262111],[2],19342919325809663012511567,85,262112⟩),PP77Packing.unpack 295 0x97a374d2244dd2249086218224216442c9394008f800000480f970508142009e24e8529365948281048509380160108412727e1224e87e8890fb1f22c1808fc592444596506a6810295081796884591f22804004e0bc93b2112540a4010c01f24ec9ca18011014125022d10008f8492900244942902ca92a4a504424e996100960050911f63e09c97a270801f4c8a245cd0836915340094b00a16104a658011400093860449c8324912169840a00502203e99418002050c32a4a452a04265a612a14892454)
private def box82 : Box := ((72,⟨[6143, 7933, 8191, 18541, 282487],[2],4835731162200071893555959,83,282488⟩),PP77Packing.unpack 266 0x22724e16081654094221810270ca500821f460481f428043052832f26e119112725e8bc34280650ca124814292691610940a16244e444047cb854848a444c9d38914a14940b281114647c000889791f44e502812400013b6500842502a5113d604400407c252811f2c28c5900004259005607c90f9100042502b16994824908165870528061218116991f6a5a0dc2748248b4200094a090d35940a00542d32d3009438a9009ca50942250c2045294b054)
private def box83 : Box := ((71,⟨[73, 127, 7933, 24571, 70621, 262111],[2],77371605774640591071248259,87,262112⟩),PP77Packing.unpack 243 0x3276c8fc518a8c4dca3b14a88fd13969208142445800645026e50025e500208000020150a096940979428508400f969a0488a40928300224b0244e0bd25282165b001402b2c08103040c88809bb71840a45246e4bcb2d0a050948b4948a0128371b1508a04dd1f91011f44443e502978a50b001102600087d978040800890b028011f25f169509b9121f22043e9910114009888893a1f203e0d00485040284a12)
private def box84 : Box := ((70,⟨[127, 7933, 24571, 35311, 131071, 149503, 262111],[2],10384639495554989717053920422923689,114,262112⟩),PP77Packing.unpack 393 0x117a2709142d2294285811690094b0026ecfe90b229610d0912742811f2d148000897b2f24ed8149000a168101f2922012f4c2052865c610528305254590011141f46e507c0251445ed42d088f9608581016594080a05092940813000026f8dc9fa274c247cb209140a1a2843040050a430049121f4ee12084ccbd8f91f65e581127040024e0804004012a520c4440cbd9384236d8a0452d629a141a054924a52970a89914888897b378c10b2245e401023ed96800a204c84fca849c1245a21489b9685023e045423e8502e21f23f10c01190f91f023e000049028169a652911314a0492950a52914a84444bc9f9251346e12f429148b2c881808888808f800001659645004)
private def box85 : Box := ((70,⟨[127, 7933, 8191, 24571, 131071, 149503, 282487],[2],2596160588327681687428518425529153,112,282488⟩),PP77Packing.unpack 365 0x9b81f29164142913727f09d9b9680c7d3e94a0050a42d2c00b18f801001641283213f0948fb50b6840a500960a54c0a320094a45c4c8811394b8961531012a4a0959459524089c93968489ca05084a5023e50294a9496490222245e8dd8b29116c54926004452c02c5294ad0d8a9223e5282002272423e4000047d13a425425e89d13a0164c084902940b0203e87c32cac4050228024a45a6506916932643e50949259149324024e4bc244bcb047c88018a050b50a50a4408b2202c009384a047c8fb51342025e47ca12960000120906000059270d12f0d1210812f0d131fe2a86644045a6294a49004c8a5018525a140a812)
private def box86 : Box := ((71,⟨[73, 127, 7933, 24571, 35311, 131071, 262111],[2],5070658670230793023183054459599,103,262112⟩),PP77Packing.unpack 339 0x87c9391f43ed970528a50b2c300a114209a5009396586145694a498821f43e052a6127ee18207cb2c28b2a666a6294852d2412c00a5a29652b4b482582047d1793f2c301281270822726e5a012f2ca94a01408f9409888a528114800000fa1400093a3f25e4502940a44c87da54834a142911276d20502e25d736100214b96c24102c109ba1f8811042900c0a8b23e41a40020050290126969172487cb23e89da0fb5254d0f9548a54694088008a0447f258010014a05902692840b08013649cb2ca0052c92487cb03e87d90b0000223ed0c00000a502c80a5880cb96fa4948510a94)
private def box87 : Box := ((72,⟨[73, 127, 7933, 8191, 24571, 70621],[2],2417871905032910032255779,82,70622⟩),PP77Packing.unpack 280 0x4dc9fa423728e591150836863e0c184888250911274c02584250296cc90914212429408f810011687c0b002804b0b0589392f4a488939488f964454804929281165940216d888a44856811f464026e4bcb60e218f92121f2840a0128680a847e8383e40009443e59610081116008044dc93a10162f481270028140b2c80b4048dc917b0111f60281400f80040a18294340450000ffaa1f43e8594b240958a1449647e28c54296528855b62e2c8c9d0b0ca92c8a48122ca529152454)
private def box88 : Box := ((72,⟨[7933, 8191, 24571, 35311, 74167],[2],9671494167723204665393553,84,74168⟩),PP77Packing.unpack 237 0x5e4fd2047c012594898f940000f820600009391f680680058011f46f47c90a047c18a047d001b408001659270d24c581000140a1023e49d0f9272c8f96405a410a894800022743e500624e01020208011f83e047c000000a00591f6d20800502c300043ec9c000244be17906409223e01002c00b0003e1a41209840a08d2c0fa1658000124b22831f280610d0f800214a0128448fa6985803609425294135262c9254)
private def box89 : Box := ((72,⟨[73, 127, 8191, 24571, 35311, 63463],[2],9671472173859930121092579,84,63464⟩),PP77Packing.unpack 227 0xcfca44dc17a2724e08005849935ee354200004dd8f94110979270082053f87f0585127c22020000b652803222400b4049021f094420140000c025023ed00088023725ec7c9f96d04a4a58811f28164122811270020000242d12248049d20944e409900003068522c0fc01016011b1f229114a44bca509165a60452494ba283687c939609840b004242d080b28011f23e59000140125004)
private def box90 : Box := ((73,⟨[73, 127, 7933, 8191, 24571, 35311],[2],1208953071163210463587089,81,35312⟩),PP77Packing.unpack 399 0x9f807f80ff82f25e92b4a528171a15825492652850b0915a926c8f8348b62849b2941250a4a450842849c80f805a1284a0520cb452940a447da1291689cb42494b00924b00e1647ea1a816450842c292e0a90acc8f8689b60454d304e084507c0892d08942123e0100914b050a4a544c939270b024b4c8a50444da8984a4052953442961a5840b0c05fe49c9381ff827fc687d8fa1489323e922c1528522e212961c4348a52f34a5296410a127294a12e1692d36d8fa532223e8852811140a452ca504294a522a02ff9656e6595a52a1f0cb40940b0ca0450916010a552092c2490b1512995216581f4d36c8a50a816992140a591f23e47ca580083e0000923e040502848a52849218294a94950a54)
private def box91 : Box := ((71,⟨[73, 127, 6143, 8191, 63463, 70621, 131071],[2],633841585037391812901010640667,100,131072⟩),PP77Packing.unpack 179 0x2c8f91f43e47da5224e4dc93921f0464224e51d1fb419794a84440045b2003409fc2f629605059200111012372812702002222c088b0000494a054a11612896452b2649c0b492004c0009109394a087db40c20569408f9272811f00000228268c9018521420964502ca96b6591342d023e04544696c1466)
private def box92 : Box := ((73,⟨[73, 127, 6143, 8191, 35311, 63463],[2],2417966446787739641604807,82,63464⟩),PP77Packing.unpack 357 0x49c97d1f0c30b05acc47c8fa1647d0f964da4b452842902c011a47c292c08a4d008297252b4a05b14a5a5a5291f0ca10ca0452865222ca0502e20b48981f0c08b49692960c52a24a089685292a410f91f03ec47cb122c1420447c02146942ad0911f84e47c034d09227284a847da44122c2c5094a14d252052c029282272914a047c8f868b28048a85294a0c524c309649420960889c607cb22c1649c20196800d0c00a5204c8a490c342144d343f5911f2d00b40a43e58582d294030409603296584a52d73051298614d28cc12e169c607c91a0d0844a52941803fca52950b69692d252914a5264f24a92a52144)
private def box93 : Box := ((74,⟨[2207, 6143, 7933, 8191, 18541],[2],37780353343607170131999,76,18542⟩),PP77Packing.unpack 386 0x12f07e08fca0c9cb628588f91f26e542c820459140ac5290111f20a1f43e50282408a0291b48342a4a12c0a05626e54a48b2b350a47c210684209080649c252948a05910165281592d449d34a5348420509158a47c8210591f4814a0542cb42a10425043e502ca1884809007f80ffb534c8fb1f2ca4542e0029203e5843058004b2a1508a124b4ad02e29860812917025965c650c812120c30c2010a14252804a52814a12824a929360c4bd323e905a16401940f9152562868054b42459647c883083052a168610591f4cb0848a012b0609c382940292ea418941b05094a05485a29a1f23e120848a05b48a1096298004acd694a45284934d212968a1422442)
private def box94 : Box := ((74,⟨[73, 127, 2207, 6143, 7933, 16381],[2],37780084673288137148679,76,16382⟩),PP77Packing.unpack 306 0x46e51d97a370a1f00b140b2025e5814100210043e1949902449ca4d02a0211f2c8f83140a45c014a444522c828d90681382f22d2050c14129a27294140a1024e0500280486909311272d210204c8a509408a102a26e509690f801640100ca10b211f26e89d2049c0a00100824385a45e08da61a004121281648440054c31a3261a3e19425028520591f8a0142847eb4402852059134893964522064850b2961ac205904a12591f4e2087c8b0a87c8a092094a502c11f094a1562850a52965c6583420454b41a852a425c)
private def box95 : Box := ((74,⟨[127, 2207, 6143, 7933, 8191, 21023],[],604489502421162704193091,80,21024⟩),PP77Packing.unpack 191 0x1304e4bc98882102cb02681521c240a0f91f0c8a09c016c1003ec7da847f2c996184251258296410811f43e5814a8596105a5247d0b00a824b02cb12584e285c496452811f24e9d53009111f43e162c42d22c161828361b6d01309450a909165c1f4c882c582942092d0a120a24a529525294216c8fa22142850c256b4b642)
private def box96 : Box := ((75,⟨[73, 127, 2207, 6143, 7933, 8191],[2],18891195504480992087469,75,8192⟩),PP77Packing.unpack 355 0x27e01fe582f24e47c8b42284a5c2941b494a441403e12826881a23e47e28450f11f23e5f249a41958a410a4250823e586143e87da5049041b49041214814825a4b0109422584a0186504a2c1687c9795a4d296050284a5020a34b8a1493cd0b22f1420184a54e2496186d2d310023e85848a91007fc0bfd1381ffa1f6db40d2052916596502ca2cc8596181642924a521294a124a5a1958a10941528f827fa1f6cb881f2ca85c141343e596050863122b5322a4a9223e540ca92a49a1a14094a529314a90a15292c4294a652a352099652eb03e984a012c0032d811312c91a1284832a4a5294a5020914ac9294ac892)
private def box97 : Box := ((73,⟨[127, 3967, 6143, 9343, 16381, 35311],[2],38686447001491837684585803,86,35312⟩),PP77Packing.unpack 352 0x4ddb23e109165208488f90482014c8f86488562851323f126294ad6814b2a4b12824292911f03ec54c8a92952452801f68424d2e687c245094a41294a528c9a45b4b494b49240a98534cb202814a41a82848b23e87d17a27491f290214a508612928269b600502811f8ad3419694861012494a85094a5484a922d287d0f8583693142522942c9842c9089391f208142529789b91f2cb2c20054a0941992c14285029392f64e4d083658a14890f9241308c1656c00b2a014ac892d44b294a52b160a50f203432d1245a687e0b2823e549414252840a1284a50824a12948b6494a450a16d6b48a164)
private def box98 : Box := ((71,⟨[127, 8191, 9343, 24571, 70621, 126943],[2],4951856844578235840770669319,93,126944⟩),PP77Packing.unpack 349 0x2647d13a68889c9fa3722c8ad086093b5b2c0132002024801370043e58408a4449d30b126005cc08a049d3224c8f9511412044d0da0a9226223e4dc80a5b61686942848a5429605608694868a9a3e00088c47da4005085ac9284a41914a5204e10ca9a60012c00250b1647c97a4a52d24524c8f91f40c8f914a104a4ad1d68c90094a5e291126440052c08a4584a0524c8fa21f245ed245e49c8a32422464816000008489869295212c2580240a54b04a1264db03e10292724e4fc25848113948ac109420087c34822001600001801222f425e4980000014010a4194b03e400081953c492f4a50)
private def box99 : Box := ((71,⟨[127, 3967, 8191, 9343, 24571, 70621, 131071],[2],20282810667489796516518303995481,105,131072⟩),PP77Packing.unpack 343 0x9a1f23ec07c340b314a52924a52811f03e47d2c962c88b25e4dc8fa258f960502c12852816594a504a58285c4e60b45a50199fa5b22812f03e89c8f9640590032765e51496010dbc916493442c0a4480580227402c00089124924424e56da9284a58048b2cb49148a526a4a449c091a47ca54941888a113811f2850011201196d3649ca487d25090272c00b2c209801148080a0852294a459647c93a2f23ecddb222c010f916005424e98016c7c93a62c0528001410f81401343e09c19092b4100888a0182c001b2848b0222948b240ca594a92c88a52b30483296d4c8f92124a45294bc454)
private def box100 : Box := ((66,⟨[16381, 70621, 126943, 131071, 524287, 786271, 2373247],[2],43556157968962654052245933216984088530191,136,2373248⟩),PP77Packing.unpack 287 0x217a4f8ca45665e1a4a05b252007d30cb20c29290282619418a0992609003e45060044e12ca050b42019525807932c00b0f2483829400b006d18a047e0f861a52052940a50004c001343e00009048e07ca52b659026804529525043e852814a5045e01a65a64058014b009612804a5292511f094a012c221309694814a09045e12cb28140b419647c254a412528248a54a15252c8287c020120b1616c1340091f000484a54814bc92a4a529408a5229528f94a500ca5286083022)
private def box101 : Box := ((70,⟨[16381, 18541, 24571, 70621, 126943],[2],154744295975283288607851249,88,126944⟩),PP77Packing.unpack 305 0x43e47c0f96854a16162940a52b40b0a52050a410f92764e55c2508647cb291440a5842c25029600991f0048143442c008fa6490a21f28cb422d4a090a51274c8f80241207d294294a0989600445463e445400005e52a17948530022c8800a803fca47d245c6d04c0b00a170a5084b407d0ad22812723e90924b20694b2084a007c97a264400010291f88001647d1b823723e400900c2c1294a01868252a40a1094a52848a8c7ca52824a502222203e500048124250a4ad024e47c0325e98031488a044850848b29707c8a000542)
private def box102 : Box := ((71,⟨[3967, 16381, 18541, 24571, 70621],[2],4835797343169365824876881,83,70622⟩),PP77Packing.unpack 310 0x12f094a9485803fd0f92724e47d25040c11f2cb640cb2a51088f9272009060449c32811408a010095a058687c32a160a142b1590932e14a459421c05a134c1392f82d3ac81a117a647c32c0a052806048d2ca58122647c3024c241292c488f91f03e44500c102854d13b1f2cb00549434449d2400047c080935008536a52052914252860a50942549424d4d3a2284a0d4d3644853006c000a5800652c939658140a506c8f940a12b314a50294a50d40808b69528520a4b2ca45835024887c328610062c2549619204821294a1022)
private def box103 : Box := ((74,⟨[73, 2207, 3967, 6143, 16381, 18287],[],302262247746994684015189,79,18288⟩),PP77Packing.unpack 258 0x242991f23e54db25e1180588f8140b45864890915a52936847da058240a9482649c89394acd2db23e014a04a450aa52502927008040200596845229490f9420584a5a4a092804934d34c0125286054d00d0a412a4a9965a040a0d48604596594ac5294a122ca19272ca5960129142852d74245a40a10294209b6191f04a40b892824938965092294292a4825a65816405965934b628598a54a40a5285921b40a5084a50294a54)
private def box104 : Box := ((75,⟨[127, 2207, 3967, 6143, 8191, 9343],[2],1209059510190167241906921,81,9344⟩),PP77Packing.unpack 421 0x1392724e47c0a4049cb4444e87c8fa42087d32820022743e528490a84445284a05b52852858a52c008f804a5020494252d10503001fe441a6196160c250282065a5b0a501323e1a5124505a48a1028488f9270c8a5294a4191f2ca852a4210911f4e620942952852948a92cb4cb2d8a5229248a50294a12b480f9610952452cb24915241a610acd43080430aa5c4b0ca5a114a452da59140f940a122849a529421804028542b689c939699618042647c002ad2494a522c8f96d59434c8fa520502824b1054826c47cb0906991f284245028592548416d80140a54a492942d2d4d34d0a5a1234a8847cb44c53b24e085852c30094a52942014814a8403fe05fe5a5310948a85e4be965868929402890d292914a942a150a52)
private def box105 : Box := ((74,⟨[127, 2207, 7933, 9343, 16381],[1, 2],2361386929565878962669,72,16382⟩),PP77Packing.unpack 270 0x12724e8dc020cdc3249150204bc21291600522c8287c00b2a004252e3f00183127094b8d2ca0012a242c450848a10c8210486590211f204f48884447db23e581f20b0050b4914a452a01f2c32d3422a4ac5294a902914b0ca5a148329647cb284a050291f24e540b41a0d801105a0a520a11647c939272094a509048b2225e1225e5a024ecc50e4a0528004224089344e58649294250d302743e14b424164c8890a09911116852914b462cb691f4649148a5262)
private def box106 : Box := ((77,⟨[73, 127, 2207, 3967, 6143],[2],1153313200321587441,61,6144⟩),PP77Packing.unpack 381 0x2d0f807f81f2cad23e522d32262a5132c245281694ca8185a900942d24935b23ec7c8f91149f94b08141398480913940acc800059204a544d0a90914a1403e5d6596194b0842c92c0244196348412502c443024681532c32915210960447c8f91f44e4452c3188f94ac9a48b242223e47c00a044502d32949a52848120529428892a5090f80ffb1f02ff0ca49c0ffcb2cb0942d6827994b23e4410a61b3140a924ea52cb89240a5023e49c08f95a012c14ad02ca92a40a96284a92a60d0c36d80340a529529a7984512504b5290814a5b60d02ca1294a9029429a647c0008f800148f848281462c14a922914a4509530ca503e47d12856295250284a5495982562)
private def box107 : Box := ((79,⟨[31, 73, 127, 2207],[1, 2],4401366114573,43,2208⟩),PP77Packing.unpack 338 0x31f03e01fe943e87c8f96592f24e909cb4281654814a904a12428586d24824a04bca93952922d209623e441294a102a3e4bd2db6085044d20016d25029482487c2012d0b00285921294124089ca562c99328652c14925950a40445292161812432a6845284b45801ff286503e594b686452832148f91659111488a8591f4294a84099508b2cac5420c29a759148f96445841a5b491a981f2a650904ac50850a90b24a4d291f24e49d8a4502e4e50941102047c8f91f6662ca092c0a012a4125c14a52816925a4cb2eb002845a0140c372d29609ca400122c8f8428d0a6458928599212)
private def box108 : Box := ((79,⟨[73, 127, 2851],[1, 1, 2],550227054357,40,2852⟩),PP77Packing.unpack 3 0x1256)
private def box109 : Box := ((79,⟨[23, 73, 127, 3967],[1, 1, 2],17609002689087,45,3968⟩),PP77Packing.unpack 4 0x15214)
private def box110 : Box := ((79,⟨[23, 73, 127, 4463],[1, 1],2201186987127,42,4464⟩),PP77Packing.unpack 1 0x2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts :
  ((((((rowGood true box0 [] ∧ (rowGood true box1 [] ∧ rowGood true box2 [])) ∧ (rowGood true box3 [box2,box1] ∧ (rowGood true box4 [] ∧ rowGood true box5 []))) ∧ ((rowGood true box6 [] ∧ (rowGood true box7 [] ∧ rowGood true box8 [])) ∧ ((rowGood true box9 [box8] ∧ rowGood true box10 [box9]) ∧ (rowGood true box11 [] ∧ rowGood true box12 [box11])))) ∧ (((rowGood true box13 [] ∧ (rowGood true box14 [box10] ∧ rowGood true box15 [box5])) ∧ ((rowGood true box16 [box7] ∧ rowGood true box17 [box13,box14,box12]) ∧ (rowGood true box18 [box15,box6,box16,box17] ∧ rowGood true box19 [box4,box3,box18]))) ∧ ((rowGood true box20 [] ∧ (rowGood true box21 [] ∧ rowGood true box22 [box21])) ∧ ((rowGood true box23 [] ∧ rowGood true box24 [box23,box22]) ∧ (rowGood true box25 [] ∧ rowGood true box26 [box25]))))) ∧ ((((rowGood true box27 [] ∧ (rowGood true box28 [box27] ∧ rowGood true box29 [])) ∧ ((rowGood true box30 [box26] ∧ rowGood true box31 [box30,box28,box29]) ∧ (rowGood true box32 [] ∧ rowGood true box33 []))) ∧ ((rowGood true box34 [] ∧ (rowGood true box35 [box33] ∧ rowGood true box36 [box24])) ∧ ((rowGood true box37 [] ∧ rowGood true box38 []) ∧ (rowGood true box39 [box38] ∧ rowGood true box40 [box39])))) ∧ (((rowGood true box41 [box37] ∧ (rowGood true box42 [] ∧ rowGood true box43 [])) ∧ ((rowGood true box44 [box42,box43] ∧ rowGood true box45 [box44]) ∧ (rowGood true box46 [] ∧ rowGood true box47 []))) ∧ ((rowGood true box48 [box47,box46] ∧ (rowGood true box49 [] ∧ rowGood true box50 [box41,box40])) ∧ ((rowGood true box51 [box45] ∧ rowGood true box52 []) ∧ (rowGood true box53 [box52] ∧ rowGood true box54 [box53])))))) ∧ (((((rowGood true box55 [box36,box31,box32,box34,box35] ∧ (rowGood true box56 [box50,box51,box48,box49,box54] ∧ rowGood true box57 [])) ∧ ((rowGood true box58 [] ∧ rowGood true box59 []) ∧ (rowGood true box60 [box58,box59] ∧ rowGood true box61 [box20,box55,box56]))) ∧ ((rowGood true box62 [box61,box57,box60] ∧ (rowGood true box63 [] ∧ rowGood true box64 [])) ∧ ((rowGood true box65 [] ∧ rowGood true box66 []) ∧ (rowGood true box67 [box65,box64] ∧ rowGood true box68 [box66])))) ∧ (((rowGood true box69 [box67,box68] ∧ (rowGood true box70 [] ∧ rowGood true box71 [])) ∧ ((rowGood true box72 [] ∧ rowGood true box73 [box72,box71]) ∧ (rowGood true box74 [] ∧ rowGood true box75 []))) ∧ ((rowGood true box76 [box73,box74,box75] ∧ (rowGood true box77 [box69,box70] ∧ rowGood true box78 [box76])) ∧ ((rowGood true box79 [box77,box78] ∧ rowGood true box80 []) ∧ (rowGood true box81 [] ∧ rowGood true box82 []))))) ∧ ((((rowGood true box83 [] ∧ (rowGood true box84 [] ∧ rowGood true box85 [])) ∧ ((rowGood true box86 [] ∧ rowGood true box87 [box83]) ∧ (rowGood true box88 [] ∧ rowGood true box89 []))) ∧ ((rowGood true box90 [box89,box87,box88,box84,box85,box86] ∧ (rowGood true box91 [] ∧ rowGood true box92 [box91])) ∧ ((rowGood true box93 [box81,box82] ∧ rowGood true box94 []) ∧ (rowGood true box95 [] ∧ rowGood true box96 [box94,box93,box95,box90,box92])))) ∧ (((rowGood true box97 [] ∧ (rowGood true box98 [] ∧ rowGood true box99 [])) ∧ ((rowGood true box100 [] ∧ rowGood true box101 [box100]) ∧ (rowGood true box102 [box101] ∧ rowGood true box103 []))) ∧ ((rowGood true box104 [box97,box98,box99] ∧ (rowGood true box105 [] ∧ rowGood true box106 [box96,box104,box103,box102])) ∧ ((rowGood true box107 [box106,box105] ∧ rowGood true box108 []) ∧ (rowGood true box109 [] ∧ rowGood true box110 []))))))) :=
  ⟨⟨⟨⟨⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩,⟨⟨⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩,⟨⟨⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩⟩⟩

private def ticket0 : Ticket true := giveRows box0 [] facts.1.1.1.1.1.1
private def ticket1 : Ticket true := giveRows box1 [] facts.1.1.1.1.1.2.1
private def ticket2 : Ticket true := giveRows box2 [] facts.1.1.1.1.1.2.2
private def ticket3 : Ticket true := giveRows box3 [ticket2,ticket1] facts.1.1.1.1.2.1
private def ticket4 : Ticket true := giveRows box4 [] facts.1.1.1.1.2.2.1
private def ticket5 : Ticket true := giveRows box5 [] facts.1.1.1.1.2.2.2
private def ticket6 : Ticket true := giveRows box6 [] facts.1.1.1.2.1.1
private def ticket7 : Ticket true := giveRows box7 [] facts.1.1.1.2.1.2.1
private def ticket8 : Ticket true := giveRows box8 [] facts.1.1.1.2.1.2.2
private def ticket9 : Ticket true := giveRows box9 [ticket8] facts.1.1.1.2.2.1.1
private def ticket10 : Ticket true := giveRows box10 [ticket9] facts.1.1.1.2.2.1.2
private def ticket11 : Ticket true := giveRows box11 [] facts.1.1.1.2.2.2.1
private def ticket12 : Ticket true := giveRows box12 [ticket11] facts.1.1.1.2.2.2.2
private def ticket13 : Ticket true := giveRows box13 [] facts.1.1.2.1.1.1
private def ticket14 : Ticket true := giveRows box14 [ticket10] facts.1.1.2.1.1.2.1
private def ticket15 : Ticket true := giveRows box15 [ticket5] facts.1.1.2.1.1.2.2
private def ticket16 : Ticket true := giveRows box16 [ticket7] facts.1.1.2.1.2.1.1
private def ticket17 : Ticket true := giveRows box17 [ticket13,ticket14,ticket12] facts.1.1.2.1.2.1.2
private def ticket18 : Ticket true := giveRows box18 [ticket15,ticket6,ticket16,ticket17] facts.1.1.2.1.2.2.1
private def ticket19 : Ticket true := giveRows box19 [ticket4,ticket3,ticket18] facts.1.1.2.1.2.2.2
private def ticket20 : Ticket true := giveRows box20 [] facts.1.1.2.2.1.1
private def ticket21 : Ticket true := giveRows box21 [] facts.1.1.2.2.1.2.1
private def ticket22 : Ticket true := giveRows box22 [ticket21] facts.1.1.2.2.1.2.2
private def ticket23 : Ticket true := giveRows box23 [] facts.1.1.2.2.2.1.1
private def ticket24 : Ticket true := giveRows box24 [ticket23,ticket22] facts.1.1.2.2.2.1.2
private def ticket25 : Ticket true := giveRows box25 [] facts.1.1.2.2.2.2.1
private def ticket26 : Ticket true := giveRows box26 [ticket25] facts.1.1.2.2.2.2.2
private def ticket27 : Ticket true := giveRows box27 [] facts.1.2.1.1.1.1
private def ticket28 : Ticket true := giveRows box28 [ticket27] facts.1.2.1.1.1.2.1
private def ticket29 : Ticket true := giveRows box29 [] facts.1.2.1.1.1.2.2
private def ticket30 : Ticket true := giveRows box30 [ticket26] facts.1.2.1.1.2.1.1
private def ticket31 : Ticket true := giveRows box31 [ticket30,ticket28,ticket29] facts.1.2.1.1.2.1.2
private def ticket32 : Ticket true := giveRows box32 [] facts.1.2.1.1.2.2.1
private def ticket33 : Ticket true := giveRows box33 [] facts.1.2.1.1.2.2.2
private def ticket34 : Ticket true := giveRows box34 [] facts.1.2.1.2.1.1
private def ticket35 : Ticket true := giveRows box35 [ticket33] facts.1.2.1.2.1.2.1
private def ticket36 : Ticket true := giveRows box36 [ticket24] facts.1.2.1.2.1.2.2
private def ticket37 : Ticket true := giveRows box37 [] facts.1.2.1.2.2.1.1
private def ticket38 : Ticket true := giveRows box38 [] facts.1.2.1.2.2.1.2
private def ticket39 : Ticket true := giveRows box39 [ticket38] facts.1.2.1.2.2.2.1
private def ticket40 : Ticket true := giveRows box40 [ticket39] facts.1.2.1.2.2.2.2
private def ticket41 : Ticket true := giveRows box41 [ticket37] facts.1.2.2.1.1.1
private def ticket42 : Ticket true := giveRows box42 [] facts.1.2.2.1.1.2.1
private def ticket43 : Ticket true := giveRows box43 [] facts.1.2.2.1.1.2.2
private def ticket44 : Ticket true := giveRows box44 [ticket42,ticket43] facts.1.2.2.1.2.1.1
private def ticket45 : Ticket true := giveRows box45 [ticket44] facts.1.2.2.1.2.1.2
private def ticket46 : Ticket true := giveRows box46 [] facts.1.2.2.1.2.2.1
private def ticket47 : Ticket true := giveRows box47 [] facts.1.2.2.1.2.2.2
private def ticket48 : Ticket true := giveRows box48 [ticket47,ticket46] facts.1.2.2.2.1.1
private def ticket49 : Ticket true := giveRows box49 [] facts.1.2.2.2.1.2.1
private def ticket50 : Ticket true := giveRows box50 [ticket41,ticket40] facts.1.2.2.2.1.2.2
private def ticket51 : Ticket true := giveRows box51 [ticket45] facts.1.2.2.2.2.1.1
private def ticket52 : Ticket true := giveRows box52 [] facts.1.2.2.2.2.1.2
private def ticket53 : Ticket true := giveRows box53 [ticket52] facts.1.2.2.2.2.2.1
private def ticket54 : Ticket true := giveRows box54 [ticket53] facts.1.2.2.2.2.2.2
private def ticket55 : Ticket true := giveRows box55 [ticket36,ticket31,ticket32,ticket34,ticket35] facts.2.1.1.1.1.1
private def ticket56 : Ticket true := giveRows box56 [ticket50,ticket51,ticket48,ticket49,ticket54] facts.2.1.1.1.1.2.1
private def ticket57 : Ticket true := giveRows box57 [] facts.2.1.1.1.1.2.2
private def ticket58 : Ticket true := giveRows box58 [] facts.2.1.1.1.2.1.1
private def ticket59 : Ticket true := giveRows box59 [] facts.2.1.1.1.2.1.2
private def ticket60 : Ticket true := giveRows box60 [ticket58,ticket59] facts.2.1.1.1.2.2.1
private def ticket61 : Ticket true := giveRows box61 [ticket20,ticket55,ticket56] facts.2.1.1.1.2.2.2
private def ticket62 : Ticket true := giveRows box62 [ticket61,ticket57,ticket60] facts.2.1.1.2.1.1
private def ticket63 : Ticket true := giveRows box63 [] facts.2.1.1.2.1.2.1
private def ticket64 : Ticket true := giveRows box64 [] facts.2.1.1.2.1.2.2
private def ticket65 : Ticket true := giveRows box65 [] facts.2.1.1.2.2.1.1
private def ticket66 : Ticket true := giveRows box66 [] facts.2.1.1.2.2.1.2
private def ticket67 : Ticket true := giveRows box67 [ticket65,ticket64] facts.2.1.1.2.2.2.1
private def ticket68 : Ticket true := giveRows box68 [ticket66] facts.2.1.1.2.2.2.2
private def ticket69 : Ticket true := giveRows box69 [ticket67,ticket68] facts.2.1.2.1.1.1
private def ticket70 : Ticket true := giveRows box70 [] facts.2.1.2.1.1.2.1
private def ticket71 : Ticket true := giveRows box71 [] facts.2.1.2.1.1.2.2
private def ticket72 : Ticket true := giveRows box72 [] facts.2.1.2.1.2.1.1
private def ticket73 : Ticket true := giveRows box73 [ticket72,ticket71] facts.2.1.2.1.2.1.2
private def ticket74 : Ticket true := giveRows box74 [] facts.2.1.2.1.2.2.1
private def ticket75 : Ticket true := giveRows box75 [] facts.2.1.2.1.2.2.2
private def ticket76 : Ticket true := giveRows box76 [ticket73,ticket74,ticket75] facts.2.1.2.2.1.1
private def ticket77 : Ticket true := giveRows box77 [ticket69,ticket70] facts.2.1.2.2.1.2.1
private def ticket78 : Ticket true := giveRows box78 [ticket76] facts.2.1.2.2.1.2.2
private def ticket79 : Ticket true := giveRows box79 [ticket77,ticket78] facts.2.1.2.2.2.1.1
private def ticket80 : Ticket true := giveRows box80 [] facts.2.1.2.2.2.1.2
private def ticket81 : Ticket true := giveRows box81 [] facts.2.1.2.2.2.2.1
private def ticket82 : Ticket true := giveRows box82 [] facts.2.1.2.2.2.2.2
private def ticket83 : Ticket true := giveRows box83 [] facts.2.2.1.1.1.1
private def ticket84 : Ticket true := giveRows box84 [] facts.2.2.1.1.1.2.1
private def ticket85 : Ticket true := giveRows box85 [] facts.2.2.1.1.1.2.2
private def ticket86 : Ticket true := giveRows box86 [] facts.2.2.1.1.2.1.1
private def ticket87 : Ticket true := giveRows box87 [ticket83] facts.2.2.1.1.2.1.2
private def ticket88 : Ticket true := giveRows box88 [] facts.2.2.1.1.2.2.1
private def ticket89 : Ticket true := giveRows box89 [] facts.2.2.1.1.2.2.2
private def ticket90 : Ticket true := giveRows box90 [ticket89,ticket87,ticket88,ticket84,ticket85,ticket86] facts.2.2.1.2.1.1
private def ticket91 : Ticket true := giveRows box91 [] facts.2.2.1.2.1.2.1
private def ticket92 : Ticket true := giveRows box92 [ticket91] facts.2.2.1.2.1.2.2
private def ticket93 : Ticket true := giveRows box93 [ticket81,ticket82] facts.2.2.1.2.2.1.1
private def ticket94 : Ticket true := giveRows box94 [] facts.2.2.1.2.2.1.2
private def ticket95 : Ticket true := giveRows box95 [] facts.2.2.1.2.2.2.1
private def ticket96 : Ticket true := giveRows box96 [ticket94,ticket93,ticket95,ticket90,ticket92] facts.2.2.1.2.2.2.2
private def ticket97 : Ticket true := giveRows box97 [] facts.2.2.2.1.1.1
private def ticket98 : Ticket true := giveRows box98 [] facts.2.2.2.1.1.2.1
private def ticket99 : Ticket true := giveRows box99 [] facts.2.2.2.1.1.2.2
private def ticket100 : Ticket true := giveRows box100 [] facts.2.2.2.1.2.1.1
private def ticket101 : Ticket true := giveRows box101 [ticket100] facts.2.2.2.1.2.1.2
private def ticket102 : Ticket true := giveRows box102 [ticket101] facts.2.2.2.1.2.2.1
private def ticket103 : Ticket true := giveRows box103 [] facts.2.2.2.1.2.2.2
private def ticket104 : Ticket true := giveRows box104 [ticket97,ticket98,ticket99] facts.2.2.2.2.1.1
private def ticket105 : Ticket true := giveRows box105 [] facts.2.2.2.2.1.2.1
private def ticket106 : Ticket true := giveRows box106 [ticket96,ticket104,ticket103,ticket102] facts.2.2.2.2.1.2.2
private def ticket107 : Ticket true := giveRows box107 [ticket106,ticket105] facts.2.2.2.2.2.1.1
private def ticket108 : Ticket true := giveRows box108 [] facts.2.2.2.2.2.1.2
private def ticket109 : Ticket true := giveRows box109 [] facts.2.2.2.2.2.2.1
private def ticket110 : Ticket true := giveRows box110 [] facts.2.2.2.2.2.2.2

theorem checked137 : Closed true (80,(⟨[31, 73, 137],[1, 2],2151305109,32,138⟩ : Node)) := ticket0.property
theorem checked191 : Closed true (80,(⟨[23, 31, 73, 191],[1, 2],68983090101,37,192⟩ : Node)) := ticket19.property
theorem checked367 : Closed true (80,(⟨[31, 73, 367],[1, 1, 2],17288955657,35,368⟩ : Node)) := ticket62.property
theorem checked383 : Closed true (80,(⟨[23, 31, 73, 383],[1, 2],138327348213,38,384⟩ : Node)) := ticket63.property
theorem checked1103 : Closed true (79,(⟨[31, 73, 127, 1103],[1, 2],2199685919517,42,1104⟩ : Node)) := ticket79.property
theorem checked1487 : Closed true (79,(⟨[23, 73, 127, 1487],[1, 2],2200200571269,42,1488⟩ : Node)) := ticket80.property
theorem checked2207 : Closed true (79,(⟨[31, 73, 127, 2207],[1, 2],4401366114573,43,2208⟩ : Node)) := ticket107.property
theorem checked2851 : Closed true (79,(⟨[73, 127, 2851],[1, 1, 2],550227054357,40,2852⟩ : Node)) := ticket108.property
theorem checked3967 : Closed true (79,(⟨[23, 73, 127, 3967],[1, 1, 2],17609002689087,45,3968⟩ : Node)) := ticket109.property
theorem checked4463 : Closed true (79,(⟨[23, 73, 127, 4463],[1, 1],2201186987127,42,4464⟩ : Node)) := ticket110.property
end PP77TwoOneOne

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1_H3_R1_H4_R1.H1 :=
  PP77TwoOneOne.classify_minima
    PP77TwoOneOne.checked137 PP77TwoOneOne.checked191 PP77TwoOneOne.checked367
    PP77TwoOneOne.checked383 PP77TwoOneOne.checked1103 PP77TwoOneOne.checked1487
    PP77TwoOneOne.checked2207 PP77TwoOneOne.checked2851 PP77TwoOneOne.checked3967
    PP77TwoOneOne.checked4463
