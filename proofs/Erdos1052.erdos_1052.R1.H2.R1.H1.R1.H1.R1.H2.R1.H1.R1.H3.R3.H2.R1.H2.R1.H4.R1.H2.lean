import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1_H4_R1

/-! Exclude the entire four-unit residual of Erdős 1052 that starts after removing 47.
The exact balance gives a forest with open prime suppliers 23, 31, 37 and 47
and three units of 3-adic valuation. While units remain, a multiplier below
23 can have only 2 and 3 as prime factors. After all units are spent it is
dyadic. These bounds constrain each successor and the total product.
The finite certificate exhausts the residual forest, including all three
minima that survive the initial classification. Thus there is no exponent
in this branch satisfying the hypotheses, and zero is a uniform bound.
The existing forest and row-checking arguments retain their credits below. -/

/-! The general forest enumeration and soundness argument are from the merged four-unit least-prime proof, with its original credits below. The residual state after removing 47 and its certificates are derived separately. -/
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

/- The two tables merely suggest proper factors. The final bit table selects where to try Fermat tests. A missing hint always retains the candidate. -/
private def hintedRejection (p : Nat) : Bool :=
  Core243Event.fermatReject 128 p 2 || Core243Event.fermatReject 128 p 3

private def firstFactor (p : Nat) : Nat :=
  let ix := p%8191
  let block := ix/64
  let packed : Nat := (if block < 64 then (if block < 32 then (if block < 16 then (if block < 8 then (if block < 4 then (if block < 2 then (if block < 1 then 0x263813c14e0002e7810c0002390fb89ac2021b109e80000000000d7fe5c09207f01e8a4c0c206b00009946ee00000002ccb7e09d2678c4c076119083819c14603d0d29ed42ba08b027816466a2f903080ef66e0000628000000dc907480004d7afb9c5931c167fff else 0x45f2d4113f1b000000000005960880f4000065021d49624e03b01d811c50606503384e436206b029811c0920001dc967e7da1a50328c1400024104b879c0ce0c1063f02431a10d04180f40000710000b8c33207f2e4866414607f162837ca360533f08276b364a3) else (if block < 3 then 0x23820c00004706280f421e0004028fec2feb5d0e0800013a000c5983c415ada303080019c6000045800034a00000002cc0fe15d000069400000000001fc000049420800120e0a742e859c836000000019c000095027800007a04919d84e450200053a93040da071 else 0x26782b40e21bb099882400018d1bb80f40000002128a4c14610f1258003aea1671b8800009e000105819c0003d145f80002ea0c501d820f88a000240b09415a16f20d800013a00000001b400006d0fb810c26600042989945ea00008a852c09e000024ed6421e16f)) else (if block < 6 then (if block < 5 then 0x465812409e1d301daca40ca00001d80000006f1294800000026b0d880000000a3fa5d5ac21a04309b80f4001c5500055fc09200005f80f409e08b060800008e26516e813c9620e3212811ca5204903683ec07a0e9021810c08e0b31468ca409e19164e81640cea39 else 0x3380000000610001c2400003d05f831435e2d7dc890fc0000002ed863457a047167800036203b65d80000ca09d25e80002967610000000412000035800023604302784653ee14b38f819444604314080f55ca06b000013c236071000020c08600000000f4000125) else (if block < 7 then 0xe982cc0a600001e811c000000000010c0e208b6e4856c65200002982d400013900029fc000000072814c1a635568f810c2ce25707d8000c8203b024822c00050b02c80ec8d22090338000eaa000000101c00000005f80f400052f0001bc58da0005e581ac0e2089 else 0x567800050603d5ee80000ca685000011c14638f0000224000f3130f814c0000000308000a1200013b822c00020b0308000322000c59829c000139035814c00000072c811c00000001e80004120a7051800013a04700002fc000000053813c00000001d897c0019c7))) else (if block < 12 then (if block < 10 then (if block < 9 then 0x54fcd3cbf64cd0c8859fd1e047d9d810c7ea8cb027843446604f15584dc0001b1000142478e209aeb80000000430c886ec0001510003c2c000043053811c0da1a3000011c0005ab036a624602000249837c27a000258813c3e607f05181ac0ca05926a85bd19608b else 0xd7da6a740a41b021859c10603d01d81ac116301027bdac00003b00017440e2000000000269e00029785fc000089000000007a0000fb80001120838829a8c0a606d02c83bc27a17b000013c0001eb030800031a03d24e9f4c092089224a0cc0d60f105fa014000043) else (if block < 11 then 0x7180000b22dd069828c07a03b000000000004702c800009209d02481841063a90e480000001010f5819465204907880000d61190ae811c18207100001c400003d032c0fc20e05306985ec15a23b588827400004700018440b24eb00003c426e06500000015da32b else 0xb6180003922d71f8800000059504a800012e0ad4d1e31c076000eb481242a204f00000000001df2d98b1407a053000019407af59033800000006512c8fec08e00002788b42362090a8fdd45ea0003a881945260592bbfb040860a7000038c000a85285bbe450e047)) else (if block < 14 then (if block < 13 then 0x3f81b40860610b381240000e5029800000023b00001b4000000023973c8fe00001e825c183e4f0248000543003429a554000000d9782d40001cf0000000000000021918c07604f2df80ecb3203d02180000000a704a820c4be33d19aa9ec1a60b30a5e9ec4be06d else 0xc2dc240000ef0c88d1c13a5c9021bdfc00006b000340414ed4f03287241822e736984f408625702cf84d85e00006980000000e9036800039205900011740000c702381fc00004903f8acc0fe043324868c0004a31bb811c0001bb02180001460df02c800043a281) else (if block < 15 then 0x2b3c35e0000f991740ca1510238274fa6b570000f5c09e42734e8e3c81200004584346ee4c78d0800096378d1fa80007a20b5000019412a3ad00001667be03d033812400028131ea08cd42511069800012e20b00000ec07603d00001af1fa04907780012e2679 else 0x11180000009a9038a0a53b20c700020cc17e00032481acb32000021829c34a083036800289a45d15081640c23b919e814c2961250cce3646761d3080acb439e11900005bc4ee0002e5a0ced3efa748e819c00004300005d4000da31aca7bc00004f04a84e4000000)))) else (if block < 24 then (if block < 20 then (if block < 18 then (if block < 17 then 0x2c9831c0da1fd0238000a4e08b04b86ec000000384800000003d000028c946000029825c00000014980000000471fe90fc0ce000410813c09e1af00002fd35a000000012557a0007fda9d40e223b092810c6521f70001444092067027825c95200000001c40b3b37 else 0x12e000918800007600001e80006b661102481940a604ffd780002c26bb0e79a740a626b0518000ca698901d828c0a6067059811c1d21333568fef46a20b02987dfaf606100027bc00014b1348d54b3211b02782fc00003bbcf830435e049027882c742133) else (if block < 19 then 0x2482b44a2d1f00000004a21af3b980007a206b22181c40000d31ac8000000000000000018e4c7000020c00061116e838c1e200004e98f400003d01e810c203f01000000013a1d3000031c0001011a3897c12e047245820c20e107086e26c1de3fb086825d3ea257 else 0x2740d7b2f04b8f7fd12bcb035800093a85f038ce4c0ca04902381840e30510368c4c2020000000ca483608b0b380000000004c7800012a06700004f455603d0001d142671050b3837c09246302184f4c1a2a101d80ecc5e1011bb80015e605911d80ec24a000)) else (if block < 22 then (if block < 21 then 0x454db20000000000232e5d33c8165196617033e2741464ff03080003be0ef000012625a28700003c4000b5d258901d52e2570000ff400004307280000a625f1ef830400007f0ad818416a06d027800027b2df00001260d276100005444d25b308380001ca03d else 0x23f80000000000f980f4086000e9f814c08e00003681240002d76d1872409377b00007ad107b5901e80000000002318b7413a00056080ed7d25fb0c880000da29300002cc00004913b8d6c0ce17f88580f407a0ad03583c50460000c888ec0001a30ae80001c6125) else (if block < 23 then 0x9c84940a6000000019426603d0ae80000ce0e33628003682049036800000016f01e810c14e000060834c39a4c14c2a2f4000115053ac0c00003b023aa2c00003d0003bbc12a06d227819c106b7b092810f10a0652038bbc000101024800078e10f07480f40da0e3 else 0x2c800008e1070dd8a3417e00003f890436e000000054417e10d000149c07a00001d83040000000000000116ed50838c7409e03d01d819408e03b91b8000000049000019d43e00000001fc5ea09704bc714c9a06701e80000a60e30bdaca6c3204907880f4c3e83f))) else (if block < 28 then (if block < 26 then (if block < 25 then 0x2c800009200003680f400006b000018409e03d0568f1c0b20002d680001f6167029800066e00000007f420e2d701daf0c66a78d00000000000008b4957415a0952458000dee0674d682b465655702180f40ce000410afa40ca1a30869c241120000000acc0e2061 else 0x4a834c80e24b00000ec00000008d800000006d04180003e65c904580ec1060006c2825c0860c125ece04076000000019408600070b82540001cf549ea9c16a067000087412a2f908a800016a00001d840400006b0ae8000000047a95b2ecfc33f90000000116bb7) else (if block < 27 then 0xc8812418e0006899e7ceae0002df800018ab51021858462608920481ac0876e100000f42c20b5024c2ec07ae7512c87dc09204310580000c2000027874c27a03b02c86ec21a03b10480f48c61b74f582d40ca0431fa80000da0ef02180000da00014a80007ca03b else 0x3f837c84a000000031c0a680f000000008600004480f592a04f149813cea24094658e5c15a05303681c4182c9530b819414e1bb267838c000000000011c15a1cf02781ac4960002e58d544ee03d86480000000c7000000021a053959811c000000000010c166000)) else (if block < 30 then (if block < 29 then 0x698ee412e03d029813cdfa000000031d02a0006758000000061180945c1de00000036dc22a000000194ccfe000f0b8ddc000199044800309200007d83ec71e607069812410608b038800039e3df1408a4c4be00005a80ec16605901e843c09e0000388eb40002dd else 0x23acb400004f03880000000002ea811c39a41900000031fa1cd04be6ae6d203b000019c49661100006bc07615d00000f416a0c705a834c1be0001ac859c1be6df5a3838c001bd901e811c1a7faf1808194000805023af7400000001eaa4c0000950718000086053) else (if block < 31 then 0x5bd800008f6bd027928c8861511c583ec17e0430218000000679000011f1b206b00036dc3a707b29485d4000043024800000000001d85442c204701d83ec10606b04e967c00011909c87f56360c188a80002ce35b04e8224b5716905180ec00000000000001a632b else 0xe7c3041167ed030911413a07f03280ec6b20490698b5c08e06700039ade520590b38a540000c5044812454a00001d90940da1eb08d80f40ce0ef032811c001b3b2aba6b408605303880000000890000125d2a067069800008e04f04e800000000004eb2441067d3))))) else (if block < 48 then (if block < 40 then (if block < 36 then (if block < 34 then (if block < 33 then 0x5f85bc4960df222ddec00050306080f412a00005f8126b3606d060800000006b1d0cae40a6000000092e14a00035d80f40ce0b57ac800016a0494658000832f2501d873d29206737ee0d427a60d027b244c2e11913480ec2ce0490db820c17e2f9030837fdc664d else 0x2e6c2f608312885fc0ce28368183c43e65fb1f281fc00007f00001840a61e7000028c0001b16d5b2cc000053221800016617514081fc00006d00005ec07603b000010c22a161000012412a6a3146b554c5e1cf000020c2c208900001ac796257146828cd8a000) else (if block < 35 then 0xc681640cf2d1023db84092000000000014e7576e6800000000003f822c7be5f304584cc21a05304594240001eb152822c0920000808c140d60000248dc400017f00002cc0761e703f800007638b023800000003b00009047be000041aaac000000f8d811c00006b else 0x1f840e23f50a8800000006db549744001aad1ef8f5c0c20ef035829c18adfd01d800014703f0bf84dc076065518dbdc0000000b380000000000fb80000862cf021800007702b27e8ee414627700000007160895cc8bd43be00028d988c00014b5679b3417fcb7)) else (if block < 38 then (if block < 37 then 0x1b3408622301e81844660000bfa374a5ef9503081c421b2b500000f400007f249800000007f01dbac411260700012f43637e10b38000092000024b4b4232f313ab8c742ba0c105a819c0860000000304d775c1224b9ac0000c7000000014742f05f859c076241 else 0x13c6b606500012c41de16f0c2864407600002189ac0001bb00000000fe000078d06c0a60a71e3c2444ca1d305f80ec93a2f904b800007a0e901d822407600001e822c8920000448000000061000000000114700001b400015d0000000000425000031db92095) else (if block < 39 then 0x2c819c07a03d000018782603d000046c3620000b08a1c0da00016b80000008cb038eaad05204300000001c61370001bec000115051810c5f20714fb80ed00a000258800000014b02385bc07623b663966400007f000037c08ebcb056800104318317185ed106000 else 0x6705680f400052f02489ac7960a700000002de12541f811c00007f0ba80ec10600016e81b459e0a707d8000000449000203c0cfb591e583bc75208b00000004d20001cb81b638600003288cc07a03d02c800000023b45280000013df01e8544166065))) else (if block < 44 then (if block < 42 then (if block < 41 then 0xe15819421a0c7630816481e0fb000034c24a0671049a8412a0959b397ec0000000ba811c0002b3149800014603b0a58000363c8b02480000ca7db12b80ef7a20ef033813c00003d203f5740db9b10b3800000000004b88b48c600013b8000000061030a01421b279 else 0xb6780000000530a8811c076065000028c0000490e980000001cd024828c16a0003c5811c4be03d074816407a03d07d80000920a3000654427a00000001b4752959150800000003d000029dcea2f502183155573d58b482fc0760a70000000fda08b062897dc5e049) else (if block < 43 then 0x7dc96200005988e47ca000056c51400003b087874c092101051810c1460496c0849407a0a704a8185a3e04901d814c97aeb101d8574076acf16b81c41ca13d293800021e000b2a8db4bce161000049400152b4a681641de00000001640921c1000000049603d else 0x568a4da5b625c68800024a11b05982fc00013301e800018a0b5000019c27a03d0dd800000000026a8000106191ccc811c2f6000060825416a4eb567abcc000000b93ac542de06d053828c15a8590000000001e1701d820c0009f507d80000c204300001ac00008b)) else (if block < 46 then (if block < 45 then 0x74b104106e2768788cc093c7304ba52414eeb700000000000001598394fc2000140a7f414e3e521f829c0c2cb93e694240a7591000000000011b01d80ed4fe6fd0d180000001671ef82fc00008300000004d21c909c838c08e0000248a0c81206d000374c000101 else 0x11680ec11610f0000000c1a7c938f830430a0fb1fdafa410603b0000f7c11200003f800000000000001240a600003f903d80f2370fef58c1de2094c4819c526053000000080e049044800007631d04e8000b9e0658108c1400000007d8f7c2b6000000014c2ce4eb) else (if block < 47 then 0xbf800007ad1302c843485a0c12df81244ee04302187343be08b041838c0c20b305a8b5c26e00000037cc0a633b072831400076d05980f664e03d0718000c4641b02184640e20530000a3400038f70b80001820000001a0c092061072800018a17f04180002fe7c3 else 0x6c3852c0da06d5ab846c00005300004f40ca000080aa2c000000000040410633d033800050e000060928c000065051829c07622300002540863e501e845434600003382240000d30002af44eee35062800024b35d00000f423206d021d0ec9822bd0b78224000065)))) else (if block < 56 then (if block < 52 then (if block < 50 then (if block < 49 then 0x6fb75408e000000000000006b03082d40b2000dfb80002320005c9811c0c21af27f81ac1ca0e920d913c000000027810c10603d032820c2360000b080f52be04702786dc4b21a31e880000001e70000184000059000037c15a00021fb20c27a00056c8454202000 else 0x2780000863df00001940d63130000a1c0c2000e9c81fc5ae23900001c47ae00022ed4a400006700000f4c460b300077d4dbe03b02481640006b900000ec000047207810c1161f7021825409206b0000bd50b2287efcd6d417ea6142f834c001537029888c6e6053) else (if block < 51 then 0x8782b4236bc3155810c0920b3000000256a00000000000ca469e4581ac1a60c721381b40d644304a9d5c0013ebc1a98bc0011d15f0814ded60002ab88effc210f509ab940000000248d64926443000077c001db7588888c07a11900000000006170000b8c000065 else 0x2f38f2c0760df5cc80000000c7021c6340c2083ada8000086000194a27c1d26111719f6c16a1a30000a9400003d000011c076000074857459e1d30d28000086000000000009e0b3036837c1be15d05980000001a500000004d206700002242c200000027ac001093)) else (if block < 54 then (if block < 53 then 0x1d813c0b20000248e8400000002980f411204f08c8fc436200001d819407b19b05380ecc5e000141973c14e0d3035800072ee211d08b3c12e1c90000184000e9b41ffbbc26e06b22e800067606b5c984057c2000000217c00003d1af800007a06177c800013a000 else 0x5fc09233d000019400000004484cc0fe00031e800007ae6b00000001be00003380000d671f0000000b9200000002d6302000159829c0ca000134a30c0920b3023812475a000e5a812410609703385bc22a12500000000d6000074b7240a604300002251861f7) else (if block < 55 then 0x87800059e10f04b8acd9e2000000140edc203b060820c00022342c82fc0b207f087829c00006d023c0850a60ef2df83bc1060a705a81fc99e000000000008604f02192740ce0000e9822d5da000063819d3de28164880000004d5000295c16a05902483c4092067 else 0x1d84f418a0000309754a3610f02c8d54d0a167d7d955c000f9500000ed17e0430000164ea20002d3a41c00005900000000000001b6800045a0670358bbe34200001d8002c6600046d80019c60890000a84be60000c8822c0000ef1bb812400004300020fc6aa061))) else (if block < 60 then (if block < 58 then (if block < 57 then 0x1048cecf3a0000a8810c33200002780002967572ca800000059f01e8695d7209504182cc39a06706f818421a0a71d6841d582000029846c24a0ef03280ec20204707185740001010e0b8250a2fef0c2f6dcb66191000000008e6ad072e46c0000e300000000fe053 else 0x19e1e615b0218274000000000000018e9c70838a3420e175000011c08607108c80003ee26553d80001820652cc99fc60a5f30000f5c0007570001b7c0007cd01d81643fa6cd1b8828c63a9c700007040da000000000012adf32c080002a325f2c79a0c21bdf5) else (if block < 59 then 0x3f8000086000fda80000daf0b080800056610f05f813c09e000086bdfc09e00002c80ec1a60000c880000ce000053800008e03d31580f40000000c680f4000dc700004940000e500074840002831dc86c41ca00034287341128dd0c296cc14616f0e087340000b3 else 0x285820c16a0e3051b16c09e10f05a80ec1060bf02381ac00085d03594543760490000000602000daa820c0b200007d8000086000045840452a061000046c2fe2ab00001fc0a606101d837c000000000030412e06d024fe644a21673a281ac00014b26382d40ce0b3)) else (if block < 62 then (if block < 61 then 0x2482d409216f000029c000067fb3840400004f03680000da000087811c12e12500001940000002e8825c09228708c80ec0920590ae800000007101e98f407a40905a8d7c1c604f00019e41d20b306080ed7ea000086820c1a633b0e08000000000030813c000e7d else 0x23b43c16629507883ec2de04300006bc1a6000134841c18e07f0d181ac31b89b051b72465206b01e80000760c550980000a603d0000f2c0a6d551b899340013930e9a5340000e5021a8840001af00010642960651eb8000b7e0000000000000049044800021a0d3) else (if block < 63 then 0x21680ec00007fac1810d6ca04304580002676d914081243be859030813c66f1a50d8874d96a2652df825c0002f5000110c0008290928d640c20001af80000003fb0458a942c213d149935407600005a800000000000058547a2223000031c31a03d000000015a000 else 0x2d6a29408e18d06f882c000000036814c0761c903680f40000000b7810c9fecc701ea767c9a04303891a40cf9a902481fc16a06500000000860ef024819c0d65cbab285740001850000000202043180874c0fe55100001b62de0004ac812418215b0238f45d2a04f)))))) else (if block < 96 then (if block < 80 then (if block < 72 then (if block < 68 then (if block < 66 then (if block < 65 then 0xd2827400000010e819fe9200004e8b3c0ce10f08c82b4166137000011c14e18549184040e200009c80f40ca000087800058a000000019400116f033f0f6cd20df0218c4c0d603d027819c08e94dbf9813c11203b30b872407607f0d2a9fc12e0c517180edce249d else 0x4aabeec0000bf02787340ce1fd00002547ae000000000000062b0ae9124c1a2570ad800018a0ef00001fc57a07105381ac000043e9a80004720d32978eb4b4e09700000000001c9024800008603b024811cf9e06174a80001169f702184646263fb000094408e337) else (if block < 67 then 0x11d813c0010c100001c42ba06503081b40ce4930518f2c2b6000000000031a2390218000000da3b37811c0000bf01da4bc000000000144407a0000000002dee0ef1e580027f2000000000228a1c100000003624bd00002cc5ce05904ace2c1465b3 else 0x24973c2fe03d044838c08e0ad03080004a2000000010c09e000000013c0e2bb900001ac00004908c856c0b262f1a3843c3920ad0000cacb56935000011c1a600005f89ac07708503581c4ba2000063811c0000002d9972c60a455104822c0000b51e381244ca06d)) else (if block < 70 then (if block < 69 then 0x4d4856cf8630500071cc000115053dd0454206711684dc000000024813c086acf1628db4086059032800000003d02981b40a616f02782b4000089000068c2ea00016e882c0a60c102380000ce1cf3e680000b24c7029825c07b2530278c7400028d072800009217f else 0x4288000000000023abc47a20bf00000ec3820e5125800024a1af159856c0a6000000020c20e000044810c2ce083074800051a4090001dcc0002c50bd825c0fe4e103381876624d55308124aae04fced80f4001ca5029819ff2f61503580002021e702c8164752000) else (if block < 71 then 0xeb400003b0001156c6603d05980f46b3c8134280001a63b336681b4116000024810c0862510000dcc0000000000b9c30a0002ab8001732b99c7280000ca00006f83945ba03d08780001d265b077814c0000530002bc467600001e80002ba06109b9e34266047 else 0x389800016a0000000184a06000032837c0012b300000f400000003584040a64810248496b9a1b100003040ce06b00008e44d2125000056f09a10707481ac112449062822c07a07103f843408f2790e78a1c4765d5045829c23218d03fcdb40000a7986a3bf6b217f))) else (if block < 76 then (if block < 74 then (if block < 73 then 0xc7582540d61cd04e822c0921df37885d42a206109b80000002f900002b4f3e03b03580000a6277c729b4c4ee03d03f80f4000000086ed640760007a382b44d605319e87ae216125035814c91617b00000000000614a4879c07a761e9080f47f60e3e84846408608b else 0x2c846c00003d28880000008831e3834c182000120eac5052000038816427a25705982fc000000077a32c0da1f704184f4c8e00001d9f4c000000029b0bc0000fb0cc800020e00000004040001510778fd408e11908a81b408e07f37bde56e821cf9c5c03c0c2000) else (if block < 75 then 0x21800007a04704ba08c000049000000000017b2e88f441be000000014c146043000013ca4e04f000068c00000072585ec00006b0002084000000000000007a13728886340760b502480000009c7036b0bc000000000092c4b20673e481840007450518184001039 else 0x44f83a40b21bb1c58124cca16108382cc0000e500001840ce000027813cd0600002480000000650000001c97609083b92c0c233b000135415a0530998000f6a185000442c6b709dacd8b8c00000003f800012ac2f00001640009a900008cc09e1fd53f873400003b)) else (if block < 78 then (if block < 77 then 0xf39bec12a0c106fa0cd046047072a0140000955a380ec0001df01e8eb42ba00004e89dc0da00012580f7ad2000086849553206b027dc9c0a6000021800000003b00006ec34a0ad02788740da00059f822c12e000b03864417e00008383ec62628d00001955165cb else 0x298000d06000000000000177b030abcc17e08b00001240dbebb73a80016a27cd1fabd0c00150b078c4140009ef23f80f481e14b04186c415a03d00000007f62bd023d50cc3e16142880004ae0fb00043f426e0471b8825435e04900002740000ad549819e46e03d) else (if block < 79 then 0x51c400000003881ac46606b029840418a14b02180000a606d035810c11216700050bc4ca06501d831417e0490248124001d7502782750a603d0000314076137000582423658f1508cecb660fb0c6994c000000000014c72e00080f81ac0000fb02c8164000000 else 0x4cd81acf9e16f030873400016f000018409206100002fc3466f7167800016a000000074cd4645d041f3e466ec9d588834c0c207f8b4e12414e26900017ec14e139023825400045d03582b43ce00005681241e20000bf80ec9c2097da3828c0c2089051859ea6e17f)))) else (if block < 88 then (if block < 84 then (if block < 82 then (if block < 81 then 0x2cc00006507180005021cf0002cfc076377062800024a00002cc51407a17b1ad85d408600028d814c0e3d753158bd4266d8103880ec2720bf11c86c407a000000011c000000000038c0006a1b6182b41160bf00000ec1a606104e87dc00010727e8124000337 else 0xbd901c08600006284540009591d9873c00017f02c800023200035c8002b237bf05a8124000059b0480029aa000146954446600022e82b41160002348b8c000043029814c35e9f500039740d605301d88240000971cb819c0004e103085ec00005377693ac00003b) else (if block < 83 then 0x6640000001fa892c0000bf0328000b26061000019c2ea05311182cc08e000053810c0006fb5db800007a000000118c1ca167c6c86dc18251103f8194e3e00003680000001af00000000001f717a81659e206107d8fd40000653ed8d6c0000002fd8305066089 else 0x8798a4c0000c519d800012a000051843c18e08b07480000000002d3829c1120830000001646061027882c18e00036c800016a10101d86140000c10328c7400000003680001bea93000113cc9a04f00001c41ca0e328480017ea05902481240d62bd05a83ec21e000)) else (if block < 86 then (if block < 85 then 0x23aa5c1060df044800014e2cf021820c07a3f537e87f40001073428003b8a09d02c888da420bf28493341ca04f01d85fc000000069813c75204905a85ec3ce04901d80ec00008b0cca71c16600027f8000a2e0c516e810d53e059000000043a000024828c0003cb else 0x11982fc6aa0004fea6a423600003f82264e20470001c9c07a17b000000007a3710c880000000004af819c0861df000000015a0970e7838c087f7b0000000000000e1583ec0a60b3000010c00007130b82d434a000260aad40ce28700000000861919f580000b2cb3) else (if block < 87 then 0x43413a000024f5ecf8618d045811c000517000019c0c20537dd909c0004690698000000ce3000012437603d02980003a605309e811c0b203d00000001d23d700001ac9c216f03f906413af47c998f440008ad05a810c332bcbbf9b1041be059000000014e14b else 0x1db4b4000a7b00005d5efe18516280001a60000000000d0a4fd0002a6434bf750000d7cc9200021f819407a049000082c0001c9077819c00008901d81840000c501d800104610f11c813c0a600000007ac0000bf04a846c00004f027897d46220900076241be043))) else (if block < 92 then (if block < 90 then (if block < 89 then 0x251800000011b000038c0000000000256cdaa937108464c8283fb91846434607f05385d700e2ab0001bc400000002182b407606700000000002a501e814ccb600003382543ee78d0000a0c0c2137023846c18260700005d42ea043105800008e7cf000000007a000 else 0x3080001be0610e6ac8c15a00000000f4e8a000549856c0006a3000000101e000000248c35e061617800000000009e80000e200001e877c09e17b02c83c4232000000011c07a000074829c0000fbd5382fc0a61f30218000000000056895c14604f000011c2b6be9) else (if block < 91 then 0x1fe8d5431a1eb2ab945c1c6097000000036e06700001640000650000b744be13d0278124946000000014c09e08b16e80000927ed08c90fc392af108a86c4086be103f933c0ce00003380ed6461b70004eec00000004a829c09ee3b01e814c9c23710000124112000 else 0x27811c0e22a5033b4ac0d60fb000266c0000a3060819c0a620b0b38b140004b1027877c00004300002540000000001bc44b20610000a3443a00003f92c5b029590838c4c0000000728cec24a09500000f424a0c700000ec6022bd14181ac2ba04f04582cc0001b7)) else (if block < 94 then (if block < 93 then 0xc885fc000089035846c11604907d811c000101000068c66e10f10588cdfa20e33b98f9400000002c814c00006b0000f5d4f60000d2846c08604700001c41c60000a581972a20e9b768aac0939516088f4411204300000ec08e000000133c29603b1aa82b40001f7 else 0x72580ec000c95000000029605308d8001d6e0490000276aca8c300015941ca1cf16b80003321eb03facb400000006f800031a06125e83041f606730f80ec0cad2107180f4b2a053000072418a96b01e983645606d0000a1c0001a3000000359e0530538cac000053) else (if block < 95 then 0x284837c232c950388bd48d228304e81fd65a0ef000000043a067024931c000047308cbf40e2059087816400007f00002fc000089078800000009545e864416608b159882c13a05338f81b400017f021846c2ce305000018408607100012a46aa0952c080000a63c7 else 0xcd1d13426e0c52cc877c00003d063b4b424a22d072829c0ca76d01e81640000b516e973c0caac17bf859c1be067000000007a44f2d5a78c0fe07f0218ecc5ce0a3b57800031a0c52f98be40c20c7036846c0000ad09cbb44506709000011c0d611926083bc00038f))))) else (if block < 112 then (if block < 104 then (if block < 100 then (if block < 98 then (if block < 97 then 0x60581ac000059510818400007100032d409e00003f80f4e9f99703080ec47231d64891a40fe000000037c24a5f307881246ef80724e800016a5f302480ec74203d1b9811c0d7079027945c5ba00033c822497a000578924c13a06b04581640b2107a73813d0be0e5 else 0xc8e053a73837c0774710005ffc18e11545fe84576e00001d800000010d04486c51d224b03380f41660610c280ec62604f00001ac000000059822c092053032830460203b0358000000000d7f837c14e000021800013a00003584541460005f0822c0d679d) else (if block < 99 then 0x2380002de2410000d578120ad027c49c22a1a30f580f421e053324816400000000000eeafa0c10298fec1ca08b09b80f41464ff000025460357d0568000076000000010c08e00027f89a421a2f907de5e624e06701e84640000531288b1400112712f829c0a610f else 0x189838c6e20470002a4c076dfd311818420204702780000c20008d0854408e00000006dc0d606b1fa83ee70e259d97972c31a3130598000000053023cacc00004f00000018b696b207869490229300014bcd4204f00007043be0000238cec626000530a374362000)) else (if block < 102 then (if block < 101 then 0x628404000071029825c0dadbd00000002fe3470002fec00000004b828c00024b0d8aad46be000419839408e000105825418e4d5794814c00000000028f424a03d000096421a0bf1628124000ae710e825c17e00036f82cc00000002482243ee0e969e80f41a60a3 else 0xdb80000000430fb872413a043000030441241b04ab794aba0c100068141c600018080f40920654c7cfb409e31302484e400000083488ec10675701ece74c925d100001640e200019aac8f99211501d813c78e0430000905db606b036813e46200000047ec07a06b) else (if block < 103 then 0x5a9fac20e00009e8001ce267f0c8800007a2690388002b6a925135800168e000000056c2f603b0328a0417e04f00003c40b25290000a3426706900005ec88604705384f407a31d00000f418a00052b85fc0ca6f71e587040001eb0000b5c0000ef05f80ed30a059 else 0x92bd6414e0a709994a40000b5000034c0768bf00015440da00001ea68c000065d448a840921af284890400010100052c424a053000010c09e03d00001c41e2043000014c0c20003a78d1c00022303f831c13a0c516281ac12e0c55c980004b200025187f520a2cf))) else (if block < 108 then (if block < 106 then (if block < 105 then 0x10c1160000239b14c9a00003582255da047000582411600003880ed35204330ba0840866530001d44000115b1983bc000199033a98c0fe067021831c07a0657a386dc0e26bb0000f2c00019105a800021b9b505981fc0002690308000d7616f021e9a4b96097 else 0x34840e200000000000000ad00002fc6020000000304d760002218454c83615000019c000bcf00036f40013d902780004d200028a81c40005f38a38a541c60007fd81b455603b42f800000000000002540a6061000408400004f023a4740e20e9021800035e043) else (if block < 107 then 0x55e846c07a0b30808000000301062906d4c200004e8000117087044820c1462c58428001f5a00000010b400008303883ec00006700001ac00000000013045ce000000037c0a60003f5819426e27701dd82409e03d0358314c57aff00000ec27203b16b810c07a043 else 0x2c9e7441608942c80f400006d030800008e0670238454b5a00004ee9a400010f02c800039e0c5ae68002cda13d02380000d6577051810c1be00000005bc0000000308acc07a059044814c31a00000001c41460ef01e80f409e0474f1811c32238f033800228e000)) else (if block < 110 then (if block < 109 then 0x12c45de03b000022c14610d00001ac4122e700000000ca15b060819d53204f2858274272000030846d286ae7c72d284fd60f1063800000005901e800007604901e800179600000009ac14e083000016400010702c800130a48102484cc556043000792450e03b else 0x30450e2185021816430a09702180000e203b01e819414e3b92c9fbf70fa000072e73c00016722480002020000bd810c09204902c9c2432207109b800038233700024bdf7608301d811c3a609727097cc0a77b90a8879c2961bb000000026e2ef000010c0da167) else (if block < 111 then 0x62843c15a03b00007cc74200016780f400003b01d80ec000d8b045811c076e1d021bd0c2a225913b800007600008d800008e0e59ab8616dee000000000000000019581fc0d60ad000010c000000306822409e00074d813c000e59024811c39a3c706380002c2000 else 0x3588e414702b044882c1f60e5023810d2d61eb00004cca2a06500000000e25f300001240ce06705682543824bd0728194ee60e50000404e4e00000004f4db20e9d7d800051a000128828c0921bb03889a4b963b302380ec0d649303f800007608b000025d286185)))) else (if block < 120 then (if block < 116 then (if block < 114 then (if block < 113 then 0x6281c4087e0102181fc08622308c9e740000b303683bc0003e547a810c08e000fa5e31c18a061000043c0a6000045800007a00004e859c2960000c6811c00035b0001744000000c03810c30b4e704a820c07605344f834c39e3130000c4c08e095b8481642ea241 else 0x188c15a000027810c000000e199b34c3ebdd04589dc17e059000022466a047000082426e000029813c0c25c9000029e122049000010c3220bf024818417e059024814c17e06b000013ca2a2c501e849498e13d0fbb38c09ee2f167816422a419177b1b4a1204f) else (if block < 115 then 0x2c89ac0cfc2d0004e4400015d051ab3c14e00009e813c0e2000000011c0000e3000073504600003f8394000a39000013c07a115000266c0000b50000e5c1460a34aa800031a0a3000019466e04305980034a30af09c800021e6f10e781b41f6abd8f780ec0000e9 else 0x4b80f41be0590278d54086043224e6c40009a35dc827400003d1c584dc12e9f70e993f400038bff9822c20e36d02394440ca13d14a82ccd0a053035829de8e053a9482b417e0c5024841c00025927f9f351b6000021892c15b6d3059badca060bf10481b40da000)) else (if block < 118 then (if block < 117 then 0x2c800130a3770218317a460f1000022c000b5d02c819c0013ff0298a5409e065078bc1c07a08b14083bc0b204f9c082740000c11d981c427a1df54980005020004028acdc961371d9ab941160c52ed819c0a6000911868c0c208b2458000000ce500001842c20ad else 0x29810c36200004a80000001b7029f38400055102180001f6000051bbe43e73d9077b9ac84e00000001ad8ee37701e8f941e2f4d02c827524a19900000013ee0b5000037c07a15b9c08bbc00000006f800306a083051a9ec3fa95502781ac0b205325889a40ca06d) else (if block < 119 then 0x9e882562a3d102c80ec001025023813c1be000035819c00013704b8bbc31bc4f083879c00102198c99fc0d600006f82d409e095036890555607f04b800000028d9bd83c42b61e70000000106bcf1eb87ac1120530459db54c626907782fc0b204901e819c93a03d else 0xdb5812409e23b032cc1d4f600000000000b2000bca825c0000e301d814c1820b518e8bd424a107060818414e23b09b8574000000240c58c00003d01e814c086223035831400000005ac07c0004ff023813c0002a101e829c00003bb57949c166000d91814c1f6000))) else (if block < 124 then (if block < 122 then (if block < 121 then 0x1d811c0000430a8825c11604f125819c12a000000014c21fd7b5b780003a61910b784dc00004f07181b400010101eac440a6167690dfffc9e053000018408e3b928880000760004af96ccba325f000010c0a603d02182d412e000323877d066071033814c0ca03b else 0x15587f407a2c5021963c092fa134e82d48320003edba1d8ee8c30000fec1be0c102788ec0867eb000000008703912b82ccf1604300001840920000001ab40003cb07d918c09e13901d81b40927c30001d442b6000000016400109d099810c07a00015e81fc000083) else (if block < 123 then 0x172c00018502c86640d64ff68f828c50603d000013cf8604f05fa5242b6e9512580000b220b1e380001c604f0003ae400017b03380000002950000184f923fb03281c427ba11024827408600000000ec27a0473cf8acc0003df02484f417e1670000003b0e7d3 else 0x339d3c00026b28b8e8416649301d81840016e5000124c092059024abb40000df000020d712bc3023f04c00013d6de820c000067023b02c0b367500013f418e0b300000021ce23358a814c000b7b1ada9d43be15b11980f4272a3102481c412e000024872409e15d)) else (if block < 126 then (if block < 125 then 0x808a0c0920ad023895ccfe0e30778614000293111828c18e000078a6140ca03d08d813da1f2af23192a42c2000027a98c00004f00009dc7ca03b07786bcc0e21d1198e2c00003d01d85bc3220c5024840400003b086a8f55da06177784e418200005a814c07a053 else 0xc6b83a40a60591ac85841e22b3c1a81c41138eb044834ce4e09504181c42ba047051830423204900013f5fde23b00001c669e21d16e841c12a06701d800084e000000000007a00005383a40c2000000181cb5a0000001b7c30a0a30838cd4a2211b30b897d732065) else (if block < 127 then 0x3292a408e0ef00009ac08e03b04b949c0fe1330b380f466e06d2e8887421e17b62d80005023974c4822c13a04303f810c0b23470000d6c182067537887407bc5503281940e2000000019400092f0c28af501e5db07d810c21e03d086b2cc106047cd4822c1f6107 else 0x11c08e04901e827563606d0b7810c56606503283a412a06702c820c4be059245813c07a3a103282542c2000000038c15a09732a846cfb604907dcf0c16a8bd000011c6bea49027837c08e04305a831c0000590d185ec5ea0c505a80007be35932ac4540762ab)))))))
  (packed >>> (13*(ix%64))) % 8192

private def secondFactor (p : Nat) : Nat :=
  let ix := p%2039
  let block := ix/64
  let packed : Nat := (if block < 16 then (if block < 8 then (if block < 4 then (if block < 2 then (if block < 1 then 0x60903f32604705a816412e52902c80f49260a70c2816444752901e810ed2e35f0218a1c14e065227822408e14b086810c2de151141814c0d6b93ce781860720610999f4c1a60ad0248d6c27a04305982240a6053dd380ec3ee2ef1eb81240fe0b5180846c15a7f7 else 0x32841c092397077811c0761eb1b894bc07a12504a8407c7b21f03085d56de07103683ec57a08b05f810c1a655d69598ac14603d030814c0d605992384e41dec733ab843438221d05990242de4270308b3c24a0e5407a2940ca065492814c4caaa903680f5d86ec3) else (if block < 3 then 0x2c080f409e0a3e708254be604934e8d1de0e08b03081fc08694d0ae84661221bb4ac828c1120671aaa6241461bb0e981640ce06501e88b40da2f91b882cc112f4311680001de0bf0b7800008603b0a8822597204900000ec16a65b05696540927b5023814c4765a7 else 0x6ea838c0920e547781ad72620904a88b40e278d036e6043221c901da7d40c208302781fd2d604f159820c18209d03680f40ca0470779d443920a708a969c5664815f480f40ca0a3231879c086f31053c09728a067482890417e75758a84940861f72d9b1b415ad21)) else (if block < 6 then (if block < 5 then 0x3385bc16623303097ec63a0ad19d81fc12a0c5038814c24a04f04b915412e11b05a819c09252706f816434a067ecaf42423226b09c83c40ca33d02c8f9432207f15e819c08600012b814c113567341819c0fe49d18e816426e0f1a26b7340da269303820c3920f1 else 0x9f581fc6e203da95825c7421370002a2c32206bb3a84342b715903584dc45b7f5a8bfb141e20610c2c57c08f87104ac39c09e0472bb8964092cf77a182fc0c2071000010c09203b864813c00011901e80000870af0b0816412e2dd224920430b025efa856e20a7cd) else (if block < 7 then 0x3c685fc0fe56527e80ec52685901d810c45a043053837ca4ee0908d976c092bfb0368e5c1be2b37e882740a606707183c424a03b0629d3c57a15112f8a340861cf051a3e41460610d786dcfc204937d800012ea75062843c72e1fd0fb88cd8c2089063827412b6d3 else 0x124000065260c1444be50934e810ce960f1000106c24a52f03f81b5fde03b01e8404c9a0b501e82b433285d510811c0fe9f5033812451a06501e83ec0760ad6c5811c12ab7b01e838c076283f60829c2f604f07181842960430ae819c092119077849410609d))) else (if block < 12 then (if block < 10 then (if block < 9 then 0x2985ec27b06915084f4ccb343060837c7be1f70e981c49fa000060800012e03b1c5812409e7c93849a85622065023ae6450e301027845407a0e50b086ec1a60970248cd4092aed00001c40e33d505fb5e412e7e10c8829cda61fd32998f400004902980f4ea203d else 0x4e800066a09d1f2b31fb4e0b3105814cf9e1f701d81940b22b30bd81940920a309c80ed47a000612af3c00051503fc7bcd5afbb01d80ec0da1b70fe811c7ea1c11d080ec2fe0d302780f43ee191000031430a2a5000066407a3a903380004a21f701e84dd1ea083) else (if block < 11 then 0x434897ca2e06d03280004120f103f8000182679038933427a06d11d80f5822aab0d781b407a059173d86c1d32b320483bc0fe07f105dad42322dd0a5869407605305f829c0da0b3021819c3460659ae995415a04302180f42f71d704181fe68a09763082fd6ded69 else 0x8c8af46ee4490e9822c0b357f75c96fc09e0e30db80f673a07102183c46be0495e583040cfc4f03681241ca0650249b141ca133260988d00a24b1afa5349fab6f09cb27416a19104e86942a205336989442a207f01e811c1f7e1704a822c0a60b302185bdb1a10d)) else (if block < 14 then (if block < 13 then 0x718a4c0c35cdce385fca060c51058b74a1626508d80ec4ae6651498bd40c200031e828c3fa0435608194a4e0bf08a80000da04325e868c0cf38701e8a1c1c604702482d41e203bfb3825ca2a10f099946ccfe6fd02c825475af590c8822c0760531bb800007a0b5 else 0x27a71c16a15b1048164107a0505381253460df060d4a40920fb0c8892c16a03b01d810c09e03b06988e44d203b7f4beb41077e10248000eafd89c3f81c41661c905ac6ac12e04302c831c09ee210248a940920830928184be659f155b2d408e13906f81b417e06d) else (if block < 15 then 0xe4c859c13a3b301d98ad8c213968984e415a08306f83040924b10ae810c0cfdd762d800039e8bd3e98125f6630506081b4000209294837cc2211b0ae80f44460c5038a26c0da335036cb440920f14f1810c21a00004585bc346f3180182b45f210f01ebbe43ee0b5 else 0x1d810c000049128810dc2f139030888caaf36d069d1d42a204f270873446611b596f13c0fe1751ad8ddcb5a3c7056825c30ad1f06081c40d6043d53922c0764c761784e424a12501e81645260dffce80003be10f01d9d442ce1b708680f412a03b16e810c2fe047)))) else (if block < 24 then (if block < 20 then (if block < 18 then (if block < 17 then 0x533895c07be3d000010c2b6049021949c6760e517c88e422a0000000dcc3fa1370d1825ded600011c828c36e3b905a82b407607f05681fc95234737ea4740ce061021843431a0a3e09838c12a03b023a87d0d20a703886940c203d171945435e305116a7bc12ed2b else 0x74ac8c0ca16f50f81640ca089021a3bc0fe08b929811c086cc702482242c37bf021f8078660c70d8cdecb3e3710388ea400021d07d829c5ba82701d834c07619902781fc39e185041857430be0102486958be053063a2b42a221d306a2f42ba06504b9665f6aa57) else (if block < 19 then 0x32861407a7db8a282b443a5776e3819407a06d029825c0920616c2cd140da3e503581af5fe167036819cf8603b231c2740ca049393810c18205303080f4b4f53d08083a41ca4a90249334b4ed2b0518734000043072811c0a621d25181ac4a203b04a94a7f2e03d else 0x329c9cb4e1bb2e7931ca5e251041843c23609703285ec0920bf28d80eccfe0a76039024dee0008a380ec1ca0438e89174aa22f502381ac0922870308254086083303810c0d60a393983bc4a200003896ac0b210704a913d35235b027841c0ca1cd01d82742fe089)) else (if block < 22 then (if block < 21 then 0x14540a6053044814c08e10107299fc14e0891ad810e7e7e1701e83ec0d65811418704aba28d03883941120950c8819c0b204f000094421a37312fb9740000956448cac0fe083023819c1c62a5482813c07611569082fc0863dfd3581847a213d14382d40b203b else 0xb3873468e28145285bcd0637302494bc07a11505f819c0da2cf021879c0a605907183940b2be1149811c0ca065d9b800016629301d892c99e4a397e931c1d20a33e6a054476233059825f8e6e7122a834ca1204707daa654c60e3e8d890416609501d814c3e604f) else (if block < 23 then 0x5f828c832083038813c8d383b65981ac17e7090b3a0cc0a626985780f407a0710ef8a9400036d071814c23206d0bf819c5c608905a86ec00010109b818568e3ad027e80ea2208301d810d912713035813c12e03d3e4ac8c4d39ab044811c0c37092ab869414e59f else 0x6e9cf5436229507d80ecf7608900002b40d620935c831c00009500004f4087ae320ca8c604210112b82d409f69f01e918c20e2230b383ed29e23367b84e4f169a3000022c34a925189cad45065cb8079c7c12a04708681840ca31d029874f94663d0338404dbed3f))) else (if block < 28 then (if block < 26 then (if block < 25 then 0x1670212ea887408e0593e981643225030bf879d3ee0a3195bfbc22a6110449ab408e0950518734e6f35705180f400005903283c400038f54fb734db20610e78bd483603dca480ec1c603d495827454a527567825420e00000070ae52e0f1245825c0d7f0d else 0x8578bbc5675c1021810c37615d01d83c41a6000194829c4ee07f16b813c11236d7d9894408e05355a9ae426600003682cc55604701d81ac58a161029811c0fe115143b1dcc5614b18081240e203b069813d9228ad33c81643ce049704813dbff4990569d5d052e71) else (if block < 27 then 0x6394bc09206703885bdb460710b3814c146043036879c0c2000023996c34609d8fd813c0860ef07285ec0da265c538b14c7a107918819c5060c1000034c093b7f0f5c3045f205305f80ec000e7d02494a4e260611fd80ec08603bde282b40a61d303081c4f76095 else 0x254812407608b8a2822443a10d060829dc763a9044992562a03b19e80ed4ae4690338164aca06d051974441203d08083bc14648b030b3ac0d603b063839526a09d06080ec08e1b70358a8706a0b304e82cc0da043104819c0e200007da26fc0204302c81c61220a7)) else (if block < 30 then (if block < 29 then 0x80813c07a13732384ddb9203d275813c07a10f03886bc182047317964c08606707881b7d9603d776811c10712703587dc80e04358d80f474203b08380000da04700005743e60530308ea426787d30bd81caa200001d810c9622ef03086c46e21bb13481b6d7a167 else 0x27820c11662b041b92c07a66502c8cdc3d60c5021819593a0b50e4ebcfe1a03d0000000333c8107885bc09e00002c825f4d281501d81fc076175023adec12a04332d8ea58620676f3831c08e0e3021800008e0e304193fc18b795429864409e08906981fcc93c4f) else (if block < 31 then 0x59f75c11612542989440b2061180ad7414e46906989440ca0477d38b8c07a1a3329adec0000bf159828c13a6d905986ddf763f5035868c412095db5840418a04301e80002ce68301d8f2c59e03b023818489e9f702c834c54a32b074828c07a15d032846c7bf0c1 else 0x26fec500003041063cb146813e97ac1103f82241c606102c81b40860df04b8ddc99e455029843c14607116e81842f6000024b47c4ae03b086814d20e12508c822407603b0c8819407b4a103580f416a0e3893857411603d)))))
  (packed >>> (13*(ix%64))) % 8192

private def testFlag (p : Nat) : Nat :=
  let ix := p%32749
  let block := ix/64
  let packed : Nat := (if block < 256 then (if block < 128 then (if block < 64 then (if block < 32 then (if block < 16 then (if block < 8 then (if block < 4 then (if block < 2 then (if block < 1 then 0x11080088c5002184 else 0x444140080822400) else (if block < 3 then 0x2da2008080020c85 else 0x3430b080bd32a000)) else (if block < 6 then (if block < 5 then 0xac20001030021 else 0x10300042b18000c) else (if block < 7 then 0x8a8e001390004944 else 0xa080e8a204060016))) else (if block < 12 then (if block < 10 then (if block < 9 then 0x8000c88800020963 else 0x98020f0c0000808) else (if block < 11 then 0x10401010b1004940 else 0x4000244429601212)) else (if block < 14 then (if block < 13 then 0xe08404154088b020 else 0x469005214012442) else (if block < 15 then 0x6080a0c000b91300 else 0xc002088042085030)))) else (if block < 24 then (if block < 20 then (if block < 18 then (if block < 17 then 0x4012240240b4318 else 0x24804884c434892) else (if block < 19 then 0x98001480a9800000 else 0x9c00210021030)) else (if block < 22 then (if block < 21 then 0x121707281a082228 else 0x8630841980400428) else (if block < 23 then 0x31c252600000020 else 0xa2301261000483ee))) else (if block < 28 then (if block < 26 then (if block < 25 then 0x420036044040c088 else 0x5020a8c0000c0482) else (if block < 27 then 0x20422100022161a8 else 0x11850028894100f)) else (if block < 30 then (if block < 29 then 0x1810002400c983 else 0x48c381c480000902) else (if block < 31 then 0xc01404720a0040c0 else 0x20c05100b1ce29a0))))) else (if block < 48 then (if block < 40 then (if block < 36 then (if block < 34 then (if block < 33 then 0x60a840e460526c else 0x1890111914020100) else (if block < 35 then 0x1201046380020010 else 0x12004e950ca1468)) else (if block < 38 then (if block < 37 then 0x9203c01188008501 else 0x10222c6100002010) else (if block < 39 then 0x2220c48400000003 else 0x29221c140a1200))) else (if block < 44 then (if block < 42 then (if block < 41 then 0x580722c0a0a38 else 0x800233108808c0) else (if block < 43 then 0x60184002204e06a2 else 0x1010828003c0d008)) else (if block < 46 then (if block < 45 then 0x1080488410a0002 else 0x181e22108000290) else (if block < 47 then 0x1000822021220 else 0x1c891901d1409030)))) else (if block < 56 then (if block < 52 then (if block < 50 then (if block < 49 then 0x8088408000401070 else 0x6861004890b0c008) else (if block < 51 then 0xb44908240042020 else 0x606088808c002004)) else (if block < 54 then (if block < 53 then 0x28200a2306090210 else 0x30200005180c0b80) else (if block < 55 then 0xc0200000a2184a41 else 0x80c24658603e404))) else (if block < 60 then (if block < 58 then (if block < 57 then 0x24c1202c040818c3 else 0x821030401643040) else (if block < 59 then 0xa4a0101110c18000 else 0x408a431080210082)) else (if block < 62 then (if block < 61 then 0x28c122080080c092 else 0x400438a0808000a0) else (if block < 63 then 0xac4800010400a080 else 0x82040501137804)))))) else (if block < 96 then (if block < 80 then (if block < 72 then (if block < 68 then (if block < 66 then (if block < 65 then 0x80100012041a01e else 0xd202200ac24ae800) else (if block < 67 then 0x2000005011120001 else 0x20810c043001633c)) else (if block < 70 then (if block < 69 then 0x200082200500288 else 0x4001080822604000) else (if block < 71 then 0x504a400420043 else 0x5c20442000081994))) else (if block < 76 then (if block < 74 then (if block < 73 then 0x4038000028080001 else 0x22594088811302d) else (if block < 75 then 0x8a0018078c200400 else 0xd003cb702809a814)) else (if block < 78 then (if block < 77 then 0x29b100013891912 else 0x10a9005c200043c1) else (if block < 79 then 0x410440c008080a02 else 0x8019231040251c11)))) else (if block < 88 then (if block < 84 then (if block < 82 then (if block < 81 then 0x8e00400a00020040 else 0x8491a94c2041100) else (if block < 83 then 0x100208428699060c else 0x704a10004006499)) else (if block < 86 then (if block < 85 then 0x710700085024822a else 0xc183306800543000) else (if block < 87 then 0x20005230a4916901 else 0x2002241020e9010c))) else (if block < 92 then (if block < 90 then (if block < 89 then 0x200080010000 else 0x410a84100a400349) else (if block < 91 then 0x9091820004240400 else 0x290084007a200231)) else (if block < 94 then (if block < 93 then 0x2d14289080001a8 else 0xc0000400081009) else (if block < 95 then 0xc004015080040490 else 0xb690c0cb01c34922))))) else (if block < 112 then (if block < 104 then (if block < 100 then (if block < 98 then (if block < 97 then 0x8800012202400410 else 0x4044400e07f3a090) else (if block < 99 then 0xf521c10000080093 else 0x50148001408024)) else (if block < 102 then (if block < 101 then 0xc018601c040640 else 0x41020d08210000a1) else (if block < 103 then 0x2d45ae140140800a else 0x532182a80e900410))) else (if block < 108 then (if block < 106 then (if block < 105 then 0xc4d146084c822c80 else 0x20037232a0869063) else (if block < 107 then 0x74080808088420 else 0x30090c0b01000010)) else (if block < 110 then (if block < 109 then 0x28005180000ca000 else 0x8881a04803083412) else (if block < 111 then 0x4203811360438d96 else 0x8400000010802204)))) else (if block < 120 then (if block < 116 then (if block < 114 then (if block < 113 then 0xc0004a40182000 else 0x11a0140140208480) else (if block < 115 then 0x20408200180611 else 0x1223400580035bc)) else (if block < 118 then (if block < 117 then 0x3c10c02030400400 else 0x1288080262804004) else (if block < 119 then 0x6082010000001040 else 0x3002c031000005))) else (if block < 124 then (if block < 122 then (if block < 121 then 0x1408820000800000 else 0x2080802000511820) else (if block < 123 then 0x2041820005248a00 else 0x29d0400a02070949)) else (if block < 126 then (if block < 125 then 0xa0037480400e8010 else 0x100090a30011080) else (if block < 127 then 0x44048195850514 else 0x129020012422404))))))) else (if block < 192 then (if block < 160 then (if block < 144 then (if block < 136 then (if block < 132 then (if block < 130 then (if block < 129 then 0x42000d001a08101 else 0x10600800c00c4412) else (if block < 131 then 0x250840c82c100451 else 0x2802400080910a0)) else (if block < 134 then (if block < 133 then 0x3e40000420010200 else 0x1008650482000218) else (if block < 135 then 0x41544523281008 else 0x2200c4b100090090))) else (if block < 140 then (if block < 138 then (if block < 137 then 0xe000069406400852 else 0x18d480180050808a) else (if block < 139 then 0x9004256c8028094 else 0xb8080120408402a8)) else (if block < 142 then (if block < 141 then 0x2800544c04c0064 else 0x1005012600a08c04) else (if block < 143 then 0x1cba4002b8a000e else 0x48d01b89640a088)))) else (if block < 152 then (if block < 148 then (if block < 146 then (if block < 145 then 0x1124000500041106 else 0x84421a8c00044000) else (if block < 147 then 0xa50208c060b981b2 else 0x1242c80247b80880)) else (if block < 150 then (if block < 149 then 0x20014151888002 else 0x20808610010002) else (if block < 151 then 0x1021008a5a0200 else 0xa2801004e0000008))) else (if block < 156 then (if block < 154 then (if block < 153 then 0x33903a031e108404 else 0x232089a330099b2) else (if block < 155 then 0x240038025002a850 else 0x2000110028d54a00)) else (if block < 158 then (if block < 157 then 0x6130687020044020 else 0x2240084d20240004) else (if block < 159 then 0x4450112300a04000 else 0x300084802500420))))) else (if block < 176 then (if block < 168 then (if block < 164 then (if block < 162 then (if block < 161 then 0x2a20806042ba04 else 0x520061021000380) else (if block < 163 then 0x900a903481490800 else 0xc869d624484c884)) else (if block < 166 then (if block < 165 then 0x81c2024136124a1c else 0x88502840008401dc) else (if block < 167 then 0x262212053036888b else 0x421682204782111))) else (if block < 172 then (if block < 170 then (if block < 169 then 0x40b0a089037008a6 else 0x4800140b40920008) else (if block < 171 then 0x1d48500060000600 else 0x401000a704589088)) else (if block < 174 then (if block < 173 then 0x18a410860309026d else 0x71211c10060040c) else (if block < 175 then 0x29010b4088042904 else 0x621554081000a0d1)))) else (if block < 184 then (if block < 180 then (if block < 178 then (if block < 177 then 0x9120406216240118 else 0x420413620081cc82) else (if block < 179 then 0x44000480018150 else 0x420436060060081)) else (if block < 182 then (if block < 181 then 0x2142100c2024008c else 0x284180800ed258) else (if block < 183 then 0x2008124910022100 else 0x95000000004880d9))) else (if block < 188 then (if block < 186 then (if block < 185 then 0xc242111a48826902 else 0x8002609006e4c9) else (if block < 187 then 0x80158524487022a0 else 0x25400a0012242091)) else (if block < 190 then (if block < 189 then 0xa4a1900406612502 else 0x8080a40801510300) else (if block < 191 then 0x18584018000b0400 else 0x1014002c074402)))))) else (if block < 224 then (if block < 208 then (if block < 200 then (if block < 196 then (if block < 194 then (if block < 193 then 0xb299008020a8ca30 else 0x4b31004001882) else (if block < 195 then 0xcd860508882122 else 0x653423c00a000401)) else (if block < 198 then (if block < 197 then 0x102090099008618 else 0x3541044844b5a00) else (if block < 199 then 0x8146007012820281 else 0x6b5d01808100005))) else (if block < 204 then (if block < 202 then (if block < 201 then 0x8188900100892022 else 0x8a000614200478cc) else (if block < 203 then 0x485a40040c425462 else 0x220004d04544000a)) else (if block < 206 then (if block < 205 then 0x3000402002c8010 else 0x803494c003688025) else (if block < 207 then 0x806c02221400010e else 0x2a8280201ac00120)))) else (if block < 216 then (if block < 212 then (if block < 210 then (if block < 209 then 0x80284029c4094804 else 0x840024628c4080) else (if block < 211 then 0x8a02108400042000 else 0x62029004300100)) else (if block < 214 then (if block < 213 then 0x20050002004a9 else 0x8680024c2888042) else (if block < 215 then 0x1842021040204004 else 0x808200460108481))) else (if block < 220 then (if block < 218 then (if block < 217 then 0x1d1240300a2c848 else 0x80142018405a002) else (if block < 219 then 0x30414450120 else 0x6680625414004100)) else (if block < 222 then (if block < 221 then 0x801611480a3334c1 else 0x2080200aa0240248) else (if block < 223 then 0xa000c09800001103 else 0x40a00256013828))))) else (if block < 240 then (if block < 232 then (if block < 228 then (if block < 226 then (if block < 225 then 0x1109110208404000 else 0xe022240862010018) else (if block < 227 then 0x4013600980088c50 else 0x610000090404000c)) else (if block < 230 then (if block < 229 then 0xe000804004980508 else 0x495a68820ac27805) else (if block < 231 then 0x4080400804849840 else 0x104480081101008))) else (if block < 236 then (if block < 234 then (if block < 233 then 0xc490081021014042 else 0x2005400000103001) else (if block < 235 then 0x20099a000340040b else 0x8b020208c8048801)) else (if block < 238 then (if block < 237 then 0x510426009040060 else 0x8c82048002000540) else (if block < 239 then 0xaa6045100200a890 else 0x137020a3fdac4023)))) else (if block < 248 then (if block < 244 then (if block < 242 then (if block < 241 then 0x41c9d30286827134 else 0xa442004180208010) else (if block < 243 then 0x820011804080a000 else 0x5809d1000a03090)) else (if block < 246 then (if block < 245 then 0x288064091c08800 else 0x800080410090c32f) else (if block < 247 then 0x800c005941c40201 else 0xa00811f001201410))) else (if block < 252 then (if block < 250 then (if block < 249 then 0x26382c00c301d369 else 0x4a00000000001120) else (if block < 251 then 0xd4d888b005847008 else 0x80080888013000)) else (if block < 254 then (if block < 253 then 0x12a8934c32420104 else 0xd084490262455001) else (if block < 255 then 0x202041026201e00 else 0x908a10200020820)))))))) else (if block < 384 then (if block < 320 then (if block < 288 then (if block < 272 then (if block < 264 then (if block < 260 then (if block < 258 then (if block < 257 then 0xcc44690201200a0 else 0x80c84a2a11a40d85) else (if block < 259 then 0xc4a041a020001004 else 0xa040b830c1904088)) else (if block < 262 then (if block < 261 then 0x8000a10820051840 else 0x1c30000800812896) else (if block < 263 then 0x430011003a08346 else 0x20002006018244c1))) else (if block < 268 then (if block < 266 then (if block < 265 then 0x1002020c0009200 else 0x4190010315054240) else (if block < 267 then 0x85118488010c1400 else 0x19836a160064800)) else (if block < 270 then (if block < 269 then 0xc5980414470144a else 0x14101420d084811) else (if block < 271 then 0xc1a14288001220 else 0x92c020334d009109)))) else (if block < 280 then (if block < 276 then (if block < 274 then (if block < 273 then 0x91001a0218618511 else 0x6af67212a0489481) else (if block < 275 then 0x202008520102b032 else 0x272140100504)) else (if block < 278 then (if block < 277 then 0x24704c0222008048 else 0xd28600120900606c) else (if block < 279 then 0x36001104001200a2 else 0x904b108012624000))) else (if block < 284 then (if block < 282 then (if block < 281 then 0x9a0080b228403000 else 0x800420204324029) else (if block < 283 then 0x4000086102211000 else 0xa3883c96031000)) else (if block < 286 then (if block < 285 then 0x5040304a1201136 else 0x42002115001148) else (if block < 287 then 0x40400421110800c0 else 0x5c108014000030))))) else (if block < 304 then (if block < 296 then (if block < 292 then (if block < 290 then (if block < 289 then 0x840060080a0072 else 0x1e00180002400890) else (if block < 291 then 0x500410124108880 else 0x901400294804204)) else (if block < 294 then (if block < 293 then 0x104a10b10b4042 else 0x10800044214000) else (if block < 295 then 0x843005a381014101 else 0x150070004494040a))) else (if block < 300 then (if block < 298 then (if block < 297 then 0xa81410020a98d240 else 0x2041004211850002) else (if block < 299 then 0x22a0024200006608 else 0x63c608200202a200)) else (if block < 302 then (if block < 301 then 0x1001810104012508 else 0x8400a04004cbc004) else (if block < 303 then 0x2001808084c00120 else 0x4270a0008460ef00)))) else (if block < 312 then (if block < 308 then (if block < 306 then (if block < 305 then 0x818092192020600 else 0x808861060100410) else (if block < 307 then 0xa53801c802001102 else 0x808101800285ce18)) else (if block < 310 then (if block < 309 then 0x2a0220839018c00 else 0x410c4000909e0001) else (if block < 311 then 0x201206088448a0a else 0xc022a9098003010))) else (if block < 316 then (if block < 314 then (if block < 313 then 0x410cd064041280 else 0x1800080008838200) else (if block < 315 then 0x14001025240602 else 0xc06450882c080409)) else (if block < 318 then (if block < 317 then 0x4400014d988020 else 0x810102000ca41085) else (if block < 319 then 0x6001a2403042018 else 0x2408c30214000611)))))) else (if block < 352 then (if block < 336 then (if block < 328 then (if block < 324 then (if block < 322 then (if block < 321 then 0xe008720004c104 else 0x9aa848500100d294) else (if block < 323 then 0x14025890110004 else 0xa0204202510a0e48)) else (if block < 326 then (if block < 325 then 0x120169120288 else 0x39aa042820320a69) else (if block < 327 then 0x68001aac0102030 else 0x21d46030306008b1))) else (if block < 332 then (if block < 330 then (if block < 329 then 0x2402102220003800 else 0x1e2880080008) else (if block < 331 then 0x1686e461003a80 else 0x8142000840011)) else (if block < 334 then (if block < 333 then 0x22c4014c8041b081 else 0x2006604e20008050) else (if block < 335 then 0x8e0208a4e0220112 else 0x5c0236260044984c)))) else (if block < 344 then (if block < 340 then (if block < 338 then (if block < 337 then 0x140809810220a120 else 0x2002c10080e042) else (if block < 339 then 0x8030008a6200062c else 0x1101000a01010010)) else (if block < 342 then (if block < 341 then 0x4561c208460000a else 0x6048d0421124ca04) else (if block < 343 then 0x2000200f01112000 else 0x480600108a171c48))) else (if block < 348 then (if block < 346 then (if block < 345 then 0x600a040b90200968 else 0x42330440043a1) else (if block < 347 then 0x42288a6740800004 else 0x194080420028420)) else (if block < 350 then (if block < 349 then 0x404a08c100400328 else 0x1000319104401000) else (if block < 351 then 0x1000400291384209 else 0x40a8822a10204410))))) else (if block < 368 then (if block < 360 then (if block < 356 then (if block < 354 then (if block < 353 then 0x3a32420840300041 else 0x840440001042400c) else (if block < 355 then 0x448e2003e4000458 else 0x4089040081010014)) else (if block < 358 then (if block < 357 then 0x80100a000a240000 else 0x894634880b0404) else (if block < 359 then 0x4d04100102540049 else 0xc298102151542390))) else (if block < 364 then (if block < 362 then (if block < 361 then 0x26000c2128049021 else 0x8800180082005040) else (if block < 363 then 0x808c680510e2800 else 0xc220080010420422)) else (if block < 366 then (if block < 365 then 0x2100040a0400808 else 0x40b082021a0c2001) else (if block < 367 then 0x224004002007d807 else 0x42408000c0048144)))) else (if block < 376 then (if block < 372 then (if block < 370 then (if block < 369 then 0x2c20340630 else 0x80088c4444280) else (if block < 371 then 0x9050009440208484 else 0x2006210880260804)) else (if block < 374 then (if block < 373 then 0xb810080004081450 else 0x1060000804025059) else (if block < 375 then 0x800100641a001820 else 0x2011284080088800))) else (if block < 380 then (if block < 378 then (if block < 377 then 0x5c1102010040c410 else 0x808d000e72ba00) else (if block < 379 then 0x7520400014103580 else 0x2061e12108500065)) else (if block < 382 then (if block < 381 then 0x68200004c40 else 0x409008001404000a) else (if block < 383 then 0x191b244890000cc0 else 0x6095502081080042))))))) else (if block < 448 then (if block < 416 then (if block < 400 then (if block < 392 then (if block < 388 then (if block < 386 then (if block < 385 then 0x100c8022a4110040 else 0x1020691006000000) else (if block < 387 then 0x289840111800300 else 0xa200b0a500200040)) else (if block < 390 then (if block < 389 then 0x6180245171a08024 else 0x2038110208200140) else (if block < 391 then 0x72064cc0c0000059 else 0x1000941d060a0c30))) else (if block < 396 then (if block < 394 then (if block < 393 then 0xc500002680434010 else 0xe940146040001015) else (if block < 395 then 0x440611034a81001 else 0x22608846000010)) else (if block < 398 then (if block < 397 then 0x90108005164224a0 else 0x20a062a80119d040) else (if block < 399 then 0x1008263012322302 else 0x2a02010208020800)))) else (if block < 408 then (if block < 404 then (if block < 402 then (if block < 401 then 0x42004062030010 else 0x890281102002122) else (if block < 403 then 0x400400c0e220a002 else 0x14090010c0000060)) else (if block < 406 then (if block < 405 then 0x2c01814824842c74 else 0x424a80904027000) else (if block < 407 then 0xe02800201699400 else 0xad018c39140003))) else (if block < 412 then (if block < 410 then (if block < 409 then 0x10517080050040c0 else 0x8190920060830410) else (if block < 411 then 0x5080a80480008203 else 0x8011420032840030)) else (if block < 414 then (if block < 413 then 0x202004801001002 else 0x1540480948293c00) else (if block < 415 then 0x2009b00081220221 else 0x48243c403890006))))) else (if block < 432 then (if block < 424 then (if block < 420 then (if block < 418 then (if block < 417 then 0x540001304400242 else 0xac02231029840221) else (if block < 419 then 0x6061028024141019 else 0x880100009c133c00)) else (if block < 422 then (if block < 421 then 0x1036001804c842a else 0x80310f10800a8c01) else (if block < 423 then 0x402801c258000200 else 0x3308f40202110948))) else (if block < 428 then (if block < 426 then (if block < 425 then 0x2440052230400cc0 else 0xa42194400080698) else (if block < 427 then 0x401832b0423060 else 0x30000072a0c18400)) else (if block < 430 then (if block < 429 then 0x10c0c9088007301 else 0x1d83000140021900) else (if block < 431 then 0x10c0c00601a21000 else 0x8c8420a00081145)))) else (if block < 440 then (if block < 436 then (if block < 434 then (if block < 433 then 0x88228800e0a81034 else 0xc1445cd022018) else (if block < 435 then 0x48108021d410071 else 0x2a00000844158090)) else (if block < 438 then (if block < 437 then 0x1000102504969404 else 0x22002604044081) else (if block < 439 then 0x808400800100420 else 0xb881003423029001))) else (if block < 444 then (if block < 442 then (if block < 441 then 0x8100003642012621 else 0x460961132000a) else (if block < 443 then 0x20c0805ae0da2802 else 0x7040441202000200)) else (if block < 446 then (if block < 445 then 0x22212104104a8200 else 0x8062018131201940) else (if block < 447 then 0x1080008215192064 else 0x2140004809415300)))))) else (if block < 480 then (if block < 464 then (if block < 456 then (if block < 452 then (if block < 450 then (if block < 449 then 0x834068240000c008 else 0x80182001009004) else (if block < 451 then 0x2c41023c41044a4 else 0x1000a20d8010093)) else (if block < 454 then (if block < 453 then 0x805288100000322 else 0x2001601060008000) else (if block < 455 then 0x5032040449030000 else 0x602430400b010041))) else (if block < 460 then (if block < 458 then (if block < 457 then 0xc22000250240a001 else 0x61820169820102) else (if block < 459 then 0x1008809292 else 0x990048090004962)) else (if block < 462 then (if block < 461 then 0x48944068c4042840 else 0x202a90a022220442) else (if block < 463 then 0x4e11212048420004 else 0x40603085a2048381)))) else (if block < 472 then (if block < 468 then (if block < 466 then (if block < 465 then 0xc021501014008000 else 0x4888004612008213) else (if block < 467 then 0x1d40009060202 else 0x2c5006409080000)) else (if block < 470 then (if block < 469 then 0x4242302412650410 else 0x8404008182081308) else (if block < 471 then 0x10500004000203 else 0x151021104561005))) else (if block < 476 then (if block < 474 then (if block < 473 then 0x208408c012083100 else 0x4c54000200002009) else (if block < 475 then 0x80c05c00804021 else 0x40800814010c0000)) else (if block < 478 then (if block < 477 then 0x120800004b41910 else 0xe334805000408020) else (if block < 479 then 0xf012800ad18808a else 0x146282007cc00508))))) else (if block < 496 then (if block < 488 then (if block < 484 then (if block < 482 then (if block < 481 then 0xa0a40200b8213c0 else 0x86d501600e400010) else (if block < 483 then 0xa181044893461133 else 0x44c1c0401c00088)) else (if block < 486 then (if block < 485 then 0x3b03906000002008 else 0x1094104028046510) else (if block < 487 then 0xd26024901044 else 0x20201860040c0380))) else (if block < 492 then (if block < 490 then (if block < 489 then 0x1701008082200020 else 0x60081001400a020) else (if block < 491 then 0x408492202e86841 else 0x504174082290020)) else (if block < 494 then (if block < 493 then 0x9080b2223145c308 else 0x10501c163080280e) else (if block < 495 then 0x21141080300080 else 0x1000a085270c2006)))) else (if block < 504 then (if block < 500 then (if block < 498 then (if block < 497 then 0x840100003900c006 else 0x404180d18620802) else (if block < 499 then 0x80f10a02024c0 else 0xc04243026c001)) else (if block < 502 then (if block < 501 then 0x14004434022800 else 0x4320468c180068b) else (if block < 503 then 0x18001482220410 else 0x9882922101110000))) else (if block < 508 then (if block < 506 then (if block < 505 then 0x11400e0081000158 else 0xc0d00c401b6911) else (if block < 507 then 0x11504920825bc25 else 0x10019200a101a410)) else (if block < 510 then (if block < 509 then 0x2000042482224204 else 0x24a18200b200f1) else (if block < 511 then 0x8000802304101202 else 0x4080003015)))))))))
  (packed >>> (1*(ix%64))) % 2

def excludesComposite (p : Nat) : Bool :=
  Core243Event.trialReject p || Core243Event.divisorReject p (firstFactor p) ||
  Core243Event.divisorReject p (secondFactor p) || (testFlag p == 1 && hintedRejection p)

theorem excludesComposite_sound {p : Nat} (h : excludesComposite p = true) : ¬p.Prime := by
  simp only [excludesComposite,Bool.or_eq_true,Bool.and_eq_true,hintedRejection] at h
  rcases h with ((a|b)|c)|⟨_,d|e⟩
  · exact Core243Event.trialReject_sound a
  · exact Core243Event.divisorReject_sound b
  · exact Core243Event.divisorReject_sound c
  · exact Core243Event.fermatReject_sound d
  · exact Core243Event.fermatReject_sound e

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
private def block64 : Memo := (.branch 56767 16 3 (.branch 35327 2 2 (.branch 24571 16 16 (.branch 18047 8 8 .nil .nil) .nil) (.branch 36857 8 6 .nil .nil)) (.branch 94207 23 3 (.branch 63487 23 23 .nil .nil) (.branch 113647 23 23 .nil .nil)))
private def block65 : Memo := (.branch 190271 23 23 (.branch 144383 2 2 (.branch 141311 23 23 (.branch 141307 23 18 .nil .nil) .nil) (.branch 190207 16 3 .nil .nil)) (.branch 207551 23 23 (.branch 196583 8 8 .nil .nil) (.branch 253951 1 1 .nil .nil)))
private def block32 : Memo := (.branch 131071 16 16 block64 block65)
private def block66 : Memo := (.branch 340601 23 6 (.branch 288751 23 12 (.branch 288383 2 2 (.branch 282577 23 23 .nil .nil) .nil) (.branch 288767 23 23 .nil .nil)) (.branch 393143 23 23 (.branch 380383 4 4 .nil .nil) (.branch 445183 23 12 .nil .nil)))
private def block67 : Memo := (.branch 565183 23 23 (.branch 524287 1 1 (.branch 524221 23 9 .nil .nil) (.branch 553471 23 23 .nil .nil)) (.branch 565247 23 23 (.branch 565241 23 23 .nil .nil) (.branch 576703 23 3 .nil .nil)))
private def block33 : Memo := (.branch 507901 23 12 block66 block67)
private def block16 : Memo := (.branch 262111 1 1 block32 block33)
private def block68 : Memo := (.branch 730111 16 16 (.branch 652831 16 6 (.branch 589711 1 1 (.branch 587263 23 23 .nil .nil) .nil) (.branch 681931 23 23 .nil .nil)) (.branch 761087 2 2 (.branch 745231 16 6 .nil .nil) (.branch 761623 23 23 .nil .nil)))
private def block69 : Memo := (.branch 880007 23 23 (.branch 786431 23 6 (.branch 786271 23 9 .nil .nil) (.branch 830111 23 12 .nil .nil)) (.branch 909151 23 23 (.branch 908287 23 3 .nil .nil) (.branch 909247 23 3 .nil .nil)))
private def block34 : Memo := (.branch 770047 23 3 block68 block69)
private def block70 : Memo := (.branch 1141103 2 2 (.branch 1048573 23 3 (.branch 1048447 1 1 (.branch 1015423 4 4 .nil .nil) .nil) (.branch 1117471 16 16 .nil .nil)) (.branch 1153343 23 12 (.branch 1141241 23 12 .nil .nil) (.branch 1153531 23 6 .nil .nil)))
private def block71 : Memo := (.branch 1363727 23 6 (.branch 1173343 4 4 (.branch 1155071 2 2 .nil .nil) (.branch 1362407 23 23 .nil .nil)) (.branch 1491403 4 3 (.branch 1363847 23 23 .nil .nil) (.branch 1491967 23 3 .nil .nil)))
private def block35 : Memo := (.branch 1155061 23 6 block70 block71)
private def block17 : Memo := (.branch 979907 2 2 block34 block35)
private def block8 : Memo := (.branch 577531 1 1 block16 block17)
private def block72 : Memo := (.branch 1816063 23 23 (.branch 1694207 23 18 (.branch 1660367 23 3 (.branch 1572607 23 3 .nil .nil) .nil) (.branch 1695467 2 2 .nil .nil)) (.branch 2029567 16 3 (.branch 1816543 23 3 .nil .nil) (.branch 2031103 4 4 .nil .nil)))
private def block73 : Memo := (.branch 2306671 23 23 (.branch 2282207 2 2 (.branch 2260967 23 12 (.branch 2259967 23 3 .nil .nil) .nil) (.branch 2282303 23 3 .nil .nil)) (.branch 2610583 4 4 (.branch 2358911 23 6 .nil .nil) (.branch 2613901 23 23 .nil .nil)))
private def block36 : Memo := (.branch 2096893 23 3 block72 block73)
private def block74 : Memo := (.branch 3044347 16 3 (.branch 3042943 23 23 (.branch 2979967 23 23 (.branch 2727727 23 12 .nil .nil) .nil) (.branch 3043063 23 3 .nil .nil)) (.branch 3047411 23 9 (.branch 3047167 16 16 .nil .nil) (.branch 3047423 23 23 .nil .nil)))
private def block75 : Memo := (.branch 3391103 23 3 (.branch 3145721 23 6 (.branch 3145327 23 23 .nil .nil) (.branch 3389951 23 23 .nil .nil)) (.branch 3460217 2 2 (.branch 3460207 23 23 .nil .nil) (.branch 3518551 1 1 .nil .nil)))
private def block37 : Memo := (.branch 3079627 23 23 block74 block75)
private def block18 : Memo := (.branch 2727407 2 2 block36 block37)
private def block76 : Memo := (.branch 3915887 2 2 (.branch 3633151 23 9 (.branch 3523087 1 1 (.branch 3519553 23 23 .nil .nil) .nil) (.branch 3636991 23 23 .nil .nil)) (.branch 4194271 4 4 (.branch 4000883 2 2 .nil .nil) (.branch 4424767 23 23 .nil .nil)))
private def block77 : Memo := (.branch 4619441 23 23 (.branch 4521343 23 23 (.branch 4469951 23 23 .nil .nil) (.branch 4564607 8 8 .nil .nil)) (.branch 4620283 23 3 (.branch 4620281 23 23 .nil .nil) (.branch 4696261 1 1 .nil .nil)))
private def block38 : Memo := (.branch 4427263 23 9 block76 block77)
private def block78 : Memo := (.branch 6086623 23 23 (.branch 5449727 23 23 (.branch 5449721 23 12 (.branch 5228543 23 3 .nil .nil) .nil) (.branch 5840767 23 6 .nil .nil)) (.branch 6090751 23 6 (.branch 6087931 23 23 .nil .nil) (.branch 6152191 4 4 .nil .nil)))
private def block79 : Memo := (.branch 6640511 2 2 (.branch 6638591 23 23 (.branch 6291437 23 23 .nil .nil) (.branch 6638647 23 12 .nil .nil)) (.branch 6930023 23 23 (.branch 6920383 23 3 .nil .nil) (.branch 6930047 23 3 .nil .nil)))
private def block39 : Memo := (.branch 6290681 23 23 block78 block79)
private def block19 : Memo := (.branch 4717631 23 23 block38 block39)
private def block9 : Memo := (.branch 3518623 23 23 block18 block19)
private def block4 : Memo := (.branch 1521983 2 2 block8 block9)
private def block80 : Memo := (.branch 7841711 2 2 (.branch 7273087 23 23 (.branch 7040063 23 23 (.branch 7036807 23 12 .nil .nil) .nil) (.branch 7839263 8 8 .nil .nil)) (.branch 8126401 1 1 (.branch 8123383 23 23 .nil .nil) (.branch 8126431 1 1 .nil .nil)))
private def block81 : Memo := (.branch 9128831 23 23 (.branch 9043871 23 23 (.branch 9042127 23 18 (.branch 9037663 23 23 .nil .nil) .nil) (.branch 9043967 23 6 .nil .nil)) (.branch 9228287 23 18 (.branch 9226687 16 3 .nil .nil) (.branch 9239071 23 23 .nil .nil)))
private def block40 : Memo := (.branch 8748463 23 23 block80 block81)
private def block82 : Memo := (.branch 10456351 4 4 (.branch 9437171 23 6 (.branch 9435641 23 9 (.branch 9435263 23 23 .nil .nil) .nil) (.branch 10238863 4 4 .nil .nil)) (.branch 10682911 23 6 (.branch 10555211 23 23 .nil .nil) (.branch 10684031 2 2 .nil .nil)))
private def block83 : Memo := (.branch 10909823 23 23 (.branch 10899257 23 23 (.branch 10897681 23 12 .nil .nil) (.branch 10899443 23 23 .nil .nil)) (.branch 12050431 1 1 (.branch 10909967 23 23 .nil .nil) (.branch 12058531 23 12 .nil .nil)))
private def block41 : Memo := (.branch 10684391 23 23 block82 block83)
private def block20 : Memo := (.branch 9386743 4 4 block40 block41)
private def block84 : Memo := (.branch 12189647 8 8 (.branch 12189503 23 3 (.branch 12187463 2 2 (.branch 12177401 23 23 .nil .nil) .nil) (.branch 12189623 2 2 .nil .nil)) (.branch 13265617 1 1 (.branch 12581357 23 23 .nil .nil) (.branch 13265663 23 23 .nil .nil)))
private def block85 : Memo := (.branch 13559801 23 23 (.branch 13283327 8 8 (.branch 13282943 8 8 .nil .nil) (.branch 13551457 23 12 .nil .nil)) (.branch 13860047 23 18 (.branch 13565471 23 9 .nil .nil) (.branch 13942783 23 3 .nil .nil)))
private def block42 : Memo := (.branch 13281823 23 18 block84 block85)
private def block86 : Memo := (.branch 16248823 23 23 (.branch 16003387 23 12 (.branch 15678527 23 3 (.branch 15663503 23 23 .nil .nil) .nil) (.branch 16248703 23 23 .nil .nil)) (.branch 16252801 23 23 (.branch 16249951 23 23 .nil .nil) (.branch 16252861 23 12 .nil .nil)))
private def block87 : Memo := (.branch 18087743 23 23 (.branch 17710591 4 4 (.branch 17138353 23 9 .nil .nil) (.branch 18075391 23 6 .nil .nil)) (.branch 18785047 23 23 (.branch 18480127 23 23 .nil .nil) (.branch 18792373 4 3 .nil .nil)))
private def block43 : Memo := (.branch 16777183 23 3 block86 block87)
private def block21 : Memo := (.branch 14080127 23 23 block42 block43)
private def block10 : Memo := (.branch 12177343 23 23 block20 block21)
private def block88 : Memo := (.branch 21110423 2 2 (.branch 20478463 23 23 (.branch 19396213 23 3 (.branch 18874343 23 3 .nil .nil) .nil) (.branch 20884663 4 4 .nil .nil)) (.branch 21798911 23 9 (.branch 21344767 23 3 .nil .nil) (.branch 21821567 23 3 .nil .nil)))
private def block89 : Memo := (.branch 24373247 2 2 (.branch 24100861 23 9 (.branch 23847391 1 1 (.branch 23363551 16 6 .nil .nil) .nil) (.branch 24351727 16 16 .nil .nil)) (.branch 24379247 23 23 (.branch 24374927 8 8 .nil .nil) (.branch 24379391 23 6 .nil .nil)))
private def block44 : Memo := (.branch 21821927 8 8 block88 block89)
private def block90 : Memo := (.branch 26566607 23 23 (.branch 26565887 23 23 (.branch 26563583 23 23 (.branch 26531327 23 23 .nil .nil) .nil) (.branch 26566373 23 3 .nil .nil)) (.branch 27720191 23 23 (.branch 27681743 8 8 .nil .nil) (.branch 29064703 23 23 .nil .nil)))
private def block91 : Memo := (.branch 31366847 23 23 (.branch 29094431 23 12 (.branch 29094283 23 23 .nil .nil) (.branch 31327007 23 23 .nil .nil)) (.branch 32505793 23 18 (.branch 32505727 23 23 .nil .nil) (.branch 33548287 23 23 .nil .nil)))
private def block45 : Memo := (.branch 29092351 16 6 block90 block91)
private def block22 : Memo := (.branch 25161727 23 23 block44 block45)
private def block92 : Memo := (.branch 36169247 23 23 (.branch 35422207 1 1 (.branch 35416063 23 18 (.branch 34994191 23 12 .nil .nil) .nil) (.branch 36138691 23 9 .nil .nil)) (.branch 36962047 23 12 (.branch 36175871 23 9 .nil .nil) (.branch 37741007 2 2 .nil .nil)))
private def block93 : Memo := (.branch 42676021 1 1 (.branch 40937983 23 3 (.branch 37741567 23 23 .nil .nil) (.branch 41826871 1 1 .nil .nil)) (.branch 43643647 23 6 (.branch 43638527 23 23 .nil .nil) (.branch 48228331 23 6 .nil .nil)))
private def block46 : Memo := (.branch 37741471 23 6 block92 block93)
private def block94 : Memo := (.branch 49209343 23 23 (.branch 48746111 2 2 (.branch 48709567 23 3 (.branch 48689023 23 23 .nil .nil) .nil) (.branch 48758783 23 3 .nil .nil)) (.branch 49217527 1 1 (.branch 49211527 23 23 .nil .nil) (.branch 53084671 23 9 .nil .nil)))
private def block95 : Memo := (.branch 56296831 16 16 (.branch 55363471 23 23 (.branch 53132747 23 3 .nil .nil) (.branch 55363487 23 3 .nil .nil)) (.branch 56369407 23 23 (.branch 56320463 23 3 .nil .nil) (.branch 56983477 23 23 .nil .nil)))
private def block47 : Memo := (.branch 53127167 23 12 block94 block95)
private def block23 : Memo := (.branch 48687103 4 4 block46 block47)
private def block11 : Memo := (.branch 33554167 16 3 block22 block23)
private def block5 : Memo := (.branch 18871967 8 8 block10 block11)
private def block2 : Memo := (.branch 6971317 23 3 block4 block5)
private def block96 : Memo := (.branch 72343423 23 3 (.branch 72336931 23 23 (.branch 67108351 4 4 (.branch 65011447 16 6 .nil .nil) .nil) (.branch 72342911 23 23 .nil .nil)) (.branch 73924511 23 23 (.branch 72349183 23 23 .nil .nil) (.branch 75093943 23 23 .nil .nil)))
private def block97 : Memo := (.branch 93355543 23 23 (.branch 87171023 8 8 (.branch 85361663 23 23 (.branch 83644543 23 23 .nil .nil) .nil) (.branch 87194111 23 6 .nil .nil)) (.branch 97419103 23 23 (.branch 97385983 23 23 .nil .nil) (.branch 97509343 23 23 .nil .nil)))
private def block48 : Memo := (.branch 77585077 23 23 block96 block97)
private def block98 : Memo := (.branch 100663097 23 23 (.branch 100646911 23 9 (.branch 98554111 1 1 (.branch 98435053 23 12 .nil .nil) .nil) (.branch 100650623 8 8 .nil .nil)) (.branch 106170367 23 23 (.branch 106125311 2 2 .nil .nil) (.branch 106217471 23 23 .nil .nil)))
private def block99 : Memo := (.branch 116372917 23 23 (.branch 112738783 23 3 (.branch 108527477 23 3 .nil .nil) (.branch 113967103 23 3 .nil .nil)) (.branch 116391713 23 3 (.branch 116391047 23 23 .nil .nil) (.branch 129860113 23 9 .nil .nil)))
private def block49 : Memo := (.branch 106254311 23 23 block98 block99)
private def block24 : Memo := (.branch 97517183 23 9 block48 block49)
private def block100 : Memo := (.branch 147847807 23 3 (.branch 144702463 23 23 (.branch 144685823 23 18 (.branch 141688831 4 4 .nil .nil) .nil) (.branch 144703073 23 18 .nil .nil)) (.branch 147848191 23 9 (.branch 147848087 8 8 .nil .nil) (.branch 150187903 4 4 .nil .nil)))
private def block101 : Memo := (.branch 155170303 23 23 (.branch 150964223 23 3 (.branch 150964031 23 23 .nil .nil) (.branch 150966271 16 6 .nil .nil)) (.branch 167311631 23 23 (.branch 167307487 16 3 .nil .nil) (.branch 170723327 8 8 .nil .nil)))
private def block50 : Memo := (.branch 150964027 23 6 block100 block101)
private def block102 : Memo := (.branch 195033983 23 3 (.branch 195032063 23 23 (.branch 194999423 23 23 (.branch 186908671 23 23 .nil .nil) .nil) (.branch 195033647 2 2 .nil .nil)) (.branch 197096191 23 23 (.branch 196870111 23 6 .nil .nil) (.branch 201325001 2 2 .nil .nil)))
private def block103 : Memo := (.branch 232479151 23 6 (.branch 212533247 23 23 (.branch 212508671 2 2 .nil .nil) (.branch 225187327 1 1 .nil .nil)) (.branch 250616693 23 3 (.branch 232783871 23 23 .nil .nil) (.branch 259979263 23 18 .nil .nil)))
private def block51 : Memo := (.branch 201326143 23 23 block102 block103)
private def block25 : Memo := (.branch 174342143 23 23 block50 block51)
private def block12 : Memo := (.branch 141684727 23 3 block24 block25)
private def block104 : Memo := (.branch 295644191 23 9 (.branch 289404767 23 23 (.branch 283293013 23 3 (.branch 260046847 23 23 .nil .nil) .nil) (.branch 295305161 23 12 .nil .nil)) (.branch 301928447 8 8 (.branch 295644287 23 3 .nil .nil) (.branch 301989503 23 23 .nil .nil)))
private def block105 : Memo := (.branch 373816831 23 23 (.branch 334579711 23 6 (.branch 334475263 23 23 (.branch 310377607 23 23 .nil .nil) .nil) (.branch 349145087 23 23 .nil .nil)) (.branch 402603647 23 3 (.branch 390068663 23 23 .nil .nil) (.branch 402650111 23 23 .nil .nil)))
private def block52 : Memo := (.branch 310339423 23 23 block104 block105)
private def block106 : Memo := (.branch 465534463 23 12 (.branch 455262133 23 23 (.branch 425017343 23 23 (.branch 424930873 23 12 .nil .nil) .nil) (.branch 465042943 23 12 .nil .nil)) (.branch 465566707 23 23 (.branch 465564191 2 2 .nil .nil) (.branch 465567743 23 23 .nil .nil)))
private def block107 : Memo := (.branch 578813951 23 23 (.branch 578807743 23 23 (.branch 536866807 23 23 .nil .nil) (.branch 578809397 23 23 .nil .nil)) (.branch 591291907 23 23 (.branch 590610431 2 2 .nil .nil) (.branch 620677663 4 3 .nil .nil)))
private def block53 : Memo := (.branch 519962623 4 4 block106 block107)
private def block26 : Memo := (.branch 402651967 23 3 block52 block53)
private def block108 : Memo := (.branch 779024383 23 9 (.branch 698302271 23 6 (.branch 697451647 23 23 (.branch 682840063 4 4 .nil .nil) .nil) (.branch 698302463 2 2 .nil .nil)) (.branch 805300003 23 23 (.branch 805203967 23 23 .nil .nil) (.branch 805300007 23 3 .nil .nil)))
private def block109 : Memo := (.branch 931021823 2 2 (.branch 900767743 23 23 (.branch 805304831 23 23 .nil .nil) (.branch 930955231 4 4 .nil .nil)) (.branch 1039917313 23 23 (.branch 931135487 23 3 .nil .nil) (.branch 1073733343 23 23 .nil .nil)))
private def block54 : Memo := (.branch 805300211 23 23 block108 block109)
private def block110 : Memo := (.branch 1560271871 2 2 (.branch 1394736383 23 9 (.branch 1182728191 23 12 (.branch 1133509183 4 4 .nil .nil) .nil) (.branch 1543221247 1 1 .nil .nil)) (.branch 1560281087 2 2 (.branch 1560279103 23 23 .nil .nil) (.branch 1574961151 23 12 .nil .nil)))
private def block111 : Memo := (.branch 1610416127 2 2 (.branch 1610283007 23 23 (.branch 1577046271 1 1 .nil .nil) (.branch 1610407423 23 23 .nil .nil)) (.branch 1699694383 23 23 (.branch 1610600063 23 23 .nil .nil) (.branch 1862267423 23 3 .nil .nil)))
private def block55 : Memo := (.branch 1576865791 16 16 block110 block111)
private def block27 : Memo := (.branch 1133477887 23 23 block54 block55)
private def block13 : Memo := (.branch 669158911 1 1 block26 block27)
private def block6 : Memo := (.branch 260045791 16 16 block12 block13)
private def block112 : Memo := (.branch 2147483647 23 23 (.branch 2147205121 23 23 (.branch 2080366303 23 9 (.branch 2079833983 23 9 .nil .nil) .nil) (.branch 2147477503 23 18 .nil .nil)) (.branch 2315230207 16 16 (.branch 2314993663 4 4 .nil .nil) (.branch 2315231231 2 2 .nil .nil)))
private def block113 : Memo := (.branch 2415916031 23 12 (.branch 2362441727 23 3 (.branch 2362441271 23 23 (.branch 2362179583 23 23 .nil .nil) .nil) (.branch 2415427583 23 3 .nil .nil)) (.branch 3086983363 23 23 (.branch 2789472767 23 3 .nil .nil) (.branch 3086984191 23 23 .nil .nil)))
private def block56 : Memo := (.branch 2315251711 4 4 block112 block113)
private def block114 : Memo := (.branch 3154110403 23 3 (.branch 3153731551 4 4 (.branch 3153719551 23 23 (.branch 3153539071 4 4 .nil .nil) .nil) (.branch 3154092541 4 4 .nil .nil)) (.branch 3220827647 8 8 (.branch 3220676611 1 1 .nil .nil) (.branch 3221200127 23 23 .nil .nil)))
private def block115 : Memo := (.branch 4159668223 23 23 (.branch 3720347647 23 23 (.branch 3646942591 23 9 .nil .nil) (.branch 3724530703 23 23 .nil .nil)) (.branch 4160716831 23 23 (.branch 4159700983 23 23 .nil .nil) (.branch 4160741383 23 3 .nil .nil)))
private def block57 : Memo := (.branch 3221219327 2 2 block114 block115)
private def block28 : Memo := (.branch 3115974583 23 9 block56 block57)
private def block116 : Memo := (.branch 4831051727 23 3 (.branch 4730212351 16 16 (.branch 4531945471 4 4 (.branch 4528012483 23 23 .nil .nil) .nil) (.branch 4731168703 23 23 .nil .nil)) (.branch 5578948607 23 23 (.branch 4966041727 23 23 .nil .nil) (.branch 6299826583 23 9 .nil .nil)))
private def block117 : Memo := (.branch 7206139903 23 23 (.branch 6442431487 1 1 (.branch 6441664507 16 3 .nil .nil) (.branch 6442432511 2 2 .nil .nil)) (.branch 7447641847 1 1 (.branch 7440687103 23 23 .nil .nil) (.branch 7448428543 23 9 .nil .nil)))
private def block58 : Memo := (.branch 6441271103 23 9 block116 block117)
private def block118 : Memo := (.branch 9068084863 23 9 (.branch 8321465311 1 1 (.branch 8319974911 16 16 (.branch 8312046097 23 23 .nil .nil) .nil) (.branch 8588877823 23 23 .nil .nil)) (.branch 9260908543 23 23 (.branch 9259710463 4 4 .nil .nil) (.branch 9260920831 23 23 .nil .nil)))
private def block119 : Memo := (.branch 12482248703 2 2 (.branch 9261022207 23 23 (.branch 9260924927 8 8 .nil .nil) (.branch 9663663103 23 23 .nil .nil)) (.branch 12614156287 16 6 (.branch 12599687167 23 23 .nil .nil) (.branch 12879921631 23 12 .nil .nil)))
private def block59 : Memo := (.branch 9260924923 23 23 block118 block119)
private def block29 : Memo := (.branch 7449083903 23 12 block58 block59)
private def block14 : Memo := (.branch 4294148101 16 16 block28 block29)
private def block120 : Memo := (.branch 14881390591 23 23 (.branch 13602126367 23 12 (.branch 12883310591 23 23 (.branch 12882804607 16 12 .nil .nil) .nil) (.branch 14568387991 23 9 .nil .nil)) (.branch 14898167743 4 4 (.branch 14897119231 23 23 .nil .nil) (.branch 16624123903 23 23 .nil .nil)))
private def block121 : Memo := (.branch 19864184671 23 23 (.branch 18522013687 23 23 (.branch 18134073343 23 12 .nil .nil) (.branch 19861779967 1 1 .nil .nil)) (.branch 25229852671 1 1 (.branch 24964496383 23 23 .nil .nil) (.branch 25769730043 23 23 .nil .nil)))
private def block60 : Memo := (.branch 18134021461 23 9 block120 block121)
private def block122 : Memo := (.branch 33285860863 4 4 (.branch 29796335551 23 23 (.branch 29790568447 1 1 (.branch 25769752831 16 9 .nil .nil) .nil) (.branch 33277345663 23 3 .nil .nil)) (.branch 37027315711 1 1 (.branch 33285865471 23 23 .nil .nil) (.branch 37037244427 16 16 .nil .nil)))
private def block123 : Memo := (.branch 50456625151 23 23 (.branch 38654656511 23 6 (.branch 37044092927 23 23 .nil .nil) (.branch 39723540991 23 12 .nil .nil)) (.branch 51539200463 23 18 (.branch 50465480671 4 4 .nil .nil) (.branch 51539607551 23 23 .nil .nil)))
private def block61 : Memo := (.branch 37043830783 23 23 block122 block123)
private def block30 : Memo := (.branch 25769730047 2 2 block60 block61)
private def block124 : Memo := (.branch 79456738687 23 3 (.branch 72532097023 23 23 (.branch 68718952447 23 23 (.branch 59592671231 23 6 .nil .nil) .nil) (.branch 74077683703 23 12 .nil .nil)) (.branch 100931600383 4 4 (.branch 100797496831 23 23 .nil .nil) (.branch 103058112511 4 4 .nil .nil)))
private def block125 : Memo := (.branch 148176109567 23 23 (.branch 137422045183 4 4 (.branch 119017570303 23 3 .nil .nil) (.branch 137437872127 23 3 .nil .nil)) (.branch 206116487167 23 23 (.branch 201595027327 23 23 .nil .nil) (.branch 206156853887 23 23 .nil .nil)))
private def block62 : Memo := (.branch 103078428671 23 23 block124 block125)
private def block126 : Memo := (.branch 266287972351 23 23 (.branch 238370684927 23 23 (.branch 206158430111 23 23 (.branch 206157807103 23 23 .nil .nil) .nil) (.branch 265985982463 4 4 .nil .nil)) (.branch 412249747423 23 23 (.branch 274842779647 23 6 .nil .nil) (.branch 635655159511 23 6 .nil .nil)))
private def block127 : Memo := (.branch 2199006445567 23 12 (.branch 1099503239167 23 23 (.branch 953481526783 23 23 .nil .nil) (.branch 2127887859703 4 4 .nil .nil)) (.branch 8796067856383 23 23 (.branch 3298534881791 23 23 .nil .nil) (.branch 26388279066623 23 3 .nil .nil)))
private def block63 : Memo := (.branch 824633720831 23 23 block126 block127)
private def block31 : Memo := (.branch 206156857343 8 8 block62 block63)
private def block15 : Memo := (.branch 59592595423 23 9 block30 block31)
private def block7 : Memo := (.branch 12882796543 23 3 block14 block15)
private def block3 : Memo := (.branch 1862268607 16 16 block6 block7)
private def block1 : Memo := (.branch 64946143 23 18 block2 block3)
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
    (hsmooth : ∀R⊆S,(∀p∈R,3∣p+1 ∧ ∃k j:Nat,p+1=2^k*3^j)→(∏p∈R,BW p) ≤ smooth)
    (hmers : ∀R⊆S,(∀p∈R,∃k:Nat,p+1=2^k)→(∏p∈R,BW p) ≤ mers) :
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
    have le3 := (Finset.prod_le_prod (fun p hp=>effnonneg (e3sub hp)) (fun p hp=>effle (e3sub hp))).trans bound3
    have leM := (Finset.prod_le_prod (fun p hp=>effnonneg (emsub hp)) (fun p hp=>effle (emsub hp))).trans boundM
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
  let start:=P.foldl (fun v x=>includePath v x.2) (mersenneTail first)
  [1,2,3,4,5].foldl (smoothCap ps s C) start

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
        (ElevenRemainingWeight.smoothList ((x::xs).map (tag s)) j))*(Core243Large.mtDynamic (x-1)).val) := by
  let vs:=x::xs
  let rs:=vs.map (tag s)
  have bounds (p : Nat) (hp : p∈vs) : 2 ≤ p ∧ p ≤ C := cat.bounds _ (List.mem_map_of_mem (f:=tag s) hp)
  have hh := bounds x (by simp [vs])
  let sm:=fun j=>rootCap (ElevenRemainingWeight.smoothFloor C j) (ElevenPartitionBridge.count S j)
    (ElevenRemainingWeight.smoothList rs j)
  have jset : ([1,2,3,4,5]:List Nat).toFinset=Icc 1 5 := by decide
  have valJ (j : Nat) (hj : j∈([1,2,3,4,5]:List Nat)) (v : Ratio) :
      val (smoothCap vs s C v j)=val v*sm j := by
    have jmem : j∈Icc 1 5 := jset ▸ List.mem_toFinset.mpr hj
    rw [rapid_smooth_value vs s C j v (fun p hp=>(bounds _ hp).1) (by omega)]
    simp only [sm,rs,rapid_smooth_tags,r.counts j (mem_Icc.mp jmem).1]
  have jint:=List.prod_toFinset sm (l:=[1,2,3,4,5]) (by decide)
  rw [jset] at jint
  have ws : P.map (fun q=>BW q.2)=s.openPrimes.map (fun r=>BW (F r)) := by
    rw [←hP,List.map_map]
    apply List.map_congr_left
    intro q hq
    simp [hF q hq]
  have sint:=List.prod_toFinset (fun r=>BW (F r)) r.nodup
  have mt:=congrArg Core243Large.Frac.val (rapid_tail_frac x (by omega))
  change val (mersenneTail x)=_ at mt
  unfold upper
  rw [rapid_fold_factor _ (smoothCap vs s C) sm (fun v j hj=>valJ j hj v),←jint]
  rw [rapid_fold_factor _ _ (fun w : Nat×Nat => BW w.2) (fun v w hw=>rapid_inc_val v (by have h:=pos w hw; omega)),
    ws,←sint,mt]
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
    exact ElevenRemainingWeight.rapid_smooth_bound r.state cat (by omega)
      (bounded_cost (r.state.total.le.trans r.small)) sub sm
  · intro R sub h
    apply Core243Large.mersenne_dynamic (x-1) R (fun p hp=>(r.state.future _ (sub hp)).1) h
    intro p hp
    have := lo p (sub hp)
    change x  ≤  p at this
    have hx : 2 ≤ x := hh.1
    omega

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

private def block128 : Cache := (row 37 46 [1] (row 23 46 [4, 6, 12, 46] (row 3 54 [1, 2, 3, 4, 6, 7, 11, 18, 34, 38, 43] (row 1 62 [1, 2, 3, 5, 7, 13, 17, 19, 31, 61] .nil .nil) .nil) (row 31 46 [1, 5, 7, 11, 13, 23, 33, 35, 37] .nil .nil)) (row 69 43 [1, 4, 5, 7, 9, 11, 13, 17, 19, 23, 29, 37] (row 47 44 [4, 14] .nil .nil) (row 93 35 [3, 4, 7, 10, 15, 18, 19, 24, 27] .nil .nil)))
private def block129 : Cache := (row 751 38 [3, 13, 21, 31] (row 713 29 [2, 6, 10, 18] (row 141 42 [1, 2, 7, 10, 11, 13, 38] .nil .nil) (row 743 27 [2, 4, 8, 22] .nil .nil)) (row 887 34 [2, 6, 10, 12, 22, 24, 34] (row 851 39 [14] .nil .nil) (row 991 38 [3, 11] .nil .nil)))
private def block64 : Cache := (row 111 44 [2, 3, 6, 7, 21, 22, 23, 26, 29, 31] block128 block129)
private def block130 : Cache := (row 1471 32 [13] (row 1147 23 [1, 9, 17] (row 1103 36 [] .nil .nil) (row 1457 29 [2, 4, 10] .nil .nil)) (row 1739 34 [4, 8, 16] (row 1487 27 [12, 16, 24] .nil .nil) (row 2139 24 [5, 8, 20] .nil .nil)))
private def block131 : Cache := (row 2553 37 [2, 4, 11, 32, 34] (row 2229 20 [1, 5, 11] (row 2207 43 [4, 10, 24, 28, 30] .nil .nil) (row 2253 36 [2, 7, 12, 18, 20, 30] .nil .nil)) (row 2851 21 [1, 3] (row 2661 28 [11, 13, 19, 26] .nil .nil) (row 2973 30 [6, 8, 23] .nil .nil)))
private def block65 : Cache := (row 2161 36 [5, 21] block130 block131)
private def block32 : Cache := (row 1081 35 [1, 3, 5, 9, 15, 17, 27, 29] block64 block65)
private def block132 : Cache := (row 4371 27 [1, 2, 5, 9, 14, 19, 25] (row 3547 37 [9, 25, 33] (row 3441 22 [2, 3, 15, 21] (row 3309 21 [8, 9, 21] .nil .nil) .nil) (row 3967 34 [1, 5, 9, 17] .nil .nil)) (row 5217 26 [1, 4, 16, 25] (row 4413 24 [4, 22, 23] .nil .nil) (row 5827 35 [25] .nil .nil)))
private def block133 : Cache := (row 7103 34 [2, 4, 34] (row 6483 35 [2, 10, 14, 19, 22, 31] (row 6143 38 [2, 8, 12, 14, 38] .nil .nil) (row 6621 41 [1, 3, 9, 27] .nil .nil)) (row 7933 30 [3, 7] (row 7927 38 [21, 25] .nil .nil) (row 8191 35 [1, 5, 7] .nil .nil)))
private def block66 : Cache := (row 6007 33 [13, 29] block132 block133)
private def block134 : Cache := (row 10433 23 [10] (row 9011 32 [6, 18] (row 8831 28 [2, 6, 18] .nil .nil) (row 10211 25 [6, 10] .nil .nil)) (row 11887 24 [1, 5] (row 10641 28 [14, 19] .nil .nil) (row 11901 28 [1, 11, 23] .nil .nil)))
private def block135 : Cache := (row 16381 39 [11] (row 13763 21 [2, 8, 10, 14] (row 13757 25 [10] .nil .nil) (row 14207 35 [2, 6, 8, 20, 30] .nil .nil)) (row 17273 31 [18] (row 17089 20 [3] .nil .nil) (row 17293 32 [11] .nil .nil)))
private def block67 : Cache := (row 11903 28 [8, 26] block134 block135)
private def block33 : Cache := (row 8647 38 [1, 9, 21] block66 block67)
private def block16 : Cache := (row 3243 24 [3, 6, 12, 16] block32 block33)
private def block136 : Cache := (row 20401 24 [1, 5, 21] (row 18047 34 [4, 10, 16, 22, 26, 28] (row 18021 25 [3, 5, 6, 14, 15, 17, 18] (row 17483 28 [2, 6] .nil .nil) .nil) (row 18429 35 [1, 7, 19, 20] .nil .nil)) (row 22793 18 [4, 8, 16] (row 21309 25 [25] .nil .nil) (row 23281 25 [3, 7, 15, 23] .nil .nil)))
private def block137 : Cache := (row 23801 24 [2, 14] (row 23781 32 [6] (row 23773 33 [7, 11, 31] .nil .nil) (row 23799 21 [3, 5, 13] .nil .nil)) (row 24573 33 [3, 16, 24] (row 24571 32 [5, 23] .nil .nil) (row 25941 28 [5, 10, 11, 13, 14, 21] .nil .nil)))
private def block68 : Cache := (row 23311 19 [5] block136 block137)
private def block138 : Cache := (row 27497 20 [2, 10] (row 27033 25 [2, 3, 4, 18, 23, 24] (row 26493 16 [2, 3, 4, 7, 10] .nil .nil) (row 27491 17 [] .nil .nil)) (row 27787 29 [] (row 27527 16 [4, 8, 12] .nil .nil) (row 27823 26 [23] .nil .nil)))
private def block139 : Cache := (row 34921 22 [5, 15, 17, 19, 21] (row 33511 22 [1, 13] (row 30633 24 [7, 8, 11, 16, 22] .nil .nil) (row 34591 27 [9, 15, 21] .nil .nil)) (row 35327 31 [2] (row 35323 37 [7] .nil .nil) (row 35661 18 [3, 6, 7, 13, 14] .nil .nil)))
private def block69 : Cache := (row 28411 25 [1, 5, 21] block138 block139)
private def block34 : Cache := (row 25943 25 [4, 14] block68 block69)
private def block140 : Cache := (row 40811 23 [2] (row 39997 18 [9] (row 36857 33 [4, 10, 12, 18, 28, 30] (row 36667 24 [5, 17] .nil .nil) .nil) (row 40801 30 [11, 17] .nil .nil)) (row 41689 24 [9, 21] (row 40847 26 [] .nil .nil) (row 42621 27 [2, 14, 26] .nil .nil)))
private def block141 : Cache := (row 51841 24 [1, 11, 19] (row 49143 38 [3, 23, 24, 36] (row 46577 19 [4, 14] .nil .nil) (row 51819 18 [8, 9, 11] .nil .nil)) (row 54141 21 [7, 9] (row 51879 23 [3, 7] .nil .nil) (row 55051 27 [11] .nil .nil)))
private def block70 : Cache := (row 45631 27 [7, 17] block140 block141)
private def block142 : Cache := (row 63463 31 [] (row 56827 31 [17] (row 56821 33 [7, 9, 19, 25, 27] .nil .nil) (row 62597 21 [4, 8, 14, 16] .nil .nil)) (row 69137 24 [6, 12] (row 63487 30 [] .nil .nil) (row 69843 21 [6] .nil .nil)))
private def block143 : Cache := (row 71327 21 [6, 14] (row 70621 20 [1, 5, 7, 9, 13, 19] (row 70607 39 [2, 8, 16, 18, 20] .nil .nil) (row 71319 26 [4, 5, 7, 13, 16, 17] .nil .nil)) (row 79957 24 [9] (row 73713 23 [6, 7, 11, 12, 15, 22] .nil .nil) (row 81581 24 [2] .nil .nil)))
private def block71 : Cache := (row 69933 17 [2, 6, 8, 12] block142 block143)
private def block35 : Cache := (row 56767 32 [5, 9] block70 block71)
private def block17 : Cache := (row 35709 24 [7, 16] block34 block35)
private def block8 : Cache := (row 17481 23 [1, 6, 7] block16 block17)
private def block144 : Cache := (row 91241 19 [] (row 83471 21 [] (row 83469 17 [7] (row 83361 25 [10, 11, 18, 21, 25] .nil .nil) .nil) (row 85233 15 [2, 4, 7, 8] .nil .nil)) (row 95203 21 [3, 11] (row 94207 33 [] .nil .nil) (row 95231 19 [] .nil .nil)))
private def block145 : Cache := (row 105971 22 [2, 14, 18, 22] (row 103773 23 [4, 7, 8, 14, 18] (row 103729 16 [1, 3, 7, 9] .nil .nil) (row 105969 20 [12] .nil .nil)) (row 108131 28 [6, 18] (row 105981 18 [] .nil .nil) (row 109957 31 [5, 13] .nil .nil)))
private def block72 : Cache := (row 103681 21 [9, 17] block144 block145)
private def block146 : Cache := (row 122403 19 [10, 14, 19] (row 113647 35 [] (row 110001 20 [3, 6, 7, 11, 13, 17] .nil .nil) (row 119991 15 [3, 5, 11] .nil .nil)) (row 125067 17 [5, 8, 16] (row 122541 22 [3, 11, 14, 15, 17, 18, 22] .nil .nil) (row 126943 27 [7, 11, 15] .nil .nil)))
private def block147 : Cache := (row 141289 20 [1, 13] (row 138161 25 [22] (row 136893 25 [16, 19] .nil .nil) (row 139731 13 [9] .nil .nil)) (row 141311 25 [10, 18] (row 141307 24 [9, 17] .nil .nil) (row 144167 15 [4, 6] .nil .nil)))
private def block73 : Cache := (row 131071 38 [5, 9, 19, 23] block146 block147)
private def block36 : Cache := (row 109987 28 [9] block72 block73)
private def block148 : Cache := (row 166709 20 [12] (row 163243 23 [] (row 155523 14 [2, 3] (row 146779 25 [3, 15, 17, 19, 25] .nil .nil) .nil) (row 163369 20 [1, 11, 15, 19] .nil .nil)) (row 170463 21 [4, 8, 10] (row 170301 20 [1, 3, 9] .nil .nil) (row 170481 24 [3, 7, 11] .nil .nil)))
private def block149 : Cache := (row 188393 26 [22] (row 186247 22 [13, 17] (row 182321 24 [22] .nil .nil) (row 186449 20 [] .nil .nil)) (row 190271 23 [6] (row 190207 32 [5, 9] .nil .nil) (row 190389 21 [1, 11, 21] .nil .nil)))
private def block74 : Cache := (row 170483 21 [2, 4, 8, 18] block148 block149)
private def block150 : Cache := (row 207411 14 [2] (row 196583 23 [4, 12] (row 190461 26 [6, 10, 18] .nil .nil) (row 207253 28 [3, 15, 23] .nil .nil)) (row 207551 19 [10] (row 207457 20 [1, 9] .nil .nil) (row 211943 20 [18, 20] .nil .nil)))
private def block151 : Cache := (row 239871 19 [3, 13] (row 222259 27 [1, 3, 25] (row 220193 29 [4, 8, 10, 16] .nil .nil) (row 227291 28 [] .nil .nil)) (row 244977 33 [2, 5, 6, 17, 26] (row 244743 20 [4] .nil .nil) (row 253921 20 [] .nil .nil)))
private def block75 : Cache := (row 216263 17 [4, 8, 16] block150 block151)
private def block37 : Cache := (row 190433 24 [2, 14] block74 block75)
private def block18 : Cache := (row 144383 26 [2, 8, 10, 22] block36 block37)
private def block152 : Cache := (row 279341 18 [6, 18] (row 273401 15 [6] (row 268057 16 [] (row 262111 33 [1, 21, 31] .nil .nil) .nil) (row 273769 14 [1, 5, 13] .nil .nil)) (row 282577 19 [] (row 282427 32 [5] .nil .nil) (row 282621 28 [1, 3, 5, 6, 13, 15, 22] .nil .nil)))
private def block153 : Cache := (row 288751 28 [] (row 288383 22 [2, 20] (row 285693 18 [6, 7, 16] .nil .nil) (row 288721 22 [5] .nil .nil)) (row 293299 28 [13, 15] (row 288767 35 [12, 22, 28] .nil .nil) (row 303067 29 [9] .nil .nil)))
private def block76 : Cache := (row 285287 14 [4] block152 block153)
private def block154 : Cache := (row 326323 24 [3, 15] (row 319939 22 [5, 9, 11, 21] (row 311187 10 [6, 9] .nil .nil) (row 324393 17 [] .nil .nil)) (row 326747 19 [8] (row 326737 28 [1, 25] .nil .nil) (row 326761 25 [5] .nil .nil)))
private def block155 : Cache := (row 340931 18 [] (row 333841 26 [5, 17] (row 333407 21 [20] .nil .nil) (row 340601 24 [22] .nil .nil)) (row 364687 21 [1] (row 340941 21 [9, 10, 18] .nil .nil) (row 372569 26 [] .nil .nil)))
private def block77 : Cache := (row 329871 21 [1, 6, 9, 14, 15, 18] block154 block155)
private def block38 : Cache := (row 311043 17 [4, 6, 12, 16] block76 block77)
private def block156 : Cache := (row 380829 23 [7] (row 380383 21 [3, 7, 11, 15] (row 376763 26 [12, 24] .nil .nil) (row 380777 25 [2, 6, 24] .nil .nil)) (row 393143 28 [28] (row 384977 27 [8, 12, 16, 24] .nil .nil) (row 393213 35 [10, 18, 19, 30] .nil .nil)))
private def block157 : Cache := (row 415087 22 [1] (row 415057 19 [5, 13] (row 415031 20 [] .nil .nil) (row 415081 20 [] .nil .nil)) (row 423883 23 [] (row 423867 13 [2] .nil .nil) (row 423887 18 [6] .nil .nil)))
private def block78 : Cache := (row 414913 22 [] block156 block157)
private def block158 : Cache := (row 439819 16 [3, 7, 9] (row 432527 17 [] (row 423933 22 [] .nil .nil) (row 433149 14 [7, 13] .nil .nil)) (row 440411 23 [6] (row 440337 22 [1, 4] .nil .nil) (row 440417 16 [] .nil .nil)))
private def block159 : Cache := (row 507901 27 [19] (row 500127 16 [1, 9] (row 490107 16 [4, 6, 10] .nil .nil) (row 507811 21 [5, 19] .nil .nil)) (row 524287 37 [1, 5, 29] (row 524221 34 [19, 27] .nil .nil) (row 535463 14 [10, 12, 14] .nil .nil)))
private def block79 : Cache := (row 445183 28 [] block158 block159)
private def block39 : Cache := (row 423921 16 [5] block78 block79)
private def block19 : Cache := (row 372851 17 [2, 14] block38 block39)
private def block9 : Cache := (row 253951 34 [1, 5, 7, 17, 25, 27, 33] block18 block19)
private def block4 : Cache := (row 81659 34 [12] block8 block9)
private def block160 : Cache := (row 558689 16 [4] (row 547583 18 [4] (row 546963 20 [2, 6, 20] (row 546779 16 [4] .nil .nil) .nil) (row 553471 29 [25, 27] .nil .nil)) (row 559347 13 [5, 9, 12] (row 558741 19 [1, 11, 17] .nil .nil) (row 559457 27 [10, 24] .nil .nil)))
private def block161 : Cache := (row 565247 27 [12, 18] (row 565183 28 [7, 19] (row 565179 18 [7, 8] .nil .nil) (row 565241 27 [14] .nil .nil)) (row 570813 19 [8] (row 570621 30 [1, 9, 10, 21] .nil .nil) (row 576671 22 [] .nil .nil)))
private def block80 : Cache := (row 565133 24 [4, 16, 18] block160 block161)
private def block162 : Cache := (row 589749 18 [5, 8] (row 587263 12 [] (row 577531 23 [1] .nil .nil) (row 589711 18 [1, 9] .nil .nil)) (row 622371 19 [1, 2, 5, 7, 13, 14] (row 606097 21 [13] .nil .nil) (row 639841 22 [7, 17] .nil .nil)))
private def block163 : Cache := (row 653503 26 [] (row 653453 18 [10] (row 652831 18 [5, 11] .nil .nil) (row 653473 26 [7, 19] .nil .nil)) (row 660579 17 [1, 5, 9] (row 659741 20 [] .nil .nil) (row 667729 16 [1, 9, 15] .nil .nil)))
private def block81 : Cache := (row 639929 20 [4, 16] block162 block163)
private def block40 : Cache := (row 576703 23 [23] block80 block81)
private def block164 : Cache := (row 745231 19 [5, 9] (row 729373 19 [] (row 681931 26 [11, 15, 19, 25] (row 681873 26 [4, 10, 11, 23] .nil .nil) .nil) (row 730111 21 [5, 9] .nil .nil)) (row 761087 24 [2, 6, 10, 20, 22] (row 745951 24 [9, 11] .nil .nil) (row 761623 20 [7] .nil .nil)))
private def block165 : Cache := (row 769907 30 [2, 8, 12, 14, 16, 20] (row 761763 16 [] (row 761731 13 [9] .nil .nil) (row 761853 23 [2, 4, 7, 20] .nil .nil)) (row 786271 26 [11, 17, 25] (row 770047 32 [17, 21] .nil .nil) (row 786333 25 [7, 15, 22] .nil .nil)))
private def block82 : Cache := (row 761701 19 [] block164 block165)
private def block166 : Cache := (row 847103 15 [] (row 830111 19 [] (row 829831 18 [1, 3] .nil .nil) (row 830173 16 [11] .nil .nil)) (row 847731 11 [5] (row 847711 24 [5, 9, 17] .nil .nil) (row 865149 18 [8, 12, 16] .nil .nil)))
private def block167 : Cache := (row 879897 26 [5, 14] (row 866301 34 [6, 18, 22, 31, 34] (row 866253 21 [3, 4, 10, 19] .nil .nil) (row 879601 22 [3, 13] .nil .nil)) (row 908287 34 [9, 13] (row 880007 16 [6] .nil .nil) (row 909127 18 [] .nil .nil)))
private def block83 : Cache := (row 866163 16 [8, 15] block166 block167)
private def block41 : Cache := (row 786431 43 [] block82 block83)
private def block20 : Cache := (row 667739 17 [] block40 block41)
private def block168 : Cache := (row 979907 22 [2, 10] (row 959817 14 [1, 6, 14] (row 909247 29 [9, 29] (row 909201 27 [5, 10, 22] .nil .nil) .nil) (row 978969 22 [1, 4, 5, 12, 20] .nil .nil)) (row 980283 14 [4, 7, 8, 11] (row 980211 16 [1, 2, 14] .nil .nil) (row 1000221 13 [2] .nil .nil)))
private def block169 : Cache := (row 1095137 15 [2, 14] (row 1048573 34 [11, 23] (row 1048447 33 [1, 13, 17] .nil .nil) (row 1095013 16 [] .nil .nil)) (row 1117481 19 [2] (row 1117331 22 [2, 6, 18] .nil .nil) (row 1117707 20 [8, 18] .nil .nil)))
private def block84 : Cache := (row 1015423 25 [3] block168 block169)
private def block170 : Cache := (row 1141241 16 [6] (row 1141103 13 [2, 8, 10] (row 1130289 18 [5] .nil .nil) (row 1141149 18 [] .nil .nil)) (row 1153531 20 [19] (row 1153343 23 [6] .nil .nil) (row 1154837 23 [12, 18] .nil .nil)))
private def block171 : Cache := (row 1179421 23 [1, 5] (row 1155071 19 [2] (row 1155061 22 [7] .nil .nil) (row 1173343 17 [3, 7, 15] .nil .nil)) (row 1244739 19 [1] (row 1179429 15 [13] .nil .nil) (row 1245243 16 [2, 12] .nil .nil)))
private def block85 : Cache := (row 1154931 16 [] block170 block171)
private def block42 : Cache := (row 1118911 16 [3, 5] block84 block85)
private def block172 : Cache := (row 1319457 12 [5, 10, 12] (row 1307021 16 [] (row 1306951 19 [1, 9] (row 1306883 20 [12, 14] .nil .nil) .nil) (row 1307099 16 [] .nil .nil)) (row 1335549 20 [3, 9, 12, 20] (row 1335317 17 [] .nil .nil) (row 1362407 21 [12] .nil .nil)))
private def block173 : Cache := (row 1521983 21 [2, 4, 14, 16] (row 1491403 16 [3] (row 1460201 15 [10] .nil .nil) (row 1491967 19 [] .nil .nil)) (row 1523433 19 [3, 4, 7, 18] (row 1523107 20 [] .nil .nil) (row 1523703 25 [3, 4, 7, 10, 12, 22] .nil .nil)))
private def block86 : Cache := (row 1363847 15 [6] block172 block173)
private def block174 : Cache := (row 1659661 19 [5] (row 1572861 28 [1, 9, 11, 19, 25] (row 1572663 31 [20, 22, 26] .nil .nil) (row 1640337 14 [4, 6, 8, 9, 12] .nil .nil)) (row 1660367 15 [12] (row 1660181 23 [14] .nil .nil) (row 1660369 13 [] .nil .nil)))
private def block175 : Cache := (row 1695723 22 [19] (row 1695399 18 [3, 4, 7, 8, 12, 13, 15] (row 1688347 16 [] .nil .nil) (row 1695549 16 [9] .nil .nil)) (row 1730109 21 [1, 4, 5, 8, 17] (row 1695741 17 [] .nil .nil) (row 1732279 12 [3] .nil .nil)))
private def block87 : Cache := (row 1660413 25 [4, 7, 10, 20] block174 block175)
private def block43 : Cache := (row 1572607 25 [13] block86 block87)
private def block21 : Cache := (row 1305641 17 [] block42 block43)
private def block10 : Cache := (row 909151 30 [19, 25] block20 block21)
private def block176 : Cache := (row 1818291 18 [10, 11, 15, 17] (row 1816063 33 [] (row 1761637 22 [5] (row 1759777 12 [1] .nil .nil) .nil) (row 1816543 36 [23] .nil .nil)) (row 1919523 18 [2, 3, 6, 14] (row 1918117 13 [5] .nil .nil) (row 1919787 12 [1, 12] .nil .nil)))
private def block177 : Cache := (row 2187137 18 [4, 16] (row 2031103 31 [3] (row 2029567 34 [5] .nil .nil) (row 2096893 27 [] .nil .nil)) (row 2259967 20 [] (row 2190333 15 [6] .nil .nil) (row 2260967 21 [10, 12] .nil .nil)))
private def block88 : Cache := (row 1957937 15 [6] block176 block177)
private def block178 : Cache := (row 2348131 15 [1, 3] (row 2309721 28 [1, 7, 25, 26] (row 2282303 17 [] .nil .nil) (row 2310141 20 [1, 5] .nil .nil)) (row 2358813 22 [4, 6, 15] (row 2349019 19 [] .nil .nil) (row 2358841 17 [3, 15] .nil .nil)))
private def block179 : Cache := (row 2613881 24 [] (row 2529011 16 [] (row 2359293 35 [2, 3, 7, 10, 14] .nil .nil) (row 2610583 20 [3] .nil .nil)) (row 2638803 16 [2, 3, 8, 16] (row 2613901 21 [13, 21] .nil .nil) (row 2668049 20 [] .nil .nil)))
private def block89 : Cache := (row 2358911 19 [] block178 block179)
private def block44 : Cache := (row 2282207 13 [2] block88 block89)
private def block180 : Cache := (row 2727727 20 [] (row 2727407 24 [2, 12, 14, 18] (row 2724861 20 [1, 2, 9, 17, 19] (row 2670869 19 [16] .nil .nil) .nil) (row 2727453 14 [4, 10] .nil .nil)) (row 2919689 20 [8] (row 2727741 18 [1, 3, 7, 18] .nil .nil) (row 2920417 17 [] .nil .nil)))
private def block181 : Cache := (row 3043063 20 [15] (row 3014633 23 [2, 10] (row 2982761 21 [14] .nil .nil) (row 3042943 17 [] .nil .nil)) (row 3047167 21 [5, 21] (row 3044347 14 [5, 9] .nil .nil) (row 3047411 20 [] .nil .nil)))
private def block90 : Cache := (row 2979967 21 [9, 17] block180 block181)
private def block182 : Cache := (row 3145719 29 [1, 11, 13] (row 3145327 21 [9] (row 3079627 27 [] .nil .nil) (row 3145341 32 [1, 7, 18, 21, 25, 26] .nil .nil)) (row 3318529 22 [9, 17, 21] (row 3145721 30 [6, 30] .nil .nil) (row 3320809 11 [3] .nil .nil)))
private def block183 : Cache := (row 3460593 16 [2, 14] (row 3460207 15 [9] (row 3389951 16 [] .nil .nil) (row 3460217 20 [2, 4, 6, 14, 16] .nil .nil)) (row 3465213 10 [2, 6] (row 3464511 13 [] .nil .nil) (row 3485659 20 [1, 15] .nil .nil)))
private def block91 : Cache := (row 3351993 17 [2, 4, 7, 10] block182 block183)
private def block45 : Cache := (row 3047423 21 [] block90 block91)
private def block22 : Cache := (row 2670587 19 [10] block44 block45)
private def block184 : Cache := (row 3633151 26 [] (row 3520029 15 [4] (row 3518729 17 [] (row 3518623 22 [11, 15] .nil .nil) .nil) (row 3523087 19 [1, 5] .nil .nil)) (row 3834307 16 [1] (row 3636991 27 [19] .nil .nil) (row 3915887 17 [2, 14] .nil .nil)))
private def block185 : Cache := (row 4194271 29 [3, 15] (row 4000847 19 [2] (row 3920853 13 [10] .nil .nil) (row 4063201 18 [1] .nil .nil)) (row 4427263 21 [19] (row 4380641 13 [] .nil .nil) (row 4427729 18 [] .nil .nil)))
private def block92 : Cache := (row 3919627 16 [1] block184 block185)
private def block186 : Cache := (row 4620281 19 [] (row 4613393 16 [4] (row 4521409 17 [3, 17] .nil .nil) (row 4619441 18 [] .nil .nil)) (row 4696261 13 [1] (row 4620283 15 [] .nil .nil) (row 4696891 22 [5, 13, 15] .nil .nil)))
private def block187 : Cache := (row 5167979 15 [] (row 4849627 24 [17] (row 4717821 16 [1, 9, 13] .nil .nil) (row 5064439 12 [] .nil .nil)) (row 5228507 13 [2, 12] (row 5228359 15 [3, 5] .nil .nil) (row 5228543 16 [] .nil .nil)))
private def block93 : Cache := (row 4717631 15 [] block186 block187)
private def block46 : Cache := (row 4521343 21 [11] block92 block93)
private def block188 : Cache := (row 5448841 18 [1, 7, 11] (row 5342171 17 [] (row 5341409 17 [] .nil .nil) (row 5448189 31 [4, 8, 9, 12, 29] .nil .nil)) (row 5449721 18 [14] (row 5449629 20 [1, 11, 19] .nil .nil) (row 5449727 18 [10, 12] .nil .nil)))
private def block189 : Cache := (row 6028553 16 [] (row 5840873 12 [8] (row 5840767 19 [] .nil .nil) (row 5966321 16 [] .nil .nil)) (row 6087931 22 [21] (row 6086623 21 [] .nil .nil) (row 6088701 31 [1, 7, 10, 13, 17] .nil .nil)))
private def block94 : Cache := (row 5455481 18 [10] block188 block189)
private def block190 : Cache := (row 6290679 24 [1, 9, 11, 24] (row 6152191 25 [3, 5, 11, 17, 23] (row 6151441 23 [3] .nil .nil) (row 6160337 27 [8] .nil .nil)) (row 6291437 25 [6, 10, 18] (row 6290681 22 [] .nil .nil) (row 6632809 13 [1] .nil .nil)))
private def block191 : Cache := (row 6775729 17 [1] (row 6641429 14 [] (row 6641273 23 [6, 16] .nil .nil) (row 6641641 15 [3, 15] .nil .nil)) (row 6782901 16 [3, 13] (row 6779901 13 [1, 9] .nil .nil) (row 6920383 19 [] .nil .nil)))
private def block95 : Cache := (row 6640511 14 [2] block190 block191)
private def block47 : Cache := (row 6093309 23 [7, 11, 13, 17] block94 block95)
private def block23 : Cache := (row 5334353 17 [8] block46 block47)
private def block11 : Cache := (row 3518551 17 [1, 11] block22 block23)
private def block5 : Cache := (row 1732593 13 [4] block10 block11)
private def block2 : Cache := (row 536083 13 [] block4 block5)
private def block192 : Cache := (row 7039073 21 [8, 12] (row 7037101 14 [] (row 6971317 20 [9] (row 6970541 13 [2] .nil .nil) .nil) (row 7037659 26 [11, 21] .nil .nil)) (row 7047057 17 [12] (row 7040027 12 [] .nil .nil) (row 7265417 14 [2] .nil .nil)))
private def block193 : Cache := (row 7831749 16 [3] (row 7587033 12 [4] (row 7273571 17 [2, 14] .nil .nil) (row 7669889 17 [] .nil .nil)) (row 7841711 14 [2] (row 7841703 18 [7] .nil .nil) (row 8117281 15 [] .nil .nil)))
private def block96 : Cache := (row 7273087 23 [] block192 block193)
private def block194 : Cache := (row 8569087 16 [9] (row 8126401 15 [1] (row 8125441 15 [] .nil .nil) (row 8126431 24 [1, 3, 5, 15, 17, 19] .nil .nil)) (row 8748463 23 [23] (row 8569177 14 [1, 5] .nil .nil) (row 8750099 16 [4] .nil .nil)))
private def block195 : Cache := (row 8939901 15 [5] (row 8939729 21 [] (row 8761251 16 [1, 6] .nil .nil) (row 8939873 12 [2] .nil .nil)) (row 9036353 17 [6] (row 9034673 22 [2] .nil .nil) (row 9042127 17 [9, 17] .nil .nil)))
private def block97 : Cache := (row 8759067 18 [18] block194 block195)
private def block48 : Cache := (row 8123383 33 [] block96 block97)
private def block196 : Cache := (row 9128831 18 [10] (row 9043967 20 [10] (row 9043899 15 [5, 9, 12] (row 9043871 20 [6] .nil .nil) .nil) (row 9128829 12 [7, 8] .nil .nil)) (row 9141501 19 [10, 19] (row 9129189 11 [1, 5, 9, 11] .nil .nil) (row 9142269 19 [11, 15] .nil .nil)))
private def block197 : Cache := (row 9386743 17 [3] (row 9238881 18 [5, 7, 17] (row 9228287 20 [16, 18] .nil .nil) (row 9239071 15 [9] .nil .nil)) (row 9435263 20 [6, 8, 12, 16] (row 9396187 19 [1] .nil .nil) (row 9435641 16 [] .nil .nil)))
private def block98 : Cache := (row 9226687 15 [5] block196 block197)
private def block198 : Cache := (row 10456351 22 [3, 15] (row 9698107 18 [1, 5] (row 9437171 25 [10] .nil .nil) (row 10238863 15 [3, 15] .nil .nil)) (row 10555869 15 [7, 12] (row 10456977 16 [4] .nil .nil) (row 10669457 21 [8] .nil .nil)))
private def block199 : Cache := (row 10899257 17 [8, 16] (row 10684379 28 [4, 8, 24, 28] (row 10684031 14 [2] .nil .nil) (row 10897681 16 [15] .nil .nil)) (row 10899453 20 [10, 20] (row 10899443 14 [] .nil .nil) (row 10910973 20 [6, 18] .nil .nil)))
private def block99 : Cache := (row 10683787 20 [] block198 block199)
private def block49 : Cache := (row 9437163 23 [2, 8, 20] block98 block99)
private def block24 : Cache := (row 9042289 22 [] block48 block49)
private def block200 : Cache := (row 12057083 18 [2, 10] (row 12048961 12 [1] (row 11681723 17 [8] (row 11679653 14 [8] .nil .nil) .nil) (row 12050431 22 [1] .nil .nil)) (row 12058601 25 [] (row 12058531 22 [15] .nil .nil) (row 12177343 19 [] .nil .nil)))
private def block201 : Cache := (row 12189647 15 [4, 14] (row 12189603 16 [4, 6, 11] (row 12189503 16 [] .nil .nil) (row 12189623 18 [2] .nil .nil)) (row 12319217 17 [8] (row 12302131 21 [] .nil .nil) (row 12581357 17 [] .nil .nil)))
private def block100 : Cache := (row 12177401 20 [] block200 block201)
private def block202 : Cache := (row 13283327 16 [4] (row 13281789 15 [3] (row 13265617 19 [1, 5] .nil .nil) (row 13283187 13 [1, 2, 5, 8] .nil .nil)) (row 13942783 16 [] (row 13564029 19 [9] .nil .nil) (row 14074171 16 [3, 5, 9] .nil .nil)))
private def block203 : Cache := (row 15351781 17 [3, 15] (row 14548881 20 [3, 5, 14] (row 14529947 18 [4] .nil .nil) (row 15338891 20 [14] .nil .nil)) (row 16003059 13 [] (row 15663547 22 [17] .nil .nil) (row 16233571 24 [] .nil .nil)))
private def block101 : Cache := (row 14244149 18 [4, 8] block202 block203)
private def block50 : Cache := (row 12582813 24 [7, 8, 18] block100 block101)
private def block204 : Cache := (row 16252861 29 [] (row 16250851 18 [17] (row 16249951 18 [9, 11, 17] (row 16248823 18 [] .nil .nil) .nil) (row 16252801 21 [17] .nil .nil)) (row 16777183 27 [] (row 16252897 24 [1] .nil .nil) (row 17522657 14 [] .nil .nil)))
private def block205 : Cache := (row 17878001 13 [2] (row 17710591 17 [3, 15] (row 17707861 18 [17] .nil .nil) (row 17711081 22 [6, 14] .nil .nil)) (row 18087743 25 [] (row 18084233 18 [2, 10] .nil .nil) (row 18087913 24 [] .nil .nil)))
private def block102 : Cache := (row 17700751 23 [1, 21] block204 block205)
private def block206 : Cache := (row 18792337 17 [5] (row 18480127 26 [] (row 18477721 22 [7, 17] .nil .nil) (row 18481011 25 [3, 17] .nil .nil)) (row 18874311 16 [11, 14] (row 18870727 23 [] .nil .nil) (row 18874343 33 [24] .nil .nil)))
private def block207 : Cache := (row 20911771 15 [3, 11] (row 19398619 24 [13] (row 19396213 16 [] .nil .nil) (row 20884663 16 [3] .nil .nil)) (row 20913917 19 [8, 14] (row 20912681 18 [6] .nil .nil) (row 20913951 15 [1, 9, 15] .nil .nil)))
private def block103 : Cache := (row 19396177 27 [5] block206 block207)
private def block51 : Cache := (row 18456573 16 [] block102 block103)
private def block25 : Cache := (row 16248703 21 [7] block50 block51)
private def block12 : Cache := (row 11669443 18 [3] block24 block25)
private def block208 : Cache := (row 21798911 27 [] (row 21368647 13 [5] (row 21338011 15 [1] (row 21112977 24 [2, 5, 8, 24] .nil .nil) .nil) (row 21794477 15 [] .nil .nil)) (row 21821927 17 [4] (row 21821567 13 [8] .nil .nil) (row 23363551 22 [5] .nil .nil)))
private def block209 : Cache := (row 24114281 15 [] (row 24096451 17 [13] (row 23871457 21 [13, 17] .nil .nil) (row 24100861 23 [17] .nil .nil)) (row 24349861 14 [] (row 24117179 23 [] .nil .nil) (row 24351727 22 [5] .nil .nil)))
private def block104 : Cache := (row 23867117 14 [] block208 block209)
private def block210 : Cache := (row 24379361 23 [6, 22] (row 24379247 16 [12] (row 24374927 14 [4, 10] .nil .nil) (row 24379293 18 [11] .nil .nil)) (row 24638387 22 [] (row 24379391 18 [10] .nil .nil) (row 24641489 21 [] .nil .nil)))
private def block211 : Cache := (row 26562043 16 [] (row 26531233 13 [7] (row 26527573 13 [3, 7] .nil .nil) (row 26547137 12 [] .nil .nil)) (row 26563601 15 [] (row 26563583 17 [12] .nil .nil) (row 26566609 17 [5, 11, 13, 15] .nil .nil)))
private def block105 : Cache := (row 25161727 24 [] block210 block211)
private def block52 : Cache := (row 24373247 15 [2] block104 block105)
private def block212 : Cache := (row 29094321 12 [5, 11] (row 29064703 27 [23] (row 28491739 14 [1, 7, 11] (row 28160219 13 [] .nil .nil) .nil) (row 29092351 17 [5] .nil .nil)) (row 29097947 24 [6] (row 29094431 23 [] .nil .nil) (row 32505727 23 [] .nil .nil)))
private def block213 : Cache := (row 35416063 27 [11, 23] (row 33548287 28 [] (row 32505793 12 [] .nil .nil) (row 33554167 25 [5] .nil .nil)) (row 36143941 13 [5] (row 35422207 20 [1] .nil .nil) (row 36171249 13 [12] .nil .nil)))
private def block106 : Cache := (row 32505763 15 [] block212 block213)
private def block214 : Cache := (row 36954737 21 [14] (row 36175871 16 [] (row 36175803 24 [10, 16] .nil .nil) (row 36906393 15 [6, 15] .nil .nil)) (row 36962257 22 [] (row 36962047 14 [] .nil .nil) (row 37741007 20 [2] .nil .nil)))
private def block215 : Cache := (row 41828349 13 [1, 4, 8] (row 41769449 15 [] (row 38797201 24 [3, 7] .nil .nil) (row 41826871 13 [1, 7, 13] .nil .nil)) (row 42677077 17 [] (row 42676021 15 [1, 11] .nil .nil) (row 42689489 12 [] .nil .nil)))
private def block107 : Cache := (row 38792539 16 [1, 9, 15] block214 block215)
private def block53 : Cache := (row 36175593 18 [3, 10] block106 block107)
private def block26 : Cache := (row 27131901 17 [2, 5, 9, 11] block52 block53)
private def block216 : Cache := (row 48687103 24 [3, 11] (row 48228331 26 [11] (row 46680041 20 [6] (row 43633729 16 [1] .nil .nil) .nil) (row 48228539 11 [] .nil .nil)) (row 48695561 20 [14] (row 48689023 21 [15] .nil .nil) (row 48746109 15 [7] .nil .nil)))
private def block217 : Cache := (row 48758583 21 [3] (row 48749853 16 [] (row 48746469 12 [] .nil .nil) (row 48750817 14 [9] .nil .nil)) (row 48758783 19 [12] (row 48758691 11 [7] .nil .nil) (row 49209343 21 [] .nil .nil)))
private def block108 : Cache := (row 48746111 14 [2] block216 block217)
private def block218 : Cache := (row 50331549 25 [1, 16, 24, 25] (row 49282931 22 [18] (row 49277009 16 [] .nil .nil) (row 50317313 20 [] .nil .nil)) (row 53127167 17 [10, 12] (row 53118521 25 [2] .nil .nil) (row 53131773 15 [12, 15] .nil .nil)))
private def block219 : Cache := (row 58103407 16 [] (row 56297953 16 [15] (row 54263739 17 [1, 4, 7, 8, 12, 15, 16] .nil .nil) (row 56305481 15 [] .nil .nil)) (row 58186459 14 [1, 9] (row 58180673 19 [12, 14, 16] .nil .nil) (row 58188531 22 [9, 15, 21] .nil .nil)))
private def block109 : Cache := (row 53133243 12 [6] block218 block219)
private def block54 : Cache := (row 49217527 22 [1] block108 block109)
private def block220 : Cache := (row 64983427 14 [13] (row 64930057 20 [1, 5] (row 64012709 19 [12] .nil .nil) (row 64946143 20 [15] .nil .nil)) (row 67108351 28 [3, 15] (row 65011447 22 [5, 9] .nil .nil) (row 70749457 16 [] .nil .nil)))
private def block221 : Cache := (row 72351537 16 [1] (row 72343423 26 [] (row 70844413 17 [3, 7] .nil .nil) (row 72349183 22 [15] .nil .nil)) (row 73138173 14 [2, 11] (row 72351583 12 [] .nil .nil) (row 73912529 14 [] .nil .nil)))
private def block110 : Cache := (row 70831421 17 [2] block220 block221)
private def block222 : Cache := (row 77585041 16 [9] (row 75093979 25 [25] (row 73924511 19 [6] .nil .nil) (row 75485181 16 [] .nil .nil)) (row 81899647 21 [] (row 77585077 16 [] .nil .nil) (row 83583691 13 [] .nil .nil)))
private def block223 : Cache := (row 85354961 23 [10, 14, 22] (row 83650807 18 [] (row 83650793 19 [6, 16] .nil .nil) (row 83655779 16 [] .nil .nil)) (row 87171023 18 [4] (row 85377521 15 [] .nil .nil) (row 87293841 18 [] .nil .nil)))
private def block111 : Cache := (row 83618779 15 [7, 11, 13] block222 block223)
private def block55 : Cache := (row 73924467 16 [5] block110 block111)
private def block27 : Cache := (row 58195857 23 [1, 5, 17, 18, 20] block54 block55)
private def block13 : Cache := (row 43589841 14 [2, 7, 10, 11, 13] block26 block27)
private def block6 : Cache := (row 20914139 17 [] block12 block13)
private def block224 : Cache := (row 97517181 13 [] (row 97492987 15 [] (row 97385983 17 [] (row 96468233 20 [14, 16] .nil .nil) .nil) (row 97509343 11 [11] .nil .nil)) (row 98434321 18 [7] (row 97517289 13 [1, 9] .nil .nil) (row 98435053 20 [] .nil .nil)))
private def block225 : Cache := (row 100646911 25 [7] (row 100628483 24 [14, 18, 20] (row 98554111 18 [1, 5, 9] .nil .nil) (row 100644861 19 [6] .nil .nil)) (row 100662501 22 [1, 3, 15, 18, 21] (row 100650623 17 [4, 6] .nil .nil) (row 100663097 19 [8, 12] .nil .nil)))
private def block112 : Cache := (row 98553971 15 [14] block224 block225)
private def block226 : Cache := (row 113967103 17 [15] (row 106266621 14 [3, 10, 13] (row 106248189 23 [15] .nil .nil) (row 112618889 15 [] .nil .nil)) (row 116377099 16 [9, 11] (row 116259977 16 [] .nil .nil) (row 116377617 13 [4, 9] .nil .nil)))
private def block227 : Cache := (row 129891361 18 [13, 17] (row 129852187 18 [] (row 116391677 18 [2] .nil .nil) (row 129860113 13 [11] .nil .nil)) (row 141500393 21 [12] (row 130022401 24 [5, 7, 21] .nil .nil) (row 141646507 24 [1] .nil .nil)))
private def block113 : Cache := (row 116391603 19 [10, 16] block226 block227)
private def block56 : Cache := (row 106230899 16 [4, 8] block112 block113)
private def block228 : Cache := (row 144702463 23 [15, 19] (row 141688831 17 [3, 9] (row 141687751 15 [] (row 141684727 15 [13] .nil .nil) .nil) (row 144571313 17 [12] .nil .nil)) (row 146061309 20 [15, 19] (row 144703051 16 [9, 11] .nil .nil) (row 147652581 17 [1] .nil .nil)))
private def block229 : Cache := (row 147848887 9 [] (row 147848191 15 [] (row 147847807 17 [] .nil .nil) (row 147848793 20 [2, 4, 7, 20] .nil .nil)) (row 155188027 22 [] (row 155170303 21 [7] .nil .nil) (row 167289691 15 [] .nil .nil)))
private def block114 : Cache := (row 147822977 10 [2, 10] block228 block229)
private def block230 : Cache := (row 194724643 14 [] (row 174527813 12 [2, 6, 8] (row 174342143 11 [] .nil .nil) (row 186908671 15 [9] .nil .nil)) (row 194790171 17 [] (row 194774317 14 [] .nil .nil) (row 195034341 9 [2, 7] .nil .nil)))
private def block231 : Cache := (row 201261061 17 [17] (row 197108221 22 [21] (row 197096191 18 [9, 15] .nil .nil) (row 197130737 13 [] .nil .nil)) (row 201325053 21 [2, 12] (row 201325001 18 [2] .nil .nil) (row 201326143 20 [] .nil .nil)))
private def block115 : Cache := (row 196870111 20 [9, 15] block230 block231)
private def block57 : Cache := (row 174310221 12 [11] block114 block115)
private def block28 : Cache := (row 141646963 15 [7, 11] block56 block57)
private def block232 : Cache := (row 227932469 13 [4] (row 217054933 13 [] (row 212508671 12 [2] (row 212503121 15 [] .nil .nil) .nil) (row 227631067 17 [1] .nil .nil)) (row 232724867 21 [] (row 232479151 15 [15] .nil .nil) (row 232755123 14 [10, 14] .nil .nil)))
private def block233 : Cache := (row 260046847 25 [] (row 259979263 16 [7] (row 232783871 15 [6] .nil .nil) (row 260045791 18 [5, 9, 11, 17] .nil .nil)) (row 283293013 14 [] (row 280005421 14 [3] .nil .nil) (row 289273697 26 [6, 10, 18] .nil .nil)))
private def block116 : Cache := (row 232783169 16 [4, 16] block232 block233)
private def block234 : Cache := (row 301989291 15 [] (row 295305161 13 [] (row 295305159 19 [3] .nil .nil) (row 301940733 23 [4, 10, 18] .nil .nil)) (row 310377607 15 [] (row 301989503 18 [8, 18] .nil .nil) (row 334626779 12 [8] .nil .nil)))
private def block235 : Cache := (row 393739537 15 [] (row 385875209 16 [] (row 373719169 14 [11, 13] .nil .nil) (row 389496823 17 [3] .nil .nil)) (row 402603647 13 [12] (row 402497551 13 [5, 11] .nil .nil) (row 402650111 17 [10] .nil .nil)))
private def block117 : Cache := (row 349175327 13 [8] block234 block235)
private def block58 : Cache := (row 289404699 12 [1, 12] block116 block117)
private def block236 : Cache := (row 434109889 21 [] (row 425054181 11 [1, 3] (row 424500497 14 [14] .nil .nil) (row 425066449 13 [5, 7, 9, 13] .nil .nil)) (row 464908837 15 [] (row 455262133 12 [] .nil .nil) (row 465042569 11 [] .nil .nil)))
private def block237 : Cache := (row 465567743 15 [6, 8] (row 465534463 16 [] (row 465510909 14 [9] .nil .nil) (row 465564081 18 [6, 7, 10, 17] .nil .nil)) (row 519825433 18 [7] (row 519568417 19 [] .nil .nil) (row 519958657 12 [1] .nil .nil)))
private def block118 : Cache := (row 465042943 25 [23] block236 block237)
private def block238 : Cache := (row 566755303 19 [7] (row 520092673 9 [3] (row 520022017 13 [5] .nil .nil) (row 536866807 26 [17] .nil .nil)) (row 578813951 17 [] (row 578807743 14 [] .nil .nil) (row 590609681 10 [] .nil .nil)))
private def block239 : Cache := (row 620755771 22 [5, 7, 17] (row 601355857 15 [] (row 590610431 13 [2] .nil .nil) (row 620677663 12 [3] .nil .nil)) (row 669253583 13 [] (row 637308769 24 [11] .nil .nil) (row 698350691 12 [] .nil .nil)))
private def block119 : Cache := (row 590610333 13 [2] block238 block239)
private def block59 : Cache := (row 519962623 13 [3, 11] block118 block119)
private def block29 : Cache := (row 402651967 17 [9] block58 block59)
private def block14 : Cache := (row 212465437 12 [1] block28 block29)
private def block240 : Cache := (row 805169153 13 [2] (row 787478323 18 [3] (row 780140541 24 [6, 9, 11, 21] (row 771745841 15 [2] .nil .nil) .nil) (row 788527601 18 [2] .nil .nil)) (row 805300007 17 [10] (row 805300003 12 [] .nil .nil) (row 805300211 13 [] .nil .nil)))
private def block241 : Cache := (row 931135487 18 [12] (row 930955231 17 [3] (row 930084251 12 [] .nil .nil) (row 931021823 16 [2, 12] .nil .nil)) (row 1039135843 13 [] (row 1038999817 14 [] .nil .nil) (row 1039996897 13 [13] .nil .nil)))
private def block120 : Cache := (row 805304831 19 [6, 18] block240 block241)
private def block242 : Cache := (row 1133370937 15 [] (row 1073733343 26 [15] (row 1073602561 16 [1] .nil .nil) (row 1132003121 17 [2] .nil .nil)) (row 1133509183 15 [3, 15] (row 1133477887 13 [9] .nil .nil) (row 1133510647 18 [1, 13] .nil .nil)))
private def block243 : Cache := (row 1338398849 15 [] (row 1241504179 18 [] (row 1182728191 19 [] .nil .nil) (row 1310394331 19 [7] .nil .nil)) (row 1395128829 15 [3, 7] (row 1394902409 13 [12] .nil .nil) (row 1396594687 9 [5] .nil .nil)))
private def block121 : Cache := (row 1156955747 17 [4, 10] block242 block243)
private def block60 : Cache := (row 1040179177 13 [13] block120 block121)
private def block244 : Cache := (row 1576769489 12 [] (row 1560281087 10 [2] (row 1543492073 14 [6] (row 1543221247 11 [1] .nil .nil) .nil) (row 1574961151 18 [7] .nil .nil)) (row 1577045849 14 [] (row 1576865791 12 [5] .nil .nil) (row 1577046271 16 [1, 5, 7] .nil .nil)))
private def block245 : Cache := (row 1821048499 14 [3] (row 1610600063 11 [] (row 1610416127 16 [2, 16] .nil .nil) (row 1610600421 18 [7] .nil .nil)) (row 1862267313 20 [12] (row 1859645989 18 [5] .nil .nil) (row 1862268607 18 [5, 9, 13] .nil .nil)))
private def block122 : Cache := (row 1610283007 25 [] block244 block245)
private def block246 : Cache := (row 2147074051 22 [1] (row 2080358881 12 [7] (row 2079833983 20 [11] .nil .nil) (row 2080366303 14 [7] .nil .nil)) (row 2147477503 21 [15] (row 2147205121 12 [7] .nil .nil) (row 2147483647 26 [] .nil .nil)))
private def block247 : Cache := (row 2789470757 17 [4, 16] (row 2415916031 13 [6] (row 2315251711 16 [3, 11] .nil .nil) (row 2483008987 12 [] .nil .nil)) (row 3154092497 15 [8] (row 3119771777 11 [8] .nil .nil) (row 3220545541 10 [5] .nil .nil)))
private def block123 : Cache := (row 2315231231 12 [2] block246 block247)
private def block61 : Cache := (row 2079453283 12 [] block122 block123)
private def block30 : Cache := (row 1543204867 16 [] block60 block61)
private def block248 : Cache := (row 3723935707 16 [9] (row 3221200127 16 [12] (row 3221200029 13 [4, 11] (row 3220827647 13 [4] .nil .nil) .nil) (row 3221219327 15 [2, 6] .nil .nil)) (row 3724534589 8 [] (row 3724010561 13 [] .nil .nil) (row 3931182993 15 [] .nil .nil)))
private def block249 : Cache := (row 4479254369 22 [] (row 4294148101 14 [5, 13] (row 4159668223 16 [] .nil .nil) (row 4294434817 14 [] .nil .nil)) (row 4966041727 16 [] (row 4724883453 11 [3] .nil .nil) (row 5586805821 14 [] .nil .nil)))
private def block124 : Cache := (row 4156023049 10 [1] block248 block249)
private def block250 : Cache := (row 6441656321 15 [] (row 6441271103 15 [10] (row 6234038537 14 [4, 8, 12] .nil .nil) (row 6441383939 11 [] .nil .nil)) (row 6442432509 16 [9] (row 6442431487 15 [1] .nil .nil) (row 6442432511 12 [2] .nil .nil)))
private def block251 : Cache := (row 8312038171 13 [3] (row 7449083903 12 [] (row 7447641847 23 [1, 9] .nil .nil) (row 8311039369 16 [15] .nil .nil)) (row 8588861443 10 [] (row 8588345347 15 [] .nil .nil) (row 8588877823 19 [] .nil .nil)))
private def block125 : Cache := (row 6442450941 23 [5, 9, 17] block250 block251)
private def block62 : Cache := (row 5980919809 14 [] block124 block125)
private def block252 : Cache := (row 12614139907 11 [] (row 9261022207 18 [] (row 9259710463 15 [3] .nil .nil) (row 12599687167 20 [] .nil .nil)) (row 12882796543 20 [11] (row 12882526211 14 [] .nil .nil) (row 12882804607 20 [5] .nil .nil)))
private def block253 : Cache := (row 25232739929 12 [8] (row 17176674313 16 [11] (row 16624123903 15 [] .nil .nil) (row 24695866889 16 [] .nil .nil)) (row 51539607551 20 [] (row 49392123881 15 [] .nil .nil) (row 59592595423 17 [] .nil .nil)))
private def block126 : Cache := (row 14881390591 16 [] block252 block253)
private def block254 : Cache := (row 100931731409 9 [8] (row 79456667611 13 [11, 13] (row 72532097023 17 [] .nil .nil) (row 79456894939 15 [3] .nil .nil)) (row 137437872127 15 [13] (row 137422045183 20 [3] .nil .nil) (row 167730474367 18 [] .nil .nil)))
private def block255 : Cache := (row 412249747423 17 [15] (row 274842779647 24 [] (row 265985982463 15 [3] .nil .nil) (row 280743131401 13 [] .nil .nil)) (row 824630312963 11 [] (row 586071973889 15 [] .nil .nil) (row 824633720831 10 [] .nil .nil)))
private def block127 : Cache := (row 206158430111 18 [] block254 block255)
private def block63 : Cache := (row 68718952447 21 [] block126 block127)
private def block31 : Cache := (row 9259311107 9 [2] block62 block63)
private def block15 : Cache := (row 3220695041 11 [] block30 block31)
private def block7 : Cache := (row 771610601 16 [] block14 block15)
private def block3 : Cache := (row 93354073 16 [11] block6 block7)
private def block1 : Cache := (row 6930023 18 [] block2 block3)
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


namespace PP77After47
open Finset OMA.ElevenCensusReplay OMA.ElevenPartitionBridge OMA.ElevenReplaySound
open OMA.ElevenGuidedFullChunks

def residual : Node := ⟨[23,31,37,47],[1,1,1],8603714673,34,48⟩

private theorem counts_three {S : Finset ℕ} (total : ∑ p ∈ S,cost p = 3)
    (at_most_one : ∀ p ∈ S, cost p ≤ 1) (j : ℕ) (pos : 0 < j) :
    ([1,1,1] : List ℕ).count j = count S j := by
  have vanish (k : ℕ) (hk : 1 < k) : count S k = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨inS,hk'⟩ := Finset.mem_filter.mp hp
    have bound := at_most_one p inS
    omega
  have sum := (partition_value S (fun p hp => (at_most_one p hp).trans (by decide))).trans total
  change count S 1 + 2*count S 2 + 3*count S 3 + 4*count S 4 + 5*count S 5 = 3 at sum
  rw [vanish 2 (by decide), vanish 3 (by decide), vanish 4 (by decide), vanish 5 (by decide)] at sum
  by_cases one : j = 1
  · subst j
    have h : count S 1 = 3 := by omega
    rw [h]; decide
  · rw [vanish j (by omega)]
    simp [Ne.symm one]

theorem realize {a : ℕ} {S : Finset ℕ}
    (pr : ∀p∈S,47<p ∧ p.Prime ∧ p≠2 ∧ p∉({3,5,7,11,17,19,37,43,67,83,257,331,661}:Finset ℕ))
    (bal : (2^a+1)*2^34*(∏ p∈S,(p+1)) = 2^(a+1)*8603714673*(∏ p∈S,p))
    (no : ∀p∈S, ¬257∣p+1) (total : ∑p∈S,cost p = 3) (small : ∀p∈S,cost p≤1) :
    Realizes true a residual S := by
  have disj : Disjoint ([23,31,37,47] : List ℕ).toFinset S := by
    apply Finset.disjoint_left.mpr
    intro p slot hp
    have low := (pr p hp).1
    have alternatives : p=23 ∨ p=31 ∨ p=37 ∨ p=47 := by simpa using slot
    omega
  have den : denominator 3 ([23,31,37,47] : List ℕ).toFinset = 8603714673 := by decide
  have state : State a 34 3 ([23,31,37,47] : List ℕ).toFinset S :=
    ⟨by decide,fun p hp=>⟨(pr p hp).2.1,by have := (pr p hp).1; omega⟩,
     disj,no,total,by simpa only [den] using bal⟩
  refine ⟨state,den.symm,by decide,by decide,counts_three total small,by decide,
    fun p h=>(pr p h).1,?_,by decide⟩
  exact Finset.disjoint_left.mpr (fun {p} old hp => (pr p hp).2.2.2
    ((show (excluded true).toFinset ⊆ ({3,5,7,11,17,19,37,43,67,83,257,331,661}:Finset ℕ)
        by decide) old))

end PP77After47
namespace PP77After47
open OMA.ElevenGuidedFullChunks

theorem uniform_after_47 (closed : Closed true (81,residual)) : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1_H4_R1.H2 := by
  refine ⟨0,?_⟩
  intro a S _ ha _ pr bal locks total small _
  exact (close closed a S ha (realize pr bal (fun p hp=>(locks p hp).2.2) total small)).elim

end PP77After47

namespace PP77After47
open OMA.ElevenGuidedFullChunks OMA.ElevenCensusReplay

private def box0 : Box := ((77,⟨[23, 37, 47, 6143, 11887, 131071],[1],295148912228812922457,69,131072⟩),PP77Packing.unpack 374 0x223a2f25e9960b0243e1089160c40412c21260cb66854a847c09f9216123e90202202a21112724f0047c8000b00115c9fa248f94a909158a142c00a47d17804a5a4212e2262901025281529a6400d0974cc7c8f8140ac87c80a089049e8dd21222a1f02c002100146c2845cc3e9a1f0006c28162c825484ec504e918014a191f800040a6018508a414823706e502c1207c0a041095b0c00245a4b6c3020911f43e58101f000a040a194a488922a4a54a436022c029b86414848a8cc4054941b40440223e509365482502595205282370b343281408ada1f0e3430961028010146005284ad000922619420b222c30849288f968950220)
private def box1 : Box := ((76,⟨[37, 8191, 8647, 131071, 190207],[1, 1],151116835453392886641189,78,190208⟩),PP77Packing.unpack 404 0x18fb1f25e53da12cb4223e058495c032a1160102860050c0117a420d8158a104484911023788341219010000101687ca0984941a48bc97811f400082223f28408f84088a796010814a1023e1068604942f21100110148252d8a5081402522f0fc1f4d10808f8340008b0d0fc60000146814a508111f23e47c8f96cc1296883222c02852a1f43e0001064822726e5e64528803724e01044813f269e523e8010243e1c09324a102a5a00885222049004a928c2049d0fa4100013027464e5843e058000240a0489c360a06c7cb040062c205a11214610a11f07e412464226c0fa21f02c00010a447c1b2cb049e9f9142500c2051442851214048034b2c88f95a180111143447c0a8c904cb2d24a458)
private def box2 : Box := ((77,⟨[37, 47, 743, 8191, 8831, 131071],[1],9444874626832735823097,74,131072⟩),PP77Packing.unpack 404 0x89e87d0f904830663e07d088b220916549650948a14647e5861842549483452816923e87c3004a1f00c028a508260d04904b0940f800311f049069295919fb6810d11f009492d2eb0a140a1204f1b1f0821412725e10222228612c052024e4dd323e47c19250a352a104c1f4aecdc97831272c82d580114032c000218000554fc250a824a12a4a110d110f968b04940ac4cc89c2888290811f42020043e0985888093a4a054286a090f84b06a60102ca50e4300220243e5420280227a4e9b647c024c980215b2c3002a4245d20685948240984a18291140b080614a52970308490b2cb2952052a10488fb71822912253a85829a27e90a242528425282406549491287c8f91488192902222)
private def box3 : Box := ((74,⟨[23, 37, 47, 8191, 23773, 131071, 16777183],[1, 1],39614084319809913229533683439,96,16777184⟩),PP77Packing.unpack 384 0x2cec7c8f942054084a138604902ca4452a3640594bc123f59069099fa607c301480502099222f080510fa270c21062c8a050494832840921249424458581a0fa4ba09040f8140802489c88f8164d2402811f2cad2a1421228142d091370ca5b6c56200e108fa1f42c02047cb0a04888252a0211f091012647eb85e49c8834085120449cb228142010091116252b5a8fa37294b20b22f2ca045868100942142c241609048a050c2520286450e26cc52c4252294a522814b191f2c0fa4830916146048160102445e89d1794a1244e49d1a0989360ac9848244d0c305192723e5046642293026508498908f958024404bd139429294a122a011101212f022220)
private def box4 : Box := ((74,⟨[37, 47, 8191, 23773, 131071, 524287, 9043967],[1],162259281104205286368818331685053,108,9043968⟩),PP77Packing.unpack 169 0x63f4ae07c8090f848a529040a097c8f848a01603e1084038c18a50820270952100c2508140ac8487c2458643ec544496a90c41360a301f84222240220a34f27e4c1022916c7cb22801114125027e07ca087c1820010644222860049ca106d0880b2c881a502044e40050024ec89102)
private def box5 : Box := ((75,⟨[23, 37, 47, 8191, 23773, 131071, 524287],[1, 1],1237940208781186923774541071,91,524288⟩),PP77Packing.unpack 282 0x15ff13d2723e1902689d0b000801516181142047c939142d2091223524047c9309a424c001fed1d239429248e12a41343e0049d93800001014ba10840b8841428124464e89c2001084b888991f868094864489ca122968b094222226d0a4047c010f9420408047d10a04444bc02047c24000047c25495038294a1091605295893b2f20c00a12c841824d2905093b4700a413204c0830a0061022a242484849d0fa1f0834209e2a24b244d425b1f081f0002821608807fca109509a48454)
private def box6 : Box := ((76,⟨[23, 37, 47, 8191, 23773, 131071],[1, 1],2361188068331251630833,72,131072⟩),PP77Packing.unpack 386 0x14f00ff49268dda2ba61002c820f91f2c29424120a11f28048249a4211284a508408808893842847c93b01649ca04c405009261b432e412180411025240002c825063e0bd0f948fb4092093924000b809048a132c3a2d809a15c4e4140084e945ec8449223e44fc2048bd10892405222024d0f801021f084a52901420cdd308684592412bc37000200281140280d2229222f24e049da98142047c32284929961028408fb592d09248a088144a21f48c8fa48fa40a018408b44e05a410b2b25112450091f04e0c8487c938502058000610209148a0523e0902b411791f0c08f94208047c2101028430802640d0a1415130948b2488421086200903e502c80b204d8a56)
private def box7 : Box := ((76,⟨[23, 37, 47, 23773, 262111],[1, 1],576464129520991983,60,262112⟩),PP77Packing.unpack 232 0x21f9274c92089c90f8053002d41b609010027491f0c08808f92f03e0580005200329a1048a448bca3b652868420f927881503450d26d2c09b042da004bc90f92010251f22243e5816520924f84e1422c88908a080404904861804a818042104c0a45663e594a100202a4930046e9960102a4a5225ec7ca5002811685814001324fcfc8f96004d02c081a0502020e2a52049e8b0200a2b4165006)
private def box8 : Box := ((76,⟨[23, 8191, 11887, 27823, 131071],[1, 1],18889620203679864390639,75,131072⟩),PP77Packing.unpack 386 0x46ed0942409c93a2f02d28502d210002a3ed46869028161ec0a01494000f804210285e4bd1290801248a1284893a11140000117a6508524149160f83f0094a10826585012450000024e45028420407c9b92f2c21004904c12995888f8024824595322624e5950b4a2952445a311f0042c2a32023e47c10a04bd1b804a1002da1810324888012c1023e87cb222c0f914a05484a50942019499324e8bc0938148a048bc8b081424480409085285a1f284a05094081245a12111f23e47ca1023e47d0f83201652c00250a161069114a502c93b2f27e012907122814000009b960a12b42c450294a1622243f09cac10940978254800088b2002940a52b42c5091169e4)
private def box9 : Box := ((74,⟨[37, 47, 11887, 131071, 141307, 262111],[1],77371632303843855447478101,87,262112⟩),PP77Packing.unpack 268 0xa7e54265e98412594a1020d32cb2868142a21f4091250f95001a5684a1023e87c8fa6529148ba202d0fa2508924c9e08f90650814a540859296c2450817052c3e47c3240694b4c7f0f90430008652c0091792f4c939408f800041a001c0b0021f24e47ca149080650223e100804b11134c081b29148b292815252814a10203edc23e12a104008fb27891f2c888f92f04e009c0000020000a54c82045811508ac5484090fb7d281270b68944c8f813408b0002958ac10)
private def box10 : Box := ((77,⟨[37, 47, 8191, 11887, 35327],[1],4611794075065933071,63,35328⟩),PP77Packing.unpack 348 0x89c8f91f00840a9003e0108079290842179470ca818654847ca5a02eb2d4a12b4ac522c3094254db00824214c01fe5a4b400d25a0614cb28488b880130752858b449cb23e5094a1024e5948f904a1069048fa4b0a495a12223ec7c250841880b200d8a045094308f96196812db09424142814252817191f43e47c2104c245284a45682026991f281588a09290169800168a52941a52c1488a982ca8447d0f81f282538328612c01a90294a12296962a424d2c4b68342948051a0fa4a122a428d8652a214b290131f03e47c0f8058210c0034965848a4041294125294a1092221f62c2692848b85a)
private def box11 : Box := ((77,⟨[23, 37, 47, 8191, 23773],[1, 1],18014572776062223,55,23774⟩),PP77Packing.unpack 254 0xd3c03fd1b9408f94b094300a2a311fa911f24e44450208105a49842852b012f23e45220a4214a3e49d89a810a124703e487c02105520a040120401496009427e447c97a6099012f2c380490305a124c28304050208e47c25249048997a68d83532c08208bd348121f0286523f050280680b20082a024a052d92414a4132694000a0450023e506d2544db02c24102201ff8c8f94a508058a5022d32ca52824a4529402449cb91970c458a)
private def box12 : Box := ((78,⟨[23, 37, 47, 8191, 11887],[1, 1],9007665275272437,54,11888⟩),PP77Packing.unpack 392 0x88e01fe4fd9b960852a06452842887d21023e948e124ca87ca1242a421009227222c8204528488808a50961804420540b410fa2f64e012b420d04a60089ca0525e05a68122280114210224e45831f0c00b1806100200060ca10834a14091f23e010805090b49654a2c3607c08a412940b484a01283e58610851a14a0480f81f2c32900161028480a5440d25a5a0a450914254445e0fcb404b68018500f91f000081401381f2858b29541250f80014a1223e47c0938420400580160bd36064e440000018034b2d30048140ac403fe0bc32224e007c20581006584800a41091521642c82504c3286008d2942454cb2084130ca524494a405fe191f2d32da5c0c15988b2220c28454)
private def box13 : Box := ((78,⟨[23, 47, 743, 8191, 14207],[1],72062312087764941,57,14208⟩),PP77Packing.unpack 283 0x93da3811f0202c430029e5a041a109c08f8360d90111f22084a9094a580061f2970a4548260d064e4bca0160002811408fa114000a8c591112f03e1a4182c4580488f8064520ca81096130c002c140c9384210d2d08001f20c18a124c30409049252a42847c8f8601423e09c913b48f84a4194248447d11384a5604e984910932c0003284205b4809320c28001194252d2699101106549040b228420542906d91f2c205a4a0948065814298b0c30a242048849d2542a509a44122)
private def box14 : Box := ((78,⟨[23, 37, 47, 743, 16381],[1, 1],1125984144015063,51,16382⟩),PP77Packing.unpack 216 0x46e4fd21226e9b102f2a011f4a51309412400109c201043e444044d0485ad446e87ca1008161094346083410f82728688fa3f226e8fd13a00001140a10b0152444c559011f2cb285224b00b05385a4a52620848329498b23e90c09b6c08b49410250020009164047d11300222a48a50915241848817a1f03e8591026018040b08148b2a6122c00a45442403e8c452)
private def box15 : Box := ((79,⟨[23, 37, 47, 743, 8191],[1, 1],563026440609693,50,8192⟩),PP77Packing.unpack 299 0x151d0f927244e184100f934a05a6052811041f084a909050240c9c03fcb08160047cb0e38002924b49249a100a168c13c13a50f81f2843094250840a01a644458403410623e9911654a054a012842508311f2c3200850b0495921623e4bca14942a8f8480f8421491f48040a50845050ad42ca5229610f827402a140b2a41250804929a42140900ff961a6986100c02014a8628cc47c8ac87c88b00485850a80de8f9650294a018051a18016d81fe2c20180242c50c208596214917032a43094a4845296488805fe07fe09fe92)
private def box16 : Box := ((79,⟨[23, 37, 47, 743, 6143],[1],140750882052063,48,6144⟩),PP77Packing.unpack 246 0x53c2f92f623e50002b11007f81f2c6500c01692840a1280270811610a142485094a00bc30290605186508011f0c2102941182120c240c5a2ca5911270810400250423e981f2c8000258014303e90e6410829419a45e48ed2cb20850304dc2108609023e4bc25a104000013b64001800160102821f03e09c8f82169049311f042c00020012911f23e522c25209103130610a4a10942c8529430949911109309342c5202)
private def box17 : Box := ((71,⟨[23, 37, 126943, 786431, 4194271, 6152191, 6291437],[1],10633824047797381608920477388134984901,124,6291438⟩),PP77Packing.unpack 226 0x46e4bc939645800127400000ca0449d0b20ea1902c93821f23ec106402d000932228490afa3f43e1023e0c50484a04d0020c00030296506484a182c3024c00b0c09b0026e18419300811f0c3224965a111f0000c24564842087c0f81429b00816c1222090492122948a0d0878a3a6a54a409b90064458425204c0008f94024524462223e508114ad0913f664f105841204c44520)
private def box18 : Box := ((71,⟨[126943, 786431, 1048573, 4194271, 6152191, 13942783],[1, 1],87112294197881818198974350447031936490971,137,13942784⟩),PP77Packing.unpack 146 0x31f2c9391f02444e07c0008f91f0c260590006d0029065620926194a04124a424592f024f0580006680580022745e07c00093b60c47c180008f91f220004c0000f96948140ac459610a447c93911690d108fa4300449498ad08364520ca994a90806d204)
private def box19 : Box := ((72,⟨[23, 37, 126943, 786431, 1048573, 4194271, 6152191],[1, 1],5316912869001649619543470785597407487,123,6152192⟩),PP77Packing.unpack 361 0x46e01fe09ca1b313743e47c1209023e0448d1c8fb348a904cb660963703e45007c0080f904809397191f4800112743e50002262c93921f04e500006c0010a5044d2400908149ad865a20915a1223ec9280488124050814825a495013a37481f028116dc14205e29e4dc93900121f680004a019406890f81f228140329104813a41b2c20104c28502b1112723e004981f009401210e2a5212ad323e00520916120b152d0a1274926508111158108259004a50a24b0201ff4c0fb1f66ec47da0504811f44443e87d8f8688010bc32942052a400800b0023e89c0f800127003e000000005044e447c0108032c104908250c01252884a522db842)
private def box20 : Box := ((78,⟨[37, 751, 3967, 94207],[1, 1, 1],72058285235531817,57,94208⟩),PP77Packing.unpack 420 0x24e163e0dc3060914b023e00007d2058148208887c8f81f29142524d0f84420180134a5124ca980648542850a5484e592f4b32704a1248a4d2914248dcb0226e4fd2001023e102c80108f800022f003e0009a69490140b23e00005044e018024a09024e12a244b4316408407cb44e47d9381f20029650029169871022b420c4bcb23e000054002a11429069420d2800922746e5b2f24e900cb2c20100925205b70582413020922f23e0580022f0004223e8845229241205066a1f46b065020d289c088880f95888349640450932744e8122223e90a5290815a1020044ec9c8f81f03e5861185848a44050a2792a342452848938612a40aa484994244522d40b0028248a50948b6d8fa60050294a14c3440946502a71801600124)
private def box21 : Box := ((77,⟨[23, 31, 6007, 56827],[1, 1],562959981865341,50,56828⟩),PP77Packing.unpack 392 0x4764e87d093a6120402292700916000489203ec7d9000093a6847c0009781f29272c88108020c9c9795a0da0221408f8608da1f2a60b6020604e10a004a88f85010b0a007405023e47c88a0522940a0c7c000f80012743e89c93a2724e1c4a030a0350fe114a2409b4248010865094088a120ca10a042100d2584a102c120012f26e9468614226e089ca4c9d1b94a087d10f86005965047d0824102a42012840b68143008d13a260104c388e42491005083a41840a50282861059100016500043e09c97b42520e0a04bd1b940a1623e0010c201800410d1016d4c00b428148b0008111f24e414a06440585a580934b000c010f94030082c245a647d08a0018024b4d0f841080b004)
private def box22 : Box := ((78,⟨[23, 31, 6007, 14207],[1, 1],140742472105881,48,14208⟩),PP77Packing.unpack 416 0x12792f24e01004089c32c0110f91f294b0804312081421283650805250925a08b2223e87cb081608fa656c41a1965003e0000596991f09413400220a1502019492412c02001fec9c9391f24e50284a102023ed9528192f02812f823e180000401b0a4c5e49300f81656c00201791f24c020410402a02f24e89800408012009964452c3e07d8f860906944a00047c939652836441960a92814025496000087c93942450b450800b842a01f23e9096100948a1684a0180024e47c93a21f422002223e07c34d032c0a0528152409c8f92f2c02508c8832a921f25e4bc0a4502242228324a252c1141f294b095201094298600102d100140343e49c17d42110911f20c08090002009c88a40050494a500c2c41023e07c88801b2e10a852)
private def box23 : Box := ((78,⟨[23, 37, 6007, 11903],[1, 1],140740554707523,48,11904⟩),PP77Packing.unpack 328 0x11f8c17b425464e8dd0f84a1264e0fc00a049c890000117a111100164fca1022222002ca11780127222d13a60047c00000a124c08f80024a0928152280c9d258ca180101f26e098252785e900e0a88893a0000012f25e80084440487c8000323e1081610c281652c32e2968a5284b8b2ca38600d0c0013940208490911521024f0844456c0a528412586412c0a10084a982d342958a049c3122c08fb6458153022a530d2420520b149b23e12c209cb080040808f84250814a52910482050949328140294603e09da8d00915000b23e12a14a160c00a47ca40052)
private def box24 : Box := ((77,⟨[23, 31, 751, 6143, 56827],[1],144118286422378953,58,56828⟩),PP77Packing.unpack 407 0x14724e1b647d0b0b5100148b420284a40dc89394f463e47c8f860087c019250282c025b412102948ab91f4a4a412a420543e18011f23ec5c14092502815210848e47cb03e41822b16d9049304e041242da191252122a2169c58049a008123971952102495a887c0f81f222291f4cb28242001800142dd24850a54020200d1644000984b008214703e94cb42948a529412596052a3221f044e012c2c102c0290ca0040522c0250912f044e444580000026204848490a24880f827622800011f0ca102c82506c8f948a1a29016408450a4a1494284bd320cad2481faa1647d8a4595247c88294a4a50294a18314b0458699140030004e47c30816854824b0a482450484a5291430028148909252)
private def box25 : Box := ((77,⟨[23, 31, 751, 14207, 36857],[],72058456173339409,57,36858⟩),PP77Packing.unpack 236 0x938588f8272d21624cb0d0f91f22f1f0b10492c8122a530c002445965c0297689c93865029428292d20450b4a92801f22914250811f20c98a5296524840a56948888fb61d412524ca87c3662c938422902848b69413094942056a1525495a8542a1f2d30c01a1004aa6186502816092a61800402109430003e185328250b0084241a91f02c250294a9a1610882114396840329530c8a500a52526)
private def box26 : Box := ((78,⟨[31, 751, 6143, 10211],[1],1125912913915623,51,10212⟩),PP77Packing.unpack 284 0x97a02f284a50913f28e96840244191f294a045628327227e49c08f940b028048b2ca1082150830a101f029402742d32b61041032da0d4910616924a92422d02525284320223e96285a0549369914218588252d219b91f6da58958a052e035702a0652027e47c0b84e0184020594b0002c012122d3291f2080015a120222449112f2a5a40126c28120850a50046a342492422cb4848b6a4240447ca00005815b08081065b650285802007c32c820584a0544965e16892524)
private def box27 : Box := ((77,⟨[23, 31, 751, 7103, 8191, 131071],[1, 1],9444749703168787604577,74,131072⟩),PP77Packing.unpack 426 0x4bd2b8480309160059600506ca1084a0544ca122b36194a128104aa194a1224d114b6cb4290412493c9394000205e228e4bc3081060b02942049d9391650208408fb11142122c8a0059011faa5090182102800737647e47c1a168541212d2012494939420444909142c47ca926291f268021011031f0a4211968b0089049e90915f44e47c0201242c40b4c302085258a12821f4c20054284b89053f03e502c0012058311f0093488a902b01f00225e49c9287ca5248412890814ad4c020984201224e184a0509340a509430d28685595b1089c301462b16180011f283412122815935623e49d34841a10a40000a8010842c47d13b607cb22283161940a508312700204c2190258a0d23e92940913108ca050c808a942)
private def box28 : Box := ((77,⟨[23, 751, 7103, 8191, 253951],[1, 1],590299035629646867327,70,253952⟩),PP77Packing.unpack 323 0x3370e2f025e9484193a1f243e044050c8a1e862200921f222025e58021f2b04a1044e40001222d178140342206902f4a6903e100805019396508021f486009494890fb607ca88452953082400f9134a5222b116cbd2169005a8444195b0294212623e07d9ba370854350938490888800011393f00824925b111f22c800ad589c9384210091680001a991341a96806452cb48410021423e07f90f92f00b21f4ca942c2412a415212e94200488d83f0fc11fa43090a49290822723e48fc322202228001432842850a4250c440140a0510f911041f242c900ac58)
private def box29 : Box := ((77,⟨[23, 31, 751, 7103, 262111],[1, 1],2305855890602028927,62,262112⟩),PP77Packing.unpack 221 0x4dc9f81f2848890f96018114a0923e00d8541020085004ec7c8285225e58060012952d081641623e0050a81302f25e51d3222c34a4002047c0208f8052184058b6940a502d2522294a109284b239278020914b81ac9091f92f080424502a607c20c849c0089a942c8f9200409108a01191012f2489400b497909024a08122861c10224ed46c302953218050a5481524410)
private def box30 : Box := ((78,⟨[23, 31, 7103, 9011],[1],35185093728159,46,9012⟩),PP77Packing.unpack 419 0x55c9ba06801023ed504e19440014204108a401f84891392f2284252b01f03e50028148a16822f69137622ca012002c0a84504861250a48a4c9c00b4a152b09612208224113860447d0f811f000040801f290610280013408f925024c7ca0191652940a5282432804193c3f04e9a1f4849090f922723e01084082058601009048a5429100511ba51ac4bca0847c8a5091618840a05942d29430f8000490219618408285282530904021660c802018042050c02108410fa424991f2824080b2082270c212931607c02195b082c49c9386104a490f8276c36280687ca102400c0a44520ca10a42801003e47d8fc14259420100c32c205840285a6c4508502450860047c800a10858030803179b1482241914a1009142410)
private def box31 : Box := ((78,⟨[23, 31, 751, 7103, 8191],[1, 1],72058271495363487,57,8192⟩),PP77Packing.unpack 326 0xab91f26960003fc8fa2709483405904a0902c2108bd8b00832708211f6c8893b40801835b0161029142811c9b911f00284093a521245e49d8a104c908a19443286128104b1988024591024250825917943084900f8240a1449408f84a90ca05020912f29421280064000020003fe05fe4dc1392f29240b00c08000fc1420a852e0a08be25a1169840210286932c00b0840a506969284250284205969848b049014088a845b65968bc979274968a920859323ed42c611f4c211028409108a059021026c4549272a11f29003042052c939508fa4088800a4c7ca4548)
private def box32 : Box := ((74,⟨[37, 751, 35323, 253951, 524287, 1048447],[1, 1],316913232392696353782570401007,99,1048448⟩),PP77Packing.unpack 289 0x5a2726e40cbc8fa647c300911f291f004049006142091f208133600526e4bdb09ca00c1083400011b91f00901650843ed8121f28065022684017b610294100251242c098f912f02813004647e8fa48808fa1f023e00050806ca459111f0428268bcb000b401130026e8593260148201250a4106e8f91f08048a52858b0a1685090493861242841b228402252e13a52102a1f43e04418004121800169109165943284212222624e47ca12004cb09502850842858410a914c322940136a4a122a25a12)
private def box33 : Box := ((76,⟨[37, 751, 8191, 35323, 253951],[1, 1],4722388671750470425233,73,253952⟩),PP77Packing.unpack 349 0x25f5694a10c90b03e47ca09204203e087cb44e1622008480a05196d4c8a052c8f86582a4888024bd2147c0098fa1f29161091410012009c651c979687c28194210810489b0f901005a1027e581f43e549160804548100689e306c008f827242200094a04850281306c92901f42c25904028489d1b848b2c2056c81a47cb23e00d60ac0008f940a412c14a962e28929420a181f2c02c122243e904814204994b49544a50a2232f26e59270494a0c7c0b4c8012404142a1103489393729432964a50811f23e18488a52913421942102942052a4a45948244c45281f2d2458258a5285b44992016168200ff4)
private def box34 : Box := ((77,⟨[31, 37, 751, 8191, 35323],[1, 1],576465730886133873,60,35324⟩),PP77Packing.unpack 292 0x13f45f07d23848810f9000111249bd270a848a180142440d0002d141b0b24a50a214a94c24944f9b048a4c447c939692c2900c24410911f062940b008490f8605000959a5815201404e1848113a1f0860044cfc88f81480b022c011780400309601160124e09520001fe49cb0c240994000fa2f6a2702caa0045023e111062940093291f2204ea3b4a0f81616202cb04029111f06900240a08fb1f04e182ca0858591f2914140b2e17a374c3000825210462ca10062901600112834b0c00121292165c2)
private def box35 : Box := ((74,⟨[37, 8191, 9011, 63487, 94207, 131071, 524287],[1, 1],2596157009944489865395561070008233,112,524288⟩),PP77Packing.unpack 420 0x12723e1024e07d9102852c30b2429089148b29434886445044e4fca44fc9f8654209503220c00b0ca5090016000104087c8fa21103127208264004445026e4bd0fa1f42006c89139526191707c139408011082844bcb0806485b0447c939501b2810158a14c03e12960a5831604cbd210922f2949117912744a3e0450801412405409114019792f444e48004bc8f823723e0047d8018f8021f6850008342442a0510f900150225429171029593a9148f969865002940082014843e49c8f94112090c38a50848a852a6458014a10f9652c112f25e5b1492d2496d428419830c9883091213687cb648213249345e89c324e058040b008148a5e624a92c0109179150a5940a109420c9c93a11300031112644d4db4c8b204b64452)
private def box36 : Box := ((77,⟨[31, 37, 8191, 9011, 94207],[1, 1],18447271530061027977,65,94208⟩),PP77Packing.unpack 365 0x11782f2c259024212812f08425a0c304941113d43447d0f8420fa1f6848a0844c41003e5084300a250010b22912221f24ed0d252c00b43e87d3004811f29214832910492d0a4a087e9382724e812a11137a2da8049c893a6528616404c008528105908fa4747e180342cc87c08a08845243e5246e1800600400449d10a909d91b2c2484522a06450a165961008014652948a5a803e502865484931062a4a1223e47d2199652934205b137122915350a4a047ca90d12481323e54a14a92d00ac45a126991f2a34210222c8205242a5252831f2ca89915245a647cb2d3290525400c80a180140ac9e4a1f4e256815225694a54854)
private def box37 : Box := ((77,⟨[31, 37, 8191, 9011, 35327],[1],2305868146183284099,62,35328⟩),PP77Packing.unpack 340 0x157008491795193b4a9046e12904b05a25a45a21f2d6052222b14b44bc1a892d125941021294b0280480b03e50840a12444e4be210a04ad0081423e94cac4410861281849241c26ecbd3091150a410905390806897965084893a408090093b3f23e0100916580142447c329111007a5c0965864050091650203e448005003e10902620d042c29629508f81f42b4a049d14205084204bc1b801348fb42247cac5481518a908521000ca018ac8f91f2911f2494a100684250c00a452840b459652a5a1e29430240931f0ca12d2054d91f2c210926050481442099750209225252)
private def box38 : Box := ((77,⟨[23, 37, 8191, 9011, 63487],[1, 1],9223588390105468881,64,63488⟩),PP77Packing.unpack 315 0x89e9791f23e849d17a2703e00000d98031111134824c51c8f858a0847c1b4c0020966a2f0904ac410a06013927291f4006811040254200ff2c342da87d1b02085049a523e47c2852879a5022243e1292164122c8f81f23e44995800132090164447cb696c4d06a65960c452941a92912724e009cb0584a522c9800b2f04892182124a849c9795a52840b0ca90c00b08215a196903e5c40489aa849c32203e596529432094108a5286000591f2a430023ed94a004bc9b223e84904c0b002484a400810669508f91334b49684906d25281525c23e4544)
private def box39 : Box := ((77,⟨[37, 8191, 9011, 45631],[1, 1],288235360631106711,59,45632⟩),PP77Packing.unpack 274 0x2138272cb490691c0328201f02c2016243e1800403028494a12814249685024180848b0cb2285a00509612f23e12c8a504c8f91f4a438596052c2920a14a9085284a5e296010c1a9840a01023e45b5a59170a92cb2ca52969804121020815890fa61280694941310d09323e47c9b91227226000224e09c328146520915088b2a607ca014224c088a47cb2c8fa42b00c01a184018132db050c04285083650860a52d209080960b0cb4294a5294190a5229520a9a)
private def box40 : Box := ((75,⟨[31, 751, 14207, 16381, 94207, 131071],[1, 1],154742582764740419803987947,88,131072⟩),PP77Packing.unpack 348 0x51c9784a903e10900482887c00888a109408fd222372c8823a4b28114b8264e10840a0c7c8f9604529114a4841a1f084408a47c93a0402089420d0f848244d23e89426cb281418f9689d323e4844184020ab243e001085e18011f24e58111f200628488f80216049b40a5424ec852812114a9244a21f4284011394250804825a4284e19240a390619607d25094910a48407ca07c00a4581f44e50080000040a50803f284021024c8ac1208114247d380424c324e5022d8f811f4004c32202d0a18592702ca04000523e5900011f03e8d24e0120ca44492a65a4a0540664c24124d20449c8a844514943224)
private def box41 : Box := ((75,⟨[751, 14207, 16381, 94207, 253951],[1, 1],9671447126462263213078197,84,253952⟩),PP77Packing.unpack 322 0x9ba75042cb009430c9c18a12842052902765e91c097a41204184309b0e400029064bca0d0924205660b12703e4942c21f2800616a13647e210c268162ea120a94a494840b862d18a99124b8849d138420181f6924a0a487c8fb6102690500f9114a1062b12f43e44126ec49c8f91f0006424ec8000049c93a001408090fb02003432d22d264294252849a52841f27ed044e52860098a0654a1f2da902811490a9492742c0003b0064e07c0012504b1f26e09c022410c7c32801500a00007c0200909168168c0212d36cd047c8a129618a492d9250924a504)
private def box42 : Box := ((74,⟨[23, 14207, 16381, 131071, 253951, 288383],[1],39614228329497996294535975473,96,288384⟩),PP77Packing.unpack 222 0x22f2c88fa1424909400f861813163052940979600d827083ec47ca129060c9081408b407d0fa1f60d83c50da18017b487fa4594a122943091248a502424e5691f49004b2840a102cbecc0f958b45ab5503226c34d8f820612096a162a410b20d2929425494102447da98016d86d46961924165481658650a1654a5a122aa2a40a5443e9295a0586c8184965e10248a1284a50)
private def box43 : Box := ((75,⟨[23, 751, 14207, 16381, 131071, 253951],[1, 1],309487232001744158468389443,89,253952⟩),PP77Packing.unpack 396 0x22700ff04e47c8fa650942c90ca149411bc4f09c88f93709111111154830824a044499149a47c0a4085c921f4c8a50b521911647ca502c8fa14a5862a424c87cb6952580250b4d8a12294343e09c0809b0c0020d08141394245848241222b4a52971a8bd2109c34a42124e00008c7d90f965296564849249864418425824208841289142cd0a1112647c8f860d2c8a4c9c117811f43e5b48893940a8522a4099391f0d01a444bca05023e5948a059790c0080a0544244d13a6804dc1a45043e47c8080130002222814b0b04a98942106904b48051a8db1f4c0247d29965e20925b2ca045406e69904b28114a40da618a422d0c880b4d3326866b9c60001429165a4a194b4921432e86)
private def box44 : Box := ((75,⟨[23, 31, 751, 16381, 131071, 170483],[1],151116521161440554196909,78,170484⟩),PP77Packing.unpack 344 0x11fa649c0002d68600d44d0fa278840030209042500486414b2707d0fa40a09cbb2244914a509143162840897878986585a1048600546950f80040b2c8a12c8f86491248a4a8d81f02d212c38294025280508258011f2c2194a52294b0c00a102d0f8276cb206860092943208ca90c8092522c344e47c0a1000941b03e50000c008fa25a90a48a5091534c02047d2508265921148a9c1f43e001024e9284134c20142840b2d2d022961014252814a5094650d1b23e586005628511a909052c89ca50622c0a01a432da4502a5252a14a18534c250ca0812c3282614216c006889a10)
private def box45 : Box := ((76,⟨[23, 31, 751, 14207, 16381, 131071],[1, 1],37779351890931986534883,76,131072⟩),PP77Packing.unpack 289 0x66e4bd2528654842c450c0f861020a10048f800421223e59424585a5484a41244e4bda89e8f96441a30481fa1f2d08a08407c88a126848309114899381f081420a10484130819607c3000902618024208450a40fd141712888db41007f92724e89d10f841420da164807ca0528242500b1221f04e8d8493927000c88240bc0f94924502c0130c20c52d24454243e5a410b284a8d58509650a150a1284080f9647c9391000014252805a900484a90c00a4403fec7ca5a6452287a9624e48d2942040543e0052)
private def box46 : Box := ((77,⟨[23, 31, 751, 14207, 16381],[1, 1],288235779775327773,59,16382⟩),PP77Packing.unpack 399 0xd5cb0bf802009224f524e87c30008408000b64e8902a5303e0010e24e047c00000a52804b0209645005e12861084205080216502b1f402027e01fe09da3848f84034004942096427e89c32b10658150a508261c1042508242562a61914828d958b09049290a4a10812f2c328252521222d502110249250225e4d0c18205941025201ff24f1244e19610c250002c2549812698001f0002964444591f4914250602ca844dcb43e4bc0a1092c0308fa4a542f2450910450fd11f4c30a41201494430b521042a0048a5b04a52840252832400bfd13e6c1284ad09161283489386de2eac1284830861091408a562911276c2807c8a0049c32a6528214a1c484a104a68522811142916d0290)
private def box47 : Box := ((78,⟨[23, 31, 37, 8191, 9011],[1, 1],4503776207621553,53,9012⟩),PP77Packing.unpack 354 0x15707e09064e129640582600909560968060b05e0458000040bc8024803fc9fa60580400f84a0084fc349342819430c09091b90685043e1a7522223e07c0fa049819219601009536d008647c8f8001640500911f0a4218144308312700d08b4696018481025284b01805e01a06548111f4a169a6005080588f8148245c4248010b3647ca58948a549152d242914309488b03e07d0a122948252a1402744e986001023e07c30b14030004c8f9014284102d343e520a461522080712062969222841320942003fe05fe986981f4805a445295212423e852b42544b68528480ffd329510fc02450fa4a948508a8923e4544)
private def box48 : Box := ((78,⟨[31, 37, 751, 8191, 8831],[1, 1],144120512681693181,58,8832⟩),PP77Packing.unpack 255 0x2374842001fe4bd9392f23ed26b425c8400832b1647c8f80116441c992689d025400a94250a2142487c0f86041022d2d229142490b22724e10c14a5b4ac9222d11f23e81a649ca05950f8412050c8a080a52c881285294a502921f43e1953d028480fb1f2b0616960252c1f06c00ac523e0c502b0165870c162694a454948b449492492933694a61805281443e485224e89cb26c4a502a169a69861260d2424d494a4852222912744924a526)
private def box49 : Box := ((78,⟨[23, 31, 751, 8191, 14207],[1, 1],144126687756529503,58,14208⟩),PP77Packing.unpack 161 0x149c03fc1392724e89db24e1824b0286004bc1780050b4c938429a5081124122449e13916900924329410b696024400d006d8fb1f2c14248005020a211f0da2854b14290f901f0c8a102949108a49495a12812724e592421042d34a425e49509888a847c892a591f40424846d2522)
private def box50 : Box := ((79,⟨[23, 31, 37, 751, 6143],[1, 1],281505794655429,49,6144⟩),PP77Packing.unpack 378 0x23f00ff23e12834b096d95a852a24b6c82054806449205e5a436284a8050c8f864d29161f320480f9521009421486005623e07d247db09680124e5023e90000800601228058a087c2109421a40921084244014229e49cb24e9295272e8a4581490a5243e18231f822a24890a47c210914a450858249097007fcb6ca07c0fa690c024124294a564c3095b0c8820d803432c0a0d81420218202ff24e47c939649024e07c36950a5091612e2c529430940029840250294254850b29432840ad44964447e0fa370a6e487c21803492120000223e00000849202848890893931488082447c2447d88a44859131f23e1948a10848b23e852404901f29530c4909164454)
private def box51 : Box := ((79,⟨[23, 31, 37, 751, 8191],[1, 1, 1],1126069004080719,51,8192⟩),PP77Packing.unpack 338 0x8fc03fc07fd34de1fc94a50802744e10841f204ca52294b282420129101111f0c9b903420f947a2c01b0c13a0100260049ca090aa6058014824928644d4c09988f900060c552a607ca568130656c250b06284594938e9381f028140b000ca1a2484890a47d2504c8a00542c93c2724e47d09210a00402009c8a00007d8fe12f604e40008540a002cb2094250814a44bda584b2c8346294a100a610814254a411384212a620128488fa50a50ca1050a02610942419124b2029410fa11148a54a645202ffcf5323e49ca903e5a5060252f24258692c2500852100b1432d190a12294888b22)
private def box52 : Box := ((79,⟨[23, 37, 751, 3967],[1, 1, 1],17592541535313,45,3968⟩),PP77Packing.unpack 328 0x1c7c03fc8f91f296c9d0f961840a0050901649c01801314c80a52d08a49b5b09db00ca84582723e07da0a129403480d16900960a8498652b10492db69802428b204c97a6523ed043e10c0030228402492823744e0143e18001f2c0025024848b04201ff27e452c12122b4a12085a09c2401004ca49d303e12224849287c03000811f8820449026ccda50b2c01648db1f08425a294a103e0005206a2764da2548492560ca1402c088205940a4182cb24e07c8f9694c300080165100848284508698040a100864490941258425294a502d323e5949212b00140a52815252)
private def box53 : Box := ((79,⟨[23, 31, 751, 7103],[1, 1],8797249602657,44,7104⟩),PP77Packing.unpack 287 0x12f00ff28e09c0b46002812704806049860410852fce0f814218409a906c2013841fa0091401a089c0f81418300d5350c0130c8a4100c36420a42724e41095607c25244208242c49c0fc0692294b0a0c06129638222cb89528201943001229214807fd0fb2703e5023e0596120a0100370c2c12025e59519a0591f294120595208595b2926180140a4523e47d1381043180401b6c8f848a8542d2c52c20124223e16943ce030852d11048212843220009116584a50a43428042502848a12295212)
private def box54 : Box := ((73,⟨[23, 31, 47, 3547, 16381, 524287, 786431, 4194271],[1],2596148711873278643304620550209829,112,4194272⟩),PP77Packing.unpack 308 0xd9c9381f0842059605029419212222901f2244d1b80268400052c9249bd252c1520d682672026969091650a1102645a024026ff445c9c8fa60102d3020834a1062952508428c52a40a13916a52b11525c26a2652004910121f084a58412f08061022960052c2050294204044000009c88900f969081420528409a106c32b6000106d365e005910014b228409396c7c8209080000268dd1386a1681370c01b20831f00c902049c9797108235b0082650ca080580011420544961008164800040005283e5200)
private def box55 : Box := ((73,⟨[23, 31, 47, 16381, 131071, 1048573, 1816063],[1, 1],316912686351377654013060573207,99,1816064⟩),PP77Packing.unpack 282 0x49ed7d23a27024f58000113600c7c000b0940218048018054b044d822a131498f93f24e0c0049c2059420047db0800014097a11f2a0051f0000064e87cb04e0102220921270b049120449b65028111f2823136194b2842144200812f24e1802708889fa6160c24ad2a10000127281f008400a596b444580111f63e4059270a160447c090082c5286932c8a2492942591f002840a98042b23e47d8fb508fa358008f86180c34b0c11408219408a49285254c0209f4b0d354848020924)
private def box56 : Box := ((74,⟨[23, 31, 3547, 16381, 131071, 524287, 770047],[1, 1],5070604024629666434400991906977,103,770048⟩),PP77Packing.unpack 319 0x24749ed028364889ca8590142914a51f496050cc880b294212c08b228444e000449d349364c4550fd0fb408f8140a00508127094a00c4c858498b0094a12a8e528598f8274c8b244d3a506245e4cc4447c022849d0f92f090027224e05042008681122727e00847c882a59134320422809048b2ca92840b4049ca499100127294925a61940824d494a0d047c9792f048cb0002c8fa2204689b924264508534889ac591211f2c893222824f480612291409f94a084dca52004200a420148418a4180429421029165940b002a4b1023e44892)
private def box57 : Box := ((74,⟨[23, 31, 47, 3547, 16381, 131071, 524287, 786431],[1],81129666589007363867661369553029,107,786432⟩),PP77Packing.unpack 249 0x13fa6b23e92d4281a12142451c9a7964a0c9db2b402ccc851e00296812f0080419088891384197d413082403824244864c888000881303e052224e991f092720d28412528168528492d0b1692950993c4f20291f2285165a135b2142a152a909142492a31f43e4404d02848f961280492d841124c7c2c4d43e85092007f960844bc0f862810d890b0284a508114245025e924c3220ca1422840b2c3262a2150928d022)
private def box58 : Box := ((74,⟨[23, 31, 47, 3547, 16381, 131071, 1048573],[1, 1],618970431360771371248864083,90,1048574⟩),PP77Packing.unpack 199 0x95cb809430000ff487897b6085094b2a211f08a619101510b084b08048097c24b0c008fa36182412102b42447ca502a48a106c819b6cb06e1b006100484121009142f0c80b2860050c008f842a12a43e07c8912d8d30c000b002c8a52a40328508a10ca908265c6a424d243e87ca50b1598fc1405a0529490f964089d13085088012c90)
private def box59 : Box := ((75,⟨[23, 31, 47, 3547, 16381, 131071, 524287],[1, 1],309485510829331615364836977,89,524288⟩),PP77Packing.unpack 276 0x11bd13a222f65e492ca50400023e01200850a542b168b64ed8261244c9b09214a942c682580007f80ffa272c50b63e889246d8900bfc9f93f24e0502c0020d9248939240013802600089080593026921f4228420591f02942128116485953022961d3525b402911f23ec9c212b4a142c21284021280012705e502c00a0005940b006c9396c447d0f91f8c024d28048b0ca04122b30002529a60104494a0922c305042860129127484a14a408f978d2834143491169026ea49252)
private def box60 : Box := ((76,⟨[23, 47, 3547, 16381, 253951],[1, 1],36893754440306303121,66,253952⟩),PP77Packing.unpack 352 0x85ecbcb0842140c1060047d20566c8f804a522b0002f23e18120521483e59607c020805489408f92065910127c3e49d8021840a41023e504c21191f2ca052840b0000e2d00294a140813f2914a052a430044e087c93926d000c825248209421284288a8447c1796450023e5083e801084802451a2513058160414406e4bcb4c90088a054dd30c30044d012887ca18122700c221604522284a1008104018f9372c8f9141524fcb0081604900cb0824205023e47c209840200580251b002822f4900265028048b43e8bc9110a00094b408f8510f8608f9270000002811331612024e5284a049cb681520c0c584)
private def box61 : Box := ((76,⟨[23, 31, 47, 3547, 16381, 131071],[1, 1],590297891859480809871,70,131072⟩),PP77Packing.unpack 350 0x2cf11c323e47c3040a51013840a122202281f084200018421c181137294a80981015a2044c4dca08bcb0c3296010222c241224ec7cb02c12058640102ca452922706e362e00205204d3280410f9242052c300222848b68582122d20509216109a49025027ec47c0b0081231f2846840444801fe49cb0cb6826004128160148126b4811610842c49c22849da80500266e1424e01120a2610006b7452a536528312728607d250c81a5b6102c020503e5008114a0528647c0f94020c87c30048482844d84a447c8f91166d9006106d28018ac9c9b923f2814207c02044d22024949a4044528131f042)
private def box62 : Box := ((74,⟨[23, 3547, 8191, 18047, 131071, 253951, 524287],[1],162259814917152973966918771255929,108,524288⟩),PP77Packing.unpack 161 0x8f9647ca0d69058b2831647d32294a89a64056a4a450a14a146c93a2f47e48dcb46e09c607cb002913420d6848a94841294841132240d30d10205a61a20430a14848b0096996d062961692c30002810492d840fa221152447e129040224e44444487ca88f9110014b02)
private def box63 : Box := ((75,⟨[23, 3547, 8191, 18047, 131071, 253951],[1],309486626441534834865100167,89,253952⟩),PP77Packing.unpack 289 0x9fa69911645911650a22f46e58490a01004e18411301411fa4245084e5094a90b4080a5a014a50931f42c0080a0450a264409e30425e1609425044e47cb28428a87c8b0009121f491111f2cb43e09c3040000010c2129408a12860050942214a12cb00c14a50a4a047d210d0a109408f9270a4208bc008f832400f80230430964921d50250a20680592528f92f0c21d1333f084a85861504dc9130024e47c113a4a800404410490021022f287097922412400445a1600052852014a525400ff42)
private def box64 : Box := ((75,⟨[23, 31, 3547, 18047, 131071, 262111],[1],1208932282739649602533767,81,262112⟩),PP77Packing.unpack 262 0x33f25e00814a801f05e0049ca09a10004889b9048212822f6c809796450c890a3e8500b0104a0d8406e8fc2129261284245a534840a908620584ca5c5e87d081a1043ec581511f448755320816180403853d139376c020d043e18011f0c00a1046662028e1858ac87ca0d083143008b4088a52a421885009409391f25e4564c02849c02850c8a09280015b4b43002028106580321f0202444c88080802109012f2a48ad2811652914a924000)
private def box65 : Box := ((76,⟨[23, 31, 3547, 8191, 18047, 131071],[1],37779277969716913423527,76,131072⟩),PP77Packing.unpack 183 0x67e1a4205948b009c0f81511f44c8824528658031792914ad600ff01ff27e07c9384a04bc201294913864447c1a5284008f901421022a600d494190a9681645291370c8f8142922850a50a348f814a050940a546d32023e47d932202cb243e502940a50262b6b22914b4a64508811115892594a92b4025025e444522)
private def box66 : Box := ((77,⟨[23, 31, 3547, 8191, 18047],[1],288235215796910937,59,18048⟩),PP77Packing.unpack 352 0x55ead924030447e84bd30045e90811432023e98125205422682649d138127408160cc4012024a02f24e440580489b941011f009142c0500205e49d0f9106011040a524b5a009ca52c882852a4212094ac4009c3080412450c00803fc8f8270c880f8241525064c3220a048b4c0f9059030842d8801509382f64e09c3023e010b146047c2099102270848939600c7ca8b428314340c4c7c20581689c0000000fa6487d13902684004005c101f4c324e052869408b22824b60c182459659410120568211f2cb4cb0023e89c0b0c0008f8042c40450814421a496c892484a4146c8f86548420104927000093600894)
private def box67 : Box := ((77,⟨[23, 3547, 8191, 17483],[1],9007334393487603,54,17484⟩),PP77Packing.unpack 275 0x13f284117a4a019061c8bd88f80142723e450024e59600049c08201460281618001659408a02129042c4fc24186164406e5229488fa16929420c84be097c248288c47c8f9658600487c1b00029402928404250822482109221f0c285a1491391f00445e47c25b69b4080fa004106004bca50811f04a6100a043847c0b62a402908509a54cd215210a1647ca56840b02a161a021294254904a92cb2629365494309614a5294a50048650294108f81f2842100848883850)
private def box68 : Box := ((77,⟨[23, 31, 47, 3547, 16381],[1, 1],4503649868082801,53,16382⟩),PP77Packing.unpack 230 0xb792f08589781101121408f92700c90b2e01058003fc979031f4902060400fc8fa65a6108049ab108134a05292409f911f2c210c80116050643e92223e012222209024f8d3004ca944920401f91489793728211f24680100030014254950a5a32042100a11f62815802047c0f8164108432d2104620a060003fe87cb082421484a81624e000102d3586502836424d932f0680006120263e4450)
private def box69 : Box := ((78,⟨[23, 31, 47, 3547, 6143],[1],562967688981801,50,6144⟩),PP77Packing.unpack 424 0x26784e4fd0f84b008002491f9480b284889792708148b42d3622284000b480011f008161290011100420418224b602c8f868100940a41a25e946a4213942504860b05009400f864100948ac09e1796a049da84850841308094201a62052a061904205911132f05e44dd32024e18402743e00047c00000b2c001a0528134a1081104011f86d452a04b428027205e47d0b0c001245222952401000d180f92725e5625e49d08018a85b659400a50a4a12066c832080116212695312810400939488a4051942d4286b5020a04a1094a10802f2865814b202842c0bc212942164c8fa14ad91f002826d0834a104c90a9968492c303e412a1134a12a11f684ad42c8f94a528150800f80400900a92a1049939214b4959256202)
private def box70 : Box := ((76,⟨[23, 47, 887, 24571, 126943],[1],2305872454733071761,62,126944⟩),PP77Packing.unpack 345 0x6e53c3008468d2814744e87c8f9610681011f2000645f12a12722ca40410291430489cb2624e045040004e852850292a48f81692c2102481521282401792f484258860089c28522d287d8002500cb43e148000040a5084a122942c0594a9a61b304921243e5a521022d344940b1da86001294a052c008939270ca1895210094a07c0a049927823e49c10f8403000834b20801600047d0f80100141a906d081252e0a047d88f901011f4c8fa0102600049ca54a43244911f28311248349650690048b4a124a407c3202801652a124802d4865000d324e010c0a1942032814a1208482126224)
private def box71 : Box := ((77,⟨[23, 47, 887, 3967, 24571],[1],72059081855053809,57,24572⟩),PP77Packing.unpack 387 0x26e11c91bc37496585a0122848b022685b00004850097a27804849a85091001480b009684c09c0f8000124a098748809783f65e01904ad0824a09281634064d0a0582024009fa4747e58214a0122848a1242940a58024e48545a45e852296a11381100035897a2f40811f20c0008f84832204912f263e597308142084449c8880018a50824e47d32c201428780b406812722a27024e0058420004012840a085a1428d940be48201f4c2c047c00a501443e492914003fc1794b2d30a165491f26602948a5290647d1386148402529409386a59692b242454e250091165284a50915b850e16180a24b2d0021094b0c083022950a528625a14a21294888b2002)
private def box72 : Box := ((73,⟨[3967, 16381, 34591, 131071, 524287, 908287],[1, 1],324519024145522239940798672614459,109,908288⟩),PP77Packing.unpack 265 0x8fa1f63e0dc0a4180064414205e191f2840001b4871080488f91f64e07ca10002222c205029408f9048a0502ca5a114a0122ec0f8644122643e49c309432a12065512096408be880f848a47d13a27023e012d00042f4c24e102814a05822222d138412182475c4459126c9e9979614024e489d1425022284834243e49c02007c2218021688a1223e4509151ad48492450869914b2814088f914a10a43002292649ca529327004c24526ca50ab40a12c0114a54)
private def box73 : Box := ((72,⟨[3967, 16381, 56767, 94207, 131071, 524287, 770047],[1, 1],42535377975658926136240143076599569061,126,770048⟩),PP77Packing.unpack 257 0x4bc9b9378a482847c08fa1f0811f43e07d020400122815088a0588626f1e4c28849c93942449c8f96804044058001610ca84a10c43f90942212294a08841294252a4a047c800193927291f6951252642023e89c930c88a92d3284032a408a9093690491510f942d4a10160087c93904b0242851f244e500c8a120d0a45a82632c8b054c3666b6010ca4b00960542c34a4081323e500a1488b23e47d932ca0502d5298010647ca502002c148a52)
private def box74 : Box := ((74,⟨[47, 3967, 16381, 56767, 94207, 131071],[1, 1],4951785591325378036860822603,93,131072⟩),PP77Packing.unpack 423 0x27e87d8289c922f44e50a509395802452084b0824811f03e49942104940088ad2425e89e97e11270904a52a310011f2c290984e1424850982cc18425494241286b08d127a28408f927022209041212940a50a622f27e5a6594210a2a4a44449cb4ea1648480a1294b05941808f94132c00b000952908911f24e07d2085081521492698016a4490811650a40803fd1793f2086d2911f23e4410850a90d252f425e123e19420490824201220047e502220000025e9d24897a240a142d10117941299014b9459100140a902816594281481425a60904940a50c7649e385842487c8888a049243e87d2447d9392f068140b00965884198939418b291434440504b40b2940a104b4a142a4b2c4a4504c8a924da584831806548184)
private def box75 : Box := ((75,⟨[23, 47, 16381, 56767, 126943],[1, 1],295152480936706669533,69,126944⟩),PP77Packing.unpack 344 0x13747e47e207cb2da5009142092c388887d1396d285520445a0a14a12e65801710b4b1497964547c91a943e009223e1a4a1a9b148b442960a5204e16223e52ca52848b0c104a5283421a524d69424089c008f9612923e9a1f8c2180860b080402084c808bdb84bca07d80f8372da0d00ca041940a2162b48a00fcb042c3000c0097804281a61800201f43e180102114032810610850024441284a50284b2c050bc2c8a1c10081332725ed84b482492984a1942c4502c25940a0522ca52d2d09340b42d3200429040b8939513494ac452425e0d15049ca1e284a5091612291249a452)
private def box76 : Box := ((76,⟨[887, 3967, 16381, 34591],[1, 1],4611741762732645267,63,34592⟩),PP77Packing.unpack 376 0x8c8f961285808fa68dda596005044c8b429480310c898250848b23e49da968488fa11f23e4100811f08340002001224e149658040a1084a001a6592269804030a124a5024c24908413836502c00ad02814028847c93a2748144a58841650a050b02c9394b00801214212463f89d1b960909169502942c87c8f96a85a634b2c312929424885a2042f23e0014c8fa02420992743e582418f811f06002c960a5262a4250dcad2c03228d1b8021f04025e1120222224e1049d20004419654826a5623e562d20d092607db222970a2564806c14a61800600904222e288f8708524e996904915245c4cbcc48a925228007fa4b43e5948252811f4815a0c1058)
private def box77 : Box := ((76,⟨[23, 47, 3967, 16381, 56767],[1, 1],9223587687985279677,64,56768⟩),PP77Packing.unpack 278 0x4bd1b83f6a02f23e44005801012f2a040b00c0080979270f0b12cb444096584142d05940093c1f4860b405b1f0950b42836410d29040cb00852122942194a1c22814a049d93932f428631684290b2202804258013492991645042ca0012200ff25e194a8500d2056811f2c0a1225e99680049ca0100c93a04250c010a001023e16a2687d0880a0588140901f2260d0a012800ffa2f25e929680120a0503090227285254285292c252d152503e45422c2582a1348b2249168452)
private def box78 : Box := ((76,⟨[23, 3967, 8191, 18047, 56767],[1],590312938514448790149,70,56768⟩),PP77Packing.unpack 325 0x49d1383704e4dcb22952122c8254c0fa00342052a3e52a32f223e0012a4a09a22647c090a099430189252860a594a4c5914a890965449c17801f2800409396091000c00003022db2b14250a78032223e5294130a302412f0ca168112705e50961f0b0428196847c80091785a049c0f92221f4482580b002852447d8fa48093e211112490830932647cb6296b0096120924ba094b85914a4059111f2962584800f94a92940ac80850289641624e4bc0f86542a524d6cb2a158a544284a0fa1f0c29323e56924b019501644c5481685222c114a447ca528488a522)
private def box79 : Box := ((76,⟨[887, 8191, 23801, 34591],[1],4611829526452974237,63,34592⟩),PP77Packing.unpack 205 0x3e4dc978421801374cb85c69228042126004ca000d801f02c98825023e0500fd20c9c939411250225e504a489392744e528142054a420529100152100852122940b2814a04196812a4a14228061294a52084250d1430c21b014a412a508fb4b0cb4095290ca448929619600245496012d02958c98888139424854821114b40ca5b5092522)
private def box80 : Box := ((77,⟨[23, 47, 887, 3967, 16381],[1, 1],144121096398311397,58,16382⟩),PP77Packing.unpack 332 0x51d0fb424981f202028007f93725ec58520049c8f848b202ca401a178340629012f294a5294132cb2814025aa8227c3e5968909062447c93a140b0a060a528510a047c93c2689285080a502826d2a40b03e84949c610a42447c8f84a48447c8880305294a12940a840bd205a610900598f81f4ca929400b23e000506696325084a1684824092a659124210c88888fc272965094a454861802040b08148a594809381f24e45931f4ca096a16102a115250911148b0860a852ca52c13161c0a00ff965b649da54c908f94b6a058b494a5294a9481f0002e112248a4529152524)
private def box81 : Box := ((77,⟨[23, 47, 887, 8191, 23801],[1],144123839093858667,58,23802⟩),PP77Packing.unpack 306 0x9f91f03e41804125a011f24e409c21c30421094a548413e0280601aa4c34c12c5a61002804a500868a5486003fc8fb1f23ec7c012019421040a16996012850b0096012494a5a0cb492640c5969927240c0254b42010c3607d322c0a12a48a50952d0c89032943085090510b2c8f86586d0c0082529211488a447c0f92706e07c8fa35a54a142c5a647cb0842c12a48a1084b810a165858a05284a10c00ac5092127684a5094a18064a94a1649ca5294134a114801b22c200448548580a047d01204592f4802224924a812)
private def box82 : Box := ((78,⟨[23, 47, 887, 3967, 6143],[1],18015503635814397,55,6144⟩),PP77Packing.unpack 226 0x93c0f94ab29650914a18284027c814b4c0200f86d9502d2284360942012cb00a4a18014208c01fe07c30cb0029408a50965948a05085088fb4a07c25800403081f0009052502c30a0403094a528148249a650491f44284a92291274ca007ca1294a0810b4a447ea523e47c00209ac2194204902942d9017490968a18521494a1229428194a569618425020a1524a807cb2a490a902)
private def box83 : Box := ((72,⟨[887, 6143, 8647, 16381, 131071, 253951, 1048573],[1],20769191630348401644283682821891941,115,1048574⟩),PP77Packing.unpack 269 0x4dd25a321f294342c8a10c11f22842045284a90e52f65e8fc99b813702840a18202940af8260050c00a1842100c364522043e502c000920105000c24550b4221374815a5423e1a2064418016d0a2424004c447c92503e18004212c0a5004a5219212f6950b296909412128248b081f0002d2106851289cb4c30008252102b40f960050815690494205c4819b2a4245281f2cb45a294a529608499692c02452b42852a4ad03e59114a051850a5022)
private def box84 : Box := ((74,⟨[887, 6143, 8647, 16381, 131071, 253951],[1],19807101298954294688384769417,95,253952⟩),PP77Packing.unpack 407 0xdc8f81f0b150a5c0d302494025084a104c93964487c3042003e50900024a0cfd97b6c9d0343e00004584092c92cb00a111f444e47c8f84229ac51a826981f0081124912449c90fa2f04e140a50212b12f004e4044000c194008b0814532c9892948343007f93f20a525296184bdb4821f4224cb2c2444087cb20911f2a705d4240c18321fa811f22d8f84b000ca0942a02610a528509979270482c82b1902270d0a9424e47cb6046e59048a124a4a5043e128040b3ab110140a1587fa892b4b10b14b62812131f2979047c8f9070142848b23e49a4a560e4294bc412081659530c8a05b64a1409650a24326286a90494299240b2c32cb00285902450a14a5469710e142981f20904a12494a50814a454)
private def box85 : Box := ((73,⟨[887, 6143, 8191, 17293, 131071, 507901],[1],39614252131172584475858892003,96,507902⟩),PP77Packing.unpack 296 0x47d139278a24a5829249939372d250295284bc88f81f0c80a0450b0509384a5094b0ac16c4991f2a42542208b48b0da481094a12284b00422044e49c88fd1f40ea82c50c0021b4a50694a0586582420c10952184a10b014290000a3f087c00008979472f287c0329104820507da916891376a40b02850b0285207c2d2042c0a14b61848028582000045e4fc2564ca4c8bc008fa4b4816922936d2c0a50029140a128488800a047d8fa210011f000024e50a40b452814088b23e991f02008c000832a610258)
private def box86 : Box := ((73,⟨[887, 6143, 17293, 131071, 253951, 262111],[1],633826863872927177602180056513,100,262112⟩),PP77Packing.unpack 293 0x1372c2909142590409790712224ed4816050a430811600009b84888f927042c0a890a94210c7ea10943284a08591f226961803424948269494125282423f2c8a5094a885b261971652950a5463e49ca2447c0a9204c02b2841329240b2d8f84b0023e49a42c32202942516a69a6d091035097d650851b4c012487c8f9159a5b60104849304816da91430c7e30cb00283707d8f8403020c89908fb112687cb2c300c22d2c4923e52004940b6b50a54a40a84120c1756b1619600505b1f423e126622)
private def box87 : Box := ((75,⟨[31, 887, 6143, 8191, 17293, 131071],[1],2417876350049222424747393,82,131072⟩),PP77Packing.unpack 359 0x12f0c8f96d8823e194065801414ac586945294210b12f00ff23e5840b892408f942d243e585299048a12d32c00b000c25004ca506916191694840b054cb042a412991482c03fe47cb2c8fd5ac94c60a1495250294b1869647e834c00a1a5291f22c88a50891f64f0dd1f848a504463e195348a191529295001097849999888993942548111f2222204c8f911400a050cad9152484c7cb03e9a41711f40cb486001294a18034a582942447d93b1f22e0acc9ca12965a488f91024209490011f2a6540901f29425940a18026194300449410b147c9f900327644064445e44550204d9b932269022c0008a8559692680b16522)
private def box88 : Box := ((72,⟨[8191, 8647, 24571, 56767, 131071, 253951, 524287],[1],1329233162395539126072605925898919913,121,524288⟩),PP77Packing.unpack 343 0x9392723ed96492835ac9948ad0a5290914a144ca56f0b6840258654209142d0922726e87c93a430a6584a100e009264bd0f81f0020c002087c0f911061c00831f03e49082430003e594a4994a052094a441848912948401a4804bcac52912f4812f02c00a485029428960022921f43e92824a047c8f9408f95210000495020120916cc492ca581062449d138650084936243e4bd343e4fc2c005940276280026592024188a090281421801692904234402cb2202c2948b262d2a492c8f85212dad09406052814252815292942d0c00ad2c281960051cca5823e87d08fa1f09214088b222a)
private def box89 : Box := ((73,⟨[8191, 8647, 24571, 56767, 131071, 253951],[1],2535315890715465243411730456599,102,253952⟩),PP77Packing.unpack 307 0x13766e4bc25a4a40444049ca447c8f940982c902d8a004dd1b84890800a489d0f942048144c0008fb160004c47d0fb27484808f9276c02087c030937281114a102b4205804082090005a120140a923e47d2107d8001b1408161285a9081425281428c7c902984a148685a284a10922707e47d979041f60943498011250adb4b00ad0a50ab1491b92f2220208237025e05028152548612489d030940004bc297a600d264224e50811100224b0023e1064e49c08890fa000015a05807d2942a165282438d138301014025a0a007f961242)
private def box90 : Box := ((76,⟨[31, 887, 8191, 8647, 24571],[1],36894778599622165329,66,24572⟩),PP77Packing.unpack 330 0x12f26e49c2504023e47d8013202c0032c8a050912f0c8f84a14d2106816520b58a129412592709402d6c02012c802456e007fa272c0a047c9ba37294a1224e91c889a107ca102952102b6a1802148097824a812948a16223f92496c0c450b488f85025a10488a12e20102c0fc4210a12815ac8bcb008411bc429804024c7d3060023e100a1488880a5480240322023e47d247c2812c802452d28122c8a444500c1692229608f8274c3283060b2db6ca85020816520296520a40a149207c28991f43e47cbc940b00906c50815323e47c08800b00e4290171424948a8544)
private def box91 : Box := ((76,⟨[31, 47, 887, 8191, 8831, 24571],[],590317879851330984733,70,24572⟩),PP77Packing.unpack 402 0x9782725e502960099058939534120a4a9814a100a14a1444e07c0a01b112703e418143a407d00a500c0a500902743e949489302c3048051322ca058616a0c152194205490c2d822c8fa272462814830d96410c08b0d252943281414a0847d9392270442c825003e452469420991f24ec9d18a0809cb62b4b6814a490969268c43ed2969262c25284165834a1814a94848a126a4b0834ad094205a1f23e584b02904a542c2d2948f96164a165060904a5494207c001258016596100a40a102a4a052a4a8d495285a659647cb081f095a102269530c8820529645b64140a5a12286a92c00a50948a94c5a452a4a9a295832a6d9690840a05940a104c629812a43052b4a549524122)
private def box92 : Box := ((77,⟨[31, 47, 887, 6143, 8191, 8831],[],147585476208812268089,68,8832⟩),PP77Packing.unpack 396 0x93b1f0ca0568948f81604529424191f23e49cb292644193510f92723e5869020924a47d0a52096852469692922718959212294241948b054c1302294289864850a4a10823e49d34b1f2c0a487c8b209420528492585b05091649d3281410f965629164502a4ac47c8fa55a9a47c0fa40a04d68514a5ca294a1a23e5a50a140d344cb4481429084082c87cb5965a42450c022447d12412960b0c8a5696a102d7a452a6258014a50a165853295b2840f81511f00048658cb4821523284a2050a4a902a4a52c88a52f142c898647c342c01f4228402150ca908060a196591f203e94c0f80351a54096290528152492d32429424401fe92d2186191f4284a052e40b492cb00d20a5a24)
private def box93 : Box := ((77,⟨[23, 31, 47, 887, 6143, 16381],[1],2306143412353553001,62,16382⟩),PP77Packing.unpack 292 0x19fa1f24e5003e054cb04c12050091694d15323e184250914a45941252a713494254d304a10d3048410f8460090804b8ac87e1bb6923e524c2594b0029164563e4528158ba916052c365804825029658e86196904814b4584a014812788c0f821f089140250b24a4981f2968d96148488b2914a5081436cb002c382c5294b43e444596102a14a50815a9085a5802169915a1906165495a452a42904447d0f96852d8fd51244520d1658274442801489244dd2194ac454848a9291211f422242)
private def box94 : Box := ((79,⟨[23, 31, 47, 3547],[1, 1],274931314821,39,3548⟩),PP77Packing.unpack 402 0x8fcb281f64ed915204bd34c0002887ca01042023e47ca12c3000c000a0d2c34d482948a4450b007fa5f01ff02ff03ff23e9023e49c8f84a047da581f2006d0692814a84087c1394ab42cb4c001002b23e87c30c322940a25082c8a0991f24e50228a2496052944b23e0980010616003e5c6a07c8240852b124ba42a4a48c47d32ca2311f24e89cb20e32086322528685023e07c0fa4830108488f9425049601940250094a0454950245494ac142829588f95119a5223e9a6c7db03e5028340b12d304495a128409b4850a59480a92a24ac124c92562622291f2c328480a509600903e182ca90222a6194a528040291284a0fa430c0030080790c29220916581f23e5a64401c0cb23ed02422815210804a04452)
private def box95 : Box := ((79,⟨[23, 47, 887, 3967],[1, 1],8798064611337,44,3968⟩),PP77Packing.unpack 384 0x197807fa2725e5c4a07c205a141209096005861002d2050c0813c2f28502087c2100960142c88888f92f025e88dd21a490897804204bcb0063e05002b5a208a047ca9c421f422022d0825200b04a10a11f2a02023488fa13006591f43e52c02c47c3428492010905240a4520914a12c098a5294a44dc07fc9b91f00c000fb48ac1084113860449d3209428d6c12498701a04029847c8f811f296528151b290685049482c996544d8b0a050252c052258692694824591f24e007c8a4059647da47d0b094285202840a12826923f05094328101058ac89694a49a243295900bfc32964841203ff2942445284832c13a41140a1242ca9a6050b402454b4212cb0d24948240a90)
private def box96 : Box := ((79,⟨[23, 887, 5827],[1, 1],274961638251,39,5828⟩),PP77Packing.unpack 372 0x1649c9bb4723e5a60052c20502ca1608502509f802652284a502c008f9270c040802081a1014244508012f27e4591f2858bc509013f491f0a04bc892942480596504b121f428201425043e1843002b492104410c360814a049c93a3f44c2844bca14cb291482440520223e14931001411a4c9cb028352d07c9382640004502ca002b22005e586450b1754c98ad2c02cd08692a860907c8f91f23ec1871a98a047c34a4d212029012744e9294652841360814b0989004008f91488a9248150893081432d0a01849016c7c97b1f0848302804bc804a01480425040d2405865a4b002c32c3600ca810a152496cb002c0082852964928)
private def box97 : Box := ((79,⟨[23, 31, 47, 887, 6143],[1],140781601389021,48,6144⟩),PP77Packing.unpack 359 0x49ca3a2724e1ca40b0a41a489c03fcb1964d9224b091f23e894408644c1223e994250642a4d825008f12da812b12725e007ca4c018072594c11281003e1a50a5a521821421180001f05e1223e040000d8040030ca058150817a61a42122c00a540842047c3000eb0d8a09002c04a807fca85a1f2ea12d82c120ca962904a445202ff89659607c205b152814a40ad0cada60090ca0d0294ac85423e5850a1444e19658111f020694241a6522c0a5242db294034914ac5484b0522c24194a8407fe59274c97a1f2281265022c98b2840245296c7e32c00ad196102805225629521029425009524251294a809fe1844294a1400)
private def box98 : Box := ((79,⟨[31, 47, 887, 2207],[1],2199074197323,42,2208⟩),PP77Packing.unpack 259 0x29e186045858a04fc30831376c08285804830b348a8a007ca0404dd9391f020a1424c7ca0447c0f800000605196c5081605002a6850c8132a020411139490fa40b082204a447ca85420cb04c32850a900c20548311f43e5409408f9502c4142d12720c0f9690ca542940b42840b23e5086005c04a458690280a430948821096024591f03e99276029165000a01f2ca8124d17b021f22951028120290071c4838c8800a4144d0a5840802410)
private def box99 : Box := ((77,⟨[37, 991, 2161, 8191, 131071],[1, 1, 1],590296994112817714473,70,131072⟩),PP77Packing.unpack 302 0x62f83e5292703e142d00110b179696293649c0f83403087c250a16050029420108142292c241043f191f294a1229061224e2584302804302825a1244ec7ca489c24544424646916a85952852a16054cb0801f2825138402007c0110a4847d093a4725e4dc31390001412904a40b84801447f1282d0a418525b00083490fa4a58012729502848449c2c122c88013d425094025242801f09112327450942054a0418893a6d294365965813050305a49381f023e4900043e887c8f9688001800001f0081051a59158a997c562)
private def box100 : Box := ((75,⟨[37, 991, 2207, 8191, 131071, 144383, 524287],[1],5070616662295622365767871425519,103,524288⟩),PP77Packing.unpack 341 0x47e51c2184a00c7c0245a64d42a42c47c00917850296951088a52b4250812743e122944a580b5b40804345800705022c8f9652914252840b1861248943191400b2043e47d247c8b49014a052ca5e842c80b50d830d1065842012d00a12d00b03e195302840b12a520184a120d20792224e8bc8f960543e90c00b6c8241848111093812f869265f741a2a43006b210011f0a4e07c8fa4b284050b009116509442052295101b24f4529100112724e87c308551204bcb00a46ca102640b15258950b2a6100ca00594b08148ac44991f2c08fd14a50294a14222924a4d49521294a10)
private def box101 : Box := ((75,⟨[37, 991, 8191, 131071, 414913],[1, 1],37779098676281279710803,76,414914⟩),PP77Packing.unpack 228 0x10fa2f83e594706e92028d8a00012082211140a5b10651e939418a087c100b6833420908242105642426e1644e546e49c00b204043e922200022243e1812743e986018d024a1100360c7ca9208512122c2529211647c280582c2c10942089d1385307c97806143e120068851210a229249324cb6a0fa6285964502c24a59645824db2d19259249b094a1692ca500859aa12a40b0944a56)
private def box102 : Box := ((73,⟨[37, 991, 2207, 131071, 524221, 524287, 770047],[1, 1],5192310966933132368471513334401703,113,770048⟩),PP77Packing.unpack 122 0x64e4fc250494897b032fea4900080213a27294250b104a508150a1c848a502ca564912723e089d888808a1a40d23e5494140b6c8f814254860005b61202eb16da647c8a50294b02a43006825a14494a50)
private def box103 : Box := ((75,⟨[37, 47, 991, 2207, 131071, 524221],[1, 1],604466490140362447385769,80,524222⟩),PP77Packing.unpack 334 0x32f48e9a1f0d214824a5044e8bd0b46848b080409781f0c0024590c012102ca52426265e522c42801640291525d652496548600044dd17b01f228122f63e52d15205a2c900b48698690c82090c0a05495b002a5a080596142913493094249b51132cb269141290a52052d214b621084e4b00200ff45e4bca5023e191424d872b22223e99272901532c30c0008ac4d44851292ca4122cb023e58831488a452814b0da052423e47c0a0508265a1f04c216c0f9003424404549294a924ca908952585129a6d0927d080402492b0654a53045494a529511f28301620d2)
private def box104 : Box := ((76,⟨[37, 47, 991, 2207, 131071, 262111],[1, 1],302233821608025129566979,79,262112⟩),PP77Packing.unpack 346 0x51c93a2f25e991f8ce9dcb628816005028131272b21f090402c004bca893b3021111f2002202825fe2c010fa11599b840250095340b69022722a28169442d2484512941289a925210448484449c0f9270c00000008fa40300003e87d2492084800a04c07d08a40122c8a0b281424490bcb0284a5223e05084247db222c918a542a44a45b65904a16b4b000842980412549014607c9382f04d920045625e87c888a4009a111f23e902a61803420528b42c52824a14804a5822cb2c0a12924a12815259649c00000803fd9794a449d3294a149314a5286082a47d0b052a1272d1809888b6244)
private def box105 : Box := ((76,⟨[37, 47, 2207, 8191, 131071, 190271],[1],604466772494584017164673,80,190272⟩),PP77Packing.unpack 232 0x88e994a1208520585a32ca0408fcb2293681624e596196025629619003148f958247d2050816586001068096908141219b061002942908103532b4254a01647db0024e49c8a502223ec7c81784b008042084c4889206625e47e31b4a3092c368480a12a42158d0f91f23e525e90d8a089284888a45042448252059607c2d4a42412d0431452942854c5a591f69272a24300240260a24a8526)
private def box106 : Box := ((76,⟨[37, 991, 8191, 131071, 207457],[1, 1],18889594864671112847667,75,207458⟩),PP77Packing.unpack 220 0x72745e9865a647c0020c7c29008312221f4a48a502912f8d0a45b687c30810684545296590140b04e0dca010090402c4148500a00da4a1084124df2890812f0d0b2840934c2050831f096005082152502c24a52840b2692140ad54c21f22c11803fc939654a42a595205423e529410f92704e049c290c0097b4a1023ec1649645020026628250b0d0a0505b14098a529153052)
private def box107 : Box := ((77,⟨[37, 47, 991, 2207, 8191, 131071],[1, 1],9444842958866029416099,74,131072⟩),PP77Packing.unpack 376 0x91c9fa1f43ed806524cb0c240104422c3087d32c2052841a854a014b2200ff26e5b612c05a09494a9223e47c314c3d108425009429ac10b2534910687c0b42914a8528408f92723e5281609009127a3e40058021413a3e524e4444008128165b6500c0031052b420588807fd23c2f4c80a010849304a14a0183e0595b12c002109270801f208500b240816120a01f63ed8161a148252a531023e05804a85a2c8fb6dc036001b413001472c25284a5040cad2c29085a181050ad2c2520858fb40300a402049cbaca10860058050a50e3052d294929294a4d2c8fa64122c82c5287825094a502d8ac005242281017f81ffa7593015a5244e899488a892)
private def box108 : Box := ((78,⟨[47, 991, 2207, 14207],[1],1125979812244083,51,14208⟩),PP77Packing.unpack 249 0x8f84a10d2580401f23e0dc1ba47691601623e05428142cd23e87c3004c210948250591489324b4a54840b0d3682a4a1602c302e0a4852804b00a1659040a1084a0400fc009f8408b03e447c0219040a5000603e00502208104003681048888fa4a184b281408a852223e47c9796191f0b4a102ca4054856524c0210804a92842c928274c8a522c8a10c0a047c0b00940a14294a050b4329243e42d08f90211026440502)
private def box109 : Box := ((75,⟨[23, 47, 6143, 7927, 8191, 28411],[1],9444802733725783370511,74,28412⟩),PP77Packing.unpack 303 0x2de40c7cada4a12081701f091420457d0824cdca00181041112791f0c10111fa4225e47c32c329144a89295832828521026e08503e9094830180020200923140093826050220c209391270681011224811f8013f28014a1225e44041003e0040047c3004a50b2248612d24835342c81323f8580243228453744e5960090a26c7c938040b2202914205423e47ca05042228465960090914ad024e5b4a0528264bc1b94913a600000506c00019a902282488fa27442840088a09294b89a69a11140b2c001288522)
private def box110 : Box := ((76,⟨[23, 47, 6143, 7103, 7927, 8191],[1],2361283792110599390403,72,8192⟩),PP77Packing.unpack 415 0x29ecfc98b002c80097835a12b645863e84000047c0304824b0084803fc93a1f23e40049cb49402849d1392400a41095a0920690112728645044e124e1448841652c89178508f86c8d204ca050861420c12901094088f952d0941b23e5294a542a114112421063e5940b4b410b4ca52294925a0cb281640c4bc8f811f03e4405442da540a02724e000106c303e0008d81f2020ca0c12848b8c7c97821f44e47c88fa0150920c900940a52e11f0940ad891049a1223e49c0f800532914a18a500f96d42804b4865222d04a1294254841254c23e07c0a050865000e98252d14285a532ca85a104a05965a492580a2430d2da96c0f802740294a420c5a649cb6c32cb22904a52485a456c02d22b111f42b60506282b5532a6)
private def box111 : Box := ((75,⟨[991, 7103, 8191, 8647, 24571],[1],9444849979327861009161,74,24572⟩),PP77Packing.unpack 252 0x3725e8dd20d240e3e89c9784808010212283e50042492724e18400081000329101f29140a10a402c1245e92cb202c019791f0d0a1223e180e0a149603510e0a1495290812f2cb200b42274c88fd212619011f2c0a440929065a1688b4924a983e50806041062e32a6816580141b43ec9d13a5042529112702200063e89eb2d19b03f10914a08805246c801a58054b62a40a1294a0985256b071030c24d281116991f26a0026050a)
private def box112 : Box := ((71,⟨[23, 47, 991, 16381, 24571, 56821, 131071, 524287],[1],1298080253736767534734871879693847,111,524288⟩),PP77Packing.unpack 228 0x33f24e186103e4005294129081f2291490fa48fa00588f9272c02184a012814a90494a5229340ac922a50b447c32c32da4849c1b224820652d30a00231696c1a09291f2940a522a24b2c48a859645422da52a5b64a52948402529508f92749687da89852014c00ad6294a0c7e0f9647d0fa6085094250284a12811f6b4505a12294b8c7ca980059a4452e31400b4847ca9a4a52942449202)
private def box113 : Box := ((72,⟨[23, 47, 991, 16381, 24571, 56821, 131071],[1],2475896319643186908572731881,92,131072⟩),PP77Packing.unpack 295 0x2ce5911f8d21249508b286c4010a1654aa69281409b85ad0d13f46e52ca544911f20a1f44e07d00108800a50625e47c8b22b6586942294205291412099248b49421112f0c0a5284b852c00939609281605284a50916145a2225e186488982723e00019272970880832002a152d22da1911509256812f84a41323e10a402c0008013964504cb6c418a14200ca40d204e9394b2044965c141a504cb23e47c385a1f2c12d4a1641224ed8521009508921019316904c2914b01085803fd3208131142010)
private def box114 : Box := ((76,⟨[23, 47, 991, 6143, 7103, 16381],[1],590359378405853779809,70,16382⟩),PP77Packing.unpack 374 0x1374d979170849ca5608502a5891f62d294841ad6865022b1654c402528221f694b2023f52952100cb2ca8a5040b122749509bd2f024e84047c88030824e0122208418f92f20042814124d3d279134f46e542cb00494213940b029160500ca908201720b2446e49248240b44025e049c8f827296181049a181021100680b4504914a10bc9f82260939650492042102911111423420295a52a3e4450003e01069658c82401a401a49b647ca520b408093a2000ff09165b6126494201294a523e498c02454422a068c447c9b8696c8f94a54814285094b2814a2da28222481012f2400202848b81294a1224e594a8142948a194a845640)
private def box115 : Box := ((76,⟨[47, 991, 6143, 7103, 8191, 8831],[],37781028503967443662001,76,8832⟩),PP77Packing.unpack 250 0x11f23e47d178100122724e191161002d012019421042cbc8425052814a504ca144852047c9791f09011270ca54942c44d0e2529223e1694021094a5080490250b41f24e5914ad4861008274584a12a52d091425b432009521049652294a506494a50834a92c2d45a55160bc32c24502d302e1248a0d02942d22865ac8f9656084a528265804ad48250a9292416528614ca528961861291f0284212c14a4012a4209222)
private def box116 : Box := ((77,⟨[23, 47, 991, 6143, 7103, 8191],[1],295197708840873469899,69,8192⟩),PP77Packing.unpack 365 0x9f91f00ff25e92d2548bcb0ca850840b2c8f952a52814a9906505491625804a012b4b6c32092902f0ca52840b4ca40528410fb3723e4994ac496b21f2d18a890911f0a488a1463e87d13b4a987c220902d1174a5e4d0f811f428168522ca0cc595908f969281412da1f4f0a00058014908a0f94a52c28a56c48a5294000245911508a45a4b2c32c8a500a4ada086d6c41250ea50840a504401ff02ffa940f91f43e594b00c52d2c2949c1400f81f000c14340a215a52d608fb607d0f94120452f322943294a129641022960a54a4b2d304c32810489a140d29952580058a50a24a99618610c52950a129610a542a116142c908b20)
private def box117 : Box := ((73,⟨[37, 6143, 7927, 8191, 17293, 131071, 524287],[1, 1],40564833701438638239711222950991,106,524288⟩),PP77Packing.unpack 327 0x113b372095917a3f0878a1c2c8f96012914825a4148b2c0808f91f493332170d048fe92102a1509891b8950893c1f00020043e5b2723e90285422124840a18f952104c8f91f00810482050915212a29425246e41859352d2444beb08d3d10824a14c9ca792702ca0049c00808b08140b081428f916108141250c88a500ca4591f000223e51d93a270a80021f04c0010900f92700000229480132291140f811404a50423e56c13940205424840a568402487d13a61a1402047c24100941892852b268504a531423e928248a9b58b05094a0562ca1296a10494b222)
private def box118 : Box := ((74,⟨[37, 6143, 7927, 8191, 17293, 131071],[1, 1],77371427674992205108482993,87,131072⟩),PP77Packing.unpack 318 0x12700ff24e87c99393740951247c9b8004a812c02904d0809391f2a5b45d14a58052052a4b2c80a489eb05e44180001652c1645284e1082588f952052c0a12816452222294b29525262c08b4a4a052c11f2ca50c14b28411f2d25022948f8107121294210429110011f29604943e50d04213202969b5148939372c302023e1940b20848010a50d120440004c7c97a1f45e14a402449ca41223e4400448d226e49c0f80402138060410940800a122c00a50b34b6940a12a4982c47d0f94a4d49100141324e5a1f294100008f8411121dec8125a27042008)
private def box119 : Box := ((75,⟨[37, 47, 6143, 7927, 8191, 35323],[1],18890255883201464071437,75,35324⟩),PP77Packing.unpack 251 0x8f9649c93915322c169915834948ac5869124c30b48b6cb00811f00f89302859607c3020d19a5284025284a12284a52936b03e47c32a48b240ca9492729402528148212162a48ac1a50f84939127894a128cac52848a11084205d64500280654c88a49ca049d0f961a2101f2c2090914b00b112272a2647c20d04203e5841212296016c2863e5941250695a0522d0f9605284a144942502811482852a4252814ac9a4b05462)
private def box120 : Box := ((71,⟨[23, 47, 7927, 14207, 16381, 131071, 524287, 786271],[1],83076784931930043282260960431923753,117,786272⟩),PP77Packing.unpack 199 0x12f84e87c3224c34209214091780321f48708090fa4214c9a449445e504d17f425821424c92c3291f20b265800425c2c2c14822a14a9792f223e09c272e20594102412906528112488a5094a1229025256024c1197b488fd2744e52942900268427009425029488a281a645801148a90294290ca04db1f25e05a2400a8405225e0520028)
private def box121 : Box := ((72,⟨[23, 47, 7927, 14207, 16381, 24571, 131071, 524287],[1],2596152830973612270436572198100653,112,524288⟩),PP77Packing.unpack 390 0x227c2f247e40124e5804a1801521094b209014b502a64450b22f48511390268404448cfcb08149205023e5b424499276c82445081490b428240b1023e92a568f80011f00023e902942aa5284a1000ff23e99011f28171a5284b209408fb4925b26850c66e88dc8fa47024e8fd0093a4000988010a1020c2c09093618d0b2480408f86405868409452420a8413148fb4b0623e47c0ad4864cbc952144495109b94212a2530c9028597412942164a428844404dd13a1f8942568165901402487c281869048027023e8850094a148114292db209171b48210649024e87d08a1381111151f26e11186523e054a518020449a226c881252952047d38c11b04224a5258592162)
private def box122 : Box := ((76,⟨[23, 47, 6143, 7927, 8191, 14207],[1],4722900018937812971907,73,14208⟩),PP77Packing.unpack 410 0x8dca394f63e09a0160093c0f9142562284803fc13942180142059412055942058052087e34cb0294210481f000284a12a4204994a10d0a5091227684a5023f5289641282032141ac7c0b200916d906d62b25a0943e99040b022952331f49400b050cb43e412c0ff042010d2520284360280608b03e14921f42c0000a45c201f28610c0929084a056a41381f26486594212a4a40349612ca5c415a12094b4d2504940b2c30842150a52815366b4988b0cb622481508b23e47c8f910590f8060500934329591b23e87d091207cb2db2b4a56a40a528011f6c4245028078a54850a50a15b2da52a5a18015a45294a1095310a224a449c32d303e47d280a4c52cb49428c5482494b22494a54969252262)
private def box123 : Box := ((76,⟨[37, 6143, 7927, 8191, 8647],[1, 1],295167893058726234957,69,8648⟩),PP77Packing.unpack 292 0x63e99689c345223e4d002069685225e01fe07c28d94a5815218115008f81f2c088f836c5b2200647d13a64d28e49c2007cb220243ed916c7c0880304c00881bb3f23e9800011f00081609444e981f0691021f6c80000300494929804a120fe3000013f2ae49c978110121f000002c2120c12f0080c20010ac2c59022f04c9384601a5080890fa1f2c020000401802690a14a09292687c25294241964902080160981131272b4036450444581f0c90880b22a4248088c9ca922000a91f66281508a9291528c54)
private def box124 : Box := ((78,⟨[23, 37, 47, 991, 6143, 8191],[1, 1],4613113569102767163,63,8192⟩),PP77Packing.unpack 405 0x4bcb2c8f92f2d0a01850a049c0f824a5081788f81142847c939488f95a102c328504385294802247c000a0594b2c000200447c978509b911f25e807c0f9150a85086d00485e47cb00b1421802650c00a1604e4414803e050c02441848824d484a284184492986529155210290652948a502268011f42202850b43e4fe36068481b9127040245e01a001649ca52848a040044520286928421f2860b294a12c6180048a5240091272c4292a40a90a1164142294a92b153087f25284b2d250c08a9428694da05891535924a10496195a47ca5d029408a126ca56f49392f43e54d2c52814252a111f23e01424d01a8124a48834814a142cb23ec41a294216496593241214a4b0a05205284910a52)
private def box125 : Box := ((78,⟨[23, 37, 47, 6143, 7927],[1, 1],4504975405222221,53,7928⟩),PP77Packing.unpack 387 0x20fc3700ff26e51c9f91f48a11688582ca5294a41094a5a248938583062281101f0000c2492805832940a528242492cb66223e9a488a00591f4c921294a09965904b028140ad094a45294a582a4304bc8f91f20068350a92d25b014a104c50f81f0d245229610083242508402849cb12a4ac488449c939409384a092d002049953502e252948088f8270400a16903e80496852012a150807fc88f9525409212723e9287982a60052d030066cb2da59043890a159a52b11017fa2743e47d0b43e0bda509c893942889d9381418a190a5094a041291488a0012ac8a4924a232272496d927023e5a40a5082240302044912124b052965827005e581f040246c0003a00962850b64)
private def box126 : Box := ((76,⟨[47, 7103, 7927, 8191, 8831],[1],147587548698969510837,68,8832⟩),PP77Packing.unpack 401 0x47c93b272821f2d0a502858830000ca194908b83e54860888a487c30a23e4d80402140a11f23e0de93f374c14a5a1f2d020805245e47c8b28e104850a5294113864510812f45e5a1f0202c0a012840a92a4025294120fc41210934a00405442958a562a011620887c9383650a4a184209494250900593a65b40a094c360940ad62cb0c20540b14204810e295129023e1296191f23e0c10816c12824a4548489343e10c89289c97941f0686403094022120816981f2a15204194a845484a88b2d11142194a47c8a10284a10596924914a45294a9003e887c8f826085223e59016944293004b459011f2940b8294a01094a08f860407c9381f22ca522022800400b29021508f952560422c24522)
private def box127 : Box := ((79,⟨[37, 47, 991, 2207],[1, 1],8797336465059,44,2208⟩),PP77Packing.unpack 346 0x47e47c0f94142102801270c8f8140210027e59311fc43e580424191f08580fb613e2004680640592742825200056965a482c4c7ea5a1488f94240502440f25901160a392270ca0c1004e980127004d0a1000593007f9272c0f80418a5295245094a5823eda1f26e1940a126ca050295032c024586a659334b00c022c080f927260000481430063e50c080f91f03e098a006980400a452a212764842454ca04cd0ca18122532ca5949a8b094d11f24e18001f4c0f80306d0c0a9020003e18142128421482647c0f9412129201141198a34b434094a500c8f827065e0049d20124c000a05b10011100ff94a12)
private def box128 : Box := ((79,⟨[37, 991, 2161],[1, 1, 1],549828228393,40,2162⟩),PP77Packing.unpack 263 0x47ca5494a44bc03fc8f842964c0f9270c292108148a1243e12a402c8f8420592723e09d8f84000200809ca0047e00001207c80a050ca522291659600904280420807d13c1f48408f91f081f00002940a180425e147c8f8050011f43e0194a0044010941250094a05b050204991f45e99240f81421209421223e9643e07c8a5220ca8a52681369b104a441424d2591f4c0368000126146944a4591f0c0f9114000f927024e18425084a100942c50824a100a0011248a12)
private def box129 : Box := ((73,⟨[37, 47, 1103, 6143, 63463, 131071, 262111],[1],19807170777765791080074587703,95,262112⟩),PP77Packing.unpack 226 0x51c32a42162cb4a33429823f0992f0a1510fa26cda4a92a14ac58427171244cb83e4d82726d42854ad2811f23e47e08b088c7da490d40b481032767e47cb32ca100804a45084a5a86f12a169289127843f944c1a0996302c212054815254868489ca16841a140c254a484a9652c021046b4a1914093a607ca0c090a453264a421224202c88097a11f295a12295210e24a44540500)
private def box130 : Box := ((75,⟨[37, 47, 1103, 6143, 8191, 63463],[1],4722451559087932120233,73,63464⟩),PP77Packing.unpack 368 0x2470c300425f07cb4a106540296025865281142c87cb29420520c13b7d02d05024485a429410d14923b6d81f23fcdc14a124b50a47c8f948b2c90a59204ad44924a4510a649d2122db2e202454c02092804a18022647c8b4c00a0128848a3c60a047c294811f2814902c4dd17960a47c20584a548148888f814a0051c42450a465961447c292940b80c516502c310c91250b42723f09b422445942418926584b00246a44a18403e52c02452c3062850ad0cc184b228153d6c82401fe140c252a52852a25a487c1244981f22c8f80014a140a169296522948240bd093d42c195300c824529400fa1f4eb0882005948089893222)
private def box131 : Box := ((77,⟨[37, 47, 1103, 3967, 6143, 8191],[1],295195079572378026897,69,8192⟩),PP77Packing.unpack 223 0x979612cb095a122c180b4b434964129529291490b43e47ca10a14b4cb0ca542c2842c10691f29276284b44297454e14a12d21803432942445c5ac129143d294032940f94252942819687e30d182814c30209148a524a6580148a1295256c8244126b65b4b2c2c564943145624e94849323e5a530860c459612081611add42128044a92a2432a61281712022a114a56)
private def box132 : Box := ((74,⟨[47, 1103, 7933, 8191, 28411, 131071],[1],9671531745060489132371373,84,131072⟩),PP77Packing.unpack 140 0x9f91f24e12948252810410fb1f04e52804a012803e129402d85914252d9032b410285c4a5084a032cb29708b22a0942f0ca59140656c3400e212f27e5284a50624ed49352494a4a10294191292814a00052044e04d2204404e00520)
private def box133 : Box := ((78,⟨[47, 1103, 3967, 7103],[1],1126242115363011,51,7104⟩),PP77Packing.unpack 344 0x7125e051d23b3f63e09a1f260a24988f811f23e100c20508148809322814a052937c801904030844e0058142447c0b0081160922c0a506d13d40b00228604087c822d15c8f80006001810270428424703e0004dc00a087c289a101400b042c098f91f0008440113b2700002224c000a1404ed0824201292221581bf37427e1860488591f22c2447c88a4412d21f043e52281648109410f811f2804a09002ea50020c080f804083091f0c42000c10ca149206450a0508f8650a8c93940b0081425801420058222007f96a5096900b2023e195324a1262c8c126d32a65a403220907a986c8122)
private def box134 : Box := ((79,⟨[37, 47, 1103, 3967],[1, 1],17600010531507,45,3968⟩),PP77Packing.unpack 338 0x4e4bc8f81f09063093927094a05094a16841207c025940a016684a9023e07c8ad0423e5d61a4a5094a502b061a10408f9650a160a50c88a94a1612c8a0526a4a41852580488b4c8fa517811687c0f94000b4c28524b1488b4921400fa5276d088f9140a8509352d8d2c8a8129512142a425294a1a0912766e4bc19384051329480b23e05094b8b0d082504d1382702026cb0a6450809165802430c31a10294252f24a10957250a4003fcac923e562423e92965094a5295108fb114888a184a0452d32d0a591049212201ff0002ff2a652d250960120a0647cb4ca5485838a5858a48952)
private def box135 : Box := ((73,⟨[47, 1471, 7103, 7933, 16381, 24571],[1],1208947439888350364375223,81,24572⟩),PP77Packing.unpack 303 0x4dd1792fcd12104ca100942098062d80065b52049c80030a56b645894088808f9489380488ac509509b947291f6a5298680b02830652a62562d0fa41f2b4240005b6000923e5901687db0f9100058a4160842f03e99370811f002a168562b340115b24e102c1424c00ddb22024ca5a6815b294a0085948216284a090d48a52960052b11f0d101530a09702529421b75091502049c9a5229012f4c0f9687c2456b6190360124814b05969b259323ec44d4a5142c995294c0205829692850254090510f914a45242)
private def box136 : Box := ((70,⟨[47, 1471, 8191, 24571, 56821, 63463, 131071],[1],5070616323195742905660058572051,103,131072⟩),PP77Packing.unpack 305 0x8fc8f9687c93a14920c8c12295b1294b90fb647c08fb6120b1652a2148a528502896ca05894a0d9690c295893a65a1408f92723e8bc88241a0049298650c11024010a430889402c8a5094a52a4a5046e49d0fa1690d1612054000c8a40dda52a240a0581687c328588a10602960163e45d520509604524484a09084254449c32b170a90c8897a1f26f1a1f42c0a1428482447c0f9142444d047c8a90b15214222a04b81842d852a12824e47c8b6002a48a9924b0a0c96961900a6544ca012805322b68b496192442052)
private def box137 : Box := ((71,⟨[47, 7933, 8191, 24571, 56821, 70607],[],77372178547832653552028069,87,70608⟩),PP77Packing.unpack 205 0x8fa2f828612c40a0c9c0fa1f0429548a409c8f942490cb83e8bd29820400a47cb00c694210b050329408b082269093583052a429964128654544860052848a5a612c908a52806586b52b16929462050d8a5285a9965c052050a40a45c4a052d0f86350a524c32294a900842c18791b4c8f853060c20c546db4814a502cb4454a4a014a5254)
private def box138 : Box := ((74,⟨[47, 1471, 7103, 7933, 8191, 24571],[1],604510620848878446651453,80,24572⟩),PP77Packing.unpack 375 0x2649d9393f00ff23e98659429081610a58424522c82509048a92a5272c02d082607cb0a521828048a5023e12814b00a4a9c49d9792723e5483e49c00008fc52596412400283160d044e180612144851811396128644528211f0d08a094cc520c20050043e5960522ac8802814a4a5285a1023e929148807fc9396586591f2c4b4961a3340212850343ed4952540c298040a014a11f23f0da04a122848f91f481420542d204c1a4a4c5294a52a60292f0b0a04294b4245094b5054a5292a31589a4847d383e49d180113901f02907032a4939042c594210a40182812811f23e9914b05e62cb0c5468694d3644914a5044e92ca54a524c447c88888a4c52)
private def box139 : Box := ((74,⟨[47, 1471, 6143, 7103, 7933, 16381],[1],302249160523956545861259,79,16382⟩),PP77Packing.unpack 340 0x4dca59699272d0b50c018a9490d31524a5a19541803fd1793f88650d2858b44e5484b0492272c8a047cb022814a45a42124c43200a26524858201096d00913749432b607c0a0890a111f2c0f96596013cd08a098d0fa0116d48482149490a1443e4bc80f9241132cb602c80a9a61404835256840a50a16c4059480b4c6142c3220b142d885218014a562e309607ca1801410a142b02400a404dc3014943412940a9a61840a01852500c64bea1482da84a899589344e14c083260d35080952054cb2e00a552b41139425294a1822224cb297350860a12970249a4a8542)
private def box140 : Box := ((79,⟨[37, 47, 1471, 3967],[1, 1, 1],70415998617897,47,3968⟩),PP77Packing.unpack 385 0x3607c3692f00ff4c8fb1f69480f815b450496194a0122950b23ed86d0896058001f6c10b23e047e000a123e0045294ac52a5b343e5294a0854b0612864849494a52a4a94a52102a4252b14a90a11f23e47cb24e0d83358345823f924e107db0c8a098428a07d02415023e47d028142d0a8528252942c8fa68516c0245294b4591f23e50a2821f24e452b48294848a447cb2a4284d4084a5e6940a949158ada1f4c300090125a14084252942898756952d04a530c0a056f40258591f29580f964c1958a124a4345a4b2d8b4b60102968a5c62c4294948807fc8fa5252a16942291269a42c50a11532965a148836ca995252cb048721848025a40285285929291449214)
private def box141 : Box := ((80,⟨[23, 37, 47, 743],[1, 1],68737204323,37,744⟩),PP77Packing.unpack 310 0xd3c9ba4b4d24201843022970a1813421c914a14800ff26e18400a47ca0144bd0f9140b0280654403ec9d1795214c04893a2f2d02c447c8b0b580a058604c410a05018f94201a31016d2b31121f89421e411126c7d125a202c10207d0f800692229610c82814409424994ac803fe596581402129141381272806108420195a4812840a45084032243e10912703e0920842489d2210803703e5a6328148a52a07a00d092204a502d10614a4250a148b09231430b0482191f29065e080ea1f2d2129242849c3484083084a04929512120)
private def box142 : Box := ((80,⟨[23, 31, 37, 751],[1, 1, 1],137476377009,38,752⟩),PP77Packing.unpack 302 0x43f00ff45e49c9380141a0584205005e49cb0c2c02005c9d8f85020586580560c162c92988421223e084924e1002c34c02094c30008015032008420007c3291160807fc93a1f023e10228002743e49c8a09a600010806001043e10f0f811f003e1a2000040b402864d8403826cb2209060c1281521b0600508017f942807fe09fe0bfe49d178607cb002c2109042106225e47c00f91f09042540e989020502d2d23e902b6012264d218148fa7052816529048a109425a211f485121c4a942284100f8418888a18a114a9091272684a54804925a)
private def box143 : Box := ((80,⟨[31, 37, 47, 1471],[1, 1, 1],550263664521,40,1472⟩),PP77Packing.unpack 290 0x25ec7c97869806050224ca581f2ca50948a5220c04092c419430b1f024c3084b1221f4ca5684a454a43081f2094025285888f9607d3088696a4cb0b490a58716d22942412a8509343ecbc30c392840a52c02f6c0a410c025280659042010c14b6825a92222965968112ca8560911f08652d0a0d52b52991f42c00a168960012a60415a2124a5961242494b2d0f95210c93916502c02407d20a52840a12968a5294a1423e50c8f9650094a500a4a01294b0d2441099101514b4a1007f959212)
private def box144 : Box := ((80,⟨[23, 31, 47, 887],[1, 1],68752206441,37,888⟩),PP77Packing.unpack 234 0x49e4bc32d0b2a4808a508600581f4ca452da18588a449d211a2702a69868845401203e126222ca18014b49696cbd8f810312722042220cb6ca0500294210485803fc8f92f26e5223f0963e000544b42489c93848000308164010860250916889a402c07c820164c3280752052b430062c8f81f023e18006d8000480938612850a1b0600308150828508300ff817f81ff827f91f294a50e6441096595824509164500)
private def box145 : Box := ((81,⟨[23, 31, 37, 47],[1, 1, 1],8603714673,34,48⟩),PP77Packing.unpack 389 0x75f00ff01ff02ff26e07fe09ff89c9393f05ff23e196452844a0503e149409394a549168a5228006528432a14a1294088f9647c0023094b0196082146859a52cb0d08a12c048b0a16444c0dfe52c250949101ffc23fc93ac9381f48583296524a42c4813fe47d2597194a408184899188b294249494a50935b294a5091616295a1823491b9270a04a5811690ca409222d34848a45964fc0245045e10811f00290644184000f800480a009943228243042865484a1921682bfe2186b484b202961964850a2148b0a5402817fe87db2d287c3060c32916408194a9084a1e22d2995207c2d0b151a92c8a1911424d2904a5603e12a5250cb09425285a118a1060b006c1652294b587ca12497412622)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts :
  (((((((rowGood true box0 [] ∧ rowGood true box1 []) ∧ (rowGood true box2 [] ∧ rowGood true box3 [])) ∧ ((rowGood true box4 [] ∧ rowGood true box5 [box4,box3]) ∧ (rowGood true box6 [box5] ∧ (rowGood true box7 [] ∧ rowGood true box8 [])))) ∧ (((rowGood true box9 [] ∧ rowGood true box10 [box9]) ∧ (rowGood true box11 [box6,box7] ∧ rowGood true box12 [box11,box8,box10])) ∧ ((rowGood true box13 [] ∧ rowGood true box14 []) ∧ (rowGood true box15 [box1,box2,box12,box13,box14] ∧ (rowGood true box16 [box0] ∧ rowGood true box17 []))))) ∧ ((((rowGood true box18 [] ∧ rowGood true box19 [box17,box18]) ∧ (rowGood true box20 [] ∧ rowGood true box21 [])) ∧ ((rowGood true box22 [box21] ∧ rowGood true box23 []) ∧ (rowGood true box24 [] ∧ (rowGood true box25 [] ∧ rowGood true box26 [])))) ∧ (((rowGood true box27 [] ∧ rowGood true box28 []) ∧ (rowGood true box29 [] ∧ rowGood true box30 [])) ∧ ((rowGood true box31 [box27,box28,box29] ∧ rowGood true box32 []) ∧ (rowGood true box33 [box32] ∧ (rowGood true box34 [box33] ∧ rowGood true box35 [])))))) ∧ (((((rowGood true box36 [] ∧ rowGood true box37 []) ∧ (rowGood true box38 [box35] ∧ rowGood true box39 [])) ∧ ((rowGood true box40 [] ∧ rowGood true box41 []) ∧ (rowGood true box42 [] ∧ (rowGood true box43 [box42] ∧ rowGood true box44 [])))) ∧ (((rowGood true box45 [box44,box43] ∧ rowGood true box46 [box40,box41,box45]) ∧ (rowGood true box47 [box37,box39,box38,box36] ∧ rowGood true box48 [box34])) ∧ ((rowGood true box49 [box46] ∧ rowGood true box50 [box26,box25,box24]) ∧ (rowGood true box51 [box48,box47,box49] ∧ (rowGood true box52 [box20,box19] ∧ rowGood true box53 [box31,box30]))))) ∧ ((((rowGood true box54 [] ∧ rowGood true box55 []) ∧ (rowGood true box56 [] ∧ rowGood true box57 [box54])) ∧ ((rowGood true box58 [box55] ∧ rowGood true box59 [box56,box57,box58]) ∧ (rowGood true box60 [] ∧ (rowGood true box61 [box59] ∧ rowGood true box62 [])))) ∧ (((rowGood true box63 [box62] ∧ rowGood true box64 []) ∧ (rowGood true box65 [box63,box64] ∧ (rowGood true box66 [box65] ∧ rowGood true box67 []))) ∧ ((rowGood true box68 [box61,box60] ∧ rowGood true box69 []) ∧ (rowGood true box70 [] ∧ (rowGood true box71 [box70] ∧ rowGood true box72 []))))))) ∧ ((((((rowGood true box73 [] ∧ rowGood true box74 [box73]) ∧ (rowGood true box75 [] ∧ rowGood true box76 [box72])) ∧ ((rowGood true box77 [box74,box75] ∧ rowGood true box78 []) ∧ (rowGood true box79 [] ∧ (rowGood true box80 [box76,box77] ∧ rowGood true box81 [box79])))) ∧ (((rowGood true box82 [box71] ∧ rowGood true box83 []) ∧ (rowGood true box84 [box83] ∧ rowGood true box85 [])) ∧ ((rowGood true box86 [] ∧ rowGood true box87 [box86,box85]) ∧ (rowGood true box88 [] ∧ (rowGood true box89 [box88] ∧ rowGood true box90 [box89]))))) ∧ ((((rowGood true box91 [] ∧ rowGood true box92 [box91]) ∧ (rowGood true box93 [] ∧ rowGood true box94 [box69,box68,box67,box66])) ∧ ((rowGood true box95 [box82,box80,box78,box81] ∧ rowGood true box96 []) ∧ (rowGood true box97 [box84,box87,box90,box92,box93] ∧ (rowGood true box98 [] ∧ rowGood true box99 [])))) ∧ (((rowGood true box100 [] ∧ rowGood true box101 []) ∧ (rowGood true box102 [] ∧ rowGood true box103 [box102])) ∧ ((rowGood true box104 [box103] ∧ rowGood true box105 []) ∧ (rowGood true box106 [box101] ∧ (rowGood true box107 [box100,box105,box106,box104] ∧ rowGood true box108 [])))))) ∧ (((((rowGood true box109 [] ∧ rowGood true box110 [box109]) ∧ (rowGood true box111 [] ∧ rowGood true box112 [])) ∧ ((rowGood true box113 [box112] ∧ rowGood true box114 [box113]) ∧ (rowGood true box115 [] ∧ (rowGood true box116 [box111,box115,box114] ∧ rowGood true box117 [])))) ∧ (((rowGood true box118 [box117] ∧ rowGood true box119 []) ∧ (rowGood true box120 [] ∧ rowGood true box121 [box120])) ∧ ((rowGood true box122 [box121] ∧ rowGood true box123 [box118]) ∧ (rowGood true box124 [] ∧ (rowGood true box125 [box123,box119,box122] ∧ rowGood true box126 []))))) ∧ ((((rowGood true box127 [box107,box108] ∧ rowGood true box128 [box99]) ∧ (rowGood true box129 [] ∧ rowGood true box130 [box129])) ∧ ((rowGood true box131 [] ∧ rowGood true box132 []) ∧ (rowGood true box133 [box132] ∧ (rowGood true box134 [box130,box131,box133] ∧ rowGood true box135 [])))) ∧ (((rowGood true box136 [] ∧ rowGood true box137 []) ∧ (rowGood true box138 [box136,box137] ∧ (rowGood true box139 [box135] ∧ rowGood true box140 [box139,box138]))) ∧ ((rowGood true box141 [box16,box15] ∧ rowGood true box142 [box52,box23,box22,box50,box53,box51]) ∧ (rowGood true box143 [box140] ∧ (rowGood true box144 [box98,box94,box95,box96,box97] ∧ rowGood true box145 [box141,box142,box144,box128,box127,box110,box116,box125,box124,box126,box134,box143])))))))) :=
  ⟨⟨⟨⟨⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩,⟨⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩,⟨⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩,⟨⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩,⟨⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩⟩⟩⟩

private def ticket0 : Ticket true := giveRows box0 [] facts.1.1.1.1.1.1.1
private def ticket1 : Ticket true := giveRows box1 [] facts.1.1.1.1.1.1.2
private def ticket2 : Ticket true := giveRows box2 [] facts.1.1.1.1.1.2.1
private def ticket3 : Ticket true := giveRows box3 [] facts.1.1.1.1.1.2.2
private def ticket4 : Ticket true := giveRows box4 [] facts.1.1.1.1.2.1.1
private def ticket5 : Ticket true := giveRows box5 [ticket4,ticket3] facts.1.1.1.1.2.1.2
private def ticket6 : Ticket true := giveRows box6 [ticket5] facts.1.1.1.1.2.2.1
private def ticket7 : Ticket true := giveRows box7 [] facts.1.1.1.1.2.2.2.1
private def ticket8 : Ticket true := giveRows box8 [] facts.1.1.1.1.2.2.2.2
private def ticket9 : Ticket true := giveRows box9 [] facts.1.1.1.2.1.1.1
private def ticket10 : Ticket true := giveRows box10 [ticket9] facts.1.1.1.2.1.1.2
private def ticket11 : Ticket true := giveRows box11 [ticket6,ticket7] facts.1.1.1.2.1.2.1
private def ticket12 : Ticket true := giveRows box12 [ticket11,ticket8,ticket10] facts.1.1.1.2.1.2.2
private def ticket13 : Ticket true := giveRows box13 [] facts.1.1.1.2.2.1.1
private def ticket14 : Ticket true := giveRows box14 [] facts.1.1.1.2.2.1.2
private def ticket15 : Ticket true := giveRows box15 [ticket1,ticket2,ticket12,ticket13,ticket14] facts.1.1.1.2.2.2.1
private def ticket16 : Ticket true := giveRows box16 [ticket0] facts.1.1.1.2.2.2.2.1
private def ticket17 : Ticket true := giveRows box17 [] facts.1.1.1.2.2.2.2.2
private def ticket18 : Ticket true := giveRows box18 [] facts.1.1.2.1.1.1.1
private def ticket19 : Ticket true := giveRows box19 [ticket17,ticket18] facts.1.1.2.1.1.1.2
private def ticket20 : Ticket true := giveRows box20 [] facts.1.1.2.1.1.2.1
private def ticket21 : Ticket true := giveRows box21 [] facts.1.1.2.1.1.2.2
private def ticket22 : Ticket true := giveRows box22 [ticket21] facts.1.1.2.1.2.1.1
private def ticket23 : Ticket true := giveRows box23 [] facts.1.1.2.1.2.1.2
private def ticket24 : Ticket true := giveRows box24 [] facts.1.1.2.1.2.2.1
private def ticket25 : Ticket true := giveRows box25 [] facts.1.1.2.1.2.2.2.1
private def ticket26 : Ticket true := giveRows box26 [] facts.1.1.2.1.2.2.2.2
private def ticket27 : Ticket true := giveRows box27 [] facts.1.1.2.2.1.1.1
private def ticket28 : Ticket true := giveRows box28 [] facts.1.1.2.2.1.1.2
private def ticket29 : Ticket true := giveRows box29 [] facts.1.1.2.2.1.2.1
private def ticket30 : Ticket true := giveRows box30 [] facts.1.1.2.2.1.2.2
private def ticket31 : Ticket true := giveRows box31 [ticket27,ticket28,ticket29] facts.1.1.2.2.2.1.1
private def ticket32 : Ticket true := giveRows box32 [] facts.1.1.2.2.2.1.2
private def ticket33 : Ticket true := giveRows box33 [ticket32] facts.1.1.2.2.2.2.1
private def ticket34 : Ticket true := giveRows box34 [ticket33] facts.1.1.2.2.2.2.2.1
private def ticket35 : Ticket true := giveRows box35 [] facts.1.1.2.2.2.2.2.2
private def ticket36 : Ticket true := giveRows box36 [] facts.1.2.1.1.1.1.1
private def ticket37 : Ticket true := giveRows box37 [] facts.1.2.1.1.1.1.2
private def ticket38 : Ticket true := giveRows box38 [ticket35] facts.1.2.1.1.1.2.1
private def ticket39 : Ticket true := giveRows box39 [] facts.1.2.1.1.1.2.2
private def ticket40 : Ticket true := giveRows box40 [] facts.1.2.1.1.2.1.1
private def ticket41 : Ticket true := giveRows box41 [] facts.1.2.1.1.2.1.2
private def ticket42 : Ticket true := giveRows box42 [] facts.1.2.1.1.2.2.1
private def ticket43 : Ticket true := giveRows box43 [ticket42] facts.1.2.1.1.2.2.2.1
private def ticket44 : Ticket true := giveRows box44 [] facts.1.2.1.1.2.2.2.2
private def ticket45 : Ticket true := giveRows box45 [ticket44,ticket43] facts.1.2.1.2.1.1.1
private def ticket46 : Ticket true := giveRows box46 [ticket40,ticket41,ticket45] facts.1.2.1.2.1.1.2
private def ticket47 : Ticket true := giveRows box47 [ticket37,ticket39,ticket38,ticket36] facts.1.2.1.2.1.2.1
private def ticket48 : Ticket true := giveRows box48 [ticket34] facts.1.2.1.2.1.2.2
private def ticket49 : Ticket true := giveRows box49 [ticket46] facts.1.2.1.2.2.1.1
private def ticket50 : Ticket true := giveRows box50 [ticket26,ticket25,ticket24] facts.1.2.1.2.2.1.2
private def ticket51 : Ticket true := giveRows box51 [ticket48,ticket47,ticket49] facts.1.2.1.2.2.2.1
private def ticket52 : Ticket true := giveRows box52 [ticket20,ticket19] facts.1.2.1.2.2.2.2.1
private def ticket53 : Ticket true := giveRows box53 [ticket31,ticket30] facts.1.2.1.2.2.2.2.2
private def ticket54 : Ticket true := giveRows box54 [] facts.1.2.2.1.1.1.1
private def ticket55 : Ticket true := giveRows box55 [] facts.1.2.2.1.1.1.2
private def ticket56 : Ticket true := giveRows box56 [] facts.1.2.2.1.1.2.1
private def ticket57 : Ticket true := giveRows box57 [ticket54] facts.1.2.2.1.1.2.2
private def ticket58 : Ticket true := giveRows box58 [ticket55] facts.1.2.2.1.2.1.1
private def ticket59 : Ticket true := giveRows box59 [ticket56,ticket57,ticket58] facts.1.2.2.1.2.1.2
private def ticket60 : Ticket true := giveRows box60 [] facts.1.2.2.1.2.2.1
private def ticket61 : Ticket true := giveRows box61 [ticket59] facts.1.2.2.1.2.2.2.1
private def ticket62 : Ticket true := giveRows box62 [] facts.1.2.2.1.2.2.2.2
private def ticket63 : Ticket true := giveRows box63 [ticket62] facts.1.2.2.2.1.1.1
private def ticket64 : Ticket true := giveRows box64 [] facts.1.2.2.2.1.1.2
private def ticket65 : Ticket true := giveRows box65 [ticket63,ticket64] facts.1.2.2.2.1.2.1
private def ticket66 : Ticket true := giveRows box66 [ticket65] facts.1.2.2.2.1.2.2.1
private def ticket67 : Ticket true := giveRows box67 [] facts.1.2.2.2.1.2.2.2
private def ticket68 : Ticket true := giveRows box68 [ticket61,ticket60] facts.1.2.2.2.2.1.1
private def ticket69 : Ticket true := giveRows box69 [] facts.1.2.2.2.2.1.2
private def ticket70 : Ticket true := giveRows box70 [] facts.1.2.2.2.2.2.1
private def ticket71 : Ticket true := giveRows box71 [ticket70] facts.1.2.2.2.2.2.2.1
private def ticket72 : Ticket true := giveRows box72 [] facts.1.2.2.2.2.2.2.2
private def ticket73 : Ticket true := giveRows box73 [] facts.2.1.1.1.1.1.1
private def ticket74 : Ticket true := giveRows box74 [ticket73] facts.2.1.1.1.1.1.2
private def ticket75 : Ticket true := giveRows box75 [] facts.2.1.1.1.1.2.1
private def ticket76 : Ticket true := giveRows box76 [ticket72] facts.2.1.1.1.1.2.2
private def ticket77 : Ticket true := giveRows box77 [ticket74,ticket75] facts.2.1.1.1.2.1.1
private def ticket78 : Ticket true := giveRows box78 [] facts.2.1.1.1.2.1.2
private def ticket79 : Ticket true := giveRows box79 [] facts.2.1.1.1.2.2.1
private def ticket80 : Ticket true := giveRows box80 [ticket76,ticket77] facts.2.1.1.1.2.2.2.1
private def ticket81 : Ticket true := giveRows box81 [ticket79] facts.2.1.1.1.2.2.2.2
private def ticket82 : Ticket true := giveRows box82 [ticket71] facts.2.1.1.2.1.1.1
private def ticket83 : Ticket true := giveRows box83 [] facts.2.1.1.2.1.1.2
private def ticket84 : Ticket true := giveRows box84 [ticket83] facts.2.1.1.2.1.2.1
private def ticket85 : Ticket true := giveRows box85 [] facts.2.1.1.2.1.2.2
private def ticket86 : Ticket true := giveRows box86 [] facts.2.1.1.2.2.1.1
private def ticket87 : Ticket true := giveRows box87 [ticket86,ticket85] facts.2.1.1.2.2.1.2
private def ticket88 : Ticket true := giveRows box88 [] facts.2.1.1.2.2.2.1
private def ticket89 : Ticket true := giveRows box89 [ticket88] facts.2.1.1.2.2.2.2.1
private def ticket90 : Ticket true := giveRows box90 [ticket89] facts.2.1.1.2.2.2.2.2
private def ticket91 : Ticket true := giveRows box91 [] facts.2.1.2.1.1.1.1
private def ticket92 : Ticket true := giveRows box92 [ticket91] facts.2.1.2.1.1.1.2
private def ticket93 : Ticket true := giveRows box93 [] facts.2.1.2.1.1.2.1
private def ticket94 : Ticket true := giveRows box94 [ticket69,ticket68,ticket67,ticket66] facts.2.1.2.1.1.2.2
private def ticket95 : Ticket true := giveRows box95 [ticket82,ticket80,ticket78,ticket81] facts.2.1.2.1.2.1.1
private def ticket96 : Ticket true := giveRows box96 [] facts.2.1.2.1.2.1.2
private def ticket97 : Ticket true := giveRows box97 [ticket84,ticket87,ticket90,ticket92,ticket93] facts.2.1.2.1.2.2.1
private def ticket98 : Ticket true := giveRows box98 [] facts.2.1.2.1.2.2.2.1
private def ticket99 : Ticket true := giveRows box99 [] facts.2.1.2.1.2.2.2.2
private def ticket100 : Ticket true := giveRows box100 [] facts.2.1.2.2.1.1.1
private def ticket101 : Ticket true := giveRows box101 [] facts.2.1.2.2.1.1.2
private def ticket102 : Ticket true := giveRows box102 [] facts.2.1.2.2.1.2.1
private def ticket103 : Ticket true := giveRows box103 [ticket102] facts.2.1.2.2.1.2.2
private def ticket104 : Ticket true := giveRows box104 [ticket103] facts.2.1.2.2.2.1.1
private def ticket105 : Ticket true := giveRows box105 [] facts.2.1.2.2.2.1.2
private def ticket106 : Ticket true := giveRows box106 [ticket101] facts.2.1.2.2.2.2.1
private def ticket107 : Ticket true := giveRows box107 [ticket100,ticket105,ticket106,ticket104] facts.2.1.2.2.2.2.2.1
private def ticket108 : Ticket true := giveRows box108 [] facts.2.1.2.2.2.2.2.2
private def ticket109 : Ticket true := giveRows box109 [] facts.2.2.1.1.1.1.1
private def ticket110 : Ticket true := giveRows box110 [ticket109] facts.2.2.1.1.1.1.2
private def ticket111 : Ticket true := giveRows box111 [] facts.2.2.1.1.1.2.1
private def ticket112 : Ticket true := giveRows box112 [] facts.2.2.1.1.1.2.2
private def ticket113 : Ticket true := giveRows box113 [ticket112] facts.2.2.1.1.2.1.1
private def ticket114 : Ticket true := giveRows box114 [ticket113] facts.2.2.1.1.2.1.2
private def ticket115 : Ticket true := giveRows box115 [] facts.2.2.1.1.2.2.1
private def ticket116 : Ticket true := giveRows box116 [ticket111,ticket115,ticket114] facts.2.2.1.1.2.2.2.1
private def ticket117 : Ticket true := giveRows box117 [] facts.2.2.1.1.2.2.2.2
private def ticket118 : Ticket true := giveRows box118 [ticket117] facts.2.2.1.2.1.1.1
private def ticket119 : Ticket true := giveRows box119 [] facts.2.2.1.2.1.1.2
private def ticket120 : Ticket true := giveRows box120 [] facts.2.2.1.2.1.2.1
private def ticket121 : Ticket true := giveRows box121 [ticket120] facts.2.2.1.2.1.2.2
private def ticket122 : Ticket true := giveRows box122 [ticket121] facts.2.2.1.2.2.1.1
private def ticket123 : Ticket true := giveRows box123 [ticket118] facts.2.2.1.2.2.1.2
private def ticket124 : Ticket true := giveRows box124 [] facts.2.2.1.2.2.2.1
private def ticket125 : Ticket true := giveRows box125 [ticket123,ticket119,ticket122] facts.2.2.1.2.2.2.2.1
private def ticket126 : Ticket true := giveRows box126 [] facts.2.2.1.2.2.2.2.2
private def ticket127 : Ticket true := giveRows box127 [ticket107,ticket108] facts.2.2.2.1.1.1.1
private def ticket128 : Ticket true := giveRows box128 [ticket99] facts.2.2.2.1.1.1.2
private def ticket129 : Ticket true := giveRows box129 [] facts.2.2.2.1.1.2.1
private def ticket130 : Ticket true := giveRows box130 [ticket129] facts.2.2.2.1.1.2.2
private def ticket131 : Ticket true := giveRows box131 [] facts.2.2.2.1.2.1.1
private def ticket132 : Ticket true := giveRows box132 [] facts.2.2.2.1.2.1.2
private def ticket133 : Ticket true := giveRows box133 [ticket132] facts.2.2.2.1.2.2.1
private def ticket134 : Ticket true := giveRows box134 [ticket130,ticket131,ticket133] facts.2.2.2.1.2.2.2.1
private def ticket135 : Ticket true := giveRows box135 [] facts.2.2.2.1.2.2.2.2
private def ticket136 : Ticket true := giveRows box136 [] facts.2.2.2.2.1.1.1
private def ticket137 : Ticket true := giveRows box137 [] facts.2.2.2.2.1.1.2
private def ticket138 : Ticket true := giveRows box138 [ticket136,ticket137] facts.2.2.2.2.1.2.1
private def ticket139 : Ticket true := giveRows box139 [ticket135] facts.2.2.2.2.1.2.2.1
private def ticket140 : Ticket true := giveRows box140 [ticket139,ticket138] facts.2.2.2.2.1.2.2.2
private def ticket141 : Ticket true := giveRows box141 [ticket16,ticket15] facts.2.2.2.2.2.1.1
private def ticket142 : Ticket true := giveRows box142 [ticket52,ticket23,ticket22,ticket50,ticket53,ticket51] facts.2.2.2.2.2.1.2
private def ticket143 : Ticket true := giveRows box143 [ticket140] facts.2.2.2.2.2.2.1
private def ticket144 : Ticket true := giveRows box144 [ticket98,ticket94,ticket95,ticket96,ticket97] facts.2.2.2.2.2.2.2.1
private def ticket145 : Ticket true := giveRows box145 [ticket141,ticket142,ticket144,ticket128,ticket127,ticket110,ticket116,ticket125,ticket124,ticket126,ticket134,ticket143] facts.2.2.2.2.2.2.2.2

theorem checked0 : Closed true (81,(⟨[23, 31, 37, 47],[1, 1, 1],8603714673,34,48⟩ : Node)) := ticket145.property
end PP77After47

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1_H4_R1.H2 :=
  PP77After47.uniform_after_47 PP77After47.checked0
