import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1

/-! The general forest enumeration and soundness argument are from the merged four-unit least-prime proof, with its original credits below. The certificates cover the one- and two-recipient cases after cancelling 191 in the middle residual equation. -/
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

namespace PP77Admissibility
private def w0x13 (i : Nat) : Nat := if i<6 then if i<3 then if i<1 then 0x42400003c8b11200016a19e99b0201380061351021c677a200a97f38020101b4703409e348180c03c2b0ab002114143 else if i<2 then 0x1bfade47803bc400583c7a8603b0b218000013614b1c88a1110845143000e4074b63002368110801007016843d92b923 else 0xc0825520c280c0440710accdc20b86008140a847ea00180102030140508004e202001d05ba9803d899f02f020388203 else if i<4 then 0x130331071d08280f97c8ab50000132d67442364d03034190038f31181ab800845c28f10ef81804ae822098020d1d837 else if i<5 then 0xf40c1b402ab0644358684a482780c05c6028b9863841c1c51800eb01824698300094e184238080e34600000128c08040 else 0xe01600947c04e05005e000ab036b80101bbf22d623a17554200445ab010013300e0c60c0280cd400d0180001800b1106 else if i<9 then if i<7 then 0xd78b0081a02c1605e05a01c421c070839280040340491200070c0542770e00e2003503940c63c5ec74213201ea1508f else if i<8 then 0xac6200580c04c94cb07a4a0c9b0034ebc636cad60516201e0191b8985023d41032601010ee820090009cf6001510ca93 else 0xac64195081b8186040605140bb8182acceda9cb084a92c381200420304800062f32200247202004087a875000a0a8b51 else if i<11 then if i<10 then 0xa684280941860c09f0e000074281a0c400800281459c5438d7d00004514303db08738018bc88288201219f89c0f85e75 else 0xa1d6123f811081aa12020730016f8007c0005dcf7a146001c0798861c01003ea00ec81ed6c0768f1a605020c0800a1f0 else if i<12 then 0x219e70c2e0bd60640d617838c038140068da0ae0101020bf6fe000e00142f476080c41000180675401601c30386c082a else 0x42ca94680cc0a47638e47800418818d80025b780280355e0d42028e80ec0e88d80d538208780e6b0808000e940cc613a
private def w13x26 (i : Nat) : Nat := if i<19 then if i<16 then if i<14 then 0xcdd1e0784006dc646ec20407b90c0780041809ec46e00cc0e20d02041b4d00530601fa423061906041db6400001ad605 else if i<15 then 0xff8221748005076c800033840f07050009880020e8020908038648628fbeb0209d403d7812bf88391018f46d1b036c00 else 0x4680001b61a040400605c9562040e0029ea9d00a8004ac01b601bb461c0fd0cec746fc0815490c3863203d23d400e12 else if i<17 then 0x690d80021e0028846d80a05057dee002117e0dd8470000a2066004c81284d7035351d250017871831361db4236e88c6 else if i<18 then 0x20006154e40587030e86154010129ac2407d958441a0c3f9c40c4002810806e3d830031180e03f808f82076c8c1782e else 0x2430d481e0d00188e000c20c111d080c3b01c7b10bc968066024f008937ebc45081000a38f5b00c0c3e181d617a831 else if i<22 then if i<20 then 0x812f037c00407651e0507114038206723e230c50a302c1d31ace000040f6ee8034a280965d7a401a6011146a20118c04 else if i<21 then 0x4b8629ebd98c200803c265a5f96b8c36f3efe2e0ed1a3003038fd0d0300438560083e2c05800c01231fbc80038e080f1 else 0xbe71001333434c80001421c00b80334f8037c230c4d6843d48f980180584810808cc7a15004765004fc0caa19b067e01 else if i<24 then if i<23 then 0x6b0860017598704107b8d44a780366411068136f90048240c30be2650204266003c5c0a20804062f000900340d063b0 else 0x96be390f0505e006b722083382f1608004f083bb3000860614d22003ec406472e82beba0628280c206ed04040480482d else if i<25 then 0x804f8111000ce001a3ef887847817b20d20700000216b00c1bbc410fa0f8f988090e0a8405e16055a130b70719447006 else 0x5096284380363c413f403929a002000a7002028237d071a8a0809890112db870356f81885853020a60001a80031c420d
private def w26x39 (i : Nat) : Nat := if i<32 then if i<29 then if i<27 then 0x28193707238416310435c3803026080277c80161dafa602a46f850419e08030309120c03d700b903800bc7805dc07f2 else if i<28 then 0x17e40811fbe7e35400170000c04030325cc421b412d82db9b8d3823e4ca7007c3e012f20001287042302860488142c2 else 0x1900068072819800b172a0390006b8027400e67028d820344808bc204238c85142a40a25e520b485c2030c09b80427a8 else if i<30 then 0x63a268ab9045017006428000c00c202ea5880078c09bd0041848220034011a502002813e56a01298024cc3040019ea35 else if i<31 then 0xc00800170c14c00740b006ac60e900a7bbec02c005107c0232f228170010003010033ef80040049a7597b9370601d0f0 else 0x12c036018006980000180c0000005800cd171d2c3bb401af6c05f80001880d001ec02407f82624f60000008a4cc3b282 else if i<35 then if i<33 then 0x8d61341a8580685ea002e0c00445a40082770c31601bf030014d9062b6c001a03cac3c0b10dc020381072640f020575b else if i<34 then 0x1b06c32284c06ebe00a3ee5d60083be002e619877aa04e076141f7c04a3e403fe0c2b849c00191180e060ae490f29ec1 else 0xc7947c0383b833a3801abc548054081b6006084c790420001ce98a0fe37b00040cd21bc0953c08c701003f03d00def0 else if i<37 then if i<36 then 0x18bed14da7610caddc3810612ea00484000d10d640261a4b2863e5c80c4a3d83880cc2094440a7000061c88125c4440 else 0x568d81c0daf4030dff620c2d5862678310430501c0007c07d061b31458001e042a3f0220028800350098f406140e1010 else if i<38 then 0xda888011b000ec045bec20c0c305a8dff1c8026fb408063470690002ab06c2902e6c0005ef8630abb407814410a08106 else 0x93460001438060161442b6f8c800c11308063463b5c0180010909861c008a00386338006ebe82267ca5a010d801c2fed
private def w39x53 (i : Nat) : Nat := if i<46 then if i<42 then if i<40 then 0x1f028f3a819fe01e51784f16c180686006bd1fc0036e2a17bc00e06177f806d1fbf8000420b46f11127520050c0106 else if i<41 then 0x404fc22fe1306b8c38400159b0e187c75210145983240cf503e203a5a038fcd005188c04d581000013c101503e1085c0 else 0x203890084128e900300fbe80e00b013781801e861d08183100000514009062800102460725385c400840410110042005 else if i<44 then if i<43 then 0x418a0861781fb0f3d4601c0e3a8019a6806281a0adc028a06984284a288a0946e1054fe802441596209a817e000000 else 0x5790c401c1a1f000f00d000a8200008400e1874843e620a840280d46076032004508c64301057508158000400645f0 else if i<45 then 0x829182162de2bd00700bb5892703bc0b100d04613101a0cc1b88e833c0c8ad020a80103c2bec47590e59875855c1d48 else 0x8948020b9210c715f301898ac18cc0086628b70c35bf502804381a1d8bc06a86f60d0096f030002300281d60800baa44 else if i<49 then if i<47 then 0xce0820021af0e14f80fbc104200c82228080406a2f0000e021d0c53812288317530d13ee42f0544a1638ac782b18a543 else if i<48 then 0x511c20d66c3c2293cf01da3880038774001b003030b2d0f30e80009864c3cab05c9a7a69000150fc3e027d7c3000401d else 0xdc6e670628824041c2e28130d186111b810075000037980300211490416821f0030057b8e284280c5025006a08000012 else if i<51 then if i<50 then 0xfb08072e26f7000440b36a301107008451b856d9e00d81f88f21a87789860004150101856380b8e211000044270c0004 else 0x6048e637861403e5d3103012006b40085213c30185100a28142c3c03a9eea0c388f81f60006611620718e00a18608403 else if i<52 then 0x100074c008000c20b7a0600200120a4200450302006d00850002380150088c3ac42071901901020fb80f0c0166012136 else 0xe08826066009aa62003ea00019205f9c61379c004b06000f284c2b801c05407c0104025ad2114d00e00b0043dc001f8
private def w53x66 (i : Nat) : Nat := if i<59 then if i<56 then if i<54 then 0x7801881408804200c8636825206148c1e01b3c38009f60005400ff360ce091e128d380348c7433cc08aa6042061d818b else if i<55 then 0xd2000021a47aa2bd58a38a23004103ed0706836114806082220021b25c9e2c60e05004c041da181a3130c00a14458180 else 0xf83926828006ca84000000c01290b26485b8012621d7f182a96c20a129eed3099c16604680783a005e0499843502663e else if i<57 then 0x121e00900200a29039010bc0ca8210c40088c294c2433090120c38e80000040518c28e8bc3893c6861c091a1eb8050b4 else if i<58 then 0x4009c78dd20861d74540c19800fe040c5180e040c310111a72882e9c4030168260a14023438a59f1aa2e035410818181 else 0xd0401060c809e003982840ec70139a44208018c001450006c5600c1a9c754a0000291ed1c060101ed030f00eaf9d1c8 else if i<62 then if i<60 then 0xffee25f00c90a38400038182828750802950007978f900381ed00623f918120000542328008024cbc3100011401f5544 else if i<61 then 0x34924185080627030aca01310f00c030a848de3c8480350104d071b6180f0f2b1480e419004c00051d503504013df80 else 0x2be9815e110800946c30004b40c03041109452e37132008de200ba00c020088c48700e372897b23faac602816d80233 else if i<64 then if i<63 then 0x40c28ae8e0f224a2235e03f005002e0074403c606403043c000314681ec80802e001438135b08d580e0944780da2cd2 else 0x82e1146c50320c4086118d07650030c207a002810083893e0eaec0da00ccc011b0495037000ba00ef219eed4c402e100 else if i<65 then 0xb050c664600e4c617e08615b790e951b81c6ec880618013d042c0462600502381e1c0000006e1e0c502d488f40201042 else 0x1c0070174433084fe0cde0c0826430b9366f4ac2103b503dd0408282884000543083a94da07010121c011815067d015e
private def w66x79 (i : Nat) : Nat := if i<72 then if i<69 then if i<67 then 0xd225850c1baf8a626cf8ebfa512046290430201d81d2001f1c3862fd1c4007020280003c8126c0209002818003941c5 else if i<68 then 0x5492247606010e2cf24540d9b058014140b74d008c100002f4a812e5404309c6c1ee000050321752d95f0432d0101c else 0xf1ee070006c0da1158af0b5381669a873d20a280000d5081fd09adc406420002311040c338001a1c0220820060fd882d else if i<70 then 0x7300824008790c222d7b0968b40a0e860d7ae100f0b971380064edc39cd07c7018008a019c016a001280d6d95da8b41e else if i<71 then 0xce90c07c04c062a60c22f14b140140c001e7a105c0200c0b0bdc30a0036800619803d4210c09d89288200180c0c13e00 else 0x2c0615e02140031100182d821b0a514c61e0621440c74c430c0038834018042201173030440e22005180141600a06086 else if i<75 then if i<73 then 0xaa0021c30000a067a041e94001717300619840601b1cc006bf6144a90340b400308060770221801dc1001294410c0040 else if i<74 then 0xc031d002b3440038e50b8c03106fea9986024965d003042283a140940000e2aac2dbe010142b3911e5501407c0141bd0 else 0x100a00038d000040106b8a040002a23a0005845c310b86c1a32e1003000505e0380028b4420183e090056734cda66106 else if i<77 then if i<76 then 0x8305c3a18025703001d154020005cd000cc1429740a37a02e0a103400008004cc800178028534fe06009800804000802 else 0x1322590cb603c7438e07005a1001c64814b0034fc4e2e2e6f54e80c0df616281e81ca3c082622a0d7c7de8e414c1410 else if i<78 then 0x1c38960004b18062b08e82c99fb515837602817d0001c677ee051591a80880c30030196d5144004947004a3d0000c3 else 0x140438da0cc006042f0c04014900450d81464c0c11120f2fc840c000ac07300db0800e28174001034250b9e438c3695c
private def w79x92 (i : Nat) : Nat := if i<85 then if i<82 then if i<80 then 0x948518091035ece044baeec3c1906a183db608500001e4864281c3038083037c309d0087008bc5a04000610c2d811117 else if i<81 then 0x6608086024006671830284fdc00002a186b22c00591c01008d3806092c33d00025024706129a2b595d1a1441c270649c else 0x7190ee80804086182051d00d91888c0b07090104006006001050c63003b5fbb9e301d20b6145c1803ea401481f9100 else if i<83 then 0x17f81006714346262f7a33a84001905f122b8c097c03800315fc2d0f743fdd33400df0000f50effca664437157000cc0 else if i<84 then 0x150064801e4f5093fc03cb19a81a8028005d3fb221386c67a3a000c003000b185030c5397b033300260104bb6002998 else 0x12f018050912c27020146638a04f15001c101889fafb0c026c0701a9f1ad0329c0447210cae6c30c814f582618120c06 else if i<88 then if i<86 then 0x805906c1e147ac04a8ec0a00cf88460000c00402000c0f6bc013050a04b93000df1002b5e80f28a5df60e8001d202104 else if i<87 then 0x308ec8018f188801c019fa10005a02018a15740030c11cb2282f60c000003760c005016d189198b176f5b6de264c1f62 else 0xba814f1011603820244440c01e81c02870b03a8a3a0855e8780b9d1401001a8fdf714c93c320ffc28fd31c0c24d80405 else if i<90 then if i<89 then 0xc72f9f9481061409e800204002e00038e43a001806800c309bbc071c7d44b802106000002c8a2801fc0df784a0905012 else 0x2c20b4084000ddc8c72b02050c402812ef80a2a0e0405d00100c1cc37728e60208902284007ff06089b8005d28128880 else if i<91 then 0x18003005a05a808060101f4000664a261061449820f0125140d81020350a211400e0018000181d2d818af01c40c1003 else 0x4af02d5bb4901452fae70e000800091601d0db600b1700e2680210b6f1829ff76aa6ac11ec7aa0800038f3c908081014
private def w92x106 (i : Nat) : Nat := if i<99 then if i<95 then if i<93 then 0x9581400483d900800700754457e740030000f000100c7c21bdd045220342836360040e04a050019982064f85ae0f5f00 else if i<94 then 0xd5916b1928001b4c07258012a46000986d04182020c781c7178400d861780300154301c55278c08a0c25018607a29004 else 0xa00f10a000480834a21845b81a80450045a1fc50271401e021f42b0e89960ffc03830181098a025452500c502401c008 else if i<97 then if i<96 then 0x80000304f2abb44b800000980c37e8c180109ceaf2a1180675080d886200f00025011066058015987e04cad110a30158 else 0x8809a02207407cb3c4001144902f80080c40a1854e800468d7e14055761c80808c1ec9407e60863a4f3cbad06821a3dd else if i<98 then 0xb00d29185c70606141ba6a1890aa3c09ce08c85f9043e06000100211d2180380775701c3c1d34703009e01be32036007 else 0x4000120011f8a18020030f9c0056010006c4ac000c0275245b0c10ae08050840c00371c31f4003858c0cc96eb86c4080 else if i<102 then if i<100 then 0x1c701d625ba0ac9802600098f48045002850da7187181196001021781a2b1071785780ed01e9e5386d2203ca0303b8c6 else if i<101 then 0x2c8301c1020cfb022140afb1afbc4c008076801c0a06f3c0c342000a548000b8051362aa1f02450800084084381059a else 0x105e2301a800020003c030c094c7a240c0722400700016d6ac101502f6e0708423c1a8860708788c1800a8512509d000 else if i<104 then if i<103 then 0x180f80290303028c00c7a045817421109400c316119a6c20119692170f09460000af411edac0080002a01594b108 else 0xa00018907207328004e65fc0e10c30299147e00a1e32e10401fc0220201206b2a61825c0c01000083b084c69d88c0e39 else if i<105 then 0x252081bd69fd9ebc4010820200620835af08196321e10120181a0a00a4d188e0054c0c80187da3d0df02e8001181801 else 0x103640a0715d004130400805506085d78156632010dc006403119597d4801fbdc4a8a5175baa020075e7845868532006
private def w106x119 (i : Nat) : Nat := if i<112 then if i<109 then if i<107 then 0xe3406056d5e5930d184196060301a8100ac0d9801500001802443761c08e4200387466250000a0c00094a6103a428180 else if i<108 then 0x16a00558a082c01420024a000071b30c3102608607c410040da1e3141c061918878c04400107460208f4313007085a04 else 0x9e00a95801039403636e8787c0758001204282c7f8001038c3800a500cb5df00601c5203c69832000200140882aab17c else if i<110 then 0x5214d0a040002020450f022fd683781c0600d4b1800d4e18a066ec141baecd05a80d31f00c0c3804005b829ccc6a2d8b else if i<111 then 0x590aa08cbd151f8a8011d213f80006a00e850200a804e1c3e0304361908000402800040438201a804c0080406322c else 0x1441c53a50a8c0088c00b630830810082627e030401335c44d8a002f84c4a080100850046c02026001021f7e03605100 else if i<115 then if i<113 then 0x5469bb03ac28c07f81a0601039ee70091175025c0600016898ca1e400630e0765800841b0f8810c35000030ac3830e03 else if i<114 then 0xf801871c5f684421070a501820006114043902f1c0e38c00825a075efd8300400000572c41808020001ab01206156408 else 0x3d222010060f403188e0e0801563fa6971022184fb00a63a01f028fc3480840000405ec019d0cab98040d9d0c0150e00 else if i<117 then if i<116 then 0x4471981a4000086201b40685e1869014757a800720b50ad8008f00b061d8003800944bf41070003c0010e983d0600cc0 else 0x106d0402c38cafc0d621b800c2e1513b184ef8440030217c88fed02544015043c81c598023528e030a813583a125eae else if i<118 then 0x412860135d8201800d8441029d0f381c0ad8de5490ae8800304002340160e15f02f5f14080200301c1c0c208dd56e0c2 else 0xc2a140c0d027540bb6180e0603000aa124674000165c09b0a17e0493842aed0a805b0049a20178040787006200546176
private def w119x132 (i : Nat) : Nat := if i<125 then if i<122 then if i<120 then 0x1b048cd01b81002190608f0e22100236b4034081600a02e54180560018255004ba0400683fa00406008b40010bc5800 else if i<121 then 0x189f7e2801f006036183030401028204000a83182dc5e00d465a80301401fb836018107e172b80071c013861c040003 else 0x1e80044081050e0e04a81c07dc4c0c020546144240146dc81806c00b541d1c0a07c1849bd580c84707d523cd10d5c217 else if i<123 then 0x27620480bf09e0ec0b356904371c418561580004218181481dc04000130a1e1821c00b00090305211000a01050c0004 else if i<124 then 0x1b60c02c5a28a8d73765b1ad088a020000386001e003820a004f508380001231405021682013980c4cd0e08b4812c406 else 0x643829d96c46c00796680405725b76d87252bf3be7822e26cc39c6ec10304001b2001810c1ca01011ec91cf0ece1b032 else if i<128 then if i<126 then 0x5be02f0049b00c01ca2b8618688046305f885c25b2417d451820256280026007000caa00c40434e50806617ee3c17140 else if i<127 then 0x14f601e0602e62c2000006c01820c78bb5940a0c00043040144004b5d60562500cc05c802001801d801d180ede607343 else 0x41ca010380ca1680ff4178981480c0ee71c20061c02440b00589a6300000048430610eeda0703042c85a800b51810650 else if i<130 then if i<129 then 0x52fcb0ba4c81a05f180896d30030004bb380609ab3c07000bc8c0d400810502358002c4516eeebe7bc20783628a20aa6 else 0xa18830a00c00b05224e081c0130e28a850c0b8738618b0009ab6030d010002801ca58000c282fd4008910c09701b6003 else if i<131 then 0x1700200f905c140423095bb041aa571a828a34400699a8a5bf8f1a237628405018d75c00900084170823033022701aa1 else 0xa00f01097638002400400c031807c0183e3f52809607f5e843ae05418bf70038086004302281d40001f92c40a022e08b
private def w132x145 (i : Nat) : Nat := if i<138 then if i<135 then if i<133 then 0x30038d80571a0100f0808000e602893e828ea5426f80180e1e368680040175b48910c02821098767e061280e068e406 else if i<134 then 0x3a081fb089b04ec7703b8018740a50085848a8b098142038c20e00141185a03f72d0003c16581d0681d1e12dc70d01b8 else 0xd35f06434100998905190bef023138180786b408c0ec2842e0b430307040be01443b00e50580d8603a0754d0180b06cb else if i<136 then 0xf01ef102c3c800139c04a1902000e18a380c24002fc6f3c22f0040350784001f50f0025602007c6b000008a00610080 else if i<137 then 0xc1a16a028000c22078736e1134044409f0cbe03a019c0f65e1005e2c70a95d82418c0002283b830070d70801781c0a04 else 0x41c60050005381450f900d1cb0000203003ec104dc0aa14702878480c00783ef800837bc60010a0600179214103518 else if i<141 then if i<139 then 0xcf00146c6082e24ee60710022f03c0004cc0e6c0c5012913a30da0a05c385470128c4486680d501d8128b29c04f84a1d else if i<140 then 0x1aa917ab1cb510e30850ca7f9cc09021c0040000001001b36a026570e24ce181d86028c15c2fc04cd4fae00c13e607 else 0xc58e02407778ca8026a380230c15d840419f0c50031b01006c2c3aa98083cf002890040014400403a9d00ac80202e830 else if i<143 then if i<142 then 0x800b400110c7090e4f803e031ab007008036e224d824240ee1c6cc418800516800a101680a7e4463862081fa00408001 else 0x805f438ec034c9e100003630a0043b00020010f900b17946c1c104b1df10004825c039c0900140870f38e000281a84e4 else if i<144 then 0x20940a10006148605ff5e318ff003b07e0638002e411186d20cb06271400180040071e5f050264151d8c40098038e01 else 0xa3edc00c6040c02101003018400e432044964c85000c4402c1d0ec8dfcd81420c06000000c6c200000806c0836180
private def w145x159 (i : Nat) : Nat := if i<152 then if i<148 then if i<146 then 0x98134020600185203007a01cb0380a10100b99632000ac002f7d41edc00180c23af4634e2f1d8edb008c470288d2008 else if i<147 then 0xc002001813860012103456a09e9b9180d08003032e285076007c7ecd80f22c8259c00ad0e9c14d35003146041004d80 else 0x85a4071444310017e1c010981e7a3e080a8e08c504830060011438001741980a2a040280031777c0b0030007b9d8040 else if i<150 then if i<149 then 0xe957a6903035a28100c004c71604100826050091b0dda028a00f6861100118d008e184080003801407fb820a130c0230 else 0xba60080a028e280b00167a18a6418002086080c60a301a6eb1018806b281980461e0e5a2c32027bb2540b508f404a00 else if i<151 then 0xe7e30800086211030416ec84000048000c6020404007e18024c07c1a1bc34360e0401906683080804c302974480e600 else 0x158c0ef801a7180a0a01d00846b0771864385703b8892c9883809071178617c426a044a403d6c88906fcc6e03807c025 else if i<155 then if i<153 then 0x26833c197fc7e001010fe6f0008018cc1b8422d203c2d40112083ac061890200213469fe084012187a08c1a01c203180 else if i<154 then 0x330080226001450046010c0140008a233c420f017185c688e0945c20a02a800770001060b81bd034c40c00c8e99fb68 else 0x43868392000002814702a1b5075a59408903845c00008880802b0162e00a033a2d5801c08115dcb2205021004ba38bd8 else if i<157 then if i<156 then 0x5850020de4000c6204018c12800105438808e78148b050400294080e8f8767313c0a86800e01801870d0468c1a940c00 else 0x220061d8005906bc0040c3cb4885408c2350021838b00805c023c826a002ea8e7008010a82020c041584361426580e8 else if i<158 then 0x5000140182418016dcfa18138100007002b4603000300756f8357819880000372b4e308021080008004c6028800000 else 0x2b9f86883ff380622b831c0142504a3618200610002adc001f140100bb02009d4804a200160040b6742076a3f004098
private def w159x172 (i : Nat) : Nat := if i<165 then if i<162 then if i<160 then 0x140d40006b58047014203000040172000a24210a380b0001e22b442c6c00b80121808200c13068000a00083012cf803b else if i<161 then 0x1602059f8e48d00d78003005b18af825b03c8dcc98540207c240c60351c51c7c292000438401c0a088800ca633000340 else 0x23d0181aeda001c0200d6d90e8603f6286001a41f71d31d8102e4000f08e1f20000a6d814f80c80230307a2b004e0e30 else if i<163 then 0x1680c8c0615be381c07d00027094830800197c21d1460a3d000800c39103420734020c0d20f620526088e1816d003000 else if i<164 then 0x30170cc3060b60184f9cc08a06c235d5c08033cfd3d06181a00184110e02060003c04231b30ed1dd0ae5400b91c1100 else 0xfca09a81b405fc00c08d0218c3102a100e37400020e00183633ec32040232193c002b906810990e10114c60691b41f07 else if i<168 then if i<166 then 0x15ea08438094d40680438e05f6083c00403e7c58e6441c000389ea4300b6185486c07805491205a7082901303fc12020 else if i<167 then 0x4d10069526f87a0c0262f445018b870e0806150902118a3f004980bab1b1c0b8c3e001b8b304400022308e42c8135031 else 0x568c03c000000d01e2c050180191ac018158c0019564003b18103883800d4d3db0e12003800438005c2817a4450369a8 else if i<170 then if i<169 then 0x44e00130187120cc20b34820c6845605178d400be60e140b561040c002046e6a44281404140186100fc23910b640a3c else 0x6d8144c2cbef415d34e2860407a0300c50201b67f94c08006100670c0a091867472406001c0800c30e30300010408200 else if i<171 then 0x3823002f11c8320b64008c2780b0602700014098e1c2c6c9f0fd85c07000871f8b1000280678d2f06a0003a330730e4 else 0x2024c880d62503d681a0357e018aa8c00180128c002200fbe066d40010410009020041c40f0010680a00b01d9b010015
private def w172x185 (i : Nat) : Nat := if i<178 then if i<175 then if i<173 then 0x24083bc3c80d217e00537d43004e00600181b85c6f080aec0187834270c0028e640021848ec02b888a1703019d014187 else if i<174 then 0x41f82020505500002619ca000a23b8100b43c3060ed680051f017212a1c00038269b0800001004b43e020b1020a04002 else 0x422a820c10180f36280881a03a03aa2010070070101f5007147a180010789460124c6e002c4e06cfc8821720d04086c0 else if i<176 then 0x28bd00c3204bcd108601940b9b1ea800020b011410f1032aa8a180040280052059b0002094de00a7220d45829fc0362 else if i<177 then 0x280bc200080007c8055e16ec05635028d4002800003b1060daa1302d08c2436104b21f86802bd002c2d2d70007e31bd else 0xc004285b50055c02058e9228ac010197c904008b004010038f7103118137ca8ccd01c214ac5080b6f140cc2e00088780 else if i<181 then if i<179 then 0x81657ae000000476001a80285bd382d351a69a59d7000c02005700e52e160100c0030b58002b33091e45001207023033 else if i<180 then 0x162766880028c04ef02b4760216848589c0b273dc3643bac4b0600f84020c0a8005c002f1fd900181800006dc0428f8b else 0xc09c08d060008d8bc80067ace2520388000dff88160bb4d1f861a9745c26038185008a36200d0a1c102bc463c6c32406 else if i<183 then if i<182 then 0xb08bdde1960614400f2adc1c7c20301c5e0200000223e000402008e80cde5c62031aaa18000001141006100601448085 else 0x252110904b3001d1801c2e0a41861c022018e0570076e15001bcc3216187a0300f1709c8100010414003604015802038 else if i<184 then 0x7371a0016000030a0003e1c0005da3dd8358183ff40000009000b3d414803a8484cc0000602aac0c870810094800043a else 0x541008644f1b01e118c000046e08dc4c00061a70980026a2140d40100a20005030007c0612dbe514168724518a0040b0
private def w185x198 (i : Nat) : Nat := if i<191 then if i<188 then if i<186 then 0xb16820c41100802c1f5800e21000f3407144020a02a07e2860029a9c62122004266c66b71c0b81100800484400038028 else if i<187 then 0xe28eb8103607f050c1ee46e8647d90030941e241c00421610aa0a01092008005d00c21c20046381c00082b3638d22db3 else 0x4640c2077dc7207e381230881981eb004931000100bc07c21c0103fb841014abd84041c4400c3097a81858d6dccc0c20 else if i<189 then 0xe3010034005a000000609a11d04abe1c77c005e007660e3598600771915803da3e0607078b008713e3941102004c2080 else if i<190 then 0x1c08836d619a010000023e001a002d0d003a60621c030e00438e80190c2e018d77a1c605b3ae016c0ed8084018017580 else 0x711008c85c060d01821e010012003060e0800eb2006238064c66b80e8079e85958a80a8290400347d814bd80a2b780c0 else if i<194 then if i<192 then 0x2007a80bf285f3d5040a0110e10740127e061f0c1643a6d9e00003080052000028191a1106ac01807948d18881844100 else if i<193 then 0xd26f36180808c60400b0702ab00cb7405e36fc260700d0b8028b6594bd38701000017038606000369a30630484083050 else 0x17800603bcb7022618c816351c01408d8c34105a2ce044c30c2fc80200c00c2c0b418c030124c6a07c281981995801e3 else if i<196 then if i<195 then 0x80220c292831fdcc24c50074ba000a43b7217c012085040fbf000d31c000411c1033024a1fc20d7de08fb8036005d70 else 0x34500206d0066e1030c0760305d586170118146c2b9ff208285a223a8832031a2608001810704745a0a8004a07920626 else if i<197 then 0xc48304ba380a3401d1b8180a00143020e000367857106000001a4d78c8005800a540a00c323a003c8c0b5000202860c else 0x778042141000e078364105780c0e280a68154070040028260340eb940f18fa010040d7104201031104291e20604ee850
private def w198x212 (i : Nat) : Nat := if i<205 then if i<201 then if i<199 then 0x180680e0517003a21023f5041052871c00c0601c006071786015788c6026e2a072e00188c02c221aa7f80f161e081a00 else if i<200 then 0x2d34851720b8040a0b08e0337730014c4902eb3a03437f45e3e82704810002001c5aa4b31281c8240185c34484146000 else 0x182ca043d0271e54180dafb001ce2103020300003b60807c218013dec0c31be0c3232107413568e2503804262d2201f8 else if i<203 then if i<202 then 0x10392c00010100031404ccfd23301024029d8008088180cb2948800d40004990792b64000001fc000aec20aa800c04 else 0x9d545001a8e3750c667428d000c028380c070140200266314ba000c02068143e18d42e00608405c21e26f20d42202a1f else if i<204 then 0xfc0619d0080e8a0da2c723a863400b41950176d03aecc726f00400800f1ecf88c0018007701d9c581d0c0084a1b611 else 0x10703b7b80216e60c11b40361129141e080001f080120a0060540000502414701d213002b12e340020067300470d7072 else if i<208 then if i<206 then 0x319b08067145000008dba300b0138838c507e0369002414004d9013212fce8115000185a0004780091800000c696140 else if i<207 then 0x2c0d00e301c0610011990d400b50446e800d000cb0008412d730008050676210047baee4c80209206060a04aed141028 else 0x20428000c011bd72800024f000f751459bada88b0de0ba80000c5d00dc0620ff822f0100d126d245001405139198042 else if i<210 then if i<209 then 0x5b1b37ede102ea1fd0f90dc041203c2d8c40fdc3717b43717b54661022e4008012280d81c70000dce6826f4e6200000 else 0xa8942a05804023b7f7001b2818c210000c0180548e400c0fc70084460004310a8140f425821bd007dcae17506940a20 else if i<211 then 0x6878005c0a17005786c005eb0ac0c00d6380e00027c3c1d49c180501700010ac1f18648012b008140028033002a98285 else 0x2302812e0001478086c50d903a94080020a0e10420001b06401860040019d1
private def w0x212 (i : Nat) : Nat := if i<106 then if i<53 then if i<26 then if i<13 then w0x13 i else w13x26 i else if i<39 then w26x39 i else w39x53 i else if i<79 then if i<66 then w53x66 i else w66x79 i else if i<92 then w79x92 i else w92x106 i else if i<159 then if i<132 then if i<119 then w106x119 i else w119x132 i else if i<145 then w132x145 i else w145x159 i else if i<185 then if i<172 then w159x172 i else w172x185 i else if i<198 then w185x198 i else w198x212 i
private def word (i : Nat) : Nat := w0x212 i
private def cell (i : Nat) : Nat := (word (i/128) >>> (3*(i%128)))%8
def keep (p : Nat) : Bool :=
  (cell (0+((p*778336783)%1000000007)%9030) ^^^ cell (9030+((p*22341340)%1000000009)%9030) ^^^ cell (18060+((p*146625205)%998244353)%9030)) == p%7+1
def wheel : Nat := 5116497880918837022610

def trial (p : Nat) : Bool :=
  let g:=p.gcd wheel
  if g≤1 then false else if g<p then true else Core243Event.trialReject p

theorem trial_sound {p : Nat} (yes : trial p=true) : ¬p.Prime := by
  simp only [trial] at yes
  split at yes
  · cases yes
  · rename_i nontrivial
    split at yes
    · rename_i small
      intro prime
      have eq := (prime.dvd_iff_eq (by omega : p.gcd wheel≠1)).mp (Nat.gcd_dvd_left p wheel)
      omega
    · exact Core243Event.trialReject_sound yes

def extraWheel : Nat := 0xa9a891421dd5a3f39d171178a15bcf6503b82f90b682ba79bef31f5e13c6e28951a3df58eabd19f7c4a7acc59049c59dd6f40032ba3305868341a423e8973c33ea31bc45a1720b274fd568a8f646676f56900dae411cb0369b97f92ac8145b993ce8a07cff629b7a480c063fdffcff94c0f1a201c40f0cea2f679231cc6c0be03a2fa2c1f356b843837d9d89023e517d229a34f37ad23c7a7ab33eb286bc0a3d0ee9af51397f7cbd1

def extended (p : Nat) : Bool :=
  let g:=p.gcd extraWheel
  decide (1<g ∧ g<p)

theorem extended_sound {p : Nat} (yes : extended p=true) : ¬p.Prime := by
  obtain ⟨h1,h2⟩:=of_decide_eq_true yes
  intro prime
  have eq := (prime.dvd_iff_eq (by omega : p.gcd extraWheel≠1)).mp (Nat.gcd_dvd_left p extraWheel)
  omega
end PP77Admissibility

def excludesComposite (p : Nat) : Bool :=
  if PP77Admissibility.trial p then true else
  if PP77Admissibility.extended p then true else
  if PP77Admissibility.keep p then false else
  Core243Event.fermatReject 128 p 2 || Core243Event.fermatReject 128 p 3

theorem excludesComposite_sound {p : Nat} (h : excludesComposite p=true) : ¬p.Prime := by
  unfold excludesComposite at h
  split at h
  · exact PP77Admissibility.trial_sound (by assumption)
  · split at h
    · exact PP77Admissibility.extended_sound (by assumption)
    · split at h
      · cases h
      · rcases Bool.or_eq_true_iff.mp h with y|y
        · exact Core243Event.fermatReject_sound y
        · exact Core243Event.fermatReject_sound y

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
def multFloor (s : Node) (p : Nat) : Nat :=
  (((factors (!s.parts.isEmpty)).filter (fun k=> !parentReject (2*k*p-1))).foldr min 23)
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
  apply default_lo
  intro x hx
  have h := (List.mem_filter.mp hx).1
  cases he : (!s.parts.isEmpty) <;> simp [factors,he] at h <;> omega

private theorem mult_max (s : Node) (p : Nat) : multFloor s p ≤ 23 := default_hi _
private theorem first_le {s : Node} {p k : Nat} (mem : k∈factors (!s.parts.isEmpty))
    (h : parentReject (2*k*p-1)=false) : multFloor s p ≤ k :=
  item_hi _ (List.mem_filter.mpr ⟨mem, by simp [h]⟩)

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

end OMA.ElevenParentRapid

/-! Bounds for one edge with a certified lower bound on the height of its parent. -/
namespace PP77DeepHeight
open ElevenForest OMA.ElevenParentRapid
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

def liftHeight (p y : Nat) : Nat := 1+2*p*(y-1)/(y+2*p+1)

private theorem quotient_le (p y : Nat) : 2*p*(y-1)/(y+2*p+1) ≤ 2*p := by
  have m : y-1 ≤ y+2*p+1 := by omega
  have le := Nat.div_le_div_right (c:=y+2*p+1) (Nat.mul_le_mul_left (2*p) m)
  simpa [Nat.mul_div_cancel (2*p) (by omega : 0<y+2*p+1)] using le

theorem lift_upper (p y : Nat) : liftHeight p y ≤ 2*p+1 := by
  unfold liftHeight
  have h:=quotient_le p y
  omega

theorem lift_ge {p y : Nat} (hp : 2≤p) (hy : 2*p≤y+1) : p≤liftHeight p y := by
  have py : (p-1)*(y+2*p+1)≤2*p*(y-1) := by
    have pr : p-1+1=p := by omega
    have yr : y-1+1=y := by omega
    have h := Nat.mul_le_mul_left (p+1) hy
    nlinarith only [pr,yr,h]
  have h:=(Nat.le_div_iff_mul_le (by omega : 0<y+2*p+1)).mpr py
  unfold liftHeight
  omega

theorem lift_mono {p y z : Nat} (hy : 1≤y) (yz : y≤z) : liftHeight p y≤liftHeight p z := by
  obtain ⟨b,rfl⟩:=Nat.exists_eq_add_of_le yz
  let k:=2*p*(y-1)/(y+2*p+1)
  have h : k*(y+2*p+1) ≤ 2*p*(y-1) := Nat.div_mul_le_self _ _
  have u : k*b ≤ (2*p)*b := Nat.mul_le_mul_right b (quotient_le p y)
  have ds : y+b-1=y-1+b := by omega
  have bound : k*(y+b+2*p+1) ≤ 2*p*(y+b-1) := by
    rw [ds]; nlinarith only [h,u]
  have out:=(Nat.le_div_iff_mul_le (by omega : 0<y+b+2*p+1)).mpr bound
  exact Nat.add_le_add_left out 1

theorem lift_step {p y : Nat} (hp : 2≤p) (hy : 2*p≤y+1) :
    AW p*BW y ≤ BW (liftHeight p y) := by
  let E:=liftHeight p y
  have hE:2≤E := hp.trans (lift_ge hp hy)
  have hN : (E-1)*(y+2*p+1) ≤ 2*p*(y-1) := by
    simpa only [E,liftHeight,Nat.add_sub_cancel_left] using Nat.div_mul_le_self (2*p*(y-1)) (y+2*p+1)
  have hQ : ((E:ℚ)-1)*(y+2*p+1) ≤ 2*p*(y-1) := by
    have hh : (((E-1)*(y+2*p+1):Nat):ℚ) ≤ ((2*p*(y-1):Nat):ℚ) := by exact_mod_cast hN
    push_cast [Nat.cast_sub (show 1≤E by omega),Nat.cast_sub (show 1≤y by omega)] at hh
    exact hh
  have p0 : (0:ℚ)<p := by exact_mod_cast (show 0<p by omega)
  have q1 : (1:ℚ)<y := by exact_mod_cast (show 1<y by omega)
  have e1 : (1:ℚ)<E := by exact_mod_cast (show 1<E by omega)
  change (1+1/(p:ℚ))*(((y:ℚ)+1)/((y:ℚ)-1)) ≤ ((E:ℚ)+1)/((E:ℚ)-1)
  have ap : (1+1/(p:ℚ))=((p:ℚ)+1)/p := by field_simp
  rw [ap,div_mul_div_comm]
  apply (div_le_div_iff₀ (mul_pos p0 (by linarith)) (by linarith)).mpr
  nlinarith only [hQ]

theorem lift_solo {p y : Nat} (hp : 2≤p) (hy : 2*p≤y+1) : AW p≤BW (liftHeight p y) := by
  have positive : 0≤AW p := by unfold AW; positivity
  have b : 1≤BW y := (le_add_of_nonneg_right (by positivity : 0≤1/(y:ℚ))).trans (one_add_le_B (by omega))
  exact (le_mul_of_one_le_right positive b).trans (lift_step hp hy)
end PP77DeepHeight

namespace PP77DeepHeight
open Finset ElevenForest OMA.ElevenCensusReplay OMA.ElevenPartitionBridge OMA.ElevenReplaySound OMA.ElevenParentRapid
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
private theorem deepFactors (remaining : Bool) : ∀ k : Fin 23, k.val=0 ∨ k.val∈factors remaining ∨
    ∃c : Fin 23, 3 ≤ c.val ∧ c.val.Prime ∧ c.val ∣ k.val ∧ (c.val ≠ 3 ∨ remaining=false) := by
  cases remaining <;> decide

private theorem deepAllowed {a s S p} (r : Realizes side a s S) (hp : p∈S) :
    parentReject p=false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rcases Bool.or_eq_true_iff.mp h with fixed|bad
  · have incl : (excluded true).toFinset ⊆ (excluded side).toFinset := by cases side <;> decide
    exact Finset.disjoint_left.mp r.fixed (incl (List.mem_toFinset.mpr (List.contains_iff_mem.mp fixed))) hp
  · exact excludesComposite_sound bad (r.state.future _ hp).1


def options (remaining : Bool) (p : Nat) : List Nat :=
  ((factors remaining).map (fun k=>2*k*p-1)).filter (fun q=> !parentReject q)

theorem possible_edge {a s S r p} (st : Realizes side a s S) (en : enabled s=true)
    (hr : r∈S) (hp : p∈S) (dv : r∣p+1) :
    46*r-1≤p ∨ p∈options (!s.parts.isEmpty) r := by
  simp only [enabled,Bool.and_eq_true,List.isEmpty_iff,decide_eq_true_eq,List.all_eq_true] at en
  obtain ⟨lower,old⟩ := en
  obtain ⟨rpr,r5⟩ := st.state.future _ hr
  obtain ⟨ppr,p5⟩ := st.state.future _ hp
  have odd := Nat.odd_iff.mp (ppr.odd_of_ne_two (by omega))
  have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
  have co := (Nat.coprime_primes Nat.prime_two rpr).mpr (by omega)
  obtain ⟨k,form⟩ := co.mul_dvd_of_dvd_of_dvd even dv
  have kpos : 0  <  k := by by_contra! no; simp [Nat.eq_zero_of_le_zero no] at form
  have e : 2*k*r-1=p := by rw [mul_right_comm,←form]; omega
  by_cases kbig : 23≤k
  · left
    have h : 2*23*r≤2*k*r := Nat.mul_le_mul_right r (Nat.mul_le_mul_left 2 kbig)
    omega
  rcases deepFactors (!s.parts.isEmpty) ⟨k,by omega⟩ with zer|good|⟨c,lc,prime,dc,ternary⟩
  · exact False.elim (kpos.ne' zer)
  · right
    apply List.mem_filter.mpr
    exact ⟨List.mem_map.mpr ⟨k,good,e⟩,by simp [deepAllowed st hp]⟩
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

def cap (f : Nat → Nat) (z : Nat) : List Nat → Nat
  | [] => z
  | x::xs => min (f x) (cap f z xs)

private theorem cap_le0 (f : Nat→Nat) (z : Nat) (xs : List Nat) : cap f z xs≤z := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact (min_le_right _ _).trans ih

private theorem cap_mem (f : Nat→Nat) (z : Nat) {x : Nat} (xs : List Nat) (m : x∈xs) : cap f z xs≤f x := by
  induction xs with
  | nil => simp at m
  | cons y xs ih =>
    rcases List.mem_cons.mp m with rfl|h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih h)

private theorem cap_ge (f : Nat→Nat) (z h : Nat) (xs : List Nat) (lo : h≤z)
    (hs : ∀x∈xs,h≤f x) : h≤cap f z xs := by
  induction xs with
  | nil => exact lo
  | cons y xs ih =>
    exact le_min (hs y (by simp)) (ih fun x hx=>hs x (by simp [hx]))

private theorem cap_mono (f g : Nat→Nat) (z : Nat) (xs : List Nat)
    (h : ∀x∈xs,f x≤g x) : cap f z xs ≤ cap g z xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact min_le_min (h x (by simp)) (ih fun y hy=>h y (by simp [hy]))

private theorem options_low {r p : Nat} {rem : Bool} (h : p∈options rem r) (hr : 2≤r) : 2*r-1≤p := by
  obtain ⟨k,hk,rfl⟩:=List.mem_map.mp (List.mem_filter.mp h).1
  have k1 : 1≤k := by cases rem <;> simp [factors] at hk <;> omega
  have q := Nat.mul_le_mul_right r (Nat.mul_le_mul_left 2 k1)
  omega

def height (rem : Bool) : Nat → Nat → Nat
  | 0,p => p
  | k+1,p => liftHeight p (cap (height rem k) (46*p-1) (options rem p))

theorem height_ge (rem : Bool) (d : Nat) (p : Nat) (hp : 2≤p) : p≤height rem d p := by
  induction d generalizing p with
  | zero => rfl
  | succ k ih =>
    apply lift_ge hp
    have lo := cap_ge (height rem k) (46*p-1) (2*p-1) (options rem p) (by omega) (fun q hq=>by
      have h := options_low hq hp
      exact h.trans (ih q (by omega)))
    omega

private theorem window_ge (rem : Bool) (d p : Nat) (hp : 2≤p) :
    2*p≤cap (height rem d) (46*p-1) (options rem p)+1 := by
  have lo := cap_ge (height rem d) (46*p-1) (2*p-1) (options rem p) (by omega) (fun q hq=>by
    have z:=options_low hq hp
    exact z.trans (height_ge rem d q (by omega)))
  omega

theorem height_succ (rem : Bool) (d p : Nat) (hp : 2≤p) : height rem d p≤height rem (d+1) p := by
  induction d generalizing p with
  | zero => exact height_ge rem 1 p hp
  | succ k ih =>
    apply lift_mono
    · have low:=window_ge rem k p hp; omega
    · apply cap_mono
      intro q hq;have lo:=options_low hq hp;exact ih q (by omega)

theorem edges {a s S p q} (real : Realizes side a s S) (en : enabled s=true)
    (hp : p∈S) (hq : q∈S) (dv : p∣q+1) (d : Nat) :
    AW p * BW (height (!s.parts.isEmpty) d q) ≤ BW (height (!s.parts.isEmpty) d p) := by
  let rem:=!s.parts.isEmpty
  obtain ⟨pp,p5⟩:=real.state.future _ hp
  obtain ⟨qp,q5⟩:=real.state.future _ hq
  have p2 : 2≤p := by omega
  have q2 : 2≤q := by omega
  cases d with
  | zero =>
    change AW p * BW q ≤ BW p
    have ordering : 2*p≤q+1 := two_mul_le pp (by omega : p≠2) qp (by omega : q≠2) dv
    exact B_step p2 ordering
  | succ k =>
    let y:=cap (height rem k) (46*p-1) (options rem p)
    have wy : 2*p≤y+1 := window_ge rem k p p2
    have bound : y≤height rem (k+1) q := by
      rcases possible_edge real en hp hq dv with far|small
      · exact (cap_le0 _ _ _).trans (far.trans (height_ge _ _ _ q2))
      · exact (cap_mem _ _ _ small).trans (height_succ _ _ _ q2)
    have pos : 0≤AW p := by unfold AW; positivity
    exact (mul_le_mul_of_nonneg_left (B_anti (by omega : 2≤y) bound) pos).trans (lift_step p2 wy)

theorem solo (rem : Bool) (d p : Nat) (hp : 2≤p) : AW p≤BW (height rem d p) := by
  cases d with
  | zero => exact one_add_le_B hp
  | succ k => exact lift_solo hp (window_ge rem k p hp)

end PP77DeepHeight

namespace PP77DeepHeight
open Finset ElevenForest OMA.ElevenCensusReplay OMA.ElevenPartitionBridge OMA.ElevenReplaySound OMA.ElevenParentRapid
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

def effective (d : Nat) (s : Node) (p : Nat) :=
  if enabled s then height (!s.parts.isEmpty) d p else p

theorem effective_ge (d : Nat) (s : Node) {p : Nat} (hp : 2≤p) : p≤effective d s p := by
  unfold effective
  split
  · exact height_ge _ _ _ hp
  · exact le_rfl

theorem forest {a s S} (st : Realizes side a s S) (d : Nat) :
    (∏p∈S,AW p) ≤ ∏p∈ElevenMinimalRoots.roots S,BW (effective d s p) := by
  apply ElevenMinimalRoots.path_roots S (fun p=>BW (effective d s p)) st.state.future
  · intro r hr p hp q hq vp vq
    obtain ⟨pr,ge⟩:=st.state.future _ hr
    exact (graph st.state).2.1 p hp q hq r pr (by omega) (by omega) vp vq
  · intro p hp
    obtain ⟨pr,ge⟩:=st.state.future _ hp
    unfold effective
    split
    · exact solo _ _ _ (by omega)
    · exact one_add_le_B (p:=p) (by omega)
  · intro p hp q hq div
    change AW p * BW (effective d s q) ≤ BW (effective d s p)
    by_cases en : enabled s=true
    · simpa only [effective,en,if_true] using edges st en hp hq div d
    · simp only [effective,en,if_false]
      obtain ⟨pp,p5⟩:=st.state.future _ hp
      obtain ⟨qp,q5⟩:=st.state.future _ hq
      have low : 2*p≤q+1 := two_mul_le pp (by omega : p≠2) qp (by omega : q≠2) div
      exact B_step (by omega) low

end PP77DeepHeight

namespace PP77DeepHeight
open OMA.ElevenParentRapid

private theorem cap_start (f : Nat→Nat) (x z : Nat) (xs : List Nat) :
    cap f (min x z) xs=min x (cap f z xs) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [cap,ih,min_left_comm]

def scan (eval : Nat→Nat) (p : Nat) : List Nat → Nat → Nat
  | [], z => z
  | t::ts,z =>
    let q:=2*t*p-1
    if z≤q then scan eval p ts z else
    if parentReject q then scan eval p ts z else
    scan eval p ts (min (eval q) z)

private theorem scan_correct (f g : Nat→Nat) (p : Nat) (ts : List Nat) (z : Nat)
    (eq : ∀t∈ts, f (2*t*p-1)=g (2*t*p-1))
    (lo : ∀t∈ts, 2*t*p-1≤g (2*t*p-1)) :
    scan f p ts z = cap g z ((ts.map (fun t=>2*t*p-1)).filter (fun q=> !parentReject q)) := by
  induction ts generalizing z with
  | nil => rfl
  | cons t ts ih =>
    let q:=2*t*p-1
    have e : f q=g q := eq _ (by simp)
    have low : q≤g q := lo _ (by simp)
    have step (a : Nat) := ih a (fun k h=>eq k (by simp [h])) (fun k h=>lo k (by simp [h]))
    cases bad : parentReject q
    · simp only [List.map_cons,List.filter_cons,show parentReject (2*t*p-1)=false from bad,Bool.not_false,if_true,cap]
      change (if z≤q then scan f p ts z else if parentReject q then scan f p ts z else scan f p ts (min (f q) z))=_
      by_cases already : z≤q
      · rw [if_pos already,step,min_eq_right]
        exact (cap_le0 _ _ _).trans (already.trans low)
      · rw [if_neg already,bad]; simp only [Bool.false_eq_true,if_false,e,step,cap_start] <;> rfl
    · simp only [List.map_cons,List.filter_cons,show parentReject (2*t*p-1)=true from bad,Bool.not_true,Bool.false_eq_true,if_false]
      change (if z≤q then scan f p ts z else if parentReject q then scan f p ts z else scan f p ts (min (f q) z))=_
      simp only [bad,if_true,ite_self,step]

def efficient (rem : Bool) : Nat → Nat → Nat
  | 0,p => p
  | k+1,p => liftHeight p (scan (efficient rem k) p (factors rem) (46*p-1))

theorem efficient_eq (rem : Bool) (k p : Nat) (hp : 2≤p) : efficient rem k p=height rem k p := by
  induction k generalizing p with
  | zero => rfl
  | succ k ih =>
    unfold efficient height
    congr 1
    have low (t : Nat) (ht : t∈factors rem) : 2≤2*t*p-1 := by
      have pos : 1≤t := by cases rem <;> simp [factors] at ht <;> omega
      have h:=Nat.mul_le_mul_right p (Nat.mul_le_mul_left 2 pos)
      omega
    exact scan_correct (efficient rem k) (height rem k) p _ _
      (fun t h=>ih _ (low t h)) (fun t h=>height_ge _ _ _ (low t h))
end PP77DeepHeight

namespace PP77DeepHeight
open OMA.ElevenParentRapid OMA.ElevenCensusReplay OMA.ElevenReplaySound
open ElevenForest
namespace Memo
inductive Tree where
  | nil
  | branch (p plain ternary : Nat) (left right : Tree)

def lookup (p : Nat) : Tree → Option (Nat×Nat)
  | .nil => none
  | .branch q a b l r => if p<q then lookup p l else if q<p then lookup p r else some (a,b)

def checked : Tree → Bool
  | .nil => true
  | .branch p a b l r =>
    (a==efficient false 3 p && b==efficient true 3 p) && checked l && checked r

theorem branch_ok {p a b l r}
    (v : (a==efficient false 3 p && b==efficient true 3 p)=true)
    (hl : checked l=true) (hr : checked r=true) : checked (.branch p a b l r)=true := by
  simp only [checked,v,hl,hr,Bool.true_and]

theorem found (p : Nat) (t : Tree) (good : checked t=true) {a b} (hit : lookup p t=some (a,b)) :
    a=efficient false 3 p ∧ b=efficient true 3 p := by
  induction t with
  | nil => simp [lookup] at hit
  | branch q u v l r il ir =>
    simp only [checked,Bool.and_eq_true,beq_iff_eq] at good
    unfold lookup at hit
    split at hit
    · exact il good.1.2 hit
    · split at hit
      · exact ir good.2 hit
      · have eq : p=q := by omega
        cases eq; cases hit; exact good.1.1
def table : Tree := (.branch 3523087 4630343 4570491 (.branch 1048447 1377959 1321330 (.branch 393143 753525 753525 (.branch 113647 217824 217824 (.branch 24571 47095 47095 (.branch 127 244 215 (.branch 7 9 9 (.branch 3 6 5 .nil .nil) (.branch 31 39 39 .nil .nil)) (.branch 18047 33885 33885 (.branch 8191 10765 10765 .nil .nil) .nil)) (.branch 56767 108804 96121 (.branch 36857 65524 65524 (.branch 35327 56036 56036 .nil .nil) .nil) (.branch 94207 180564 160501 (.branch 83471 159987 159987 .nil .nil) .nil))) (.branch 253951 333764 331691 (.branch 190207 364564 324057 (.branch 141311 270847 270847 (.branch 131071 251220 251220 .nil .nil) (.branch 144383 209185 206877 .nil .nil)) (.branch 207551 397807 397807 (.branch 196583 369095 369095 .nil .nil) .nil)) (.branch 288383 457435 452612 (.branch 282577 541606 541606 (.branch 262111 344488 340036 .nil .nil) .nil) (.branch 288767 553471 553471 (.branch 288751 553440 553440 .nil .nil) .nil)))) (.branch 730111 1399380 1399380 (.branch 565247 1083391 1083391 (.branch 553471 1060820 1060820 (.branch 524221 1004757 976136 (.branch 445183 853268 853268 .nil .nil) (.branch 524287 689063 660745 .nil .nil)) (.branch 565241 1083379 1083379 (.branch 565183 1083268 1083268 .nil .nil) .nil)) (.branch 577531 759040 748350 (.branch 576703 1105348 922725 (.branch 576671 1105287 1086288 .nil .nil) .nil) (.branch 681931 1307035 1307035 (.branch 589711 650715 650715 .nil .nil) .nil))) (.branch 786431 1507327 1442226 (.branch 761623 1459778 1459778 (.branch 761087 1207242 1159752 (.branch 745231 1422802 1371225 .nil .nil) .nil) (.branch 786271 1507020 1486376 (.branch 770047 1475924 1311932 .nil .nil) .nil)) (.branch 909151 1742540 1742540 (.branch 908287 1740884 1547452 (.branch 830111 1591047 1588518 .nil .nil) .nil) (.branch 1015423 1796518 1796518 (.branch 909247 1742724 1549088 .nil .nil) .nil))))) (.branch 2282207 3620053 3477649 (.branch 1491967 2859604 2441401 (.branch 1173343 2056144 2056144 (.branch 1153531 2210935 2113788 (.branch 1117471 2141820 2141820 (.branch 1048573 2009765 1786458 .nil .nil) (.branch 1153343 2210575 2210575 .nil .nil)) (.branch 1155071 1832182 1781314 (.branch 1155061 2213867 2125313 .nil .nil) .nil)) (.branch 1363727 2613811 2509258 (.branch 1362407 2611281 2611281 (.branch 1179421 1507038 1504643 .nil .nil) .nil) (.branch 1491403 2638636 2540909 (.branch 1363847 2614041 2614041 .nil .nil) .nil))) (.branch 1816543 3481708 3094851 (.branch 1660367 3182371 2737704 (.branch 1572607 3014164 2667669 (.branch 1521983 2414180 2414180 .nil .nil) .nil) (.branch 1695467 2456425 2393600 (.branch 1694207 3247231 3247231 .nil .nil) .nil)) (.branch 2096893 4019045 3572485 (.branch 2031103 3593490 3593490 (.branch 2029567 3890004 3457781 .nil .nil) .nil) (.branch 2260967 4333521 4333521 (.branch 2259967 4331604 3850314 .nil .nil) .nil)))) (.branch 3047411 5840872 5760860 (.branch 2727727 5228144 5228144 (.branch 2610583 4574736 4574736 (.branch 2306671 4421120 4421120 (.branch 2282303 4374415 3888368 .nil .nil) (.branch 2358911 4521247 4340397 .nil .nil)) (.branch 2727407 3951519 3927466 (.branch 2613901 5009977 5009977 .nil .nil) .nil)) (.branch 3043063 5832538 5184478 (.branch 3042943 5832308 5832308 (.branch 2979967 5711604 5711604 .nil .nil) .nil) (.branch 3047167 5840404 5840404 (.branch 3044347 5834999 5024481 .nil .nil) .nil))) (.branch 3391103 6499615 5672391 (.branch 3145327 6028544 6028544 (.branch 3079627 5902619 5902619 (.branch 3047423 5840895 5840895 .nil .nil) .nil) (.branch 3389951 6497407 6497407 (.branch 3145721 6029299 5693240 .nil .nil) .nil)) (.branch 3518551 4624381 4578355 (.branch 3460217 5013228 5013228 (.branch 3460207 6632064 6632064 .nil .nil) .nil) (.branch 3519553 6745810 6745810 (.branch 3518623 6744028 6744028 .nil .nil) .nil)))))) (.branch 3153539071 5579338357 5579338357 (.branch 147848087 274268915 274268915 (.branch 18480127 35420244 35420244 (.branch 4620283 8855543 7781529 (.branch 4469951 8567407 8567407 (.branch 3636991 6970900 6970900 (.branch 3633151 6963540 6868149 .nil .nil) (.branch 4194271 7420634 7254955 .nil .nil)) (.branch 4620281 8855539 8855539 (.branch 4619441 8853929 8853929 .nil .nil) .nil)) (.branch 9239071 17708220 17708220 (.branch 6291437 12058588 12058588 (.branch 6290681 12057139 12057139 .nil .nil) .nil) (.branch 16777183 32156268 28583349 (.branch 12581357 24114268 24114268 .nil .nil) .nil))) (.branch 73924511 141688647 141688647 (.branch 33554167 64312154 55454791 (.branch 33548287 64300884 64300884 (.branch 25161727 48226644 48226644 .nil .nil) .nil) (.branch 67108351 118730160 118730160 (.branch 36962047 70843924 70843924 .nil .nil) .nil)) (.branch 100650623 188976680 188976680 (.branch 100646911 192906580 190264024 (.branch 98554111 129528260 129528260 .nil .nil) .nil) (.branch 147847807 283374964 251888857 (.branch 100663097 192937603 192937603 .nil .nil) .nil)))) (.branch 805304831 1543500927 1543500927 (.branch 402651967 771749604 681791061 (.branch 201326143 385875108 385875108 (.branch 197096191 377767700 377767700 (.branch 147848191 283375700 279493841 .nil .nil) (.branch 201325001 319343105 319343105 .nil .nil)) (.branch 402650111 771746047 771746047 (.branch 402603647 771656991 685917325 .nil .nil) .nil)) (.branch 805300003 1543491673 1543491673 (.branch 805203967 1543307604 1543307604 (.branch 536866807 1028994714 1028994714 .nil .nil) .nil) (.branch 805300211 1543492072 1543492072 (.branch 805300007 1543491681 1368297357 .nil .nil) .nil))) (.branch 1610407423 3086614228 3086614228 (.branch 1576865791 3010566076 3010566076 (.branch 1182728191 2266895700 2266895700 (.branch 1073733343 2057988908 2057988908 .nil .nil) .nil) (.branch 1610283007 3086375764 3086375764 (.branch 1577046271 2015114679 2011912850 .nil .nil) .nil)) (.branch 2147205121 4115476482 4115476482 (.branch 1610600063 3086983455 3086983455 (.branch 1610416127 2554453167 2484642025 .nil .nil) .nil) (.branch 2147483647 4116010324 4116010324 (.branch 2147477503 4115998548 4115998548 .nil .nil) .nil))))) (.branch 51539200463 98783467555 98783467555 (.branch 6442432511 10219030880 10219030880 (.branch 4294148101 8198425428 8198425428 (.branch 3220827647 5882206323 5870875711 (.branch 3154110403 6045378273 5347365981 (.branch 3153731551 5579678898 5579678898 .nil .nil) (.branch 3220676611 4115309003 4115309003 .nil .nil)) (.branch 3221219327 5109520312 5109520312 (.branch 3221200127 6173966911 6173966911 .nil .nil) .nil)) (.branch 6441271103 12345769615 12176649483 (.branch 4731168703 9068073348 9068073348 (.branch 4730212351 9066240340 9066240340 .nil .nil) .nil) (.branch 6442431487 8467195668 8467195668 (.branch 6441664507 12346523639 10927221468 .nil .nil) .nil))) (.branch 25229852671 33159234939 33159234939 (.branch 12882796543 24692026708 21948468185 (.branch 12614156287 24177132884 23170089890 (.branch 8588877823 16462015828 16462015828 .nil .nil) .nil) (.branch 12883310591 24693011967 24693011967 (.branch 12882804607 24692042164 24670626689 .nil .nil) .nil)) (.branch 25769752831 49199839387 48715423160 (.branch 25769730047 36650282733 36650282733 (.branch 25769730043 49391982583 49391982583 .nil .nil) .nil) (.branch 50465480671 89285081187 89285081187 (.branch 50456625151 96708531540 96708531540 .nil .nil) .nil)))) (.branch 274842779647 526781994324 505710714551 (.branch 137437872127 263422588244 227142830581 (.branch 103058112511 182333583674 182333583674 (.branch 68718952447 131711325524 131711325524 (.branch 51539607551 98784247807 98784247807 .nil .nil) (.branch 100931600383 176870614005 176706996415 .nil .nil)) (.branch 137422045183 240815774416 240815774416 (.branch 103078428671 197566988287 197566988287 .nil .nil) .nil)) (.branch 206156857343 387070017869 387070017869 (.branch 206156853887 395133969951 395133969951 (.branch 206116487167 395056600404 395056600404 .nil .nil) .nil) (.branch 206158430111 395136991047 395136991047 (.branch 206157807103 395135796948 395135796948 .nil .nil) .nil))) (.branch 2199006445567 4214762354004 4214762354004 (.branch 824633720831 1580547964927 1580547964927 (.branch 412316045311 790272420180 758661523373 (.branch 412249747423 790145349228 790145349228 .nil .nil) .nil) (.branch 1614905606143 3095235745108 3093445556707 (.branch 1099503239167 2107381208404 2107381208404 .nil .nil) .nil)) (.branch 26388279066623 50577534877695 44957808780173 (.branch 8796067856383 16859130058068 16859130058068 (.branch 3298534881791 6322191856767 6322191856767 .nil .nil) .nil) (.branch 2305843009213693951 4419532434326246740 4358990894129996784 (.branch 70359751589887 134856190547284 134856190547284 .nil .nil) .nil)))))))
set_option maxRecDepth 60000 in
set_option maxHeartbeats 100000000 in
theorem correct : checked table=true := by decide +kernel
end Memo

def fast (s : Node) (p : Nat) : Nat :=
  if enabled s then
    if p<2 then effective 3 s p else
    match Memo.lookup p Memo.table with
    | none => efficient (!s.parts.isEmpty) 3 p
    | some (u,v) => if s.parts.isEmpty then u else v
  else p

theorem fast_eq (s : Node) (p : Nat) : fast s p=effective 3 s p := by
  unfold fast
  by_cases e : enabled s=true
  · rw [if_pos e]
    by_cases h : p<2
    · rw [if_pos h]
    · rw [if_neg h]; unfold effective; rw [if_pos e]
      cases z : Memo.lookup p Memo.table with
      | none => exact efficient_eq _ _ _ (by omega)
      | some ab =>
        obtain ⟨u,v⟩:=ab
        obtain ⟨hu,hv⟩:=Memo.found p _ Memo.correct z
        cases empt : s.parts.isEmpty <;> simp [hu,hv,efficient_eq _ _ _ (by omega : 2≤p)]
  · rw [if_neg e]; simp [effective,e]

theorem fast_ge (s : Node) {p : Nat} (hp : 2≤p) : p≤fast s p := by
  rw [fast_eq]; exact effective_ge _ _ hp

theorem fast_forest {a s S} (st : Realizes side a s S) :
    (∏p∈S,AW p) ≤ ∏p∈ElevenMinimalRoots.roots S,BW (fast s p) := by
  simpa only [fast_eq] using forest st 3
end PP77DeepHeight

namespace OMA.ElevenParentRapid
open Finset ElevenForest ElevenPartitionBridge ElevenCensusReplay ElevenReplayCap ElevenReplaySound
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
set_option maxHeartbeats 1000000 in
theorem owned_forest {a s S} (st : Realizes side a s S) (F : Nat→Nat) (smooth mers : ℚ)
    (hf : ∀r∈s.openPrimes.toFinset, 2 ≤ F r)
    (charge : ∀p∈ElevenMinimalRoots.roots S,(used p).Nonempty →
      ∃r∈used p,F r ≤ PP77DeepHeight.fast s p)
    (hsmooth : ∀R⊆S,(∀p∈R,3∣p+1 ∧ ∃k j:Nat,p+1=2^k*3^j)→(∏p∈R,BW (PP77DeepHeight.fast s p)) ≤ smooth)
    (hmers : ∀R⊆S,(∀p∈R,∃k:Nat,p+1=2^k)→(∏p∈R,BW (PP77DeepHeight.fast s p)) ≤ mers) :
    (∏p∈S,AW p)  ≤  (∏r∈s.openPrimes.toFinset,BW (F r))*(smooth*mers) := by
  classical
  let roots:=ElevenMinimalRoots.roots S
  let A:=roots.filter (fun p=>(used p).Nonempty)
  let E:=roots.filter (fun p=>¬(used p).Nonempty)
  let E3:=E.filter (fun p=>3∣p+1)
  let EM:=E.filter (fun p=>¬3∣p+1)
  let wt:=fun p=>BW (PP77DeepHeight.fast s p)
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
    exact (show 2 ≤ p by omega).trans (PP77DeepHeight.fast_ge s (by omega))
  have effle {p} (h : p∈S) : wt p ≤ BW p := by
    have p5:=(st.state.future _ h).2
    exact B_anti (by omega : 2 ≤ p) (PP77DeepHeight.fast_ge s (by omega))
  have e_bound : (∏p∈E,wt p)  ≤  smooth*mers := by
    have decomp := (Finset.prod_filter_mul_prod_filter_not E (fun p=>3∣p+1) wt).symm
    change (∏p∈E,wt p)=(∏p∈E3,wt p)*(∏p∈EM,wt p) at decomp
    rw [decomp]
    have le3 := bound3
    have leM := boundM
    exact mul_le_mul le3 leM (Finset.prod_nonneg fun p hp=>effnonneg (emsub hp))
      ((Finset.prod_nonneg fun p hp=>effnonneg (e3sub hp)).trans le3)
  have assign : ∀p∈A,∃r∈used p,F r ≤ PP77DeepHeight.fast s p := fun p h=>
    charge p (mem_filter.mp h).1 (mem_filter.mp h).2
  let g:=fun p=>if h:p∈A then (assign p h).choose else 0
  have info (p) (hp : p∈A) : g p∈used p ∧ F (g p) ≤ PP77DeepHeight.fast s p := by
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
  have first := PP77DeepHeight.fast_forest st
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
    (∏p∈R,ElevenForest.BW (PP77DeepHeight.fast s p)) ≤
      (∏p∈mValues.toFinset.filter (fun p=>L≤p),ElevenForest.BW (PP77DeepHeight.fast s p)) * ((2^60 : ℚ)/(2^60-1)) := by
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
  have small : (∏p∈S,ElevenForest.BW (PP77DeepHeight.fast s p)) ≤
      ∏p∈mValues.toFinset.filter (fun p=>L≤p), ElevenForest.BW (PP77DeepHeight.fast s p) := by
    apply Finset.prod_le_prod_of_subset_of_one_le sub
    · intro p hp
      have h:= (prime p (ss hp)).two_le
      exact zero_le_one.trans (one_le_weight (h.trans (PP77DeepHeight.fast_ge s h)))
    · intro p hp _
      have h:=mValues_ge _ (List.mem_toFinset.mp (Finset.mem_filter.mp hp).1)
      exact one_le_weight (h.trans (PP77DeepHeight.fast_ge s h))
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
  have large : (∏p∈Q,ElevenForest.BW (PP77DeepHeight.fast s p)) ≤ ((2^60 : ℚ)/(2^60-1)) := by
    apply le_trans _ tail
    apply Finset.prod_le_prod
    · intro p hp
      have h := (prime p (qs hp)).two_le
      exact zero_le_one.trans (one_le_weight (h.trans (PP77DeepHeight.fast_ge s h)))
    · intro p hp
      have h := (prime p (qs hp)).two_le
      exact B_anti h (PP77DeepHeight.fast_ge s h)
  rw [←Finset.prod_filter_mul_prod_filter_not R (fun p=>p<2^62-1) (fun p=>ElevenForest.BW (PP77DeepHeight.fast s p))]
  apply mul_le_mul small large
  · apply Finset.prod_nonneg
    intro p hp
    have h := (prime p (qs hp)).two_le
    exact zero_le_one.trans (one_le_weight (h.trans (PP77DeepHeight.fast_ge s h)))
  · apply Finset.prod_nonneg
    intro p hp
    have h:=mValues_ge _ (List.mem_toFinset.mp (Finset.mem_filter.mp hp).1)
    exact zero_le_one.trans (one_le_weight (h.trans (PP77DeepHeight.fast_ge s h)))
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
  ps.foldl (fun v p=>includePath v (PP77DeepHeight.fast s p)) ⟨2^60,2^60-1⟩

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
    (∏p∈R,ElevenForest.BW (PP77DeepHeight.fast s p)) ≤ val (tail s L) := by
  unfold tail
  split
  · rename_i h
    change _ ≤ (Core243Large.mtDynamic (L-1)).val
    apply le_trans _ (Core243Large.mersenne_dynamic (L-1) R prime shape (fun p hp=>by have := least p hp; omega))
    apply Finset.prod_le_prod
    · intro p hp; exact zero_le_one.trans (one_le_weight ((prime p hp).two_le.trans (PP77DeepHeight.fast_ge _ (prime p hp).two_le)))
    · intro p hp; exact B_anti (prime p hp).two_le (PP77DeepHeight.fast_ge _ (prime p hp).two_le)
  · unfold finiteTail
    let xs:=Core243Large.mValues.filter (fun p=>decide (L≤p))
    change _ ≤ OMA.ElevenReplayCap.val (xs.foldl (fun v p=>includePath v (PP77DeepHeight.fast s p)) ⟨2^60,2^60-1⟩)
    rw [fold_value xs _ (fun p=>ElevenForest.BW (PP77DeepHeight.fast s p)) (by
      intro v p hp
      have gt:=mValues_ge p (List.mem_filter.mp hp).1
      exact path_value _ ((show 1≤p by omega).trans (PP77DeepHeight.fast_ge s gt)))]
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
    let hs:=heights F (PP77DeepHeight.fast s) keys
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
        (heights (max (C+1) (2*3^j-1)) (PP77DeepHeight.fast s) (OMA.ElevenCensusReplay.smoothList ps s.openPrimes j)) := by
  let b:=s.parts.count j
  let F:=max (C+1) (2*3^j-1)
  let ks:=OMA.ElevenCensusReplay.smoothList ps s.openPrimes j
  let hs:=heights F (PP77DeepHeight.fast s) ks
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
      exact path_value a ((show 1≤2 by decide).trans (le_min f2 (lo.trans (PP77DeepHeight.fast_ge s lo)))))]
    rw [List.map_replicate,List.prod_replicate,mul_assoc,cap_take]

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
  let rs:=ps.map (fun p=>(spent s p,PP77DeepHeight.fast s p))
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
    P.any (fun (r,L)=>(p+1)%r==0 && L ≤ PP77DeepHeight.fast s p))

def upper (s : Node) (ps : List Nat) (first C : Nat) (P : Prices) : Ratio :=
  let start:=P.foldl (fun v x=>includePath v x.2) (PP77RootHeight.tail s first)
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
        (PP77RootHeight.heights (ElevenRemainingWeight.smoothFloor C j) (PP77DeepHeight.fast s) (ElevenRemainingWeight.smoothList ((x::xs).map (tag s)) j)))*val (PP77RootHeight.tail s x)) := by
  let vs:=x::xs
  let rs:=vs.map (tag s)
  have bounds (p : Nat) (hp : p∈vs) : 2 ≤ p ∧ p ≤ C := cat.bounds _ (List.mem_map_of_mem (f:=tag s) hp)
  have hh := bounds x (by simp [vs])
  let sm:=fun j=>rootCap (ElevenRemainingWeight.smoothFloor C j) (ElevenPartitionBridge.count S j)
    (PP77RootHeight.heights (ElevenRemainingWeight.smoothFloor C j) (PP77DeepHeight.fast s) (ElevenRemainingWeight.smoothList rs j))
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
      ∃t∈used p,F t ≤ PP77DeepHeight.fast s p := by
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
      have ck : (p+1)%u.1=0 ∧ u.2 ≤ PP77DeepHeight.fast s p := by simpa using check
      have ho : u.1∈s.openPrimes.toFinset := List.mem_toFinset.mpr (rep ▸ List.mem_map.mpr ⟨u,hu,rfl⟩)
      obtain ⟨prime,gt⟩:=r.state.old _ ho
      exact ⟨u.1,used_iff.mpr ⟨prime,by omega,by omega,Nat.dvd_of_mod_eq_zero ck.1⟩,
        (desc _ hu).trans_le ck.2⟩
    · have eq := desc _ hw
      have large:= (r.state.future _ mem).2
      have ef:=PP77DeepHeight.fast_ge s (p:=p) (by omega)
      exact ⟨t,ht,by rw [←wt,desc _ hw]; have h:=(pos _ hw).2; omega⟩
  have hh:=cat.bounds (tag s x) (List.mem_map.mpr ⟨x,by simp,rfl⟩)
  have lo := ElevenRemainingWeight.first_lower r.state cat within
  rw [rapid_upper_value r cat P F rep desc (fun _ h=>(pos _ h).1)]
  apply owned_forest r F _ _ lower (fun _ hp use=>ch hp use)
  · intro R sub sm
    exact PP77RootHeight.shifted_smooth r.state cat (by omega)
      (bounded_cost (r.state.total.le.trans r.small)) sub sm (PP77DeepHeight.fast s) (fun _ hp=>PP77DeepHeight.fast_ge s hp)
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



/-! Bound all dyadic rows formed by adjoining any subset of later prime suppliers. -/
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

private def B0 : Cache := (row 191 57 [] (row 127 58 [25] .nil (row 141 29 [1,2,7,10,11,13] .nil (leaf 183 24 [4,11,22]))) (row 1151 51 [2,10] (row 573 36 [3,6,14,32,35] (row 381 39 [1,2,7,9,11,17,21,27] (leaf 219 32 [7]) .nil) (row 1097 33 [4,6,10,14,16] (leaf 863 35 [4,24]) .nil)) (row 3431 38 [2] (row 2867 51 [2,6,14,18,20,32,48] .nil (leaf 2927 36 [4,32])) (row 4583 48 [4,6,12,20,42] (leaf 4453 37 [7,35]) .nil))))
private def B1 : Cache := (row 73 59 [7,11,19] (row 47 59 [4,14] (row 1 59 [1,2,3,5,7,13,17,19,31] .nil (leaf 3 46 [1,2,3,4,6,7,11,18,34,38,43])) (leaf 61 56 [3,5,9,13,17,19,25,39])) B0)
private def B2 : Cache := (row 9271 40 [1,3,15,31,37] (row 7747 42 [1,13,37] (row 6143 48 [2,8,12,14,38,42] (row 5969 46 [28,36] .nil (leaf 6091 23 [5,11,19,23])) .nil) (row 8191 57 [1,5,7,37,41] .nil (row 8977 45 [] (leaf 8601 14 [2]) .nil))) (row 13943 45 [4,6,12,18,38,42] (row 11651 42 [] (row 9343 42 [15] .nil (leaf 11467 38 [])) (row 13723 34 [] (leaf 13163 31 [8,10,14,16,24,26]) (row 13809 28 [1,5,9,11,12,13,19] (leaf 13751 25 [18]) .nil))) (row 16381 48 [11,43,47] (leaf 15493 47 [7]) (row 17551 36 [3,7,13,19] .nil (leaf 17907 12 [])))))
private def B3 : Cache := (row 24257 48 [4,12,34] (leaf 18541 38 [7,9,13,15,17,23,27,29,37]) (row 31231 42 [] (row 24571 40 [5,23,35] .nil (row 26931 17 [1,3,6] (leaf 24573 18 [3,16]) (row 28029 16 [5,7] (leaf 27617 28 [6,22,28]) .nil))) (row 48767 43 [6,26,40] (row 36671 41 [2,14,22,30] (leaf 34953 15 [10]) .nil) (row 53861 28 [2] (leaf 51559 28 [5,15]) .nil))))
private def B4 : Cache := (row 54097 42 [1,17,37] B3 (row 74167 41 [13,21] (row 70211 39 [2,10,26] (leaf 70207 42 []) (row 73327 35 [] (leaf 72771 29 [3,6,9,13,19]) .nil)) (row 108193 43 [] (row 84023 34 [18] .nil (leaf 106871 25 [])) .nil)))
private def B5 : Cache := (row 131071 48 [5,9,19,23,45] B4 (row 146177 38 [2,8,10,16,18,22,32] (row 144383 40 [2,8,10,22,38] (row 140407 31 [5] (row 139319 26 [4,12] (leaf 137569 26 [7,9,15,17]) .nil) .nil) .nil) (leaf 146683 25 [3,7,15,19])))
private def B6 : Cache := (row 18047 42 [4,10,16,22,26,28,40] B2 B5)
private def B7 : Cache := (row 4603 58 [] B1 B6)
private def B8 : Cache := (row 216341 45 [2,22,34] (row 183487 38 [1,9,17,21] (leaf 164833 27 [3,11]) (row 196583 32 [4,12,24] (row 195071 31 [6,22] (leaf 194911 24 [7]) .nil) (row 215401 33 [] (row 209291 25 [] .nil (leaf 209527 25 [1,9,13])) (row 215447 26 [14] (leaf 215443 27 []) .nil)))) (row 219841 40 [3,13,23,35] .nil (leaf 222501 21 [1,2,3,5,9,13,21])))
private def B9 : Cache := (row 223087 44 [9,17] B8 (row 262111 44 [1,21,31] .nil (leaf 279563 34 [12])))
private def B10 : Cache := (row 366973 46 [7,23,31] (row 293311 34 [9,21,29] (row 288721 32 [5] (leaf 280843 43 [23]) (row 288751 39 [35] .nil (leaf 288767 42 [12,22,28,36,40]))) (row 336019 46 [11,25,27] (leaf 334559 32 []) (leaf 364109 30 [8,12]))) (row 388111 38 [1,3,9,11,15,29] (row 384977 40 [8,12,16,24] (row 374723 32 [6,12,18,24] (leaf 371729 21 [4]) (leaf 374783 31 [4,6,22])) .nil) (row 435737 27 [2,4,22] (row 393213 20 [10,18,19] (leaf 393143 21 []) (leaf 421241 30 [10])) (leaf 439121 31 [2,18]))))
private def B11 : Cache := (row 280783 35 [15,35] B9 B10)
private def B12 : Cache := (row 584581 37 [21,29] (row 569983 33 [31] (row 547597 31 [13] .nil (row 565531 30 [] (row 550461 9 [1,6] .nil (leaf 559057 23 [1])) (leaf 569923 26 []))) (row 582041 41 [22] (leaf 577531 32 [1,29]) (leaf 582167 27 [16]))) (row 597943 34 [] (leaf 584707 30 []) (row 655321 25 [9,15] (row 649023 17 [2,3,8,11] (leaf 618661 22 [11,19]) .nil) (row 728171 30 [2,26,30] .nil (leaf 743711 28 [14])))))
private def B13 : Cache := (row 524287 47 [1,5,29] (row 499711 44 [7,27,31,33] (row 448439 35 [12,16] (leaf 445001 33 [2,6]) (row 499651 32 [13,17,25,27,29] (leaf 448509 24 [8,9,23]) .nil)) (leaf 524221 47 [19,27])) B12)
private def B14 : Cache := (row 441887 46 [4,8,12,20,26,38] B11 B13)
private def B15 : Cache := (row 999241 33 [5,9] (row 879173 37 [10] (row 865363 37 [] (row 842349 10 [] (row 837103 26 [11,19] (leaf 824897 25 [22]) .nil) (row 850523 30 [28] (leaf 842483 20 [2,4,10]) .nil)) .nil) (row 892351 37 [7,33] (leaf 890003 28 [4,6,10]) .nil)) (row 1048447 45 [1,13,17] (row 1040257 34 [17] (leaf 1008057 20 [8,14]) .nil) .nil))
private def B16 : Cache := (row 786431 45 [] (row 770047 40 [17,21] .nil (row 776221 42 [7,9,27,33,37] .nil (row 780161 34 [2,6,30] .nil (row 786271 37 [11,17,25] (leaf 780287 30 [8,18]) (leaf 786333 18 [7,15]))))) B15)
private def B17 : Cache := (row 1572607 45 [13] (row 1479677 35 [] (row 1195813 33 [7,23] .nil (row 1467857 23 [14,18,20] (row 1456309 19 [1] (leaf 1292593 30 [23]) .nil) .nil)) (row 1564481 41 [22] (leaf 1499133 18 [10]) .nil)) (row 1742821 21 [1,9] (row 1572861 15 [1,9,11] (leaf 1572663 27 [20,22,26]) (leaf 1671701 21 [6])) (row 1756483 31 [23] (leaf 1753743 17 [8,15]) .nil)))
private def B18 : Cache := (row 1186561 31 [13,17,23,25] (row 1178623 44 [19,23] (row 1155071 25 [2] (row 1140079 35 [33] (row 1130989 29 [3,5] (row 1100921 33 [2,10,30] (leaf 1100919 24 [13]) .nil) .nil) (row 1155061 32 [7] (leaf 1154837 30 [12,18,28]) .nil)) (row 1173313 33 [7] (leaf 1164333 9 [4]) (leaf 1173463 24 []))) .nil) B17)
private def B19 : Cache := (row 2096893 43 [] (row 1983103 40 [] (row 1770761 33 [30] .nil (row 1784513 35 [18,24] .nil (leaf 1793683 20 [3,11]))) (leaf 2080387 37 [5,13])) (row 2310141 19 [1,5] (row 2279863 24 [3,23] (row 2246527 30 [1,5,9,13] (leaf 2190197 31 [12]) .nil) (row 2292049 26 [3,15] (leaf 2291969 24 [8]) .nil)) (row 2373247 30 [1] (leaf 2328663 16 [4,8]) (row 2596089 14 [3,4,5,8,9] (leaf 2514133 20 []) .nil))))
private def B20 : Cache := (row 3299729 37 [12] (row 3128771 33 [] (leaf 3121087 28 []) (row 3145719 20 [1,11,13] (row 3145341 20 [1,7,18] (leaf 3145327 36 [9]) .nil) (leaf 3145721 31 [6,30]))) (row 3485849 29 [] (row 3352241 27 [2,18] (leaf 3299917 29 [1,25,29]) (row 3446369 24 [4,20] (leaf 3369727 27 []) (leaf 3446977 26 [9]))) (row 3949081 26 [] (row 3541331 26 [] .nil (leaf 3559991 36 [10])) (leaf 3966337 25 [9]))))
private def B21 : Cache := (row 3120643 33 [] (row 3104887 42 [1] (row 2974787 20 [6,8,18] (row 2912683 31 [] (row 2621093 25 [6,8,10] .nil (leaf 2637519 17 [4,11,15])) (leaf 2959163 39 [12])) (leaf 3079627 42 [])) (leaf 3120517 26 [1])) B20)
private def B22 : Cache := (row 2596091 28 [] B19 B21)
private def B23 : Cache := (row 1758727 35 [29] B18 B22)
private def B24 : Cache := (row 1048573 49 [11,23] B16 B23)
private def B25 : Cache := (row 769907 39 [2,8,12,14,16,20,34,38] B14 B24)
private def B26 : Cache := (row 149503 53 [23] B7 B25)
private def B27 : Cache := (row 4693061 27 [18] (row 4524187 28 [] (row 4493023 29 [7] (leaf 4472947 24 []) .nil) (row 4657217 30 [2,26] (row 4620281 33 [] .nil (leaf 4620283 22 [])) (leaf 4657343 25 [2,6,12,18]))) (row 5275033 32 [] (row 5192183 32 [24] (row 4746493 27 [7] .nil (leaf 5125111 23 [5,11])) .nil) (row 5965121 35 [] (leaf 5352871 27 [9,11,19]) (leaf 5996527 25 [5,9,21]))))
private def B28 : Cache := (row 6160337 39 [8] B27 (row 6209773 36 [15] .nil (row 6599773 30 [19] (row 6291437 30 [6,10,18] (leaf 6290681 28 [26]) .nil) (leaf 6840347 21 [4,8,12,18]))))
private def B29 : Cache := (row 6870319 32 [5,13] B28 (row 7070191 39 [1,7,15,25] (leaf 7026641 39 []) (row 7120031 31 [22] (row 7070593 36 [3,7,23,27] (leaf 7070207 35 [8]) .nil) (row 7995331 37 [5,23,35] (leaf 7898089 30 [17]) .nil))))
private def B30 : Cache := (row 9568183 40 [] (row 9119683 38 [3,7,11] (row 8916797 32 [4,8] (row 8916289 20 [11] (leaf 8807363 23 [4]) .nil) .nil) (row 9314497 26 [1] (row 9312529 25 [] (row 9239071 27 [9] (leaf 9168337 22 [5]) .nil) .nil) (row 9427841 30 [] (leaf 9388031 32 []) (leaf 9492991 32 [15,23])))) (row 10753793 26 [] (row 10485089 35 [24] (leaf 10332527 35 [12,18]) (row 10539959 28 [] .nil (leaf 10670921 22 []))) (row 12319217 34 [8] .nil (row 12484543 31 [] .nil (leaf 12581357 25 [20])))))
private def B31 : Cache := (row 15795173 24 [16,18] (row 13740511 30 [17] (row 13394551 31 [1,9] (row 13198517 19 [] (leaf 13196801 30 [18]) (leaf 13199621 27 [14])) (row 13410301 32 [3,13,27] (leaf 13409537 21 [2]) (leaf 13608307 25 [9]))) (row 14165897 33 [2,6] (row 14140381 33 [1,3] (leaf 13785617 26 [6,8,10]) .nil) (leaf 15792893 21 [2]))) (row 16048393 21 [3,11] (row 15990781 36 [] (leaf 15988771 29 []) .nil) (leaf 16646017 29 [1,9])))
private def B32 : Cache := (row 12582813 10 [7,8] B30 B31)
private def B33 : Cache := (row 7995391 40 [1,5,11,19,21] B29 B32)
private def B34 : Cache := (row 18986881 36 [3] (row 18628867 24 [] (row 18241217 26 [4] (row 17832443 28 [16,24] (row 17611981 24 [15] .nil (leaf 17614787 27 [16])) .nil) (row 18336641 27 [22] .nil (leaf 18480127 27 []))) (row 18854531 37 [10,14] (leaf 18771967 30 [5,9]) .nil)) (row 20664863 29 [6] (row 19134103 29 [7] .nil (row 20501539 25 [1,9] (leaf 20497159 23 [3,17]) .nil)) (row 20768711 24 [] (leaf 20768689 26 [5,9]) (row 21411703 22 [15] (row 21076633 20 [] .nil (leaf 21078823 26 [19])) .nil))))
private def B35 : Cache := (row 24641489 38 [] (row 23674771 23 [7,23] (row 23486417 35 [2,18] (leaf 23483597 22 [12,14]) .nil) (row 24638387 34 [32] (leaf 23982271 22 [1,9,17]) .nil)) (row 25161727 38 [] (row 25034561 38 [18] (leaf 24966041 25 []) .nil) (row 26789029 39 [] .nil (row 26817737 24 [] (row 26789101 32 [15,19] .nil (leaf 26789201 27 [6,18])) (row 27354779 25 [8] (leaf 26955107 21 [18]) (leaf 27475307 19 [2,6,8,10,18]))))))
private def B36 : Cache := (row 23302849 28 [3,9] B34 B35)
private def B37 : Cache := (row 28555073 33 [10,14,22] (row 28281221 20 [2] (row 28280761 30 [1,3,5,7,21,29] (row 27919807 31 [5,17] (leaf 27577153 32 [3]) (leaf 28103321 20 [10])) (leaf 28280831 35 [6,34])) (row 28332049 36 [11,17,21,33] .nil (leaf 28332103 26 [3,19]))) (row 31981567 38 [] (row 31981507 27 [5] (row 31977481 28 [5,11,23] (leaf 31975711 35 [7,19,29,33]) .nil) .nil) (leaf 32257751 25 [])))
private def B38 : Cache := (row 33288097 35 [] B37 (row 33554167 39 [5] (row 33548287 38 [37] (leaf 33292033 36 [23]) .nil) (leaf 35046017 21 [])))
private def B39 : Cache := (row 27481229 25 [] B36 B38)
private def B40 : Cache := (row 16777183 41 [] B33 B39)
private def B41 : Cache := (row 36482387 28 [6] (row 36478903 26 [11] (row 35667061 21 [1,7,9] (row 35659441 21 [5,11] (leaf 35504501 27 [2]) .nil) (row 35946881 19 [6,10] .nil (leaf 36191647 27 [9,13]))) .nil) (row 36962257 38 [] (row 36954737 18 [14] (row 36667567 25 [5,21] .nil (leaf 36673409 25 [])) (leaf 36962047 31 [])) (row 37258607 41 [8,14,38] (leaf 37250497 23 []) (row 37421311 33 [5] (leaf 37258751 21 []) (leaf 37539353 23 [2,4,20])))))
private def B42 : Cache := (row 37703173 45 [15,23] B41 (row 38273023 37 [19,23] (row 38272951 36 [5,7,15,21,25,27,33] (leaf 38268133 30 []) .nil) (row 41537423 26 [2,12] (leaf 41321131 23 [9,15,23]) (row 42200303 26 [14] (row 41940497 19 [14] .nil (leaf 42159763 26 [3,19])) (leaf 42674413 27 [])))))
private def B43 : Cache := (row 50331549 22 [1,16] (row 50063201 37 [18] (row 49930303 37 [] .nil (leaf 49938431 26 [])) (leaf 50317313 23 [])) (row 55395281 34 [18] (row 53629553 25 [2,6] (row 52787143 22 [15] .nil (leaf 53156483 24 [16])) (row 55151441 23 [6,22] (leaf 55141903 25 []) (leaf 55154497 34 [1,5,13]))) (row 56119649 27 [4] (leaf 55768367 18 [2,8,14]) (leaf 56203211 24 []))))
private def B44 : Cache := (row 49282931 36 [18] (row 46972867 28 [9] (row 46972543 33 [7] (row 46605571 36 [3,5,13,15,17] .nil (leaf 46964327 24 [6,18])) .nil) (row 49277009 39 [] (row 47349481 26 [15] (leaf 46972927 29 [25]) (row 47972291 28 [6] (leaf 47589821 24 [2]) (leaf 48892079 22 [8]))) .nil)) B43)
private def B45 : Cache := (row 43005829 28 [1,3] B42 B44)
private def B46 : Cache := (row 57110527 26 [13] (row 56564743 32 [] (row 56561521 32 [9] .nil (leaf 56561663 31 [12,26])) (row 56664133 24 [11,23] (leaf 56663587 27 [1,13]) (leaf 56951753 28 [2,4]))) (row 63463423 32 [3,15,31] (row 63463297 29 [21] (row 57409463 28 [2,8,12] .nil (leaf 63171499 26 [7,13])) .nil) (row 63962953 28 [3] (leaf 63955267 36 []) .nil)))
private def B47 : Cache := (row 63963007 34 [1,5,21,29] B46 (row 66576067 39 [5] (row 64179629 29 [12] .nil (leaf 66572383 26 [])) .nil))
private def B48 : Cache := (row 76528513 21 [3,19] (row 73912529 29 [] (row 72957463 32 [] (row 71896003 25 [3] (leaf 71572093 23 []) (row 72387841 17 [5] (leaf 71896063 31 [11,19]) .nil)) (row 73530607 26 [5] (leaf 73346437 19 [17]) .nil)) (leaf 73924511 31 [6,22,26])) (row 76545829 39 [3,15,19,29] (leaf 76536631 32 [9]) (row 82660169 30 [] .nil (row 83074847 25 [6] .nil (leaf 83872111 23 [])))))
private def B49 : Cache := (row 70091843 36 [14,16,24] (row 67108351 38 [3,15] .nil (leaf 69544819 23 [])) B48)
private def B50 : Cache := (row 66584449 39 [23] B47 B49)
private def B51 : Cache := (row 56213431 28 [1,11] B45 B50)
private def B52 : Cache := (row 97795969 31 [1,7,15] (row 93211903 29 [11] (row 86039479 34 [1,17] (row 85366217 24 [2,6] (leaf 84400417 35 [1,13]) (leaf 85651849 27 [3,13,19])) .nil) (row 95444801 25 [] (row 93945667 29 [5,21] (leaf 93945343 38 [15]) (leaf 95173499 27 [])) (row 97778189 32 [] (leaf 95929027 26 [1,9,17,21]) .nil))) (row 99356287 33 [33] (row 98554111 28 [1,5,9] (leaf 98553971 24 [14,22]) .nil) (row 99356671 31 [7,25] .nil (row 99876737 27 [] (leaf 99856417 17 []) .nil))))
private def B53 : Cache := (row 113328577 25 [] (row 113123071 37 [5,7,9] (row 112426861 33 [1,5,25] (row 111679037 19 [] .nil (leaf 112405093 21 [3,15])) (leaf 113123047 33 [1,13])) (row 113123327 27 [] .nil (leaf 113327173 27 []))) (row 114220543 37 [3] .nil (row 114800311 31 [1,17,19,27] (leaf 114220927 29 [9]) (row 126903607 23 [17] (leaf 114818303 29 [4,8]) (leaf 127910473 25 [7])))))
private def B54 : Cache := (row 111654971 28 [14] (row 100628483 31 [14,18,20,26] (leaf 100138817 36 [12,16,22]) (row 100646911 38 [7,31] .nil (row 107282347 23 [5] (row 100663097 25 [8,12] (row 100650623 25 [4,6,18] .nil (leaf 100662501 9 [1,3])) (leaf 107136181 17 [1,9,11])) (row 109901101 27 [] .nil (leaf 110308421 21 [10]))))) B53)
private def B55 : Cache := (row 100126211 38 [2,10,26,30] B52 B54)
private def B56 : Cache := (row 150862721 32 [] (row 149685121 29 [1,11,13,17,19,27] (row 147848191 28 [] (leaf 147847807 25 []) (row 149010751 26 [11,13,23] (leaf 147848887 20 []) (leaf 149034817 17 []))) (row 150177761 30 [] (row 149685247 34 [] .nil (leaf 150175231 30 [11])) (row 150184063 28 [7] .nil (leaf 150208321 26 [11])))) (row 153064063 24 [3,7,11,15] (row 151895047 35 [29] (leaf 151868251 26 []) (leaf 153047683 23 [])) (row 165284333 29 [12,24] (leaf 153073189 28 [5,23,25]) (row 168796613 28 [4,6] (leaf 168613121 20 [6]) .nil))))
private def B57 : Cache := (row 147078977 31 [2] (row 133168771 33 [11] (row 133152769 27 [5,11,23,25] (leaf 128475593 17 [14]) .nil) (row 145929689 30 [] (row 143756293 18 [] (leaf 139080661 20 [1,5]) (leaf 144766519 32 [7])) (row 146670221 27 [] (leaf 146664299 18 []) (leaf 147052237 23 [5])))) B56)
private def B58 : Cache := (row 200253377 31 [22] (row 197130737 32 [] (row 195591937 29 [1] (row 172078957 32 [13,25] .nil (row 190855031 25 [] (leaf 186417839 17 [4]) (leaf 191858053 26 []))) (row 197096191 28 [9,15] .nil (leaf 197108221 29 [21]))) (row 198712831 32 [1] .nil (leaf 199721089 27 [5]))) (row 200277443 34 [4] .nil (row 224853721 30 [1,17] (row 223358329 28 [27] (row 201325053 17 [2,12] (row 201325001 28 [2] (leaf 201261061 27 [17,19]) .nil) (row 220573867 22 [] (leaf 216018899 18 [4,12]) .nil)) (row 224474501 21 [2] .nil (leaf 224812771 24 []))) (leaf 225116993 35 [28]))))
private def B59 : Cache := (row 172077953 33 [4,8,16,20,26] B57 B58)
private def B60 : Cache := (row 127926013 40 [7,23,35] B55 B59)
private def B61 : Cache := (row 84399377 17 [8] B51 B60)
private def B62 : Cache := (row 35229391 26 [13] B40 B61)
private def B63 : Cache := (row 255852511 35 [1,25] (row 229600621 28 [1,5,15] (row 226656751 20 [3,7,17] (row 226633151 17 [] (leaf 226246093 23 []) .nil) (row 226656823 30 [11] .nil (leaf 228400283 25 [16]))) (row 255850531 26 [7] (row 255813121 27 [5] (leaf 229636607 26 [6,8,14,26]) .nil) (leaf 255850591 28 [1,5,17,21]))) (row 291791233 18 [] (row 266305411 25 [1,17,19] (leaf 256773137 26 [12]) (leaf 280360687 17 [5])) (row 291859331 25 [] .nil (row 291859471 27 [] .nil (leaf 295627907 28 [4,10])))))
private def B64 : Cache := (row 375780557 31 [] (row 332352401 22 [] (row 332299729 29 [29] .nil (leaf 332317871 22 [6])) (row 341390701 26 [] (leaf 335488253 17 []) (leaf 344046631 22 [3]))) (row 378772673 32 [6] (leaf 375783377 30 []) (row 391112629 32 [7,13,15,19,27] (leaf 378796153 24 [11]) (row 397353917 25 [4,10] (leaf 391183873 21 []) .nil))))
private def B65 : Cache := (row 332298977 30 [4,16,30] (row 303792127 20 [] (row 300367937 32 [16] .nil (leaf 301689761 25 [])) (row 306181783 27 [] (leaf 306151423 29 []) (leaf 321777013 21 [11,15]))) B64)
private def B66 : Cache := (row 299370241 33 [1,19] B63 B65)
private def B67 : Cache := (row 453313429 29 [15,21] (row 437688863 17 [2,10,14] (row 431282627 23 [6,20] (leaf 431281651 33 [1,7]) (row 437595281 19 [2] (leaf 431306173 19 [3]) .nil)) (row 449707441 31 [1,5] (leaf 449704601 19 [2,14]) (leaf 453290177 22 []))) (row 511611391 29 [21] (row 481783429 21 [5] (row 459275701 26 [3,5,21] (leaf 459201241 25 []) .nil) (row 491927213 17 [] .nil (leaf 507707383 25 [7]))) (row 511701181 30 [25] .nil (leaf 511703623 35 []))))
private def B68 : Cache := (row 428625101 33 [10,18] (row 400506563 33 [4,6,12,28] (row 397425661 36 [13] .nil (leaf 400504843 29 [])) (row 402650111 31 [10,30] (leaf 402603647 29 [12,18,20]) (row 420506357 20 [20] (leaf 402651967 41 [9,21]) (leaf 422385923 24 [])))) B67)
private def B69 : Cache := (row 511705021 29 [1,9] B68 (row 536866807 35 [17] (row 532672417 32 [] (leaf 532610821 24 [5,13,17]) .nil) (row 588208757 28 [2,24] (row 583663543 22 [] (leaf 575167361 22 [2,10,18]) (leaf 586773521 21 [6])) (leaf 588315907 28 []))))
private def B70 : Cache := (row 397425151 34 [3,5,11,33] B66 B69)
private def B71 : Cache := (row 607501897 23 [] (row 603319813 33 [] (row 598740481 24 [1,13,17,23] .nil (row 600702943 25 [] (leaf 600621457 19 []) .nil)) (row 603454337 30 [2,30] (leaf 603378371 27 [10,22]) .nil)) (row 664594949 28 [20] (row 607576063 26 [3] .nil (leaf 612366631 34 [])) (row 669929191 20 [11] (row 664629599 31 [12] (row 664597907 28 [2,8,10] .nil (leaf 664598047 22 [])) (leaf 665797159 21 [1,7,9,13,21])) (leaf 685172249 26 [8]))))
private def B72 : Cache := (row 688162309 41 [9,13] B71 (row 788527601 35 [2] (row 751566707 26 [6,18,26] (row 688166911 33 [3,11,19] .nil (leaf 751472237 22 [10])) (row 767376901 25 [5] (row 751566847 26 [21] .nil (leaf 757570367 17 [4,16])) (leaf 782362799 22 [8,20]))) (row 801105761 27 [10] (leaf 794851327 40 [9]) .nil)))
private def B73 : Cache := (row 900273151 35 [11] (row 886324097 30 [] (row 886162957 25 [1] (row 805304831 27 [6,18] (row 805300007 27 [10] .nil (leaf 805300211 25 [])) (row 838124821 18 [] .nil (leaf 838171171 21 [3]))) (leaf 886208863 23 [])) (row 897898003 26 [15] (leaf 892383407 27 [20]) (row 897916289 19 [12] (leaf 897914257 20 [1]) .nil))) (row 913764343 28 [] (row 904984447 34 [13,17,29,33] (leaf 904984351 28 [11]) (row 905035903 28 [] (leaf 904997921 17 []) (leaf 906617407 23 [5,17]))) (row 1003057303 23 [7,15,19] (leaf 918396929 23 [4]) (row 1015414657 23 [5] (leaf 1015407037 20 []) (leaf 1023279391 24 [7,13,17])))))
private def B74 : Cache := (row 1073733343 34 [15] (row 1023410041 35 [5,7,9] (leaf 1023408223 21 [3]) (row 1073602561 25 [1,21] (leaf 1026869461 22 [3]) .nil)) (row 1176624367 28 [13] (row 1158199741 25 [7,13] (row 1145090047 31 [13] .nil (leaf 1150126391 20 [])) (row 1167319423 32 [15,23] .nil (row 1167327013 19 [] .nil (leaf 1173362017 21 [1])))) (row 1197480961 24 [15] (row 1182601169 30 [] .nil (leaf 1182789631 23 [1,7,15,21])) (leaf 1201254713 30 [8,14]))))
private def B75 : Cache := (row 1023408163 32 [] B73 B74)
private def B76 : Cache := (row 805169153 27 [2] B72 B75)
private def B77 : Cache := (row 596042813 25 [18] B70 B76)
private def B78 : Cache := (row 1508534999 23 [12] (row 1502858417 23 [2,14] (row 1350409537 23 [] .nil (row 1359925921 17 [] (leaf 1350483263 18 [2,14,16]) (leaf 1370423441 25 [6]))) (row 1503133649 27 [24] (leaf 1503130829 21 [20]) .nil)) (row 1534865347 25 [5] (row 1527119681 23 [6,22] (leaf 1527108221 22 []) .nil) (row 1564540559 27 [] .nil (leaf 1564725551 23 []))))
private def B79 : Cache := (row 1576769489 32 [] B78 (row 1577046271 28 [1,5,7] (row 1577045849 33 [20] (leaf 1576865791 22 [5]) .nil) (row 1714508441 17 [] (leaf 1689176719 33 [7,9,17]) (row 1772049131 17 [] (leaf 1741859453 25 [12]) .nil))))
private def B80 : Cache := (row 1342088431 25 [3,5,7] (row 1224579073 40 [3] (row 1206907523 29 [2,16] (leaf 1206762497 19 []) (row 1215159241 17 [9] .nil (leaf 1224512503 21 []))) (row 1224734431 24 [] (leaf 1224734359 27 []) (row 1329199057 21 [9] (row 1322551231 25 [7,17,23,25] (leaf 1260556643 22 []) .nil) (row 1331606303 28 [4] .nil (leaf 1338574793 21 []))))) B79)
private def B81 : Cache := (row 1810070657 30 [] (row 1809969151 34 [15,29] (row 1798832081 24 [2,6,14] (leaf 1786474933 23 [23]) (leaf 1800937471 25 [15])) (row 1809972991 25 [23] .nil (leaf 1809973183 22 []))) (row 2046445507 22 [] (row 2013132169 18 [1,3,15] (row 1836806071 28 [] (leaf 1827522953 18 [8]) (leaf 1837092847 27 [])) (row 2030683003 17 [15] (leaf 2030573917 21 []) (leaf 2030829187 24 [1]))) (row 2046816223 30 [11] (leaf 2046804187 22 []) .nil)))
private def B82 : Cache := (row 2046820351 30 [13] B81 (row 2147477503 41 [15] (row 2130702241 34 [21,31] (leaf 2130434143 32 [27]) (leaf 2147074051 31 [1,25])) .nil))
private def B83 : Cache := (row 1772309533 23 [] B80 B82)
private def B84 : Cache := (row 2412989263 25 [15] (row 2352970447 24 [1] (row 2300169733 22 [] (row 2282551553 23 [10] (leaf 2254697677 22 [1]) .nil) (leaf 2346724241 31 [14])) (row 2394525437 24 [2,12,18] .nil (row 2402504843 19 [6] .nil (leaf 2402807321 20 [18])))) (row 2413293061 23 [3,11] .nil (row 2413523843 24 [22] .nil (row 2413817347 30 [5] .nil (leaf 2430031081 18 [1])))))
private def B85 : Cache := (row 2753247247 30 [] (row 2698229431 21 [7] (row 2679714701 17 [6] (leaf 2658542921 19 []) .nil) (row 2719878311 33 [6] (leaf 2700812771 20 []) .nil)) (row 3006258791 22 [2] (row 3005875843 28 [15] (leaf 2982774959 19 [8,12]) (leaf 3005897549 27 [8])) (row 3006261329 20 [] .nil (row 3053855261 19 [] (leaf 3006267391 24 [5]) .nil))))
private def B86 : Cache := (row 2658391487 23 [6] (row 2623631749 17 [11] (row 2449024951 25 [1] .nil (leaf 2449454191 23 [1,13,19])) (row 2658375193 20 [11] (leaf 2624437601 22 []) .nil)) B85)
private def B87 : Cache := (row 3054239171 18 [] B86 (row 3154092497 31 [8] (row 3153539071 26 [3] (row 3129075149 20 [] (row 3069724673 22 [2] .nil (leaf 3128902001 19 [])) (leaf 3129469103 23 [12,18])) (row 3153719551 27 [23,27] .nil (leaf 3153731551 27 [3,9,13]))) (row 3179389247 20 [2] (row 3154092541 26 [3,9] .nil (leaf 3154110403 25 [7,19])) .nil)))
private def B88 : Cache := (row 2449008643 25 [23] B84 B87)
private def B89 : Cache := (row 3529125401 26 [2,6] (row 3204441953 33 [10,16] (row 3195539329 29 [27,29] .nil (leaf 3204439087 31 [17,21])) (row 3428995639 27 [5,7,27] (row 3220695041 23 [] .nil (row 3405996613 18 [11,15] (leaf 3352498133 20 [10]) .nil)) (row 3429000761 23 [] .nil (leaf 3502298431 18 [1,13])))) (row 3544526341 23 [] .nil (row 3573724937 19 [6,14] (row 3544650677 28 [] .nil (leaf 3572945263 21 [3,15,19])) (row 3619938271 30 [1,9,13,23] (row 3591860093 22 [6,12] .nil (leaf 3601215421 18 [])) .nil))))
private def B90 : Cache := (row 4261412863 32 [] (row 4060885723 18 [15] (row 3626494271 24 [10] .nil (row 3654388147 27 [17] .nil (leaf 4043855513 18 [14,18]))) (row 4093609411 21 [1,19] (row 4061659009 21 [] (leaf 4061658373 29 [11,23]) (leaf 4093132801 20 [])) (row 4261379209 27 [1,11,27] (leaf 4260632449 23 []) .nil))) (row 4669763537 20 [] (row 4294434817 24 [] (leaf 4294148101 22 [5,13]) (leaf 4669745489 24 [])) (row 4706524399 23 [1,11] (leaf 4705931917 24 []) .nil)))
private def B91 : Cache := (row 3619941893 32 [32] B89 B90)
private def B92 : Cache := (row 3179401207 33 [13] B88 B91)
private def B93 : Cache := (row 2147483647 35 [] B83 B92)
private def B94 : Cache := (row 1206496933 26 [] B77 B93)
private def B95 : Cache := (row 5368365521 31 [] (row 5316783209 24 [] (row 5116718291 25 [10,14] (leaf 5116704539 20 []) (leaf 5316745783 19 [])) (row 5316796369 22 [3,7,17,19,21] (leaf 5316784337 32 [8,12,14]) (leaf 5326377131 22 []))) (row 5505335287 24 [] (row 5395614617 18 [16] .nil (leaf 5401638721 25 [])) (row 6012485503 21 [] (leaf 5965512961 23 [19,21]) .nil)))
private def B96 : Cache := (row 5067539363 21 [] (row 4827630091 29 [3,11,21] (leaf 4827605921 26 []) (row 4898909623 24 [] (row 4860608503 30 [] .nil (leaf 4898413441 23 [17,21])) .nil)) B95)
private def B97 : Cache := (row 4826581519 30 [27] (row 4805889857 28 [10] (row 4730404817 22 [2] (row 4730398721 25 [2,6] (leaf 4730030131 25 [11]) .nil) (row 4789335037 17 [9] (row 4768325603 17 [4,6,10] (leaf 4730556421 17 [5,13]) .nil) (leaf 4805623807 27 []))) (leaf 4826001541 28 [5,15])) B96)
private def B98 : Cache := (row 7239876541 28 [19,21] (row 7147448723 26 [12] (row 7088188333 24 [] (row 7059791087 17 [2,10] (leaf 6858010039 17 [3,15]) .nil) (row 7090601983 20 [] (leaf 7090547887 25 []) (leaf 7139067209 23 []))) (row 7201306043 23 [2,10,14] (row 7194549121 21 [17] (leaf 7147470401 25 []) .nil) .nil)) (row 7253008951 26 [3,23,25] (row 7240281089 23 [4] (leaf 7239892991 32 []) .nil) (row 7310147393 28 [24,26] (row 7309213403 22 [18] (leaf 7253036983 17 [3,7]) (leaf 7310133641 26 [])) (leaf 7347219871 29 [1,23,25]))))
private def B99 : Cache := (row 6442450941 15 [5,9] (row 6358026527 23 [16,18] (row 6307454977 24 [1,21] (row 6108479297 23 [] (leaf 6060756931 20 [1,17]) (leaf 6258932237 22 [2])) (row 6357646291 22 [1,5,9,11,15] .nil (leaf 6358026211 24 [3,7]))) (row 6407722817 28 [8,18,24,26] (leaf 6358778303 23 [6]) (row 6408845897 29 [10,20] .nil (row 6441383939 26 [] .nil (leaf 6441656321 17 []))))) B98)
private def B100 : Cache := (row 6012522611 25 [] B97 B99)
private def B101 : Cache := (row 9651998479 20 [11] (row 9339503057 22 [] (row 9338598949 28 [11,19] (row 8901664061 29 [] .nil (leaf 8971829057 20 [])) .nil) (row 9413039821 18 [1,9,17] (leaf 9386891183 22 [8,22]) (leaf 9579855871 23 [3,15]))) (row 10496157121 24 [19] (row 9654100993 27 [27] .nil (leaf 9721142857 20 [])) (row 10633566089 20 [] (row 10496755133 22 [12] .nil (leaf 10580498671 17 [7])) (leaf 10792917943 17 []))))
private def B102 : Cache := (row 8588877823 31 [] (row 8522760703 33 [] (row 8185765891 23 [13,15] (row 8122778491 18 [1,3,9] (leaf 8087663791 19 [9]) (leaf 8123301889 22 [])) (row 8522760577 31 [] (row 8522758417 31 [29] (leaf 8187218911 31 []) .nil) .nil)) (row 8588345347 25 [] .nil (leaf 8588861443 27 []))) B101)
private def B103 : Cache := (row 12614139907 26 [] (row 12024974957 20 [4] (row 10803859961 20 [] .nil (leaf 11930338171 20 [3,15])) (row 12216934337 22 [8] (row 12068337439 20 [15,17] (leaf 12025068017 17 [2]) .nil) (leaf 12517884031 26 [7,9]))) (row 12717604831 30 [29] (row 12715276201 18 [] (leaf 12614156287 25 [5]) (leaf 12716028797 29 [14,16])) (row 12717621247 31 [1] .nil (leaf 12717629759 22 []))))
private def B104 : Cache := (row 14179418767 17 [] (row 12882796543 28 [11] (leaf 12817695041 30 []) (row 13515269941 17 [13] (leaf 12882804607 29 [5]) (row 13934875433 25 [] (leaf 13801011307 19 []) .nil))) (row 14506008961 22 [1,7,19] (row 14291794861 20 [17] (leaf 14180964703 20 [7]) (row 14479753087 29 [] (leaf 14388021943 21 []) (leaf 14479753763 19 []))) (row 16175178079 17 [] (row 14620253339 19 [] (leaf 14506036663 20 []) (leaf 16174243429 17 [13])) (row 16243596673 19 [] .nil (leaf 16246603651 27 [11,25])))))
private def B105 : Cache := (row 12717653887 28 [1] B103 B104)
private def B106 : Cache := (row 10803277633 21 [] B102 B105)
private def B107 : Cache := (row 7347224503 21 [3] B100 B106)
private def B108 : Cache := (row 18402026977 17 [1,5] (row 17176674313 25 [11] (row 16374560767 29 [9,25] .nil (leaf 16433540489 25 [4])) (row 18260406139 17 [] (leaf 17943560513 17 [8]) (leaf 18260984317 17 [13]))) (row 18678982097 28 [] (row 18405388931 17 [2] (leaf 18403075421 17 [14]) (row 18677110783 30 [] (leaf 18530114431 29 [13]) .nil)) (row 18920824837 20 [13] (leaf 18679006067 17 [8]) (row 19159565567 18 [4,10] (leaf 19073320841 17 []) (leaf 19219813297 17 [])))))
private def B109 : Cache := (row 19306229413 25 [15] B108 (row 19307023363 24 [19] .nil (leaf 19310537633 22 [6])))
private def B110 : Cache := (row 25760875267 28 [] (row 25035603599 22 [16] (row 24049337857 23 [9] (row 21606501977 21 [12,14] (leaf 21267153443 17 [2,12]) (leaf 21853900031 21 [2])) (leaf 24050135987 20 [12])) (row 25232739929 21 [8] .nil (row 25432129417 17 [] .nil (leaf 25435235261 24 [])))) (row 28238393537 19 [] (row 25765406753 22 [] .nil (row 27650405129 24 [] (leaf 27247957411 17 [7,17]) (leaf 28014012211 20 [5]))) (row 28358575423 21 [7,11] (leaf 28239004481 17 []) (row 28362353839 20 [13,17] (leaf 28358783437 21 [5,9]) .nil))))
private def B111 : Cache := (row 32343628523 25 [2,24] (row 29011953977 28 [22] (row 28809706987 18 [5] (leaf 28733253049 17 [5]) (row 28961147777 23 [4,22] (leaf 28814779711 23 [3,5,11,23]) .nil)) (row 29240459263 26 [] (row 29012036023 23 [] (leaf 29012017921 27 []) .nil) (leaf 29393458103 20 []))) (row 32749121311 30 [27] (row 32493268897 20 [9] (leaf 32487163249 22 [1,13]) (leaf 32748875227 17 [5])) (leaf 34355150881 27 [21])))
private def B112 : Cache := (row 28583585119 23 [19] B110 B111)
private def B113 : Cache := (row 19595507713 25 [] B109 B112)
private def B114 : Cache := (row 43850874433 17 [] (row 42946924121 22 [] (row 42534264497 22 [6] (row 41986871029 17 [] (leaf 39191276911 23 [17]) (leaf 42529170953 17 [])) (row 42534269009 28 [] .nil (leaf 42874810189 17 [5,11]))) (row 43213002617 20 [2,14] (leaf 43164655663 17 [3]) (leaf 43213106693 18 []))) (row 48100183661 26 [6] (row 48099518083 26 [] (row 44042346349 26 [1,5,13] .nil (leaf 44052249473 17 [])) .nil) (row 48485868421 31 [11] (leaf 48100271927 29 []) (row 48867829601 21 [2] (leaf 48515431277 17 [4,10]) .nil))))
private def B115 : Cache := (row 39186380833 23 [7] (row 38146635539 23 [] (row 37358012369 20 [] (row 36803983747 17 [] .nil (row 36810783617 18 [16] (leaf 36809574913 17 []) .nil)) (row 37651970767 17 [] (leaf 37552882049 17 [8]) .nil)) (row 38614078337 24 [4] (row 38314599647 17 [] .nil (leaf 38444566081 17 [5,9,11,15])) (row 38620846217 18 [6,10] .nil (leaf 38879898907 21 [9,17])))) B114)
private def B116 : Cache := (row 57555216431 17 [2] (row 56465236369 17 [1,7,9] (row 50864250643 17 [3] (leaf 50861153947 22 [13]) (leaf 54062689729 17 [15])) (row 56724183391 17 [1] (row 56705355851 21 [2] .nil (leaf 56717042653 17 [])) (row 57466351429 17 [] (leaf 57112075849 21 [19]) .nil))) (row 64701659081 17 [] (row 57919012351 25 [5] (row 57622744351 17 [] .nil (leaf 57918570977 17 [])) (row 58480720553 20 [6,10] .nil (leaf 58777796023 24 []))) (row 65497733923 19 [3] (leaf 65497620481 20 []) (row 66063432161 27 [14] (leaf 65719940023 29 []) (leaf 68182084489 27 [25])))))
private def B117 : Cache := (row 68706353251 22 [] B116 (row 75688600643 20 [10] (row 73605564943 21 [7] (row 68718952447 29 [] (leaf 68718821377 27 [9]) .nil) (leaf 74708293633 17 [])) (row 77225373349 21 [3] (leaf 76638700799 19 [4,12]) (leaf 77241712001 22 []))))
private def B118 : Cache := (row 50465467121 23 [] B115 B117)
private def B119 : Cache := (row 34355273761 21 [] B113 B118)
private def B120 : Cache := (row 16374529663 30 [] B107 B119)
private def B121 : Cache := (row 96187660003 17 [] (row 87397197697 26 [] (row 85068550097 26 [20,26] (leaf 78382534039 17 [7]) (leaf 86424888721 17 [15,17])) (row 88074276109 17 [] (leaf 87415450621 17 [9]) .nil)) (row 97735659011 19 [2] (row 96200556497 20 [6,14,16] (leaf 96200362481 18 [6]) (leaf 96546239863 17 [7])) (row 100930830337 21 [1,5] (leaf 100913249791 27 [3]) .nil)))
private def B122 : Cache := (row 78382479361 26 [21] .nil B121)
private def B123 : Cache := (row 100931442641 26 [22] B122 (row 100931731409 28 [8] (leaf 100931600383 29 [3]) (row 113410495361 17 [10] (row 102260891713 17 [] (leaf 101722291513 21 []) (row 103062235169 20 [] (leaf 102541560137 19 []) .nil)) (row 115103406221 17 [] .nil (row 115124336641 21 [3,5,17] .nil (leaf 115245268861 19 []))))))
private def B124 : Cache := (row 129374364589 17 [] (row 117573793793 23 [] (row 116047368163 17 [7] (leaf 116032862327 17 [8,12,14]) (row 116048071561 18 [9] .nil (leaf 116961613969 20 []))) (row 126937635259 19 [5] (leaf 123309900487 27 [5]) (leaf 126944253409 17 [13]))) (row 130996485247 23 [1,5,9,21] (row 130979749921 17 [3,15] (leaf 129378595909 17 [1]) (row 130996127683 17 [] (leaf 130980487171 17 [3]) .nil)) (row 131439001019 19 [] (leaf 130996502467 17 [17]) (row 131439880001 26 [6] .nil (leaf 131467844993 23 [])))))
private def B125 : Cache := (row 136364134561 23 [9,17] B124 (row 137422045183 28 [3] (row 137421905953 22 [] (leaf 137421389857 25 [1]) .nil) (row 149431856729 26 [] (row 137437872127 35 [13] (leaf 137437511683 26 [3]) (leaf 147211152901 19 [])) (row 154449830701 19 [5] (row 151396115459 19 [16] (leaf 151372666927 17 []) (leaf 152559348551 23 [])) (leaf 156745971841 24 [5])))))
private def B126 : Cache := (row 115259778367 17 [] B123 B125)
private def B127 : Cache := (row 231676018687 22 [1,17] (row 225876823279 20 [1,3,9] (row 206087127041 19 [2] .nil (row 216214615429 21 [] (leaf 206132215841 19 [2,10]) .nil)) (row 226869144349 17 [17] (row 226821161293 17 [3,11,15] .nil (leaf 226849331393 23 [])) (row 231646445027 18 [] (leaf 230440914203 17 []) (leaf 231675609569 25 [])))) (row 261991981057 22 [9,21] (row 261944983561 17 [1] (row 259946184577 23 [] (leaf 256768712671 17 [1]) (leaf 260822490961 17 [])) (row 261959000131 17 [5,9,15] .nil (leaf 261961015297 18 []))) (row 261992970751 18 [13] (leaf 261992970493 27 []) (leaf 262879755781 17 [3,15,17]))))
private def B128 : Cache := (row 205083068513 21 [4] (row 176170724869 17 [9,11] (row 170136302341 19 [9,17] (row 156766306231 28 [1] (leaf 156765857719 28 [15]) .nil) (row 170137268971 26 [3,7] .nil (row 176148216199 18 [9,17] (leaf 172852011041 18 []) .nil))) (row 192374953033 25 [3] (leaf 176207674369 19 [1,9]) (row 194061389089 17 [17] (leaf 192399173251 17 [3,13]) (leaf 200286404561 26 [])))) B127)
private def B129 : Cache := (row 384730996877 17 [2,4,16] (row 313491794179 20 [17] .nil (row 345704107841 20 [] (row 335823202189 17 [17] (leaf 313494331393 17 []) (leaf 340293211183 17 [])) (leaf 352340450887 23 [1,9]))) (row 403652231309 17 [] (row 387886172131 17 [] (leaf 384797979529 21 []) (row 388123392773 17 [] .nil (leaf 390942687041 17 []))) (row 410168203073 22 [2,4,8,12,20] (row 406962579427 18 [] (leaf 403725631489 20 [11,13]) (leaf 406964128031 24 [22])) .nil)))
private def B130 : Cache := (row 308930053153 17 [] (row 274842517603 23 [19] (row 272730423169 27 [25] (leaf 272729642881 21 [7,19]) (row 274827034723 17 [] .nil (leaf 274842181897 24 [5,13]))) (row 301162972399 17 [7] (row 274842779647 26 [] .nil (row 287098526959 17 [] (leaf 284852149033 21 [3]) (leaf 288563504231 17 []))) (row 308899739653 19 [7] (leaf 302791995397 17 []) .nil))) B129)
private def B131 : Cache := (row 262934962681 17 [3] B128 B130)
private def B132 : Cache := (row 156764809219 23 [21] B126 B131)
private def B133 : Cache := (row 523968202273 17 [] (row 521644977319 17 [] (row 493319384687 19 [12] (leaf 467760650813 17 [8]) (leaf 507781418167 17 [9,13])) (row 523890049027 17 [] .nil (leaf 523920990337 21 [5,21]))) (row 549684503041 17 [7] (row 545356792573 17 [] (leaf 523983462403 21 []) (leaf 549650809627 17 [])) (row 549686607871 25 [13] .nil (leaf 588864711041 19 []))))
private def B134 : Cache := (row 464189921161 20 [] (row 432522818179 17 [3,15] (row 412246600193 20 [8] (leaf 412174249987 19 [13]) (row 412315549697 17 [] (leaf 412249747423 24 [15]) (leaf 432431410093 17 [11]))) (row 457336989061 20 [] (leaf 453698571181 18 [1,3]) (row 460413475381 21 [3,7] (leaf 457436935811 17 []) (leaf 463352037373 25 [])))) B133)
private def B135 : Cache := (row 626950389763 17 [11] (row 597727427057 23 [2,10,12,22] (row 588970877953 24 [7] .nil (leaf 592963945339 22 [1,15])) (row 617933694857 20 [16] (row 605491437521 19 [] (leaf 602360434241 19 [18]) (leaf 610345671041 17 [])) (row 617937895423 28 [] (leaf 617936716801 23 [9]) (leaf 626949210331 17 [3])))) (row 680548289453 17 [] (row 677028279307 17 [] (row 627056097313 20 [19] .nil (leaf 654939145351 17 [])) (row 680545223173 17 [15] (leaf 680543455621 17 [1]) .nil)) (row 807452803063 24 [3] (row 775773894691 23 [] (row 704595888967 17 [1] (leaf 701656795649 17 []) .nil) (leaf 776246935049 17 [4])) (leaf 813827346817 20 []))))
private def B136 : Cache := (row 588970870073 22 [4,18] B134 B135)
private def B137 : Cache := (row 907396276999 17 [9] (row 824630312963 21 [18] (row 824497406209 19 [19] (leaf 813929856833 17 []) .nil) (row 896539226137 18 [9] (leaf 824633720831 25 []) (leaf 907289141263 17 [7]))) (row 926587055083 17 [] (row 922077702649 17 [17] (row 920988862511 20 [] (leaf 914675161093 17 []) .nil) .nil) (row 940444147639 21 [] (row 928385152663 21 [] (leaf 928262874043 17 []) .nil) (leaf 1039715122561 20 [7,9]))))
private def B138 : Cache := (row 1047778017667 17 [] B137 (row 1099301897731 18 [9] (row 1051742758793 17 [2] (row 1047840497923 17 [7] .nil (leaf 1047841972483 27 [])) (row 1057081032851 17 [] (leaf 1057017157121 18 [18]) (leaf 1090719859069 17 [1]))) (row 1099373740291 21 [13] (leaf 1099373216131 20 [1]) .nil)))
private def B139 : Cache := (row 1627851890569 17 [15] (row 1614608400949 17 [7] (row 1551546187657 17 [] (leaf 1539208701617 22 [14]) (leaf 1571701975073 17 [2,8])) (row 1627555337347 18 [1,13] .nil (leaf 1627847270207 21 [6,14]))) (row 1815173760319 17 [1,9] (row 1640373961277 17 [4] (row 1636115160961 21 [] .nil (leaf 1636382539013 22 [2,8,16])) (leaf 1648697049091 19 [5,11,17])) (row 1843759413247 23 [] (leaf 1843523792329 17 [1,7]) (leaf 1871046714883 22 [3,19]))))
private def B140 : Cache := (row 1538923487797 23 [] (row 1235867077793 17 [] (row 1177689108133 17 [] (row 1099503239167 29 [] .nil (leaf 1148384755711 22 [3])) (row 1195340665399 18 [1] (leaf 1195116201403 17 []) (leaf 1211020711183 17 []))) (row 1354056228389 17 [] (leaf 1254122061823 27 []) (row 1409365833727 29 [5,9] (leaf 1381276408103 17 []) .nil))) B139)
private def B141 : Cache := (row 1099376361463 26 [3,19] B138 B140)
private def B142 : Cache := (row 813924382633 21 [] B136 B141)
private def B143 : Cache := (row 2471753677697 20 [] (row 2278835815787 22 [] (row 2199002152993 24 [19] (row 2198745383689 17 [13] (row 2031011122999 17 [3,11,13,15] .nil (leaf 2079428262019 20 [])) .nil) (leaf 2199006445567 29 [25])) (row 2471197912621 17 [3] (row 2355890224001 17 [] .nil (leaf 2390474235509 17 [])) (leaf 2471746605953 17 [16]))) (row 3255114884611 17 [] (row 2508239190049 23 [1] .nil (row 3078392643583 28 [23] (leaf 2818723602493 17 []) .nil)) (row 3683328803701 17 [1] (row 3297972795401 17 [] (leaf 3255700676251 18 []) (leaf 3629689815391 17 [1,3,11])) (row 4158354798979 17 [1,9] (leaf 4140873177439 17 [3]) (leaf 4191119982691 17 [11])))))
private def B144 : Cache := (row 8794951649443 22 [] (row 8383742894113 17 [15] (row 6458836123601 19 [2,14] (row 5016478380097 21 [1,9] (leaf 5015066460163 17 [11]) (row 6458829579791 17 [2,14] (leaf 5444264680781 17 []) .nil)) (row 6510615816091 17 [3,15] (leaf 6459579989969 20 []) (leaf 8382217048363 19 [3]))) (row 8794415165467 17 [] (leaf 8383758598147 17 [9]) (leaf 8794949812513 21 []))) (row 9884867227141 20 [] (row 9884838946309 19 [] (row 8796067856383 21 [] .nil (leaf 9687101419537 17 [9])) .nil) (row 13022801765443 18 [] (row 12313623109679 17 [] (leaf 9885185494397 17 [4,12,16]) (leaf 12412380018601 17 [1])) (row 13191966363649 17 [] (leaf 13191954300929 17 []) .nil))))
private def B145 : Cache := (row 4942394577829 22 [3,7] B143 B144)
private def B146 : Cache := (row 19277960699119 17 [] (row 17588930746369 17 [3,13,15] (row 16767519817729 17 [7,13] (row 14968373702683 17 [] (leaf 14828098820993 17 [12]) (leaf 16764448045057 17 [])) (leaf 17588825891683 17 [])) (row 17592013553929 17 [9] (row 17589988227073 17 [] (leaf 17589987184801 18 [9]) (leaf 17590038552577 17 [])) (leaf 19277905544431 17 [7]))) (row 35177929621507 17 [] (row 33534973051009 17 [9] (row 26040884883427 17 [] (leaf 19615283408389 17 []) (leaf 29036534617621 17 [13])) (row 35177828976643 17 [7] (leaf 34903034965921 17 [7]) .nil)) (leaf 35179606869571 19 [19])))
private def B147 : Cache := (row 67069945577731 17 [] (row 55351219626541 17 [17] (row 52091510825279 17 [] (leaf 52091209642369 17 [7,9]) (leaf 52758270974209 17 [13])) (row 59884345827841 17 [9] (leaf 59002278150649 17 [7]) (leaf 66541369240201 17 []))) (row 116172422851759 17 [11] (row 79636598506489 17 [1] (leaf 70359497903131 17 [15]) (leaf 98842231752109 17 [])) (row 179624025465601 17 [5,7,15] (leaf 134140145434657 17 []) (leaf 281472829095937 17 []))))
private def B148 : Cache := (row 4503043427008771 17 [] (row 1897886463688993 17 [] (row 562944400171561 17 [] (leaf 562845750335521 17 [13]) (row 1125889085555233 17 [] (leaf 632626525400581 17 [1,3,5]) .nil)) (row 3377147815657729 17 [] (leaf 2251522787246209 17 [7,17]) (leaf 3652944698929681 17 []))) (row 36028726135226401 17 [1,11] (leaf 9007128383586337 17 []) (row 144114086349636097 17 [] (leaf 72057024921207049 17 [7,11]) .nil)))
private def B149 : Cache := (row 321055247677441 17 [3] B147 B148)
private def B150 : Cache := (row 35179957592419 17 [1,7,17] B146 B149)
private def B151 : Cache := (row 13191992043521 17 [] B145 B150)
private def B152 : Cache := (row 1871164565443 17 [] B142 B151)
private def B153 : Cache := (row 410169376577 26 [] B132 B152)
private def B154 : Cache := (row 78372612163 23 [19] B120 B153)
private def B155 : Cache := (row 4729538701 18 [9,13] B94 B154)
private def B156 : Cache := (row 226246087 28 [] B62 B155)
private def B157 : Cache := (row 4194271 39 [3,15] B26 B156)
def table : Cache := B157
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
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v0 : validate B0=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v1 : validate B1=true := checked_row (by decide +kernel) (by decide +kernel) v0
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v2 : validate B2=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v3 : validate B3=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v4 : validate B4=true := checked_row (by decide +kernel) v3 (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v5 : validate B5=true := checked_row (by decide +kernel) v4 (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v6 : validate B6=true := checked_row (by decide +kernel) v2 v5
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v7 : validate B7=true := checked_row (by decide +kernel) v1 v6
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v8 : validate B8=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v9 : validate B9=true := checked_row (by decide +kernel) v8 (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v10 : validate B10=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v11 : validate B11=true := checked_row (by decide +kernel) v9 v10
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v12 : validate B12=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v13 : validate B13=true := checked_row (by decide +kernel) (by decide +kernel) v12
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v14 : validate B14=true := checked_row (by decide +kernel) v11 v13
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v15 : validate B15=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v16 : validate B16=true := checked_row (by decide +kernel) (by decide +kernel) v15
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v17 : validate B17=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v18 : validate B18=true := checked_row (by decide +kernel) (by decide +kernel) v17
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v19 : validate B19=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v20 : validate B20=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v21 : validate B21=true := checked_row (by decide +kernel) (by decide +kernel) v20
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v22 : validate B22=true := checked_row (by decide +kernel) v19 v21
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v23 : validate B23=true := checked_row (by decide +kernel) v18 v22
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v24 : validate B24=true := checked_row (by decide +kernel) v16 v23
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v25 : validate B25=true := checked_row (by decide +kernel) v14 v24
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v26 : validate B26=true := checked_row (by decide +kernel) v7 v25
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v27 : validate B27=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v28 : validate B28=true := checked_row (by decide +kernel) v27 (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v29 : validate B29=true := checked_row (by decide +kernel) v28 (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v30 : validate B30=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v31 : validate B31=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v32 : validate B32=true := checked_row (by decide +kernel) v30 v31
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v33 : validate B33=true := checked_row (by decide +kernel) v29 v32
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v34 : validate B34=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v35 : validate B35=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v36 : validate B36=true := checked_row (by decide +kernel) v34 v35
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v37 : validate B37=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v38 : validate B38=true := checked_row (by decide +kernel) v37 (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v39 : validate B39=true := checked_row (by decide +kernel) v36 v38
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v40 : validate B40=true := checked_row (by decide +kernel) v33 v39
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v41 : validate B41=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v42 : validate B42=true := checked_row (by decide +kernel) v41 (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v43 : validate B43=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v44 : validate B44=true := checked_row (by decide +kernel) (by decide +kernel) v43
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v45 : validate B45=true := checked_row (by decide +kernel) v42 v44
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v46 : validate B46=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v47 : validate B47=true := checked_row (by decide +kernel) v46 (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v48 : validate B48=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v49 : validate B49=true := checked_row (by decide +kernel) (by decide +kernel) v48
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v50 : validate B50=true := checked_row (by decide +kernel) v47 v49
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v51 : validate B51=true := checked_row (by decide +kernel) v45 v50
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v52 : validate B52=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v53 : validate B53=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v54 : validate B54=true := checked_row (by decide +kernel) (by decide +kernel) v53
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v55 : validate B55=true := checked_row (by decide +kernel) v52 v54
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v56 : validate B56=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v57 : validate B57=true := checked_row (by decide +kernel) (by decide +kernel) v56
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v58 : validate B58=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v59 : validate B59=true := checked_row (by decide +kernel) v57 v58
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v60 : validate B60=true := checked_row (by decide +kernel) v55 v59
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v61 : validate B61=true := checked_row (by decide +kernel) v51 v60
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v62 : validate B62=true := checked_row (by decide +kernel) v40 v61
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v63 : validate B63=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v64 : validate B64=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v65 : validate B65=true := checked_row (by decide +kernel) (by decide +kernel) v64
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v66 : validate B66=true := checked_row (by decide +kernel) v63 v65
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v67 : validate B67=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v68 : validate B68=true := checked_row (by decide +kernel) (by decide +kernel) v67
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v69 : validate B69=true := checked_row (by decide +kernel) v68 (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v70 : validate B70=true := checked_row (by decide +kernel) v66 v69
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v71 : validate B71=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v72 : validate B72=true := checked_row (by decide +kernel) v71 (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v73 : validate B73=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v74 : validate B74=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v75 : validate B75=true := checked_row (by decide +kernel) v73 v74
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v76 : validate B76=true := checked_row (by decide +kernel) v72 v75
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v77 : validate B77=true := checked_row (by decide +kernel) v70 v76
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v78 : validate B78=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v79 : validate B79=true := checked_row (by decide +kernel) v78 (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v80 : validate B80=true := checked_row (by decide +kernel) (by decide +kernel) v79
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v81 : validate B81=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v82 : validate B82=true := checked_row (by decide +kernel) v81 (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v83 : validate B83=true := checked_row (by decide +kernel) v80 v82
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v84 : validate B84=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v85 : validate B85=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v86 : validate B86=true := checked_row (by decide +kernel) (by decide +kernel) v85
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v87 : validate B87=true := checked_row (by decide +kernel) v86 (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v88 : validate B88=true := checked_row (by decide +kernel) v84 v87
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v89 : validate B89=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v90 : validate B90=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v91 : validate B91=true := checked_row (by decide +kernel) v89 v90
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v92 : validate B92=true := checked_row (by decide +kernel) v88 v91
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v93 : validate B93=true := checked_row (by decide +kernel) v83 v92
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v94 : validate B94=true := checked_row (by decide +kernel) v77 v93
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v95 : validate B95=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v96 : validate B96=true := checked_row (by decide +kernel) (by decide +kernel) v95
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v97 : validate B97=true := checked_row (by decide +kernel) (by decide +kernel) v96
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v98 : validate B98=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v99 : validate B99=true := checked_row (by decide +kernel) (by decide +kernel) v98
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v100 : validate B100=true := checked_row (by decide +kernel) v97 v99
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v101 : validate B101=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v102 : validate B102=true := checked_row (by decide +kernel) (by decide +kernel) v101
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v103 : validate B103=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v104 : validate B104=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v105 : validate B105=true := checked_row (by decide +kernel) v103 v104
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v106 : validate B106=true := checked_row (by decide +kernel) v102 v105
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v107 : validate B107=true := checked_row (by decide +kernel) v100 v106
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v108 : validate B108=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v109 : validate B109=true := checked_row (by decide +kernel) v108 (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v110 : validate B110=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v111 : validate B111=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v112 : validate B112=true := checked_row (by decide +kernel) v110 v111
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v113 : validate B113=true := checked_row (by decide +kernel) v109 v112
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v114 : validate B114=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v115 : validate B115=true := checked_row (by decide +kernel) (by decide +kernel) v114
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v116 : validate B116=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v117 : validate B117=true := checked_row (by decide +kernel) v116 (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v118 : validate B118=true := checked_row (by decide +kernel) v115 v117
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v119 : validate B119=true := checked_row (by decide +kernel) v113 v118
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v120 : validate B120=true := checked_row (by decide +kernel) v107 v119
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v121 : validate B121=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v122 : validate B122=true := checked_row (by decide +kernel) (by decide +kernel) v121
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v123 : validate B123=true := checked_row (by decide +kernel) v122 (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v124 : validate B124=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v125 : validate B125=true := checked_row (by decide +kernel) v124 (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v126 : validate B126=true := checked_row (by decide +kernel) v123 v125
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v127 : validate B127=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v128 : validate B128=true := checked_row (by decide +kernel) (by decide +kernel) v127
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v129 : validate B129=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v130 : validate B130=true := checked_row (by decide +kernel) (by decide +kernel) v129
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v131 : validate B131=true := checked_row (by decide +kernel) v128 v130
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v132 : validate B132=true := checked_row (by decide +kernel) v126 v131
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v133 : validate B133=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v134 : validate B134=true := checked_row (by decide +kernel) (by decide +kernel) v133
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v135 : validate B135=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v136 : validate B136=true := checked_row (by decide +kernel) v134 v135
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v137 : validate B137=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v138 : validate B138=true := checked_row (by decide +kernel) v137 (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v139 : validate B139=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v140 : validate B140=true := checked_row (by decide +kernel) (by decide +kernel) v139
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v141 : validate B141=true := checked_row (by decide +kernel) v138 v140
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v142 : validate B142=true := checked_row (by decide +kernel) v136 v141
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v143 : validate B143=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v144 : validate B144=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v145 : validate B145=true := checked_row (by decide +kernel) v143 v144
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v146 : validate B146=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v147 : validate B147=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v148 : validate B148=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v149 : validate B149=true := checked_row (by decide +kernel) v147 v148
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v150 : validate B150=true := checked_row (by decide +kernel) v146 v149
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v151 : validate B151=true := checked_row (by decide +kernel) v145 v150
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v152 : validate B152=true := checked_row (by decide +kernel) v142 v151
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v153 : validate B153=true := checked_row (by decide +kernel) v132 v152
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v154 : validate B154=true := checked_row (by decide +kernel) v120 v153
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v155 : validate B155=true := checked_row (by decide +kernel) v94 v154
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v156 : validate B156=true := checked_row (by decide +kernel) v62 v155
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v157 : validate B157=true := checked_row (by decide +kernel) v26 v156
theorem all_checked : validate table = true := v157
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


namespace PP77DyadicGroups
def against (price : Nat→Nat) (reject : Nat→Bool) : Nat→Nat→Nat→Nat
  | 0,z,cap => min cap (z-1)
  | n+1,z,cap =>
    if cap≤z-1 then cap else
    if reject (z-1) then against price reject n (2*z) cap
    else min cap (min (price (z-1)) (2*z-1))

theorem against_le (price : Nat→Nat) (reject : Nat→Bool) (n z c : Nat) :
    against price reject n z c≤c := by
  induction n generalizing z with
  | zero => exact min_le_left _ _
  | succ n ih => unfold against; split; · exact le_rfl
                 split; · exact ih _
                 exact min_le_left _ _

theorem against_good (price : Nat→Nat) (reject : Nat→Bool) {p}
    (ok : reject p=false) (he : p≤price p) (n z c k : Nat) (form : p+1=2^k*z) :
    against price reject n z c≤price p := by
  have low : z≤p+1 := by rw [form]; exact Nat.le_mul_of_pos_left _ (by positivity)
  induction n generalizing z k with
  | zero => exact (min_le_right _ _).trans (by omega)
  | succ n ih =>
    unfold against
    split
    · omega
    · cases k with
      | zero =>
        have eq : z-1=p := by simpa using congrArg (fun t:Nat=>t-1) form.symm
        rw [eq,ok]; exact (min_le_right _ _).trans (min_le_left _ _)
      | succ k =>
        have eq : p+1=2^k*(2*z) := by simpa [pow_succ,Nat.mul_assoc] using form
        have more : 2*z≤p+1 := by rw [eq]; exact Nat.le_mul_of_pos_left _ (by positivity)
        split
        · exact ih (2*z) k eq more
        · exact (min_le_right _ _).trans ((min_le_right _ _).trans (by omega))

def group (row : Nat→Nat→Nat) (x : Nat) : List Nat→Nat→Nat→Nat
  | [],d,c => row d c
  | q::qs,d,c =>
    if c ≤ max x (2*d-1) then c else
    group row x qs (d*q) (group row x qs d c)

theorem group_le (row : Nat→Nat→Nat) (h : ∀d c,row d c≤c) (x : Nat)
    (qs : List Nat) (d c : Nat) : group row x qs d c≤c := by
  induction qs generalizing d c with
  | nil => exact h _ _
  | cons q qs ih =>
    unfold group
    split
    · exact le_rfl
    · exact (ih _ _).trans (ih _ _)

theorem group_good {row : Nat→Nat→Nat} (h : ∀d c,row d c≤c) {x p v}
    (lo : x≤p) (large : p≤v)
    (good : ∀d c k,1≤k → p+1=2^k*d → row d c≤v)
    {us qs : List Nat} (sub : us.Sublist qs) (positive : ∀q∈us,0<q)
    (d c k : Nat) (hk : 1≤k) (form : p+1=2^k*(d*us.prod)) :
    group row x qs d c≤v := by
  have up : 2*d≤p+1 := by
    have positiveProd := List.prod_pos positive
    have h2 : 2≤2^k := by simpa using Nat.pow_le_pow_right (by decide : 0<2) hk
    rw [form,←Nat.mul_assoc]
    exact (Nat.mul_le_mul_right d h2).trans (Nat.le_mul_of_pos_right _ positiveProd)
  induction sub generalizing d c with
  | slnil => exact good d c k hk (by simpa using form)
  | cons q hsub ih =>
    unfold group
    split
    · omega
    · exact (group_le row h x _ _ _).trans (ih positive d c form up)
  | @cons_cons us qs q hsub ih =>
    unfold group
    split
    · omega
    · have tail : ∀ i ∈ us, 0 < i := fun i hi=>positive i (List.mem_cons_of_mem q hi)
      have eq := form
      rw [List.prod_cons,←Nat.mul_assoc d] at eq
      have z : 2*(d*q)≤p+1 := by
        rw [eq]
        have h2 : 2≤2^k := by simpa using Nat.pow_le_pow_right (by decide : 0<2) hk
        simpa only [Nat.mul_assoc] using (Nat.mul_le_mul_right (d*q) h2).trans (Nat.le_mul_of_pos_right _ (List.prod_pos tail))
      exact ih tail _ _ eq z

def limits (row : Nat→Nat→Nat) (x : Nat) (seed : Nat→Nat) : List Nat→List (Nat×Nat)
  | [] => []
  | r::rs => (r, max 2 (group row x rs r (seed r))) :: limits row x seed rs

theorem keys (row : Nat→Nat→Nat) (x : Nat) (seed : Nat→Nat) (rs : List Nat) :
    (limits row x seed rs).map Prod.fst=rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [limits,ih]

theorem charge {row : Nat→Nat→Nat} (h : ∀d c,row d c≤c) {x p v}
    (lo : x≤p) (large : p≤v) (v2 : 2≤v)
    (good : ∀d c k,1≤k → p+1=2^k*d → row d c≤v)
    (seed : Nat→Nat) {us qs : List Nat} (sub : us.Sublist qs)
    (pos : ∀ q ∈ us, 0<q) (ne : us≠[]) (k : Nat) (hk : 1≤k)
    (form : p+1=2^k*us.prod) :
    ∃ pair∈limits row x seed qs,pair.1∈us ∧ pair.2≤v := by
  induction sub with
  | slnil => exact (ne rfl).elim
  | cons q sub ih =>
    obtain ⟨e,mem,inside,le⟩:=ih pos ne form
    exact ⟨e,List.mem_cons_of_mem _ mem,inside,le⟩
  | @cons_cons us qs r sub ih =>
    refine ⟨_,List.mem_cons_self, List.mem_cons_self, max_le v2 ?_⟩
    exact group_good h lo large good sub (fun q hq=>pos q (List.mem_cons_of_mem r hq))
      r (seed r) k hk (by simpa using form)

theorem lookup_of_member {P : List (Nat×Nat)} (nd : (P.map Prod.fst).Nodup)
    {r v : Nat} (mem : (r,v)∈P) : P.lookup r=some v := by
  induction P with
  | nil => simp at mem
  | cons e es ih =>
    rcases e with ⟨q,u⟩
    rcases List.mem_cons.mp mem with eq|tail
    · cases eq; simp
    · have diff : r≠q := by
        intro eq
        have bad : r∈es.map Prod.fst := List.mem_map_of_mem (f:=Prod.fst) tail
        exact (List.nodup_cons.mp nd).1 (eq ▸ bad)
      rw [List.lookup_cons,beq_eq_false_iff_ne.mpr diff]
      exact ih (List.nodup_cons.mp nd).2 tail

end PP77DyadicGroups
namespace PP77ZeroBudget
open Finset ElevenForest OMA.ElevenCensusReplay OMA.ElevenPartitionBridge
open OMA.ElevenReplaySound OMA.ElevenParentRapid
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

open PP77DyadicGroups

theorem grouped {a s S x} {side : Bool} (st : Realizes side a s S)
    (empty : s.parts=[]) (least : ∀p∈S,x≤p)
    (os : List Nat) (perm : os.Perm s.openPrimes) (row : Nat→Nat→Nat) (seed : Nat→Nat)
    (low : ∀d c,row d c≤c)
    (sound : ∀p∈S,∀d c k,1≤k → p+1=2^k*d → row d c≤PP77DeepHeight.fast s p) :
    let P := limits row x seed os
    let F := fun r=>max 2 ((P.lookup r).getD 2)
    (∏p∈S,AW p) ≤ (∏r∈s.openPrimes.toFinset,BW (F r))*
      OMA.ElevenReplayCap.val (PP77RootHeight.tail s x) := by
  intro P F
  have none {p} (h : p∈S) : cost p=0 := by
    have b := (Finset.single_le_sum (f:=cost) (fun _ _=>Nat.zero_le _) h).trans st.state.total.le
    simpa [empty] using b
  have moved : os.toFinset=s.openPrimes.toFinset := by
    ext r
    simpa only [List.mem_toFinset] using perm.mem_iff (a:=r)
  have nd : os.Nodup := perm.nodup_iff.mpr st.nodup
  have hbound := owned_forest st F 1 (OMA.ElevenReplayCap.val (PP77RootHeight.tail s x))
    (fun _ _=>le_max_left _ _)
  rw [one_mul] at hbound
  apply hbound
  · intro p root nonempty
    classical
    let us := os.filter (fun r=>decide (r∈used p))
    have incl := root_old st root
    have mem := (Finset.mem_filter.mp root).1
    have pp := (st.state.future _ mem).1
    have h5 := (st.state.future _ mem).2
    have eq : us.toFinset=used p := by
      ext r
      simp only [us,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,and_iff_right_iff_imp]
      intro hr
      exact List.mem_toFinset.mp (moved.symm ▸ incl hr)
    have val : us.prod = ∏r∈used p,r := by
      have ndus : us.Nodup := nd.filter _
      have h := List.prod_toFinset id ndus
      simpa only [eq,List.map_id_fun,id_eq] using h.symm
    have ne : us≠[] := by
      intro e
      rw [e,List.toFinset_nil] at eq
      exact nonempty.ne_empty eq.symm
    have shape := candidate_shape ((graph st.state).2.2 p mem)
    rw [none mem,pow_zero,mul_one,←val] at shape
    have even : 2∣p+1 := by
      obtain ⟨k,hk⟩:=pp.odd_of_ne_two (by omega)
      exact ⟨k+1,by omega⟩
    have p2 := pp.two_le
    have fast := PP77DeepHeight.fast_ge s p2
    obtain ⟨v,hv,inU,le⟩ := charge low (least p mem) fast (p2.trans fast) (sound p mem)
      seed (List.filter_sublist (l:=os) (p:=fun r=>decide (r∈used p)))
      (fun q h=>((used_iff.mp (eq ▸ List.mem_toFinset.mpr h)).1).pos) ne _
      (Nat.prime_two.factorization_pos_of_dvd (by omega) even) shape
    have inP : (v.1,v.2)∈P := hv
    have lookup := lookup_of_member (P:=P) (by rw [show P.map Prod.fst=os from keys _ _ _ _]; exact nd) inP
    exact ⟨v.1,eq ▸ List.mem_toFinset.mpr inU,by simpa [F,lookup] using max_le (p2.trans fast) le⟩
  · intro R sub ternary
    have e : R=∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro p hp
      have z := Nat.prime_three.factorization_pos_of_dvd (by omega : p+1≠0) (ternary p hp).1
      have zn := none (sub hp)
      exact (Nat.ne_of_gt z) zn)
    simp [e]
  · intro R sub shape
    exact PP77RootHeight.tail_bound s x R (fun p h=>(st.state.future p (sub h)).1) shape
      (fun p h=>least p (sub h))

theorem dyadic_start {p d x k : Nat} (hd : 0<d) (hx : x≤p) (hk : 1≤k)
    (form : p+1=2^k*d) : max 1 (Nat.log2 (x/d)+1) ≤ k := by
  apply max_le hk
  by_cases h0 : x/d=0
  · simpa [h0] using hk
  have less : x/d < 2^k := (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
  exact (Nat.log2_lt (by omega)).mpr less


open OMA.ElevenReplayCap
private theorem rapid_inc_val (v : Ratio) {p : ℕ} (hp : 1≤p) :
    val (includePath v p)=val v * BW p := by
  simp [OMA.ElevenReplayCap.val,includePath,BW,Nat.cast_sub hp,div_mul_div_comm]

private theorem rapid_fold_factor {α : Type} (xs : List α) (step : Ratio → α → Ratio) (f : α → ℚ)
    (h : ∀v,∀x∈xs,val (step v x)=val v*f x) (v : Ratio) :
    val (xs.foldl step v)=val v*(xs.map f).prod := by
  induction xs generalizing v with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons,ih (fun v y hy => h v y (by simp [hy])),h v x (by simp)]
    simp [mul_assoc]


def reject (side : Bool) (p : Nat) := (excluded side).contains p || excludesComposite p
def row (side : Bool) (s : Node) (x d c : Nat) :=
  against (PP77DeepHeight.fast s) (reject side) 17 (2^(max 1 (Nat.log2 (x/d)+1))*d) c
theorem row_sound {a s S x} {side : Bool} (st : Realizes side a s S)
    (least : ∀p∈S,x≤p) {p} (mem : p∈S) (d c k : Nat) (one : 1≤k)
    (form : p+1=2^k*d) : row side s x d c≤PP77DeepHeight.fast s p := by
  have hd : 0<d := by by_contra! z; simp [show d=0 by omega] at form
  obtain ⟨n,e⟩:=Nat.exists_eq_add_of_le (dyadic_start hd (least p mem) one form)
  have free : p∉excluded side := fun h=>Finset.disjoint_left.mp st.fixed (List.mem_toFinset.mpr h) mem
  have composite : excludesComposite p=false := Bool.eq_false_iff.mpr
    (fun h=>excludesComposite_sound h (st.state.future p mem).1)
  have ok : reject side p=false := by simp [reject,free,composite]
  apply against_good _ _ ok (PP77DeepHeight.fast_ge _ (st.state.future p mem).1.two_le) _ _ _ n
  rw [form,e,pow_add]
  ring


end PP77ZeroBudget

/-! Use one table of checked dyadic primality tests for the catalogue and the root weights. -/
namespace PP77SharedRows
open OMA.ElevenCensusReplay OMA.ElevenReplaySound PP77DyadicGroups
open OMA.ElevenCensusReplay.RowCache
open PP77ZeroBudget

theorem listed (accept : Nat→Bool) (n z H p j : Nat) (jlt : j<n)
    (pos : 0<p) (high : p ≤ H) (yes : accept p=true) (form : p+1=2^j*z) :
    p∈scan 0 H accept n z := by
  have fits : z ≤ H+1 := by
    have u : z ≤ p+1 := by rw [form]; exact Nat.le_mul_of_pos_left _ (by positivity)
    omega
  induction n generalizing z j with
  | zero => omega
  | succ n ih =>
    rw [scan,if_pos fits]
    cases j with
    | zero =>
      have eq : z-1=p := by simpa using congrArg (fun t:Nat=>t-1) form.symm
      simp [eq,pos,yes]
    | succ j =>
      have eq : p+1=2^j*(2*z) := by simpa [pow_succ,Nat.mul_assoc] using form
      have f : 2*z ≤ H+1 := by
        have h : 2*z ≤ p+1 := by rw [eq]; exact Nat.le_mul_of_pos_left _ (by positivity)
        omega
      have mem:=ih (2*z) j (by omega) eq f
      dsimp only
      split <;> first | exact mem | exact List.mem_cons_of_mem _ mem

def improve (s : Node) (x q cap : Nat) : Nat :=
  if x ≤ q && q<cap then min cap (PP77DeepHeight.fast s q) else cap

def scanned (s : Node) (x : Nat) : List Nat→Nat→Nat
  | [],c => c
  | q::qs,c => scanned s x qs (improve s x q c)

theorem improves (s : Node) (x q cap : Nat) : improve s x q cap ≤ cap := by
  unfold improve; split <;> first | exact min_le_left _ _ | exact le_rfl

theorem scanned_le (s : Node) (x : Nat) (qs : List Nat) (c : Nat) : scanned s x qs c ≤ c := by
  induction qs generalizing c with
  | nil => exact le_rfl
  | cons q qs ih => exact (ih _).trans (improves _ _ _ _)

theorem price_mem (s : Node) {x p} (least : x ≤ p) (p2 : 2 ≤ p) (qs : List Nat) (c : Nat)
    (mem : p∈qs) : scanned s x qs c ≤ PP77DeepHeight.fast s p := by
  induction qs generalizing c with
  | nil => simp at mem
  | cons q qs ih =>
    rcases List.mem_cons.mp mem with eq|tail
    · subst q
      apply (scanned_le s x qs (improve s x p c)).trans
      unfold improve
      split
      · exact min_le_right _ _
      · have large := PP77DeepHeight.fast_ge s p2
        simp_all
        omega
    · exact ih _ tail

def shared (side : Bool) (s : Node) (x d c : Nat) :=
  match lookup d table with
  | none => PP77ZeroBudget.row side s x d c
  | some (H,ps) =>
    let maxP:=min H (2^128-1)
    if maxP<x then PP77ZeroBudget.row side s x d c else
    let v:=scanned s x ps c
    if v ≤ maxP+1 then v else PP77ZeroBudget.row side s (maxP+1) d v

theorem shared_le (side : Bool) (s : Node) (x d c : Nat) : shared side s x d c ≤ c := by
  unfold shared
  split
  · exact against_le _ _ _ _ _
  · dsimp only
    split
    · exact against_le _ _ _ _ _
    · split
      · exact scanned_le _ _ _ _
      · exact (against_le _ _ _ _ _).trans (scanned_le _ _ _ _)

theorem shared_good {side : Bool} {a s S x} (st : Realizes side a s S) (least : ∀p∈S,x ≤ p)
    {p} (mem : p∈S) (d c k : Nat) (one : 1 ≤ k) (form : p+1=2^k*d) :
    shared side s x d c  ≤  PP77DeepHeight.fast s p := by
  unfold shared
  cases e : lookup d table with
  | none => exact PP77ZeroBudget.row_sound st least mem d c k one form
  | some ent =>
    obtain ⟨H,ps⟩:=ent
    let m:=min H (2^128-1)
    change (if m<x then _ else _) ≤ _
    split
    · exact PP77ZeroBudget.row_sound st least mem d c k one form
    · obtain ⟨hd,eq⟩:=lookup_sound d table all_checked e
      have p2 := (st.state.future _ mem).1.two_le
      by_cases ph : p ≤ m
      · have ksmall : k ≤ 128 := by
          have h : 2^k ≤ p+1 := by rw [form]; exact Nat.le_mul_of_pos_right _ hd
          have upper := ph.trans (min_le_right H _)
          have ulim : 2^k ≤ 2^128 := by omega
          exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp ulim
        have present : p∈ps := by
          rw [eq]
          cases k with
          | zero => omega
          | succ j =>
            apply listed _ 128 (2*d) H p j (by omega) (by omega) (ph.trans (min_le_left _ _))
            · have c0 : excludesComposite p=false := Bool.eq_false_iff.mpr (fun h=>excludesComposite_sound h (st.state.future _ mem).1)
              simp [c0]
            · simpa [pow_succ,Nat.mul_assoc] using form
        have ub := price_mem s (least p mem) p2 ps c present
        dsimp only
        split
        · exact ub
        · exact (against_le _ _ _ _ _).trans ub
      · have pbound : m+1 ≤ p := by omega
        dsimp only
        split
        · exact le_trans (by assumption) (pbound.trans (PP77DeepHeight.fast_ge s p2))
        · have raw : 0<d := hd
          obtain ⟨n,ee⟩:=Nat.exists_eq_add_of_le (PP77ZeroBudget.dyadic_start hd pbound one form)
          have free : p∉excluded side := fun t=>Finset.disjoint_left.mp st.fixed (List.mem_toFinset.mpr t) mem
          have comp : excludesComposite p=false := Bool.eq_false_iff.mpr (fun h=>excludesComposite_sound h (st.state.future p mem).1)
          have ok : PP77ZeroBudget.reject side p=false := by simp [PP77ZeroBudget.reject,free,comp]
          apply against_good _ _ ok (PP77DeepHeight.fast_ge s p2) _ _ _ n
          rw [form,ee,pow_add]; ring

end PP77SharedRows
namespace PP77DyadicPrices
open OMA.ElevenCensusReplay OMA.ElevenReplaySound OMA.ElevenParentRapid
open PP77DeepHeight PP77DyadicGroups

def guide : Node := ⟨[],[],1,0,23⟩

def ceilingPrice (z : Nat) :=
  against (fast guide) excludesComposite 128 z (2^180)

abbrev Entries := List (Nat×Nat)

def pick (k : Nat) : Entries → Option Nat
  | []=>none
  | (i,h)::es=>if i≤k then some h else pick k es

def checks (d : Nat) (entries : Entries) : Bool :=
  entries.all (fun p=>decide (p.2≤ceilingPrice (2^p.1*d)))

private theorem pick_bound {d k h : Nat} (xs : Entries) (valid : checks d xs=true)
    (found : pick k xs=some h) : ∃i≤k,h≤ceilingPrice (2^i*d) := by
  induction xs with
  | nil=>simp [pick] at found
  | cons a xs ih=>
    obtain ⟨i,w⟩:=a
    simp only [checks,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at valid
    simp only [pick] at found
    split at found
    · rename_i small
      cases found;exact ⟨i,small,valid.1⟩
    · exact ih valid.2 found

inductive Prices where
  | nil
  | branch (d : Nat) (es : Entries) (left right : Prices)

def Prices.lookup (d k : Nat) : Prices → Option Nat
  | .nil=>none
  | .branch r es l t=>if d<r then l.lookup d k else if r<d then t.lookup d k else pick k es

def Prices.valid : Prices → Bool
  | .nil=>true
  | .branch d es l r=>checks d es && l.valid && r.valid

theorem branch_valid {d es l r} (numeric : checks d es=true)
    (left : Prices.valid l=true) (right : Prices.valid r=true) :
    Prices.valid (.branch d es l r)=true := by simp [Prices.valid,numeric,left,right]

theorem numeric_sound (t : Prices) (yes : t.valid=true) {d k h}
    (found : t.lookup d k=some h) : ∃i≤k,h≤ceilingPrice (2^i*d) := by
  induction t with
  | nil=>simp [Prices.lookup] at found
  | branch q es l r il ir=>
    simp only [Prices.valid,Bool.and_eq_true] at yes
    unfold Prices.lookup at found
    split at found
    · exact il yes.1.2 found
    · split at found
      · exact ir yes.2 found
      · have eq : d=q := by omega
        subst q;exact pick_bound es yes.1.1 found

def exponent (x d : Nat) := max 1 (Nat.log2 (x/d)+1)
def start (x d : Nat) := 2^(exponent x d)*d
def value (t : Prices) (side : Bool) (s : Node) (x d c : Nat) : Nat :=
  if enabled s && s.parts.isEmpty then
    match t.lookup d (exponent x d) with
    | some h=>if h+1<start x d then PP77SharedRows.shared side s x d c else min c h
    | none=>PP77SharedRows.shared side s x d c
  else PP77SharedRows.shared side s x d c

theorem value_le (t : Prices) (side : Bool) (s : Node) (x d c : Nat) :
    value t side s x d c≤c := by
  unfold value
  split
  · split
    · split
      · exact PP77SharedRows.shared_le ..
      · exact min_le_left _ _
    · exact PP77SharedRows.shared_le ..
  · exact PP77SharedRows.shared_le ..

theorem value_good (t : Prices) (valid : t.valid=true) {side a s S x}
    (st : Realizes side a s S) (least : ∀p∈S,x≤p)
    {p} (mem : p∈S) (d c k : Nat) (one : 1≤k) (form : p+1=2^k*d) :
    value t side s x d c≤fast s p := by
  unfold value
  split
  · rename_i active
    simp only [Bool.and_eq_true,List.isEmpty_iff] at active
    split
    · rename_i h found
      split
      · exact PP77SharedRows.shared_good st least mem d c k one form
      · obtain ⟨en,empty⟩:=active
        have pos : 0<d := by
          cases d with
          | zero=>simp at form
          | succ n=>omega
        have small := PP77ZeroBudget.dyadic_start pos (least p mem) one form
        change exponent x d≤k at small
        obtain ⟨i,le,cap⟩:=numeric_sound _ valid found
        obtain ⟨j,eq⟩:=Nat.exists_eq_add_of_le (le.trans small)
        have pretty : p+1=2^j*(2^i*d) := by rw [form,eq,pow_add];ring
        have prime := (st.state.future p mem).1
        have notReject : excludesComposite p=false := Bool.eq_false_iff.mpr (fun yes=>excludesComposite_sound yes prime)
        have bound := against_good (fast guide) excludesComposite notReject (fast_ge guide prime.two_le) 128
          (2^i*d) (2^180) j pretty
        have same : fast guide p=fast s p := by
          rw [fast_eq,fast_eq];change (if enabled guide then height false 3 p else p) = _;rw [show enabled guide=true by decide];simp [effective,en,empty]
        rw [←same]
        exact (min_le_right _ _).trans (cap.trans bound)
    · exact PP77SharedRows.shared_good st least mem d c k one form
  · exact PP77SharedRows.shared_good st least mem d c k one form

private def B0 : Prices := (.branch 4583 [(21,38632807057413460),(13,9210778964),(7,35979604)] (.branch 1097 [(7,2153044)] (.branch 127 [(26,9595848693191119074230271),(6,8167707988)] (.branch 61 [(26,64275617240404),(20,3923072340),(18,61298004),(14,10508228),(10,957780)] (.branch 47 [(15,106351628499626801583444),(8,1475924)] .nil .nil) (.branch 73 [(20,304955897105312858222906),(12,73356628),(8,286548)] .nil .nil)) (.branch 863 [(6,19029197735)] (.branch 191 [(6,7215775985824817886527487)] .nil .nil) .nil)) (.branch 2927 [(6,24095124444500)] (.branch 2867 [(21,16183682198029),(19,5762012500),(15,1440503124),(7,90031444),(3,241154)] (.branch 1151 [(11,679430477722870205120511),(4,2259028)] .nil .nil) .nil) (.branch 4453 [(8,293257503659348),(2,1092468)] (.branch 3431 [(3,247229605144130748415)] .nil .nil) .nil))) (.branch 8977 [(1,82798210774845322428415)] (.branch 6143 [(15,3236435382850900),(13,192906580),(9,48226644),(3,3014164)] (.branch 5969 [(1,3071058203988)] (.branch 4603 [(3,347792846730383630698283007)] .nil .nil) .nil) (.branch 8191 [(8,2157711396787540),(6,1377959),(2,344488)] (.branch 7747 [(14,2040750847382868),(2,112281441)] .nil .nil) .nil)) (.branch 11467 [(1,826284430832919642111)] (.branch 9343 [(16,10771745617541771296767),(1,586790228)] (.branch 9271 [(16,38159531726164),(4,582268244)] .nil .nil) .nil) (.branch 13163 [(9,25834580),(1,6458644)] (.branch 11651 [(1,371336339367801207570)] .nil .nil) .nil))))
private def B1 : Prices := (.branch 51559 [(1,3162284)] (.branch 18541 [(8,18194900),(1,3119124)] (.branch 16381 [(12,276170199610512724),(1,64300884)] (.branch 13943 [(19,7345860091663700),(13,7005558100),(7,109461844),(5,1710340),(1,427584)] (.branch 13751 [(1,6909089108)] .nil .nil) (.branch 15493 [(8,571590811867964166373375),(1,3800948)] .nil .nil)) (.branch 18047 [(11,2266895700),(5,35420244),(1,553440)] (.branch 17551 [(8,254376092),(4,2952578)] .nil .nil) .nil)) (.branch 31231 [(1,1944107066788090800)] (.branch 24571 [(6,395056600404),(3,1507020)] (.branch 24257 [(13,547705028360834),(5,190433620),(1,510088)] .nil .nil) .nil) (.branch 48767 [(7,6272671110484),(1,5982084)] (.branch 36671 [(15,294801200468),(3,1062985096),(1,259516)] .nil .nil) .nil))) (.branch 74167 [(14,298117322068),(1,1074942266)] (.branch 70207 [(1,19392632101046425310548)] (.branch 54097 [(18,14250483876451668),(2,13590320468)] (.branch 53861 [(4,3790130930153160703)] .nil .nil) .nil) (.branch 73327 [(1,660470899752392720383)] (.branch 70211 [(11,9030912529748),(3,137800788),(1,538283)] .nil .nil) .nil)) (.branch 108193 [(1,249476072695857189748735)] (.branch 106871 [(2,940047257376391167)] (.branch 84023 [(1,42216740180)] .nil .nil) .nil) (.branch 137569 [(1,23143035)] (.branch 131071 [(24,8838997431939323220),(20,2107381208404),(10,131711325524),(6,118730160),(1,7420634)] .nil .nil) .nil))))
private def B2 : Prices := (.branch 13723 [(1,834225373950266)] B0 B1)
private def B3 : Prices := (.branch 219841 [(14,2423753105172),(4,3451796820),(1,3370894)] (.branch 196583 [(13,6321387951444),(5,1543307604),(1,6028544)] (.branch 149503 [(24,353003978144230284191596543),(1,2403733951828)] (.branch 146177 [(19,1175128986964),(17,73445561684),(11,16948975772),(9,286896724),(3,71724180),(1,1120689)] (.branch 144383 [(11,1160706872660),(9,283375700),(3,70843924),(1,759040)] .nil .nil) (.branch 146683 [(4,35986228),(2,2249138)] .nil .nil)) (.branch 195071 [(7,1568191894868),(1,23928708)] (.branch 183487 [(18,737533580628),(10,46095848788),(2,180061908)] .nil .nil) .nil)) (.branch 215443 [(3,7580226675934232575)] (.branch 215401 [(1,907870965849216340)] (.branch 209291 [(1,1840943104710934527)] .nil .nil) .nil) (.branch 216341 [(3,1605399861404),(1,1658613)] (.branch 215447 [(1,6765610324)] .nil .nil) .nil))) (.branch 288721 [(6,1216899703951938900),(1,17708220)] (.branch 279563 [(13,1259039822626577973247),(1,2194755924)] (.branch 262111 [(22,1078851582383444),(2,1053565998420),(1,1004757)] (.branch 223087 [(18,1028807198792910685339647),(10,56044213588),(1,202082499)] .nil .nil) .nil) (.branch 280843 [(1,4515440186708)] (.branch 280783 [(1,16278156838)] .nil .nil) .nil)) (.branch 293311 [(10,1178975688020),(1,287835860)] (.branch 288767 [(13,2321421784404),(1,1554523515)] (.branch 288751 [(1,19016033559205204)] .nil .nil) .nil) (.branch 336019 [(12,21610276148564),(1,1217526074)] (.branch 334559 [(1,376679946933361442815)] .nil .nil) .nil))))
private def B4 : Prices := (.branch 499711 [(8,128550977230164),(1,84065666)] (.branch 435737 [(5,3502925763924),(3,13123372),(1,3340649)] (.branch 384977 [(13,33159234939),(9,3010566076),(1,129528260)] (.branch 374723 [(13,173793990812),(7,2941825364),(1,31519556)] (.branch 366973 [(24,1510464657118548),(8,5900252566868),(1,90030708)] .nil .nil) (.branch 374783 [(1,11493344)] .nil .nil)) (.branch 393143 [(1,202272580916564)] (.branch 388111 [(16,368646665394332),(12,16714587924),(10,1523465044),(4,261165435),(2,4080708),(1,1487757)] .nil .nil) .nil)) (.branch 445001 [(1,3411673)] (.branch 441887 [(13,608977049540),(9,3469107540),(5,215975565),(1,7070191)] (.branch 439121 [(3,220633126228),(1,3366593)] .nil .nil) .nil) (.branch 499651 [(1,7845186900)] (.branch 448439 [(13,56328721748),(1,3520545108)] .nil .nil) .nil))) (.branch 569983 [(1,2346055913264468)] (.branch 547597 [(1,8598003028)] (.branch 524287 [(6,539492676359508),(2,32156268),(1,2009765)] (.branch 524221 [(20,134856190547284),(1,526781994324)] .nil .nil) .nil) (.branch 569923 [(1,10026191446991699967)] (.branch 565531 [(1,159182825054153998335)] .nil .nil) .nil)) (.branch 582167 [(1,50143806843)] (.branch 582041 [(1,4679075714388)] (.branch 577531 [(2,594280889800020),(1,2213867)] .nil .nil) .nil) (.branch 584707 [(1,164580389207557537791)] (.branch 584581 [(1,2349747492180)] .nil .nil) .nil))))
private def B5 : Prices := (.branch 364109 [(1,178656148)] B3 B4)
private def B6 : Prices := (.branch 140407 [(6,79042114110026153983),(1,8611628)] B2 B5)
private def B7 : Prices := (.branch 850523 [(1,437595181241684)] (.branch 776221 [(10,199683353171284),(8,703136806),(1,190432884)] (.branch 743711 [(1,23354508628)] (.branch 655321 [(1,643088340)] (.branch 618661 [(1,2428450644)] .nil .nil) (.branch 728171 [(3,86456519844469),(1,5582643)] .nil .nil)) (.branch 770047 [(22,13293936298654778611028),(18,3095235745108),(1,176870614005)] (.branch 769907 [(17,1547336504660),(15,96708531540),(13,24177132884),(9,5579338357),(3,377767700),(1,5902619)] .nil .nil) .nil)) (.branch 786271 [(1,3086375764)] (.branch 780287 [(1,382860820)] (.branch 780161 [(7,1605575365711188),(3,95699748),(1,5981233)] .nil .nil) .nil) (.branch 837103 [(1,3285908308)] (.branch 786431 [(1,7253545694315738193461247)] .nil .nil) .nil))) (.branch 1048447 [(18,9670216741924279131570175),(14,240815774416),(2,16462015828),(1,4019045)] (.branch 892351 [(8,13561572663956400),(1,218923444)] (.branch 879173 [(11,31675545561553608638463),(1,1725523540)] (.branch 865363 [(1,31177987874721716240383)] .nil .nil) .nil) (.branch 1040257 [(1,261334750548)] (.branch 999241 [(10,67385528704965104980),(6,980588500),(1,61286780)] .nil .nil) .nil)) (.branch 1130989 [(6,18620649607353684),(1,10276639)] (.branch 1100921 [(11,2265701101688148)] (.branch 1048573 [(24,154742062188814765333151743),(12,16859130058068),(1,4115998548)] .nil .nil) .nil) (.branch 1154837 [(1,9066240340)] (.branch 1140079 [(1,18770307742782804)] .nil .nil) .nil))))
private def B8 : Prices := (.branch 1742821 [(2,1578727698),(1,6680812)] (.branch 1456309 [(1,5582516)] (.branch 1178623 [(24,317929844747491693908),(20,18950095459668),(1,1184380966228)] (.branch 1173313 [(8,2642065994794479386623),(1,287852788)] (.branch 1155071 [(3,10160111963254816767),(1,8855543)] .nil .nil) (.branch 1173463 [(1,5160944853059633151)] .nil .nil)) (.branch 1195813 [(8,17747519189306),(1,270805650)] (.branch 1186561 [(1,18630589780)] .nil .nil) .nil)) (.branch 1564481 [(1,12576992089428)] (.branch 1479677 [(1,13327745571657386819583)] (.branch 1467857 [(1,46094624084)] .nil .nil) .nil) (.branch 1671701 [(1,205061988)] (.branch 1572607 [(14,14504739428762078419091455),(1,24692026708)] .nil .nil) .nil))) (.branch 1793683 [(1,27503138)] (.branch 1770761 [(1,3363909489091189)] (.branch 1758727 [(1,1809734622860628)] (.branch 1756483 [(1,28241024079188)] .nil .nil) .nil) (.branch 1784513 [(1,896615470420)] (.branch 1780007 [(1,13974241620)] .nil .nil) .nil)) (.branch 2096893 [(1,4835106065119130352091135)] (.branch 2080387 [(14,8768403837633779028),(6,32664849748),(1,127597068)] (.branch 1983103 [(1,33433487049521190228)] .nil .nil) .nil) (.branch 2246527 [(2,137786988)] (.branch 2190197 [(1,11790518797)] .nil .nil) .nil))))
private def B9 : Prices := (.branch 1155061 [(8,304271552152950100),(1,283374964)] B7 B8)
private def B10 : Prices := (.branch 3120643 [(1,7027063325978173374463)] (.branch 2912683 [(1,1639694759181047300095)] (.branch 2514133 [(1,646762336703828)] (.branch 2292049 [(1,35144750)] (.branch 2291969 [(1,1124592788)] .nil .nil) (.branch 2373247 [(2,668009644053634220031)] .nil .nil)) (.branch 2621093 [(1,321520740)] (.branch 2596091 [(1,182683663440935911423)] .nil .nil) .nil)) (.branch 3079627 [(1,3550568194467870332157951)] (.branch 2974787 [(1,364907204)] (.branch 2959163 [(1,23231402324)] .nil .nil) .nil) (.branch 3120517 [(2,13152338116995274068),(1,11961980)] (.branch 3104887 [(2,3579690991674239286771711),(1,11902065)] .nil .nil) .nil))) (.branch 3369727 [(1,3467457781388628)] (.branch 3145721 [(7,6473910058308948),(1,385875108)] (.branch 3128771 [(1,7045365954863807070207)] (.branch 3121087 [(1,219626972659232800767)] .nil .nil) .nil) (.branch 3299917 [(2,212226444449108),(1,12649680)] (.branch 3299729 [(1,23912374586)] .nil .nil) .nil)) (.branch 3485849 [(1,7346068723995071828)] (.branch 3446977 [(1,3382633428)] (.branch 3446369 [(1,105688648)] .nil .nil) .nil) (.branch 3559991 [(2,6987075668)] (.branch 3541331 [(1,29851965360994342228)] .nil .nil) .nil))))
private def B11 : Prices := (.branch 5192183 [(1,166961553429844)] (.branch 4620281 [(1,10403947894973491314687)] (.branch 4472947 [(1,19672228947703103487)] (.branch 4194271 [(16,604458154006108084109311),(4,263422588244),(1,64312154)] (.branch 3966337 [(1,3892298708)] .nil .nil) .nil) (.branch 4524187 [(1,4655400101434708)] (.branch 4493023 [(9,18493329059960148),(1,1102288308)] .nil .nil) .nil)) (.branch 4693061 [(1,2357994083668)] (.branch 4657217 [(3,599036039353684),(1,35705329)] (.branch 4620283 [(1,19017132533962068)] .nil .nil) .nil) (.branch 5125111 [(1,314340140)] (.branch 4746493 [(2,1164472948)] .nil .nil) .nil))) (.branch 6290681 [(1,809140873418068)] (.branch 5965121 [(1,53729033425639840940031)] (.branch 5352871 [(1,5252950740)] (.branch 5275033 [(1,5939159163291767406591)] .nil .nil) .nil) (.branch 6209773 [(16,111865325475421468229631),(1,390006863188)] (.branch 6160337 [(9,887798125365653734948863),(1,2015114679)] .nil .nil) .nil)) (.branch 6840347 [(1,209770640)] (.branch 6599773 [(1,6121860084026)] (.branch 6291437 [(1,771749604)] .nil .nil) .nil) (.branch 7026641 [(1,1012645689256519980285951)] (.branch 6870319 [(1,421379564)] .nil .nil) .nil))))
private def B12 : Prices := (.branch 3949081 [(1,4063614542894420)] B10 B11)
private def B13 : Prices := (.branch 2279863 [(1,32268829)] B9 B12)
private def B14 : Prices := (.branch 597943 [(1,10080827645791393108)] B6 B13)
private def B15 : Prices := (.branch 9312529 [(1,81913871356009644031)] (.branch 8807363 [(1,185206260)] (.branch 7898089 [(1,1984168449364)] (.branch 7070593 [(8,113682163258708),(4,1734652148),(1,108415758)] (.branch 7070207 [(9,59598940189171733844),(1,3469114900)] .nil .nil) (.branch 7120031 [(1,57238517798228)] .nil .nil)) (.branch 7995391 [(12,8034451150164),(6,31384574804),(2,289815233),(1,30648997)] (.branch 7995331 [(6,128550253712724),(1,336260776)] .nil .nil) .nil)) (.branch 9119683 [(12,657142415368592753164287),(8,35797795668),(4,2237362228),(1,139835138)] (.branch 8916797 [(9,10039420911634589155327),(1,273448440)] (.branch 8916289 [(1,34999406420)] .nil .nil) .nil) (.branch 9239071 [(1,9066608340)] (.branch 9168337 [(1,562324668)] .nil .nil) .nil))) (.branch 10332527 [(1,55623240205)] (.branch 9427841 [(1,310440727212807508)] (.branch 9388031 [(1,10569983228335666233343)] (.branch 9314497 [(2,9584641456821588),(1,35705570)] .nil .nil) .nil) (.branch 9568183 [(1,161311703132892648788)] (.branch 9492991 [(2,596210464084)] .nil .nil) .nil)) (.branch 10670921 [(1,11732801718579101695)] (.branch 10539959 [(1,741683678514067275775)] (.branch 10485089 [(1,337161988953428)] .nil .nil) .nil) (.branch 12319217 [(9,1661535006622414624084),(1,6044629140)] (.branch 10753793 [(1,5532840378062164)] .nil .nil) .nil))))
private def B16 : Prices := (.branch 15792893 [(1,121078845)] (.branch 13410301 [(1,205624614)] (.branch 13199621 [(1,414503298388)] (.branch 13196801 [(1,6630635885908)] (.branch 12581357 [(1,25187254532442)] .nil .nil) (.branch 13198517 [(1,26525992310100)] .nil .nil)) (.branch 13409537 [(1,102806449)] (.branch 13394551 [(10,3528455054029051220),(2,13144519380),(1,51345777)] .nil .nil) .nil)) (.branch 13785617 [(1,1691035684)] (.branch 13740511 [(1,3451909494100)] (.branch 13608307 [(1,12327032555)] .nil .nil) .nil) (.branch 14165897 [(7,31898764225284413587455),(3,1737683364),(1,74472143)] (.branch 14140381 [(4,31841307301238420799487),(2,148676004)] .nil .nil) .nil))) (.branch 16777183 [(1,9671387533712207384674303)] (.branch 15990781 [(1,288064301411852829589503)] (.branch 15988771 [(1,2250219472428506021887)] (.branch 15795173 [(1,1984042210644)] .nil .nil) .nil) (.branch 16646017 [(10,2342718623700091928575),(2,16335291348),(1,63809730)] (.branch 16048393 [(1,246075358)] .nil .nil) .nil)) (.branch 18241217 [(5,320902883140563894271),(1,559397320)] (.branch 17832443 [(1,2239945053524)] (.branch 17611981 [(1,1106126337364)] .nil .nil) .nil) (.branch 18480127 [(1,4868121186910164308)] (.branch 18336641 [(1,147409772827988)] .nil .nil) .nil))))
private def B17 : Prices := (.branch 12484543 [(1,7028172900336366780415)] B15 B16)
private def B18 : Prices := (.branch 23302849 [(4,22867862484),(1,357310350)] (.branch 20664863 [(7,2908320915826948440063),(1,2534889860)] (.branch 19134103 [(8,2692885598152146550783),(1,4694233268)] (.branch 18854531 [(11,592082552148),(1,37005159508)] (.branch 18771967 [(6,18421556948),(1,1151347308)] .nil .nil) (.branch 18986881 [(4,20006450749920073044),(1,291132174)] .nil .nil)) (.branch 20501539 [(2,20118843604),(1,78589231)] (.branch 20497159 [(1,314289770)] .nil .nil) .nil)) (.branch 21076633 [(1,338873590043988)] (.branch 20768711 [(1,91341756953677266943)] (.branch 20768689 [(6,20381006804),(1,1273812924)] .nil .nil) .nil) (.branch 21411703 [(1,1344769144148)] (.branch 21078823 [(1,19552430839964)] .nil .nil) .nil))) (.branch 24966041 [(1,822083860309562708)] (.branch 23674771 [(1,3982772903)] (.branch 23486417 [(3,11800577987924),(1,180062529)] (.branch 23483597 [(1,184361892180)] .nil .nil) .nil) (.branch 24641489 [(1,1775606410852066817736703)] (.branch 24638387 [(1,202823710583117140)] .nil .nil) .nil)) (.branch 26789029 [(1,112910254048925799764)] (.branch 25161727 [(1,106051510410463761748)] (.branch 25034561 [(1,12578431587668)] .nil .nil) .nil) (.branch 26789201 [(1,3286141988)] (.branch 26789101 [(1,1682498418004)] .nil .nil) .nil))))
private def B19 : Prices := (.branch 28332103 [(4,28470514767188),(1,434425578)] (.branch 27919807 [(1,1712414828)] (.branch 27475307 [(1,210644019)] (.branch 27361769 [(1,839094248)] (.branch 26955107 [(1,13543395841364)] .nil .nil) .nil) (.branch 27577153 [(4,31049113993684788969471),(1,422849678)] (.branch 27481229 [(1,241727446648600133631)] .nil .nil) .nil)) (.branch 28280831 [(7,931233539240056148),(1,3469115268)] (.branch 28280761 [(8,104931404102418),(6,6938213364),(4,1734553340),(2,433638334)] (.branch 28103321 [(1,55157451348)] .nil .nil) .nil) (.branch 28332049 [(12,7117615125844),(1,111212736340)] (.branch 28281221 [(1,216822693)] .nil .nil) .nil))) (.branch 32257751 [(1,283742178483223134207)] (.branch 31977481 [(6,125522272084),(1,1961285500)] (.branch 31975711 [(1,7844707764)] (.branch 28555073 [(11,896705439060),(1,56044089940)] .nil .nil) .nil) (.branch 31981567 [(1,2304514771582792826355711)] (.branch 31981507 [(6,1125249242249585229823),(1,1810645318)] .nil .nil) .nil)) (.branch 33548287 [(1,8837446124111746388)] (.branch 33292033 [(1,535274810856788)] (.branch 33288097 [(1,299832522490145851572223)] .nil .nil) .nil) (.branch 35046017 [(1,751300874134413)] (.branch 33554167 [(6,579272380325388342351188),(1,2057988908)] .nil .nil) .nil))))
private def B20 : Prices := (.branch 26817737 [(1,117945654648554651647)] B18 B19)
private def B21 : Prices := (.branch 18628867 [(1,306706435685045588)] B17 B20)
private def B22 : Prices := (.branch 37258607 [(15,19629671823300711764)] (.branch 36673409 [(1,77285442615896266068)] (.branch 36478903 [(1,143191853908)] (.branch 35946881 [(1,4409484068)] (.branch 35667061 [(1,136723732)] .nil .nil) (.branch 36191647 [(1,35516069588)] .nil .nil)) (.branch 36667567 [(1,2248944108)] (.branch 36482387 [(7,3294980715918041320),(1,4475172804)] .nil .nil) .nil)) (.branch 36962047 [(1,20807782637006344945663)] (.branch 36954737 [(1,1160477287764)] (.branch 36673489 [(1,2249307324)] .nil .nil) .nil) (.branch 37250497 [(1,81914709183870009343)] (.branch 36962257 [(1,2663411309631560117911551)] .nil .nil) .nil))) (.branch 38273023 [(1,35501537976949)] (.branch 37703173 [(1,2185809551989)] (.branch 37421311 [(6,2464424039416157524),(1,2295173740)] (.branch 37258751 [(1,20483214980455333887)] .nil .nil) .nil) (.branch 38272951 [(8,2403745445204),(6,9389630644),(1,2347407660)] (.branch 38268133 [(1,10322708434729649395028)] .nil .nil) .nil)) (.branch 41940497 [(1,1317043447124)] (.branch 41537423 [(3,326096462164),(1,318453575)] (.branch 41321131 [(1,40549803220)] .nil .nil) .nil) (.branch 42674413 [(1,1501472425664489455615)] (.branch 42200303 [(1,1325202048340)] .nil .nil) .nil))))
private def B23 : Prices := (.branch 50317313 [(1,110648941443888971775)] (.branch 48892079 [(1,23989713428)] (.branch 46972867 [(1,46096040148)] (.branch 46964327 [(1,5760957444)] (.branch 46605571 [(1,714618754)] .nil .nil) (.branch 46972543 [(8,105772763575722300145663),(1,11523930548)] .nil .nil)) (.branch 47349481 [(1,2973799937364)] (.branch 46972927 [(1,3020953945986388)] .nil .nil) .nil)) (.branch 49930303 [(1,1798928751882367668322303)] (.branch 49282931 [(1,24761847272788)] (.branch 49277009 [(1,7101565419850642487246847)] .nil .nil) .nil) (.branch 50063201 [(1,25153888212308)] (.branch 49938431 [(1,878526168918231351295)] .nil .nil) .nil))) (.branch 55395281 [(1,27832952706388)] (.branch 55141903 [(1,13094113967684370)] (.branch 53629553 [(1,411159905)] (.branch 52787143 [(1,3315314111828)] .nil .nil) .nil) (.branch 55154497 [(1,211425570)] (.branch 55151441 [(1,6765243428)] .nil .nil) .nil)) (.branch 56203211 [(1,247184336051391954943)] (.branch 56119649 [(6,1974534611910648659967),(1,1721002568)] (.branch 55768367 [(1,427557479)] .nil .nil) .nil) (.branch 56561521 [(10,59598797939854890324),(1,55505705940)] (.branch 56213431 [(2,220656454484),(1,112426861)] .nil .nil) .nil))))
private def B24 : Prices := (.branch 43005829 [(4,2614337519461214049),(1,164855676)] B22 B23)
private def B25 : Prices := (.branch 66572383 [(1,4046955556579130130)] (.branch 63463297 [(1,255093345441108)] (.branch 57110527 [(1,896711421268)] (.branch 56663587 [(2,889693867348),(1,217210415)] (.branch 56564743 [(1,63686238874276968005631)] .nil .nil) (.branch 56664133 [(1,205315947755)] .nil .nil)) (.branch 63171499 [(1,15498074420)] (.branch 57409463 [(4,19315823892)] .nil .nil) .nil)) (.branch 63962953 [(4,4500992676504946081791),(1,980765278)] (.branch 63955267 [(1,1152115666518322318409727)] (.branch 63463423 [(4,3985841435988),(1,973105818)] .nil .nil) .nil) (.branch 64179629 [(1,503852874068)] (.branch 63963007 [(6,257101950440788),(2,3923064428),(1,245191525)] .nil .nil) .nil))) (.branch 72387841 [(1,2630985232)] (.branch 67108351 [(16,4835666312912775241793535),(4,4214762354004),(1,1028994714)] (.branch 66584449 [(1,734095391760616)] (.branch 66576067 [(6,9594622417055781616615423),(1,4083332108)] .nil .nil) .nil) (.branch 71572093 [(1,157388696955530510335)] (.branch 70091843 [(15,8804283127124),(1,2031757644720)] .nil .nil) .nil)) (.branch 73530607 [(1,4509877228)] (.branch 73346437 [(1,18426189698388)] (.branch 72957463 [(1,82142800795174187302911)] .nil .nil) .nil) (.branch 73924511 [(7,594285255021908),(1,9068073348)] (.branch 73912529 [(1,9735191441135981908)] .nil .nil) .nil))))
private def B26 : Prices := (.branch 93945343 [(1,5900268582228)] (.branch 84399377 [(1,41411960980)] (.branch 82660169 [(1,23266769144173889060863)] (.branch 76545829 [(4,4807486305620),(1,1173702710)] (.branch 76536631 [(1,75107947220)] .nil .nil) .nil) (.branch 83872111 [(1,184436722581238710271)] (.branch 83074847 [(1,10190514564)] .nil .nil) .nil)) (.branch 85651849 [(1,1313328350)] (.branch 85366217 [(3,10471589284),(1,654474329)] (.branch 84400417 [(2,1325199080788),(1,323534930)] .nil .nil) .nil) (.branch 93205841 [(1,24433351983103)] (.branch 86039479 [(2,21614952633684),(1,329818001)] .nil .nil) .nil))) (.branch 97795969 [(8,6142108431700),(2,23992611060),(1,257063688)] (.branch 95444801 [(1,839541348082131140607)] (.branch 95173499 [(1,3348619801812080263167)] (.branch 93945667 [(6,377618491594068),(1,5762000908)] .nil .nil) .nil) (.branch 97778189 [(1,110088453886340482727935)] (.branch 95929027 [(2,94138351828)] .nil .nil) .nil)) (.branch 99356287 [(1,1635806012715128148)] (.branch 98554111 [(6,96714434260),(2,5579678898)] (.branch 98553971 [(1,2856791538450)] .nil .nil) .nil) (.branch 99856417 [(1,1644040173691163988)] (.branch 99356671 [(8,6389891933230420),(1,16714630823)] .nil .nil) .nil))))
private def B27 : Prices := (.branch 76528513 [(1,1173437198)] B25 B26)
private def B28 : Prices := (.branch 56561663 [(1,444046762324)] B24 B27)
private def B29 : Prices := (.branch 35659441 [(1,1917468388)] B21 B28)
private def B30 : Prices := (.branch 7070191 [(8,304488481703),(2,1734553524)] B14 B29)
private def B31 : Prices := (.branch 111679037 [(1,57459008676910420)] (.branch 107136181 [(1,379097254)] (.branch 100646911 [(8,414263724888905044),(1,24692042164)] (.branch 100138817 [(13,12578503562580),(1,786156472660)] (.branch 100126211 [(11,11888091874399152),(3,196514376788),(1,767634283)] .nil .nil) (.branch 100628483 [(1,3160002708820)] .nil .nil)) (.branch 100663097 [(1,49199839387)] (.branch 100650623 [(1,3086619104)] .nil .nil) .nil)) (.branch 109901101 [(1,3866801230556306604031)] (.branch 108866753 [(1,854676588884)] (.branch 107282347 [(1,6579983948)] .nil .nil) .nil) (.branch 111654971 [(1,3506263835988)] (.branch 110308421 [(1,216498660948)] .nil .nil) .nil))) (.branch 113327173 [(2,466455814208836948)] (.branch 113123047 [(2,1776182668628)] (.branch 112426861 [(6,7230470636262740),(2,6895514140),(1,255389411)] (.branch 112405093 [(1,1723544758)] .nil .nil) .nil) (.branch 113123327 [(1,232808390984029524)] (.branch 113123071 [(10,1952933911543323622200660),(8,111011440340),(6,27752860084),(1,4757633156)] .nil .nil) .nil)) (.branch 114220927 [(1,112088803028)] (.branch 114220543 [(4,492970111772320060495188),(1,1751381658)] (.branch 113328577 [(1,996848705366462038015)] .nil .nil) .nil) (.branch 114818303 [(5,56337514004),(1,3521094624)] (.branch 114800311 [(2,28840287196500),(1,301760816)] .nil .nil) .nil))))
private def B32 : Prices := (.branch 147848191 [(1,10403891529609405005823)] (.branch 143756293 [(1,9878857232467099647)] (.branch 133152769 [(1,8166703164)] (.branch 127926013 [(8,2056815587448148),(1,31384515188)] (.branch 127910473 [(1,31380702708)] .nil .nil) (.branch 128475593 [(1,4034476221780)] .nil .nil)) (.branch 139080661 [(1,462398040)] (.branch 133168771 [(1,522731815764)] .nil .nil) .nil)) (.branch 147052237 [(1,8325418955)] (.branch 146670221 [(1,301848072027460948)] (.branch 145929689 [(1,41075555812668273065983)] .nil .nil) .nil) (.branch 147847807 [(1,1300483063501455097855)] (.branch 147078977 [(3,82798103251404218957823),(1,1127605489)] .nil .nil) .nil))) (.branch 150175231 [(1,589487840084)] (.branch 149034817 [(1,5120797319842758655)] (.branch 149010751 [(1,584916867924)] (.branch 147848887 [(1,40640392602559971327)] .nil .nil) .nil) (.branch 149685247 [(1,674122422612060654272511)] (.branch 149685121 [(2,587563994964),(1,340025458)] .nil .nil) .nil)) (.branch 150208321 [(1,589617729364)] (.branch 150184063 [(1,36845156788)] (.branch 150177761 [(1,42271281779933462921215)] .nil .nil) .nil) (.branch 151868251 [(1,625091289206314324)] (.branch 150862721 [(1,169856323519924775419903)] .nil .nil) .nil))))
private def B33 : Prices := (.branch 126903607 [(1,31880893355348)] B31 B32)
private def B34 : Prices := (.branch 197130737 [(1,221949478424117812133887)] (.branch 172078957 [(1,2701869063508)] (.branch 165284333 [(1,889777511042)] (.branch 153064063 [(4,37551716788),(1,2346982298)] (.branch 153047683 [(1,336555414125350486015)] .nil .nil) (.branch 153073189 [(6,2461136040842580),(1,9388488924)] .nil .nil)) (.branch 172077953 [(5,84432915604),(1,5277057224)] (.branch 168800833 [(1,10601592583508)] .nil .nil) .nil)) (.branch 195591937 [(2,27527117955933547790335),(1,749769090)] (.branch 191858053 [(1,3375202562495425282047)] (.branch 186417839 [(1,5277058826)] .nil .nil) .nil) (.branch 197108221 [(1,543280896993805)] (.branch 197096191 [(1,178538826554)] .nil .nil) .nil))) (.branch 201325001 [(1,1543491673)] (.branch 200253377 [(1,1609853451982164)] (.branch 199721089 [(6,822054064510817620),(1,12249560124)] (.branch 198712831 [(2,223730757911334086508543),(1,761732517)] .nil .nil) .nil) (.branch 201261061 [(1,50561072092500)] (.branch 200277443 [(5,901969417665515752521727),(1,6141841584)] .nil .nil) .nil)) (.branch 223358329 [(1,57459074275824980)] (.branch 220573867 [(1,226971078517675348)] (.branch 216018899 [(1,6624579568)] .nil .nil) .nil) (.branch 224812771 [(1,14458307604731220)] (.branch 224474501 [(1,1720971173)] .nil .nil) .nil))))
private def B35 : Prices := (.branch 255852511 [(2,16454555891225940),(1,672526599)] (.branch 228400283 [(1,28689511814484)] (.branch 226633151 [(1,7787055773875437567)] (.branch 226246087 [(1,15920653017300512800767)] (.branch 225116993 [(1,115822983449498964)] .nil .nil) (.branch 226246093 [(1,851411433009669109)] .nil .nil)) (.branch 226656823 [(1,889703582548)] (.branch 226656751 [(1,3475403514)] .nil .nil) .nil)) (.branch 255813121 [(1,15689871420)] (.branch 229636607 [(1,28168757124)] (.branch 229600621 [(6,14420143535444),(2,9656346116)] .nil .nil) .nil) (.branch 255850591 [(6,59330886097052),(2,15692169580)] (.branch 255850531 [(1,62768663604)] .nil .nil) .nil))) (.branch 291859471 [(1,19220745538917193044)] (.branch 280360687 [(1,17195455468)] (.branch 266305411 [(2,45875383148776),(1,1020837407)] (.branch 256773137 [(1,2015840307540)] .nil .nil) .nil) (.branch 291859331 [(1,9610368159527032148)] (.branch 291791233 [(1,20051740847912255487)] .nil .nil) .nil)) (.branch 299370241 [(2,300832764417364)] (.branch 295697539 [(1,77515335663615)] (.branch 295627907 [(1,9065922480)] .nil .nil) .nil) (.branch 301689761 [(1,2653691201603699212287)] (.branch 300367937 [(1,25871600099560)] .nil .nil) .nil))))
private def B36 : Prices := (.branch 224853721 [(2,38734663950568)] B34 B35)
private def B37 : Prices := (.branch 151895047 [(1,144277288112075066)] B33 B36)
private def B38 : Prices := (.branch 378772673 [(7,426460117245231682813951),(1,42888721126)] (.branch 335488253 [(1,168563612472660)] (.branch 332299729 [(1,341937278917367124)] (.branch 306181783 [(1,10772813779894016147455)] (.branch 306151423 [(1,20161958690935887188)] .nil .nil) (.branch 332298977 [(5,38529504031034),(1,9406617194)] .nil .nil)) (.branch 332352401 [(1,365425329418771890175)] (.branch 332317871 [(1,40764325508)] .nil .nil) .nil)) (.branch 341390701 [(1,6005808725825595375615)] (.branch 339981337 [(1,89124067606527)] (.branch 339907361 [(1,2605956433)] .nil .nil) .nil) (.branch 375783377 [(1,105773617289326663565311)] (.branch 375780557 [(1,211545647059784679030783)] .nil .nil) .nil))) (.branch 397425661 [(14,7159384235148292258791423),(1,4278934476740)] (.branch 391183873 [(1,215055608480975028223)] (.branch 391112629 [(1,95952964980)] (.branch 378796153 [(1,1486901165908)] .nil .nil) .nil) (.branch 397425151 [(12,6543224100252636500),(6,1560026192724),(4,24375409260),(1,6093852314)] (.branch 397353917 [(1,12185520120)] .nil .nil) .nil)) (.branch 402603647 [(1,3160707031380)] (.branch 400506563 [(1,12282201264)] (.branch 400504843 [(1,26375713106144089428)] .nil .nil) .nil) (.branch 420506357 [(1,845121341445460)] (.branch 402650111 [(1,790267951188)] .nil .nil) .nil))))
private def B39 : Prices := (.branch 511701181 [(3,32908864757519700)] (.branch 453313429 [(1,28470501012820)] (.branch 437688863 [(1,3097490414)] (.branch 431282627 [(1,52904002244)] (.branch 428625101 [(1,841248198228)] .nil .nil) (.branch 437595281 [(1,3354897153)] .nil .nil)) (.branch 453290177 [(1,238815622259734304084)] (.branch 449707441 [(2,18913410088)] .nil .nil) .nil)) (.branch 491927213 [(1,16902490334779408383)] (.branch 481783429 [(1,29549383644)] (.branch 459201241 [(1,4039176831749354160127)] .nil .nil) .nil) (.branch 511611391 [(1,2056443132728660)] (.branch 507707383 [(1,124557544628)] .nil .nil) .nil))) (.branch 575065537 [(1,150749980131327)] (.branch 532610821 [(1,32666797020)] (.branch 511705021 [(10,2106183149960910164),(2,502153193940),(1,1961535912)] (.branch 511703623 [(1,4609016491733865533014015)] .nil .nil) .nil) (.branch 536866807 [(1,134872395076948)] (.branch 532672417 [(1,599735824677935364702207)] .nil .nil) .nil)) (.branch 586773521 [(1,71977551908)] (.branch 583663543 [(1,38437842712138175828)] (.branch 575167361 [(1,4409616433)] .nil .nil) .nil) (.branch 588315907 [(1,605378586942461268)] (.branch 588208757 [(3,18914635291120980),(1,4509600469)] .nil .nil) .nil))))
private def B40 : Prices := (.branch 422385923 [(1,1857672934989592788991)] B38 B39)
private def B41 : Prices := (.branch 664597907 [(1,5095250619)] (.branch 603454337 [(3,1241912140979590484),(1,4626483249)] (.branch 600702943 [(2,5283838965342109958143)] (.branch 598740481 [(2,9401023872340)] (.branch 596127617 [(1,156271278030847)] .nil .nil) (.branch 600621457 [(1,82548784482907848703)] .nil .nil)) (.branch 603378371 [(1,1184230616148)] (.branch 603319813 [(1,39732329276578813268)] .nil .nil) .nil)) (.branch 612366631 [(1,2757854131185726024318975)] (.branch 607576063 [(4,156299334295835988),(1,9316166298)] (.branch 607501897 [(1,1335910799294955782143)] .nil .nil) .nil) (.branch 664594949 [(1,1335683433715028)] (.branch 656050433 [(1,5029719985)] .nil .nil) .nil))) (.branch 688166911 [(12,691528835749204),(4,2701284514644),(1,10551892634)] (.branch 669929191 [(1,2629695384404)] (.branch 664629599 [(1,5217785438548)] (.branch 664598047 [(1,730733280473720553471)] .nil .nil) .nil) (.branch 688162309 [(1,675316612564)] (.branch 685172249 [(1,336191183508)] .nil .nil) .nil)) (.branch 751566847 [(1,3020954006279508)] (.branch 751566707 [(1,92192182724)] (.branch 751472237 [(1,1474889510484)] .nil .nil) .nil) (.branch 767376901 [(1,47065783260)] (.branch 757570367 [(1,23232157920)] .nil .nil) .nil))))
private def B42 : Prices := (.branch 892383407 [(1,1195657329872439)] (.branch 805300211 [(1,7083495566759730085887)] (.branch 801105761 [(1,1572303573588)] (.branch 794851327 [(10,53602160951900597736788),(1,780014102228)] (.branch 788527601 [(3,1701622708975080758924628),(1,6045378273)] .nil .nil) .nil) (.branch 805300007 [(1,1580535480404)] (.branch 805169153 [(3,424202822065650488660),(1,4115309003)] .nil .nil) .nil)) (.branch 886162957 [(2,911863970234979668),(1,3396958000)] (.branch 838171171 [(1,12851957954)] (.branch 838124821 [(1,57595499138573664255)] .nil .nil) .nil) (.branch 886324097 [(1,249478054561168209477631)] (.branch 886208863 [(1,58362317288158614868)] .nil .nil) .nil))) (.branch 904997921 [(1,31095491789143932927)] (.branch 900273151 [(1,3533872208724)] (.branch 897916289 [(1,7049241479508)] (.branch 897898003 [(1,56392783377748)] .nil .nil) .nil) (.branch 904984447 [(1,14209462463828)] (.branch 904984351 [(1,3552365239124)] .nil .nil) .nil)) (.branch 913764343 [(1,64300449291238220234751)] (.branch 906617407 [(1,55605867628)] (.branch 905035903 [(1,3725137121545377108)] .nil .nil) .nil) (.branch 1003057303 [(1,246083391668)] (.branch 918396929 [(1,28164172488)] .nil .nil) .nil))))
private def B43 : Prices := (.branch 782362799 [(1,383879346708)] B41 B42)
private def B44 : Prices := (.branch 596042813 [(1,299477340411220)] B40 B43)
private def B45 : Prices := (.branch 303792127 [(1,83505744015825829887)] B37 B44)
private def B46 : Prices := (.branch 1176624367 [(1,18474571394388)] (.branch 1073602561 [(2,4315389869512020),(1,4115476482)] (.branch 1023408223 [(1,15692259418)] (.branch 1023279391 [(1,172144830119)] (.branch 1015414657 [(1,62278765628)] .nil .nil) (.branch 1023408163 [(1,1152255155383680957939711)] .nil .nil)) (.branch 1026869461 [(1,10796798903)] (.branch 1023410041 [(10,269591442931571840340),(8,1004306386900),(6,172166809181),(1,62769149180)] .nil .nil) .nil)) (.branch 1158199741 [(1,284145003124)] (.branch 1145090047 [(2,17979440524628)] (.branch 1073733343 [(1,67436180518228)] .nil .nil) .nil) (.branch 1167327013 [(1,18768476713080148)] (.branch 1167319423 [(1,73313885467988)] .nil .nil) .nil))) (.branch 1206907523 [(3,151600458569044),(1,8541191700)] (.branch 1201254713 [(1,589415645844)] (.branch 1197480961 [(1,75208190915924)] (.branch 1182601169 [(1,332872636502269560356863)] .nil .nil) .nil) (.branch 1206762497 [(1,2425315868104020)] (.branch 1206496933 [(1,21224918507353305776127)] .nil .nil) .nil)) (.branch 1224579073 [(4,352960886838304474830733311),(1,18776879118)] (.branch 1224512503 [(1,673182867702797041663)] (.branch 1215159241 [(1,1192476268500)] .nil .nil) .nil) (.branch 1224734431 [(1,5386438991288492621823)] (.branch 1224734359 [(1,43091509397033150578687)] .nil .nil) .nil))))
private def B47 : Prices := (.branch 1534865407 [(1,385590934033748)] (.branch 1502858417 [(1,11521914529)] (.branch 1350409537 [(1,2969581976382208999423)] (.branch 1331606303 [(1,40835926624)] (.branch 1329199057 [(1,1304387341268)] .nil .nil) (.branch 1342088431 [(1,20578689274)] .nil .nil)) (.branch 1370423441 [(1,168105275428)] (.branch 1359925921 [(1,46726698845421436927)] .nil .nil) .nil)) (.branch 1527108221 [(1,1679073245861821546495)] (.branch 1508534999 [(1,10932005014290)] (.branch 1503133649 [(1,48335262653437268)] .nil .nil) .nil) (.branch 1534865347 [(1,86896991952)] (.branch 1527119681 [(1,187326680868)] .nil .nil) .nil))) (.branch 1577046271 [(2,89285081187),(1,5580317573)] (.branch 1576769489 [(1,1775284620777391847899135)] (.branch 1564725551 [(1,3440867875205417009151)] (.branch 1564540559 [(1,12879330190493570388)] .nil .nil) .nil) (.branch 1577045849 [(1,3169500487308628)] (.branch 1576865791 [(1,66318469837)] .nil .nil) .nil)) (.branch 1741859453 [(1,13674757945684)] (.branch 1689503407 [(1,442893181124607)] (.branch 1689176719 [(1,382533558517)] .nil .nil) .nil) (.branch 1786474933 [(1,28723239336629588)] (.branch 1772309533 [(1,7294844337514698068)] .nil .nil) .nil))))
private def B48 : Prices := (.branch 1322551231 [(1,324465902004)] B46 B47)
private def B49 : Prices := (.branch 2046445507 [(1,2250090630556451602431)] (.branch 1827522953 [(1,896704595604)] (.branch 1809972991 [(1,19955002284456578)] (.branch 1800937471 [(1,113108478178644)] (.branch 1798832081 [(1,13791045953)] .nil .nil) (.branch 1809969151 [(1,113675715851604)] .nil .nil)) (.branch 1810070657 [(1,14900539027589780820)] (.branch 1809973183 [(1,1990086560671237931007)] .nil .nil) .nil)) (.branch 2030573917 [(1,2089465802181137748)] (.branch 1837092847 [(1,483935560118272611668)] (.branch 1836806071 [(1,483860016247740912980)] .nil .nil) .nil) (.branch 2030829187 [(2,8931681220533522792447),(1,7784845215)] (.branch 2030683003 [(1,117727128828690)] .nil .nil) .nil))) (.branch 2147074051 [(2,138084046299551060),(1,8198425428)] (.branch 2046820351 [(1,32137808604500)] (.branch 2046816223 [(1,8034435947348)] (.branch 2046804187 [(1,2250485003387102298111)] .nil .nil) .nil) (.branch 2130702241 [(1,8564445726725460)] (.branch 2130434143 [(1,548055558126916948)] .nil .nil) .nil)) (.branch 2147483647 [(1,19342813104826867540557823)] (.branch 2147477503 [(1,134873040401748)] (.branch 2147205121 [(1,526780989684)] .nil .nil) .nil) (.branch 2300169733 [(1,2529063367291917303807)] (.branch 2282551553 [(1,4479887848020)] .nil .nil) .nil))))
private def B50 : Prices := (.branch 2449008643 [(1,39375565864916308)] (.branch 2402504843 [(1,294707260740)] (.branch 2352970447 [(2,10348473465159169343487),(1,9019720045)] (.branch 2346724241 [(1,68024676091115)] (.branch 2334654391 [(1,572768543924)] .nil .nil) .nil) (.branch 2394525437 [(1,18358028349)] (.branch 2384547713 [(1,625094875676671)] .nil .nil) .nil)) (.branch 2413293061 [(4,9472979695444),(1,37003826934)] (.branch 2412989263 [(1,151548594992468)] (.branch 2402807321 [(1,1207272917849428)] .nil .nil) .nil) (.branch 2413817347 [(1,148047463948)] (.branch 2413523843 [(1,11497788261835863)] .nil .nil) .nil))) (.branch 2658391487 [(1,215619238231)] (.branch 2623631749 [(1,7061917137421)] (.branch 2449454191 [(2,26372363477224),(1,9389574397)] (.branch 2449024951 [(2,21541851282704389111807),(1,6253869200)] .nil .nil) .nil) (.branch 2658375193 [(1,10435008757588)] (.branch 2624437601 [(1,79770182871943701109)] .nil .nil) .nil)) (.branch 2697800593 [(1,41366275758)] (.branch 2679714701 [(1,300536383989)] (.branch 2658410203 [(1,652196636468)] .nil .nil) .nil) (.branch 2700812771 [(1,742393761540104781823)] (.branch 2698229431 [(1,661965620404)] .nil .nil) .nil))))
private def B51 : Prices := (.branch 2316249979 [(1,8878958251)] B49 B50)
private def B52 : Prices := (.branch 1798828697 [(1,38734640888450)] B48 B51)
private def B53 : Prices := (.branch 3154110403 [(1,773808418868)] (.branch 3129075149 [(1,860113627627604934655)] (.branch 3054239171 [(1,209885717657714425855)] (.branch 3005875843 [(1,188785034278228)] (.branch 2982774959 [(1,1463548246548)] .nil .nil) (.branch 3006261329 [(1,826354821842207768575)] .nil .nil)) (.branch 3128902001 [(1,430033016533886697471)] (.branch 3069724673 [(1,23534555825)] .nil .nil) .nil)) (.branch 3153719551 [(1,50706024355943764)] (.branch 3153539071 [(4,811249961098630484),(1,48354265754)] (.branch 3129469103 [(1,24568418771284)] .nil .nil) .nil) (.branch 3154092541 [(4,3095216146900),(1,48362752294)] (.branch 3154092497 [(1,1547608051860)] .nil .nil) .nil))) (.branch 3220695041 [(1,414262938859558228)] (.branch 3195539329 [(1,822054554573296980)] (.branch 3179401207 [(1,46080773678315)] (.branch 3179389247 [(1,24375317559)] .nil .nil) .nil) (.branch 3204441953 [(11,402512090010964),(1,6289251406420)] (.branch 3204439087 [(1,805023460021588)] .nil .nil) .nil)) (.branch 3428995639 [(1,210311732524)] (.branch 3405996613 [(1,13369672038228)] (.branch 3352498133 [(1,4511887773051)] .nil .nil) .nil) (.branch 3529125401 [(1,27056628073)] (.branch 3429000761 [(1,7540452416744505475071)] .nil .nil) .nil))))
private def B54 : Prices := (.branch 4043855513 [(1,126987846722900)] (.branch 3619938271 [(2,3552366089940)] (.branch 3591860093 [(1,440601504740)] (.branch 3572945263 [(1,54785160698)] (.branch 3544650677 [(1,249432616688996505878527)] .nil .nil) (.branch 3573724937 [(1,438376925604)] .nil .nil)) (.branch 3601215421 [(1,247473639344733945855)] (.branch 3597659551 [(1,792380343479776)] .nil .nil) .nil)) (.branch 3654388147 [(1,918060262806868)] (.branch 3626494271 [(1,7117599422548)] (.branch 3619941893 [(1,29799436417389385044)] .nil .nil) .nil) (.branch 3966823801 [(1,1039879058489343)] (.branch 3655073791 [(1,918232511206740)] .nil .nil) .nil))) (.branch 4107491653 [(1,1076754291884031)] (.branch 4061659009 [(1,45854620577903051687)] (.branch 4061658373 [(1,15943363000148)] (.branch 4060885723 [(1,255045281461588)] .nil .nil) .nil) (.branch 4093609411 [(1,15692169407)] (.branch 4093132801 [(1,1125111777182712070143)] .nil .nil) .nil)) (.branch 4261412863 [(1,4797924345469659630272511)] (.branch 4261379209 [(2,16727333855060),(1,16335286966)] (.branch 4260632449 [(1,4384201788133561684)] .nil .nil) .nil) (.branch 4294434817 [(1,18887124064070394707967)] (.branch 4294148101 [(1,180599600132)] .nil .nil) .nil))))
private def B55 : Prices := (.branch 3544526341 [(1,227957922155812180)] B53 B54)
private def B56 : Prices := (.branch 4805623807 [(1,4944999302319920468)] (.branch 4730030131 [(1,18566944940884)] (.branch 4705931917 [(1,20696907449054808506367)] (.branch 4669745489 [(1,615063060780888184148)] (.branch 4668730753 [(1,18326324449108)] .nil .nil) (.branch 4669763537 [(1,1283614826973970300927)] .nil .nil)) (.branch 4729538701 [(1,4641253978580)] (.branch 4706524399 [(1,18041676861)] .nil .nil) .nil)) (.branch 4730556421 [(1,290140793820)] (.branch 4730404817 [(1,36266436929)] (.branch 4730398721 [(1,36266390193)] .nil .nil) .nil) (.branch 4789335037 [(1,4338400722746)] (.branch 4768325603 [(1,146228651824)] .nil .nil) .nil))) (.branch 4860608503 [(1,1368139665181541524307967)] (.branch 4826581519 [(1,1241641210516690260)] (.branch 4826001541 [(6,303098635449684),(1,295994761180)] (.branch 4805889857 [(1,9432359826004)] .nil .nil) .nil) (.branch 4827630091 [(4,18950057317204),(1,74023661394)] (.branch 4827605921 [(1,84928141511356250587135)] .nil .nil) .nil)) (.branch 5067539363 [(1,2785909226915542073343)] (.branch 4898909623 [(1,21545632375648961953791)] (.branch 4898413441 [(1,1230585955865940)] .nil .nil) .nil) (.branch 5116718291 [(1,10042412432468)] (.branch 5116704539 [(1,1406469034131184418815)] .nil .nil) .nil))))
private def B57 : Prices := (.branch 6108479297 [(1,196426280144819540)] (.branch 5395614617 [(1,677746749117780)] (.branch 5316796369 [(1,81524210990)] (.branch 5316791813 [(1,2608772516244)] (.branch 5316783209 [(1,700285906745692607828)] .nil .nil) .nil) (.branch 5368365521 [(1,3022121119995527327383551)] (.branch 5326377131 [(1,5856413589454670790655)] .nil .nil) .nil)) (.branch 5965512961 [(1,5994656480318804)] (.branch 5505335287 [(1,24212720651448088526847)] (.branch 5401638721 [(1,47513316662276645715967)] .nil .nil) .nil) (.branch 6012522611 [(1,12373802574088066388)] (.branch 6012485503 [(1,3305398861191566065663)] .nil .nil) .nil))) (.branch 6407722817 [(1,3144055995540)] (.branch 6358026527 [(1,798635950740820)] (.branch 6358026211 [(1,97489735234)] (.branch 6307454977 [(2,25353075988190548),(1,24178577410)] .nil .nil) .nil) (.branch 6391074847 [(1,100348396531028)] (.branch 6358778303 [(1,534864094971)] .nil .nil) .nil)) (.branch 6441656321 [(1,221333625846133424127)] (.branch 6441383939 [(1,113318024638401163034623)] (.branch 6408845897 [(1,12578428213844)] .nil .nil) .nil) (.branch 7059791087 [(1,54125064999)] (.branch 6858010039 [(1,105156153930)] .nil .nil) .nil))))
private def B58 : Prices := (.branch 5316745783 [(1,730727976292189208575)] B56 B57)
private def B59 : Prices := (.branch 4600489183 [(1,1205990636388351)] B55 B58)
private def B60 : Prices := (.branch 2753247247 [(1,774970204728002747564031)] B52 B59)
private def B61 : Prices := (.branch 1015407037 [(1,279112961026768764927)] B45 B60)
private def B62 : Prices := (.branch 99876737 [(1,3514100277626414301183)] B30 B61)
private def B63 : Prices := (.branch 7309213403 [(1,3672460673439060)] (.branch 7201306043 [(1,55210012995)] (.branch 7147470401 [(1,235352495764243043668)] (.branch 7139067209 [(1,15044850864892222461268)] (.branch 7090601983 [(1,1949049832060015869951)] .nil .nil) (.branch 7147448723 [(1,56112237441364)] .nil .nil)) (.branch 7194790501 [(1,27580030252)] (.branch 7194549121 [(1,1807424222909780)] .nil .nil) .nil)) (.branch 7240281089 [(1,222035286728)] (.branch 7239892991 [(1,8151394844117466437648383)] (.branch 7239876541 [(1,7275245751194964)] .nil .nil) .nil) (.branch 7253036983 [(1,111213233738)] (.branch 7253008951 [(1,111212803914)] .nil .nil) .nil))) (.branch 8121755953 [(1,2129069592543231)] (.branch 7347219871 [(2,118129815826290004)] (.branch 7345879259 [(1,1925678172471295)] (.branch 7310147393 [(1,235067516791379284)] .nil .nil) .nil) (.branch 8087663791 [(1,7936694066900)] (.branch 7347224503 [(1,112657442378)] .nil .nil) .nil)) (.branch 8187218911 [(1,4608994504597534756831231)] (.branch 8185765891 [(1,128527438843220)] (.branch 8122778491 [(1,31137317547)] .nil .nil) .nil) (.branch 8522760577 [(1,4797887669843144185217023)] (.branch 8522758417 [(1,8769940411173393748)] .nil .nil) .nil))))
private def B64 : Prices := (.branch 9651998479 [(1,37887311362900)] (.branch 9338598949 [(1,36657113741140)] (.branch 8901664061 [(1,1252797842128029255467007)] (.branch 8588861443 [(1,302193696829934535704575)] (.branch 8588345347 [(1,75543884579059244466175)] .nil .nil) (.branch 8588877823 [(1,4835108370399189612363775)] .nil .nil)) (.branch 9202695041 [(1,2412431288827903)] (.branch 8971829057 [(1,2466157592647521271807)] .nil .nil) .nil)) (.branch 9536687873 [(1,1169833712420)] (.branch 9413039821 [(1,36083319312)] (.branch 9339503057 [(1,4920510850060061594964)] .nil .nil) .nil) (.branch 9578085367 [(1,2510837610446847)] (.branch 9538240321 [(1,37440772673364)] .nil .nil) .nil))) (.branch 10633566089 [(1,2922932389895016022015)] (.branch 10496157121 [(1,10547434347255124)] (.branch 9721142857 [(1,2672127401635776299007)] (.branch 9654100993 [(1,2483523710562424148)] .nil .nil) .nil) (.branch 10580498671 [(1,1779942176423)] (.branch 10496755133 [(1,82406525630804)] .nil .nil) .nil)) (.branch 10803277633 [(1,5939164687787941167103)] (.branch 10803250511 [(1,2832007301955583)] (.branch 10792917943 [(1,370841836748772737023)] .nil .nil) .nil) (.branch 10963436599 [(1,42026506961)] (.branch 10803859961 [(1,2969742412995765469183)] .nil .nil) .nil))))
private def B65 : Prices := (.branch 8522760703 [(1,19191550963099353265209343)] B63 B64)
private def B66 : Prices := (.branch 12880634191 [(1,808972523910484)] (.branch 12715276201 [(1,873787127086433959935)] (.branch 12517884031 [(1,3071054215604)] (.branch 12182201729 [(1,5465051716597)] (.branch 12025068017 [(1,92192188129)] .nil .nil) (.branch 12216934337 [(1,5994442448020)] .nil .nil)) (.branch 12614156287 [(1,714155309786)] (.branch 12614139907 [(1,221910296034236340109311)] .nil .nil) .nil)) (.branch 12717621247 [(2,7159384288628537833816063)] (.branch 12717604831 [(1,13086448199476270420)] (.branch 12716028797 [(1,399317213635924)] .nil .nil) .nil) (.branch 12817695041 [(1,3607860413149765903056895)] (.branch 12717653887 [(2,894925332914377188179967)] .nil .nil) .nil))) (.branch 13934875433 [(1,122572460561548982616063)] (.branch 12882804607 [(6,1813093563361628411396095),(1,790145349228)] (.branch 12882796543 [(1,50569270696788)] (.branch 12882255877 [(1,3236297497761108)] .nil .nil) .nil) (.branch 13801011307 [(1,1896796550889318907903)] (.branch 13515269941 [(1,212207758433620)] .nil .nil) .nil)) (.branch 14388021943 [(1,7909898713512368144383)] (.branch 14291794861 [(1,3590403760706900)] (.branch 14180964703 [(1,3479063340468)] .nil .nil) .nil) (.branch 14479753763 [(1,119197631993584375124)] (.branch 14479753087 [(1,2037844081469687160897535)] .nil .nil) .nil))))
private def B67 : Prices := (.branch 18260984317 [(1,264666278543989)] (.branch 16374529663 [(1,4609020355540870840188927)] (.branch 16175178079 [(1,555774886850248835071)] (.branch 14620253339 [(1,7522139212789142868)] (.branch 14506036663 [(1,3987388995978366287871)] .nil .nil) (.branch 16174243429 [(1,253957187493204)] .nil .nil)) (.branch 16246603651 [(1,63773334864724)] (.branch 16243596673 [(1,2232502927358380998655)] .nil .nil) .nil)) (.branch 17176674313 [(1,67424172236628)] (.branch 16433540489 [(1,503961908328)] (.branch 16374560767 [(2,16068902299348)] .nil .nil) .nil) (.branch 18260406139 [(1,18349614309791060)] (.branch 17943560513 [(1,8804307025044)] .nil .nil) .nil))) (.branch 18918148661 [(1,4959279162589183)] (.branch 18677110783 [(1,5257139322667267048603647)] (.branch 18405388931 [(1,141107981803)] (.branch 18402026977 [(1,70541103410)] .nil .nil) .nil) (.branch 18679006067 [(1,8460152901729)] (.branch 18678982097 [(1,1314416512682958843281407)] .nil .nil) .nil)) (.branch 19219813297 [(1,1236077343459857748)] (.branch 19073320841 [(1,655354313905681727487)] (.branch 18920824837 [(1,297082177707348)] .nil .nil) .nil) (.branch 19307023363 [(1,19401344607802708)] (.branch 19306229413 [(1,1212534173693268)] .nil .nil) .nil))))
private def B68 : Prices := (.branch 14506008961 [(1,55606367682)] B66 B67)
private def B69 : Prices := (.branch 11930338171 [(1,182931851954)] B65 B68)
private def B70 : Prices := (.branch 25760875267 [(1,24468929674291405429)] (.branch 24049337857 [(1,23600416883668)] (.branch 21267162649 [(1,1304385975804)] (.branch 20272341457 [(1,1243370276028)] (.branch 19595507713 [(1,172363908660942344290303)] .nil .nil) (.branch 21267153443 [(1,111804463813)] .nil .nil)) (.branch 21606555457 [(1,21203233088468)] (.branch 21606501977 [(1,169625444854100)] .nil .nil) .nil)) (.branch 25232739929 [(1,12380864391828)] (.branch 25035603599 [(1,3144738858472788)] (.branch 24050135987 [(1,188809600921940)] .nil .nil) .nil) (.branch 25435235261 [(1,111865347698750488838143)] (.branch 25432129417 [(1,873841312909236371455)] .nil .nil) .nil))) (.branch 28358575423 [(1,6957303837108)] (.branch 28014012211 [(1,1718192748940)] (.branch 27247957411 [(1,6684832218164)] (.branch 25765406753 [(1,52819015835274057533)] .nil .nil) .nil) (.branch 28239004481 [(1,970284805739939627007)] (.branch 28238393537 [(1,3881055255455768510463)] .nil .nil) .nil)) (.branch 28583585119 [(1,28723225460168020)] (.branch 28362353839 [(1,305366929195943)] (.branch 28358783437 [(1,1739338717468)] .nil .nil) .nil) (.branch 28775662639 [(1,7059629234100)] (.branch 28733253049 [(1,1762306187004)] .nil .nil) .nil))))
private def B71 : Prices := (.branch 32773502693 [(1,1029175380567380)] (.branch 29240459263 [(1,514403599378863156625407)] (.branch 28961147777 [(1,888141865160)] (.branch 28956004643 [(1,14207746278164)] (.branch 28814779711 [(1,441826622234)] .nil .nil) (.branch 28959945733 [(1,7591676014231551)] .nil .nil)) (.branch 29012036023 [(1,63798141905489358749695)] (.branch 29011953977 [(1,233229496342631764)] .nil .nil) .nil)) (.branch 32493268897 [(1,31886727877588)] (.branch 32487163249 [(1,124534125786)] (.branch 32343628523 [(1,228893371084)] .nil .nil) .nil) (.branch 32749121311 [(1,5776959491214424706)] (.branch 32748875227 [(1,2008597680588)] .nil .nil) .nil))) (.branch 36810783617 [(1,4623827070653780)] (.branch 36803983747 [(1,1264575252447044304895)] (.branch 34355273761 [(1,18887011487823605792767)] (.branch 34355150881 [(1,138091948979082580)] .nil .nil) .nil) (.branch 36809574913 [(1,1264767363447976361983)] (.branch 36808617409 [(1,9649158202064895)] .nil .nil) .nil)) (.branch 37552882049 [(1,18425947458708)] (.branch 37358059967 [(1,9793191271989247)] (.branch 37358012369 [(1,10268892247578782990335)] .nil .nil) .nil) (.branch 37651970767 [(1,1293711864593704288255)] (.branch 37647670211 [(1,9869110859792383)] .nil .nil) .nil))))
private def B72 : Prices := (.branch 28809706987 [(1,1766995361868)] B70 B71)
private def B73 : Prices := (.branch 42529170953 [(1,1461291186953025224703)] (.branch 38879898907 [(1,38154140794068)] (.branch 38444566081 [(1,1616868607748)] (.branch 38314599647 [(1,1316479619545585156095)] (.branch 38146635539 [(1,83885338671327402262527)] .nil .nil) (.branch 38439553267 [(1,147351620855)] .nil .nil)) (.branch 38620846217 [(1,4737490469284)] (.branch 38614078337 [(1,1184165069000)] .nil .nil) .nil)) (.branch 39187073953 [(1,600868467278)] (.branch 39186380833 [(1,9613725431028)] (.branch 38884793929 [(1,10193415419723775)] .nil .nil) .nil) (.branch 41986871029 [(1,168767963558401364)] (.branch 39191276911 [(1,9845684840617300)] .nil .nil) .nil))) (.branch 43213002617 [(1,331299686729)] (.branch 42874810189 [(1,2629655024924)] (.branch 42534269009 [(1,2993083094678263065214975)] (.branch 42534264497 [(1,5217536444964)] .nil .nil) .nil) (.branch 43169140753 [(1,11316531233554431)] (.branch 42946924121 [(1,47220642448253067984895)] .nil .nil) .nil)) (.branch 44042346349 [(1,168828994336)] (.branch 43850874433 [(1,1506704572725900345343)] (.branch 43213106693 [(1,2969582080079899394047)] .nil .nil) .nil) (.branch 48099518083 [(1,846175670762887633174527)] (.branch 44052249473 [(1,1513623766414145880063)] .nil .nil) .nil))))
private def B74 : Prices := (.branch 55212961217 [(1,14473746505269247)] (.branch 50864250643 [(1,719924778330)] (.branch 48867829601 [(1,374653360273)] (.branch 48517960727 [(1,12718692296818687)] (.branch 48485868421 [(3,190323195508564)] .nil .nil) .nil) (.branch 50861153947 [(1,798587931839828)] (.branch 50465467121 [(1,110974735801373836705791)] .nil .nil) .nil)) (.branch 54065232223 [(1,14172876235866111)] (.branch 54062689729 [(1,3395425249326420)] (.branch 51119252983 [(1,13400605453975551)] .nil .nil) .nil) (.branch 54864012881 [(1,14382271792676863)] (.branch 54863564419 [(1,14382154231054335)] .nil .nil) .nil))) (.branch 57622744351 [(1,1979902419946509959167)] (.branch 56724183391 [(1,217442702997)] (.branch 56717042653 [(1,1948782746563776610303)] (.branch 56465236369 [(1,216450072746)] .nil .nil) .nil) (.branch 57466351429 [(1,1974528800063982927871)] (.branch 57112075849 [(1,57391087376880980)] .nil .nil) .nil)) (.branch 58480720553 [(1,6621816973384)] (.branch 57919012351 [(2,3552366090860)] (.branch 57918570977 [(1,1990066945418158145535)] .nil .nil) .nil) (.branch 65497620481 [(1,18003848827629746520063)] (.branch 64986049987 [(1,3985811065868)] .nil .nil) .nil))))
private def B75 : Prices := (.branch 48100271927 [(1,6769511460214272799277055)] B73 B74)
private def B76 : Prices := (.branch 37844372513 [(1,1188414215234900)] B72 B75)
private def B77 : Prices := (.branch 19310537633 [(1,2359542320789)] B69 B76)
private def B78 : Prices := (.branch 78382479361 [(1,216042250697613544)] (.branch 73605564943 [(1,18057898599348)] (.branch 68706353251 [(1,4524736950353846949204)] (.branch 66063432161 [(1,2074567939007828)] (.branch 65719940023 [(1,69249011639028578342228)] .nil .nil) (.branch 68182084489 [(1,4384971308741776724)] .nil .nil)) (.branch 68718952447 [(1,9671332769800001071087615)] (.branch 68718821377 [(1,67436070044628)] .nil .nil) .nil)) (.branch 77225373349 [(1,1184122391350)] (.branch 75688600643 [(1,148551493528660)] (.branch 74708293633 [(1,75073268550161748)] .nil .nil) .nil) (.branch 78372612163 [(1,78755488497620308)] (.branch 77241712001 [(1,84928160494424504139775)] .nil .nil) .nil))) (.branch 86424888721 [(1,5427943944418644)] (.branch 85068550097 [(1,170968276640814420)] (.branch 83974039913 [(1,2575203890664)] (.branch 78382534039 [(1,19229848350900)] .nil .nil) .nil) (.branch 86342617093 [(1,22634199015227391)] (.branch 85068730577 [(1,41740390469780)] .nil .nil) .nil)) (.branch 88074276109 [(1,3026209084056233050111)] (.branch 87415450621 [(1,58823105515021)] (.branch 87397197697 [(1,1537507761646229574909951)] .nil .nil) .nil) (.branch 96200362481 [(1,11800577797668)] (.branch 96187660003 [(1,3304982831933218095103)] .nil .nil) .nil))))
private def B79 : Prices := (.branch 113410495361 [(1,222586998895188)] (.branch 101722291513 [(1,55922421161281709932543)] (.branch 100931442641 [(1,811396211056923988)] (.branch 97735659011 [(1,749306719083)] (.branch 96546239863 [(1,23686010846388)] .nil .nil) (.branch 100913249791 [(4,1661439912410791368020)] .nil .nil)) (.branch 100931731409 [(1,49523836211348)] (.branch 100931600383 [(4,14204859933587081604890623),(1,1428570343881)] .nil .nil) .nil)) (.branch 102541560137 [(1,824340078710314324)] (.branch 102260891713 [(1,3513657484537059344383)] (.branch 102259180931 [(1,26806630725976063)] .nil .nil) .nil) (.branch 108107977451 [(1,28339857640914943)] (.branch 103062235169 [(1,13574567171441158346068)] .nil .nil) .nil))) (.branch 116047028033 [(1,30421032116682751)] (.branch 115245268861 [(1,7411729946526438740)] (.branch 115103406221 [(1,3790134467893384271188)] (.branch 113424773867 [(1,13913438927684)] .nil .nil) .nil) (.branch 116032862327 [(1,56933457781780)] (.branch 115823383933 [(1,30362405157732351)] .nil .nil) .nil)) (.branch 116961613969 [(1,32150163640590832500735)] (.branch 116048071561 [(1,78090405182989)] (.branch 116047368163 [(1,28470287655988)] .nil .nil) .nil) (.branch 117573793793 [(1,258547506794282390388735)] (.branch 116962026521 [(1,30660893480321023)] .nil .nil) .nil))))
private def B80 : Prices := (.branch 96200556497 [(1,11800601596964)] B78 B79)
private def B81 : Prices := (.branch 137421905953 [(1,2209492124334118228)] (.branch 130996485247 [(2,8034451095148)] (.branch 130979749921 [(1,2008356165454)] (.branch 129374364589 [(1,4445269318804283850751)] (.branch 126944253409 [(1,1366761625732007)] .nil .nil) (.branch 129378595909 [(1,495951284316)] .nil .nil)) (.branch 130996127683 [(1,4500992674409002041343)] (.branch 130980487171 [(1,2008367469954)] .nil .nil) .nil)) (.branch 131467844993 [(1,289100848496912562651135)] (.branch 131439880001 [(1,16123291946788)] (.branch 130996502467 [(1,32909116011763028)] .nil .nil) .nil) (.branch 137421389857 [(1,526781994450)] (.branch 136364134561 [(1,133818670715860)] .nil .nil) .nil))) (.branch 149398814113 [(1,36652509062388)] (.branch 137437872127 [(1,2157957842890068)] (.branch 137437511683 [(1,2107375179138)] (.branch 137422045183 [(4,9670216741853910387392511),(1,1945050485666)] .nil .nil) .nil) (.branch 147242840963 [(1,38598827301404671)] (.branch 147211152901 [(1,20232546794120016822271)] .nil .nil) .nil)) (.branch 151372666927 [(1,155762865011193894228)] (.branch 150608771791 [(1,39481185872379903)] (.branch 149431856729 [(1,2628833024539084942475263)] .nil .nil) .nil) (.branch 151396115459 [(1,19016966993548628)] (.branch 151377227941 [(1,580279373772)] .nil .nil) .nil))))
private def B82 : Prices := (.branch 172686579713 [(1,45268750752284671)] (.branch 156764809219 [(1,630122630267884884)] (.branch 154449830701 [(1,8744236568917)] (.branch 153258136477 [(1,9399832370588)] (.branch 153243227899 [(1,2349729494450)] .nil .nil) .nil) (.branch 156749220769 [(1,2461171765034324)] (.branch 156745971841 [(1,6592287729997)] .nil .nil) .nil)) (.branch 168817424371 [(1,647133460087)] (.branch 156766306231 [(2,165184444188457797244244),(1,412071433520)] (.branch 156765857719 [(1,9845731949327700)] .nil .nil) .nil) (.branch 170137268971 [(1,2608771457554)] (.branch 170136302341 [(1,166960424697300)] .nil .nil) .nil))) (.branch 192399173251 [(1,2950120656514)] (.branch 176207674369 [(1,675462751746)] (.branch 176170724869 [(1,172882204671444)] (.branch 176148216199 [(1,172860116163284)] .nil .nil) .nil) (.branch 192377241647 [(1,50430539634311167)] (.branch 192374953033 [(4,1692147982021163025956863),(1,2949749279838)] .nil .nil) .nil)) (.branch 203456062531 [(1,10940176220843)] (.branch 201838436399 [(1,52910735071379455)] (.branch 200286404561 [(1,1558460401878816724857146)] .nil .nil) .nil) (.branch 206087127041 [(1,1580001307313)] (.branch 205083068513 [(1,6289214101064)] .nil .nil) .nil))))
private def B83 : Prices := (.branch 152559348551 [(1,335481555315512313905151)] B81 B82)
private def B84 : Prices := (.branch 123309900487 [(1,7563007229868)] B80 B83)
private def B85 : Prices := (.branch 235111180289 [(1,61632985245679615)] (.branch 229866597893 [(1,60258149438062591)] (.branch 226849331393 [(1,498846955239629375143935)] (.branch 216214615429 [(1,889941589593739842900)] (.branch 206132215841 [(1,1580346988113)] .nil .nil) (.branch 226821161293 [(1,3477924473158)] .nil .nil)) (.branch 228718468481 [(1,59957174201483263)] (.branch 226869144349 [(1,56994368935548244)] .nil .nil) .nil)) (.branch 231675609569 [(1,2037840212745665854308351)] (.branch 231646445027 [(1,15918622490010029391871)] (.branch 230440914203 [(1,7917889521297815240703)] .nil .nil) .nil) (.branch 235109464321 [(1,61632535414964223)] (.branch 233895012961 [(1,57382243179764)] .nil .nil) .nil))) (.branch 261959000131 [(1,16066818674700)] (.branch 259946184577 [(1,571627705076835632021503)] (.branch 258806632871 [(1,507951151448148)] (.branch 256768712671 [(1,984280065237)] .nil .nil) .nil) (.branch 261944983561 [(1,688541099644)] (.branch 260822490961 [(1,1048386783080699220)] .nil .nil) .nil)) (.branch 261992970493 [(3,1078365771713939330388)] (.branch 261991981057 [(1,257101464077268)] (.branch 261961015297 [(1,18001823896441131630591)] .nil .nil) .nil) (.branch 262879755781 [(1,4030822921974)] (.branch 261992970751 [(1,4113638964751700)] .nil .nil) .nil))))
private def B86 : Prices := (.branch 302722960387 [(1,1160438014815)] (.branch 284852149033 [(1,4367732951838)] (.branch 274842181897 [(1,16856987156348)] (.branch 272730423169 [(1,12027441833530000295)] (.branch 272729642881 [(1,66909672386804)] .nil .nil) (.branch 274827034723 [(1,9442985009535531352063)] .nil .nil)) (.branch 274842779647 [(1,4835085312514455242801151)] (.branch 274842517603 [(1,276185214915663188)] .nil .nil) .nil)) (.branch 294421721221 [(1,1155703396366164)] (.branch 288598943363 [(1,6068823494717)] (.branch 288563504231 [(1,9914966507930421035007)] .nil .nil) .nil) (.branch 301162972399 [(1,73885315895220)] (.branch 294486240161 [(1,577978327355988)] .nil .nil) .nil))) (.branch 322632753329 [(1,40526115234157908)] (.branch 308930053153 [(1,10614755800349413474303)] (.branch 308899739653 [(1,75783402794868)] (.branch 302791995397 [(1,10403853741765580292095)] .nil .nil) .nil) (.branch 313494331393 [(1,315025855699965268)] (.branch 313491794179 [(1,78755826522707284)] .nil .nil) .nil)) (.branch 345704107841 [(1,95026421585276938747903)] (.branch 340328569873 [(1,89215092620787711)] (.branch 335823202189 [(1,84365952618190164)] .nil .nil) .nil) (.branch 350829959561 [(1,91967968919158783)] (.branch 350828177809 [(1,91967501843562495)] .nil .nil) .nil))))
private def B87 : Prices := (.branch 262934962681 [(1,4031669427774)] B85 B86)
private def B88 : Prices := (.branch 406912921313 [(1,798634426896980)] (.branch 390941898593 [(1,767288632971860)] (.branch 387886172131 [(1,389781125377250644)] (.branch 384730996877 [(1,2949604309389)] (.branch 352380287873 [(1,92374378184179711)] .nil .nil) (.branch 384797979529 [(1,211544926418423357898751)] .nil .nil)) (.branch 389830636411 [(1,95638449466164)] (.branch 388123392773 [(1,13335818230180782014463)] .nil .nil) .nil)) (.branch 403652231309 [(1,12979974624310023508)] (.branch 400522382977 [(1,5749700976075765)] (.branch 390942687041 [(1,13432688443611664089087)] .nil .nil) .nil) (.branch 403725631489 [(1,1584757678804820)] (.branch 403677257681 [(1,792283897741908)] .nil .nil) .nil))) (.branch 412174249987 [(1,6471685290462548)] (.branch 408954148769 [(1,107204876374900735)] (.branch 406964128031 [(1,3271618267609126228)] (.branch 406962579427 [(1,27966255509356278710271)] .nil .nil) .nil) (.branch 410169376577 [(1,7215775982464710352044031)] (.branch 410168203073 [(1,3144622890225)] .nil .nil) .nil)) (.branch 412315549697 [(1,14167054412647021674495)] (.branch 412249747423 [(1,23899830280139066)] (.branch 412246600193 [(1,202275665161364)] .nil .nil) .nil) (.branch 432522818179 [(1,6632016545410)] (.branch 432431410093 [(1,1697437428418388)] .nil .nil) .nil))))
private def B89 : Prices := (.branch 493319384687 [(1,3872886049382740)] (.branch 460413475381 [(1,7059673289174)] (.branch 453742746671 [(1,3478694391143)] (.branch 453698571181 [(1,1605394944177)] (.branch 453643928513 [(1,3210403186398)] .nil .nil) .nil) (.branch 457436935811 [(1,229835833860707668)] (.branch 457336989061 [(1,29412558892686464340)] .nil .nil) .nil)) (.branch 464189921161 [(1,127595553953236054441983)] (.branch 460983054013 [(1,28952194368304468)] (.branch 460981692697 [(1,120843584850362367)] .nil .nil) .nil) (.branch 467760650813 [(1,229514559332244)] (.branch 466545490429 [(1,1831346565097300)] .nil .nil) .nil))) (.branch 525757159429 [(1,137824084801355775)] (.branch 523920990337 [(1,32133820740668)] (.branch 521644977319 [(1,17923584941662134075391)] (.branch 507781418167 [(1,498302831694548)] .nil .nil) .nil) (.branch 523983462403 [(1,288062954837213513252863)] (.branch 523968202273 [(1,18003410343251582910463)] .nil .nil) .nil)) (.branch 549684503041 [(1,92472638683010)] (.branch 549650809627 [(1,18885858012543095668735)] (.branch 545356792573 [(1,18738316710019925540863)] .nil .nil) .nil) (.branch 588864711041 [(1,80932949622066723684351)] (.branch 549686607871 [(2,8630812659051860)] .nil .nil) .nil))))
private def B90 : Prices := (.branch 439332419003 [(1,115168357647122431)] B88 B89)
private def B91 : Prices := (.branch 352340450887 [(1,1350638395065)] B87 B90)
private def B92 : Prices := (.branch 206123247881 [(1,54033972692516863)] B84 B91)
private def B93 : Prices := (.branch 65497733923 [(1,1004298586818)] B77 B92)
private def B94 : Prices := (.branch 627056097313 [(1,630119475367073108)] (.branch 610345671041 [(1,20971317571010154201087)] (.branch 597594579433 [(1,156655833430884351)] (.branch 592963945339 [(1,2273028457131)] (.branch 588970877953 [(1,144494188724468)] .nil .nil) (.branch 597560910043 [(1,156647007202312191)] .nil .nil)) (.branch 605491437521 [(1,83218109509143114022911)] (.branch 602360434241 [(1,302651582874539348)] .nil .nil) .nil)) (.branch 617937895423 [(1,9616546294771337213287816)] (.branch 617936716801 [(1,606401898087380)] (.branch 617933694857 [(1,77619063366784340)] .nil .nil) .nil) (.branch 626950389763 [(1,2460989263283028)] (.branch 626949210331 [(1,9613221225074)] .nil .nil) .nil))) (.branch 690745870343 [(1,84731493428740)] (.branch 677028279307 [(1,43541490440160499028)] (.branch 671714358467 [(1,176085888785973247)] (.branch 654939145351 [(1,451295136952517543)] .nil .nil) .nil) (.branch 680548289453 [(1,23383461172395013832703)] (.branch 680545223173 [(1,39454033467496604)] .nil .nil) .nil)) (.branch 775773894691 [(1,1705944835475657229074431)] (.branch 769503114889 [(1,201720624549462015)] (.branch 701656795649 [(1,24108743922628880760831)] .nil .nil) .nil) (.branch 807452803063 [(4,207717754664165659988),(1,12380942980298)] (.branch 776246935049 [(1,23804906008168)] .nil .nil) .nil))))
private def B95 : Prices := (.branch 922077702649 [(1,231645589896418644)] (.branch 878855227897 [(1,862449930309588)] (.branch 824497406209 [(1,828525350870799700)] (.branch 813929856833 [(1,6543249403948651860)] (.branch 813924382633 [(1,447459661417692847407103)] .nil .nil) (.branch 820237050047 [(1,1609851916892244)] .nil .nil)) (.branch 824633720831 [(1,7253554917678978955214847)] (.branch 824630312963 [(1,414329453459297620)] .nil .nil) .nil)) (.branch 907396276999 [(1,890458213161684)] (.branch 907289141263 [(1,222588269323188)] (.branch 896539226137 [(1,879803827249108)] .nil .nil) .nil) (.branch 920988862511 [(1,253159490845759068176383)] (.branch 914675161093 [(1,31427999226863732916223)] .nil .nil) .nil))) (.branch 1039715122561 [(1,255076776734964)] (.branch 928385152663 [(1,510385135203782695583743)] (.branch 928262874043 [(1,932797747603658068)] (.branch 926587055083 [(1,31837288787827484524543)] .nil .nil) .nil) (.branch 940475681543 [(1,7210313558495)] (.branch 935695165123 [(1,245286873366003711)] .nil .nil) .nil)) (.branch 1051742758793 [(1,4778288089329)] (.branch 1047840497923 [(1,257070202157108)] (.branch 1047778017667 [(1,36001378554779801747455)] .nil .nil) .nil) (.branch 1057081032851 [(1,36321027722535573127167)] (.branch 1057017157121 [(1,531090519136294228)] .nil .nil) .nil))))
private def B96 : Prices := (.branch 813827346817 [(1,223703157706845740597247)] B94 B95)
private def B97 : Prices := (.branch 1361173945519 [(1,5217833457821)] (.branch 1195116201403 [(1,307444414059243722068)] (.branch 1099503239167 [(1,154741324318911079462731775)] (.branch 1099373740291 [(1,17261633554222420)] (.branch 1099373216131 [(1,4214263995167)] .nil .nil) (.branch 1099376361463 [(4,1104747181447533908),(1,16857104209098)] .nil .nil)) (.branch 1177689108133 [(1,40465089634293140946943)] (.branch 1172555998387 [(1,71916767901068)] .nil .nil) .nil)) (.branch 1235867077793 [(1,42464069450592182861823)] (.branch 1226068015351 [(1,52802475698371202)] (.branch 1211020711183 [(1,41610354794477171769343)] .nil .nil) .nil) (.branch 1343584655873 [(1,352212656029171711)] (.branch 1254122061823 [(1,44125497267993601151860735)] .nil .nil) .nil))) (.branch 1614608400949 [(1,365646702491834)] (.branch 1539208701617 [(1,48335257787311444)] (.branch 1409365833727 [(1,86441104468588)] (.branch 1381276408103 [(1,47460295996309875195903)] .nil .nil) .nil) (.branch 1571701975073 [(1,12049715142225)] (.branch 1551546187657 [(1,53310721073762350923775)] .nil .nil) .nil)) (.branch 1627851890569 [(1,102237780604482900)] (.branch 1627847270207 [(1,199682598478724)] (.branch 1627555337347 [(1,6238962126495)] .nil .nil) .nil) (.branch 1636115160961 [(1,105222920249216947540)] (.branch 1636112556541 [(1,428897090021883903)] .nil .nil) .nil))))
private def B98 : Prices := (.branch 2079565267201 [(1,2040746715546580)] (.branch 1843523792329 [(1,7066841203926)] (.branch 1649061658883 [(1,207139734346732884)] (.branch 1648993239811 [(1,6472848130671444)] (.branch 1648697049091 [(1,101120085677580)] .nil .nil) .nil) (.branch 1814861681839 [(1,475755100724002815)] (.branch 1814573617159 [(1,27823462129770)] .nil .nil) .nil)) (.branch 1871164565443 [(1,30084893249067373908)] (.branch 1871046714883 [(1,28689382961538)] (.branch 1843759413247 [(1,485691698070731535766868)] .nil .nil) .nil) (.branch 2079428262019 [(1,8558948197260152100180)] (.branch 2031011122999 [(1,31142170552650)] .nil .nil) .nil))) (.branch 2199006445567 [(1,141423956803567572308)] (.branch 2198745383689 [(1,23673074869322663)] (.branch 2095687917601 [(1,526481512910280020)] (.branch 2095556018953 [(1,131612094289016148)] .nil .nil) .nil) (.branch 2199002152993 [(1,2209745011511088468)] (.branch 2199001759777 [(1,2157953726927828)] .nil .nil) .nil)) (.branch 2355890224001 [(1,1082239786533479413)] (.branch 2355324585409 [(1,2311358526481364)] (.branch 2278835815787 [(1,2505606477250213248499711)] .nil .nil) .nil) (.branch 2441779388297 [(1,299524938297764)] (.branch 2422039325473 [(1,634923076936794111)] .nil .nil) .nil))))
private def B99 : Prices := (.branch 1640373961277 [(1,50304801479160)] B97 B98)
private def B100 : Prices := (.branch 1099301897731 [(1,1078781595640020)] B96 B99)
private def B101 : Prices := (.branch 3297972795401 [(1,113317482394759953645567)] (.branch 2708018119921 [(1,41522944505454)] (.branch 2508239190049 [(2,5515676309404663622402047),(1,6593085870984)] (.branch 2471753677697 [(1,317930114346296628564)] (.branch 2471746605953 [(1,310477739004826964)] .nil .nil) (.branch 2488192764907 [(1,9538072265475)] .nil .nil)) (.branch 2686854328981 [(1,704342741216395263)] (.branch 2635993159637 [(1,691009790839881727)] .nil .nil) .nil)) (.branch 3078392643583 [(1,49494905884444546388)] (.branch 2818723602493 [(1,96850605513365912551423)] (.branch 2806445957521 [(1,10758042837162)] .nil .nil) .nil) (.branch 3255700676251 [(1,223730046881010062196735)] (.branch 3255114884611 [(1,111844895793016469454847)] .nil .nil) .nil))) (.branch 4191119982691 [(1,11281058037981533)] (.branch 3683328803701 [(1,9681892855441)] (.branch 3629689815391 [(1,13913810958997)] (.branch 3487736789881 [(1,13369657694542)] .nil .nil) .nil) (.branch 4158354798979 [(1,15940360062751)] (.branch 4140873177439 [(1,58609281896058)] .nil .nil) .nil)) (.branch 4397999325283 [(1,1152909135126986751)] (.branch 4397476016137 [(1,1104739788075291988)] (.branch 4206057270829 [(1,1102592677204197375)] .nil .nil) .nil) (.branch 4904886205313 [(1,1285786489405571071)] (.branch 4844428368433 [(1,1269937830214500351)] .nil .nil) .nil))))
private def B102 : Prices := (.branch 8383758598147 [(1,8227261770981588)] (.branch 6458836123601 [(1,49517743614273)] (.branch 5444264680781 [(1,2735430864250754388)] (.branch 5015066460163 [(1,19685807544959828)] (.branch 4942394577829 [(1,75783383526710)] .nil .nil) (.branch 5417209583249 [(1,1420088988991225855)] .nil .nil)) (.branch 5637452254477 [(1,1416248271972717908)] (.branch 5531273001857 [(1,28039720563868)] .nil .nil) .nil)) (.branch 6595943926049 [(1,184937703983696)] (.branch 6510615816091 [(1,99829442513394)] (.branch 6459579989969 [(1,1775595827380023235444735)] .nil .nil) .nil) (.branch 8383742894113 [(1,526543767045731668)] (.branch 7030859670847 [(1,26951628738245)] .nil .nil) .nil))) (.branch 9687101419537 [(1,9506275526372308)] (.branch 8794951649443 [(1,579201788798637104780628)] (.branch 8794949812513 [(1,4835074792282197321580543)] (.branch 8794415165467 [(1,565592244161409799508)] .nil .nil) .nil) (.branch 9349921586167 [(1,35841366080305)] (.branch 8796067856383 [(1,4835689443399911660847103)] .nil .nil) .nil)) (.branch 9809736340381 [(1,38506485048108884)] (.branch 9807622415323 [(1,38498187187614548)] (.branch 9806388360229 [(1,1642382639360806455)] .nil .nil) .nil) (.branch 9884867227141 [(1,2717131613815859109167103)] (.branch 9884838946309 [(1,1358561920019976157134847)] .nil .nil) .nil))))
private def B103 : Prices := (.branch 4922022608897 [(1,423948714001342696)] B101 B102)
private def B104 : Prices := (.branch 14968373702683 [(1,3850623794605697881428)] (.branch 13191966363649 [(1,453272512814435985784831)] (.branch 12818293215407 [(1,3360238656659652607)] (.branch 12412380018601 [(1,47580790071302)] (.branch 12313623109679 [(1,423092868410729008463871)] .nil .nil) (.branch 12573591760897 [(1,3296091638568583167)] .nil .nil)) (.branch 13191954300929 [(1,453272098342532779343871)] (.branch 13022801765443 [(1,894920122957899967234047)] .nil .nil) .nil)) (.branch 14453354521267 [(1,3630990993972057428)] (.branch 14058662904113 [(1,3685394128335798271)] (.branch 13191992043521 [(1,453273395168119229513727)] .nil .nil) .nil) (.branch 14828098820993 [(1,116410461144009044)] (.branch 14518353412429 [(1,3805899236947787775)] .nil .nil) .nil))) (.branch 17588930746369 [(1,269696938110990)] (.branch 16767519817729 [(1,4113631528616180)] (.branch 16764448045057 [(1,576022048712087595646975)] (.branch 16636395102463 [(1,4361131157740060671)] .nil .nil) .nil) (.branch 17588825891683 [(1,604347455838532187193343)] (.branch 17454580105471 [(1,4282190319208884)] .nil .nil) .nil)) (.branch 17590038552577 [(1,604389122549579132174335)] (.branch 17589988227073 [(1,17675921182891660628)] (.branch 17589987184801 [(1,17261640757351380)] .nil .nil) .nil) (.branch 18470341468417 [(1,16571942181491701)] (.branch 17592013553929 [(1,17263629300922324)] .nil .nil) .nil))))
private def B105 : Prices := (.branch 26388037107977 [(1,3314618933157729620)] (.branch 19372189749389 [(1,5078303309663830015)] (.branch 19277905544431 [(1,3243094509874562)] (.branch 19127241233069 [(1,5014091525801639935)] (.branch 19125414617161 [(1,201090073689005)] .nil .nil) .nil) (.branch 19277960699119 [(1,662385685890315208097791)] (.branch 19277935673153 [(1,591190027310024)] .nil .nil) .nil)) (.branch 24517313933993 [(1,6427066743912660991)] (.branch 19767283462651 [(1,5181874756033183743)] (.branch 19615283408389 [(1,5046044315204296463700)] .nil .nil) .nil) (.branch 26177808768961 [(1,6862355501930512383)] (.branch 26040884883427 [(1,894757991465757899227135)] .nil .nil) .nil))) (.branch 29506484726041 [(1,113108191449822)] (.branch 28117330204091 [(1,7370789409021231103)] (.branch 27675664763821 [(1,1697440772181020)] (.branch 27675470770309 [(1,424357218478070)] .nil .nil) .nil) (.branch 29036534617621 [(1,420842131270282947)] (.branch 28538630462131 [(1,437592333752674)] .nil .nil) .nil)) (.branch 33530956743433 [(1,2105922915256890708)] (.branch 30088720249051 [(1,461360377152114)] (.branch 29650944045563 [(1,7772817075880067071)] .nil .nil) .nil) (.branch 34903034965921 [(1,8562877911639284)] (.branch 33534973051009 [(1,32908986887390164)] .nil .nil) .nil))))
private def B106 : Prices := (.branch 18840690283003 [(1,4938973913547538431)] B104 B105)
private def B107 : Prices := (.branch 9885185494397 [(1,303145688494840)] B103 B106)
private def B108 : Prices := (.branch 2471197912621 [(1,37891701326854)] B100 B107)
private def B109 : Prices := (.branch 51670565793677 [(1,101412097131056724)] (.branch 43337652024503 [(1,5316085315005700)] (.branch 36940487087807 [(1,9683727047146078207)] (.branch 35179606869571 [(1,35351470975664477524)] (.branch 35177929621507 [(1,1208704458122897785880575)] .nil .nil) (.branch 35179957592419 [(1,134856504104271)] .nil .nil)) (.branch 39534604619269 [(1,606197270828790)] (.branch 38250649403881 [(1,10027178237330980863)] .nil .nil) .nil)) (.branch 49898296298881 [(1,191276802479042)] (.branch 49649429533057 [(1,13015300055513694207)] (.branch 43628355080021 [(1,11436911514097025023)] .nil .nil) .nil) (.branch 51667465750741 [(1,13544316141762248703)] (.branch 50040468381887 [(1,13117808543501385727)] .nil .nil) .nil))) (.branch 52767867027457 [(1,13832779734045687807)] (.branch 52091410968577 [(1,817904607421283668)] (.branch 52091257393321 [(1,13086435137359959380)] (.branch 52091209642369 [(1,12779710098927860)] .nil .nil) .nil) (.branch 52758270974209 [(1,828375198656380244)] (.branch 52091510825279 [(1,1789850683150426200604671)] .nil .nil) .nil)) (.branch 59002278150649 [(1,14475225572959220)] (.branch 58539135037093 [(1,15345683015163707391)] (.branch 55351219626541 [(1,13905407196205798740)] .nil .nil) .nil) (.branch 59884345827841 [(1,58766504705721300)] (.branch 59309089742849 [(1,465615893874526548)] .nil .nil) .nil))))
private def B110 : Prices := (.branch 99299151617929 [(1,26030676801730379775)] (.branch 78124319059849 [(1,4791624902337404)] (.branch 70359497903131 [(1,4418951718972110164)] (.branch 67069945577731 [(1,67397604618526741844)] (.branch 67061923971331 [(1,17579880997540593663)] .nil .nil) (.branch 69809830953469 [(1,1096107425744067924)] .nil .nil)) (.branch 77488733835829 [(1,297040146370676)] (.branch 77097576180019 [(1,75658421424658644)] .nil .nil) .nil)) (.branch 85979254587181 [(1,22538945714501976063)] (.branch 79636598506489 [(1,305273627608206)] (.branch 78725281747517 [(1,20637360258421096447)] .nil .nil) .nil) (.branch 98842231752109 [(1,3396193222711687472218111)] (.branch 98491297235509 [(1,356871851152416609)] .nil .nil) .nil))) (.branch 118618156686881 [(1,31095038066525732863)] (.branch 104182554026497 [(1,27310831442722029567)] (.branch 104163640178569 [(1,27305873290970791935)] (.branch 103341277863427 [(1,27090295944230207487)] .nil .nil) .nil) (.branch 118617882214969 [(1,31094966115360833535)] (.branch 104692226988541 [(1,102737972084754900)] .nil .nil) .nil)) (.branch 156273930396161 [(1,40966273209771229183)] (.branch 134140145434657 [(1,4609020301780284159819775)] (.branch 131444353557061 [(1,32247681405998964)] .nil .nil) .nil) (.branch 179624025465601 [(1,11016940228556860)] (.branch 176978030021141 [(1,46393728701861986303)] .nil .nil) .nil))))
private def B111 : Prices := (.branch 66541369240201 [(1,2286344037741789307731967)] B109 B110)
private def B112 : Prices := (.branch 321055247677441 [(1,4922847131054094)] (.branch 267141920325169 [(1,4194484338332253524)] (.branch 232342698219871 [(1,890647009842837)] (.branch 209980384395581 [(1,55045097886995185663)] (.branch 209979482621941 [(1,52751325596927513940)] .nil .nil) (.branch 221405296476493 [(1,58040070039533780991)] .nil .nil)) (.branch 237235759726723 [(1,62189930997802074111)] (.branch 237234906402569 [(1,62189707303995047935)] .nil .nil) .nil)) (.branch 281472829095937 [(1,9671332765437173291810815)] (.branch 279273818587009 [(1,73209955899672887295)] (.branch 268280259149923 [(1,70328060254597414911)] .nil .nil) .nil) (.branch 318507660788971 [(1,1220946033024387)] (.branch 305998943356277 [(1,9383967596259160)] .nil .nil) .nil))) (.branch 474412561735037 [(1,3724454884661197140)] (.branch 420010231103297 [(1,12880313753834440)] (.branch 346638581231249 [(1,90869224238284537855)] (.branch 346582072453009 [(1,90854410801121591295)] .nil .nil) .nil) (.branch 470706884554939 [(1,6662312827546827)] (.branch 422142898475041 [(1,1109632761705820)] .nil .nil) .nil)) (.branch 536557336134427 [(1,32908849949578188)] (.branch 536463310342147 [(1,526449328549093588)] (.branch 479075684358289 [(1,1880531753001070420)] .nil .nil) .nil) (.branch 538376208076163 [(1,66040814857342660)] (.branch 536560602185761 [(1,140656142499384131583)] .nil .nil) .nil))))
private def B113 : Prices := (.branch 1255378137846907 [(1,329089846567739588607)] (.branch 844132838811649 [(1,221284358897440915455)] (.branch 693252176553973 [(1,181731898570564698111)] (.branch 632626525400581 [(1,1662904009624383)] (.branch 562944400171561 [(1,19342622305625530274152447)] .nil .nil) .nil) (.branch 804708699455161 [(1,210949557309973725183)] (.branch 790737853151509 [(1,207287183776549175295)] .nil .nil) .nil)) (.branch 1125684824561929 [(1,4315125160820726)] (.branch 1073114840039689 [(1,281310616627364233215)] (.branch 844280789766409 [(1,142032151146989032)] .nil .nil) .nil) (.branch 1224020707966729 [(1,300293080354504180)] (.branch 1125889085555233 [(1,38685254411064573893279743)] .nil .nil) .nil))) (.branch 1858352891218861 [(1,28494744332022534)] (.branch 1666918609199521 [(1,436972711889999233023)] (.branch 1588784626390147 [(1,399136592221234582868)] (.branch 1255420881344257 [(1,4812446711819650)] .nil .nil) .nil) (.branch 1808930348048387 [(1,474200237158796361727)] (.branch 1688847711993857 [(1,442721294612917649407)] .nil .nil) .nil)) (.branch 1901310720293659 [(1,1865819586848177364)] (.branch 1897886463688993 [(1,65210882344522531601383423)] (.branch 1888009640383931 [(1,494930399168805208063)] .nil .nil) .nil) (.branch 2251522787246209 [(1,552373590471069940)] (.branch 1916298952270369 [(1,470132009623663860)] .nil .nil) .nil))))
private def B114 : Prices := (.branch 562845750335521 [(1,8837428741268127060)] B112 B113)
private def B115 : Prices := (.branch 209455462582369 [(1,3211650426262990)] B111 B114)
private def B116 : Prices := (.branch 4292484398056513 [(1,1125249030044126543871)] (.branch 3333841530135073 [(1,873946554075728576511)] (.branch 3281481720373471 [(1,50316053045726554)] (.branch 2448289097486087 [(1,641804297171392790527)] (.branch 2448026897398321 [(1,641735562991585460223)] .nil .nil) (.branch 2548371000312601 [(1,668040167505946476543)] .nil .nil)) (.branch 3333817446497929 [(1,51118534179634910)] (.branch 3333233231530369 [(1,51109576216798990)] .nil .nil) .nil)) (.branch 3652944698929681 [(1,125514224127996368789700607)] (.branch 3377147815657729 [(1,3393646308453155558740)] (.branch 3376531455891457 [(1,885137461973210103807)] .nil .nil) .nil) (.branch 3832575174652681 [(1,1004686586584152408063)] (.branch 3831903557859841 [(1,240663980252573267284)] .nil .nil) .nil))) (.branch 7590630815838449 [(1,1989838324587154374655)] (.branch 5136358449381409 [(1,19689374055962066)] (.branch 5095818630634489 [(1,1335838279109047484415)] (.branch 4503043427008771 [(1,154723394011763476401225727)] .nil .nil) .nil) (.branch 6667694058282889 [(1,1747895991214509654015)] (.branch 6613448621359669 [(1,1733675875397709070335)] .nil .nil) .nil)) (.branch 9007128383586337 [(1,309482574707013284859478015)] (.branch 8935726802534659 [(1,2342447166923645648895)] (.branch 7591498986294529 [(1,1907146497335559968084)] .nil .nil) .nil) (.branch 10270855804262401 [(1,2692443223952562847743)] (.branch 9793101430465657 [(1,2567202781387989188607)] .nil .nil) .nil))))
private def B117 : Prices := (.branch 51241529497635293 [(1,13432659508628106248191)] (.branch 20545008020994049 [(1,315023456321908750)] (.branch 15330391601385769 [(1,644752469635424340)] (.branch 12709401524878391 [(1,3331693353337720930303)] (.branch 11240140216317433 [(1,2946535316866317156351)] .nil .nil) (.branch 15183153913404929 [(1,7449867520177351828)] .nil .nil)) (.branch 18811837771982219 [(1,147685467735241740628)] (.branch 17228598131788133 [(1,528343676041502744)] .nil .nil) .nil)) (.branch 30660601363667281 [(1,8037492683877195710463)] (.branch 26453750265769487 [(1,202812085370899399)] (.branch 25750699969741441 [(1,6750391492867900309503)] .nil .nil) .nil) (.branch 36028726135226401 [(1,138110116851701202)] (.branch 34339940700258307 [(1,9002009414928513630207)] .nil .nil) .nil))) (.branch 78345174632377487 [(1,615061850980584857940)] (.branch 71494503441104929 [(1,274062263190902226)] (.branch 68679892137934849 [(1,263272919862083586)] (.branch 58447065674127289 [(1,15321547584078424047615)] .nil .nil) .nil) (.branch 72057024921207049 [(1,17677990114002796020)] (.branch 72044397717362689 [(1,18886006595220324745215)] .nil .nil) .nil)) (.branch 100872767950504321 [(1,26443190881617004724223)] (.branch 92382917918128249 [(1,90658436783656521684)] (.branch 79375842463711279 [(1,19473540017763833780)] .nil .nil) .nil) (.branch 142988158861050121 [(1,37483487916471122919423)] (.branch 136286660992696321 [(1,35726730459269384372223)] .nil .nil) .nil))))
private def B118 : Prices := (.branch 10272655974629641 [(1,39378514569413622)] B116 B117)
private def B119 : Prices := (.branch 486740891159044609 [(1,7642480979051879087444)] (.branch 213366001559138689 [(1,3271612023906793230)] (.branch 164379032765184001 [(1,40327656038391808244)] (.branch 156674958719107561 [(1,41071400378461732470783)] (.branch 144114086349636097 [(1,4951722302116856464928669695)] .nil .nil) (.branch 161229372213024959 [(1,42265312549411214852095)] .nil .nil)) (.branch 213365583571371073 [(1,55932507539733498560511)] (.branch 180131033208676007 [(1,47220269569455163179007)] .nil .nil) .nil)) (.branch 245286748243960321 [(1,3761063473074058254)] (.branch 242929945070919937 [(1,63682627520671235964927)] (.branch 215044815341049503 [(1,1688245163637465964884)] .nil .nil) .nil) (.branch 457073994897327187 [(1,448541946992577079508)] (.branch 426732555021574657 [(1,111865378903575666884607)] .nil .nil) .nil))) (.branch 1152910440771616801 [(1,282847361469303321844)] (.branch 853465107895665667 [(1,223730757244201380610047)] (.branch 597378239781155233 [(1,156599121289191157399551)] (.branch 549438001323846913 [(1,144031875419038525161471)] .nil .nil) .nil) (.branch 1098875162503153081 [(1,16849419158381680574)] (.branch 964127985345217081 [(1,242209517982405895378260)] .nil .nil) .nil)) (.branch 1441048264092362207 [(1,377762156142228198391807)] (.branch 1315047326040983257 [(1,344731766237687514923007)] (.branch 1234894032867095569 [(1,310231725462248904971604)] .nil .nil) .nil) (.branch 1693350128355640847 [(1,51929403936239652640)] (.branch 1693347930108461089 [(1,443900999790352423714815)] .nil .nil) .nil))))
private def B120 : Prices := (.branch 27310883656672247809 [(1,7159384285294689729642495)] (.branch 4611087610366394401 [(1,1208768950531888093855743)] (.branch 2305554800269459489 [(1,24241261899976031197)] (.branch 2197756327223099527 [(1,552123274866756693972308)] (.branch 1972239983647677841 [(1,517010878273336859951103)] .nil .nil) .nil) (.branch 3893927125010944009 [(1,1020769632258868906295295)] (.branch 2591233073989695283 [(1,9389034055170046662339)] .nil .nil) .nil)) (.branch 9151314436407951361 [(1,2245122475065417400564)] (.branch 7773766018307723771 [(1,2037846119103259940225023)] (.branch 5912553439080269809 [(1,90659152732564137070)] .nil .nil) .nil) (.branch 18444474670973460481 [(1,4835108368147666824331263)] (.branch 18302489236986723841 [(1,4490210692807409582324)] .nil .nil) .nil))) (.branch 590220374787956932609 [(1,154722729928414182141853695)] (.branch 147572826618903134209 [(1,9051133365959392231484)] (.branch 36893133555457097761 [(1,141423678629252208082)] (.branch 35164034678608920961 [(1,9218040706789256976400383)] .nil .nil) .nil) (.branch 216748961288031436801 [(1,56819439707889712968761343)] (.branch 183014574875514368423 [(1,20722881093596703870664)] .nil .nil) .nil)) (.branch 1327011525282488647681 [(1,347868109283652704057688063)] (.branch 1171218556490400399361 [(1,307027917272619522290089983)] (.branch 1125240525253687935361 [(1,276059008862238106808564)] .nil .nil) .nil) (.branch 2693206619106815508481 [(1,676590957794173001127941460)] (.branch 2361165225934662402049 [(1,618965296987416140722733055)] .nil .nil) .nil))))
private def B121 : Prices := (.branch 1962293983804198921 [(1,514403594090367921946623)] B119 B120)
private def B122 : Prices := (.branch 144097175001112609 [(1,37774209843491663773695)] B118 B121)
private def B123 : Prices := (.branch 2251793370185731 [(1,590294121233968267263)] B115 B122)
private def B124 : Prices := (.branch 35177828976643 [(1,8630294042269748)] B108 B123)
private def B125 : Prices := (.branch 588970870073 [(1,18061773348904)] B93 B124)
private def B126 : Prices := (.branch 7088188333 [(1,31174181967998727749631)] B62 B125)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C0 : B0.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C1 : B1.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C2 : B2.valid=true := branch_valid (by decide +kernel) C0 C1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C3 : B3.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C4 : B4.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C5 : B5.valid=true := branch_valid (by decide +kernel) C3 C4
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C6 : B6.valid=true := branch_valid (by decide +kernel) C2 C5
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C7 : B7.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C8 : B8.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C9 : B9.valid=true := branch_valid (by decide +kernel) C7 C8
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C10 : B10.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C11 : B11.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C12 : B12.valid=true := branch_valid (by decide +kernel) C10 C11
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C13 : B13.valid=true := branch_valid (by decide +kernel) C9 C12
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C14 : B14.valid=true := branch_valid (by decide +kernel) C6 C13
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C15 : B15.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C16 : B16.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C17 : B17.valid=true := branch_valid (by decide +kernel) C15 C16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C18 : B18.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C19 : B19.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C20 : B20.valid=true := branch_valid (by decide +kernel) C18 C19
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C21 : B21.valid=true := branch_valid (by decide +kernel) C17 C20
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C22 : B22.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C23 : B23.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C24 : B24.valid=true := branch_valid (by decide +kernel) C22 C23
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C25 : B25.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C26 : B26.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C27 : B27.valid=true := branch_valid (by decide +kernel) C25 C26
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C28 : B28.valid=true := branch_valid (by decide +kernel) C24 C27
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C29 : B29.valid=true := branch_valid (by decide +kernel) C21 C28
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C30 : B30.valid=true := branch_valid (by decide +kernel) C14 C29
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C31 : B31.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C32 : B32.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C33 : B33.valid=true := branch_valid (by decide +kernel) C31 C32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C34 : B34.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C35 : B35.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C36 : B36.valid=true := branch_valid (by decide +kernel) C34 C35
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C37 : B37.valid=true := branch_valid (by decide +kernel) C33 C36
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C38 : B38.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C39 : B39.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C40 : B40.valid=true := branch_valid (by decide +kernel) C38 C39
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C41 : B41.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C42 : B42.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C43 : B43.valid=true := branch_valid (by decide +kernel) C41 C42
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C44 : B44.valid=true := branch_valid (by decide +kernel) C40 C43
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C45 : B45.valid=true := branch_valid (by decide +kernel) C37 C44
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C46 : B46.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C47 : B47.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C48 : B48.valid=true := branch_valid (by decide +kernel) C46 C47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C49 : B49.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C50 : B50.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C51 : B51.valid=true := branch_valid (by decide +kernel) C49 C50
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C52 : B52.valid=true := branch_valid (by decide +kernel) C48 C51
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C53 : B53.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C54 : B54.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C55 : B55.valid=true := branch_valid (by decide +kernel) C53 C54
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C56 : B56.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C57 : B57.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C58 : B58.valid=true := branch_valid (by decide +kernel) C56 C57
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C59 : B59.valid=true := branch_valid (by decide +kernel) C55 C58
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C60 : B60.valid=true := branch_valid (by decide +kernel) C52 C59
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C61 : B61.valid=true := branch_valid (by decide +kernel) C45 C60
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C62 : B62.valid=true := branch_valid (by decide +kernel) C30 C61
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C63 : B63.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C64 : B64.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C65 : B65.valid=true := branch_valid (by decide +kernel) C63 C64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C66 : B66.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C67 : B67.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C68 : B68.valid=true := branch_valid (by decide +kernel) C66 C67
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C69 : B69.valid=true := branch_valid (by decide +kernel) C65 C68
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C70 : B70.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C71 : B71.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C72 : B72.valid=true := branch_valid (by decide +kernel) C70 C71
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C73 : B73.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C74 : B74.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C75 : B75.valid=true := branch_valid (by decide +kernel) C73 C74
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C76 : B76.valid=true := branch_valid (by decide +kernel) C72 C75
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C77 : B77.valid=true := branch_valid (by decide +kernel) C69 C76
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C78 : B78.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C79 : B79.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C80 : B80.valid=true := branch_valid (by decide +kernel) C78 C79
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C81 : B81.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C82 : B82.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C83 : B83.valid=true := branch_valid (by decide +kernel) C81 C82
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C84 : B84.valid=true := branch_valid (by decide +kernel) C80 C83
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C85 : B85.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C86 : B86.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C87 : B87.valid=true := branch_valid (by decide +kernel) C85 C86
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C88 : B88.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C89 : B89.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C90 : B90.valid=true := branch_valid (by decide +kernel) C88 C89
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C91 : B91.valid=true := branch_valid (by decide +kernel) C87 C90
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C92 : B92.valid=true := branch_valid (by decide +kernel) C84 C91
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C93 : B93.valid=true := branch_valid (by decide +kernel) C77 C92
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C94 : B94.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C95 : B95.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C96 : B96.valid=true := branch_valid (by decide +kernel) C94 C95
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C97 : B97.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C98 : B98.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C99 : B99.valid=true := branch_valid (by decide +kernel) C97 C98
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C100 : B100.valid=true := branch_valid (by decide +kernel) C96 C99
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C101 : B101.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C102 : B102.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C103 : B103.valid=true := branch_valid (by decide +kernel) C101 C102
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C104 : B104.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C105 : B105.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C106 : B106.valid=true := branch_valid (by decide +kernel) C104 C105
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C107 : B107.valid=true := branch_valid (by decide +kernel) C103 C106
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C108 : B108.valid=true := branch_valid (by decide +kernel) C100 C107
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C109 : B109.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C110 : B110.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C111 : B111.valid=true := branch_valid (by decide +kernel) C109 C110
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C112 : B112.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C113 : B113.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C114 : B114.valid=true := branch_valid (by decide +kernel) C112 C113
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C115 : B115.valid=true := branch_valid (by decide +kernel) C111 C114
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C116 : B116.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C117 : B117.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C118 : B118.valid=true := branch_valid (by decide +kernel) C116 C117
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C119 : B119.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C120 : B120.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C121 : B121.valid=true := branch_valid (by decide +kernel) C119 C120
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C122 : B122.valid=true := branch_valid (by decide +kernel) C118 C121
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C123 : B123.valid=true := branch_valid (by decide +kernel) C115 C122
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C124 : B124.valid=true := branch_valid (by decide +kernel) C108 C123
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C125 : B125.valid=true := branch_valid (by decide +kernel) C93 C124
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C126 : B126.valid=true := branch_valid (by decide +kernel) C62 C125
def table := B126
theorem valid : table.valid=true := C126
end PP77DyadicPrices


namespace PP77ZeroBudget
open Finset ElevenForest OMA.ElevenCensusReplay OMA.ElevenPartitionBridge
open OMA.ElevenReplaySound OMA.ElevenParentRapid OMA.ElevenReplayCap PP77DyadicGroups
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
def initial (side : Bool) (s : Node) (x d : Nat) := PP77DyadicPrices.value PP77DyadicPrices.table side s x d (2^180)
def ordered (side : Bool) (s : Node) (x : Nat) :=
  s.openPrimes.insertionSort (fun a b=>initial side s x a ≤ initial side s x b)
def weights (side : Bool) (s : Node) (x : Nat) :=
  limits (PP77DyadicPrices.value PP77DyadicPrices.table side s x) x (initial side s x) (ordered side s x)
def upper (side : Bool) (s : Node) (x : Nat) :=
  (weights side s x).foldl (fun v u=>includePath v u.2) (PP77RootHeight.tail s x)
def kills (side : Bool) (s : Node) (x : Nat) :=
  let v:=upper side s x
  decide (2^s.twos*v.numerator*(threshold+1)<s.denominator*v.denominator*(2*threshold))

theorem limits_two {row : Nat→Nat→Nat} {x : Nat} {seed : Nat→Nat} (xs : List Nat)
    {u : Nat×Nat} (h : u∈limits row x seed xs) : 2≤u.2 := by
  induction xs with
  | nil => simp [limits] at h
  | cons r rs ih =>
    rcases List.mem_cons.mp h with e|t
    · subst u; exact le_max_left _ _
    · exact ih t

theorem upper_sound {a s S x} {side : Bool} (st : Realizes side a s S)
    (empty : s.parts=[]) (least : ∀p∈S,x≤p) :
    (∏p∈S,AW p) ≤ val (upper side s x) := by
  let os:=ordered side s x
  let P:=weights side s x
  let F:=fun r=>max 2 ((P.lookup r).getD 2)
  have perm : os.Perm s.openPrimes := List.perm_insertionSort _ _
  have key : P.map Prod.fst=os := keys _ _ _ _
  have nd := perm.nodup_iff.mpr st.nodup
  have initialBound := grouped st empty least os perm (PP77DyadicPrices.value PP77DyadicPrices.table side s x) (initial side s x)
    (PP77DyadicPrices.value_le PP77DyadicPrices.table side s x) (fun _ hp=>PP77DyadicPrices.value_good PP77DyadicPrices.table PP77DyadicPrices.valid st least hp)
  change (∏p∈S,AW p) ≤ (∏r∈s.openPrimes.toFinset,BW (F r))*val (PP77RootHeight.tail s x) at initialBound
  have vals (u) (h : u∈P) : F u.1=u.2 := by
    have eq := lookup_of_member (P:=P) (key ▸ nd) (show (u.1,u.2)∈P from h)
    simp [F,eq,max_eq_right (limits_two os h)]
  have mp : P.map (fun u=>BW u.2)=os.map (fun r=>BW (F r)) := by
    rw [←key,List.map_map]
    apply List.map_congr_left
    intro p h
    simp [vals p h]
  have same : os.toFinset=s.openPrimes.toFinset := by
    ext r
    simpa only [List.mem_toFinset] using perm.mem_iff (a:=r)
  unfold upper
  rw [rapid_fold_factor P _ (fun u=>BW u.2) (fun v u h=>rapid_inc_val v (by have := limits_two os h; omega)),mp,
    ←List.prod_toFinset (fun r=>BW (F r)) nd,same,mul_comm]
  exact initialBound

theorem no_kill {a s S x} {side : Bool} (st : Realizes side a s S) (ha : 262≤a)
    (empty : s.parts=[]) (least : ∀p∈S,x≤p) : kills side s x=false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  let v:=upper side s x
  let W:=(∏p∈S,ElevenForest.AW p)
  have h:=upper_sound st empty least
  change W    ≤    (v.numerator:ℚ)/v.denominator at h
  have hQ : (v.denominator:ℚ)*W    ≤    v.numerator := by
    by_cases zero : v.denominator=0
    · simp [zero]
    · exact (mul_comm _ _).trans_le ((le_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero zero)).mp h)
  have low := (div_le_iff₀ (by positivity : 0 < (threshold:ℚ)+1)).mp (weight_bounds st ha).1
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
  exact (not_lt_of_ge natural) (of_decide_eq_true yes)
end PP77ZeroBudget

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
    P.any (fun (r,L)=>(p+1)%r==0 && (L ≤ p || (rich && L ≤ PP77DeepHeight.fast s p))))

def failure (s : Node) (scan : Nat) (rich : Bool) (codes : List Nat) (x : Nat) (xs : List Nat) : Bool :=
  if s.parts=[] then PP77ZeroBudget.kills true s x else
  let ps:=x::xs
  let P:=getPrices s ps scan codes
  let v:=upper s ps x scan P
  2^s.twos*v.numerator*(threshold+1) < s.denominator*v.denominator*(2*threshold) &&
    valid s ps scan P rich

def leafCut (side : Bool) (s : Node) (count : Nat) : Bool :=
  if count=0 ∧ s.parts=[] then PP77ZeroBudget.kills side s (floor s) else false

def run (side : Bool) : Nat→Node→Plan→Bool
  | 0,_,_=>false
  | k+1,s,.node scale rich codes kids=>
    let N:=2^s.twos
    let hi:=ceiling s
    let scan:=max hi (scale*hi)
    if 2*s.denominator ≤ N then true else
    if threshold*(2*s.denominator-N) ≤ N || 2^128 ≤ scan+1 then false else
    if leafCut side s kids.length then true else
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
    · exact decide_eq_true ((of_decide_eq_true small).trans (PP77DeepHeight.fast_ge s (pos _ hp)))
    · exact (Bool.and_eq_true_iff.mp eff).2

private theorem no_failure {side : Bool} {a s S x xs scan rich codes} (r : Realizes side a s S)
    (ha : 262   ≤   a) (cat : Cata s.openPrimes.toFinset S ((x::xs).map (tag s)) scan)
    (within : ∃p∈S,p   ≤   scan) : failure s scan rich codes x xs=false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  unfold failure at yes
  split at yes
  · rename_i empty
    have inc : (excluded true).toFinset⊆(excluded side).toFinset := by
      cases side <;> decide
    have rt : Realizes true a s S := {r with fixed:=r.fixed.mono_left inc}
    have lo := ElevenRemainingWeight.first_lower r.state cat within
    exact Bool.false_ne_true ((PP77ZeroBudget.no_kill rt ha empty lo).symm.trans yes)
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
      then false else if leafCut side s kids.length then true else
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
    have noLeaf : leafCut side s kids.length=false := by
      unfold leafCut
      split
      · rename_i test
        exact PP77ZeroBudget.no_kill real ha test.2 (fun q mem=>low.trans (least q mem))
      · rfl
    simp only [noLeaf,Bool.false_eq_true,if_false] at h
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
    if leafCut side s kids.length then true else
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
          simp only [good,Bool.false_eq_true,if_false] at h
          split
          · rfl
          · rename_i later
            simp only [later,Bool.false_eq_true,if_false,Bool.and_eq_true] at h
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

namespace PP77ShapeBook
open OMA.ElevenGuidedFullChunks
private def a0 : Tree := (.step 1 true [] [])
private def a56 : Tree := (.step 4 true [] [a0,a0])
private def a2 : Tree := (.step 1 true [] [a0])
private def a1 : Tree := (.step 1 true [] [a2])
private def a3 : Tree := (.step 1 true [] [a1])
private def a11 : Tree := (.step 1 true [] [a3])
private def a4 : Tree := (.step 1 true [] [a0,a0])
private def a5 : Tree := (.step 1 true [] [a11])
private def a10 : Tree := (.step 1 true [] [a5])
private def a22 : Tree := (.step 1 true [] [a10])
private def a23 : Tree := (.step 1 true [] [a4])
private def a14 : Tree := (.step 1 true [] [a2,a0])
private def a32 : Tree := (.step 1 true [] [a14])
private def a13 : Tree := (.step 1 true [] [a0,a2])
private def a6 : Tree := (.step 1 true [] [a13])
private def a18 : Tree := (.step 1 true [] [a6])
private def a53 : Tree := (.step 1 true [] [a18])
private def a7 : Tree := (.step 1 true [] [a2,a2])
private def a19 : Tree := (.step 1 true [] [a7])
private def a45 : Tree := (.step 1 true [] [a0,a3])
private def a28 : Tree := (.step 1 true [] [a45])
private def a44 : Tree := (.step 2 true [] [a0,a0,a0])
private def a55 : Tree := (.step 2 true [] [a0,a0])
private def a15 : Tree := (.step 1 true [] [a0,a1])
private def a30 : Tree := (.step 1 true [] [a0,a11])
private def a31 : Tree := (.step 1 true [] [(.step 1 true [] [a19])])
private def a43 : Tree := (.step 1 true [] [a22])
private def a48 : Tree := (.step 1 true [] [a1,a1])
private def a33 : Tree := (.step 1 true [] [a1,a2])
private def a17 : Tree := (.step 1 true [] [a2,a1])
private def a42 : Tree := (.step 1 true [] [a17])
private def a8 : Tree := (.step 1 true [] [a23])
private def a41 : Tree := (.step 1 true [] [a8])
private def a20 : Tree := (.step 1 true [] [a41])
private def a52 : Tree := (.step 1 true [] [a15])
private def a47 : Tree := (.step 1 true [] [a1,a3])
private def a40 : Tree := (.step 1 true [] [a4,a0])
private def a21 : Tree := (.step 1 true [] [a0,a0,a2])
private def a12 : Tree := (.step 1 true [] [a0,a0,a0])
private def a16 : Tree := (.ref 1)
private def a9 : Tree := (.ref 0)
private def a24 : Tree := (.step 1 true [] [a52])
private def a36 : Tree := (.step 1 true [] [a0,a2,a0])
private def a54 : Tree := (.step 1 true [] [a3,a0])
private def a27 : Tree := (.step 1 true [] [(.step 1 true [] [a4,a2])])
private def a38 : Tree := (.step 1 true [] [a1,a0])
private def a51 : Tree := (.step 1 true [] [a2,a3])
private def a26 : Tree := (.step 1 true [] [a51])
private def a35 : Tree := (.step 1 true [] [a2,a0,a0])
private def a50 : Tree := (.step 2 true [] [(.step 2 true [] [a0])])
private def a49 : Tree := (.step 1 true [] [a0,a4])
private def a37 : Tree := (.step 4 true [] [a0,a0,a0])
private def a34 : Tree := (.step 1 true [] [a0,a2,a2])
private def a29 : Tree := (.ref 2)
private def a46 : Tree := (.step 1 true [] [a12])
private def a25 : Tree := (.step 1 true [] [a48])
private def a39 : Tree := (.ref 3)
private def atom (i : Nat) : Tree := (if i<28 then (if i<14 then (if i<7 then (if i<3 then (if i<1 then a0 else (if i<2 then a1 else a2)) else (if i<5 then (if i<4 then a3 else a4) else (if i<6 then a5 else a6))) else (if i<10 then (if i<8 then a7 else (if i<9 then a8 else a9)) else (if i<12 then (if i<11 then a10 else a11) else (if i<13 then a12 else a13)))) else (if i<21 then (if i<17 then (if i<15 then a14 else (if i<16 then a15 else a16)) else (if i<19 then (if i<18 then a17 else a18) else (if i<20 then a19 else a20))) else (if i<24 then (if i<22 then a21 else (if i<23 then a22 else a23)) else (if i<26 then (if i<25 then a24 else a25) else (if i<27 then a26 else a27))))) else (if i<42 then (if i<35 then (if i<31 then (if i<29 then a28 else (if i<30 then a29 else a30)) else (if i<33 then (if i<32 then a31 else a32) else (if i<34 then a33 else a34))) else (if i<38 then (if i<36 then a35 else (if i<37 then a36 else a37)) else (if i<40 then (if i<39 then a38 else a39) else (if i<41 then a40 else a41)))) else (if i<49 then (if i<45 then (if i<43 then a42 else (if i<44 then a43 else a44)) else (if i<47 then (if i<46 then a45 else a46) else (if i<48 then a47 else a48))) else (if i<53 then (if i<51 then (if i<50 then a49 else a50) else (if i<52 then a51 else a52)) else (if i<55 then (if i<54 then a53 else a54) else (if i<56 then a55 else a56))))))
private def readCount (b : Nat) : Nat×Nat :=
  if b%2=0 then (0,b/2) else if b%4=1 then (1,b/4) else if b%8=3 then (2,b/8) else ((b/8)%32,b/256)

private def decode : Nat→Nat→List Tree→List Tree
  | 0,_,stack=>stack
  | k+1,b,stack=>
    if b%2=0 then decode k (b/2) (a0::stack)
    else if b%4=1 then decode k (b/16) (atom (1+(b/4)%4)::stack)
    else if b%8=3 then decode k (b/512) (atom (5+(b/8)%64)::stack)
    else
      let (n,t):=readCount (b/8)
      if n=31 then decode k (t/256) (.ref (t%256)::stack)
      else decode k (t/8) (.step (2^(t%8)) true [] (stack.take n)::stack.drop n)
def unpack (n b : Nat) := (decode n b []).headD (.ref 0)
end PP77ShapeBook

namespace PP77Middle191Two
open Finset OMA.ElevenCensusReplay OMA.ElevenPartitionBridge OMA.ElevenReplaySound
open OMA.ElevenGuidedFullChunks

def residual (parts : List Nat) : Node := ⟨[47,61,73,127,191],parts,35227719429993,46,192⟩

private theorem profiles {U : Finset Nat} (total : ∑r∈U,cost r=3)
    (limit : (U.filter (fun r=>3∣r+1)).card≤2) :
    (∀j,0<j → ([3]:List Nat).count j=count U j) ∨
    (∀j,0<j → ([1,2]:List Nat).count j=count U j) := by
  have small (r : Nat) (hr : r∈U) : cost r≤3 := by
    rw [←total]; exact Finset.single_le_sum (f:=cost) (fun _ _=>Nat.zero_le _) hr
  have high (j : Nat) (hj : 3<j) : count U j=0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro r h
    obtain ⟨mem,eq⟩:=Finset.mem_filter.mp h
    have := small r mem
    omega
  have ones : count U 1≤2 := by
    apply Nat.le_trans _ limit
    apply Finset.card_le_card
    intro r hr
    obtain ⟨mem,eq⟩:=Finset.mem_filter.mp hr
    refine Finset.mem_filter.mpr ⟨mem,?_⟩
    by_contra no
    have zero : cost r=0 := Nat.factorization_eq_zero_of_not_dvd no
    omega
  have sum := (partition_value U (fun p hp=>(small p hp).trans (by decide))).trans total
  change count U 1+2*count U 2+3*count U 3+4*count U 4+5*count U 5=3 at sum
  rw [high 4 (by decide),high 5 (by decide)] at sum
  by_cases three : count U 3=1
  · left
    have one : count U 1=0 := by omega
    have two : count U 2=0 := by omega
    intro j pos
    rcases (show j=1 ∨ j=2 ∨ j=3 ∨ 3<j by omega) with rfl|rfl|rfl|big
    · rw [one];decide
    · rw [two];decide
    · rw [three];decide
    · rw [high _ big];simp [show 3≠j by omega]
  · right
    have c3 : count U 3=0 := by omega
    have two : count U 2=1 := by omega
    have one : count U 1=1 := by omega
    intro j pos
    rcases (show j=1 ∨ j=2 ∨ j=3 ∨ 3<j by omega) with rfl|rfl|rfl|big
    · rw [one];decide
    · rw [two];decide
    · rw [c3];decide
    · rw [high _ big];simp [show 1≠j by omega,show 2≠j by omega]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem uniform (carry : Closed true (81,residual [3])) (split : Closed true (81,residual [1,2])) : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1.H2 := by
  refine ⟨0,?_⟩
  intro p U prime large pr bal no total limit
  have hp : Odd p := prime.odd_of_ne_two (by omega)
  have dvd : 257 ∣ (2:Nat)^(8*p)+1 := by
    have h := hp.nat_add_dvd_pow_add_pow (256:Nat) 1
    rw [one_pow] at h
    rw [pow_mul,show (2:Nat)^8=256 by decide]
    exact h
  have restored : (2^(8*p)+1)*2^46*(∏ r∈U,(r+1)) =
      2^(8*p+1)*35227719429993*(∏r∈U,r) := by
    calc
      _ = ((2^(8*p)+1)/257*257)*2^46*(∏r∈U,(r+1)) := by rw [Nat.div_mul_cancel dvd]
      _ = 257*(((2^(8*p)+1)/257)*2^46*(∏r∈U,(r+1))) := by ring
      _ = _ := by rw [bal];ring
  let O := ([47,61,73,127,191] : List Nat).toFinset
  have disj : Disjoint O U := by
    apply Finset.disjoint_left.mpr
    intro r slot mem
    have h : ∀q∈O,q≤191 := by decide
    exact (h r slot).not_gt (pr r mem).1
  have den : denominator 3 O=35227719429993 := by decide
  have state : State (8*p) 46 3 O U :=
    ⟨by decide,fun r h=>⟨(pr r h).2.1,by have := (pr r h).1;omega⟩,
     disj,no,total,by simpa only [den] using restored⟩
  have fixed : Disjoint (excluded true).toFinset U := by
    apply Finset.disjoint_left.mpr
    intro r old mem
    have h : ∀q∈(excluded true).toFinset,q≤191 ∨ q∈({257,331,661}:Finset Nat) := by decide
    rcases h r old with low | eq
    · exact low.not_gt (pr r mem).1
    · exact (pr r mem).2.2 eq
  obtain h|h:=profiles total limit
  · have st : Realizes true (8*p) (residual [3]) U :=
      ⟨state,den.symm,by decide,by decide,h,by decide,fun r hr=>(pr r hr).1,fixed,by decide⟩
    exact (close carry (8*p) U (by omega) st).elim
  · have st : Realizes true (8*p) (residual [1,2]) U :=
      ⟨state,den.symm,by decide,by decide,h,by decide,fun r hr=>(pr r hr).1,fixed,by decide⟩
    exact (close split (8*p) U (by omega) st).elim
end PP77Middle191Two

namespace PP77Middle191Two
open OMA.ElevenGuidedFullChunks OMA.ElevenCensusReplay
private def box0 : Box := ((81,⟨[47, 61, 73, 127, 191],[3],35227719429993,46,192⟩),PP77ShapeBook.unpack 16 0xf827e2207f8e88787878787d4679b)
private def box1 : Box := ((78,⟨[47, 73, 127, 191, 1097, 6143, 8191],[],1180633218436033932959,71,8192⟩),PP77ShapeBook.unpack 64 0x1f03fce607f81fe07faed643e09f88ac0ff0f0f83c3c3c3e1f52587e496430f398cc3e20350f0fe0c661e1e1e1f0f83db61e1e1e1f0fc87c3e07f823349916)
private def box2 : Box := ((76,⟨[47, 127, 191, 9343, 16381, 70207],[1],9444881187276879466329,74,70208⟩),PP77ShapeBook.unpack 69 0x137e93f9760f99937e1f2183c3e1e1f6db4e597f25fc8ff44fd5edf0f806179cc45b2d4bdbcc9fe94d53e25c060327f26c9844fd3b00305e)
private def box3 : Box := ((77,⟨[47, 127, 191, 8191, 9343, 17551],[1],1180631768856882881667,71,17552⟩),PP77ShapeBook.unpack 62 0x12fe1e1f5a987c3e07f8cef721f0f0f87c3c3c3c3c3ea93119879ee561f03fc1e1f71a8d6cbe4bf878787c3e1f25843c3fa1e1f07e0c2785e)
private def box4 : Box := ((78,⟨[47, 73, 127, 191, 1097, 16381],[1],1153079423251436649,61,16382⟩),PP77ShapeBook.unpack 89 0x24fd93f03fc3e1f198a87c0ff0f87c0ff50f0f836b21e1f0fac8c0ff03fc76835078787e362a1e1e1f0f0f0f0f8cd21e1e1e1f658cd5be1f51997c8ff0f0f0f03fd464600f0f0f0f0f0f0fe87878781fed54e)
private def box5 : Box := ((78,⟨[47, 127, 191, 1097, 8191, 9343],[1],73793689843085893749,67,9344⟩),PP77ShapeBook.unpack 58 0x45fc3c3e07f87f44161f71a8781fe07f87c4a607f80ff680b0f87ca690f81ffa4b11992fe1e07fac83c0ff50f94c52234f16c3c3da6)
private def box6 : Box := ((75,⟨[47, 61, 127, 1151, 4583, 131071, 149503, 262111],[],2535312430991951235454444928347,102,262112⟩),PP77ShapeBook.unpack 79 0x2fe904fc481fe07878781feb2330f83e1f03fc0ff5a187c3d0606fc17f04fc26501fe4827e4921f903fc669b07c2607fee83e1f03fc5aa37b500c3c3e07faa4c6693)
private def box7 : Box := ((76,⟨[47, 61, 127, 1151, 4583, 8191, 131071, 149503],[],79228815739343532204323200507,97,149504⟩),PP77ShapeBook.unpack 72 0x5fc0ff03fcd690f0fa878781fed45a88c3eae303fc0ff0f0f827fa1f7da92d065103fc3e1f59182c3e1e1e07fe827ea07f81e1e1f03fe419c8cc198ac3c3e1f0f8cd203)
private def box8 : Box := ((77,⟨[47, 61, 73, 127, 1151, 8191, 73327],[],4722408633047290195643,73,73328⟩),PP77ShapeBook.unpack 66 0x1ff0f81fe1f0fe887d26a10f0fc87c3fa1f11987c3e1e1e1f5d0f0f0f0f59817f0aa1f62c13f01febaa07f87ca65903ff43c3c3e3188cc0603)
private def box9 : Box := ((77,⟨[47, 61, 73, 127, 1151, 4583, 8191, 131071],[],38686203948897867273001837,86,131072⟩),PP77ShapeBook.unpack 72 0x27e230f81fe1f10f0f81fe1107d43e07f81fe1fd50f9270b08cc3c3e1e1e07f83e29390f4187c3e1f0584061f0f0f87878781ff2281fe1f0f03fc110f0f8ed466)
private def box10 : Box := ((77,⟨[47, 61, 1151, 4583, 8191, 74167],[],2361204681220794931219,72,74168⟩),PP77ShapeBook.unpack 49 0xbf87c3c3c3e07f9e6a1f6d8cc3e1e1f10f03ff554a607f867a0bf943e1ebb0faec1e1f21a43fb21f0f8ec1eab)
private def box11 : Box := ((72,⟨[47, 191, 4603, 8191, 74167, 4194271, 7995391, 16777183],[1],10889036482478988081582639445743657237111,134,16777184⟩),PP77ShapeBook.unpack 63 0x46fc1f04fc13f9d09a87c0ff04755367fe43e0fa4c3c3c3e664dfd8c1bf112f8a7a97c47f81e5e9b5cab7c644ec17c5e)
private def box12 : Box := ((75,⟨[47, 61, 191, 4603, 8191, 74167, 131071, 524287],[1],81129678261289015844137279710309,107,524288⟩),PP77ShapeBook.unpack 67 0x8dfc878787c3efb0f8261e1f21c937f1b0f03fd4260f0f9c68bf8787b6d9bfc3fc0fbac146fe4d6c9f927e43fd4a2c0ccd81186f0)
private def box13 : Box := ((75,⟨[61, 191, 4603, 8191, 74167, 131071, 770047],[1],2535303988978540330242639956907,102,770048⟩),PP77ShapeBook.unpack 56 0x47fa27e1f258787c2621f14d23f5cdb27f4ffe4d3d6b2f9793c17a83ef354f2f0f8f2f93c1e1f03fd65640cd45e)
private def box14 : Box := ((75,⟨[47, 61, 191, 8191, 74167, 131071, 441887],[],4951760828001958018906113301,93,441888⟩),PP77ShapeBook.unpack 22 0xf04fc0bfa6cc62b0f719261e07f81fea07f80e54331)
private def box15 : Box := ((75,⟨[47, 61, 191, 4603, 74167, 524221],[1],75558189015412569417327,77,524222⟩),PP77ShapeBook.unpack 61 0x47f937e47f927e09fcbac3e09f8aa26b7593fe07f84b2f07827fafb0fa8cc079ec3c3f2330247fa91fe1e07fccaab789d8bc)
private def box16 : Box := ((75,⟨[47, 191, 4603, 74167, 262111, 499711],[1],309486313250327239876134807,89,499712⟩),PP77ShapeBook.unpack 49 0x49fa2ffc9f828bd9626fc8ff65fc3c0ff12d41e1f1b4fe1fe49ca06281ff4303fe43be0bc)
private def box17 : Box := ((76,⟨[47, 61, 191, 4603, 8191, 74167, 131071],[1],154742876060800698556586907,88,131072⟩),PP77ShapeBook.unpack 66 0xabf11878787cc7289f913f03fc17f0ec4441b25a4c16d868b03fc493f45fc5bec7f8127e8bfa888132032f8bc0da27e43992fb26)
private def box18 : Box := ((76,⟨[47, 61, 191, 4603, 74167, 262111],[1],37779166574820169322757,76,262112⟩),PP77ShapeBook.unpack 43 0x13fe3bb181fe1f0587b8c3c3c0ff3183e130f87d43c3db62a07f81fe220fa80c3e1e1e1f00c232db7f26)
private def box19 : Box := ((74,⟨[61, 73, 127, 191, 4603, 131071, 144383, 524221],[],1267654698210998504401375612523,101,524222⟩),PP77ShapeBook.unpack 47 0x7f87c3c3e4b0fa86c3c3e0bf81fe098cf417f10c13fa181fea1e1e1f04c0ff5ec1303fc0ff5d24d409)
private def box20 : Box := ((75,⟨[61, 73, 4603, 8191, 131071, 144383, 388111],[],316914671622320656252698110359,99,388112⟩),PP77ShapeBook.unpack 75 0x1fe1f03fc3f07a1e1f0f0f4d87ca721f5c187c0ff1dac81fe07f87c3e07f83e1f12d43e07fa82c4430f0fccc83e1f0f87c86087c3f21e07fa8787cad43c3c3c3e698ac3c3e203)
private def box21 : Box := ((75,⟨[61, 73, 127, 191, 4603, 131071, 144383, 262111],[],633828558189738734211618693593,100,262112⟩),PP77ShapeBook.unpack 68 0x5fc17f0fa98787cd61e1f0f0f03fc9bd8787c3e09f95a930f0f878781fed5ed207fa87c3c0ff50fc2d643c17f03fc0ff219cc3c3e431d2ed54466230fa16)
private def box22 : Box := ((73,⟨[47, 61, 4603, 131071, 149503, 262111, 388111, 524287],[1],10633833468527250079201873166658876621,124,524288⟩),PP77ShapeBook.unpack 57 0x227e330f84e513f25827ea47f8781fe5c5a2fe48fe41b019ec023fc5f9f0bdb8787c1e1e07fb553cbcbe6f929e2)
private def box23 : Box := ((73,⟨[47, 61, 4603, 131071, 149503, 388111, 524221],[1],40564855445761375958380001216313,106,524222⟩),PP77ShapeBook.unpack 28 0x87f8cdb75f43fd4be1e07fa9513f14fe2198cc3b82)
private def box24 : Box := ((71,⟨[47, 61, 127, 191, 131071, 149503, 262111, 1048573, 7070191],[],680564810086191960347102294645745560567,130,7070192⟩),PP77ShapeBook.unpack 87 0x7837e1f07fc0bf856827faba21f03ff5407fa943c13f018a87607f90c13f03fc0ff095413f510c20781fe09f8a6b0f0fc2c4b0f0f87acc07f94440ff0fd2d230f0f0f813f5dd5)
private def box25 : Box := ((71,⟨[127, 191, 4603, 131071, 149503, 524221, 524287, 770047, 7995391],[1],2854495781850052028387910846168828109258580307,152,7995392⟩),PP77ShapeBook.unpack 75 0x10ff547fcabf47ff366b2cbe2f91fe49f86d5689f94c97f5b9b1fe2df9db362f4f00be4f03c3c0ff5137c21d8d275f54c0cb9b027fd60609e)
private def box26 : Box := ((72,⟨[61, 127, 191, 131071, 149503, 524221, 524287, 865363],[1],5316914147078158014007956827906073471,123,865364⟩),PP77ShapeBook.unpack 80 0x24fcc9fa2fe51f8787c43e25acec3f6321fe66fcbc8ff81fe3b2582603c0ff55550818787d437238f93d13f007d4360a689f90e3e89f82060f03fc329e)
private def box27 : Box := ((73,⟨[47, 61, 127, 191, 4603, 131071, 149503, 524221, 524287],[1],1329230072805326531072504126136693897,121,524288⟩),PP77ShapeBook.unpack 86 0x191f89ff4afc0ff10d743fba47f8064323fc8ff527853cbec7f99e07c87b9309703fe4421e1f218465ec3e1f027e1f14d492db37e43926fe5441e1e1e1f0f92e54bc066)
private def box28 : Box := ((74,⟨[47, 127, 191, 4603, 131071, 149503, 262111, 499711],[1],10384628779272717437045905840197471,114,499712⟩),PP77ShapeBook.unpack 97 0x14bfc2fe5f0f827ed1f60bec9fcad93f5501927e532f8bc4f2e0cccff91fe1f21aaa37e8f8011fe8dfb27e2f09345fd5460ff543fc3c3d964f003f3225fc8bfa801a)
private def box29 : Box := ((74,⟨[47, 61, 4603, 131071, 149503, 262111, 388111],[1],20282466413485839014131331058483,105,388112⟩),PP77ShapeBook.unpack 79 0x13fe1f03fc4d6a1e1f0f518787d40ff58d87e54bea9e07fcb7c693f327e02f0465b4f87c49f937e26fcbc5218818047f8787c3e0f0f718bc8ff14fc997866bb)
private def box30 : Box := ((70,⟨[47, 131071, 149503, 441887, 524287, 776221, 1048447, 7995391],[],356811951215561494601855536254055574217293171,149,7995392⟩),PP77ShapeBook.unpack 61 0x7c3ee301fe07fab2d43fa1e1f11987878787c13f0f81fe90f0f94c70607f81fe1f0f4187a0ca1e1e07f8864350f8787d43e01c2c561f0f87c0659)
private def box31 : Box := ((72,⟨[47, 61, 131071, 149503, 388111, 441887, 524287, 1048447],[],1361131498417380084007616497455940548131,131,1048448⟩),PP77ShapeBook.unpack 60 0xf81fe1e1e1e1f9903fc661e07faec3fa250f0f8787c630f0fa81fe07faa887c0ff1de8a87c3c0ff2882c3c3e1f0f0f83e4ba1878787d46603)
private def box32 : Box := ((72,⟨[47, 61, 8191, 131071, 149503, 441887, 524287, 776221],[],21267672548715503126732987521528622873,125,776222⟩),PP77ShapeBook.unpack 49 0x3e1f0f06fc3e1f318787c43e07f90d44b2b8c13f03fc6618e554230f87c3c3c3e21e1f1da83c0ff03ff75416)
private def box33 : Box := ((72,⟨[47, 4603, 131071, 149503, 388111, 499711, 524287, 1048447],[1],348449754841551369511311916764377075170767,139,1048448⟩),PP77ShapeBook.unpack 75 0xa3fc93f25fd1bf2a2ff5e43fd45e24fd409f9d993f0127ea21e1f0f8ec661eb36fa061513f05fe469f45a1fe24fc27819364c3f0b0197c9e)
private def box34 : Box := ((72,⟨[4603, 8191, 131071, 149503, 388111, 499711, 524287, 770047],[1],44601553239762848269165249197549305784581151,146,770048⟩),PP77ShapeBook.unpack 68 0x4bfa7d97f0f87cd6110f0f0f8b4d8ff24fd50ff50279bc12fe5e87f8abf3c24fd3232f147f9723fc1e1e1e1e1e1e1f0f87d73289e)
private def box35 : Box := ((72,⟨[47, 4603, 8191, 131071, 149503, 499711, 524287, 776221],[1],5444525598200411705282202857108319869661,133,776222⟩),PP77ShapeBook.unpack 48 0x22fe2fc3fc49f94d1bf50804bfa4c87f90d43c3c3ea0310ff11fe1f018ac3c3e1f03fd6665033)
private def box36 : Box := ((73,⟨[61, 4603, 8191, 131071, 149503, 388111, 524287, 770047],[1],5444536437311833728733368288972041145501,133,770048⟩),PP77ShapeBook.unpack 69 0x47fb7cc7f927e2243fd17f52fe9fb1b0f81fe6b551103047f87aac0ff11780f0fa569e5f4fa1fe49fa91fea1e1e1e1e1f218b782793c9ede)
private def box37 : Box := ((74,⟨[47, 61, 8191, 131071, 149503, 388111, 441887],[],20282497894957305233886620285789,105,441888⟩),PP77ShapeBook.unpack 64 0x1fe09f87e661e1f2987c3c0ff03fd42330f0f8cf54350181fe07f87e43e7b0f8787878787c1e1f0f81ff63298880c661f1987d2c3c3c3c3c3e07f82b08cb61e9b)
private def box38 : Box := ((74,⟨[47, 61, 4603, 8191, 131071, 149503, 388111, 524287],[1],332308563702807991266076368821235501,119,524288⟩),PP77ShapeBook.unpack 65 0x25fc4687f87c3e53a1878787c23f503fc0ff5c5a407f81ffa1f31aa4a6b79944bcbe87fb7c53f263315978be5fb9a781e1e1fa180cbcbcbcbcbd3d3d6b)
private def box39 : Box := ((75,⟨[47, 61, 127, 191, 4603, 131071, 149503, 262111],[1],1267657417058331242777926153821,101,262112⟩),PP77ShapeBook.unpack 71 0x91f87c13f081feb630f7180ff03fc0f89ac1f03fc221d88c0ff03c3e0bf827ea09f92de6a49c2ca6d96d864dfc4c66d197f0f9ac1f48c8ff13d3c22)
private def box40 : Box := ((75,⟨[47, 61, 4603, 8191, 131071, 149503, 388111],[1],633829493584254408875437248723,100,388112⟩),PP77ShapeBook.unpack 69 0x43fc4649fa37e5b6181fe24b52f827e87f80d93f03c3e1392fb7c08ff23fe76cda7927e9afb1fe05e0cd5be3e47fe4cde4f132f92f87c5e9fa8b8f545827ff)
private def box41 : Box := ((75,⟨[47, 61, 127, 191, 8191, 131071, 149503, 441887],[],1267659384655367544486983745043,101,441888⟩),PP77ShapeBook.unpack 49 0x1e1e1f0f0f0f8787827e07f83e09fa9410f80d4a6a1e07f827f21350981fe0f87e54761e09fc81fe330cdb625)
private def box42 : Box := ((75,⟨[127, 191, 4603, 8191, 131071, 149503, 183487],[1],2535310689406957511691510456561,102,183488⟩),PP77ShapeBook.unpack 61 0x47fcbd1bf0f0f71b7d931143fc336f4f13f93a18787c43c3c3c3e07fa9549bf047fa27e44fcab1f227e013d6b0)
private def box43 : Box := ((75,⟨[47, 61, 191, 4603, 8191, 131071, 149503, 195071],[],20282492079420622392910292960191,105,195072⟩),PP77ShapeBook.unpack 23 0x7f90c0ff0f0f04fc0ff04fd7486296007f8260b)
private def box44 : Box := ((70,⟨[73, 127, 191, 4603, 366973, 524221, 16777183, 67108351],[1],1361129470298362242037045294010421097377,131,67108352⟩),PP77ShapeBook.unpack 123 0x1a3f2afc0017d37fd04fd202fe1096a51f92fe5e5014ec24fe4dfb45e11ff284e4987df629326fc49f8978178127e1710ff124fc5e049f8a27e37013c2f6ea07f92c23fcb974f4e5)
private def box45 : Box := ((74,⟨[73, 127, 191, 4603, 131071, 262111, 366973],[1],79228470820799480790052713909,97,366974⟩),PP77ShapeBook.unpack 98 0x137e5fe5fe3c4bf993f5d0fa979787a78a10ff4fb724ca6de0f88781fe4307c860f0f0f0f0fc6d513f48fd93f11978c604fca1f07c7321fe5eb393144fd493f297cbf93097047faaa708c9f891c)
private def box46 : Box := ((72,⟨[73, 4603, 8191, 131071, 366973, 524287, 776221],[1],41538455216723437956327354016109919,116,776222⟩),PP77ShapeBook.unpack 93 0x8f88ff26fc13f04fc761d81fea53195887f97c665e04fc4171e09bf22fe1f4987bcc0ff90f03fd4554bea5e9e8f84cbd3cbf6bb59554ba8ff24fc93fd2f863c5cbe52f97c5e287c26178be2f86c)
private def box47 : Box := ((74,⟨[73, 4603, 8191, 131071, 366973, 388111],[1],39614284476269870398331958267,96,388112⟩),PP77ShapeBook.unpack 59 0x13e1f03fc3e1f9507c761e1fd90f0f8787d7457247f88c3c3e1f0f5187827e07f90c6b6330f87cc6634d83c3c3e0597f7a7a7c8ff6fe889e)
private def box48 : Box := ((75,⟨[73, 127, 191, 4603, 131071, 183487, 262111],[1],39614343359037406925644127271,96,262112⟩),PP77ShapeBook.unpack 80 0x22fe2324fc3c3c3c3c13f290787f97c665e2e24fcbc03af0f87c17f1ad827e6a90c443ea931783e1e1e1e1e09f81fed29d6c0ff03fd960b0f81fe43299426b8b943fc97f5550fa72903)
private def box49 : Box := ((75,⟨[127, 4603, 8191, 131071, 183487, 223087],[1],19807158460695580445923706559,95,223088⟩),PP77ShapeBook.unpack 83 0x12fe4bf92cbea7b089fa92ff25324fc3f229f24fd517f85fc3d4622fefb91980cd811ff9b007878787c3c3c3e1f0992c3c3f20b0f0f0f03fc87a1e1e1fd943fc2fa78)
private def box50 : Box := ((75,⟨[73, 4603, 8191, 131071, 183487, 388111],[1],19807196212520620617262676073,95,388112⟩),PP77ShapeBook.unpack 33 0xbe1e1e1e1e1f03fd27430f04fc961f1984261e1e09fa87eb6203fc4997d3c)
private def box51 : Box := ((71,⟨[47, 61, 127, 131071, 223087, 441887, 524221, 1048573],[],664614364852380302265461701674599771,120,1048574⟩),PP77ShapeBook.unpack 58 0xf0f0f87878787c0ff03fc0ff0881fe919e81fe09f81f0d83e1b504fc5507827e2a83c3e1e1eeb0f878787f4261f0f0fd0d76)
private def box52 : Box := ((74,⟨[47, 61, 127, 131071, 223087, 262111, 441887],[],316914336276872141848866534557,99,441888⟩),PP77ShapeBook.unpack 61 0x1f0fa87c3c3e8b0f0f87ce6a3390f0f87c0ff0f87c660f80d43e3d83e1f078787c5b607f87e43e1f01fe00d43e1e1f1987d8e43c3c3fb223)
private def box53 : Box := ((73,⟨[47, 73, 131071, 262111, 388111, 441887, 499711],[],2596161995657349396890754964689929,112,499712⟩),PP77ShapeBook.unpack 75 0x7c3c0ff0f0f87c3e1e1f02c030f87c0ff0f59d0c3c0ff2190d7b19878787c0ff0f0f03fc1f09a887c66a1e1e1e1f0f87c486aa1f0faa4f061f0787f161e1f0fbcc3e431158787c1e1f33)
private def box54 : Box := ((74,⟨[47, 73, 4603, 131071, 262111, 388111, 499711],[1],81130245963407698849851738809703,107,499712⟩),PP77ShapeBook.unpack 63 0xbe9e89fac7cbf1e2a1fea5e1f25fe3e136fcd8bd8ff55552fc97a7a791e0f0f0f0f87827e1f0faa4c3c0ff2a4d660f0f81fed5198d7d6b)
private def box55 : Box := ((75,⟨[47, 61, 73, 4603, 131071, 262111, 388111],[1],9903614296599173582012315253,94,388112⟩),PP77ShapeBook.unpack 69 0x49f81fe230f0f81fe3bd0f0f87c6c43e030f0f0f0f0f0f0f81fe250f0f87c4061e1f3187879ec3c3cf65b4f44fc8ff4f97d48ff4e091feb25e917d3c2f27a797d7)
private def box56 : Box := ((76,⟨[47, 61, 127, 4603, 8191, 131071, 223087],[1],309488537644706323273383219,89,223088⟩),PP77ShapeBook.unpack 98 0x25fc9bf0fe9ae4475f24fc9ff24fc87f943d5605f0f0f0f0f87c763b291fe64cc9907f91feaa5e0f0f0f0f0fec87878787878787f750ffe4fc2647fa87878781fe192f07878787cac662f21fe4f01797d3c)
private def box57 : Box := ((76,⟨[47, 61, 127, 191, 4603, 8191, 131071, 149503],[1],39614445418638634813472128701,96,149504⟩),PP77ShapeBook.unpack 68 0x15fe232d81fe07f83c13f3aca07f8072a4303fca7b6187c0ff50f8787c2b0f0f83cf60390f03fc13f59a43e0f798cd171304fff1e89f87c4669f91093f0bc)
private def box58 : Box := ((76,⟨[61, 73, 127, 191, 4603, 8191, 131071, 144383],[],19807218011194303069796264633,95,144384⟩),PP77ShapeBook.unpack 71 0x6fc0ff0f0f8ec13f1143c3c3e1f04fca6280ff2409fb43e0f0f0f0f83d561e1e1f331196c3c3c3e1fc583c3c3c0ff03fd5643c3e1f0f890c0ff3543da603)
private def box59 : Box := ((76,⟨[73, 127, 191, 4603, 8191, 131071, 183487],[1],1237952952962200747499918151,91,183488⟩),PP77ShapeBook.unpack 64 0x51f827e15d0c3c3e6607f83e1f498787c862a1e1e1f0f0f87c96488cb647fb0c3c3c3c3c3e07f887c3f634981fed950f0f0f87c3e3b1d963e44c9e)
private def box60 : Box := ((76,⟨[47, 61, 73, 191, 4603, 8191, 131071, 195071],[],9903626828877717735981561481,94,195072⟩),PP77ShapeBook.unpack 45 0x7c3e07f8661e1e1e1f0787878787c26930f03fc3e1f0f8583c3c3e1fadc83f21b503fc3e93098781fe4b555)
private def box61 : Box := ((77,⟨[47, 61, 127, 191, 4603, 8191, 149503],[1],302236539117261902430531,79,149504⟩),PP77ShapeBook.unpack 86 0x19ff26fc3fb21f54992fe49fa1fe5e9f527d0ff2f02d23fd3d13f13264ec8ff0f91647fa7f2725e37e3e09f3b6f37cbebb2fd7a80cde1ec64fc0629f69a797b7cbe5e17a8)
private def box62 : Box := ((77,⟨[47, 61, 73, 127, 191, 4603, 8191, 131071],[1],19343120309028048543396891,85,131072⟩),PP77ShapeBook.unpack 71 0x6bfc465b61c4c3e1e1e1f50f0f0f0f0f827e1de88c813ffb37e1e07f84db721e1e1e07f87c3c3c3e85878787c961e1f549a80c17ff87c066f2f44fc4f0bd3e9e05e)
private def box63 : Box := ((77,⟨[47, 61, 73, 191, 4603, 8191, 48767],[],18889522703046036845047,75,48768⟩),PP77ShapeBook.unpack 44 0x6fc3e161f0fe2c3eba1e07fc6c1f7d87c13f03fd5543c3eba1e1f0f8d887878787c3c3e4b956d0ca633)
private def box64 : Box := ((77,⟨[47, 61, 191, 4603, 8191, 74167],[1],1180603459657748079717,71,74168⟩),PP77ShapeBook.unpack 52 0x25fe2303fd43e1f5319aa37ea07f81f2795513f5923fc8ff31fe0331793432d9330f0f0fcc97a7d3c)
private def box65 : Box := ((77,⟨[47, 127, 191, 4603, 9343, 31231],[1],1180599345885197358591,71,31232⟩),PP77ShapeBook.unpack 61 0x49ff521f25e937e4b68fd48ff24fc12f087f97c42a7e893f54f23fdb84f0265fd11feaa4a2fe47c0)
private def box66 : Box := ((78,⟨[47, 61, 73, 127, 191, 4603, 8191],[1],147577422229387496421,68,8192⟩),PP77ShapeBook.unpack 79 0xb7f11827e0787d2612d8787c7607f827f214c658607f87c0ff04fc65a87f5443e1f0fbec4661e1f558cc061e1f0180e2649f87acd4be47fb7e4bf260f2f372fa7d3c8e0bf265e)
private def box67 : Box := ((78,⟨[47, 61, 127, 191, 4603, 9343],[1],2305931929781212221,62,9344⟩),PP77ShapeBook.unpack 57 0x4dfe88c3e20303fc3f0b03fc3c3e07f8787c0ff09621e07f87c7621f51587c0ff5280c3c3ea633487d40ff551983c3c3c3c3e1f218c6)
private def box68 : Box := ((73,⟨[73, 191, 1151, 6143, 15493, 131071, 524287, 770047, 1048447],[],21778107000732981092121588045468590993107,135,1048448⟩),PP77ShapeBook.unpack 68 0x13f04fc13f078787d43eb4b281e1e1f0f0f926db03fd43c13f0f87de6b209f87d43eeb9100f81fe53d03fd643303fc361e1f0f0fe92c030f8787c862)
private def box69 : Box := ((75,⟨[47, 73, 191, 1151, 6143, 8191, 15493, 131071, 524287],[],10384634043725137252068264625055171,114,524288⟩),PP77ShapeBook.unpack 69 0x7f81fe09f87c135991187c3ea1e09f8827e1f2981fe1e1f04fcd50064301987c0ff04fc10f87e443c3c3d9607f8942621f03fc0ff8d86cd61e07fac826)
private def box70 : Box := ((76,⟨[47, 73, 191, 1151, 6143, 8191, 15493, 131071],[],19807155324707912368737475133,95,131072⟩),PP77ShapeBook.unpack 61 0x27e09fa4c3e5355506fc0ff04fc3c3e0bf9f6a24a904fc0ff04fc55c5813f04fcd5259403fc13f0a01fe08b6c4603)
private def box71 : Box := ((75,⟨[61, 73, 127, 191, 6143, 16381, 108193, 131071],[],39614083106467915727329583153,96,131072⟩),PP77ShapeBook.unpack 70 0x67ea07f8409f81fea2a01bf5098ac582fe09fea3606fdba09feea4c541b0f0f0f98ca620bf90caa1e1f027e04303fc2330f0f8e69)
private def box72 : Box := ((73,⟨[47, 61, 127, 191, 1151, 16381, 131071, 149503, 524287, 1572607],[],5444518182921359413819244151949560110041,133,1572608⟩),PP77ShapeBook.unpack 63 0x1ff0f03fc3e1f52180f813f03fd40ffb98cc0a0df81feba0bf890600ffc2c0ff05fca607f8ec2508549a81f07d2c)
private def box73 : Box := ((73,⟨[47, 61, 127, 6143, 16381, 131071, 149503, 524287, 1758727],[],170141204665716405274823085470926440623,128,1758728⟩),PP77ShapeBook.unpack 50 0x27e09fa90c13f41e8a827f03fd5a0bf80580ff2460bf850f0fa5e827eae31981fe4a8207f996)
private def box74 : Box := ((74,⟨[47, 61, 1151, 6143, 16381, 131071, 149503, 388111],[],649037122892088849593001374465161,110,388112⟩),PP77ShapeBook.unpack 72 0x1bf104fd413f5d9d1980ff0f87c13f0a07f84a09f83fe4190ec629303ff425827e207f974a90f81fe13180ff03fc35b590f8787c630f0f0f03fd596)
private def box75 : Box := ((74,⟨[47, 61, 127, 191, 1151, 6143, 16381, 131071, 149503, 524287],[],21267662675853478255591903651342101209,125,524288⟩),PP77ShapeBook.unpack 57 0x17f1196c3e1b04fc3c17fd91d8813f0f8861f07fc0ff03fd52a23607fb4507c0ff2409feb4158787ee607f955643)
private def box76 : Box := ((72,⟨[47, 127, 6143, 16381, 131071, 223087, 499711, 524287, 1178623],[],1393796644437223453494543836689147421872733,141,1178624⟩),PP77ShapeBook.unpack 56 0x3fe1f0fea8cc0ff2c82ff27310f75a8c3e132981fe07f83fa33103fc0ff03fc27221587c3f735059ac3c3c3e0f0f87c3eb195461f83)
private def box77 : Box := ((72,⟨[61, 127, 1151, 6143, 16381, 131071, 223087, 770047, 1048573],[],5444521394367699215184000853391786648309,133,1048574⟩),PP77ShapeBook.unpack 57 0xf82fe07f87c13f682609fb41304fc1ff952983f53515407f87c17f55d017fd1de81e09fa8e94a30f0f88cc060b)
private def box78 : Box := ((74,⟨[47, 61, 127, 1151, 6143, 16381, 131071, 223087, 524287],[],166153981233671680811505227455274071,118,524288⟩),PP77ShapeBook.unpack 52 0x7f87c3c3eb187c4061f1187c3c17f0f5587c6b07c43e07f90d261b3183c3c0ff288787c3e1ecb0f0f0f86c3e1f990fd6c0633)
private def box79 : Box := ((71,⟨[73, 6143, 16381, 131071, 388111, 499711, 524287, 770047, 1178623],[],22835978091789363148881079488716656523411947051,155,1178624⟩),PP77ShapeBook.unpack 51 0x1f05fc0ff218d0c13f39aa878781fe0a6c0f81fe0bfad0c07f8ec5543f6303fd4760f03fc43fa20f0f0f0fa87c26)
private def box80 : Box := ((70,⟨[47, 73, 16381, 131071, 499711, 524287, 776221, 1178623, 1572607],[],713623868955547337992728142936549807928306689,150,1572608⟩),PP77ShapeBook.unpack 70 0x37e07fcc841bf03fd40ff5552581fe24b0f87ca62209fc6d43c3e1f0f87c2cd61e1e1e07fb5443e1f0fa4c43e1eab551417f03fc01827e907c130571b5)
private def box81 : Box := ((72,⟨[47, 73, 1151, 6143, 16381, 131071, 388111, 499711, 1048573],[],2722263973245419097277838155238125048273,132,1048574⟩),PP77ShapeBook.unpack 40 0xf0f87c3e1e1f0fc2c1f0fb6c0f82fee3571806a09fe81fe2b1983e09f81fed018d73a22b)
private def box82 : Box := ((67,⟨[73, 6143, 16381, 770047, 776221, 1048573, 1178623, 7995391, 33554167],[],374144427807444059765543987245850416138506126044203,169,33554168⟩),PP77ShapeBook.unpack 46 0x9f827e1e1e1e1ebb59586c0ff0f83c3e1f1d0fa2f43c0ff5590f0f90c3fba1e1e1f0fa0c3ead8781feaaa)
private def box83 : Box := ((74,⟨[47, 73, 1151, 6143, 16381, 131071, 388111, 499711],[],2596160661437419328246901412908901,112,499712⟩),PP77ShapeBook.unpack 65 0x3c0ff04fc1e1e0bf81fe2587a8c13f681fe1e09fa43e4b49843c3f16d30fab6c3e16db1187878787878787c630fa87cb61e1f04fda1f49a43c3e0f82cc3)
private def box84 : Box := ((75,⟨[73, 127, 191, 1151, 6143, 16381, 131071, 183487],[],1267655467281512061016744398757,101,183488⟩),PP77ShapeBook.unpack 68 0x13f03fc3c23f01fe36c4486035143e1e07f81feb232330f0f03fd0b504fca07f81fe07f87c034987c6650787c3c3c3c3f1b10f03fc3e0f0fe9cd36155)
private def box85 : Box := ((75,⟨[47, 61, 73, 1151, 6143, 16381, 131071, 388111],[],316914777436723584277834560751,99,388112⟩),PP77ShapeBook.unpack 59 0x3e230f81fe07f83e0f39887d43c3c3eb1b4d87c3c3c3c3e0df827e5058787e52607f81fe590f88787c56930f0f0f87c3ea0353996c562a5)
private def box86 : Box := ((75,⟨[47, 61, 127, 191, 1151, 6143, 16381, 131071, 149503],[],40564924699360232574128108557607,106,149504⟩),PP77ShapeBook.unpack 58 0xbf88c0ff07fc40ff04c5413f2887c0ff0ec5a430782fe07827e0a07f8787c3c3e96331d3996e1607f87c661e07f90c3e25a4c1633)
private def box87 : Box := ((75,⟨[47, 61, 127, 1151, 6143, 16381, 131071, 223087],[],316914173408212831543611089833,99,223088⟩),PP77ShapeBook.unpack 70 0x1fe0303fc0ff118781fe07f83fea13f9a09f802fe15514a09f83e3a07f81fe08209f843e139280a888787c0ff0f8060fa80c5b)
private def box88 : Box := ((76,⟨[47, 61, 73, 127, 191, 1151, 6143, 16381, 131071],[],19807224624611526042362707937,95,131072⟩),PP77ShapeBook.unpack 44 0x1ff1196d861f0f81fe1e07f87e441e1f0fd8c1f0f8cd41f1987f436519c4c3c3e1e1e1e1e07faa4d265)
private def box89 : Box := ((76,⟨[47, 61, 191, 1151, 6143, 16381, 74167],[],1208929973263942821781919,81,74168⟩),PP77ShapeBook.unpack 40 0x7d0609f8781fe07f81feba0f81feb0b1413f2587c96bb1087c3c0ffd551987c13f0a5)
private def box90 : Box := ((76,⟨[47, 73, 127, 191, 1151, 8191, 24571, 31231],[],154743316810582344419690179,88,31232⟩),PP77ShapeBook.unpack 50 0xdf813f29417f027ea51d0fa8ce417f04fc013f00c0ff06d440ff504fd423a935987c3e1f0b519)
private def box91 : Box := ((77,⟨[47, 61, 191, 1151, 6143, 8191, 18541],[],151119358837927888284407,78,18542⟩),PP77ShapeBook.unpack 62 0x1f0f0f81fe2b0f3987c3e3b0f0f87c1e1e1f198cd4e61e1e1e1f0f83c3c3c17f076a10f0f0f87c3c3e1f07c9720f81fe1f07c3e0d8d4cb33)
private def box92 : Box := ((77,⟨[61, 127, 191, 1151, 6143, 8191, 13723],[],302232994948832570241361,79,13724⟩),PP77ShapeBook.unpack 46 0xbf81fe435549827e1e1f530f0fd8e743e07f8546607f82fe38cab21f0f8781fe9101fe09f90c87aa4b1)
private def box93 : Box := ((77,⟨[47, 61, 73, 127, 191, 1151, 6143, 16381],[],151118284171262339055647,78,16382⟩),PP77ShapeBook.unpack 51 0xdf88c13f2d83e6987c3c3e0f9587d96ac303fc0ff0f8787c872298878781feaa21e1e1f0fe80c3c3c3c3e7307c3ce6a)
private def box94 : Box := ((77,⟨[47, 73, 191, 1151, 6143, 8191, 15493],[],151117755450922876675523,78,15494⟩),PP77ShapeBook.unpack 55 0x27e1f07c0ff243e2988c3e07fa0c13f2a884c3c3c3e07fe87c1e09f940ff07de62a88787c3e07fa8787f43ebaa2b3)
private def box95 : Box := ((77,⟨[47, 61, 127, 191, 1151, 9343, 16381],[1],9445419303486788841717,74,16382⟩),PP77ShapeBook.unpack 67 0x64fc3c0ff0f87c660f0fa4e43e1f0f8787c3eb98787d2720303fc3c3e658787c3ea1f10f0f3d83c3c3f4b110f0f0f0f0f0f87c3e97230f0f95a1fe07f8d633018)
private def box96 : Box := ((79,⟨[47, 61, 73, 127, 1151, 4583],[],36034008630590317,56,4584⟩),PP77ShapeBook.unpack 67 0xbf837e232d81fe09fa81ff7b0f0f87f54c60f0f0f0f0f81fe21e1f0f8ef451c87c761351b0c3e1f03fd061f49a8878787c430fce0c1f0fa0c543c3e0f88cc06)
private def box97 : Box := ((79,⟨[47, 61, 73, 127, 191, 1151, 8191],[1],36902370842064959457,66,8192⟩),PP77ShapeBook.unpack 80 0x117f44fcbe1e1e1fd03fc0ff040ff4194e4447f83fe4dfa7d447fe825fc028925f4f03c3fa1f2198c2327a7cbc3e1e1f10f0f0f0fee86c5f2f2f19dad3dbd1e)
private def box98 : Box := ((79,⟨[47, 61, 73, 127, 191, 1151, 6143],[],9225217274358240587,64,6144⟩),PP77ShapeBook.unpack 61 0x13f06fc465b61c4c13f04ffe1f0f0f81fe4878787878787c86a1f0f0f87c3e1f2b50f8da2d43c3e1e1e1f0f87a0c641f0f0f99940ff0f0f7583d36a)
private def box99 : Box := ((80,⟨[47, 61, 73, 127, 191, 1151],[1],4505233895991327,53,1152⟩),PP77ShapeBook.unpack 75 0x197f03fc6607f87ca607fa8841f0f8781fe1f0f0f0f0f8a4c0773198cc232afcb6c324fc0ff078787c1e1f51997d4bc1322c93f23fd3f1f32606cbea40e53e2f089827ff)
private def box100 : Box := ((80,⟨[47, 73, 127, 191, 1097],[1],70391271793629,47,1098⟩),PP77ShapeBook.unpack 64 0x25fc3e22b04fc461e1f04fc13f018856a3b0787e5543c3c3d36a4df96c865f4fc27e1e07fc8c7fea27e1f07d4d0ff117192062f30d3ea5c9e)
private def box101 : Box := ((81,⟨[47, 61, 73, 127, 191],[1, 2],35227719429993,46,192⟩),PP77ShapeBook.unpack 45 0x12fe232da1fe9f0f0f0f03fc2a12f24fc665f0f8ae3878787878781fe0f0f0f0fcc8bc9cbe9c3d3cbc)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts0 : ((rowGood true box0 [] ∧ rowGood true box1 []) ∧ (rowGood true box2 [] ∧ rowGood true box3 [])) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts1 : ((rowGood true box4 [] ∧ rowGood true box5 [box2,box3]) ∧ (rowGood true box6 [] ∧ rowGood true box7 [box6])) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts2 : ((rowGood true box8 [] ∧ rowGood true box9 [box7]) ∧ (rowGood true box10 [] ∧ rowGood true box11 [])) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts3 : ((rowGood true box12 [box11] ∧ rowGood true box13 []) ∧ (rowGood true box14 [] ∧ rowGood true box15 [])) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts4 : ((rowGood true box16 [] ∧ rowGood true box17 [box14,box12,box13]) ∧ (rowGood true box18 [box16,box15] ∧ rowGood true box19 [])) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts5 : ((rowGood true box20 [] ∧ rowGood true box21 [box19]) ∧ (rowGood true box22 [] ∧ rowGood true box23 [])) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts6 : ((rowGood true box24 [] ∧ rowGood true box25 []) ∧ (rowGood true box26 [] ∧ rowGood true box27 [box25,box26])) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts7 : ((rowGood true box28 [] ∧ rowGood true box29 [box23,box22]) ∧ (rowGood true box30 [] ∧ rowGood true box31 [])) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts8 : ((rowGood true box32 [box30] ∧ rowGood true box33 []) ∧ (rowGood true box34 [] ∧ rowGood true box35 [])) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts9 : ((rowGood true box36 [] ∧ rowGood true box37 [box32,box31]) ∧ (rowGood true box38 [box36] ∧ rowGood true box39 [box29,box24,box28,box27])) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts10 : ((rowGood true box40 [box37,box34,box35,box33,box38] ∧ rowGood true box41 []) ∧ (rowGood true box42 [] ∧ rowGood true box43 [])) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts11 : ((rowGood true box44 [] ∧ rowGood true box45 [box44]) ∧ (rowGood true box46 [] ∧ rowGood true box47 [box46])) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts12 : ((rowGood true box48 [box45] ∧ rowGood true box49 []) ∧ (rowGood true box50 [] ∧ (rowGood true box51 [] ∧ rowGood true box52 [box51]))) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts13 : ((rowGood true box53 [] ∧ rowGood true box54 []) ∧ (rowGood true box55 [box53,box54] ∧ rowGood true box56 [box52])) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts14 : ((rowGood true box57 [box42,box43,box39,box40,box41] ∧ rowGood true box58 [box21,box20]) ∧ (rowGood true box59 [box49,box48,box47,box50] ∧ rowGood true box60 [])) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts15 : ((rowGood true box61 [] ∧ rowGood true box62 [box58,box57,box59,box60,box56,box55]) ∧ (rowGood true box63 [] ∧ rowGood true box64 [box17,box18])) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts16 : ((rowGood true box65 [] ∧ rowGood true box66 [box63,box64,box62,box61]) ∧ (rowGood true box67 [box65] ∧ rowGood true box68 [])) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts17 : ((rowGood true box69 [box68] ∧ rowGood true box70 [box69]) ∧ (rowGood true box71 [] ∧ rowGood true box72 [])) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts18 : ((rowGood true box73 [] ∧ rowGood true box74 []) ∧ (rowGood true box75 [box72,box73] ∧ rowGood true box76 [])) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts19 : ((rowGood true box77 [] ∧ rowGood true box78 [box77]) ∧ (rowGood true box79 [] ∧ rowGood true box80 [])) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts20 : ((rowGood true box81 [] ∧ rowGood true box82 []) ∧ (rowGood true box83 [box79,box80,box81] ∧ rowGood true box84 [])) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts21 : ((rowGood true box85 [box83,box82] ∧ rowGood true box86 [box74,box75]) ∧ (rowGood true box87 [box76,box78] ∧ rowGood true box88 [box86,box84,box87,box85])) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts22 : ((rowGood true box89 [] ∧ rowGood true box90 []) ∧ (rowGood true box91 [] ∧ rowGood true box92 [])) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts23 : ((rowGood true box93 [box89,box71,box88] ∧ rowGood true box94 [box70]) ∧ (rowGood true box95 [] ∧ rowGood true box96 [box8,box10,box9])) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts24 : ((rowGood true box97 [box95] ∧ rowGood true box98 [box92,box94,box93,box91,box90]) ∧ (rowGood true box99 [box96,box66,box67,box98,box97] ∧ (rowGood true box100 [box1,box5,box4] ∧ rowGood true box101 [box100,box99]))) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def ticket0 : Ticket true := giveRows box0 [] facts0.1.1
private def ticket1 : Ticket true := giveRows box1 [] facts0.1.2
private def ticket2 : Ticket true := giveRows box2 [] facts0.2.1
private def ticket3 : Ticket true := giveRows box3 [] facts0.2.2
private def ticket4 : Ticket true := giveRows box4 [] facts1.1.1
private def ticket5 : Ticket true := giveRows box5 [ticket2,ticket3] facts1.1.2
private def ticket6 : Ticket true := giveRows box6 [] facts1.2.1
private def ticket7 : Ticket true := giveRows box7 [ticket6] facts1.2.2
private def ticket8 : Ticket true := giveRows box8 [] facts2.1.1
private def ticket9 : Ticket true := giveRows box9 [ticket7] facts2.1.2
private def ticket10 : Ticket true := giveRows box10 [] facts2.2.1
private def ticket11 : Ticket true := giveRows box11 [] facts2.2.2
private def ticket12 : Ticket true := giveRows box12 [ticket11] facts3.1.1
private def ticket13 : Ticket true := giveRows box13 [] facts3.1.2
private def ticket14 : Ticket true := giveRows box14 [] facts3.2.1
private def ticket15 : Ticket true := giveRows box15 [] facts3.2.2
private def ticket16 : Ticket true := giveRows box16 [] facts4.1.1
private def ticket17 : Ticket true := giveRows box17 [ticket14,ticket12,ticket13] facts4.1.2
private def ticket18 : Ticket true := giveRows box18 [ticket16,ticket15] facts4.2.1
private def ticket19 : Ticket true := giveRows box19 [] facts4.2.2
private def ticket20 : Ticket true := giveRows box20 [] facts5.1.1
private def ticket21 : Ticket true := giveRows box21 [ticket19] facts5.1.2
private def ticket22 : Ticket true := giveRows box22 [] facts5.2.1
private def ticket23 : Ticket true := giveRows box23 [] facts5.2.2
private def ticket24 : Ticket true := giveRows box24 [] facts6.1.1
private def ticket25 : Ticket true := giveRows box25 [] facts6.1.2
private def ticket26 : Ticket true := giveRows box26 [] facts6.2.1
private def ticket27 : Ticket true := giveRows box27 [ticket25,ticket26] facts6.2.2
private def ticket28 : Ticket true := giveRows box28 [] facts7.1.1
private def ticket29 : Ticket true := giveRows box29 [ticket23,ticket22] facts7.1.2
private def ticket30 : Ticket true := giveRows box30 [] facts7.2.1
private def ticket31 : Ticket true := giveRows box31 [] facts7.2.2
private def ticket32 : Ticket true := giveRows box32 [ticket30] facts8.1.1
private def ticket33 : Ticket true := giveRows box33 [] facts8.1.2
private def ticket34 : Ticket true := giveRows box34 [] facts8.2.1
private def ticket35 : Ticket true := giveRows box35 [] facts8.2.2
private def ticket36 : Ticket true := giveRows box36 [] facts9.1.1
private def ticket37 : Ticket true := giveRows box37 [ticket32,ticket31] facts9.1.2
private def ticket38 : Ticket true := giveRows box38 [ticket36] facts9.2.1
private def ticket39 : Ticket true := giveRows box39 [ticket29,ticket24,ticket28,ticket27] facts9.2.2
private def ticket40 : Ticket true := giveRows box40 [ticket37,ticket34,ticket35,ticket33,ticket38] facts10.1.1
private def ticket41 : Ticket true := giveRows box41 [] facts10.1.2
private def ticket42 : Ticket true := giveRows box42 [] facts10.2.1
private def ticket43 : Ticket true := giveRows box43 [] facts10.2.2
private def ticket44 : Ticket true := giveRows box44 [] facts11.1.1
private def ticket45 : Ticket true := giveRows box45 [ticket44] facts11.1.2
private def ticket46 : Ticket true := giveRows box46 [] facts11.2.1
private def ticket47 : Ticket true := giveRows box47 [ticket46] facts11.2.2
private def ticket48 : Ticket true := giveRows box48 [ticket45] facts12.1.1
private def ticket49 : Ticket true := giveRows box49 [] facts12.1.2
private def ticket50 : Ticket true := giveRows box50 [] facts12.2.1
private def ticket51 : Ticket true := giveRows box51 [] facts12.2.2.1
private def ticket52 : Ticket true := giveRows box52 [ticket51] facts12.2.2.2
private def ticket53 : Ticket true := giveRows box53 [] facts13.1.1
private def ticket54 : Ticket true := giveRows box54 [] facts13.1.2
private def ticket55 : Ticket true := giveRows box55 [ticket53,ticket54] facts13.2.1
private def ticket56 : Ticket true := giveRows box56 [ticket52] facts13.2.2
private def ticket57 : Ticket true := giveRows box57 [ticket42,ticket43,ticket39,ticket40,ticket41] facts14.1.1
private def ticket58 : Ticket true := giveRows box58 [ticket21,ticket20] facts14.1.2
private def ticket59 : Ticket true := giveRows box59 [ticket49,ticket48,ticket47,ticket50] facts14.2.1
private def ticket60 : Ticket true := giveRows box60 [] facts14.2.2
private def ticket61 : Ticket true := giveRows box61 [] facts15.1.1
private def ticket62 : Ticket true := giveRows box62 [ticket58,ticket57,ticket59,ticket60,ticket56,ticket55] facts15.1.2
private def ticket63 : Ticket true := giveRows box63 [] facts15.2.1
private def ticket64 : Ticket true := giveRows box64 [ticket17,ticket18] facts15.2.2
private def ticket65 : Ticket true := giveRows box65 [] facts16.1.1
private def ticket66 : Ticket true := giveRows box66 [ticket63,ticket64,ticket62,ticket61] facts16.1.2
private def ticket67 : Ticket true := giveRows box67 [ticket65] facts16.2.1
private def ticket68 : Ticket true := giveRows box68 [] facts16.2.2
private def ticket69 : Ticket true := giveRows box69 [ticket68] facts17.1.1
private def ticket70 : Ticket true := giveRows box70 [ticket69] facts17.1.2
private def ticket71 : Ticket true := giveRows box71 [] facts17.2.1
private def ticket72 : Ticket true := giveRows box72 [] facts17.2.2
private def ticket73 : Ticket true := giveRows box73 [] facts18.1.1
private def ticket74 : Ticket true := giveRows box74 [] facts18.1.2
private def ticket75 : Ticket true := giveRows box75 [ticket72,ticket73] facts18.2.1
private def ticket76 : Ticket true := giveRows box76 [] facts18.2.2
private def ticket77 : Ticket true := giveRows box77 [] facts19.1.1
private def ticket78 : Ticket true := giveRows box78 [ticket77] facts19.1.2
private def ticket79 : Ticket true := giveRows box79 [] facts19.2.1
private def ticket80 : Ticket true := giveRows box80 [] facts19.2.2
private def ticket81 : Ticket true := giveRows box81 [] facts20.1.1
private def ticket82 : Ticket true := giveRows box82 [] facts20.1.2
private def ticket83 : Ticket true := giveRows box83 [ticket79,ticket80,ticket81] facts20.2.1
private def ticket84 : Ticket true := giveRows box84 [] facts20.2.2
private def ticket85 : Ticket true := giveRows box85 [ticket83,ticket82] facts21.1.1
private def ticket86 : Ticket true := giveRows box86 [ticket74,ticket75] facts21.1.2
private def ticket87 : Ticket true := giveRows box87 [ticket76,ticket78] facts21.2.1
private def ticket88 : Ticket true := giveRows box88 [ticket86,ticket84,ticket87,ticket85] facts21.2.2
private def ticket89 : Ticket true := giveRows box89 [] facts22.1.1
private def ticket90 : Ticket true := giveRows box90 [] facts22.1.2
private def ticket91 : Ticket true := giveRows box91 [] facts22.2.1
private def ticket92 : Ticket true := giveRows box92 [] facts22.2.2
private def ticket93 : Ticket true := giveRows box93 [ticket89,ticket71,ticket88] facts23.1.1
private def ticket94 : Ticket true := giveRows box94 [ticket70] facts23.1.2
private def ticket95 : Ticket true := giveRows box95 [] facts23.2.1
private def ticket96 : Ticket true := giveRows box96 [ticket8,ticket10,ticket9] facts23.2.2
private def ticket97 : Ticket true := giveRows box97 [ticket95] facts24.1.1
private def ticket98 : Ticket true := giveRows box98 [ticket92,ticket94,ticket93,ticket91,ticket90] facts24.1.2
private def ticket99 : Ticket true := giveRows box99 [ticket96,ticket66,ticket67,ticket98,ticket97] facts24.2.1
private def ticket100 : Ticket true := giveRows box100 [ticket1,ticket5,ticket4] facts24.2.2.1
private def ticket101 : Ticket true := giveRows box101 [ticket100,ticket99] facts24.2.2.2

theorem checked0 : Closed true (81,(⟨[47, 61, 73, 127, 191],[3],35227719429993,46,192⟩ : Node)) := ticket0.property
theorem checked1 : Closed true (81,(⟨[47, 61, 73, 127, 191],[1, 2],35227719429993,46,192⟩ : Node)) := ticket101.property
end PP77Middle191Two

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1.H2 := 
  PP77Middle191Two.uniform PP77Middle191Two.checked0 PP77Middle191Two.checked1
