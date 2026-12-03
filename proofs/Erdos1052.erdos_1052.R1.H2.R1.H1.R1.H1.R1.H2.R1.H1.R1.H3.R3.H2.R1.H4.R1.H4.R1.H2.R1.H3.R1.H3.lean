import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1

/-! The general forest enumeration and soundness argument are from the merged four-unit least-prime proof, with its original credits below. The residual state after cancelling 383 and 487 and the certificates below are derived separately. -/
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
private def w0x16 (i : Nat) : Nat := if i<8 then if i<4 then if i<2 then if i<1 then 0xe400344000051b583741052a8060170c0020653fd0580603a3481022b005c4d1c0c02520130700b81a130e0d06000220 else 0x2003a104dc81a8c17640000b87041e35620637000501105a02c1341a65c100eb06101781de14162b480af263e15c02d else if i<3 then 0xe2c0c8faabf00c801e01b98e82ea08182024130431030c10322610140405182559802eeb000a06018ed610010802ec38 else 0x4f0ef8a30ac5a05e1a69013816001002801bc80ca94101a89162dca953ba0008834e80c0030620f0db98e081c5801982 else if i<6 then if i<5 then 0x640c267000101af418cd700c0f801c600a2860c2228c16c0124bf2e0383c02a978e210f81608005ac0b8dd519e000400 else 0x1c05c0621d4846023f51a14099f428c4091021c7eda07a20982e00a030c0738144d82568034906a47510cc216f7a1028 else if i<7 then 0x800fc3000186178d8b0a6c0a147742740005e0858501a800410200b00e03398620087885e05a03c70ff30161488b0b80 else 0x4f80ce05c021460d00280480020000100b06040155420571c0c28b031cb600083001d5b88793f035792c871ce01811b else if i<12 then if i<10 then if i<9 then 0xa780e8026140eef002c78cc25d55448b9fc014461511520d15230e152158a4303a8358256e217819962fae08c03fa014 else 0xdaae4210a2b5b6001f58d52006cc071dd80400e00020362c28180436000e0100558103e034080984103006c00744440 else if i<11 then 0xc04c18a13078fb5600e2703ae3560703bae5963e28030988dfccbf00000038004f984f4200b00802c8071ad41ef13819 else 0xc880254052060052065b1a17a0004680018004813810a4c0c0080b328fe881f9201254a4e182308048e131c245e46a20 else if i<14 then if i<13 then 0x901e29bc712800182d3b8000cdc18da30cf70f84aaf3e545a051011060101821059088020a8e24005400890a00000003 else 0xa0580741f5000682860532e0a081407c158c0004341f28041e720f34082606186a38a300b46801560520482686c5600 else if i<15 then 0x600201101c1008ab00014181800f05208268e86ee4900000182b0a00100020e82020341536002906a011c240901bc58 else 0xc00fe0097e819d1691871d9d86621031ba2400041006e1800a4db32c115a1d818186198ca8488c031c0400624c03780
private def w16x32 (i : Nat) : Nat := if i<24 then if i<20 then if i<18 then if i<17 then 0x1e01541c6007ddf3bf1ca5a8e8000060360502d43120447d408a06e71a79021f7600761e84c08002a004b55c2884ae28 else 0x9900c000f4c1615575a3c800b681b7c9b16188649520814c028edafa0002ba0000068438005500778d0792e0dc83c61d else if i<19 then 0xc8780c289c00004b0c281400200c6161f16ed3fb96ee117404c82bc05446129008000822063c300b0a2004401018232 else 0x41d083e3a628b4026801aa28700c025489000e0839eaae00010a784350c0035838112dcb9e9a35b7a28b684ef434213c else if i<22 then if i<21 then 0xa1843c73504010d805000d8001327760e54056882c808570625002b18984346ed7985b0302e058c00103e10ac51903b8 else 0x3041cd0ba03d0365b58001ac180a002180003c0033c2b0102c60e641c74e518cc3023b413d0007da260094260358aa38 else if i<23 then 0x10505ce0480442a8185400114c6878628005010cd6d800960c2216700ac0ed81a60001840800166ce9193401b18d8000 else 0x185628b8000c4031e0c44100d062041e9220038c3d830b8040c09b3484400284f8e1c133edbdc05a0f0643702d8004c5 else if i<28 then if i<26 then if i<25 then 0x40000fc4cc004c60580072c694a382c01012081440360db10c004407827080a00980c2b57402084550a4c010003ce45 else 0x1b85c61d81a10040440c068041324b62a400043c0b184785008110805c44907a83f8814003800e692c9c3d09084000a8 else if i<27 then 0x12c90ae506e5426b08010100760d00a28012600a00110244706e890404f20096b0808ac300001ec05db000e340700e14 else 0x52802000018c1a1a0a1e8040143e4a43391e6c80b181882f58a4082f0496018d52060b70d800079d6200a45b484c1d7e else if i<30 then if i<29 then 0x200418b60f37600050100370c01c00c0c9583c5750b90c0076a0881764cd181c3d03eec90066b62158b7080231dc8a16 else 0x1b3e07a0019bd88c20978001178810e160e820801017982d0040441b94194181f84478ae000340812a0843033808619a else if i<31 then 0x10c00de0001c09f502e54402e1ee700f23f9a6c3b470870243a1e38034c04641e39696003e80112a03767f06900280 else 0x428091810437600cf8218274fbae251c0d801f0cf8638aa8bc3c2a828138b3c785180140e2c7f620ba2bc2c1bc99c838
private def w32x48 (i : Nat) : Nat := if i<40 then if i<36 then if i<34 then if i<33 then 0xee50aa5400160eea3ec2be2d0ff183c00b18e5ea208c64804064020407f9c058c70206338052e8af0f180c08c882c13c else 0x1c68ce007012600c2e03620013070522011e1b21804f3d582014007e0f7f038a0913d0c54294320031870200a42783c0 else if i<35 then 0xb04420ad710480418d600a8000448280070300615e020b864c0366da6003a4f002cb1e0002da40030c81798007f16181 else 0x156bd3000a0bdbc1b841660103d033197d307562e0b0530402ee87f41112142140124f43a069c7f440801800c01d9e3f else if i<38 then if i<37 then 0xe11dad904fa27c2a230308c5ba80431e007d0f0120284e4a898c440c014f528e86d420c415e0300e7ac017003b0e10a9 else 0x16fb901fd03007611a1301d5e0aa8093abb7fc2100603d40800d008ed4381e4183029c78ac6cd875e830e005d80c7c40 else if i<39 then 0xe05dd8a788e850cd2c702a001820c61c03e03d6484177003e13a2361072308f0e475fed26401d01c01e5d2f198a28880 else 0x39c681833005810cc0acfca01efe20400200032130810607029220003010e10807170022000031745001a047a0040178 else if i<44 then if i<42 then if i<41 then 0x6044224f56861086100ea88b433618004022f002ccdc40b453a00180b02cf3801c4ca860302f0aa9d0028e10007380 else 0x80200310f808145804139088a02ae30e002010020044b00040ecb3408187000fc0158685040c2404083b863ec359f02e else if i<43 then 0xfd8fe7280180dc100a112a082250c24509c649caa60410280e002b0d8e2dfc210411fa00858028f0203a05d030018c00 else 0x1bf6049be00527f56f410e0880802083700738780640318540013a000883fe65c1f45fb0581ac0a1a000a03a019c000f else if i<46 then if i<45 then 0x1057d013a41d714e35644b046b0090008c45c00024a11800150001200604187a30030005d2802061802da001801af188 else 0x209705331a0c9511a702447340b80195678604416da56b603ddf2005c200015408011a45d01820188001841e0e08141 else if i<47 then 0x8c0016a1a6a9b0080bf14543c84f508904f0a20c300c000c400df140208afc0e30b80a3ec04146d8b4f50804bc4f4529 else 0x215783a00a0d77f2181105c7810004823f414395e840094001d00482020118000900423a4a6c00dd041f028b003158b4
private def w48x65 (i : Nat) : Nat := if i<56 then if i<52 then if i<50 then if i<49 then 0xe200eeedd180820010fd8007892021010ffc11059082c12501e11a0c518f03044001c5438002100b80831ab00d002480 else 0xaa8000c01020a04e1c3800dc15b03ea38a810bc1e87d8e07538a14848900e20d90e500051ca4c7000078000147001080 else if i<51 then 0xc054381c8a06a8700563221d193a0111277b68052d4018fee20e80a0018113a4986077c0a0e1470421321c8403600c43 else 0x880c3ce26f86bc402eb4001cffda38c12030120008140b86004428400826a28e6019b0046020b99e3667014080084d80 else if i<54 then if i<53 then 0xcb5146d586e831f0ea01011114002e646a0f935dc86000e0001c2ef90e601ac1040206224c41a8000c08000d906000b8 else 0x430182a0f006890e8160a5408e011003d0e7c06100983ed2535a031b86c54c3c862dc030000fc264222837b123800100 else if i<55 then 0x80e030903031901f87d60286308301ca42b010706185a001b802300efd019e829020645c3c0370c4120a19c38066186 else 0xfc0143436cb8200037c16000b7eeacce3a001a72070180a01e5183e180010851231b4a0b1c4f02fe0802005020c02420 else if i<60 then if i<58 then if i<57 then 0xa01401dd8e336141efc07e05002800e660060a8741163200585d0513a001c41b0032916040e5c7e18cc5006258023 else 0xa078a8e00a251a01604a5f44006f803d9007000058547f808089e9e05250a30c25ff0c01008a92003e17c2e17d002cb0 else if i<59 then 0xa91100a43b408061e1058ca0e02612198b8482864402100f480c460601740c00040908981c0a34440e28178687e00043 else 0x1604703bfbb3b8e559a0b72a26606159b30058020140c4720792e7f0c2a6f0a0820050e8525eaab1ed2018a005661aa else if i<62 then if i<61 then 0x301c83a81e880706e82601401f088ac3d420c20ae1010241b0c00582b36395412ec00180c3a20720016017900010038 else 0x1d00850001070006c01031620b101d3452390c0b6016e82a000520d4401e0b003f042033b7fd3a0c5dc153019aa88884 else if i<63 then 0x40303080063f6003a841001029909ef0100047d007b80eb0480201ae4d1f40fb00d801843e8030744846f829471208de else if i<64 then 0xa032300202354b8e3a0804001427b01802235803e4e0312f0af5a800a403108c85a07082c00801000e32705e2e0cb5a0 else 0x1d0020f4709069b83f0a65a2e1bc274c77463852001001fa600e72618080808e220289b4c0fa30c01614eb4742010100
private def w65x81 (i : Nat) : Nat := if i<73 then if i<69 then if i<67 then if i<66 then 0xc1e1878835841525eaf06016c03c203e563e63e1283822270ac98303c3b68f0d9aa40ec27ef008b2014ba283f0a882b0 else 0x4893421724a20982000001039593dc001010068d805461192836c0ce0a2b1c0d200279680070800007081a7a3c0c0033 else if i<68 then 0x3b2dc202c6032c8022d406c0c00046e004218b8008e262c043afeac001808930281b6520110c0028fe07a0d0082020c7 else 0xe04d2020043fa9000303461e605d40140088c5b504ac6cc7c2c9c1b586cc8ad73002532803004f603004840e21a08055 else if i<71 then if i<70 then 0x16a020e950c61430280288bd63005e4e00450008901060c01681e81b5004422a1ea2601b0ac104a00020303e1cae6158 else 0x20dc106376001400b8004b804400010c5090039d1e5fd0001271c06ad0c0940a116953cd002673cc20131bcb83c00eb0 else if i<72 then 0xd8060819c1566b3920630807230e0682d8e0390604522b008a9a03b025001803019277c50184e1814080c94a0300781f else 0x38504800807000093181a03986204447130e2e434aea000906710b88086e00d38411002c1077097709610082715841e else if i<77 then if i<75 then if i<74 then 0x6d70100c0b4863c20400228059041a1c001f9954ba09541012ed47008006198a00808103b880000f60fa9a70036163c7 else 0x618a3b89c8020f3004503124a37ae38052350d32389b61182d4c00f3bba907f0e3a02837c068c020809604c80075c else if i<76 then 0x3ed433ab886c00040dc0e43007815c170fe1083160218008c38d9a18768ca882801618000400203af80c820b80b4af0 else 0x1c701a6340020284c2402833b594041cbf3901e0091a56569d291ececa3cc80dbc10716cad9b0267d80e40102b6a6e10 else if i<79 then if i<78 then 0x5e80b0d384c6a47003c0644009784086dc09042a304017600b8010018880c1f0005fa208010000a03d44382010803000 else 0xcfde2a1002951e4028364e8f000103f838e16f319b580020007203028140e03f58185c07c28585996ec5d69040480546 else if i<80 then 0x1e966006c00774b096bad0c600000042102f0030e9a0230d03817e03103bcad6809856058251141e1d43e7f34f385c20 else 0x2e1400a72ac1c41904227b8d6894108407d04eefe158204820b28c530f0002087387760dcf430b80bdc600801088444
private def w81x98 (i : Nat) : Nat := if i<89 then if i<85 then if i<83 then if i<82 then 0x178ec6a500126020944ac163f48c7a154d38a1862040e07851014801a811c811b9098ce80c6445114604944018ce0018 else 0x16200602df70a1bc0014182060dda0dc102008400e962b1a6430880341c8c39c052d40c82d9f17ce0e0203fce0640800 else if i<84 then 0x8c7d18004a184180225a03410756386030021290001dccadb87e05e1c17d957c80cc01a694503e61cb17007c80050030 else 0x8a3b10a19000625180230c3320011840240061a56d00000680c15a37d280026100e99642dc1d8201bd83d08e08b00b60 else if i<87 then if i<86 then 0xb8a1002ebd6f9d1844a80b02c000017780560c4801e00000304908000a8a84c00780768da8ec20b6403622738c08000 else 0x216d877805801f03f1a120003c0308260c682f800e634706190ed82816d09502619a10098ca03d01804b1bb6a4814c3 else if i<88 then 0xc546707bb182a30870027000a2402b1908204081c2010c400045de002c287aa08e834c2603ac281b8f48004125020b32 else 0xe00790800c18a33012a000294060d017000e000128007e0601061b5304c140063e1a76044806a9c008010b8a121c0a40 else if i<93 then if i<91 then if i<90 then 0x830c009814262f181b9070074800c51be4e8572532c00dda8001a00c0df8e18a00a28400020400000572618a40004bc1 else 0x501fc000030cf413033038e03a30e40f9ab3517310446002a0001981017843801c30aa5c042858059180008b44002a else if i<92 then 0xe00f4f0fd4c104404711de041a74a01c08f8c43a26a281b305d0604281c21861403a80c48505435ee08d21012aa0c342 else 0x1a3c050146c75c2c303c01260040180030180028fb1687c284c03816b24608001e018c8fb4a409d022473705803a441e else if i<95 then if i<94 then 0x1020298db000f01005703604158e03030a18046ca8c0016a6c7216100a12c00ac18301681a071cc30901183e02b120cf else 0xa3d0309d01de1ba1f061a5470100871562000873187696093a792807d2051c001d0840008028030307ba085606c07018 else if i<96 then 0x70b56436784125021a2b5d9043a951c0c9a3840960c3022f36b451521c415e1c09fd02c1970180230a811a37040ab88 else if i<97 then 0x40402a01f7006070eed1708063e0ff0e81448a8c801401500107c05880c02af0098000e58d3ee00c0e07030a3a039 else 0x3c30217205003c30486400cce6c318315fcaeb6bc201c50f0cd691657b400000b80fa000900603412fc902b1c606d5
private def w98x114 (i : Nat) : Nat := if i<106 then if i<102 then if i<100 then if i<99 then 0x4800449770851e09074bb1c303a0804a86c002ec804abce8a1014f600b6b002213c390825536c0818403a1d00e230084 else 0x8502ac005414100071a80e88701d6e857b80800f8c4112ac034001e80350c2e28002058046cbf10bd8b63b800e00a05 else if i<101 then 0xa18f60cf498d685de024b2a42d002002d0259470e84052049a897594100200000e0d422000018801804494a018004730 else 0x642ac0630bc8180a03020001890096f60bc57680006c00c63420047a815062ce15880587e08e30aaa81e4005034c0 else if i<104 then if i<103 then 0x65f1f88014000481c3c28147ac70c6d40a1b551d00104fc3880734c34f42140a803c6808a92b980f0860a660349a0006 else 0xe05c0c60003f0b8000040e060220375a0004e28207a00b50600605000bde4051b0400e280c4682488035c0b00d8070c1 else if i<105 then 0x22a02d609028005a40dda0f01c30f01c4800401d50500f8607c0ab5e003a004500c1b4f1903c7d6300c0120025da0760 else 0x3c078700835842da0101a1a5c503498203be330008204271850f77904347fc714c09c31a28060ee8c0015a622a064b2 else if i<110 then if i<108 then if i<107 then 0x404bc001fb53d42b84d3366f08fa5f6316006c2c150a0e2013f040e8062ecd1000c20d19825985e206f38104073dc15a else 0x818400000804080000020053cc24f88430d80a344314002041400044041c120a007801c0420c04a35033021c281c01ed else if i<109 then 0x30614210003741702f080cc01c0a00306d85ec003c1e8005080082008a06010402015073b288001a31beac6160e2c548 else 0x1e67d87ac53e02e7783d870e3c000d326202e524017873471e43ca1520002f3b441b2be0c0011a14c41a1f2520a18187 else if i<112 then if i<111 then 0x9da1431e82000d003b021a000e3b7101f0001b86364c4082010b507c018000016a144f400041f07080321082070055c3 else 0x802a0d9e8730008d40745000a3838045507080418480516b0023f718000243fa0013e00502b1f00009a0a400984006b7 else if i<113 then 0x990f2d000207604428bb00c7c07086cd8900004c90034185102cec1d9a090261280106061acda4c0d780052045082e72 else 0x91701b1288f21676a410c447180004060017dab0a0600201005484190a180804354ed0f0040abf03ec2d406c13107a01
private def w114x131 (i : Nat) : Nat := if i<122 then if i<118 then if i<116 then if i<115 then 0x5821c1080fb8045f58200185170c06a00c360881a0c380c5e00c07018183140144dc0c00e88941014e301011d1021a60 else 0x818028ad5b10c03006b01032eba8c402d400644204203a000985c01320361820469681e1650001100035f59dac01e82d else if i<117 then 0x21e78080e1c040178056bfd000305a351e5140e28004c36604121ab800014c180c006040a08001b883c3c0800dc8003 else 0xec341a0121125455815a06ed03001000017000d187743cc078f1b00a88ea0078404cbfa03408008bf54210282b1c0daa else if i<120 then if i<119 then 0xf434145b451445b7148e0701c6470202c0c03c2fb1c8c41c418803c350540639602008028b18c4590424fb6f085a48 else 0x1400fd478c36dc0ff60ccb081440260c6005353801dc009686615a0211debc4c8400616b0ee83f0c081e2856c69c4f22 else if i<121 then 0x4329902cb453038800540083880407020170081c3003b0d38251d600652500461048021700b14aec80000ec030841825 else 0x2862662a1010b80c01f82c32005304009060c5cf4804c010351c803b0200834c098e2de038f200e0985b80387770cc0 else if i<126 then if i<124 then if i<123 then 0xcc7e40a40a03002006282f13e58945000c040283431e24030831c88a4bfd3580402c00831e81680071b80c5000158186 else 0x227e010c3b8be02190605001e001e0f9841bc0d040052184a130788388ffc2709d0b8e001aa200003c041cdf3d119111 else if i<125 then 0xcc51cb820868000e14a000406405c5a968105837a09d0a68037090c38d020088041a196280416c17a024002da802e else 0x1603931da48e269007a2041000400e348e00bca4700284c60072001c11f37050e960017062f3ad5e6620110202bc4020 else if i<128 then if i<127 then 0xa1840b11cf20e05006e2a493f900405e7e80107000c37103010e00017f9f406200106158030430e963d211d0290d7064 else 0xc33a0719bf5c00405961e803032a000053c01300a98201f8ac800409d0c00008001a820048009502b2b06ba05653120c else if i<129 then 0x9828101ed0ebf80430a63018807d03c1dd6e63d000580b8093d01e60e0d1e47203ca0000040e0701a31100462a0ed1d5 else if i<130 then 0x6b06009411c3070284702190470bd00034c8c83e31b40034a80607d80c081c002ac597445071020e40871df808108e77 else 0x40710601d5a84d0023003f58ac40709981e8c284d202800004417603501f02da00c000230070c51c0aa6412199698a01
private def w131x147 (i : Nat) : Nat := if i<139 then if i<135 then if i<133 then if i<132 then 0x6200c0c008001b818301457357201cf06a00003147140403020c036c203f0d86581630008a4a1eea0e1071ba3a0b0bda else 0x508005800007772281a7a27d0a001a2c100004000e0004f018640b770206ac140020890341c000781858f3829699475 else if i<134 then 0x32c2800407dc2ff90b40ed06381781c01a8018040601006d1ab8f0f0183008511026c030d0ac3800123b400031c41a8 else 0x182c281d562909fc80000d074001aa087e2050177a025040220a0404512beece90082140a101504df046144b47160a0f else if i<137 then if i<136 then 0x7151191683a8cc0a760a806df9c000a05d638808cc89a2380ec4109e1f08d409d1b40305f8d213ddf118758d072d6c05 else 0x180040000000c28f05030c2d4879c500038038016738791a8000ea418398188368a048000c04c8033144830d13004b40 else if i<138 then 0x89301dc470214861800231462001c0a28886005020960803f000876e018200e518011480504010c009098d8002d8b000 else 0xbc0a06482d18f461a86cfa030364046877c0043430192000b401c0a0320006a6823a3038005fa8480008579a841f8df6 else if i<143 then if i<141 then if i<140 then 0xc00239e3c845a20987034a29c100e45c174b5f594000d787008307d050320051dc8e6117f0483002080801f158017018 else 0x2d02e00b83dc88cc08933c81c1000f50e0061312e098a21a1010892b080e14ec5608406179168e32107f08023f17f35 else if i<142 then 0x8c00037083a0a0d02082d9d8db2a0e6068eb6421a05e00700008860800105400a0637022029400a831e87b9e00a00426 else 0x13b0151180ea32a81085ba101b9085c1911f9003a802c0030030406288037808181f075a00004015a0d5e148c0a00607 else if i<145 then if i<144 then 0x8200257881c8b06c3803853208fa18b30888a38a87f402011729a6302c2c3c5210bc3000100c0621b4000e09431b5020 else 0x9234a8250d0c90580ed8e303800053f3137658a2eb865c00b8381400407207005600c195dbe2d0cbcc0180400050c28 else if i<146 then 0x380c8f41202f04618f38a0441064307820800f2050f3164635d7ae350009c51422631f05fb0a7000d10a2ec001a0313 else 0xc2511ba000051061c20a8fa84000601924224d2976fb840b493e2b0320bc0d00201986335409874a0c201b9596c06153
private def w147x164 (i : Nat) : Nat := if i<155 then if i<151 then if i<149 then if i<148 then 0xc001540c10d6a3a00204000ee48140c001a8d573e86400c2c10580500140106500000c037547554331de602010186180 else 0x6a0e304240f030617000b13e0841240c5e101469c704d43b177f3fe0860403808705407cba5c07018812004140984e28 else if i<150 then 0x4026c082a8281c9a2afa788083a040c30000144820000c30944c200001c0199220050032d20083083286118c40639013 else 0x1082fb6180121810030e04c0c18604db34326940511f018078a850080010d80f60143280e00bdcbc21c0b65012a400ec else if i<153 then if i<152 then 0x180e800900c09c8012ff4b281b8c3cb806071680e86f2ec50061a50e0190c8726abda811014a00cf50004c1e2850106b else 0x437b50cbe3a0172461a7018a0b0e710a1402185b693d0b61f00283e4a1500013a004430a01c200138c002809069c416 else if i<154 then 0x1e08d8c0000b105ce8356c8310600770019e1f41e04e5f46830a07a3a0210050c00f0aaa128381d108067c74d00d2a86 else 0xd84638dc01301c0c801c0d85a32e197930040108485432040100930c00200ab012bb505af80608900090a3901e48819e else if i<159 then if i<157 then if i<156 then 0xb52439006ad11801725107e840010501c007c860820b0de5622a9b178b431b7105b30e204219b06af598e040281026d0 else 0x6d8014e27a251c6185027010e23c190c623001002001c0c08c7c00363088170758ff560bb85030a0618a00878204053b else if i<158 then 0x41db68c03a107e8107000020c8420014010018c603a3f006980123040005e2c003014a2663f600684a1607b140400741 else 0x1800206188c518caf02e0ee8620418d120d853339250300400011d645e250021000000031242b81607069301101408ab else if i<161 then if i<160 then 0x60806a51713701270516f40000078216c847c8620010121642825f9a6e2a5800359be20090620500068011406643b000 else 0xa45e0721264db80043b886c0e06488a35d85940f85184a286862c0a173ac600ac8400c067e718806f00604808a9e041b else if i<162 then 0xb586070c359379214d4186001c4c60008c08c28e0b200ac4f9f6b800057e028e10000001036a0610702b0300f3005042 else if i<163 then 0x18000373f130a054f2015db481ea3a0061329d218900b0929c0003406a20e818030012d8085a1f156dc218962cc8442d else 0x603c00610e0fc80a80c3f8811b731281a20016af04465004d418164471884390c01bf000c02630fc0a28127b58a0002f
private def w164x180 (i : Nat) : Nat := if i<172 then if i<168 then if i<166 then if i<165 then 0xfab28406804500b45018800d7b400228140129a5416010094613755f46f15b6f0102052084034f3b104c000299880b0 else 0xb9843e9c8980fe1a5143862815ec86007035e218009ccfe8ae3080e035c0ad8004dc302d03810300d131a00010e80410 else if i<167 then 0x45f0a400055d81422a4c0c28006410830605b20102234203e02800a049c0d00640bdea01400569e20581fc218563b807 else 0x55ed9034c028039c13c001341240c202400e44690a042118310600a306800701c01410281a4017f41c4843d230037124 else if i<170 then if i<169 then 0x300f26080e46c0e202006c22c4180c5885b755a05cc841e80205841f15cf6f82a200f84131958224a8811ce010107a0 else 0xe500010c4da4f22061878b00a0ebda065005587840b960180986b8cc3980a23a0481e5071c0e2b0a41a8d480206f04b3 else if i<171 then 0x618bc0210800280205c549570260424124074ca00493898131ed0a033a20a168f162060b16760da01144200c38905000 else 0x1d002c8100104040e641363ce300c10501c20c41076c7d38e630430fd0f3e380254380029cdb001b0405182c000d3180 else if i<176 then if i<174 then if i<173 then 0xc68fe5f0100aec0800e03028580c34400f44b20204a19004040482a18d6063f132b10813ad80ce9424c0802020c00083 else 0x500010dc0033900b07637b430005070025a642ce0c004a400258204a85e2948142e3f228dbd5708462003c00a13e5d00 else if i<175 then 0x952438004c317cc07514711414d1d0fba8f01bb822224dc422c04000a1c71a8f12000e44420c536a92080c5950430220 else 0xcb947c30a1b01dd002401400d60451ed7120187fa8287c0a0501040041fc00031140807000820f2e10015e81d2c0032 else if i<178 then if i<177 then 0x816d051771e642ef82f1b80041062d6970022d014ad061021e800602b08181e0c08000c0cc5e2e6002adab06c21dc1c1 else 0xe986d02900c442642717e85a003e405568009c8080b604c0806740a02d02428002408d034015a823813415817f6e6000 else if i<179 then 0xac0203ff00618001f0f90c00786109f0c00802980182e011fe0461aa61021163a52e240d942228008c172802c3f5001 else 0x8228f1148c8d11e800005b79440183151f83a31c3d407adb130a23fe6bc01030000486c00b303a140018c12028084d00
private def w180x197 (i : Nat) : Nat := if i<188 then if i<184 then if i<182 then if i<181 then 0xfb018d0000015724da2fc100a82e0c00dc062003713cbd01c461b1c06c0d505a040ab0518f5183ea70bf18650ae4400 else 0x1c402802562d601980180017025e288e0b00a3049003081a200802eb80140363eb020c04006a30a20fde080887786d00 else if i<183 then 0x81ca160541c0ac6810070a00a2e5988208361050a000040700df180fb0046d3682020146151de4a201860a30126ad020 else 0x620a068959ec100036240a000304511df8100104c69c0cc4a058e2e5017e1a6600b30da24f20e809c470c2d540940010 else if i<186 then if i<185 then 0x6030108220820028f0ef81bdb981af600002ea00038600c0a6d330183721cb809718503854f04049c03d60b43ff80ac0 else 0xa70e80fcf117c010f14384ff608ac0e209c082c200000a051c5034b909e09870003ac00002d8cfd6d240ad00f0000098 else if i<187 then 0x17a0003004080015c648c0001240ad01e37004545d01155b8e00407020380202e1043840bc802f26005d857001b4600 else 0x3f680003314861616c0be000fe8c87a02185909280b35804104728fed60015fa15ca8c001c007356801f828088004226 else if i<192 then if i<190 then if i<189 then 0x1800a07dc7ed8000180002000d4301d5c681840282815cc30d408002260450120b0905c1640c3880181c01435e25aa else 0x205c0117b140140500018d0855d6312108cf544000bbdcc4741e34640d74a77a00ac52070000a8c08818e073a6000e06 else if i<191 then 0x206e90e25000790031514078a10f10a11b804020c503202842bf8414ef00a04186101d334b0b01014ef8dc00099e34c6 else 0x424c290ea00702eb6404d025cd00bc0982e0f713b0e3d0c12212001c511f21b000d76b4b414c00638c00000028000440 else if i<194 then if i<193 then 0x60690004507c0890d602e023d13ba8770c2032c9944004185f800c443430200020fa4db0b01020030c00180c31980600 else 0xc0a00034ab24f6d80dc413a340a306281ba200e06e09a97238143a08000a0011080201897b22411501cac23f0c78c0b else if i<195 then 0xc00a0318d070080000e22368018030c0444cd86141780b806d0344006004a05034c68807c40231800816929600c23007 else if i<196 then 0x60807301d001b80150081028162013c00502337c3813401a6060004c0b150f31b802e000b452040602d40459800f5fc0 else 0x3658209a062906835c0324075239ba001400004006409c301c1002b0601031c006400b82189c01f52060c0758944910
private def w197x213 (i : Nat) : Nat := if i<205 then if i<201 then if i<199 then if i<198 then 0xa0bcb4c45040e12941a8064b203a2fc001601405019430c0044a2a125710201240c3460000087f19f5c48e4103364348 else 0x849c207421009c0a040c114000700100042801bfc0d8900605f0f372d70010004000301092a1f9000118e400a69b7110 else if i<200 then 0x5020244001580ac028ce80042050f00801910c0f03a4bc85113c068121f4b40080f8004180b1900ef0030c0343c385c8 else 0xda6b380060c2040821040600040848182018391116a014150450c4f18017400027c80f74d90ae8aac0201b01cb10a700 else if i<203 then if i<202 then 0x1cba00e0002cac11b321e6c019115676507618786142a08fee819904100518410b0c124c6060a8080110c05be503db47 else 0xc2c6b46230010b750270008441e0019c4c38000b40410400c20ac2c0542b7701800295807400205f0e78e201c7148e47 else if i<204 then 0x75e20000a580e030f3005417138170801ad0e208000061f102b1ada000db002448408d1aebae3402d738c06f06000400 else 0x4bdcbc01800fe7e000300063b945080180e00186030c20a200120008c0348150808a3803008717b05c56e0b812d1cf else if i<209 then if i<207 then if i<206 then 0xd171431d0b9d55b798a830380285981430115e814547f020e1d00e60218061880408062a593082a001403c3000001740 else 0x2f8014fd30710038000151b700308ddc804313080101d1f403f00016e0002701d0c066381af0ca62a23480017a440107 else if i<208 then 0x42ac12181020507105c8b01e23802c040b98a0018014e4000ea0035f0bc12bdbc2000022000183546614c03705a15087 else 0x2000a804001ec11000093a029450808040b3a3d8351a0833c1b1c0b701966c9c82c40e18a030440a51c1c2845061803a else if i<211 then if i<210 then 0x4340c0037678fa2d8004101f5c500879002906b811bc080b0f0f0ba83ba2290c608d3c2e080c0403c60021b0006b5a06 else 0x18020010891f1c2fa8800c290506011c0e0b1055c5b871d063a033610000244547640b43018d3445c1e80c0037530e10 else if i<212 then 0x852041e0008c42a06018645817015400b9360cc0023e40149067b4c2a20ac16ea3a0018b840810c481cf21a021b88c0 else 0x280960280228400380005c70801e0186085806e00602a12004e9b12ea0603e4001f00076009af28e0d3250926120
private def w213x230 (i : Nat) : Nat := if i<221 then if i<217 then if i<215 then if i<214 then 0xd10a18c180184040be03c0f1120c369b027632f0a02480888810021fd036a0e1bc982400980183082003080ae84d8007 else 0x1f3102600ae2028b56430c26300083098cbf49f6062002c6e800a80000001c31431c1541081228e7162d6289101b8 else if i<216 then 0x548a03f82b6178bbe882812e0374f01e00000381008088b71c0e03038cc00004281350940052321577f088582a142830 else 0xc2900d1c041b60641502a4e9034204e1b930920018e0094318d029050064000c4240d5a61c01e2a000030a70001e0a08 else if i<219 then if i<218 then 0xc4a6250be00330d390418c4f030e201c6a86087030bc6c1f0f01c0632e5018c73a0101db1c6700000a131034800c0221 else 0x4c58181cb144600047a07ec2a00044086808000ea0c1cfc40200100034d8000e0380f6c30400385f3a804230251b0005 else if i<220 then 0xb81c00003080040009432001001d8fc3000045000a0618831a036370000a92e890006050a006300e385082b332e0140 else 0x8f8a05100a1f4200f8a741c60056208201441c06076980404226220c8a305c4c832298285b89fb00fa0401017819f9c6 else if i<225 then if i<223 then if i<222 then 0xa00840e04ba3802e374c00141c0c847c5028e00428a220002b016808000ad6a01d418128807bc91a0e182800e260a0bb else 0x600f8c5a4aa5a0406c0d8080540831f00658130a86c96b0242f0f06001d00401401a87c1000401e01e9a5a5a2d085d06 else if i<224 then 0x2e140d0280001f28a20603d6e1f88c082e2205dc049943011e0870401d6426a87c4065140e70594141b480066001d0 else 0xbc5087c93a34080f41d0011dbd2014b6ee4e22c3c0cfc11408019a037fc61c0696d02004033e01fe71181433c41b0000 else if i<227 then if i<226 then 0xc07980a0401609e05cca7715545a18102300a00909c00033a454800c33521ee60003fb0500860e1c0460a00068cc0af0 else 0x138081c00f83001c032746004810288c0810a40d2d7a40f95806d90b0c3d4f8173165003e0e891f05e04118237612305 else if i<228 then 0x31038d00407630002fe011aa206d080f6849b0d011fbe09234e9a0047770080d0c08176b305ab8400670646186c3c3c else if i<229 then 0xdba0039c6416a36a308c7846fc0037b1e138097585148004693c06800140370c180000f8100043498ce61850c06c6181 else 0x128ac4000ed2180030e83ec1030e0c8020061580204fa1850010020041708041eb903b4400b10c0f8033d40387027400
private def w230x246 (i : Nat) : Nat := if i<238 then if i<234 then if i<232 then if i<231 then 0xd6f25085f08004064550010803703d0a8583407144f48020401768106950b82020140430ac6e224c71c27b8282180201 else 0x9c5c6b18c0200002a414500207ebc2d7b030b00a582006851a8d4d025f921e083f0002a7e2f402180a0003e006318c18 else if i<233 then 0xce0c106b660e30127d5852c25c002ea1c090a17001000b24a283dc828c2802807098508724fe0096e085a04028018941 else 0xa8b02ed880144803e89b9718a334047589e89c00a8000ef50ee745002400a0c78613b1284400014871cd010624406f50 else if i<236 then if i<235 then 0x9286020d8ff01c002e14020460e0283f014c82b880002000105010038c1003000a0475b8a1e168607d55581962596684 else 0x22e0003863451981463e6400c3ae33000a800345420710eb0b1000038540041a010c00921c15b0f50199702d31000e69 else if i<237 then 0x1d863de00af0c539b880dc050a30280803a122c5803502aa140a8d6c1e04438b498bd141001007a70a700eb600a97e24 else 0x1b6e886efb2900d058ca700f00301acc0c00a00681103004300019f023800261c0e07828241c848c0c002206d60c3ef9 else if i<242 then if i<240 then if i<239 then 0x2edc24646f0182400888381000a0208088401280486c1004df01bd1406fbe020850ad00303802b2167c0400e63f26f6a else 0x2288070100026220a07428c01002000508c50000520b0cc0cda0c182234d1086055183d4400a471c8f937c0c389a4385 else if i<241 then 0x30888781e380051c500022cc109771e2005f0768583d088e838b3fb0043b701931d60b8005d4688001814280ada8081 else 0x35b8adb224020700018003c401026fc39628c180c1a00140c11e00180c00740e8e8001c2578000840f80928600d00400 else if i<244 then if i<243 then 0x8f80220262180016a06225900022f0a26580040c42432a004c8228159b40004998e8002c8301a4038b91028180902901 else 0x1c0000120f80c03604a38a041181ee1c5a0675800662e007078018c001c200610003f8182000380e0198170216003034 else if i<245 then 0x18535d26400600e034047a2b8439000073c228a10488118c30c323c000a8a5c46398a7b5686c49c71d0ec882e8c0002 else 0x153f86e280200840a3402180e215460d0c00e037c8c06a00d41c1000100063e340a804c130960100014cee013ec20035
private def w246x263 (i : Nat) : Nat := if i<254 then if i<250 then if i<248 then if i<247 then 0x10c0005f8da60800509ad1012015800a0066137b70b9d8a02b235e25805150d45628806c405400440980000d8b1522a else 0xc180808070800c01e0c046244197808e8ad0a0bff00240c0000620be8b00849000973456e0bc33c93f601604c2e18182 else if i<249 then 0x940a06964084020081c064fe980a2a42d000e3620063b06863b022330b8440803000516e628000180905ae3078161103 else 0x413c22000480981a38000000b80800200009e01ec6047380b41427000083047b40681010a08744000c053e0f568024f8 else if i<252 then if i<251 then 0x100000036340000c0000302e036000018000439a245a00d4ca6200d84e004821400080806200241201409c0000040 else 0xb050356c21600981d8003005027038003168dc00f5adc910000c381454429c00c3188a8808122800e3d009dd4d6d50c0 else if i<253 then 0x124d801f00420c8bb60880c50241308011050681a2a80088da0580030c00402220c02200018006410800c05000910d40 else 0xbe21d4800404038c3e001008191c2402103a1e8e80b9822c406a5c1fc163000018006890006406f024c4001e06c28004 else if i<258 then if i<256 then if i<255 then 0x418006a1a0309940408cdb7340b01f90300004c200e86700e860ec000a03007c1058300002d13e10635017acd701c404 else 0x430f02de1668320040bab0fa4031846808a8e04c0600001f8009540a5093a202aae00bc40351201650108c8428bc0008 else if i<257 then 0x4080034646180008f8f38e29a004d81a83980fb100bc4148638a1010506f7bf82de340860005c00f9b00600433816507 else 0x21054080060300388115b0057401d3c235a0d478c606d22b215c3540a341230d98a8b1b010cb711046002100187b6dae else if i<260 then if i<259 then 0x1e1c0d401281430829f7c34fc2420e18080807816870db831d1a8a00038a0068061840c000e00c40952166f90025db1 else 0xc05000800178139a2302300796c1080f8001b0081d500010705ecdbc7a0053a028d44106003122a00d83160200410340 else if i<261 then 0x480703e31c0302004003b0c8602e604c08a30180281f448680b4cbee8820018d9b40008c8b503b0e3808801200444002 else if i<262 then 0x608132bc66024895c60a0100038b380180101280010c6430102001ff71c00b00198c11000386070027700121554001f8 else 0x306f0009b10440c7523
private def w0x263 (i : Nat) : Nat := if i<131 then if i<65 then if i<32 then if i<16 then w0x16 i else w16x32 i else if i<48 then w32x48 i else w48x65 i else if i<98 then if i<81 then w65x81 i else w81x98 i else if i<114 then w98x114 i else w114x131 i else if i<197 then if i<164 then if i<147 then w131x147 i else w147x164 i else if i<180 then w164x180 i else w180x197 i else if i<230 then if i<213 then w197x213 i else w213x230 i else if i<246 then w230x246 i else w246x263 i
private def word (i : Nat) : Nat := w0x263 i
private def cell (i : Nat) : Nat := (word (i/128) >>> (3*(i%128)))%8
def keep (p : Nat) : Bool :=
  (cell (0+((p*778336783)%1000000007)%11187) ^^^ cell (11187+((p*22341340)%1000000009)%11187) ^^^ cell (22374+((p*146625205)%998244353)%11187)) == p%7+1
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
def table : Tree := (.branch 465567743 892338175 892338175 (.branch 12581357 24114268 24114268 (.branch 1048573 2009765 1786458 (.branch 288767 553471 553471 (.branch 131071 251220 251220 (.branch 56767 108804 96121 (.branch 18047 33885 33885 (.branch 8191 10765 10765 .nil .nil) (.branch 24571 47095 47095 .nil .nil)) (.branch 113647 217824 217824 (.branch 83471 159987 159987 .nil .nil) .nil)) (.branch 262111 344488 340036 (.branch 196583 369095 369095 (.branch 144383 209185 206877 .nil .nil) .nil) (.branch 288751 553440 553440 (.branch 288383 457435 452612 .nil .nil) .nil))) (.branch 786271 1507020 1486376 (.branch 524287 689063 660745 (.branch 445183 853268 853268 (.branch 393143 753525 753525 .nil .nil) (.branch 524221 1004757 976136 .nil .nil)) (.branch 770047 1475924 1311932 (.branch 577531 759040 748350 .nil .nil) .nil)) (.branch 909151 1742540 1742540 (.branch 908287 1740884 1547452 (.branch 786431 1507327 1442226 .nil .nil) .nil) (.branch 1048447 1377959 1321330 (.branch 909247 1742724 1549088 .nil .nil) .nil)))) (.branch 4619441 8853929 8853929 (.branch 3079627 5902619 5902619 (.branch 1816063 3480788 3480788 (.branch 1155071 1832182 1781314 (.branch 1153531 2210935 2113788 .nil .nil) (.branch 1572607 3014164 2667669 .nil .nil)) (.branch 2096893 4019045 3572485 (.branch 1816543 3481708 3094851 .nil .nil) .nil)) (.branch 3633151 6963540 6868149 (.branch 3145721 6029299 5693240 (.branch 3145327 6028544 6028544 .nil .nil) .nil) (.branch 4194271 7420634 7254955 (.branch 3636991 6970900 6970900 .nil .nil) .nil))) (.branch 7273087 13940084 13940084 (.branch 6152191 10337928 10316338 (.branch 4620283 8855543 7781529 (.branch 4620281 8855539 8855539 .nil .nil) .nil) (.branch 6291437 12058588 12058588 (.branch 6290681 12057139 12057139 .nil .nil) .nil)) (.branch 10682911 20475580 19309697 (.branch 9239071 17708220 17708220 (.branch 9228287 17687551 17687551 .nil .nil) .nil) (.branch 10684391 20478417 20478417 (.branch 10684031 16947084 16947084 .nil .nil) .nil))))) (.branch 116391713 223084117 194691593 (.branch 56983477 109218331 109218331 (.branch 29092351 55760340 53529926 (.branch 21344767 40910804 36255332 (.branch 18480127 35420244 35420244 (.branch 16777183 32156268 28583349 .nil .nil) (.branch 19396213 37176075 32827283 .nil .nil)) (.branch 29064703 55707348 55707348 (.branch 25161727 48226644 48226644 .nil .nil) .nil)) (.branch 33554167 64312154 55454791 (.branch 33548287 64300884 64300884 (.branch 29094431 55764327 55715962 .nil .nil) .nil) (.branch 49217527 64685892 64685892 (.branch 36962047 70843924 70843924 .nil .nil) .nil))) (.branch 98554111 129528260 129528260 (.branch 77585077 148704731 148704731 (.branch 73924511 141688647 141688647 (.branch 67108351 118730160 118730160 .nil .nil) .nil) (.branch 98435053 188667185 188667185 (.branch 85361663 163609855 163609855 .nil .nil) .nil)) (.branch 100663097 192937603 192937603 (.branch 100650623 188976680 188976680 (.branch 100646911 192906580 190264024 .nil .nil) .nil) (.branch 116391047 223082841 223082841 (.branch 113967103 218436948 194166176 .nil .nil) .nil)))) (.branch 295644287 566651551 503690267 (.branch 197096191 377767700 377767700 (.branch 155170303 297409748 297409748 (.branch 147848087 274268915 274268915 (.branch 147847807 283374964 251888857 .nil .nil) (.branch 147848191 283375700 279493841 .nil .nil)) (.branch 196870111 377334380 356302627 (.branch 170723327 320541757 320541757 .nil .nil) .nil)) (.branch 232479151 445585040 427761638 (.branch 201326143 385875108 385875108 (.branch 201325001 319343105 319343105 .nil .nil) .nil) (.branch 295305161 566001559 565310914 (.branch 232783871 446169087 446169087 .nil .nil) .nil))) (.branch 402651967 771749604 681791061 (.branch 341901311 655310847 654269619 (.branch 310377607 594890414 594890414 (.branch 310339423 594817228 594817228 .nil .nil) .nil) (.branch 402650111 771746047 771746047 (.branch 402603647 771656991 685917325 .nil .nil) .nil)) (.branch 465534463 892274388 892274388 (.branch 465042943 891332308 891332308 (.branch 455262133 872585755 872585755 .nil .nil) .nil) (.branch 465566707 892336189 892336189 (.branch 465564191 725964501 725260241 .nil .nil) .nil)))))) (.branch 8588877823 16462015828 16462015828 (.branch 2147205121 4115476482 4115476482 (.branch 931135487 1784676351 1574366068 (.branch 805300003 1543491673 1543491673 (.branch 620677663 1098122019 1053825597 (.branch 590610431 936830339 936830339 (.branch 536866807 1028994714 1028994714 .nil .nil) (.branch 591291907 1133309489 1133309489 .nil .nil)) (.branch 805203967 1543307604 1543307604 (.branch 682840063 1208101650 1208101650 .nil .nil) .nil)) (.branch 805304831 1543500927 1543500927 (.branch 805300211 1543492072 1543492072 (.branch 805300007 1543491681 1368297357 .nil .nil) .nil) (.branch 931021823 1346562637 1346562637 (.branch 930955231 1564344863 1561077767 .nil .nil) .nil))) (.branch 1610283007 3086375764 3086375764 (.branch 1574961151 3018675540 3016384449 (.branch 1182728191 2266895700 2266895700 (.branch 1073733343 2057988908 2057988908 .nil .nil) .nil) (.branch 1577046271 2015114679 2011912850 (.branch 1576865791 3010566076 3010566076 .nil .nil) .nil)) (.branch 1610600063 3086983455 3086983455 (.branch 1610416127 2554453167 2484642025 (.branch 1610407423 3086614228 3086614228 .nil .nil) .nil) (.branch 1862268607 3569348164 3569348164 (.branch 1862267423 3569345895 3153287170 .nil .nil) .nil)))) (.branch 3724530703 7138683848 7138683848 (.branch 3154110403 6045378273 5347365981 (.branch 2362441727 4528013311 4016636037 (.branch 2147483647 4116010324 4116010324 (.branch 2147477503 4115998548 4115998548 .nil .nil) (.branch 2362441271 4528012437 4528012437 .nil .nil)) (.branch 3153731551 5579678898 5579678898 (.branch 3153539071 5579338357 5579338357 .nil .nil) .nil)) (.branch 3221219327 5109520312 5109520312 (.branch 3221200127 6173966911 6173966911 (.branch 3220827647 5882206323 5870875711 .nil .nil) .nil) (.branch 3720347647 7130666324 7130666324 (.branch 3646942591 6989973300 6869822090 .nil .nil) .nil))) (.branch 6441664507 12346523639 10927221468 (.branch 4966041727 9518246644 9518246644 (.branch 4731168703 9068073348 9068073348 (.branch 4730212351 9066240340 9066240340 .nil .nil) .nil) (.branch 6441271103 12345769615 12176649483 (.branch 6299826583 12074667618 11828245830 .nil .nil) .nil)) (.branch 7440687103 14261316948 14261316948 (.branch 6442432511 10219030880 10219030880 (.branch 6442431487 8467195668 8467195668 .nil .nil) .nil) (.branch 7449083903 14277410815 14277410815 (.branch 7448428543 14276154708 14080590945 .nil .nil) .nil))))) (.branch 100797496831 193195202260 193195202260 (.branch 25769730047 36650282733 36650282733 (.branch 14881390591 28522665300 28522665300 (.branch 12882796543 24692026708 21948468185 (.branch 12614156287 24177132884 23170089890 (.branch 12599687167 24149400404 24149400404 .nil .nil) (.branch 12879921631 24686516460 24672238544 .nil .nil)) (.branch 14568387991 27922743650 27352891739 (.branch 12883310591 24693011967 24693011967 .nil .nil) .nil)) (.branch 19861779967 26104053671 26104053671 (.branch 14898167743 26358296776 26358296776 (.branch 14897119231 28552811860 28552811860 .nil .nil) .nil) (.branch 25229852671 33159234939 33159234939 (.branch 19864184671 38073020620 38073020620 .nil .nil) .nil))) (.branch 51539200463 98783467555 98783467555 (.branch 29796335551 57109643140 57109643140 (.branch 29790568447 39153318530 39153318530 (.branch 25769752831 49199839387 48715423160 .nil .nil) .nil) (.branch 50465480671 89285081187 89285081187 (.branch 39723540991 76136786900 76063194219 .nil .nil) .nil)) (.branch 59592671231 114219286527 109650515065 (.branch 59592595423 114219141228 112624139509 (.branch 51539607551 98784247807 98784247807 .nil .nil) .nil) (.branch 79456738687 152292082484 135370739985 (.branch 68718952447 131711325524 131711325524 .nil .nil) .nil)))) (.branch 238370684927 456877146111 456877146111 (.branch 201595027327 386390469044 386390469044 (.branch 119017570303 228117009748 202770675331 (.branch 103058112511 182333583674 182333583674 (.branch 100931600383 176870614005 176706996415 .nil .nil) (.branch 103078428671 197566988287 197566988287 .nil .nil)) (.branch 137437872127 263422588244 227142830581 (.branch 137422045183 240815774416 240815774416 .nil .nil) .nil)) (.branch 206156857343 387070017869 387070017869 (.branch 206156853887 395133969951 395133969951 (.branch 206116487167 395056600404 395056600404 .nil .nil) .nil) (.branch 206158430111 395136991047 395136991047 (.branch 206157807103 395135796948 395135796948 .nil .nil) .nil))) (.branch 2199006445567 4214762354004 4214762354004 (.branch 824633720831 1580547964927 1580547964927 (.branch 635655159511 1218339055730 1169605493501 (.branch 274842779647 526781994324 505710714551 .nil .nil) .nil) (.branch 1614905606143 3095235745108 3093445556707 (.branch 1099503239167 2107381208404 2107381208404 .nil .nil) .nil)) (.branch 26388279066623 50577534877695 44957808780173 (.branch 8796067856383 16859130058068 16859130058068 (.branch 3298534881791 6322191856767 6322191856767 .nil .nil) .nil) (.branch 2305843009213693951 4419532434326246740 4358990894129996784 (.branch 70359751589887 134856190547284 134856190547284 .nil .nil) .nil)))))))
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

private def B0 : Cache := (row 9017 42 [2,4,10,16] (row 4699 49 [1,3,15] (row 3061 47 [1,33] (row 1739 48 [4,8,16,36] (row 887 44 [2,6,10,12,22,24,34] (leaf 751 42 [3,13,21,31,39]) (row 1461 36 [2,5,6,30] .nil (row 1531 35 [1,5,7,11,21,25] (leaf 1523 32 [2,14,24]) .nil))) (leaf 2627 40 [6,10,22,28,30])) (row 3337 43 [1,5,9] .nil (row 3407 27 [2,6,20,26] .nil (leaf 3547 32 [9,25])))) (row 6143 34 [2,8,12,14] (row 5969 44 [28,36] (row 5843 38 [2,4,6,10,12,34,38] (leaf 5217 28 [1,4,16,25]) .nil) (leaf 6121 54 [1,7,11,19,33,35,37])) (row 8191 46 [1,5,7,37,41] (row 6673 40 [] .nil (row 7103 39 [2,4,34] .nil (leaf 7881 21 [1,11,21]))) .nil))) (row 16381 51 [11,43,47] (row 14207 44 [2,6,8,20,30] (row 12241 44 [1,3,5,7,13,17,19,37] (row 9397 45 [1,9] .nil (leaf 10011 22 [1,7,17])) (row 14097 20 [5,10,12,13,17] (leaf 13627 33 [1,13,17,25]) (leaf 14171 36 [6,26]))) (row 15583 50 [7,31] .nil (leaf 15761 30 []))) (row 24481 43 [9,13,15] (row 18793 37 [3] (row 18019 45 [1,35] (row 17907 22 [13] .nil (leaf 18001 27 [5,21])) (leaf 18047 42 [4,10,16,22,26,28,40])) (row 22889 50 [] (leaf 20021 35 [26]) (leaf 23371 50 [5,19,41,49]))) (row 27823 43 [23,43] (row 24571 40 [5,23,35] .nil (row 27193 29 [7,11,15] (row 24573 26 [3,16,24] .nil (leaf 27051 23 [1,2,10,13,18])) (row 27253 36 [] .nil (leaf 27787 32 [])))) (row 34577 40 [] (leaf 28411 43 [1,5,21,37]) .nil)))))
private def B1 : Cache := (row 487 56 [5,29] (row 47 59 [4,14] (row 1 59 [1,2,3,5,7,13,17,19,31] .nil (row 37 60 [1] (leaf 3 46 [1,2,3,4,6,7,11,18,34,38,43]) .nil)) (row 127 59 [25] (row 71 58 [2,14] .nil (leaf 111 33 [2,3,6,7,21,22,23,26,29,31])) (row 381 32 [1,2,7,9,11,17,21,27] (row 141 40 [1,2,7,10,11,13,38] .nil (leaf 213 32 [4,10,19,30])) (leaf 383 42 [2,8,12,16,38])))) B0)
private def B2 : Cache := (row 131071 50 [5,9,19,23,45,49] (row 75181 43 [5,7,19,31] (row 48767 44 [6,26,40] (row 37591 42 [1,7,13,23,29,41] (row 36067 43 [9,13,21,33,37] .nil (leaf 36723 22 [2,10,20])) (row 46751 44 [2,14,22,26] (row 46749 24 [1,8,9,13,21] (leaf 41689 37 [9,21,33]) .nil) (leaf 48641 34 []))) (row 61849 39 [] (row 54101 28 [] (row 53321 29 [22] (row 49143 32 [3,23,24] (leaf 48991 27 [9,21]) .nil) (leaf 54057 24 [4,5,16,21])) (row 56767 35 [5,9] .nil (row 56821 32 [7,9,19,25,27] .nil (leaf 56827 28 [17])))) (row 72073 46 [7,19,35] (row 71957 30 [6,8,24,30] (leaf 68667 31 [2,17]) .nil) .nil))) (row 97927 51 [9,21,33,45] (row 93503 41 [24,26] (row 93497 33 [2,6,22] (row 93487 27 [] (leaf 83471 30 [26]) .nil) .nil) (leaf 95377 33 [1])) (row 106783 39 [3,15,27] (row 98047 40 [] .nil (leaf 103731 22 [2,3,5,7,9,15,17,18])) (row 113257 35 [5,9] (row 108203 34 [6,12] (row 108111 15 [3,7,9] .nil (leaf 108201 14 [1,13])) (row 112757 33 [8,20,22,32] (leaf 112649 23 []) .nil)) (row 123469 33 [1,7,13,17] (leaf 113647 32 []) .nil))))) (row 220853 34 [2,6,10,24,30] (row 168127 44 [1,13] (row 144271 39 [19,35,37] (leaf 143867 42 [8,12,30]) (row 146891 27 [2,6,14] (leaf 144383 39 [2,8,10,22,38]) (leaf 150343 34 [3]))) (row 195071 36 [6,22] (row 187003 38 [7,23] (row 186521 32 [22] (leaf 185547 18 []) .nil) (leaf 190753 33 [23])) (row 217331 34 [] (row 196583 32 [4,12,24] .nil (row 216219 26 [1,7,11,13,19] (leaf 216191 29 [6]) (leaf 216401 24 []))) (leaf 218111 38 [6,18])))) (row 262111 47 [1,21,31] (row 226477 39 [1,9,13,17,21,25] (row 225527 28 [10] .nil (leaf 225543 12 [])) (row 246937 33 [1,5,9] (row 246901 33 [29] (leaf 227291 27 []) .nil) .nil)) (row 288767 33 [12,22,28] (row 287687 28 [] (row 274667 28 [2,14] (leaf 274621 29 [3,9]) (leaf 287633 31 [2,8,20,30])) (row 288721 26 [5] (leaf 288383 27 [2,20,24,26]) (leaf 288751 26 []))) (row 303067 35 [9] (row 293781 27 [2] .nil (leaf 294141 16 [5,11,13])) (row 320349 18 [4] (leaf 320303 25 [2,8,12,20]) .nil))))))
private def B3 : Cache := (row 576571 37 [13] (row 524221 42 [19,27] (row 391711 39 [1,11,17,27,37] (row 384977 41 [8,12,16,24] (row 340103 32 [22] (row 336253 38 [31] (leaf 333841 33 [5,17]) (leaf 339721 23 [5,21])) (row 373987 39 [5,9] (row 373951 36 [] (leaf 365737 31 []) .nil) .nil)) (leaf 388747 33 [])) (row 434591 30 [26] (row 423799 36 [3,5,15,21] (row 393213 24 [10,18,19] (leaf 393143 30 [28]) (leaf 414923 25 [8])) (row 432437 32 [2,10,30] (leaf 431969 21 [8]) (leaf 432813 18 [2,6,8,16]))) (row 452917 38 [1] (row 445183 36 [] (row 441659 33 [8] (leaf 436153 27 [11]) .nil) (row 451103 30 [10,12] (leaf 450469 25 [1,5,9,11]) .nil)) (row 452953 29 [] .nil (row 493873 30 [7] .nil (leaf 504313 28 [11])))))) (row 524287 45 [1,5,29] .nil (leaf 575327 38 [8,20]))) (row 777367 33 [1,9] (row 769907 45 [2,8,12,14,16,20,34,38] (row 606097 38 [13,25] (row 581561 39 [] (leaf 577531 43 [1,29,41]) (leaf 587563 29 [])) (row 732401 36 [2,14,18] (row 667729 31 [1,9,15,17] (leaf 667187 32 [4,6,20]) (leaf 667739 31 [28])) (row 742061 31 [2,6,22] (leaf 740777 30 [6,12,16]) (leaf 747871 28 [15])))) (leaf 770047 48 [17,21])) (row 829847 30 [18,20,24,26,30] (row 783487 39 [33] (row 783421 43 [3,19,25] (row 780287 35 [8,18,32] (leaf 780161 24 [2,6]) .nil) .nil) (row 786431 35 [] (row 786271 39 [11,17,25] .nil (leaf 786333 23 [7,15,22])) .nil)) (row 902081 27 [2,22] (row 854263 40 [23] (row 847471 31 [1,13,19,25,27] (leaf 846893 39 [20,36]) .nil) (row 869111 35 [6] (row 864911 28 [10] (leaf 864887 23 [6]) .nil) (row 883411 31 [5,11] (leaf 883271 31 [26]) .nil))) (row 909247 38 [9,29] (row 905833 30 [3] (leaf 905797 28 [5]) (row 909127 34 [21] (row 908287 32 [9,13] (leaf 906943 31 []) .nil) (leaf 909151 36 [19,25,33]))) (row 1040257 37 [17] (row 1008697 25 [5,9] (leaf 1006141 24 [9,21]) .nil) .nil))))))
private def B4 : Cache := (row 333629 32 [28] B2 B3)
private def B5 : Cache := (row 36037 38 [1,5] B1 B4)
private def B6 : Cache := (row 3109087 28 [] (row 2096893 43 [] (row 1994623 37 [7,11] (row 1979041 37 [23,31] (row 1816543 31 [23] (leaf 1804379 24 []) (leaf 1975433 31 [8,22])) .nil) (row 2080387 36 [5,13] (row 2017181 27 [22] (leaf 2001737 23 [12]) .nil) .nil)) (row 2405791 36 [1,9,13,25,33] (row 2288413 29 [] (row 2197297 33 [] .nil (leaf 2197333 26 [7])) (row 2292049 32 [3,15] (leaf 2291969 29 [8,28]) (row 2310141 23 [1,5,22] .nil (leaf 2350263 20 [4,6])))) (row 2906903 29 [12,16] (row 2668961 30 [22] (row 2558627 30 [4,8] (row 2542667 28 [4] .nil (leaf 2542747 23 [21])) (row 2562789 17 [12,16] .nil (leaf 2668049 27 []))) (leaf 2690047 36 [1])) (row 2980927 27 [9] (leaf 2929603 36 [15]) (leaf 3079627 31 []))))) (row 4194271 37 [3,15] (row 3459389 22 [4,12,16] (row 3249751 24 [11] (row 3145341 15 [1,7] (row 3121087 24 [] (row 3109213 28 [] .nil (leaf 3120517 25 [1])) (leaf 3145327 28 [9])) (row 3145721 38 [6,30] (leaf 3145719 22 [1,11,13]) .nil)) (row 3387431 40 [] (row 3319321 37 [11,13,21,23,37] .nil (leaf 3319391 28 [])) (row 3459019 22 [5,9] (leaf 3390391 27 [5,15]) (leaf 3459161 28 [18])))) (row 3624223 34 [7] (row 3533507 37 [12,14,24] (row 3462457 31 [25] (leaf 3459611 24 [14]) (leaf 3489789 24 [3,9,16,19])) (row 3533521 31 [15,17] .nil (row 3623299 30 [13,17,19] (leaf 3608197 31 [13]) .nil))) (row 3950971 27 [] (row 3633151 31 [29] (leaf 3627739 31 [1,9,19,23]) (leaf 3636991 36 [19])) (row 3989017 33 [17,33] .nil (leaf 4003511 21 [2]))))) (row 4602569 37 [4,16] (row 4394641 26 [1,3,21] (row 4391279 28 [8,12] .nil (leaf 4394359 27 [15])) (row 4425571 30 [] .nil (row 4576699 28 [5] (leaf 4576339 21 [1,3,5,7,17]) .nil))) (row 4811581 41 [1,5,23,25] (row 4620283 27 [] (row 4608209 30 [8,12] .nil (leaf 4620281 42 [])) (row 4700541 11 [3,10,11] (row 4700491 25 [7,11,17] (leaf 4663821 13 [10,11]) .nil) (leaf 4811263 29 []))) (leaf 4811647 30 [])))))
private def B7 : Cache := (row 1804289 30 [] (row 1163263 51 [7] (row 1048573 47 [11,23] .nil (row 1153183 42 [23] (row 1106393 37 [2,14] (row 1098667 28 [1] (leaf 1098437 30 []) .nil) (row 1150607 26 [12,22,24] (leaf 1150531 30 [5,29]) .nil)) (row 1155071 32 [2] (row 1155061 40 [7,37] (leaf 1154837 34 [12,18,28]) .nil) (leaf 1163051 42 [])))) (row 1566847 37 [] (row 1335317 37 [] (row 1279349 31 [20] (row 1202743 39 [3,27,35,39] (row 1175123 31 [2,14] .nil (leaf 1175133 18 [8,10,14])) .nil) (row 1334479 30 [3,5,9,13,27] (row 1281337 30 [] (leaf 1280891 30 []) .nil) .nil)) (row 1554607 36 [1] (row 1490707 26 [5] (leaf 1335457 30 [21]) .nil) (leaf 1554733 34 [7]))) (row 1708543 41 [] (row 1625119 31 [15,21,31] (row 1572607 23 [13] (leaf 1568767 34 [5,17]) (row 1572861 25 [1,9,11,19,25] (leaf 1572663 20 [20]) .nil)) (row 1695149 35 [] (row 1693739 32 [4,16,24] (leaf 1659341 44 [6]) (leaf 1694941 24 [13,23])) .nil)) (row 1731251 30 [2] (row 1729787 32 [6,10,26,30] (row 1729747 32 [] (leaf 1729713 13 [2,6,7,11]) .nil) (leaf 1729823 32 [6,26,30])) (row 1766777 32 [4,22,26] (row 1744541 28 [10] (leaf 1738151 25 [22]) .nil) .nil))))) B6)
private def B8 : Cache := (row 6638713 26 [3,23] (row 6152191 30 [3,5,11,17,23,27] (row 5937377 25 [2,8,14,16] (row 5337851 30 [26] (row 5117183 26 [8,14,22] (leaf 5085541 20 [1,11,17]) (row 5323079 30 [16,20] (leaf 5125583 28 [14]) .nil)) (row 5338027 28 [] .nil (row 5380093 35 [19] .nil (leaf 5937123 16 [])))) (row 5983807 45 [33] (row 5961367 30 [1,21,25] .nil (row 5968289 28 [4,8,16,24] .nil (leaf 5983231 28 []))) (leaf 5983869 16 [11,13,16]))) (row 6267367 33 [5] (leaf 6160337 38 [8]) (row 6291437 30 [6,10,18] (row 6290679 17 [1,9,11] (leaf 6273923 22 [4,12,22]) (leaf 6290681 23 [])) (leaf 6638287 27 [])))) (row 8789141 33 [] (row 7209409 26 [] (row 6952817 28 [20] (row 6780737 34 [2,4,6,10,14,22,24,28,30] .nil (row 6919111 27 [] (leaf 6903877 18 [1,5]) (row 6924991 30 [11,17,29] .nil (leaf 6925003 26 [])))) (row 7057861 25 [19] (leaf 6961337 29 [6]) (leaf 7066121 21 [18]))) (row 7977547 42 [] (row 7255477 32 [5,13,29] (row 7217627 28 [6,8] .nil (leaf 7246663 28 [])) (row 7901969 22 [12] (leaf 7273087 30 []) .nil)) (leaf 8788889 31 [8]))) (row 9233407 35 [29] (row 9168337 27 [5,25] (row 9153271 38 [5] (row 8789281 30 [5] .nil (leaf 9152191 20 [3,5,7,13])) .nil) (leaf 9225343 41 [7,35])) (row 9306041 35 [2] .nil (leaf 9401023 32 [7,15])))))
private def B9 : Cache := (row 13549801 32 [11,25] (row 11967583 34 [15] (row 10251193 33 [19,31] (row 9623167 38 [13] (leaf 9623161 40 [3,7,13,39]) (row 9750227 25 [] (leaf 9698107 25 [1,5]) (row 10214557 26 [5,17,21] (leaf 10162433 24 [4,10]) .nil))) (row 11874881 28 [6] (row 10674353 28 [2] (row 10251217 32 [9] .nil (row 10644419 20 [] (leaf 10599769 23 [19,21]) .nil)) (row 11702833 21 [] (row 10675831 23 [1,3,5,21] .nil (leaf 10683787 18 [])) (row 11874119 22 [16,20] (leaf 11872849 20 []) .nil))) (row 11922247 34 [] .nil (row 11966077 26 [17] (leaf 11922733 34 [23,27]) .nil)))) (row 12451969 33 [3,13,17,23] (row 12319217 36 [8] (leaf 11967743 28 [6,14,18]) (leaf 12436729 33 [15,23])) (row 12535807 34 [9] (row 12534271 34 [13,17,25] (leaf 12484543 25 []) .nil) (row 13277213 26 [] (leaf 12582813 16 [7,8]) .nil)))) (row 16646017 33 [1,9] (row 14134591 36 [7] (row 13561441 30 [1,13] .nil (row 13836187 23 [5] (row 13813661 21 [] (leaf 13561567 22 []) (leaf 13836157 22 [1,5])) (row 13837519 34 [3,5,15,21] .nil (leaf 13959103 28 [27])))) (row 14493307 27 [] (row 14244149 30 [4,8,28] .nil (leaf 14383639 17 [])) (row 15680563 23 [] (row 14546291 23 [14,18] (leaf 14529947 29 [4]) .nil) (row 15803891 17 [] .nil (leaf 15804031 22 [1]))))) (row 16777183 37 [] .nil (row 18271109 28 [] (row 17577389 22 [20] (leaf 17575697 25 [6,18,20,22]) .nil) (leaf 18336391 26 [7])))))
private def B10 : Cache := (row 9621943 41 [] B8 B9)
private def B11 : Cache := (row 25072651 34 [1,3,21] (row 20426053 19 [] (row 18609881 29 [6] (row 18466303 29 [3] (leaf 18410417 32 [8]) (leaf 18480127 34 [])) (row 19398619 31 [13] (row 19396177 32 [5] .nil (leaf 19396213 28 [])) (leaf 20425777 22 []))) (row 24638387 34 [32] (row 21352129 31 [1,17] (row 21287099 29 [8] (leaf 20502457 23 []) (row 21351661 30 [9,15] (leaf 21288791 23 []) .nil)) (row 23936383 33 [7] (row 23749529 24 [4] (leaf 21517757 23 [4,10,16]) (leaf 23935487 28 [4])) .nil)) (leaf 24641489 34 []))) (row 28989019 31 [11,23] (row 27918311 34 [] (row 27333367 30 [29] (row 27098837 27 [] (row 25100287 29 [1] .nil (row 26347187 19 [8,10] .nil (leaf 26553077 22 [14]))) (row 27099823 32 [15] .nil (leaf 27122881 27 [21,25]))) (row 27811481 29 [] (row 27700097 29 [8,10] (leaf 27676031 28 [6,10]) .nil) .nil)) (row 28491739 33 [1,7,11,15,25,31] (row 28486559 26 [] (row 28268431 32 [9,21] .nil (leaf 28269151 24 [5,19])) .nil) (row 28870619 26 [] (leaf 28762579 26 [7]) (leaf 28986577 28 [5])))) (row 33288097 31 [] (row 29097947 28 [6] (row 29064703 30 [23] .nil (leaf 29092027 23 [9])) (row 31608061 26 [3,9] (row 31607731 21 [11,19] .nil (leaf 31607993 21 [20])) (leaf 32157107 23 []))) (row 33548287 33 [] (leaf 33292033 34 [23]) .nil))))
private def B12 : Cache := (row 43040731 35 [1,9,33] (row 37224377 28 [16,26] (row 36954737 34 [14] (row 36820787 28 [6] (row 36613147 30 [] (row 35157127 25 [25] .nil (leaf 36536249 20 [])) (row 36673409 22 [] (leaf 36671377 17 [5,17]) (row 36673489 19 [5,7,15,19] .nil (leaf 36816991 31 [1,5,7,11,13,23])))) (row 36823889 26 [8] .nil (leaf 36829951 27 [5,15,17]))) (row 37219691 31 [6,30] (row 36962257 28 [] (leaf 36962047 31 []) .nil) (leaf 37224163 33 [3,15]))) (row 38797201 37 [3,7] (row 38489509 25 [15] (row 37604327 31 [2,24,26] (row 37604207 28 [6,14] (leaf 37604201 30 [18]) .nil) (leaf 37604351 29 [10])) (leaf 38792539 28 [1,9,15])) (row 42704131 31 [] (row 40848217 26 [17] .nil (row 41004701 26 [] (leaf 40936541 21 []) (leaf 42689489 24 []))) (row 42734609 33 [4,28] (row 42728969 29 [8] (leaf 42704257 24 [1,13]) (leaf 42730097 20 [6])) .nil)))) (row 49282931 37 [18] (row 47699563 26 [] (row 47690449 38 [31] (row 47491777 24 [5,17] (leaf 47409469 25 [19]) (leaf 47496349 26 [7,17,23])) .nil) (row 49217527 31 [1] (row 48892079 32 [8] (leaf 47865281 26 []) .nil) (leaf 49277009 28 []))) (row 50138623 42 [] (row 49747297 28 [13] .nil (row 49938431 27 [] (leaf 49929161 22 []) .nil)) (row 50142241 27 [15,25] .nil (leaf 50200193 21 [2,8])))))
private def B13 : Cache := (row 33554167 41 [5] B11 B12)
private def B14 : Cache := (row 18336641 23 [22] B10 B13)
private def B15 : Cache := (row 4849627 35 [17,33] B7 B14)
private def B16 : Cache := (row 66576067 30 [5] (row 54673361 33 [14] (row 54673337 33 [14,16] (row 52003321 29 [1,21] (row 50331549 18 [1,16] (leaf 50200573 27 []) (leaf 52000471 28 [3,27])) (row 54199601 24 [14] (leaf 53109703 35 [11,31]) (leaf 54663397 26 [5]))) .nil) (row 57973339 27 [] (row 55825241 23 [14] (row 55622891 22 [] (row 55230781 25 [3,15] (row 55193057 22 [4,8] (leaf 54919499 20 [4]) .nil) (row 55352057 25 [4,8,14,22] (leaf 55346089 23 [5]) .nil)) (leaf 55627577 27 [2,12,14,22])) (row 56983477 29 [21] (row 56528921 22 [10] (leaf 55836601 22 []) (leaf 56538241 20 [5,9])) (row 57520459 23 [9,11,15,21] .nil (row 57525121 19 [] (leaf 57525031 22 []) (leaf 57741311 28 [6]))))) (row 63831577 33 [5] (row 62720513 24 [10,22] (row 60129403 24 [3] (leaf 58180673 26 [12,14,16]) .nil) (leaf 63216091 28 [11])) (row 64556537 28 [8,22,26] (row 64056287 25 [20] .nil (leaf 64549721 29 [18,22])) (leaf 66572383 30 []))))) (row 73224517 26 [13] (row 67108351 35 [3,15] (leaf 66584449 30 [23]) (row 71538631 27 [] (row 70259977 24 [] .nil (leaf 70314521 28 [26])) (row 73072451 25 [6] (leaf 73066529 28 []) (leaf 73217041 25 [19])))) (row 74439737 34 [2,10] (row 73641809 30 [28] (row 73641103 33 [23] (row 73633297 21 [21] (leaf 73346437 31 [17]) (leaf 73633981 24 [1,7,19,23])) .nil) (row 73801051 32 [13,31] .nil (row 73858247 29 [] .nil (leaf 73912529 17 [])))) (leaf 74448683 36 [4,8,34]))))
private def B17 : Cache := (row 100278271 32 [9,19,25] (row 97795969 31 [1,7,15] (row 86966071 31 [9,11] (row 81875993 22 [6] (row 76985287 33 [] (leaf 76974319 28 [3]) (row 81298109 24 [12] (leaf 77585041 24 [9]) (row 81299989 26 [1,13] .nil (leaf 81301681 26 [1,9,13,21])))) (row 82009331 26 [] (row 81993427 21 [9] (leaf 81877849 18 [3,9,17]) .nil) (row 85166203 20 [19] (leaf 84802853 24 []) (leaf 86081461 30 [9,11,21,23])))) (row 93747281 32 [] (leaf 93014927 27 [8]) (row 95383543 25 [11] (row 94078679 23 [] .nil (leaf 94999577 26 [])) (row 97778189 26 [] (leaf 95735921 23 []) .nil)))) (row 99502849 32 [5,13,15,25] (row 98553971 30 [14,22] (leaf 98435053 30 []) (row 99494467 24 [] (leaf 98554111 27 [1,5,9]) .nil)) (row 100266031 29 [] (row 99876737 28 [] (row 99615751 25 [3,21,23] .nil (leaf 99856417 18 [])) .nil) (leaf 100268101 33 [7])))) (row 127648057 26 [] (row 113072177 28 [] (row 108491401 24 [] (row 100663097 28 [8,12] (row 100650623 35 [4,6,18,28] .nil (leaf 100662501 11 [1,3])) (row 106220057 26 [2,12] (leaf 104006641 39 [3,15,27,33]) (leaf 107555411 21 []))) (row 110401087 32 [5] (row 110377097 25 [22] (row 108492511 24 [17] .nil (leaf 109843697 21 [])) (leaf 110386043 27 [2,6,8])) (row 111246137 25 [6,10,22] .nil (leaf 111673343 25 [2])))) (row 115474369 29 [3,11,21] (row 115066051 26 [] (row 113967103 29 [15,19] (leaf 113946199 21 [3,5,9,13,17,21]) (leaf 115036219 17 [9,11,15])) (leaf 115462177 19 [])) (row 127640353 31 [19] (row 116391677 23 [2] (leaf 116369537 31 [18]) (leaf 125441167 22 [9,21])) .nil))) (row 133168771 34 [11] (row 133152769 31 [5,11,23,25] (row 128104519 17 [5,9] .nil (leaf 128974553 23 [])) .nil) .nil)))
private def B18 : Cache := (row 75211831 29 [1] B16 B17)
private def B19 : Cache := (row 191481343 30 [23] (row 148897663 37 [31] (row 147734401 39 [5,13,21] (row 141618233 27 [] (row 140629529 20 [4] (leaf 140621737 17 []) .nil) (row 147593629 23 [5] (row 146454241 23 [13] (leaf 146433451 28 []) (row 146694017 24 [2,16,20] (leaf 146691089 17 [8]) .nil)) (row 147730423 30 [] (leaf 147707477 26 [14]) .nil))) (row 148879403 27 [8,10,22] (row 147847807 26 [] (row 147822977 22 [2,10] .nil (leaf 147830369 23 [20])) (row 147848887 24 [] (leaf 147848191 24 []) .nil)) .nil)) (row 163755211 17 [11,17] (row 155170303 30 [7] (row 153970591 32 [3,31] (row 150415869 17 [4,9] (leaf 149240621 24 [22]) (leaf 150423661 27 [1,11,27])) (leaf 153976831 31 [19])) (row 156008087 17 [] (leaf 155188027 25 []) (row 162580567 22 [] (leaf 162477323 23 []) (row 162729799 23 [13] (leaf 162601717 19 [1,5,9]) .nil)))) (row 190751503 29 [] (row 170811161 23 [14] (leaf 169585259 25 [8]) (row 189319789 19 [13] (leaf 187483799 22 [20]) .nil)) (row 190763257 26 [17] .nil (leaf 191460641 20 []))))) (row 226153471 31 [1,15,23] (row 201325001 27 [2] (row 198989569 28 [7,9] (row 197096191 30 [9,15] (row 195591937 28 [1] .nil (leaf 196870111 27 [9,15])) (row 197130737 26 [] (leaf 197108221 26 [21]) .nil)) (row 200555743 32 [3] (row 200548351 29 [19,27] (leaf 199005823 31 []) .nil) (leaf 200801921 22 [14,18]))) (row 220570579 23 [1,11,13,17,19] (row 216984961 26 [3,9] (row 208001813 23 [4,6,8,12] (row 206390113 23 [15] (leaf 201325053 11 [2]) .nil) (row 216804121 27 [] (leaf 208001837 20 [2,4,8]) .nil)) (row 219677869 24 [1,5] (leaf 218653517 24 [18]) (row 219687161 18 [2] .nil (leaf 219687521 26 [6,18])))) (row 221400859 37 [1] (row 221387681 29 [6] (leaf 220913327 20 [4,8,12,14]) .nil) (row 221601791 37 [26] (leaf 221403263 29 [6]) (row 226129361 22 [2,10] (leaf 222510307 22 [5]) (leaf 226147409 23 [20])))))) (row 255295627 31 [1] (row 232783871 29 [6,26] (row 227932469 26 [4,16] (row 227898193 29 [27] (leaf 227631067 23 [1]) (leaf 227906383 29 [11])) (row 231892579 24 [] (row 230700961 22 [5,11] (leaf 230129041 31 [1,9,19]) .nil) (leaf 232175263 26 [11,23]))) (row 253317121 27 [11,13] (row 252864371 23 [6] (leaf 250879991 17 [2,10]) .nil) (leaf 255265123 29 [7]))) (row 255327769 36 [5,23,27] (leaf 255311743 31 [7]) (leaf 256181987 20 [8,20])))))
private def B20 : Cache := (row 375012889 35 [17] (row 297793241 28 [2] (row 286143181 20 [7] (row 281238929 23 [20] (leaf 266305411 27 [1,17,19]) (row 281257597 20 [] (leaf 281256991 24 []) (leaf 283220207 22 [6,8,12]))) (row 295179067 21 [] (row 294566249 24 [16] (leaf 292904671 25 [21]) (row 295169239 25 [7,11,13] (leaf 294928001 21 []) .nil)) (row 297758947 30 [5] (leaf 295460863 31 [31]) .nil))) (row 341599673 23 [4,10] (row 307945471 25 [7,17] (row 297793303 26 [3] .nil (leaf 300847321 25 [7])) (row 325188893 22 [4] (leaf 310377607 30 []) (leaf 326862763 20 [11,15]))) (row 341901311 28 [10] (row 341636059 24 [13] (row 341635969 22 [9,15] (leaf 341626937 22 [14]) .nil) .nil) (row 372059581 29 [19] (row 344284111 26 [3] .nil (leaf 360758399 20 [])) (leaf 374944709 36 [12]))))) (row 402603647 24 [12,18,20] (row 382991897 26 [8,16] (row 382889893 17 [] (row 381526027 27 [1,17] .nil (leaf 382840351 34 [27,33])) (row 382967807 27 [2,6,14,22] (leaf 382937441 26 []) .nil)) (row 399450497 24 [4,18] (row 391183873 27 [] (leaf 391112629 22 [7,13,15,19]) (leaf 398011903 29 [])) (row 401208331 30 [5,11,17,29] (leaf 399456529 20 [7,13,17]) (leaf 401603459 21 [16])))) (row 433591121 28 [2] (row 416026081 26 [3] (row 416003767 27 [] (leaf 402651967 27 [9,21]) .nil) (row 430203737 22 [2,18] .nil (leaf 433565809 22 []))) (row 442803289 22 [3,11,15,17,21] (row 442728613 22 [] (row 433970129 22 [12] .nil (leaf 437383927 25 [1])) (row 442800571 24 [1,9,13] (leaf 442756537 27 [1,9,13]) .nil)) (row 444983057 27 [2,10] (row 442815487 34 [1] (leaf 442806491 20 []) .nil) (leaf 452288567 29 [2,10,14,24]))))))
private def B21 : Cache := (row 455768563 26 [3] B20 (row 536866807 39 [17] (row 510655051 27 [5,9,15] (row 465567743 27 [6,8,20] (row 463824859 29 [1,5] (row 461897857 23 [] (leaf 460199923 17 []) (leaf 463768027 19 [])) (leaf 465534463 27 [])) (row 510591253 29 [15] (leaf 506605159 26 [23]) (leaf 510593689 21 []))) (row 532672417 25 [] (row 532610821 24 [5,13,17] (leaf 512165629 22 [5,9,15,19]) .nil) .nil)) (row 590938111 28 [1,5,7] (row 572278991 26 [] (row 566509081 26 [5,13,17] (row 562047643 21 [15] (row 558119407 19 [1,13] .nil (leaf 562047517 22 [1,13])) (row 562514707 25 [1] (leaf 562476401 17 []) .nil)) .nil) (row 586744063 24 [11] (row 585242543 22 [] (row 584526263 28 [6,12] (leaf 572284901 23 [6,14]) .nil) (leaf 585735841 20 [1])) (row 589182929 23 [12] (leaf 589110737 19 []) (leaf 590349943 24 [19])))) (row 620755771 30 [5,7,17,27] (row 615902629 24 [3] (row 591395171 23 [2] (leaf 591291907 28 [9,21]) (leaf 615778171 24 [23])) (leaf 620677663 26 [3])) (row 683638933 17 [] (row 683244857 23 [2] (row 683244431 23 [] (leaf 654999353 18 [4]) .nil) (leaf 683271811 28 [7])) (row 759943489 37 [] (leaf 757093609 19 [3,5]) .nil))))))
private def B22 : Cache := (row 258226361 23 [2] B19 B21)
private def B23 : Cache := (row 140511911 26 [2,22] B18 B22)
private def B24 : Cache := (row 1604452351 34 [17,31] (row 1564540559 19 [] (row 1366041041 22 [] (row 1241286619 24 [1] (row 1231764991 31 [13,27] .nil (leaf 1231805221 21 [1])) (row 1312160617 18 [9,13] (row 1241504179 25 [] .nil (leaf 1301904559 23 [9])) (leaf 1362483893 20 [8]))) (row 1527866401 20 [5] (row 1377301949 18 [4] (row 1367603509 21 [13,19] .nil (leaf 1377128567 17 [])) (row 1519883041 17 [13] (leaf 1505252123 17 [2,8,14]) .nil)) (row 1531774249 18 [] (leaf 1531741573 22 []) (leaf 1531871227 23 [1])))) (row 1577046271 26 [1,5,7] (row 1576865791 26 [5] (leaf 1576769489 25 []) (leaf 1577045849 22 [20])) (row 1592047489 26 [9,21] (leaf 1591852417 23 []) (leaf 1604445943 28 [19])))) (row 1823468447 22 [10,12] (row 1699483193 21 [12] (row 1604842507 28 [] (leaf 1604640481 26 [21]) (row 1610283007 28 [] (row 1606107907 22 [5,9,13] .nil (leaf 1606405793 19 [8])) (leaf 1663999489 18 []))) (row 1749545719 22 [1,5,13,17] (row 1749325477 22 [5] (row 1720824727 21 [] (leaf 1720817909 21 [20]) .nil) .nil) (row 1809006923 18 [] (row 1786771967 33 [22] (leaf 1757416379 22 [20]) .nil) (leaf 1823249333 23 [])))) (row 2042610463 25 [11] (row 2042479393 23 [23] (row 2022913469 17 [] (row 1855129051 22 [9,19] .nil (leaf 2007058601 23 [10])) .nil) (leaf 2042609977 24 [1])) (row 2130702241 27 [21] (leaf 2130434143 27 [27]) (row 2147074051 31 [1,25] .nil (leaf 2147205121 24 [7]))))))
private def B25 : Cache := (row 1231764727 30 [] (row 1021186891 25 [3] (row 802224127 27 [] (row 788527601 30 [2] (row 781328257 22 [] (row 765935551 25 [5,17] (leaf 765883073 21 [6,14,18]) (leaf 765968383 29 [23])) (row 782362799 23 [8,20] .nil (leaf 787478323 20 [3]))) (row 799014911 22 [10,22] (row 795955609 24 [] .nil (leaf 796926007 22 [17])) (leaf 802120057 27 []))) (row 867916241 23 [22] (row 805304831 27 [6,18] (row 802321771 19 [9] (leaf 802285591 37 [9,13,19]) (row 805300211 23 [] (leaf 805203967 29 [17]) .nil)) (row 832060441 32 [9,19] (leaf 832053127 26 [9,21]) .nil)) (row 890042297 20 [2] (row 874664407 17 [1] (leaf 874659553 17 []) (row 878539261 23 [3] .nil (leaf 886202257 24 []))) (row 930084251 24 [] (leaf 911735093 24 [10,12,18]) (row 1013148469 24 [17] (leaf 931135487 23 [12]) .nil))))) (row 1171620217 22 [5,13,21] (row 1073733343 32 [15] (leaf 1073602561 23 [1,21]) (row 1125010001 20 [2,10,14] (leaf 1116188903 21 [20]) (leaf 1125029413 27 [27]))) (row 1191178927 26 [] (row 1181876221 25 [11] (row 1180843903 29 [11] .nil (leaf 1181867207 17 [6])) (row 1191032383 23 [] (leaf 1182728191 30 []) (leaf 1191172963 24 []))) (row 1191179993 23 [10] .nil (row 1231764607 31 [] (leaf 1231659589 17 [7,17]) .nil))))) B24)
private def B26 : Cache := (row 5239830499 22 [] (row 4261412863 30 [] (row 3709843147 22 [9] (row 3559842233 21 [4,14,16] (row 3499088101 22 [] (leaf 3499065343 24 []) (leaf 3534956057 20 [8])) (row 3618450853 23 [7,15] (leaf 3560748043 27 [3,15]) (leaf 3691217281 19 [7,13]))) (row 4084987903 27 [11] (row 4014052033 17 [] (leaf 3709919737 24 [17]) (leaf 4084475713 17 [])) (row 4260632449 20 [] (row 4087405337 25 [20] (leaf 4085219953 21 [3]) .nil) (leaf 4261379209 26 [1,11])))) (row 4713457687 35 [1,5] (row 4496669209 23 [3,11] (row 4294434817 27 [] (leaf 4294148101 24 [5,13]) .nil) (row 4686482329 21 [5,17] (leaf 4686479407 29 [1]) (row 4712503457 24 [2] .nil (leaf 4713078737 27 [14,26])))) (row 4727500831 35 [3,9,11,23] (row 4722978109 17 [9] (leaf 4722693061 17 [1,3]) (row 4723269631 24 [1,3,13] .nil (leaf 4727337757 26 [9]))) (row 4965146623 25 [19] (row 4764692921 20 [] .nil (leaf 4927244527 28 [])) (row 4992342679 20 [9] (leaf 4966041727 32 []) (leaf 5229850123 17 [11])))))) (row 6417797167 24 [] (row 6104189977 22 [] (row 5509213531 27 [13] (row 5466172837 28 [17] (leaf 5408104397 20 [10,14]) (leaf 5508537911 18 [])) (row 5999096591 23 [6] (leaf 5565834049 17 [15]) (leaf 5999458679 18 []))) (row 6307454977 21 [1,21] (row 6105541003 26 [3] .nil (leaf 6258932237 22 [2])) (row 6417542017 19 [1,9] (row 6367605121 22 [5,11] .nil (leaf 6417001411 17 [])) .nil))) (row 6997331941 21 [5] (row 6418589473 18 [] (row 6417809407 27 [] .nil (row 6418315333 34 [27] .nil (leaf 6418333693 24 [7]))) (row 6943516847 20 [10] (row 6441656321 17 [] .nil (leaf 6442450941 13 [5,9])) (leaf 6997268233 25 [3]))) (row 7057892671 27 [21,27] (leaf 6998190161 28 [6,14]) (row 7292714353 17 [7] (row 7120332823 23 [] (leaf 7084809691 24 [13,19]) (leaf 7236131659 17 [])) (row 8168935843 17 [] (leaf 7420562491 26 [7,13]) (leaf 8169495127 24 [])))))))
private def B27 : Cache := (row 3498667639 21 [] (row 2248174993 20 [19] (row 2147483647 40 [] .nil (leaf 2241451103 26 [4,8,12,14])) (row 2620105291 19 [7,13] (row 2381928377 24 [10] (row 2356685327 21 [2,10,12] (row 2356515281 31 [2,26] (leaf 2343239947 23 []) .nil) (row 2357113867 21 [5] .nil (row 2363454887 17 [4] (leaf 2359425521 22 [10]) .nil))) (row 2483008987 24 [] (row 2406775531 28 [13,15,19] (row 2382345857 23 [4] (leaf 2382060223 26 [3,23]) (leaf 2382346423 23 [])) (row 2463624613 23 [7] (leaf 2463178171 25 [3,7,13,19,23]) .nil)) (row 2599619149 17 [7] (leaf 2599533437 21 [12,20]) (row 2614496119 17 [3,5,17] (leaf 2601533969 17 []) .nil)))) (row 3154092497 25 [8] (row 3063260341 27 [1] (row 3000084119 27 [] (row 2724746933 20 [2,16,20] (leaf 2624320247 17 [4,12,16]) .nil) (leaf 3052207729 24 [])) (row 3129469103 21 [12,18] (row 3063742453 24 [] .nil (leaf 3128902001 19 [])) (row 3153539071 21 [3] .nil (leaf 3153719551 24 [23])))) (row 3209681953 21 [3] (row 3209166847 31 [1,5] (row 3154110403 29 [7,19] (leaf 3154092541 21 [3,9]) (leaf 3187736449 18 [])) (leaf 3209296267 17 [])) (row 3386668973 17 [] (row 3362315657 18 [] (leaf 3220545541 23 [5]) .nil) (row 3471337609 23 [5,11] (leaf 3441552299 20 [16]) .nil)))))) B26)
private def B28 : Cache := (row 2147477503 36 [15] B25 B27)
private def B29 : Cache := (row 12255531713 20 [6,12] (row 9528287233 26 [15] (row 8588861443 24 [] (row 8170488607 26 [13] (leaf 8170488121 26 [5,11,15]) (row 8588345347 23 [] (row 8522758417 24 [] (leaf 8199266267 19 [12]) (leaf 8522760577 23 [])) .nil)) (row 9426119921 26 [10] (row 9062465063 24 [] (row 8588877823 24 [] .nil (row 8967514783 18 [15] .nil (leaf 8999665573 24 [19]))) (leaf 9063012047 20 [12])) (row 9445938199 18 [7,11,15] (row 9445694107 17 [1,5] (leaf 9426145327 22 []) (leaf 9445721953 17 [])) (row 9446680183 23 [] (leaf 9446539261 27 [1,5,9,21]) (leaf 9447127453 17 [7,11]))))) (row 11999642401 20 [3] (row 10940057729 20 [] (row 10415284177 19 [] (row 10398043783 17 [] (leaf 9854048851 19 [1,17,19]) (leaf 10405953361 21 [7])) (row 10854858323 20 [8] .nil (leaf 10932355001 21 []))) (row 11130999809 20 [8] (leaf 10940841937 22 []) (leaf 11998894469 25 [12]))) (row 12209077921 23 [1] (row 11999651921 19 [6] .nil (leaf 11999657983 23 [11])) (leaf 12254954273 21 [16,18])))) (row 14585400883 17 [] (row 12835582093 24 [] (row 12834043777 24 [9,21] (row 12614139907 24 [] (leaf 12517884031 32 [7,9]) .nil) (row 12835389817 31 [21] (row 12834300547 23 [17] .nil (leaf 12834316927 33 [9])) .nil)) (row 13875476893 17 [] (row 12880634191 21 [15,21] (row 12851118337 21 [] (leaf 12838663531 18 [13,17]) .nil) (leaf 13311980329 17 [])) (row 14168796001 19 [] (row 13993682203 26 [] (leaf 13887027527 22 [18]) (leaf 13994670509 24 [4,8])) (row 14170700189 17 [] (leaf 14169808859 18 [4,16]) (leaf 14239457753 23 [2]))))) (row 17176674313 28 [11] (row 16339913059 22 [] (row 16338015769 21 [9,17] (row 14898167743 25 [3] (leaf 14895517957 24 []) (leaf 16056894773 17 [])) .nil) (row 16340961631 28 [] (leaf 16340879329 23 [13]) (leaf 17042530303 33 []))) (row 18127133753 20 [20] (row 18125989517 17 [] (row 17999486929 21 [3] .nil (leaf 18000619159 17 [])) (leaf 18127127329 22 [1,5,11])) (row 18891126103 25 [] (leaf 18128290591 23 [3,5,23]) (leaf 18891352177 19 []))))))
private def B30 : Cache := (row 37553700817 17 [] (row 25667743897 31 [13] (row 19705767091 17 [7] (row 18920824837 17 [13] (row 18910003201 27 [] (row 18909744241 20 [13] (leaf 18907078807 22 [17]) .nil) (leaf 18910019551 22 [3,11,15])) (leaf 19055411203 23 [3])) (row 24417509401 27 [3,9,13] (row 21358955897 21 [] (row 19708239871 23 [5] .nil (leaf 19864071859 19 [7])) (row 22036854271 32 [11,15,19] (leaf 21881683921 19 [3]) (leaf 24416176801 18 [13]))) (row 24508164833 17 [] .nil (row 25232739929 28 [8] .nil (leaf 25564685507 19 [6,8,18]))))) (row 32673919363 19 [] (row 27192424687 17 [1] (row 26624225569 17 [17] (row 25769752831 28 [5,21,27] (leaf 25766559743 29 [2]) .nil) (leaf 26625915119 18 [4,12])) (row 28233016093 17 [7] (row 27773285149 21 [7,11] (leaf 27750183739 17 []) (leaf 28117909093 26 [11,23])) (row 29684566867 19 [] (row 28941574037 18 [2] .nil (leaf 29175521237 24 [18])) (leaf 32365466449 20 [1])))) (row 34355150881 21 [21] (row 32679903103 25 [7] (leaf 32675883619 17 []) (leaf 32681766937 21 [])) (row 36251978963 18 [] (row 34355273761 22 [] .nil (leaf 36000467297 23 [6,8,20])) (row 36628161697 17 [] (leaf 36626882647 32 [1]) (leaf 37552882049 23 [8])))))) (row 56237275361 24 [] (row 49016236163 17 [2,12] (row 39416907643 18 [11] (row 37815016081 21 [1,19,21] (leaf 37699642679 22 []) (row 38117543297 18 [2] (leaf 37849327057 19 []) (leaf 38205091907 24 [4,20,24]))) (row 43760943067 17 [13] (row 39728133691 24 [] .nil (leaf 43729420177 18 [])) (row 48835517977 23 [5] (leaf 47989827541 17 [1,11,17]) (leaf 48844328023 21 [])))) (row 51354957163 17 [] (row 51335389867 23 [1,5] (row 50465467121 17 [] (leaf 49022407361 22 []) (leaf 51135759491 24 [10])) (leaf 51341853049 29 [29])) (row 55548182387 18 [] (row 51539607551 26 [] .nil (leaf 55499663441 23 [])) (row 55985459671 18 [] (leaf 55985409569 19 [8]) .nil)))) (row 68710170691 22 [13] (row 59588008097 22 [12,16,22] (row 59364499891 20 [] (row 57176489983 24 [15] (row 56464465339 17 [] .nil (leaf 56675230753 17 [])) (leaf 57892954577 21 [6,14,18])) (leaf 59364736987 23 [])) (row 65359324993 20 [] .nil (row 68706353251 23 [] (row 68182084489 21 [] (leaf 66034950721 17 [7]) .nil) .nil))) (row 72001704641 17 [2] (row 68718952447 31 [] (leaf 68718821377 29 [9]) .nil) (leaf 72513161881 23 [9,23])))))
private def B31 : Cache := (row 18893730619 17 [] B29 B30)
private def B32 : Cache := (row 137421905953 22 [] (row 100931442641 22 [22] (row 79456667611 23 [11,13,17] (row 75409260497 19 [14] (row 75408392569 28 [9,11] (leaf 74986716697 18 []) .nil) (row 75688600643 20 [10] (row 75630836737 22 [5] (leaf 75573801829 25 []) .nil) (row 76235067353 17 [] .nil (leaf 78832934911 25 [1,17,19])))) (row 79456894939 25 [3] .nil (row 98020742467 21 [] (row 87455295617 23 [] .nil (leaf 97670646841 23 [9,21])) (leaf 100930830337 31 [1,5])))) (row 102691306507 19 [17] (row 100931731409 23 [8] (leaf 100931600383 30 [3]) (row 102683608171 29 [29] (leaf 102259180931 23 []) .nil)) (row 114054447361 20 [] (row 113914855801 31 [] (row 111950633719 17 [5,17] (leaf 102809436931 18 [3,9,11,13]) (leaf 113358470761 19 [5,9])) (leaf 113916116921 22 [])) (row 137421389857 17 [1] (leaf 136364134561 20 [9,17]) .nil)))) (row 206132215841 17 [2,10] (row 157655188651 17 [3,15] (row 152470902713 21 [2,8,14] (row 137437872127 26 [13] (leaf 137437511683 29 [3]) (row 151377227941 17 [1,9,15] (leaf 151257487873 17 []) (leaf 152470044673 27 [7]))) (leaf 152471338937 23 [])) (row 196065786179 20 [] (row 159753896129 20 [] (row 157672275931 22 [] (leaf 157665869821 25 [23]) .nil) (row 178106591521 17 [9] .nil (leaf 195566801281 17 [3,9]))) (row 203765448577 20 [] (row 200286404561 24 [] .nil (leaf 201838436399 22 [])) (row 205343261731 18 [1,7,13,15] .nil (leaf 205367803903 26 []))))) (row 272730423169 28 [25] (row 261438842689 17 [] (row 223911729193 17 [] (leaf 216706748759 18 []) (leaf 237477667321 18 [1,11])) (row 272729642881 23 [7,19] (leaf 261456134143 25 [7]) .nil)) (row 274842779647 25 [] (row 274841862403 19 [] (leaf 274827034723 21 []) (leaf 274842517603 28 [19])) (row 302560313273 17 [] (row 301637042129 20 [] (leaf 293005089541 18 []) (row 302261949313 17 [15] .nil (leaf 302496509443 17 []))) (row 302791995397 17 [] (leaf 302756814881 17 []) (leaf 304904028193 21 [7])))))))
private def B33 : Cache := (row 895766883841 17 [] (row 549650809627 17 [] (row 447827914273 17 [] (row 410685460993 17 [3] (row 392125281679 17 [1] (leaf 383988323087 17 []) (leaf 403676487821 17 [])) (row 412315549697 17 [] (leaf 410772048769 19 [7,11]) .nil)) (row 474869726299 21 [3,17] (row 455664467897 21 [] (leaf 447878985481 17 [5]) (leaf 463161709147 26 [17])) (row 522782956321 17 [1] (row 476108899843 17 [] .nil (leaf 518793463681 19 [15])) .nil))) (row 635536949581 18 [7,9] (row 604599343771 17 [7] (row 603200057519 17 [16] (leaf 580067466791 17 [2]) (row 604598855521 17 [1,7] (leaf 603263321399 18 []) .nil)) (leaf 609883668481 25 [19])) (row 807452803063 25 [3] (row 807303692711 17 [] (row 671818905353 17 [16] .nil (leaf 784303567297 28 [])) (leaf 807450492931 27 [1,3])) (row 821477513089 17 [7] (leaf 818172883361 17 []) (leaf 821543314051 17 []))))) (row 1614905606143 28 [11,27] (row 1219620757633 17 [7] (row 1099373740291 18 [13] (row 1045754908801 17 [1] (leaf 1045749433633 17 []) (leaf 1099301897731 18 [9])) (leaf 1160133827189 17 [])) (row 1219766173699 21 [17] .nil (leaf 1232217053057 17 []))) (row 2320272282529 17 [17] (row 1906593669571 17 [3] (row 1644952461601 17 [] (leaf 1629958249729 26 [7,15]) (leaf 1791298104859 17 [9,17])) (row 2198745383689 22 [13] (leaf 2055282748319 17 []) (leaf 2320271134849 17 [11]))) (row 2439238041859 19 [7] (row 2420037222781 17 [13] (leaf 2418101360419 21 [5,11]) (leaf 2439092617603 17 [7])) (row 2790142638389 17 [4] (leaf 2542601240539 24 [1,13]) .nil)))))
private def B34 : Cache := (row 2849706935041 17 [] B33 (row 17590038552577 17 [] (row 7166152930039 17 [] (row 6274458457411 24 [5,11] (row 3734463377717 17 [4] (row 3582631856899 17 [9,17] (leaf 3285899042329 17 []) (leaf 3626767471279 17 [])) (row 4688234995009 17 [] (leaf 4397476016137 17 [17]) (leaf 5354057495287 17 []))) (row 6960741282241 24 [1] (row 6573428636683 17 [11] .nil (leaf 6573447443467 17 [])) .nil)) (row 13144704777121 17 [1,7] (row 10091025657253 18 [7] (row 8794949812513 17 [] (leaf 8727306960769 22 [9]) (leaf 9756946591057 17 [])) (leaf 13142069207041 17 [7])) (row 17588930746369 17 [3,13,15] (row 16731986683969 17 [11,15] (leaf 14598969164161 17 []) (leaf 17588825891683 17 [])) (leaf 17589988227073 17 [])))) (row 35179957592419 17 [1,7,17] (row 26287272114223 17 [11] (row 25002180985633 20 [] (row 17592013553929 17 [9] .nil (leaf 19516276228129 17 [])) (leaf 26287028236801 17 [17])) (row 35177828976643 17 [7] (row 26287347322927 17 [] .nil (leaf 33809893605889 17 [])) (leaf 35177929621507 17 []))) (row 116659383290881 17 [] (row 57973125091969 17 [1,9] (row 39032320966921 17 [] (leaf 39025480980481 17 [3]) .nil) (row 78065109041281 17 [11] (row 70359497903131 17 [15] (leaf 58324405006849 17 [9,15]) .nil) .nil)) (row 884014142844607 17 [13] (row 312222467261059 17 [5,13] (leaf 257547427442917 17 [5]) (leaf 562944400171561 17 [])) (row 2498088269660161 20 [] .nil (row 4503043427008771 17 [] .nil (leaf 12850127679304129 17 []))))))))
private def B35 : Cache := (row 304904872007 17 [] B32 B34)
private def B36 : Cache := (row 73252213763 17 [14] B31 B35)
private def B37 : Cache := (row 8169964321 23 [7,13] B28 B36)
private def B38 : Cache := (row 763054489 24 [7,19] B23 B37)
private def B39 : Cache := (row 50200543 28 [] B15 B38)
private def B40 : Cache := (row 1048447 40 [1,13,17] B5 B39)
def table : Cache := B40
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
private theorem v4 : validate B4=true := checked_row (by decide +kernel) v2 v3
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v5 : validate B5=true := checked_row (by decide +kernel) v1 v4
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v6 : validate B6=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v7 : validate B7=true := checked_row (by decide +kernel) (by decide +kernel) v6
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v8 : validate B8=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v9 : validate B9=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v10 : validate B10=true := checked_row (by decide +kernel) v8 v9
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v11 : validate B11=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v12 : validate B12=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v13 : validate B13=true := checked_row (by decide +kernel) v11 v12
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v14 : validate B14=true := checked_row (by decide +kernel) v10 v13
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v15 : validate B15=true := checked_row (by decide +kernel) v7 v14
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v16 : validate B16=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v17 : validate B17=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v18 : validate B18=true := checked_row (by decide +kernel) v16 v17
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v19 : validate B19=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v20 : validate B20=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v21 : validate B21=true := checked_row (by decide +kernel) v20 (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v22 : validate B22=true := checked_row (by decide +kernel) v19 v21
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v23 : validate B23=true := checked_row (by decide +kernel) v18 v22
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v24 : validate B24=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v25 : validate B25=true := checked_row (by decide +kernel) (by decide +kernel) v24
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v26 : validate B26=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v27 : validate B27=true := checked_row (by decide +kernel) (by decide +kernel) v26
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v28 : validate B28=true := checked_row (by decide +kernel) v25 v27
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v29 : validate B29=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v30 : validate B30=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v31 : validate B31=true := checked_row (by decide +kernel) v29 v30
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v32 : validate B32=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v33 : validate B33=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v34 : validate B34=true := checked_row (by decide +kernel) v33 (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v35 : validate B35=true := checked_row (by decide +kernel) v32 v34
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v36 : validate B36=true := checked_row (by decide +kernel) v31 v35
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v37 : validate B37=true := checked_row (by decide +kernel) v28 v36
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v38 : validate B38=true := checked_row (by decide +kernel) v23 v37
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v39 : validate B39=true := checked_row (by decide +kernel) v15 v38
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v40 : validate B40=true := checked_row (by decide +kernel) v5 v39
theorem all_checked : validate table = true := v40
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

private def B0 : Prices := (.branch 1523 [(5,47826260)] (.branch 383 [(17,201783290189140),(13,32988948),(9,3006804),(4,187924)] (.branch 71 [(15,5364608324539916962758655),(6,2229588)] (.branch 47 [(15,106351628499626801583444),(6,1475924)] (.branch 37 [(6,11182563831435319866032127)] .nil .nil) .nil) (.branch 127 [(26,19191697386382238148460543),(5,8167707988)] .nil .nil)) (.branch 751 [(22,3091123754324),(14,3018675540),(6,10337928)] (.branch 487 [(30,9199169908630068876279807),(6,501124257108),(3,29868)] .nil .nil) (.branch 887 [(13,7130666324),(11,6963540)] .nil .nil))) (.branch 3061 [(2,34557552290317)] (.branch 1739 [(17,211428685462290),(9,218436948),(5,853268),(1,53328)] (.branch 1531 [(12,5680539489),(8,6009684),(3,93900)] .nil .nil) (.branch 2627 [(11,21118670164),(7,3535490),(1,220967)] .nil .nil)) (.branch 4699 [(16,1297961431806189589844),(4,295122260),(2,49098)] (.branch 3337 [(10,57609295833385489748),(6,3274708),(2,188924)] .nil .nil) (.branch 5843 [(13,192398786647380),(11,45871444),(7,11467860)] .nil .nil))))
private def B1 : Prices := (.branch 13627 [(2,213962068)] (.branch 8191 [(8,2157711396787540),(6,1377959),(2,344488)] (.branch 6673 [(1,1923361300060372467711)] (.branch 6143 [(13,192906580),(9,48226644),(3,3014164)] (.branch 6121 [(20,100776396805460),(12,4217762141),(8,24026964),(2,1501684)] .nil .nil) .nil) (.branch 7103 [(5,233888170726740)] .nil .nil)) (.branch 9397 [(10,41530346285363740628308),(2,9221588)] (.branch 9017 [(17,1216153685312492884),(11,776661517),(5,17697364),(3,276520),(1,69129)] .nil .nil) (.branch 12241 [(20,3224581273113940),(18,12300801364),(14,3075200340),(8,192200020),(6,3003124),(4,500140),(2,187694)] .nil .nil))) (.branch 15761 [(1,4436327107936649215)] (.branch 14207 [(21,29238079346004),(9,28552811860),(7,6970900),(3,1742724)] (.branch 14171 [(7,1822749447508),(1,1738308)] .nil .nil) (.branch 15583 [(8,64139788899668),(1,3823028)] .nil .nil)) (.branch 18001 [(6,48237175693)] (.branch 16381 [(12,276170199610512724),(1,64300884)] .nil .nil) (.branch 18019 [(2,1186662240834900)] .nil .nil))))
private def B2 : Prices := (.branch 5969 [(1,3071058203988)] B0 B1)
private def B3 : Prices := (.branch 27787 [(1,1873863948862051668)] (.branch 24481 [(16,6762160845296302904660),(14,1537537364),(10,384384340),(1,24024020)] (.branch 22889 [(1,6755640401650206831017983)] (.branch 20021 [(1,2575207585108)] (.branch 18793 [(4,677089182377389850623),(1,263458)] .nil .nil) .nil) (.branch 23371 [(20,98503963968886100),(6,15656783415),(1,1433420)] .nil .nil)) (.branch 27193 [(1,6671348)] (.branch 24571 [(6,395056600404),(1,1507020)] .nil .nil) (.branch 27253 [(1,490946402578912509951)] .nil .nil))) (.branch 36037 [(6,2596739516344809029631),(2,2210268),(1,138140)] (.branch 28411 [(6,114199188820),(2,1742540)] (.branch 27823 [(1,408999126005)] .nil .nil) (.branch 34577 [(1,9966141716197736972287)] .nil .nil)) (.branch 37591 [(14,604394313044),(8,590228820),(2,9222324)] (.branch 36067 [(14,144972797268),(10,566299988),(1,32671152)] .nil .nil) (.branch 40037 [(1,13470733)] .nil .nil))))
private def B4 : Prices := (.branch 56821 [(4,13940084)] (.branch 48991 [(2,48076500)] (.branch 48641 [(1,410023645664335188)] (.branch 46751 [(15,375835153748),(3,1468106068),(1,358423)] .nil .nil) (.branch 48767 [(7,6272671110484),(1,5982084)] .nil .nil)) (.branch 54101 [(1,111340137305428)] (.branch 53321 [(1,391910333136)] .nil .nil) (.branch 56767 [(10,3828179896536225108),(6,55707348),(2,3481708)] .nil .nil))) (.branch 72073 [(20,4746451394843988),(8,72425100628),(1,17681908)] (.branch 61849 [(1,8913380267303609827327)] (.branch 56827 [(1,14276154708)] .nil .nil) (.branch 71957 [(1,8826724)] .nil .nil)) (.branch 83471 [(1,9910600899976)] (.branch 75181 [(20,309445772268884),(8,75548284244),(6,18444404),(1,2654666)] .nil .nil) (.branch 93487 [(1,3289281393468637183)] .nil .nil))))
private def B5 : Prices := (.branch 41689 [(10,167570658644),(1,40910804)] B3 B4)
private def B6 : Prices := (.branch 18047 [(17,145081324884),(11,2266895700),(5,35420244),(1,553440)] B2 B5)
private def B7 : Prices := (.branch 113257 [(6,111142868),(1,6946428)] (.branch 106783 [(16,27469995660628),(4,6706541908),(1,1637338)] (.branch 97927 [(22,1612274172515668),(10,393621624148),(1,96099028)] (.branch 95377 [(2,6431911392040015188)] (.branch 93503 [(1,3006713386324)] .nil .nil) .nil) (.branch 98047 [(1,105791478659273807188)] .nil .nil)) (.branch 112649 [(1,247717770714677247)] (.branch 108203 [(7,849465684),(1,13272900)] .nil .nil) (.branch 112757 [(1,51070246)] .nil .nil))) (.branch 143867 [(13,296079028737364),(9,1129451860),(1,70590740)] (.branch 123469 [(8,1938627924),(2,20194039),(1,324545)] (.branch 113647 [(2,122623682266571035988)] .nil .nil) (.branch 131071 [(24,8838997431939323220),(20,2107381208404),(10,131711325524),(6,118730160),(1,7420634)] .nil .nil)) (.branch 144383 [(11,1160706872660),(9,283375700),(3,70843924),(1,759040)] (.branch 144271 [(1,144975811924)] .nil .nil) (.branch 146891 [(7,4257940715),(3,18018628),(1,1126163)] .nil .nil))))
private def B8 : Prices := (.branch 217331 [(1,978771810616057266175)] (.branch 195071 [(7,1568191894868),(1,23928708)] (.branch 187003 [(8,3006665151828),(2,45878068)] (.branch 186521 [(1,1384114835139)] (.branch 168127 [(14,775348935220141446135807),(2,2639818068),(1,644485)] .nil .nil) .nil) (.branch 190753 [(2,3066958271828)] .nil .nil)) (.branch 216191 [(1,26519428)] (.branch 196583 [(5,1543307604),(1,6028544)] .nil .nil) (.branch 216401 [(1,951741663049416703)] .nil .nil))) (.branch 226477 [(14,56895853908),(10,3555990868),(2,222249428),(1,868160)] (.branch 220853 [(11,7101822096724),(7,249548657),(3,27091300),(1,1693205)] (.branch 218111 [(19,15716553893206500048895),(7,109588272468),(1,26754948)] .nil .nil) (.branch 225527 [(1,442634324)] .nil .nil)) (.branch 246901 [(1,254061766333780)] (.branch 227291 [(1,7997091116442714111)] .nil .nil) (.branch 246937 [(10,556052690591994085375),(6,223686930),(2,13980432)] .nil .nil))))
private def B9 : Prices := (.branch 150343 [(4,677084678777762480127),(1,2127930)] B7 B8)
private def B10 : Prices := (.branch 303067 [(10,2729784856536588222463),(1,297409748)] (.branch 288383 [(3,579583694164)] (.branch 287633 [(3,141131924),(1,2165706)] (.branch 274667 [(3,8625276244),(1,1443962)] (.branch 274621 [(4,269494740),(1,2887442)] .nil .nil) .nil) (.branch 287687 [(1,20244172906239623167)] .nil .nil)) (.branch 288751 [(1,19016033559205204)] (.branch 288721 [(1,17708220)] .nil .nil) (.branch 288767 [(1,1554523515)] .nil .nil))) (.branch 336253 [(1,1384020819924308)] (.branch 333629 [(1,171652551103828)] (.branch 320303 [(1,1683877)] .nil .nil) (.branch 333841 [(6,83867981140),(1,20475580)] .nil .nil)) (.branch 340103 [(1,2734116132180)] (.branch 339721 [(1,20836220)] .nil .nil) (.branch 365737 [(1,205891627114450386943)] .nil .nil))))
private def B11 : Prices := (.branch 431969 [(1,211952788)] (.branch 391711 [(18,100767907534164),(12,98023256355),(2,1537596244),(1,1386053)] (.branch 384977 [(17,12379447711060),(13,33159234939),(9,3010566076),(1,129528260)] (.branch 373987 [(10,53897206842925110001663),(6,367005908),(1,22937868)] .nil .nil) (.branch 388747 [(1,875380422170699104255)] .nil .nil)) (.branch 414923 [(1,203588884)] (.branch 393143 [(1,202272580916564)] .nil .nil) (.branch 423799 [(6,26616837460),(4,25993004),(1,6498250)] .nil .nil))) (.branch 441659 [(9,994527653912412946431),(1,216707348)] (.branch 434591 [(1,55899407603028)] (.branch 432437 [(11,889957578528084),(3,581986068),(1,3315349)] .nil .nil) (.branch 436153 [(1,1712045908)] .nil .nil)) (.branch 451103 [(1,607107304)] (.branch 445183 [(1,8019703971646718083071)] .nil .nil) (.branch 452917 [(2,32636109318876206989311),(1,1602628)] .nil .nil))))
private def B12 : Prices := (.branch 373951 [(1,6736502337019297398783)] B10 B11)
private def B13 : Prices := (.branch 262111 [(22,1078851582383444),(2,1053565998420),(1,1004757)] B9 B12)
private def B14 : Prices := (.branch 93497 [(7,515403505428),(3,11468964),(1,716809)] B6 B13)
private def B15 : Prices := (.branch 581561 [(1,83811772892582816776191)] (.branch 575327 [(9,1156275328340),(1,282293780)] (.branch 524221 [(20,134856190547284),(1,526781994324)] (.branch 504313 [(1,1979596628)] (.branch 493873 [(1,111843238)] .nil .nil) .nil) (.branch 524287 [(6,539492676359508),(2,32156268),(1,2009765)] .nil .nil)) (.branch 576571 [(14,20773159526021073993727),(1,4723269631)] (.branch 576031 [(1,141319604)] .nil .nil) (.branch 577531 [(2,594280889800020),(1,2213867)] .nil .nil))) (.branch 667729 [(2,655264724),(1,2559626)] (.branch 606097 [(14,38979711096148),(1,9516531028)] (.branch 587563 [(1,82692140870521585663)] .nil .nil) (.branch 667187 [(7,1340892861780),(1,20460400)] .nil .nil)) (.branch 732401 [(15,367989511508),(3,22999344468),(1,5615073)] (.branch 667739 [(1,343552577328468)] .nil .nil) (.branch 740777 [(1,90868644)] .nil .nil))))
private def B16 : Prices := (.branch 786271 [(12,182333583674),(1,3086375764)] (.branch 780161 [(1,5981233)] (.branch 770047 [(22,13293936298654778611028),(18,3095235745108),(1,176870614005)] (.branch 769907 [(17,1547336504660),(15,96708531540),(13,24177132884),(9,5579338357),(3,377767700),(1,5902619)] (.branch 747871 [(2,46970287444)] .nil .nil) .nil) (.branch 777367 [(10,1750474865765060182015),(2,762856148),(1,2979905)] .nil .nil)) (.branch 783421 [(20,50383889454420),(4,787248272724),(1,12012454)] (.branch 780287 [(9,392049481044),(1,382860820)] .nil .nil) (.branch 783487 [(1,12899362327057748)] .nil .nil))) (.branch 847471 [(2,9067732155),(1,3248637)] (.branch 829847 [(1,416950539604)] (.branch 786431 [(1,7083540717105213079551)] .nil .nil) (.branch 846893 [(1,1702060709204)] .nil .nil)) (.branch 864887 [(1,106092804)] (.branch 854263 [(1,13734981752148)] .nil .nil) (.branch 864911 [(1,1566952604)] .nil .nil))))
private def B17 : Prices := (.branch 742061 [(3,84024136),(1,5689133)] B15 B16)
private def B18 : Prices := (.branch 909151 [(1,913592505684)] (.branch 905833 [(4,254969322578743656447),(1,13889438)] (.branch 902081 [(3,7251903731028),(1,6915953)] (.branch 883411 [(6,2377839527),(1,54182540)] (.branch 883271 [(1,113611017377108)] .nil .nil) .nil) (.branch 905797 [(6,63739797369895518207),(1,55555548)] .nil .nil)) (.branch 908287 [(10,14261316948),(1,891332308)] (.branch 906943 [(1,15290313738194081108)] .nil .nil) (.branch 909127 [(1,3654273553748)] .nil .nil))) (.branch 1040257 [(1,261334750548)] (.branch 1006141 [(1,911408954)] (.branch 909247 [(10,935617510069588),(1,892274388)] .nil .nil) (.branch 1008697 [(1,61866748)] .nil .nil)) (.branch 1048573 [(24,38685515547203691333287935),(12,16859130058068),(1,4115998548)] (.branch 1048447 [(18,302194273185133722861567),(14,240815774416),(2,16462015828),(1,4019045)] .nil .nil) (.branch 1098437 [(2,9042356067456340)] .nil .nil))))
private def B19 : Prices := (.branch 1155071 [(3,1300494331296616546303),(1,8855543)] (.branch 1153183 [(1,18541066933588)] (.branch 1150531 [(6,1183899368904020),(1,41704202)] (.branch 1106393 [(15,582902401520194900),(3,34743690580),(1,8482345)] .nil .nil) (.branch 1150607 [(1,9033032020)] .nil .nil)) (.branch 1154837 [(1,9066240340)] (.branch 1153531 [(3,1159166383444)] .nil .nil) (.branch 1155061 [(8,304271552152950100),(1,283374964)] .nil .nil))) (.branch 1202743 [(4,309406412920148),(1,18442058)] (.branch 1163263 [(8,686669275245299012527456255),(1,285387188)] (.branch 1163051 [(1,156864673378771227988)] .nil .nil) (.branch 1175123 [(3,36901995860),(1,9009275)] .nil .nil)) (.branch 1280891 [(1,360538764393888874495)] (.branch 1279349 [(1,2571198092628)] .nil .nil) (.branch 1281337 [(1,360664302233501827071)] .nil .nil))))
private def B20 : Prices := (.branch 1098667 [(2,18088498864411988)] B18 B19)
private def B21 : Prices := (.branch 869111 [(7,117219978440237995348),(1,106610948)] B17 B20)
private def B22 : Prices := (.branch 1625119 [(1,102066140500)] (.branch 1554733 [(8,7001894959460613357567),(1,381427828)] (.branch 1490707 [(6,1533941351011668),(1,84396949)] (.branch 1335457 [(1,5367924610388)] (.branch 1335317 [(1,48109865148971908857855)] .nil .nil) .nil) (.branch 1554607 [(2,28005310023630258700287),(1,5959325)] .nil .nil)) (.branch 1568767 [(6,394107737428),(1,96217708)] (.branch 1566847 [(1,56451612522772636368895)] .nil .nil) (.branch 1572607 [(1,24692026708)] .nil .nil))) (.branch 1695149 [(1,15268544809474937847807)] (.branch 1693739 [(5,212751684948),(1,51941328)] (.branch 1659341 [(7,7652359689503320272011263)] .nil .nil) (.branch 1694941 [(1,26612833620)] .nil .nil)) (.branch 1729747 [(1,1947521986161308336127)] (.branch 1708543 [(1,984907983122748076457983)] .nil .nil) (.branch 1729787 [(7,3394995284),(1,140301138)] .nil .nil))))
private def B23 : Prices := (.branch 1979041 [(1,31819348399444)] (.branch 1804289 [(1,60837659884628825428)] (.branch 1744541 [(1,3423952468)] (.branch 1738151 [(1,13973139576148)] (.branch 1731251 [(3,487303834905299910655),(1,13272923)] .nil .nil) .nil) (.branch 1766777 [(5,14203266356564),(1,54181160)] .nil .nil)) (.branch 1816543 [(1,29206678689108)] (.branch 1804379 [(1,7935742765659324415)] .nil .nil) (.branch 1975433 [(1,664648541)] .nil .nil))) (.branch 2017181 [(1,16216284812628)] (.branch 2001647 [(1,524719751167)] (.branch 1994623 [(12,71863867196356966744063),(8,7829560148),(1,489347508)] .nil .nil) (.branch 2001737 [(1,15714969940)] .nil .nil)) (.branch 2096893 [(1,4835106065119130352091135)] (.branch 2080387 [(14,8768403837633779028),(6,32664849748),(1,127597068)] .nil .nil) (.branch 2197297 [(1,4947872975211154374655)] .nil .nil))))
private def B24 : Prices := (.branch 1729823 [(7,222499041531220),(1,212191620)] B22 B23)
private def B25 : Prices := (.branch 2668049 [(1,89962227568601290068)] (.branch 2405791 [(14,154722821821780),(10,37774126420),(2,2360882900),(1,6148131)] (.branch 2292049 [(4,143952901460),(1,35144750)] (.branch 2291969 [(9,1179221008667988),(1,1124592788)] (.branch 2288413 [(1,150706104586032468)] .nil .nil) .nil) (.branch 2350847 [(1,288370564)] .nil .nil)) (.branch 2542747 [(1,10220676666708)] (.branch 2542667 [(1,77975120)] .nil .nil) (.branch 2558627 [(1,78464560)] .nil .nil))) (.branch 2929603 [(1,183994692948)] (.branch 2690047 [(2,48459578667236482613247),(1,10311845)] (.branch 2668961 [(1,21455998113108)] .nil .nil) (.branch 2906903 [(1,22821126484)] .nil .nil)) (.branch 3079627 [(1,1733675876205014810623)] (.branch 2980927 [(1,2700261256)] .nil .nil) (.branch 3109087 [(1,218782547729100832767)] .nil .nil))))
private def B26 : Prices := (.branch 3387431 [(1,976360511317969064689663)] (.branch 3145721 [(7,6473910058308948),(1,385875108)] (.branch 3121087 [(1,13726685791202050047)] (.branch 3120517 [(2,13152338116995274068),(1,11961980)] .nil .nil) (.branch 3145327 [(10,221332711018099376127),(1,3086614228)] .nil .nil)) (.branch 3319321 [(1,13029441364)] (.branch 3249751 [(1,12756355924)] .nil .nil) (.branch 3319391 [(1,233581376104640282623)] .nil .nil))) (.branch 3459611 [(1,108641011028)] (.branch 3459161 [(1,1604335455939)] (.branch 3390391 [(6,212934636884),(1,207943980)] .nil .nil) (.branch 3459389 [(1,106087928)] .nil .nil)) (.branch 3533507 [(1,27740385620)] (.branch 3462457 [(1,222679824422228)] .nil .nil) (.branch 3533521 [(1,221923964244)] .nil .nil))))
private def B27 : Prices := (.branch 3109213 [(1,218791414190867218431)] B25 B26)
private def B28 : Prices := (.branch 2197333 [(1,539079028)] B24 B27)
private def B29 : Prices := (.branch 1334479 [(6,1309568724),(4,81848044),(1,14031092)] B21 B28)
private def B30 : Prices := (.branch 452953 [(1,63747467563010883583)] B14 B29)
private def B31 : Prices := (.branch 4391279 [(1,2154654228)] (.branch 3636991 [(1,3654758913364)] (.branch 3627739 [(10,2499745175492),(2,3560021204),(1,13906331)] (.branch 3624223 [(1,889142708)] (.branch 3623299 [(1,56890625364)] .nil .nil) .nil) (.branch 3633151 [(1,3738521757373780)] .nil .nil)) (.branch 3989017 [(1,1002126169428)] (.branch 3950971 [(1,45675513955032101213)] .nil .nil) (.branch 4194271 [(16,151114538501527021027327),(4,263422588244),(1,64312154)] .nil .nil))) (.branch 4576339 [(1,17542631)] (.branch 4394641 [(4,17664441144660),(2,67384494),(1,16846122)] (.branch 4394359 [(1,275989181780)] .nil .nil) (.branch 4425571 [(1,1245687494156354584575)] .nil .nil)) (.branch 4602569 [(17,165825024266775971233791),(5,578131760468),(1,141145448)] (.branch 4576699 [(1,280704204)] .nil .nil) (.branch 4608209 [(9,33394627189),(1,2261094548)] .nil .nil))))
private def B32 : Prices := (.branch 5125583 [(1,95381910767)] (.branch 4811647 [(1,1354358227264897810431)] (.branch 4811263 [(1,677125070436920459263)] (.branch 4700491 [(1,1153187124)] (.branch 4620283 [(1,19017132533962068)] .nil .nil) .nil) (.branch 4811581 [(6,77361394832724),(2,272409507),(1,17025593)] .nil .nil)) (.branch 5085541 [(1,19494572)] (.branch 4849627 [(1,1218329761108)] .nil .nil) (.branch 5117183 [(1,1721712770)] .nil .nil))) (.branch 5380093 [(1,5406376547668)] (.branch 5337851 [(1,686582807221588)] (.branch 5323079 [(1,617202001761)] .nil .nil) (.branch 5338027 [(1,375630256376463228927)] .nil .nil)) (.branch 5961367 [(2,23961961059668),(1,22851905)] (.branch 5937377 [(3,2913272980),(1,45519889)] .nil .nil) (.branch 5968289 [(5,2928440468),(1,183027528)] .nil .nil))))
private def B33 : Prices := (.branch 4620281 [(1,2552435216900163202536788)] B31 B32)
private def B34 : Prices := (.branch 6638713 [(4,106738325214548),(1,101793598)] (.branch 6273923 [(1,192400304)] (.branch 6160337 [(9,443899062682826867474431),(1,2015114679)] (.branch 6152191 [(6,24149400404),(4,377334380),(1,64685892)] (.branch 5983807 [(1,98517645587207508)] .nil .nil) .nil) (.branch 6267367 [(6,14112855842897071702015),(1,354829392)] .nil .nil)) (.branch 6291437 [(7,8467195668),(1,771749604)] (.branch 6290681 [(1,809140873418068)] .nil .nil) (.branch 6638287 [(1,233563959840456310783)] .nil .nil))) (.branch 6924991 [(1,27182898004)] (.branch 6903877 [(1,26464860)] (.branch 6780737 [(7,13308326484),(3,207942600),(1,51985649)] .nil .nil) (.branch 6919111 [(1,243444575947930468351)] .nil .nil)) (.branch 6952817 [(1,13973567657300)] (.branch 6925003 [(1,121825941134138933247)] .nil .nil) (.branch 6961337 [(1,853924004)] .nil .nil))))
private def B35 : Prices := (.branch 7901969 [(1,62035724628)] (.branch 7246663 [(1,509938574788743135231)] (.branch 7209409 [(1,126829264398287110143)] (.branch 7066121 [(1,3550320678228)] .nil .nil) (.branch 7217627 [(1,885362244)] .nil .nil)) (.branch 7273087 [(3,2047191993939574915071)] (.branch 7255477 [(6,113920662868)] .nil .nil) (.branch 7675607 [(1,2012114321407)] .nil .nil))) (.branch 8789141 [(1,19791386066253374291967)] (.branch 8070107 [(1,247483280)] (.branch 7977547 [(1,9197485490311838272847871)] .nil .nil) (.branch 8788889 [(9,4947704653175081402367),(1,4312414868)] .nil .nil)) (.branch 9152191 [(1,140333594)] (.branch 8789281 [(6,2473962664778411278335),(1,539075900)] .nil .nil) (.branch 9153271 [(6,154316627749167781204),(1,561400620)] .nil .nil))))
private def B36 : Prices := (.branch 7057861 [(1,7092341003604)] B34 B35)
private def B37 : Prices := (.branch 5983231 [(1,6304522387162748244)] B33 B36)
private def B38 : Prices := (.branch 9623161 [(14,10139911689816331604),(8,103609000168),(4,2360882164),(1,147555134)] (.branch 9239401 [(1,566683260)] (.branch 9233407 [(1,9501199637501268)] (.branch 9228287 [(1,1159171282260)] (.branch 9225343 [(8,607545712683865428),(1,2263284148)] .nil .nil) .nil) (.branch 9239071 [(1,9066608340)] .nil .nil)) (.branch 9401023 [(8,590434383188),(1,2128970130)] (.branch 9306041 [(3,83821365559789115932671),(1,65230914)] .nil .nil) (.branch 9621943 [(1,5546672500400659506397183)] .nil .nil))) (.branch 10162433 [(5,13676892685),(1,213701447)] (.branch 9698107 [(2,594817228),(1,37176075)] (.branch 9623167 [(14,693422261045184862093311),(1,151096552788)] .nil .nil) (.branch 9750227 [(1,20066017503171924)] .nil .nil)) (.branch 10214557 [(1,626492828)] (.branch 10170847 [(1,2666226515967)] .nil .nil) (.branch 10251193 [(1,10301273494868)] .nil .nil))))
private def B39 : Prices := (.branch 11874119 [(1,1491516003668)] (.branch 10675831 [(2,163696074)] (.branch 10644419 [(1,2925915615354945535)] (.branch 10600817 [(1,5201467540)] (.branch 10599769 [(1,9832202219834)] .nil .nil) .nil) (.branch 10674353 [(3,21967873582126420),(1,81836705)] .nil .nil)) (.branch 11702833 [(1,3010561341478228)] (.branch 10683787 [(1,734184252198879231)] .nil .nil) (.branch 11872849 [(1,3263583882582163455)] .nil .nil))) (.branch 11966077 [(1,3006133818708)] (.branch 11922247 [(1,53693027146619013824511)] (.branch 11874881 [(7,835620463229202857983),(1,1456652068)] .nil .nil) (.branch 11922733 [(1,191695672399188)] .nil .nil)) (.branch 11967743 [(7,375819044180),(1,1468043140)] (.branch 11967583 [(1,751628039508)] .nil .nil) (.branch 12319217 [(9,1661535006622414624084),(1,6044629140)] .nil .nil))))
private def B40 : Prices := (.branch 10251217 [(1,10059860948)] B38 B39)
private def B41 : Prices := (.branch 13561567 [(1,14911100607363284991)] (.branch 13277213 [(1,25222682676761520)] (.branch 12534271 [(1,196804767060)] (.branch 12484543 [(1,109815201567755730943)] (.branch 12451969 [(4,195512515924),(1,176243252)] .nil .nil) .nil) (.branch 12535807 [(10,845373621016754214228),(1,12301805268)] .nil .nil)) (.branch 13549801 [(1,53187485524)] (.branch 13543463 [(1,6645325844)] .nil .nil) (.branch 13561441 [(2,212932705620),(1,51985522)] .nil .nil))) (.branch 13837519 [(6,869069993300),(1,212175290)] (.branch 13836157 [(1,53038600)] (.branch 13813661 [(1,7594140445827923967)] .nil .nil) (.branch 13836187 [(1,848619468)] .nil .nil)) (.branch 13959103 [(1,3590988255024468)] (.branch 13838207 [(1,4655963588)] .nil .nil) (.branch 14134591 [(1,3467686324)] .nil .nil))))
private def B42 : Prices := (.branch 16646017 [(10,37483497979201470857215),(2,16335291348),(1,63809730)] (.branch 14546291 [(1,456792327508)] (.branch 14493307 [(1,509937906285673447423)] (.branch 14383639 [(1,236812826559468884)] .nil .nil) (.branch 14529947 [(1,445585040)] .nil .nil)) (.branch 15803891 [(1,2032780579263828)] (.branch 15680563 [(1,34481922697148235775)] .nil .nil) (.branch 16012417 [(1,61380930)] .nil .nil))) (.branch 18271109 [(1,1285714995063214309375)] (.branch 17575697 [(1,2155952164)] (.branch 16777183 [(1,604461720857012961542143)] .nil .nil) (.branch 17577389 [(1,35326520808788)] .nil .nil)) (.branch 18336391 [(1,4498527924)] (.branch 18306817 [(1,1122818108)] .nil .nil) (.branch 18336641 [(1,147409772827988)] .nil .nil))))
private def B43 : Prices := (.branch 14244149 [(9,6764892041490746),(5,6451503792),(1,436820568)] B41 B42)
private def B44 : Prices := (.branch 12436729 [(1,781092910420)] B40 B43)
private def B45 : Prices := (.branch 9168337 [(1,562324668)] B37 B44)
private def B46 : Prices := (.branch 20324867 [(1,2493183684)] (.branch 19396177 [(6,21838153877403046248447),(1,1098122019)] (.branch 18480127 [(1,4868121186910164308)] (.branch 18477721 [(1,4533200884)] (.branch 18466303 [(4,2598901103428458512383),(1,283149978)] .nil .nil) .nil) (.branch 18609881 [(7,2619107910531539795967),(1,2282812068)] .nil .nil)) (.branch 19398619 [(1,304584183124)] (.branch 19396213 [(1,1364887150612480786431)] .nil .nil) (.branch 20324539 [(1,19945147604)] .nil .nil))) (.branch 20502457 [(1,45085379738954891263)] (.branch 20426053 [(1,2807335347883606015)] (.branch 20425777 [(1,22458379317859581951)] .nil .nil) (.branch 20501321 [(1,594273368850)] .nil .nil)) (.branch 21288791 [(1,46814546491586117631)] (.branch 21287099 [(9,2995892847631214313471),(1,10444869908)] .nil .nil) (.branch 21351661 [(1,20953096660)] .nil .nil))))
private def B47 : Prices := (.branch 26347187 [(1,12927686420)] (.branch 24638387 [(1,202823710583117140)] (.branch 23935487 [(1,734021600)] (.branch 23749529 [(1,728318888)] (.branch 21517757 [(1,578523073)] .nil .nil) .nil) (.branch 23936383 [(8,53899942779698737577983),(1,5872392628)] .nil .nil)) (.branch 25072651 [(2,384447314),(1,84262424)] (.branch 24641489 [(1,110975400678254176108543)] .nil .nil) (.branch 25100287 [(2,3532551349377890779135)] .nil .nil))) (.branch 27122881 [(1,109021541258580)] (.branch 27098837 [(1,611871595318079837)] (.branch 26553077 [(1,833837426004)] .nil .nil) (.branch 27099823 [(1,1702013416788)] .nil .nil)) (.branch 27601037 [(1,7235446243327)] (.branch 27333367 [(1,25642794234444369)] .nil .nil) (.branch 27615461 [(1,7239227408383)] .nil .nil))))
private def B48 : Prices := (.branch 21352129 [(2,5364110316884),(1,56125595)] B46 B47)
private def B49 : Prices := (.branch 28772083 [(1,7542428925951)] (.branch 28269151 [(6,28407255225684),(1,1733841260)] (.branch 27918311 [(1,125732895016413619552255)] (.branch 27811481 [(1,3914117983381925920767)] (.branch 27700097 [(1,12546013163)] .nil .nil) .nil) (.branch 28268431 [(1,27740753620)] .nil .nil)) (.branch 28491739 [(12,1789433165140),(8,111839572820),(2,6989973300),(1,109218331)] (.branch 28486559 [(1,501140845693233004543)] .nil .nil) (.branch 28762579 [(1,7056419380)] .nil .nil))) (.branch 29064703 [(1,467307100198228)] (.branch 28986577 [(1,1777843388)] (.branch 28870619 [(1,237663531805529428)] .nil .nil) (.branch 28989019 [(1,113791562580)] .nil .nil)) (.branch 29097947 [(7,2047585988538225655807),(1,3569348164)] (.branch 29092027 [(1,28548975828)] .nil .nil) (.branch 31360999 [(1,30775593684)] .nil .nil))))
private def B50 : Prices := (.branch 34882709 [(1,9144292868095)] (.branch 33288097 [(1,18739532655634115723263)] (.branch 32157107 [(1,70714226124274008063)] (.branch 31607993 [(1,63524817163604)] .nil .nil) (.branch 32159663 [(1,246557415)] .nil .nil)) (.branch 33548287 [(1,8837446124111746388)] (.branch 33292033 [(1,535274810856788)] .nil .nil) (.branch 33554167 [(6,579272380325388342351188),(1,2057988908)] .nil .nil))) (.branch 36671377 [(1,2249177788)] (.branch 36536249 [(1,10043007652704813055)] (.branch 35157127 [(1,2261048402203988)] .nil .nil) (.branch 36613147 [(1,10305684699128824594431)] .nil .nil)) (.branch 36673489 [(1,2249307324)] (.branch 36673409 [(1,40322839625685008383)] .nil .nil) (.branch 36820787 [(1,4516683204)] .nil .nil))))
private def B51 : Prices := (.branch 31607731 [(1,124070880084)] B49 B50)
private def B52 : Prices := (.branch 27676031 [(1,3394926468)] B48 B51)
private def B53 : Prices := (.branch 37604207 [(1,3163051010)] (.branch 37219691 [(7,76598316230858068),(1,4214414241)] (.branch 36962047 [(1,20807782637006344945663)] (.branch 36954737 [(1,1160477287764)] (.branch 36829951 [(6,2313117349204),(1,2258903660)] .nil .nil) .nil) (.branch 36962257 [(1,2600987607062070427647)] .nil .nil)) (.branch 37224377 [(1,4675778811220)] (.branch 37224163 [(4,2337875965268),(1,526865075)] .nil .nil) (.branch 37604201 [(1,18893955028308)] .nil .nil))) (.branch 38792539 [(2,26104053671),(1,148704731)] (.branch 37604351 [(1,73804806228)] (.branch 37604327 [(3,1209217173509460)] .nil .nil) (.branch 38489509 [(1,2417346442580)] .nil .nil)) (.branch 39002809 [(1,10224352362495)] (.branch 38797201 [(8,1397816479732945878253567),(4,9518246644),(1,594890414)] .nil .nil) (.branch 40848217 [(1,10261943539028)] .nil .nil))))
private def B54 : Prices := (.branch 43040731 [(10,708624372823577940),(2,42237304020),(1,164989467)] (.branch 42704257 [(2,670513773908)] (.branch 42689489 [(1,187750358157262585855)] (.branch 41724343 [(1,639773258)] (.branch 41004701 [(1,345652782496166008148)] .nil .nil) .nil) (.branch 42704131 [(1,24040288557347605839871)] .nil .nil)) (.branch 42730097 [(1,5241558564)] (.branch 42728969 [(1,19352936112)] .nil .nil) (.branch 42734609 [(1,1310528008)] .nil .nil))) (.branch 47690449 [(1,134601860916879592)] (.branch 47491777 [(1,2912828988)] (.branch 47409469 [(1,32668169183464)] .nil .nil) (.branch 47496349 [(1,11652437620)] .nil .nil)) (.branch 47748889 [(1,12517084758015)] (.branch 47699563 [(1,839139586533341790207)] .nil .nil) (.branch 47865281 [(1,842054928420250320895)] .nil .nil))))
private def B55 : Prices := (.branch 40936541 [(1,329092237186388)] B53 B54)
private def B56 : Prices := (.branch 50200193 [(1,384868145)] (.branch 49929161 [(1,54897693084599975935)] (.branch 49282931 [(1,24761847272788)] (.branch 49277009 [(1,3467561240161446526975)] (.branch 49217527 [(2,27707004532162165735423),(1,188667185)] .nil .nil) .nil) (.branch 49747297 [(1,721014362426)] .nil .nil)) (.branch 50138623 [(1,3462332352514936630760788)] (.branch 49938431 [(1,1757052337836462702591)] .nil .nil) (.branch 50142241 [(1,3149200160084)] .nil .nil))) (.branch 52003321 [(2,209029498230100),(1,184011750)] (.branch 50200573 [(1,1766275639504573300735)] (.branch 50200543 [(1,3532549167946821271551)] .nil .nil) (.branch 52000471 [(4,13377154722387284),(1,797340554)] .nil .nil)) (.branch 54199601 [(1,1702012003668)] (.branch 53109703 [(1,192436880776)] .nil .nil) (.branch 54663397 [(1,3352688348)] .nil .nil))))
private def B57 : Prices := (.branch 55400377 [(1,13917756577108)] (.branch 55230781 [(1,846871974)] (.branch 54919499 [(1,1684197968)] (.branch 54673361 [(1,1716889331028)] .nil .nil) (.branch 55193057 [(1,1692587080)] .nil .nil)) (.branch 55352057 [(1,1697463080)] (.branch 55346089 [(1,2263040082)] .nil .nil) (.branch 55352831 [(1,108639156308)] .nil .nil))) (.branch 55836601 [(1,3591000410117460)] (.branch 55627577 [(3,436713564500),(1,426478089)] (.branch 55622891 [(1,61158015425017020415)] .nil .nil) (.branch 55825241 [(1,1753061434708)] .nil .nil)) (.branch 56538241 [(1,3467678780)] (.branch 56528921 [(1,110947428948)] .nil .nil) (.branch 56983477 [(1,229047441118548)] .nil .nil))))
private def B58 : Prices := (.branch 54673337 [(1,1716888577364)] B56 B57)
private def B59 : Prices := (.branch 48892079 [(9,55047587191442213175295),(1,23989713428)] B55 B58)
private def B60 : Prices := (.branch 36823889 [(1,18068254868)] B52 B59)
private def B61 : Prices := (.branch 18410417 [(9,20728286785233861214207),(1,9033377940)] B45 B60)
private def B62 : Prices := (.branch 3608197 [(1,56653503828)] B30 B61)
private def B63 : Prices := (.branch 64056287 [(1,128738446628180)] (.branch 58180673 [(1,456757070164)] (.branch 57741311 [(1,7082934148)] (.branch 57525121 [(1,236773992002049364)] (.branch 57525031 [(1,947094486244480340)] .nil .nil) .nil) (.branch 57973339 [(1,2039755530607995650047)] .nil .nil)) (.branch 63216091 [(1,248144229204)] (.branch 60129403 [(1,921984178)] .nil .nil) (.branch 63831577 [(6,269036984334653150548),(1,3915003388)] .nil .nil))) (.branch 66576067 [(6,18739496908312073469951),(1,4083332108)] (.branch 64556537 [(9,518975337616724),(1,31675740820)] (.branch 64549721 [(1,32432533951828)] .nil .nil) (.branch 66572383 [(1,4046955556579130130)] .nil .nil)) (.branch 67108351 [(4,4214762354004),(1,1028994714)] (.branch 66584449 [(1,734095391760616)] .nil .nil) (.branch 70259977 [(1,309006646715097284607)] .nil .nil))))
private def B64 : Prices := (.branch 73641103 [(1,1184013829363028)] (.branch 73224517 [(1,1149722549588)] (.branch 73072451 [(1,8963553988)] (.branch 73066529 [(1,5141599887150867808255)] (.branch 71538631 [(1,2517041811829651668991)] .nil .nil) .nil) (.branch 73217041 [(1,73574730650964)] .nil .nil)) (.branch 73633297 [(1,295972080801108)] (.branch 73346437 [(1,18426189698388)] .nil .nil) (.branch 73633981 [(2,18064870004)] .nil .nil))) (.branch 73912529 [(1,2539615158557212671)] (.branch 73801051 [(1,1158774902100)] (.branch 73641809 [(1,37888805777528148)] .nil .nil) (.branch 73858247 [(1,10394624177107439190015)] .nil .nil)) (.branch 74439737 [(3,100183124903),(1,570704649)] (.branch 73924511 [(1,9068073348)] .nil .nil) (.branch 74448683 [(9,2451452383483745620),(5,36529487124),(1,2283092944)] .nil .nil))))
private def B65 : Prices := (.branch 70314521 [(1,9044227951777108)] B63 B64)
private def B66 : Prices := (.branch 81877849 [(1,1255460350)] (.branch 78005357 [(1,35330426307)] (.branch 76985287 [(1,20279823116208002388)] (.branch 76974319 [(4,5416586161960901410815),(1,1180272890)] (.branch 75211831 [(2,10585124189545397485567),(1,197699668)] .nil .nil) .nil) (.branch 77585041 [(1,76136786900)] .nil .nil)) (.branch 81299989 [(1,311649956)] (.branch 81298109 [(1,638244354388)] .nil .nil) (.branch 81875993 [(1,6886940667)] .nil .nil))) (.branch 84801583 [(1,1300290938)] (.branch 82009331 [(1,1442723408330092445695)] (.branch 81993427 [(1,80462883028)] .nil .nil) (.branch 83433733 [(1,21871652503551)] .nil .nil)) (.branch 85166203 [(1,85582268290388)] (.branch 84802853 [(1,372966891768315379711)] .nil .nil) (.branch 86081461 [(1,84474607060)] .nil .nil))))
private def B67 : Prices := (.branch 97778189 [(1,1720132091974070042623)] (.branch 94817447 [(1,11630940164)] (.branch 93014927 [(1,26972682546)] (.branch 86966071 [(1,85342704340)] .nil .nil) (.branch 93747281 [(1,105550054944649294905343)] .nil .nil)) (.branch 95383543 [(1,374412200788)] (.branch 94999577 [(1,1671250232724823212031)] .nil .nil) (.branch 95735921 [(1,210525516670689083391)] .nil .nil))) (.branch 98553971 [(1,2856791538450)] (.branch 98434321 [(1,24149220084)] (.branch 97795969 [(8,6142108431700),(2,23992611060),(1,257063688)] .nil .nil) (.branch 98435053 [(1,27707004250687189024767)] .nil .nil)) (.branch 99494467 [(1,437581293463502061567)] (.branch 98554111 [(2,5579678898),(1,377790757)] .nil .nil) (.branch 99502849 [(6,1562327399764),(1,6102841404)] .nil .nil))))
private def B68 : Prices := (.branch 86961047 [(1,22796316704767)] B66 B67)
private def B69 : Prices := (.branch 74620501 [(1,19561316614143)] B65 B68)
private def B70 : Prices := (.branch 105390569 [(1,51711639188)] (.branch 100278271 [(10,100768163779924),(1,97722479824)] (.branch 100266031 [(1,14111189370297456263167)] (.branch 99876737 [(1,7028200555252828602367)] (.branch 99856417 [(1,1644040173691163988)] .nil .nil) .nil) (.branch 100268101 [(8,1690437791815948391764),(1,24599107444)] .nil .nil)) (.branch 100663097 [(1,49199839387)] (.branch 100650623 [(7,50571167421780),(5,8230984279),(1,3086619104)] .nil .nil) (.branch 104006641 [(4,6532171756884),(1,1594768494)] .nil .nil))) (.branch 108492511 [(2,27255633270100)] (.branch 107555411 [(1,59129212512363347967)] (.branch 106220057 [(5,833898260820)] .nil .nil) (.branch 108491401 [(1,477150227652835016703)] .nil .nil)) (.branch 110377097 [(1,887330607289684)] (.branch 109843697 [(1,60387211044701863935)] .nil .nil) (.branch 110386043 [(1,781193534)] .nil .nil))))
private def B71 : Prices := (.branch 115040881 [(1,28900723512660)] (.branch 113946199 [(1,1747175050)] (.branch 111673343 [(4,982289113128940601343)] (.branch 111655097 [(1,219141737044)] (.branch 111246137 [(1,13646192804)] .nil .nil) .nil) (.branch 113072177 [(1,7956747096924543254527)] .nil .nil)) (.branch 115036219 [(1,112888876244)] (.branch 113967103 [(1,7157741892948)] .nil .nil) (.branch 115040791 [(1,7055835180)] .nil .nil))) (.branch 116369537 [(1,58469020489044)] (.branch 115462177 [(1,15869000772478828543)] (.branch 115066051 [(1,30311235456725243220)] .nil .nil) (.branch 115474369 [(4,453275389780),(1,1770606990)] .nil .nil)) (.branch 125441167 [(1,123099598548)] (.branch 116391677 [(1,892336189)] .nil .nil) (.branch 126432209 [(1,33143444996095)] .nil .nil))))
private def B72 : Prices := (.branch 110401087 [(6,119121383003265076385108),(1,6771266668)] B70 B71)
private def B73 : Prices := (.branch 140629529 [(1,3980897435)] (.branch 133152769 [(6,522669002580),(1,8166703164)] (.branch 128784899 [(1,933274443459)] (.branch 128104519 [(1,7857077164)] (.branch 127648057 [(1,2245608366952218099711)] .nil .nil) .nil) (.branch 128974553 [(1,271800623028864636244)] .nil .nil)) (.branch 140511911 [(3,1129586868180308),(1,1077257983)] (.branch 133168771 [(12,599738827452986913980415),(1,522731815764)] .nil .nil) (.branch 140621737 [(1,4831726092173705215)] .nil .nil))) (.branch 146691089 [(1,71976427668)] (.branch 146433451 [(1,154296728650289337684)] (.branch 141618233 [(1,72862763660432724)] .nil .nil) (.branch 146454241 [(1,2299526856020)] .nil .nil)) (.branch 146694017 [(1,1124654129)] (.branch 146692747 [(1,143954482388)] .nil .nil) (.branch 147283711 [(1,36133603764)] .nil .nil))))
private def B74 : Prices := (.branch 147848887 [(1,650246281640959541247)] (.branch 147822977 [(3,290127229524),(1,1133309489)] (.branch 147730423 [(1,39849816649489511175508)] (.branch 147707477 [(1,4638408664404)] .nil .nil) (.branch 147734401 [(14,593824531174740),(6,1590601422788),(1,8364039932)] .nil .nil)) (.branch 147847807 [(1,2600966127002910195711)] (.branch 147830369 [(1,297105139258708)] .nil .nil) (.branch 147848191 [(1,650243220600587812863)] .nil .nil))) (.branch 150399091 [(1,136238438123)] (.branch 148897663 [(1,612864318326003028)] (.branch 148879403 [(1,73050160404)] .nil .nil) (.branch 149240621 [(1,1199757689443668)] .nil .nil)) (.branch 153933463 [(1,604240153428)] (.branch 150423661 [(2,590463010644)] .nil .nil) (.branch 153970591 [(4,633744542353675604),(1,2360882394)] .nil .nil))))
private def B75 : Prices := (.branch 147593629 [(1,9052409244)] B73 B74)
private def B76 : Prices := (.branch 127640353 [(1,128263918671188)] B72 B75)
private def B77 : Prices := (.branch 99615751 [(4,400409628595540),(1,1527441514)] B69 B76)
private def B78 : Prices := (.branch 163755211 [(1,440772883367)] (.branch 162477323 [(1,83594792387564884)] (.branch 156008087 [(1,5360397052612182015)] (.branch 155188027 [(1,1365048321424926703615)] (.branch 155170303 [(1,38068447668)] .nil .nil) .nil) (.branch 156010643 [(1,1196081595)] .nil .nil)) (.branch 162729799 [(1,2555074817364)] (.branch 162580567 [(1,178759223866915028991)] .nil .nil) (.branch 163746127 [(1,160689532628)] .nil .nil))) (.branch 170938577 [(1,44810522329087)] (.branch 169603039 [(1,2600579930)] (.branch 169585259 [(1,83209833748)] .nil .nil) (.branch 170811161 [(1,5363925951828)] .nil .nil)) (.branch 189319789 [(1,2972573113684)] (.branch 187483799 [(1,376799439705428)] .nil .nil) (.branch 190751503 [(1,785135155920852308)] .nil .nil))))
private def B79 : Prices := (.branch 199005823 [(1,112030318788419860299775)] (.branch 197096191 [(1,178538826554)] (.branch 195591937 [(2,13763558977966773895167)] (.branch 191481343 [(2,3078668691002708)] (.branch 191460641 [(1,52628300260236591103)] .nil .nil) .nil) (.branch 196870111 [(1,193195202260)] .nil .nil)) (.branch 197130737 [(1,3467960600376840814591)] (.branch 197108221 [(1,543280896993805)] .nil .nil) (.branch 198989569 [(1,48818774260)] .nil .nil))) (.branch 200801921 [(1,6305715791188)] (.branch 200548351 [(1,201528096544084)] (.branch 199753471 [(2,3136395832660)] .nil .nil) (.branch 200555743 [(4,225805692360453240389631),(1,3075188058)] .nil .nil)) (.branch 206390113 [(1,12962399843668)] (.branch 201325001 [(3,106067940206559188308),(1,1543491673)] .nil .nil) (.branch 208001813 [(1,6378722264)] .nil .nil))))
private def B80 : Prices := (.branch 190763257 [(1,47923799774548)] B78 B79)
private def B81 : Prices := (.branch 221387681 [(7,116637949554893083988),(1,27156888868)] (.branch 219687161 [(1,1684268233)] (.branch 218653517 [(1,109860856157524)] (.branch 216984961 [(1,3327102734)] (.branch 216804121 [(1,3655139330501907928404)] .nil .nil) .nil) (.branch 219677869 [(1,842098496)] .nil .nil)) (.branch 220754123 [(1,26890970640)] (.branch 220570579 [(2,865813046100)] .nil .nil) (.branch 220913327 [(1,6774675360)] .nil .nil))) (.branch 221601791 [(1,28503601870886228)] (.branch 221403263 [(1,27158800260)] (.branch 221400859 [(2,933159139002029528404),(1,848703291)] .nil .nil) (.branch 221597177 [(1,18639488258)] .nil .nil)) (.branch 223229323 [(1,58518227648511)] (.branch 222510307 [(1,13647298828)] .nil .nil) (.branch 223318217 [(1,109574805140)] .nil .nil))))
private def B82 : Prices := (.branch 231892579 [(1,59654515595760980)] (.branch 227906383 [(1,894608522068)] (.branch 226153471 [(2,14203644130644)] (.branch 226147409 [(1,454504428950868)] .nil .nil) (.branch 227898193 [(1,58626957219550548)] .nil .nil)) (.branch 230129041 [(1,882161322)] (.branch 227932469 [(1,6989929048)] .nil .nil) (.branch 230700961 [(1,14149658940)] .nil .nil))) (.branch 240474901 [(1,921820452)] (.branch 232783169 [(1,7138683848)] (.branch 232175263 [(1,911365299028)] .nil .nil) (.branch 232783871 [(7,29941900518970708),(1,26358296776)] .nil .nil)) (.branch 250879991 [(1,1923413263)] (.branch 245600431 [(1,941468317)] .nil .nil) (.branch 252864371 [(1,31018029508)] .nil .nil))))
private def B83 : Prices := (.branch 226129361 [(1,1733658433)] B81 B82)
private def B84 : Prices := (.branch 208001837 [(1,1594680749)] B80 B83)
private def B85 : Prices := (.branch 281256991 [(3,1236981327991159128063)] (.branch 256181987 [(1,116030733803)] (.branch 255311743 [(8,4304346195422619194708),(1,62636480948)] (.branch 255295627 [(2,143718661328314642202623),(1,978633235)] (.branch 255265123 [(1,62625043508)] .nil .nil) .nil) (.branch 255327769 [(6,4105202084173140),(1,15660103164)] .nil .nil)) (.branch 266305411 [(2,45875383148776),(1,1020837407)] (.branch 258226361 [(1,1827448092)] .nil .nil) (.branch 281238929 [(1,521746845995952)] .nil .nil))) (.branch 286194317 [(1,75024123035647)] (.branch 283220207 [(1,23161119149)] (.branch 281257597 [(1,77311499575459053567)] .nil .nil) (.branch 286143181 [(1,70200460404)] .nil .nil)) (.branch 294566249 [(1,37000662914388)] (.branch 292904671 [(1,1177342431810900)] .nil .nil) (.branch 294928001 [(1,162138383228115877887)] .nil .nil))))
private def B86 : Prices := (.branch 307945471 [(1,51805226663)] (.branch 297793241 [(3,2510274672169938408788),(1,2283081513)] (.branch 295697539 [(1,77515335663615)] (.branch 295460863 [(1,1216119962839897428)] (.branch 295179067 [(1,162276408221285482495)] .nil .nil) .nil) (.branch 297758947 [(6,4902315601249523028),(1,18262548748)] .nil .nil)) (.branch 300834047 [(1,36902309764)] (.branch 297793303 [(4,5238835189157145346047),(1,4566163978)] .nil .nil) (.branch 300847321 [(3,50611115028)] .nil .nil))) (.branch 326862763 [(1,1283045299028)] (.branch 312019511 [(1,81794042691583)] (.branch 310377607 [(1,87363529701834140680191)] .nil .nil) (.branch 325188893 [(1,9972459384)] .nil .nil)) (.branch 340593161 [(1,668470843988)] (.branch 328039951 [(1,85993704914943)] .nil .nil) (.branch 341599673 [(1,10475723304)] .nil .nil))))
private def B87 : Prices := (.branch 295169239 [(1,72414853300)] B85 B86)
private def B88 : Prices := (.branch 374944709 [(1,2943565928788)] (.branch 344284111 [(4,88567309732762964),(1,3619901508)] (.branch 341636059 [(1,3678268553858)] (.branch 341635969 [(1,335258764244)] (.branch 341626937 [(1,10727996826964)] .nil .nil) .nil) (.branch 341901311 [(1,671038306388)] .nil .nil)) (.branch 360758399 [(1,99164513629588422655)] (.branch 347873467 [(1,341379828948)] .nil .nil) (.branch 372059581 [(1,373877216073044)] .nil .nil))) (.branch 382840351 [(1,98485927354389844)] (.branch 381526027 [(2,95847477204308),(1,1462516435)] (.branch 375012889 [(1,94211237991764)] .nil .nil) (.branch 381558169 [(1,1462639646)] .nil .nil)) (.branch 382937441 [(1,788087230556362068)] (.branch 382889893 [(1,13155996547231514623)] .nil .nil) (.branch 382967791 [(3,1503276235604)] .nil .nil))))
private def B89 : Prices := (.branch 401603459 [(1,50445678220628)] (.branch 398011903 [(1,419384602202513691988)] (.branch 391112629 [(1,95952964980)] (.branch 382991897 [(1,187921357460)] .nil .nil) (.branch 391183873 [(2,412189916255202137428)] .nil .nil)) (.branch 399456529 [(1,98000001780)] (.branch 399450497 [(1,12249815240)] .nil .nil) (.branch 401208331 [(1,24607444300)] .nil .nil))) (.branch 412718377 [(1,108191646220287)] (.branch 402650111 [(1,790267951188)] (.branch 402603647 [(1,3160707031380)] .nil .nil) (.branch 402651967 [(1,395135796948)] .nil .nil)) (.branch 416026081 [(4,7318808216281280413695),(1,4374217079)] (.branch 416003767 [(1,428068950087390548)] .nil .nil) (.branch 424683499 [(1,26672388715860)] .nil .nil))))
private def B90 : Prices := (.branch 382967807 [(7,12026210387284),(3,46977384324)] B88 B89)
private def B91 : Prices := (.branch 341622251 [(2,171645594785108)] B87 B90)
private def B92 : Prices := (.branch 253317121 [(1,994354138964)] B84 B91)
private def B93 : Prices := (.branch 153976831 [(1,106099926270887)] B77 B92)
private def B94 : Prices := (.branch 442728613 [(1,486785257942640754687)] (.branch 439313447 [(1,147810147195)] (.branch 433970129 [(1,3144881377909)] (.branch 433591121 [(3,30511262671355556921343),(1,3324198593)] (.branch 433565809 [(1,446140336638874964)] .nil .nil) .nil) (.branch 437383927 [(3,115217712618677818708),(1,1676638385)] .nil .nil)) (.branch 441140671 [(1,108226511284)] (.branch 439370597 [(1,115178365779967)] .nil .nil) (.branch 441613531 [(1,115766337470463)] .nil .nil))) (.branch 442806491 [(1,121717721427297173503)] (.branch 442800571 [(1,1697402187)] (.branch 442756537 [(1,1697233390)] .nil .nil) (.branch 442803289 [(1,6789650430)] .nil .nil)) (.branch 443141291 [(1,116166830587903)] (.branch 442815487 [(2,1994263662247084715671551)] .nil .nil) (.branch 444983057 [(3,873353413204),(1,3411536769)] .nil .nil))))
private def B95 : Prices := (.branch 501694591 [(1,123082406324)] (.branch 463824859 [(2,28447924684),(1,1777995291)] (.branch 461897857 [(1,1015724129232632152063)] (.branch 460199923 [(1,15812348951253745663)] (.branch 455811029 [(1,119488126386175)] .nil .nil) .nil) (.branch 463768027 [(1,29826156057679188)] .nil .nil)) (.branch 465534463 [(1,7848528513050659345748)] (.branch 465400591 [(1,29229639251284)] .nil .nil) (.branch 465567743 [(1,57109643140)] .nil .nil))) (.branch 510593689 [(1,280701849062271352831)] (.branch 506605159 [(1,8145281505121620)] (.branch 501777979 [(1,7693929010)] .nil .nil) (.branch 510591253 [(1,32067853841748)] .nil .nil)) (.branch 512165629 [(1,31412825244)] (.branch 510655051 [(6,501122823380),(1,31320176460)] .nil .nil) (.branch 532610821 [(2,32666797020)] .nil .nil))))
private def B96 : Prices := (.branch 452288567 [(3,887691694164),(1,3467545679)] B94 B95)
private def B97 : Prices := (.branch 572278991 [(1,10067638478982669664255)] (.branch 562476401 [(1,19326541976534253567)] (.branch 562047517 [(1,2154515480)] (.branch 558119407 [(1,2139457725)] (.branch 536866807 [(1,134872395076948)] .nil .nil) .nil) (.branch 562047643 [(1,35299589567828)] .nil .nil)) (.branch 566405837 [(1,69479116004)] (.branch 562483921 [(1,2156188362)] .nil .nil) (.branch 566509081 [(6,8894947917140),(1,32073129507)] .nil .nil))) (.branch 585735841 [(1,2245320722)] (.branch 584526263 [(1,71701888260)] (.branch 572284901 [(1,64800259558)] .nil .nil) (.branch 585242543 [(1,18819252732908884)] .nil .nil)) (.branch 586775687 [(1,17994454400)] (.branch 586744063 [(1,2303166028628)] .nil .nil) (.branch 589110737 [(1,4849571752513459540)] .nil .nil))))
private def B98 : Prices := (.branch 620677663 [(4,10919076921109337079807),(2,9517057498)] (.branch 591291907 [(1,580254458068)] (.branch 590609681 [(1,154824784216063)] (.branch 590349943 [(1,593233999254868)] .nil .nil) (.branch 590938111 [(8,2432307366508975444),(6,144976816564),(2,33456188437),(1,2265262757)] .nil .nil)) (.branch 615778171 [(1,9900583241995604)] (.branch 591395171 [(3,1300491734250151739391)] .nil .nil) (.branch 615902629 [(1,9443840310)] .nil .nil))) (.branch 654999353 [(1,20086646824)] (.branch 624011119 [(1,156764905330004)] (.branch 620755771 [(1,38073020620)] .nil .nil) (.branch 624029011 [(1,163585461059583)] .nil .nil)) (.branch 683244431 [(1,1502470392995393830911)] (.branch 681185429 [(1,178568673099775)] .nil .nil) (.branch 683244857 [(3,1502471329779300696063),(1,5238210569)] .nil .nil))))
private def B99 : Prices := (.branch 589182929 [(1,4625478781268)] B97 B98)
private def B100 : Prices := (.branch 532672417 [(1,4685436130296370036735)] B96 B99)
private def B101 : Prices := (.branch 765883073 [(1,93948323620)] (.branch 759870337 [(1,745686090708)] (.branch 683764699 [(1,179244813254655)] (.branch 683638933 [(1,23489654876058681343)] (.branch 683271811 [(1,167629350964)] .nil .nil) .nil) (.branch 757093609 [(1,11608768670)] .nil .nil)) (.branch 759943489 [(1,3203005693331290543444)] (.branch 759936161 [(1,93218835748)] .nil .nil) (.branch 763054489 [(1,187202701300)] .nil .nil))) (.branch 782362799 [(1,383879346708)] (.branch 765968383 [(1,12315366301979988)] (.branch 765935551 [(1,46977380460)] .nil .nil) (.branch 781328257 [(1,205821131090348561748)] .nil .nil)) (.branch 788527601 [(3,221950788127184446816255),(1,6045378273)] (.branch 787478323 [(1,12074667618)] .nil .nil) (.branch 795955609 [(1,3276161505150981460)] .nil .nil))))
private def B102 : Prices := (.branch 805300211 [(1,1770873891689932521471)] (.branch 802285591 [(1,787309593300)] (.branch 802120057 [(1,28222090545403132903423)] (.branch 799014911 [(1,1568199931988)] (.branch 798916487 [(1,4200018101)] .nil .nil) .nil) (.branch 802224127 [(1,28225752183006417649663)] .nil .nil)) (.branch 805203967 [(1,186724074641564)] (.branch 802321771 [(1,787345097940)] .nil .nil) (.branch 805300007 [(1,1580535480404)] .nil .nil))) (.branch 849591467 [(1,104216553284)] (.branch 832053127 [(1,816521468628)] (.branch 805304831 [(1,98784059268)] .nil .nil) (.branch 832060441 [(1,816528646100)] .nil .nil)) (.branch 874636783 [(1,3169145463570)] (.branch 867916241 [(1,6977250409141588)] .nil .nil) (.branch 874659553 [(1,225006734456214868)] .nil .nil))))
private def B103 : Prices := (.branch 796926007 [(1,200204814046548)] B101 B102)
private def B104 : Prices := (.branch 911735093 [(1,1227039137732)] (.branch 886402553 [(1,232365110853631)] (.branch 885630973 [(1,3208981642475)] (.branch 883082791 [(1,54162411180)] (.branch 878539261 [(4,226004791842919764),(1,13470935334)] .nil .nil) .nil) (.branch 886202257 [(1,3897558744531340361727)] .nil .nil)) (.branch 890042297 [(1,4679079503)] (.branch 889933241 [(1,27946276922708)] .nil .nil) (.branch 911620319 [(1,238975796903935)] .nil .nil))) (.branch 974802089 [(1,255538518818815)] (.branch 931135487 [(1,7310034329940)] (.branch 930084251 [(1,1914118190272959828)] .nil .nil) (.branch 962035871 [(1,252191931367423)] .nil .nil)) (.branch 1011458047 [(1,15881239948628)] (.branch 1003555961 [(1,263076173840383)] .nil .nil) (.branch 1013148469 [(1,174531092054951)] .nil .nil))))
private def B105 : Prices := (.branch 1171620217 [(1,71859373308)] (.branch 1125010001 [(1,8625076673)] (.branch 1073733343 [(1,67436180518228)] (.branch 1073602561 [(2,4315389869512020),(1,4115476482)] .nil .nil) (.branch 1116188903 [(1,2243283715708244)] .nil .nil)) (.branch 1144645363 [(1,4493114598228)] (.branch 1125029413 [(1,289414542513231188)] .nil .nil) (.branch 1171618561 [(1,294335577052500)] .nil .nil))) (.branch 1181876221 [(1,4639258126164)] (.branch 1181723761 [(1,309781793603583)] (.branch 1180843903 [(1,4278651631299)] .nil .nil) (.branch 1181867207 [(1,144975710724)] .nil .nil)) (.branch 1191032383 [(1,2619107908332516540415)] (.branch 1182728191 [(1,4868121446218814804)] .nil .nil) (.branch 1191172963 [(1,5238834094043564081151)] .nil .nil))))
private def B106 : Prices := (.branch 1021186891 [(4,8982454886295381475327),(1,15658198994)] B104 B105)
private def B107 : Prices := (.branch 874664407 [(1,3352880225)] B103 B106)
private def B108 : Prices := (.branch 683253211 [(1,670499151060)] B100 B107)
private def B109 : Prices := (.branch 1241286619 [(2,5459236283973030117375),(1,4758265371)] (.branch 1231764607 [(1,693421828136670681104383)] (.branch 1231659589 [(1,302167152500)] (.branch 1231539961 [(1,309389111055700)] (.branch 1191179993 [(1,2337889266260)] .nil .nil) .nil) (.branch 1231674187 [(1,322875998076927)] .nil .nil)) (.branch 1231764991 [(1,19340352712020)] (.branch 1231764727 [(1,346710947845332545830911)] .nil .nil) (.branch 1238278829 [(1,607582145428)] .nil .nil))) (.branch 1356844241 [(1,355688576712703)] (.branch 1310052889 [(1,321399642100)] (.branch 1241504179 [(1,10920386245943971807231)] .nil .nil) (.branch 1312160617 [(1,1287666952148)] .nil .nil)) (.branch 1362705163 [(1,334316999988)] (.branch 1362483893 [(1,668525430164)] .nil .nil) (.branch 1366041041 [(2,1501978008598731554815)] .nil .nil))))
private def B110 : Prices := (.branch 1527866401 [(1,93709139260)] (.branch 1499778349 [(1,22996601350)] (.branch 1377301949 [(1,42237259768)] (.branch 1377128567 [(1,11070850392741204)] (.branch 1367603509 [(1,21473198562644)] .nil .nil) .nil) (.branch 1391496833 [(1,42672569544)] .nil .nil)) (.branch 1514186731 [(1,5804382467)] (.branch 1505252123 [(1,7913325445)] .nil .nil) (.branch 1519883041 [(1,23864190254420)] .nil .nil))) (.branch 1531871227 [(2,1576299446853260628),(1,5872173035)] (.branch 1531741573 [(1,1613994017333842367828)] (.branch 1531574357 [(1,8051705189)] .nil .nil) (.branch 1531774249 [(1,1539257476797780)] .nil .nil)) (.branch 1564725551 [(1,410183414841343)] (.branch 1564540559 [(1,12879330190493570388)] .nil .nil) (.branch 1574961151 [(1,386390469044)] .nil .nil))))
private def B111 : Prices := (.branch 1367325269 [(1,38705822998)] B109 B110)
private def B112 : Prices := (.branch 1604640481 [(1,3713296545114605)] (.branch 1592047489 [(1,1562329269204)] (.branch 1577046271 [(2,89285081187),(1,5580317573)] (.branch 1577045849 [(1,3169500487308628)] (.branch 1576865791 [(6,1661541344619753985364),(1,66318469837)] .nil .nil) .nil) (.branch 1591852417 [(1,3500520484389659869183)] .nil .nil)) (.branch 1604445943 [(1,1612284196246868)] (.branch 1604381431 [(1,393608244404)] .nil .nil) (.branch 1604452351 [(1,403072658888020)] .nil .nil))) (.branch 1610283007 [(1,113313592973222528155647)] (.branch 1606107907 [(1,98507951628)] (.branch 1604842507 [(1,112930751820523947163647)] .nil .nil) (.branch 1606405793 [(1,788209775764)] .nil .nil)) (.branch 1663999489 [(1,27396156312293561684)] (.branch 1610407423 [(1,395086621108)] .nil .nil) (.branch 1699483193 [(1,13342076053844)] .nil .nil))))
private def B113 : Prices := (.branch 1767404497 [(1,1734412946388)] (.branch 1749535661 [(1,50713924785072)] (.branch 1749212323 [(1,6866241438548)] (.branch 1720824727 [(1,110670817881576788)] .nil .nil) (.branch 1749325477 [(1,107291962588)] .nil .nil)) (.branch 1757191939 [(1,460637323657215)] (.branch 1749545719 [(2,107305470764),(1,6706591921)] .nil .nil) (.branch 1757416379 [(1,3532003887633748)] .nil .nil))) (.branch 1786771967 [(1,14364007549195604)] (.branch 1771214617 [(1,464313284558847)] (.branch 1767822391 [(1,6776652497)] .nil .nil) (.branch 1786547201 [(1,202292113835)] .nil .nil)) (.branch 1823249333 [(1,4009367683936672546815)] (.branch 1809006923 [(1,124314009160361443327)] .nil .nil) (.branch 1823468447 [(1,3578860738644)] .nil .nil))))
private def B114 : Prices := (.branch 1720817909 [(1,3458449356182868)] B112 B113)
private def B115 : Prices := (.branch 1576769489 [(1,13869411099823373811711)] B111 B114)
private def B116 : Prices := (.branch 2022914357 [(1,530294861201407)] (.branch 1949637737 [(1,511085834928127)] (.branch 1855129051 [(1,1820499975380)] (.branch 1847721947 [(1,484369222074367)] (.branch 1847378957 [(1,484279309303807)] .nil .nil) .nil) (.branch 1861774433 [(1,913510655124)] .nil .nil)) (.branch 2007094157 [(1,526147690692607)] (.branch 2007058601 [(1,3939187014228)] .nil .nil) (.branch 2022913469 [(1,69506777535943278591)] .nil .nil))) (.branch 2049589067 [(1,537287476379647)] (.branch 2042609977 [(2,8983493682891071684607),(1,7227696840)] (.branch 2042479393 [(1,32839321370580308)] .nil .nil) (.branch 2042610463 [(1,8017926937428)] .nil .nil)) (.branch 2130434143 [(1,548055558126916948)] (.branch 2065954237 [(1,541577507504127)] .nil .nil) (.branch 2130702241 [(1,8564445726725460)] .nil .nil))))
private def B117 : Prices := (.branch 2289233131 [(1,35101574674)] (.branch 2241451103 [(1,68737833824)] (.branch 2147477503 [(1,134873040401748)] (.branch 2147205121 [(1,526780989684)] .nil .nil) (.branch 2147483647 [(1,618970019354459761297850367)] .nil .nil)) (.branch 2248174993 [(1,2259158077232468)] (.branch 2241879461 [(1,17187742533)] .nil .nil) (.branch 2250077821 [(1,589844400308223)] .nil .nil))) (.branch 2356515281 [(3,303107538387555668),(1,16676877372)] (.branch 2343239947 [(1,5152839136791435935743)] (.branch 2342794969 [(1,614149644353535)] .nil .nil) (.branch 2347106257 [(1,36852697709908)] .nil .nil)) (.branch 2357113867 [(1,144569650508)] (.branch 2356685327 [(3,4625387735124),(1,18067920839)] .nil .nil) (.branch 2359425521 [(1,4630765822548)] .nil .nil))))
private def B118 : Prices := (.branch 2147074051 [(2,138084046299551060),(1,8198425428)] B116 B117)
private def B119 : Prices := (.branch 2463624613 [(1,604409238388)] (.branch 2382346423 [(1,5238835186958122090495)] (.branch 2381928377 [(1,4674931427924)] (.branch 2363734343 [(1,619638775611391)] (.branch 2363454887 [(1,72479283200)] .nil .nil) .nil) (.branch 2382345857 [(1,73058606280)] .nil .nil)) (.branch 2463057067 [(1,2417080001748)] (.branch 2406775531 [(1,34882693726837)] .nil .nil) (.branch 2463178171 [(1,37768731954)] .nil .nil))) (.branch 2594108731 [(1,109100801485)] (.branch 2483008987 [(1,10920389012315227291647)] (.branch 2482573237 [(1,2436231869908)] .nil .nil) (.branch 2496158921 [(1,78386046543188)] .nil .nil)) (.branch 2599619149 [(1,637773231220)] (.branch 2599533437 [(1,20408070502740)] .nil .nil) (.branch 2601533969 [(1,89388026530304622591)] .nil .nil))))
private def B120 : Prices := (.branch 2972503999 [(1,11668069030740)] (.branch 2724746933 [(1,14324383875)] (.branch 2620105291 [(1,642799164724)] (.branch 2614899043 [(1,641521898548)] .nil .nil) (.branch 2624320247 [(1,80479154240)] .nil .nil)) (.branch 2754248323 [(1,722009672384511)] (.branch 2732755139 [(1,343263194846548)] .nil .nil) (.branch 2782911211 [(1,2730963535060)] .nil .nil))) (.branch 3063260341 [(1,11742497972)] (.branch 3039791393 [(1,381830223402324)] (.branch 3000084119 [(1,105556075940691740459007)] .nil .nil) (.branch 3052207729 [(1,13423751553693113122815)] .nil .nil)) (.branch 3063857023 [(1,192426561615188)] (.branch 3063742453 [(1,12610395570710074708)] .nil .nil) (.branch 3128902001 [(1,430033016533886697471)] .nil .nil))))
private def B121 : Prices := (.branch 2614496119 [(1,40088940490)] B119 B120)
private def B122 : Prices := (.branch 2363303251 [(1,579797064244)] B118 B121)
private def B123 : Prices := (.branch 1847272351 [(1,484251363180543)] B115 B122)
private def B124 : Prices := (.branch 1191178927 [(1,5020574477159916459348)] B108 B123)
private def B125 : Prices := (.branch 430203737 [(3,216152712828244)] B93 B124)
private def B126 : Prices := (.branch 57520459 [(1,38706338580)] B62 B125)
private def B127 : Prices := (.branch 3209681953 [(1,49215123278)] (.branch 3154110403 [(1,773808418868)] (.branch 3154092497 [(1,1547608051860)] (.branch 3153719551 [(1,50706024355943764)] (.branch 3153539071 [(1,48354265754)] .nil .nil) .nil) (.branch 3154092541 [(1,48362752294)] .nil .nil)) (.branch 3209166847 [(6,1806600327039868693643263),(2,196828899948)] (.branch 3187736449 [(1,219059580747554750463)] .nil .nil) (.branch 3209296267 [(1,110270580079519072255)] .nil .nil))) (.branch 3386021879 [(1,425320465569108)] (.branch 3302218919 [(1,1620288749588)] (.branch 3220545541 [(1,182332424474)] .nil .nil) (.branch 3362315657 [(1,231056572570300055551)] .nil .nil)) (.branch 3441552299 [(1,432295678645588)] (.branch 3386668973 [(1,27225711838582100)] .nil .nil) (.branch 3471337609 [(1,212908706684)] .nil .nil))))
private def B128 : Prices := (.branch 3646502143 [(1,55913032858)] (.branch 3559842233 [(1,109168495144)] (.branch 3514783991 [(1,397981694979)] (.branch 3499088101 [(1,3847288053662142693375)] (.branch 3499065343 [(1,15389052123906071068671)] .nil .nil) .nil) (.branch 3545625497 [(1,1739720243860)] .nil .nil)) (.branch 3618450853 [(1,887726609268)] (.branch 3560099111 [(1,933258621353983)] .nil .nil) (.branch 3646493953 [(1,14313704263508)] .nil .nil))) (.branch 3695439269 [(1,968737231732735)] (.branch 3681596323 [(1,965108386496511)] (.branch 3646788433 [(1,955983706980351)] .nil .nil) (.branch 3691217281 [(1,905578639604)] .nil .nil)) (.branch 3710296027 [(1,3641037167828)] (.branch 3709843147 [(1,3640592741588)] .nil .nil) (.branch 3723810977 [(1,19576606277)] .nil .nil))))
private def B129 : Prices := (.branch 3498667639 [(1,1923412875402052370431)] B127 B128)
private def B130 : Prices := (.branch 4116107069 [(1,1079012771495935)] (.branch 4084987903 [(1,16034939181908)] (.branch 4045828667 [(1,31762452255060)] (.branch 4014181837 [(1,1052293683478527)] (.branch 4014052033 [(1,16521879614253258068)] .nil .nil) .nil) (.branch 4084475713 [(1,140341516869130256383)] .nil .nil)) (.branch 4087405337 [(1,8214747349079380)] (.branch 4085219953 [(1,62640039278)] .nil .nil) (.branch 4097297779 [(1,251300930444)] .nil .nil))) (.branch 4294148101 [(1,180599600132)] (.branch 4261379209 [(2,16727333855060)] (.branch 4260632449 [(1,4384201788133561684)] .nil .nil) (.branch 4261412863 [(1,1199481086367414907568127)] .nil .nil)) (.branch 4496669209 [(1,40858623922)] (.branch 4294434817 [(1,151096992512563157663743)] .nil .nil) (.branch 4685886241 [(1,17962563922)] .nil .nil))))
private def B131 : Prices := (.branch 4723405627 [(1,4635235388628)] (.branch 4713457687 [(2,289092071468),(1,18068254465)] (.branch 4712503457 [(1,36129193169)] (.branch 4686482329 [(1,287437582844)] .nil .nil) (.branch 4713078737 [(1,148003240551764)] .nil .nil)) (.branch 4722978109 [(1,4634815850964)] (.branch 4722693061 [(1,18103656732)] .nil .nil) (.branch 4723269631 [(2,72423467674)] .nil .nil))) (.branch 4764692921 [(1,1309708817355373543423)] (.branch 4727500831 [(4,4639254148820),(1,72488346074)] (.branch 4727337757 [(1,4639094118868)] .nil .nil) (.branch 4730556421 [(1,290140793820)] .nil .nil)) (.branch 4926104737 [(1,77346412510548)] (.branch 4781458049 [(1,1253430538797055)] .nil .nil) (.branch 4926724939 [(1,302172462924)] .nil .nil))))
private def B132 : Prices := (.branch 4686479407 [(2,659563340970146970730495),(1,17964837725)] B130 B131)
private def B133 : Prices := (.branch 3848171671 [(1,15105356532564)] B129 B132)
private def B134 : Prices := (.branch 5229850123 [(1,20528905016148)] (.branch 5079242801 [(1,159501768598868)] (.branch 4992330991 [(1,1308709615304703)] (.branch 4966041727 [(1,81761116097472714068)] (.branch 4965146623 [(1,4989403019302228)] .nil .nil) .nil) (.branch 4992342679 [(1,4899152282324)] .nil .nil)) (.branch 5203004269 [(1,1276470380660)] (.branch 5198409911 [(1,10202745851988)] .nil .nil) (.branch 5228568439 [(1,1370637844873215)] .nil .nil))) (.branch 5466172837 [(1,1373219228341588)] (.branch 5408104397 [(1,10614306229844)] (.branch 5239830499 [(1,345075142990088197460)] .nil .nil) (.branch 5465955377 [(1,99331929813)] .nil .nil)) (.branch 5508537911 [(1,378543842824338538495)] (.branch 5469643841 [(1,171761402324308)] .nil .nil) (.branch 5509213531 [(1,86501998054740)] .nil .nil))))
private def B135 : Prices := (.branch 6258932237 [(1,47985147149)] (.branch 6105541003 [(1,93618295378)] (.branch 6104189977 [(1,6711627857865214001151)] (.branch 5999458679 [(1,412279661120133791743)] (.branch 5999096591 [(1,735889181828)] .nil .nil) .nil) (.branch 6104938009 [(1,1600372869431295)] .nil .nil)) (.branch 6126347369 [(1,187874652648)] (.branch 6126281047 [(1,346841757736)] .nil .nil) (.branch 6174591041 [(1,1618631993851903)] .nil .nil))) (.branch 6417001411 [(1,220486489589046837247)] (.branch 6367605121 [(1,390546447420)] (.branch 6307454977 [(2,25353075988190548),(1,24178577410)] .nil .nil) (.branch 6391939457 [(1,2150613687016)] .nil .nil)) (.branch 6417797167 [(1,28225770439297485242367)] (.branch 6417542017 [(1,24600577730)] .nil .nil) (.branch 6417809407 [(1,105663079140933588308)] .nil .nil))))
private def B136 : Prices := (.branch 5565834049 [(1,349564062725460)] B134 B135)
private def B137 : Prices := (.branch 6998190161 [(7,219761832895828),(1,858444659748)] (.branch 6798083161 [(1,104237275134)] (.branch 6440329381 [(1,101121758387540)] (.branch 6418589473 [(1,441082109967758000127)] (.branch 6418333693 [(2,1574631199348)] .nil .nil) .nil) (.branch 6441656321 [(1,221333625846133424127)] .nil .nil)) (.branch 6997268233 [(1,107291446238)] (.branch 6943516847 [(1,13627809065044)] .nil .nil) (.branch 6997331941 [(1,429169692380)] .nil .nil))) (.branch 7084043717 [(1,868976029284)] (.branch 7057892671 [(1,19453365474730216)] (.branch 7029649043 [(1,1842780318728191)] .nil .nil) (.branch 7058366599 [(1,6926610422484)] .nil .nil)) (.branch 7120332823 [(1,7502685035335127487828)] (.branch 7084809691 [(1,111240958561620)] .nil .nil) (.branch 7236131659 [(1,248631590599641792511)] .nil .nil))))
private def B138 : Prices := (.branch 7798442837 [(1,956608988004)] (.branch 7419678103 [(1,1945024096632831)] (.branch 7361807137 [(1,451524171068)] (.branch 7292714353 [(1,1789145921268)] .nil .nil) (.branch 7362249787 [(1,1929969608163327)] .nil .nil)) (.branch 7447607747 [(1,57098326059)] (.branch 7420562491 [(1,1820511331124)] .nil .nil) (.branch 7448545409 [(1,3654752947348)] .nil .nil))) (.branch 8169689621 [(1,16034377496148)] (.branch 8168935843 [(1,280682498310457524223)] (.branch 8167902551 [(1,2141166646329343)] .nil .nil) (.branch 8169495127 [(1,35929819540783479390207)] .nil .nil)) (.branch 8170488121 [(1,501123271420)] (.branch 8169964321 [(1,2004364580084)] .nil .nil) (.branch 8170488607 [(1,128287565114708)] .nil .nil))))
private def B139 : Prices := (.branch 7236911057 [(1,55482984769)] B137 B138)
private def B140 : Prices := (.branch 6418315333 [(1,1651115761367078228)] B136 B139)
private def B141 : Prices := (.branch 4927244527 [(1,346724009621258059644927)] B133 B140)
private def B142 : Prices := (.branch 8999821849 [(1,2359249298784255)] (.branch 8588877823 [(1,37774284143743668846591)] (.branch 8588345347 [(1,18885971144764811116543)] (.branch 8522760577 [(1,18741748710324781973503)] (.branch 8522758417 [(1,8769940411173393748)] .nil .nil) .nil) (.branch 8588861443 [(1,37774212103741816963071)] .nil .nil)) (.branch 8998650127 [(1,551917207788)] (.branch 8967514783 [(1,519884081647299)] .nil .nil) (.branch 8999665573 [(1,9043631939212628)] .nil .nil))) (.branch 9426145327 [(1,10364156392142905802751)] (.branch 9063012047 [(1,71150686576980)] (.branch 9062465063 [(1,4662649971535074644)] .nil .nil) (.branch 9426119921 [(1,18500331364948)] .nil .nil)) (.branch 9445694107 [(1,33423225300)] (.branch 9426738247 [(1,2471162871021567)] .nil .nil) (.branch 9445721953 [(1,324552535001953992703)] .nil .nil))))
private def B143 : Prices := (.branch 10398043783 [(1,357274063922888966143)] (.branch 9461186561 [(1,2480193289846783)] (.branch 9446680183 [(1,20773469410179223126015)] (.branch 9446539261 [(2,397294451204)] (.branch 9446534491 [(1,2476352337608703)] .nil .nil) .nil) (.branch 9453557437 [(1,36238636840)] .nil .nil)) (.branch 9528287233 [(1,598427255764308)] (.branch 9461807489 [(1,290162096328)] .nil .nil) (.branch 9854048851 [(1,37773853927)] .nil .nil))) (.branch 10415284177 [(1,1431465757400360812543)] (.branch 10405953361 [(1,2552927224564)] (.branch 10405840373 [(1,5105799009684)] .nil .nil) (.branch 10415067319 [(1,638790795564)] .nil .nil)) (.branch 10854858323 [(1,3550744766989)] (.branch 10495428641 [(1,2751313645666303)] .nil .nil) (.branch 10931182411 [(1,686536555050324)] .nil .nil))))
private def B144 : Prices := (.branch 9445938199 [(1,2317403504820)] B142 B143)
private def B145 : Prices := (.branch 11999657983 [(1,47102657469268)] (.branch 11997460781 [(1,3145062358974463)] (.branch 10940841937 [(1,12029582927390794842111)] (.branch 10940057729 [(1,324731182011827435)] (.branch 10932355001 [(1,359981488514604029268)] .nil .nil) .nil) (.branch 11130999809 [(1,5461610572948)] .nil .nil)) (.branch 11999642401 [(1,183994516814)] (.branch 11998894469 [(1,94199320844628)] .nil .nil) (.branch 11999651921 [(1,1471957302308)] .nil .nil))) (.branch 12254954273 [(1,1539352976201044)] (.branch 12223839769 [(1,46858052446)] (.branch 12209077921 [(2,804043052570163631444),(1,46801465362)] .nil .nil) (.branch 12254745287 [(1,3212507948515327)] .nil .nil)) (.branch 12517884031 [(1,3071054215604)] (.branch 12255531713 [(1,1503345223460)] .nil .nil) (.branch 12614139907 [(1,55477574008559085027327)] .nil .nil))))
private def B146 : Prices := (.branch 12835582093 [(1,52831388426451637588)] (.branch 12834300547 [(1,3224250095818068)] (.branch 12833219401 [(1,805994622219604)] (.branch 12782367137 [(1,97998148049)] .nil .nil) (.branch 12834043777 [(1,12594474959828)] .nil .nil)) (.branch 12835082053 [(1,196804591478)] (.branch 12834316927 [(3,12594743011028)] .nil .nil) (.branch 12835389817 [(1,51592379898877268)] .nil .nil))) (.branch 12882255877 [(1,3236297497761108)] (.branch 12851118337 [(1,826489621362070868)] (.branch 12838663531 [(1,138229121591821)] .nil .nil) (.branch 12880634191 [(1,808972523910484)] .nil .nil)) (.branch 13311980329 [(1,457396161264402563071)] (.branch 12882526211 [(1,3377076951056383)] .nil .nil) (.branch 13489771313 [(1,70917654901)] .nil .nil))))
private def B147 : Prices := (.branch 12614156287 [(1,714155309786)] B145 B146)
private def B148 : Prices := (.branch 10931911961 [(1,343291187340628)] B144 B147)
private def B149 : Prices := (.branch 14059352183 [(1,3685574818660351)] (.branch 13994670509 [(1,429169895608)] (.branch 13887027527 [(1,6977435142739284)] (.branch 13875476893 [(1,476757755774709530623)] (.branch 13873416149 [(1,3636832802963455)] .nil .nil) .nil) (.branch 13993682203 [(1,246179460761609146728447)] .nil .nil)) (.branch 13996282327 [(1,53652415585)] (.branch 13994675713 [(1,54933767065428)] .nil .nil) (.branch 14057521529 [(1,3685094923698175)] .nil .nil))) (.branch 14170126847 [(1,1779919080002900)] (.branch 14168796001 [(1,1947344494335698665471)] (.branch 14167300033 [(1,3713872699850751)] .nil .nil) (.branch 14169808859 [(1,434540805008)] .nil .nil)) (.branch 14180467211 [(1,108716915283)] (.branch 14170700189 [(1,455677721055679828)] .nil .nil) (.branch 14239457753 [(1,109169176105)] .nil .nil))))
private def B150 : Prices := (.branch 16055178571 [(1,2700939755028)] (.branch 14723661259 [(1,231181113314644)] (.branch 14587237201 [(1,223670970414)] (.branch 14585400883 [(1,234506486849819988)] (.branch 14473437137 [(1,110963018049)] .nil .nil) .nil) (.branch 14587747529 [(1,7157721454228)] .nil .nil)) (.branch 14895517957 [(1,65511180781870831894527)] (.branch 14728451467 [(1,3860975181365247)] .nil .nil) (.branch 14898167743 [(1,228438572058)] .nil .nil))) (.branch 16213220071 [(1,1018276690965844)] (.branch 16180771703 [(1,114510076666)] (.branch 16056894773 [(1,488051776087080586947)] .nil .nil) (.branch 16210324831 [(1,63630928403284)] .nil .nil)) (.branch 16338015769 [(1,16033039474644)] (.branch 16337949601 [(1,4008243635444)] .nil .nil) (.branch 16339913059 [(1,720591973563138983)] .nil .nil))))
private def B151 : Prices := (.branch 14471493271 [(1,3793615132033023)] B149 B150)
private def B152 : Prices := (.branch 18127142911 [(1,4553925011625300)] (.branch 18000619159 [(1,18088558183798100)] (.branch 17176674313 [(1,67424172236628)] (.branch 17042530303 [(1,38376366561020593144070143)] (.branch 16340961631 [(1,1149892948628862071209983)] .nil .nil) .nil) (.branch 17999486929 [(1,275992132910)] .nil .nil)) (.branch 18127127329 [(1,69487321426)] (.branch 18125989517 [(1,622804257465230688255)] .nil .nil) (.branch 18127133753 [(1,36431381687522644)] .nil .nil))) (.branch 18850312841 [(1,144519065113)] (.branch 18128290591 [(1,277967122394)] (.branch 18128167381 [(1,69491308292)] .nil .nil) (.branch 18313245887 [(1,96275349804)] .nil .nil)) (.branch 18891352177 [(1,2596407672877868908543)] (.branch 18891126103 [(1,77756070097122055508)] .nil .nil) (.branch 18893730619 [(1,1215106098622977364)] .nil .nil))))
private def B153 : Prices := (.branch 19251059077 [(1,17438497822364)] (.branch 18920824837 [(1,297082177707348)] (.branch 18910003201 [(1,665336588824988176351231)] (.branch 18909744241 [(1,296908197576020)] .nil .nil) (.branch 18910019551 [(1,289953633114)] .nil .nil)) (.branch 19056481783 [(2,69048962915878)] (.branch 19055411203 [(4,4524938611443488924),(1,292182971778)] .nil .nil) (.branch 19058862847 [(1,299249558515028)] .nil .nil))) (.branch 19960124453 [(1,5232426864607231)] (.branch 19708239871 [(1,1115789580387)] (.branch 19705767091 [(1,3315073046621)] .nil .nil) (.branch 19864071859 [(1,4873318962740)] .nil .nil)) (.branch 20808244811 [(1,159529876883)] (.branch 19969289387 [(1,2508355752760660)] .nil .nil) (.branch 20810426431 [(1,5455328426328063)] .nil .nil))))
private def B154 : Prices := (.branch 18907078807 [(1,4749861547332948)] B152 B153)
private def B155 : Prices := (.branch 16340879329 [(1,256573593304404)] B151 B154)
private def B156 : Prices := (.branch 13546672831 [(1,207715650074)] B148 B155)
private def B157 : Prices := (.branch 8199266267 [(1,64369706373460)] B141 B156)
private def B158 : Prices := (.branch 22036854271 [(1,86501998631764)] (.branch 21877800559 [(1,5735134149738495)] (.branch 21864128441 [(1,5731550086037503)] (.branch 21709530331 [(1,5326071441204)] (.branch 21358955897 [(1,1883864635936956180)] .nil .nil) .nil) (.branch 21864710107 [(1,83814722075)] .nil .nil)) (.branch 21881683921 [(1,230070276653)] (.branch 21877805317 [(1,5735135397019647)] .nil .nil) (.branch 22034174977 [(1,345965926038868)] .nil .nil))) (.branch 24446096161 [(1,1499360564540)] (.branch 24416176801 [(1,383366530678100)] (.branch 23996378173 [(1,6290506559782911)] .nil .nil) (.branch 24417509401 [(1,374401810814)] .nil .nil)) (.branch 24510670213 [(1,6425325132316671)] (.branch 24508164833 [(1,842094131541698412543)] .nil .nil) (.branch 25232739929 [(1,12380864391828)] .nil .nil))))
private def B159 : Prices := (.branch 25766559743 [(3,3626320901787325724360703)] (.branch 25667743897 [(1,403017802841428)] (.branch 25568151041 [(1,3136359861028)] (.branch 25567904129 [(1,6702472659992575)] (.branch 25564685507 [(1,3135934755524)] .nil .nil) .nil) (.branch 25666520707 [(1,98388329375)] .nil .nil)) (.branch 25697972227 [(1,6736569231474687)] (.branch 25673132791 [(1,393654702794)] .nil .nil) (.branch 25764487183 [(1,6754005728100351)] .nil .nil))) (.branch 26978084333 [(1,211795947403604)] (.branch 26624225569 [(1,6688573446411604)] (.branch 25769752831 [(6,103582586653988180),(2,1083802176205)] .nil .nil) (.branch 26625915119 [(1,816528063648)] .nil .nil)) (.branch 27529479391 [(1,7216687845474303)] (.branch 27192424687 [(1,104237627965)] .nil .nil) (.branch 27746447321 [(1,212722762793)] .nil .nil))))
private def B160 : Prices := (.branch 25467563683 [(1,6248042290228)] B158 B159)
private def B161 : Prices := (.branch 28340613947 [(1,7429321902522367)] (.branch 28233016093 [(1,6393692259829)] (.branch 28117909093 [(1,110372165826388)] (.branch 27987642883 [(1,109860827530068)] (.branch 27773285149 [(1,4037755628574)] .nil .nil) .nil) (.branch 28232142577 [(1,108223213210)] .nil .nil)) (.branch 28333987751 [(1,889762772682068)] (.branch 28307189569 [(1,6944697174260)] .nil .nil) (.branch 28334859493 [(1,7427813406932991)] .nil .nil))) (.branch 29175521237 [(1,14659026691708244)] (.branch 28941574037 [(1,221885400949)] (.branch 28360880321 [(1,7434634610868223)] .nil .nil) (.branch 29174446579 [(1,7157464227380)] .nil .nil)) (.branch 29563551707 [(1,3626462342724)] (.branch 29452767523 [(1,451609102018)] .nil .nil) (.branch 29684566867 [(1,4079815804470085812223)] .nil .nil))))
private def B162 : Prices := (.branch 32675883619 [(1,1122734812092056993791)] (.branch 32365466449 [(1,124067621386)] (.branch 29796278747 [(1,228438137059)] (.branch 29756790883 [(1,7800564189233151)] .nil .nil) (.branch 30785075731 [(1,1888151311500)] .nil .nil)) (.branch 32673919363 [(1,4490669283079236878335)] (.branch 32420750521 [(1,7953890794484)] .nil .nil) (.branch 32674194533 [(1,699211759319080)] .nil .nil))) (.branch 34355273761 [(1,37774022975647211585535)] (.branch 32681766937 [(1,17966991381748363821055)] (.branch 32679903103 [(2,8017469561268)] .nil .nil) (.branch 34355150881 [(1,138091948979082580)] .nil .nil)) (.branch 36000467297 [(1,4416057321764)] (.branch 35996504431 [(1,127372246447)] .nil .nil) (.branch 36249852061 [(1,2223324259740)] .nil .nil))))
private def B163 : Prices := (.branch 29685905527 [(1,7781982018469887)] B161 B162)
private def B164 : Prices := (.branch 27750183739 [(1,111543010546505044)] B160 B163)
private def B165 : Prices := (.branch 37818882391 [(1,9278232479924)] (.branch 37553700817 [(1,1290335334822267846655)] (.branch 37491834769 [(1,9828259533684735)] (.branch 36628161697 [(1,1258534052809718890495)] (.branch 36626882647 [(1,140403050145)] .nil .nil) .nil) (.branch 37552882049 [(1,18425947458708)] .nil .nil)) (.branch 37709123237 [(1,9885220401840127)] (.branch 37699642679 [(1,41451195488560851451903)] .nil .nil) (.branch 37815016081 [(1,96638374428)] .nil .nil))) (.branch 38205091907 [(1,1171622818480)] (.branch 37849327057 [(1,623152883894121223508)] (.branch 37844738053 [(1,148553211770708)] .nil .nil) (.branch 38117543297 [(1,292234498609)] .nil .nil)) (.branch 39416907643 [(1,154724501467988)] (.branch 39413564587 [(1,38677844714708)] .nil .nil) (.branch 39728133691 [(1,10465370142616260531540)] .nil .nil))))
private def B166 : Prices := (.branch 48835517977 [(1,2995245102588)] (.branch 44073659741 [(1,11553645459144703)] (.branch 43760943067 [(1,634250911454758)] (.branch 43729420177 [(1,3005062872532120502271)] (.branch 41919002401 [(1,440748368100)] .nil .nil) .nil) (.branch 43763367889 [(1,397652330447)] .nil .nil)) (.branch 47989827541 [(1,126144689535)] (.branch 47989826743 [(1,11773504160948)] .nil .nil) (.branch 47995783877 [(1,23549931288980)] .nil .nil))) (.branch 49016236163 [(1,375791143915)] (.branch 49009881733 [(1,12023757651828)] (.branch 48844328023 [(1,26852453306096810983423)] .nil .nil) (.branch 49015543333 [(1,12849130591485951)] .nil .nil)) (.branch 49022407361 [(1,53900706914991274459135)] (.branch 49021836323 [(1,6157665541756244)] .nil .nil) (.branch 50465467121 [(1,1733980246896466198527)] .nil .nil))))
private def B167 : Prices := (.branch 41660312747 [(1,10921001024749567)] B165 B166)
private def B168 : Prices := (.branch 55499663441 [(1,122045050582068134674431)] (.branch 51342344191 [(1,2159312304260)] (.branch 51336003097 [(1,13457425195859967)] (.branch 51335389867 [(1,196785661155)] (.branch 51135759491 [(1,100362450627668)] .nil .nil) .nil) (.branch 51341853049 [(1,52830899317857670484)] .nil .nil)) (.branch 51404767489 [(1,197051608706)] (.branch 51354957163 [(1,1764542892020527529983)] .nil .nil) (.branch 51539607551 [(1,906694364693379694985215)] .nil .nil))) (.branch 56237275361 [(1,247334152695440992108543)] (.branch 55548182387 [(1,114318446129195603284)] (.branch 55501979161 [(1,3404121388540)] .nil .nil) (.branch 55985409569 [(1,27470174295188)] .nil .nil)) (.branch 56675230753 [(1,1947346100619107631103)] (.branch 56464465339 [(1,1940104256137044426751)] .nil .nil) (.branch 56679235399 [(1,12835666847280)] .nil .nil))))
private def B169 : Prices := (.branch 58341853939 [(1,15293966958985215)] (.branch 57027804929 [(1,14949496895307775)] (.branch 56957913017 [(1,1746709332520)] (.branch 56950524047 [(1,1226330278724519)] .nil .nil) (.branch 56964845741 [(1,14932992521928703)] .nil .nil)) (.branch 57892954577 [(1,7101535761444)] (.branch 57176489983 [(2,3590988512212308)] .nil .nil) (.branch 58340471093 [(1,1789107780184)] .nil .nil))) (.branch 59514646531 [(1,15601407500222463)] (.branch 59364736987 [(1,3817904224987338068)] (.branch 59364499891 [(1,3909518312153688659284)] .nil .nil) (.branch 59371697797 [(1,15563934347296767)] .nil .nil)) (.branch 59588008097 [(1,467805588900180)] (.branch 59524343491 [(1,3738446234400084)] .nil .nil) (.branch 64226996593 [(1,984813947758)] .nil .nil))))
private def B170 : Prices := (.branch 56730058681 [(1,14871444502872063)] B168 B169)
private def B171 : Prices := (.branch 51130254881 [(1,391998620753)] B167 B170)
private def B172 : Prices := (.branch 36251978963 [(1,2491217024981839904767)] B164 B171)
private def B173 : Prices := (.branch 68718952447 [(1,38685331079200004284350463)] (.branch 68182084489 [(1,4384971308741776724)] (.branch 65398443377 [(1,17143809540620287)] (.branch 65359324993 [(1,16813728533000312148)] (.branch 65347982263 [(1,17130581462351871)] .nil .nil) .nil) (.branch 66034950721 [(1,16200574576884)] .nil .nil)) (.branch 68710170691 [(1,1078841293409620)] (.branch 68706353251 [(1,4524736950353846949204)] .nil .nil) (.branch 68718821377 [(1,67436070044628)] .nil .nil))) (.branch 71997947669 [(1,565231887833428)] (.branch 71991853931 [(1,18872232556888063)] (.branch 71983275313 [(1,18869983723651071)] .nil .nil) (.branch 71997084359 [(1,18873603682205695)] .nil .nil)) (.branch 72001882009 [(1,17664461719540)] (.branch 72001704641 [(1,509550525150)] .nil .nil) (.branch 72513161881 [(1,48795142532036)] .nil .nil))))
private def B174 : Prices := (.branch 75418102607 [(1,19770403089809407)] (.branch 74986716697 [(1,301412207214548308)] (.branch 74973911329 [(1,19653961011429375)] (.branch 73256322907 [(1,259214681054)] (.branch 73253684039 [(1,19203013748719615)] .nil .nil) .nil) (.branch 74983677817 [(1,19656521237659647)] .nil .nil)) (.branch 75408959321 [(1,19768006232244223)] (.branch 75408392569 [(1,74000769241044)] .nil .nil) (.branch 75409260497 [(1,2368051870967124)] .nil .nil))) (.branch 75573801829 [(1,318528049820527771342164)] (.branch 75500798209 [(1,19792081245700095)] (.branch 75427597829 [(1,8745702321568530)] .nil .nil) (.branch 75565733041 [(1,19809103522299903)] .nil .nil)) (.branch 75684813361 [(1,19840319713705983)] (.branch 75630836737 [(1,4638691319868)] .nil .nil) (.branch 75688600643 [(1,148551493528660)] .nil .nil))))
private def B175 : Prices := (.branch 73252213763 [(1,2300314851394900)] B173 B174)
private def B176 : Prices := (.branch 79456894939 [(4,698910239139252049805311),(1,1218339055730)] (.branch 78832934911 [(2,19804515018921300)] (.branch 77107200257 [(1,591155201969)] (.branch 77012828537 [(1,590431685449)] (.branch 76410427649 [(1,20030535145619455)] .nil .nil) .nil) (.branch 78822880441 [(1,4950497280390484)] .nil .nil)) (.branch 79441739887 [(1,77958827409108)] (.branch 78832984063 [(1,19340358756788)] .nil .nil) (.branch 79456667611 [(1,311893905929044)] .nil .nil))) (.branch 83837989219 [(1,82273013420244)] (.branch 79876153289 [(1,10033296865400148)] (.branch 79840470559 [(1,20929700314218495)] .nil .nil) (.branch 82598569813 [(1,5187630709962068)] .nil .nil)) (.branch 88131303433 [(1,23103092407140351)] (.branch 87455295617 [(1,192316228882957896515583)] .nil .nil) (.branch 88135610083 [(1,345961648112468)] .nil .nil))))
private def B177 : Prices := (.branch 102259180931 [(1,224870316960968618278911)] (.branch 98044721219 [(1,25701835399233535)] (.branch 98030899663 [(1,1503140461498)] (.branch 98020742467 [(1,1613817552364046210388)] .nil .nil) (.branch 98043241861 [(1,263898792264029)] .nil .nil)) (.branch 100931600383 [(4,28409719867174163209781247),(1,1428570343881)] (.branch 100931442641 [(1,811396211056923988)] .nil .nil) (.branch 100931731409 [(1,49523836211348)] .nil .nil))) (.branch 102665738827 [(1,25791823795770708)] (.branch 102260891713 [(1,26807079197212671)] (.branch 102260314691 [(1,12543931935428)] .nil .nil) (.branch 102273189377 [(1,2150659068040)] .nil .nil)) (.branch 102691306507 [(1,25798246942430548)] (.branch 102683608171 [(1,105661697868579558740)] .nil .nil) (.branch 102693137143 [(1,1574628102858)] .nil .nil))))
private def B178 : Prices := (.branch 97670646841 [(1,95847461433300)] B176 B177)
private def B179 : Prices := (.branch 76235067353 [(1,2619416968715938299903)] B175 B178)
private def B180 : Prices := (.branch 113112637817 [(1,29651799327899647)] (.branch 111950633719 [(1,6866305534764)] (.branch 108753651683 [(1,3335111984944)] (.branch 103057432741 [(1,27015887648456703)] (.branch 102809436931 [(1,1576411366274)] .nil .nil) .nil) (.branch 108768580289 [(1,28513030711279615)] .nil .nil)) (.branch 111970281881 [(1,219760339905108)] (.branch 111969770659 [(1,109879668273364)] .nil .nil) (.branch 112474612219 [(1,29484544745537535)] .nil .nil))) (.branch 113915661953 [(1,29862307287007231)] (.branch 113358470761 [(1,6952652873340)] (.branch 113336514721 [(1,29710487315021823)] .nil .nil) (.branch 113914855801 [(1,64128362767168423080230911)] .nil .nil)) (.branch 113929474151 [(1,29865928071839743)] (.branch 113916116921 [(1,234439956734357624148)] .nil .nil) (.branch 113943817997 [(1,29869688225005567)] .nil .nil))))
private def B181 : Prices := (.branch 128432462209 [(1,31508764061940)] (.branch 118234395833 [(1,30994437461245951)] (.branch 116697202033 [(1,30591471329738751)] (.branch 116687361313 [(1,30588891644035071)] (.branch 115769374037 [(1,30348246787555327)] .nil .nil) .nil) (.branch 116702084911 [(1,1789431968634)] .nil .nil)) (.branch 123144948677 [(1,32281709425983487)] (.branch 118739173339 [(1,7457453361280340)] .nil .nil) (.branch 124776562909 [(1,1959158406421844)] .nil .nil))) (.branch 137421389857 [(1,526781994450)] (.branch 132195513179 [(1,34654260606795775)] (.branch 130796826917 [(1,34287603395330047)] .nil .nil) (.branch 136364134561 [(1,133818670715860)] .nil .nil)) (.branch 137437511683 [(4,19342610200071468455297023),(1,2107375179138)] (.branch 137421905953 [(1,2209492124334118228)] .nil .nil) (.branch 137437872127 [(1,2157957842890068)] .nil .nil))))
private def B182 : Prices := (.branch 114054447361 [(1,469449282988063151444)] B180 B181)
private def B183 : Prices := (.branch 151377227941 [(1,580279373772)] (.branch 150206480257 [(1,575791507650)] (.branch 146504895041 [(1,38405379205627903)] (.branch 146502077263 [(1,35941842955188)] (.branch 143995895291 [(1,1103968530563)] .nil .nil) .nil) (.branch 150014072543 [(1,4600431557984)] .nil .nil)) (.branch 151279723729 [(1,579905607626)] (.branch 151257487873 [(1,5197167709517212811263)] .nil .nil) (.branch 151369337971 [(1,37135944248884)] .nil .nil))) (.branch 157617048283 [(1,41318363505098751)] (.branch 152470902713 [(1,1168943587465)] (.branch 152470044673 [(1,37405984293108)] .nil .nil) (.branch 152471338937 [(1,335288020127614159028223)] .nil .nil)) (.branch 157665869821 [(2,1738270575364010333)] (.branch 157655188651 [(1,2417379559314)] .nil .nil) (.branch 157672275931 [(1,173362500764040435859455)] .nil .nil))))
private def B184 : Prices := (.branch 176270883913 [(1,11070751621117268)] (.branch 167312490361 [(1,2565458185534)] (.branch 166476628033 [(1,43640849179082751)] (.branch 159753896129 [(1,43912816594088703819775)] .nil .nil) (.branch 166641937673 [(1,43684184109350911)] .nil .nil)) (.branch 169388934469 [(1,10389187980764)] (.branch 167517515521 [(1,642150476162)] .nil .nil) (.branch 174426423097 [(1,171170463199188)] .nil .nil))) (.branch 191994431441 [(1,50330188235669503)] (.branch 178106591521 [(1,174781935145940)] (.branch 176293076611 [(1,2768036360228180)] .nil .nil) (.branch 191970358511 [(1,50323877661507583)] .nil .nil)) (.branch 195566801281 [(1,2998690952974)] (.branch 193457032243 [(1,2966341161058)] .nil .nil) (.branch 196040977123 [(1,48095386387508)] .nil .nil))))
private def B185 : Prices := (.branch 158894088229 [(1,41653131864702975)] B183 B184)
private def B186 : Prices := (.branch 143884181281 [(1,551556028242)] B182 B185)
private def B187 : Prices := (.branch 102693339103 [(1,403105587092308)] B179 B186)
private def B188 : Prices := (.branch 64875667559 [(1,17006766996586495)] B172 B187)
private def B189 : Prices := (.branch 20811626837 [(1,5455643105558527)] B157 B188)
private def B190 : Prices := (.branch 206132215841 [(1,1580346988113)] (.branch 205343261731 [(1,787149169967)] (.branch 201838436399 [(1,1661538176534838596948)] (.branch 200286404561 [(1,880868922801070322745343)] (.branch 196076522269 [(1,8246418307997)] .nil .nil) .nil) (.branch 203765448577 [(1,13104698285767349588)] .nil .nil)) (.branch 205367803903 [(1,3612868613794718336155647)] (.branch 205360561057 [(1,53834038917726207)] .nil .nil) (.branch 205418662411 [(1,53849269839069183)] .nil .nil))) (.branch 233374277443 [(1,61177666586017791)] (.branch 221966573867 [(1,1701743732979)] (.branch 216706748759 [(1,14891974379878297370623)] .nil .nil) (.branch 223911729193 [(1,225005612627350868)] .nil .nil)) (.branch 238341283877 [(1,1827283176389)] (.branch 237458948059 [(1,1899671584471)] .nil .nil) (.branch 258933035957 [(1,127049809642900)] .nil .nil))))
private def B191 : Prices := (.branch 274827034723 [(1,151087760152568501633023)] (.branch 264439783043 [(1,8109486679984)] (.branch 263449854211 [(1,1034128494396244)] (.branch 261456134143 [(1,64143904909748)] (.branch 261438842689 [(1,8982970234026749591551)] .nil .nil) .nil) (.branch 263751038209 [(1,69140752160260095)] .nil .nil)) (.branch 272729643007 [(1,4282219034733908)] (.branch 272729642881 [(1,66909672386804)] .nil .nil) (.branch 272730423169 [(1,12027441833530000295)] .nil .nil))) (.branch 274842779647 [(1,2417542656257227621400575)] (.branch 274842181897 [(1,16856987156348)] (.branch 274841862403 [(1,1131251943484591265108)] .nil .nil) (.branch 274842517603 [(1,276185214915663188)] .nil .nil)) (.branch 292961066371 [(1,76797985782759423)] (.branch 289997775623 [(1,36426813927855444)] .nil .nil) (.branch 293005089541 [(1,20135156434242346418175)] .nil .nil))))
private def B192 : Prices := (.branch 261437231233 [(1,68534201544343551)] B190 B191)
private def B193 : Prices := (.branch 302757847087 [(1,79366153066774527)] (.branch 302288679877 [(1,79243163697676287)] (.branch 301948188469 [(1,18519488892764)] (.branch 301637042129 [(1,82913358797198669643775)] (.branch 301636466849 [(1,79072189965664255)] .nil .nil) .nil) (.branch 302261949313 [(1,18983662480586068)] .nil .nil)) (.branch 302560313273 [(1,155667671683469497684)] (.branch 302496509443 [(1,10393700921694721409023)] .nil .nil) (.branch 302756814881 [(1,10402644948440169054207)] .nil .nil))) (.branch 317768777839 [(1,19957574015104340)] (.branch 304904028193 [(1,74803121583348)] (.branch 302791995397 [(1,10403853741765580292095)] .nil .nil) (.branch 304904872007 [(1,2451155471533692244)] .nil .nil)) (.branch 335311207331 [(1,87899821134577663)] (.branch 317787873391 [(1,4872747391994)] .nil .nil) (.branch 383988323087 [(1,13193738317636374102015)] .nil .nil))))
private def B194 : Prices := (.branch 410685460993 [(1,6297177068558)] (.branch 403652231309 [(1,105815010524266495)] (.branch 391137772321 [(1,6141384542469460)] (.branch 390707120533 [(1,102421527405002751)] .nil .nil) (.branch 392125281679 [(1,1503146913101)] .nil .nil)) (.branch 403725631489 [(1,1584757678804820)] (.branch 403676487821 [(1,3245188656182678868)] .nil .nil) (.branch 409045688321 [(1,107228872919220223)] .nil .nil))) (.branch 447827914273 [(1,15387249968307412926463)] (.branch 410772048769 [(1,100776075964660)] (.branch 410687834017 [(1,1453203104982)] .nil .nil) (.branch 412315549697 [(1,14167054412647021674495)] .nil .nil)) (.branch 447884170303 [(1,28129514610603348)] (.branch 447878985481 [(1,27469911109500)] .nil .nil) (.branch 453385715917 [(1,118852345113346047)] .nil .nil))))
private def B195 : Prices := (.branch 385365514549 [(1,101021257445933055)] B193 B194)
private def B196 : Prices := (.branch 301599066317 [(1,36996152134884)] B192 B195)
private def B197 : Prices := (.branch 518793463681 [(1,32582996417639764)] (.branch 476108899843 [(1,16358977233281796276223)] (.branch 474859619749 [(1,7281180836150)] (.branch 463161709147 [(1,116356102120854868)] (.branch 455664467897 [(1,250504190408557682753535)] .nil .nil) .nil) (.branch 474869120239 [(1,124484090655932415)] .nil .nil)) (.branch 517864912129 [(1,31762381277244)] (.branch 476706381889 [(1,1827374463906)] .nil .nil) (.branch 518789750239 [(1,135997620286652415)] .nil .nil))) (.branch 545356792573 [(1,142962011032256511)] (.branch 522874584361 [(1,2052457035145044)] (.branch 522782956321 [(1,2004001332562)] .nil .nil) (.branch 527501978371 [(1,138281478618087423)] .nil .nil)) (.branch 549684503041 [(1,92472638683010)] (.branch 549650809627 [(1,18885858012543095668735)] .nil .nil) (.branch 575979578401 [(1,144698357658670420)] .nil .nil))))
private def B198 : Prices := (.branch 609809162453 [(1,159857813082079231)] (.branch 604576783183 [(1,9270177342138)] (.branch 603212125709 [(1,158128439481860095)] (.branch 603200057519 [(1,75768361358333268)] (.branch 586017616601 [(1,4492801727273)] .nil .nil) .nil) (.branch 603263321399 [(1,4966076119546330436948)] .nil .nil)) (.branch 604599343771 [(1,148328372338484)] (.branch 604598855521 [(1,2317628946162)] .nil .nil) (.branch 605588709377 [(1,158751446630924287)] .nil .nil))) (.branch 665470161211 [(1,174449009940496383)] (.branch 635536949581 [(1,155918398297204)] (.branch 609883668481 [(1,612863153496085844)] .nil .nil) (.branch 660703511863 [(1,173199461413814271)] .nil .nil)) (.branch 671820443653 [(1,176113698380972031)] (.branch 671818905353 [(1,84387620580660564)] .nil .nil) (.branch 699670118437 [(1,42913100597468)] .nil .nil))))
private def B199 : Prices := (.branch 580067466791 [(1,4447183912063)] B197 B198)
private def B200 : Prices := (.branch 818172883361 [(1,28112206212076140494847)] (.branch 807303692711 [(1,103839697964943889748)] (.branch 781366541503 [(1,11980953636378)] (.branch 767975913773 [(1,1507280726765140)] (.branch 712383204289 [(1,2730802283106)] .nil .nil) .nil) (.branch 784303567297 [(1,807050395297554715988)] .nil .nil)) (.branch 807452803063 [(1,12380942980298)] (.branch 807450492931 [(1,3095226889567)] .nil .nil) (.branch 815061794689 [(1,3124403546306)] .nil .nil))) (.branch 895766883841 [(1,14747942971924882478420)] (.branch 821543314051 [(1,28228013328772018208767)] (.branch 821477513089 [(1,201535816544500)] .nil .nil) (.branch 895757116699 [(1,54939769824204)] .nil .nil)) (.branch 903398541637 [(1,236820507298889727)] (.branch 899792423941 [(1,226047052465689940)] .nil .nil) (.branch 904902714757 [(1,237214817257259007)] .nil .nil))))
private def B201 : Prices := (.branch 953411854531 [(1,249931197194174463)] (.branch 933446336737 [(1,244697356497584127)] (.branch 911401438081 [(1,238918418584305663)] (.branch 911326328603 [(1,6986835185955)] .nil .nil) (.branch 914826084353 [(1,1795498661556820)] .nil .nil)) (.branch 945874380233 [(1,1713633338711354)] (.branch 933504540673 [(1,244712614310182911)] .nil .nil) (.branch 952389879841 [(1,233652983854324)] .nil .nil))) (.branch 1045749433633 [(1,35931676938114059730943)] (.branch 998189120321 [(1,7652783255793)] (.branch 998084028559 [(1,15303955104570)] .nil .nil) (.branch 1005984516071 [(1,263712804980916223)] .nil .nil)) (.branch 1045824536089 [(1,4105209912328020)] (.branch 1045754908801 [(1,4008727150402)] .nil .nil) (.branch 1046313198559 [(1,4107128075410260)] .nil .nil))))
private def B202 : Prices := (.branch 911217108167 [(1,27943991317120)] B200 B201)
private def B203 : Prices := (.branch 705050214511 [(1,184824683432771583)] B199 B202)
private def B204 : Prices := (.branch 453433308101 [(1,118864821118828543)] B196 B203)
private def B205 : Prices := (.branch 1261224222721 [(1,330622362640973823)] (.branch 1210059894793 [(1,317209941060616191)] (.branch 1147560309647 [(1,300826049812103167)] (.branch 1099373740291 [(1,17261633554222420)] (.branch 1099301897731 [(1,1078781595640020)] .nil .nil) .nil) (.branch 1160133827189 [(1,596890351434800125268)] .nil .nil)) (.branch 1219766173699 [(1,306431284511561044)] (.branch 1219620757633 [(1,276197193113195)] .nil .nil) (.branch 1232217053057 [(1,42338655555626494590975)] .nil .nil))) (.branch 1343651180033 [(1,168776920491398484)] (.branch 1338499418761 [(1,21016225540439380)] (.branch 1332008855509 [(1,81696543137884)] .nil .nil) (.branch 1338621229441 [(1,328408408289524)] .nil .nil)) (.branch 1413636316051 [(1,370576278434873343)] (.branch 1410356671489 [(1,5406367240706)] .nil .nil) (.branch 1533913430899 [(1,5880001485111)] .nil .nil))))
private def B206 : Prices := (.branch 1649061658883 [(1,207139734346732884)] (.branch 1642752090913 [(1,23251260363690)] (.branch 1629958249729 [(1,399883090600180)] (.branch 1614905606143 [(1,6339042805979988)] (.branch 1614608400949 [(1,365646702491834)] .nil .nil) .nil) (.branch 1630119956131 [(1,5768116767847)] .nil .nil)) (.branch 1642953459331 [(1,430690391642865663)] (.branch 1642888405891 [(1,430673338273890303)] .nil .nil) (.branch 1644952461601 [(1,56520136208407926407167)] .nil .nil))) (.branch 1806861324001 [(1,473657854918918143)] (.branch 1791298104859 [(1,1757860540234964)] (.branch 1733548552871 [(1,3402377959768148)] .nil .nil) (.branch 1791532059139 [(1,1758090127368404)] .nil .nil)) (.branch 1815140270081 [(1,222657206463268)] (.branch 1809803862667 [(1,6937581473555)] .nil .nil) (.branch 1822655141761 [(1,26416722399233889)] .nil .nil))))
private def B207 : Prices := (.branch 1562761190401 [(1,409668469496479743)] B205 B206)
private def B208 : Prices := (.branch 2198745383689 [(1,23673074869322663)] (.branch 2055282748319 [(1,70618977504504831803391)] (.branch 1904813838337 [(1,499335518837014527)] (.branch 1904435608129 [(1,320380481733243)] (.branch 1866895114243 [(1,489395352828116991)] .nil .nil) .nil) (.branch 1906593669571 [(1,29234436266754)] .nil .nil)) (.branch 2115389098241 [(1,259487729384228)] (.branch 2091507822979 [(1,22518487884252071)] .nil .nil) (.branch 2181437637751 [(1,133794841782060)] .nil .nil))) (.branch 2320272282529 [(1,399704157609128285)] (.branch 2320269342877 [(1,142309853029788)] (.branch 2319987736949 [(1,608170865314758655)] .nil .nil) (.branch 2320271134849 [(1,9107837627993940)] .nil .nil)) (.branch 2418101360419 [(1,148310216772364)] (.branch 2412847719349 [(1,632513552541024255)] .nil .nil) (.branch 2420037222781 [(1,37997811113958740)] .nil .nil))))
private def B209 : Prices := (.branch 2542302978937 [(1,666449472110460927)] (.branch 2522332023769 [(1,661214206038900735)] (.branch 2439092617603 [(1,598390722185268)] (.branch 2422354313221 [(1,9285691534012)] .nil .nil) (.branch 2439238041859 [(1,598426399602740)] .nil .nil)) (.branch 2522649367747 [(1,154722494555148)] (.branch 2522482644481 [(1,661253690354827263)] .nil .nil) (.branch 2522683970689 [(1,661306466812297215)] .nil .nil))) (.branch 2677025473921 [(1,10261930983362)] (.branch 2653829870933 [(1,81384116041944)] (.branch 2542601240539 [(1,9746638088731)] .nil .nil) (.branch 2663924063753 [(1,698331709768466431)] .nil .nil)) (.branch 2849706935041 [(1,97915184713483931353087)] (.branch 2790142638389 [(1,85564374243928)] .nil .nil) (.branch 3047909154271 [(1,798991097337217023)] .nil .nil))))
private def B210 : Prices := (.branch 2422039325473 [(1,634923076936794111)] B208 B209)
private def B211 : Prices := (.branch 1852423080961 [(1,485601596135440383)] B207 B210)
private def B212 : Prices := (.branch 3524149538593 [(1,923834656644923391)] (.branch 3285899042329 [(1,52831228071207327060)] (.branch 3264183959551 [(1,205008161640920404)] (.branch 3260108744569 [(1,51188054101392724)] (.branch 3137232220609 [(1,192416909530684)] .nil .nil) .nil) (.branch 3285510506371 [(1,861276866182119423)] .nil .nil)) (.branch 3408118608407 [(1,6689000788766804)] (.branch 3289308895489 [(1,8646183382427)] .nil .nil) (.branch 3453220709153 [(1,18154074585260)] .nil .nil))) (.branch 3627094376071 [(1,3559388614384340)] (.branch 3599184469921 [(1,13796873801362)] (.branch 3582631856899 [(1,3515756062236884)] .nil .nil) (.branch 3626767471279 [(1,3731953089841856861524)] .nil .nil)) (.branch 3734474062133 [(1,1832381939819924)] (.branch 3734463377717 [(1,114523543583320)] .nil .nil) (.branch 3799653546811 [(1,233045417537740)] .nil .nil))))
private def B213 : Prices := (.branch 4928863511687 [(1,103646958417188)] (.branch 4688234995009 [(1,161086527836211025805311)] (.branch 4397476016137 [(1,1104739788075291988)] (.branch 4195148667139 [(1,64325612896130)] (.branch 4182511006339 [(1,175904462895170)] .nil .nil) .nil) (.branch 4606974895949 [(1,141280563475768)] .nil .nil)) (.branch 4826491405829 [(1,1265235763089637375)] (.branch 4825630869769 [(1,75768838829866324)] .nil .nil) (.branch 4840955255809 [(1,296911922356284)] .nil .nil))) (.branch 5354057495287 [(1,183964014745290713071615)] (.branch 5045293923913 [(1,1237778775999988)] (.branch 5044659629641 [(1,1322427253952610303)] .nil .nil) (.branch 5332511346241 [(1,1397885854349000703)] .nil .nil)) (.branch 5641378115299 [(1,21625282775311)] (.branch 5594274869461 [(1,1466505591379984383)] .nil .nil) (.branch 6250933916371 [(1,95847653384354)] .nil .nil))))
private def B214 : Prices := (.branch 4110355619803 [(1,1077505063597637631)] B212 B213)
private def B215 : Prices := (.branch 7234254350209 [(1,1896416372381188095)] (.branch 6934192644637 [(1,1817756996635721727)] (.branch 6573428636683 [(1,25802898541859668)] (.branch 6571791817291 [(1,1722755794151931903)] (.branch 6545483595841 [(1,1605825308846324)] .nil .nil) .nil) (.branch 6573447443467 [(1,225861934333324590841855)] .nil .nil)) (.branch 7166132427511 [(1,1758091155549364)] (.branch 6960741282241 [(1,26682841581922)] .nil .nil) (.branch 7166152930039 [(1,115218591613118141780)] .nil .nil))) (.branch 7318576234561 [(1,448872675719740)] (.branch 7290596138521 [(1,1911186034136449023)] (.branch 7239191194387 [(1,1897710536461385727)] .nil .nil) (.branch 7291082761997 [(1,1911313599560941567)] .nil .nil)) (.branch 7539321597349 [(1,7398587594198484)] (.branch 7468916659489 [(1,1957931688785084415)] .nil .nil) (.branch 8365995453481 [(1,2193095512157323263)] .nil .nil))))
private def B216 : Prices := (.branch 9687726612481 [(1,152110224784768340)] (.branch 9651261641491 [(1,151537676120264020)] (.branch 8794949812513 [(1,302192174517637332598783)] (.branch 8794415165467 [(1,2305403169136181247)] .nil .nil) (.branch 9576976083119 [(1,2510546818333147135)] .nil .nil)) (.branch 9673237179493 [(1,2535781087181012991)] (.branch 9652286783441 [(1,18944221526966868)] .nil .nil) (.branch 9681642600961 [(1,37112963303682)] .nil .nil))) (.branch 10089370517833 [(1,2475258900375028)] (.branch 9756946591057 [(1,335246132139268008574975)] (.branch 9689343275173 [(1,2540003203526950911)] .nil .nil) (.branch 9756955322663 [(1,282825614473057200)] .nil .nil)) (.branch 10090996786597 [(1,2645294261625683967)] (.branch 10089508912771 [(1,2339722967764505520)] .nil .nil) (.branch 10091025657253 [(1,2475664961246068)] .nil .nil))))
private def B217 : Prices := (.branch 8727306960769 [(1,8564397230834644)] B215 B216)
private def B218 : Prices := (.branch 6274458457411 [(1,263885795694541)] B214 B217)
private def B219 : Prices := (.branch 3136655879683 [(1,822255518923620351)] B211 B218)
private def B220 : Prices := (.branch 1090719859069 [(1,4181092793096)] B204 B219)
private def B221 : Prices := (.branch 13143569851663 [(1,825486285723645268)] (.branch 12546623210269 [(1,3289021994832756735)] (.branch 12288438304721 [(1,3221340370952781823)] (.branch 11282689316251 [(1,2957689308119302143)] (.branch 11188749914677 [(1,2933063657633087487)] .nil .nil) .nil) (.branch 12448634293309 [(1,3263334788185194495)] .nil .nil)) (.branch 13141997990731 [(1,3445095921282187263)] (.branch 12818293215407 [(1,3360238656659652607)] .nil .nil) (.branch 13142069207041 [(1,3224187645460724)] .nil .nil))) (.branch 13194096803873 [(1,1618475874608420)] (.branch 13144709795863 [(1,3445806804726710271)] (.branch 13144704777121 [(1,50388034978962)] .nil .nil) (.branch 13145264974837 [(1,206398187124907348)] .nil .nil)) (.branch 14467346848967 [(1,110916325842079)] (.branch 14217335943821 [(1,1743993209108708)] .nil .nil) (.branch 14581101444601 [(1,153309866617517)] .nil .nil))))
private def B222 : Prices := (.branch 17589988227073 [(1,17675921182891660628)] (.branch 16731986683969 [(1,45036771472095757)] (.branch 15255675338789 [(1,119767221859719508)] (.branch 15254603311201 [(1,14969850716058580)] (.branch 14598969164161 [(1,501616760923071602229247)] .nil .nil) .nil) (.branch 16549541106331 [(1,712731048477819815)] .nil .nil)) (.branch 17588825891683 [(1,604347455838532187193343)] (.branch 17454580105471 [(1,4282190319208884)] .nil .nil) (.branch 17588930746369 [(1,269696938110990)] .nil .nil))) (.branch 19361466504451 [(1,5075492275342802943)] (.branch 17592013553929 [(1,17263629300922324)] (.branch 17590038552577 [(1,604389122549579132174335)] .nil .nil) (.branch 18562141219441 [(1,4865953947829141503)] .nil .nil)) (.branch 19516276228129 [(1,670574145116130322153471)] (.branch 19363860044999 [(1,5076119727636217855)] .nil .nil) (.branch 22318848651233 [(1,10951115071538324)] .nil .nil))))
private def B223 : Prices := (.branch 14581221245407 [(1,3822379662155972607)] B221 B222)
private def B224 : Prices := (.branch 26287347322927 [(1,903226376404516927963135)] (.branch 26284646736769 [(1,1105457142757826)] (.branch 25804109578249 [(1,6764392501280505855)] (.branch 25095114432523 [(1,6578533677799309311)] (.branch 25002180985633 [(1,6872547178365873974935551)] .nil .nil) .nil) (.branch 26182070173697 [(1,3211667274640164)] .nil .nil)) (.branch 26287272114223 [(1,103186305472363348)] (.branch 26287028236801 [(1,6603862283020129620)] .nil .nil) (.branch 26287278852001 [(1,403071609064014)] .nil .nil))) (.branch 28933871456641 [(1,7584840799129698303)] (.branch 28664532418607 [(1,9644386678900456)] (.branch 26289253640329 [(1,6891570106290405375)] .nil .nil) (.branch 28664538574369 [(1,109880731201746)] .nil .nil)) (.branch 29164815462599 [(1,7645381384627552255)] (.branch 29020281962701 [(1,7607492794830290943)] .nil .nil) (.branch 29636893181089 [(1,113608090527506)] .nil .nil))))
private def B225 : Prices := (.branch 35177929621507 [(1,1208704458122897785880575)] (.branch 33466129841689 [(1,8772945141219721215)] (.branch 30394667984293 [(1,7967779844074504191)] (.branch 30155943977227 [(1,7905199777966194687)] .nil .nil) (.branch 33464155087009 [(1,131357963434872660)] .nil .nil)) (.branch 34903034965921 [(1,8562877911639284)] (.branch 33809893605889 [(1,2174404237191571395924)] .nil .nil) (.branch 35177828976643 [(1,8630294042269748)] .nil .nil))) (.branch 38727390183679 [(1,10152152972310347775)] (.branch 37503271367173 [(1,2355405459305755988)] (.branch 35179957592419 [(1,134856504104271)] .nil .nil) (.branch 38609443115183 [(1,10121233855986532351)] .nil .nil)) (.branch 39025480980481 [(1,598390708367374)] (.branch 39025216755163 [(1,10230226421065449471)] .nil .nil) (.branch 39032320966921 [(1,1341140336319206342524927)] .nil .nil))))
private def B226 : Prices := (.branch 29875696205899 [(1,7831734506199187455)] B224 B225)
private def B227 : Prices := (.branch 22377118292621 [(1,5866027297700839423)] B223 B226)
private def B228 : Prices := (.branch 52568276852737 [(1,825392037623774548)] (.branch 45592030963109 [(1,11951677364793245695)] (.branch 45125968032421 [(1,172982877457612)] (.branch 42623676981383 [(1,11173541178607665151)] (.branch 40362385165369 [(1,10580757096790491135)] .nil .nil) .nil) (.branch 45131410797601 [(1,173003741390802)] .nil .nil)) (.branch 52158596639521 [(1,13673063157470593023)] (.branch 50188840314037 [(1,192390554537140)] .nil .nil) (.branch 52163954855983 [(1,13674467781766807551)] .nil .nil))) (.branch 56869325308981 [(1,871996321404374)] (.branch 52574245901449 [(1,3301943038589138260)] (.branch 52569362120707 [(1,3224254210070028)] .nil .nil) (.branch 52638179825929 [(1,13798783012288331775)] .nil .nil)) (.branch 57322175608751 [(1,15026664402780422143)] (.branch 57252928110601 [(1,219469557757302)] .nil .nil) (.branch 57914201493679 [(1,888017756236410)] .nil .nil))))
private def B229 : Prices := (.branch 77514884514817 [(1,1217087040061979988)] (.branch 67090867210753 [(1,17587468294095634431)] (.branch 60954039193633 [(1,15978735650375729151)] (.branch 58324903429319 [(1,15289523484575399935)] (.branch 58324405006849 [(1,57235682780054484)] .nil .nil) .nil) (.branch 66927913244041 [(1,65678592196818900)] .nil .nil)) (.branch 69809830953469 [(1,1096107425744067924)] (.branch 69806204108803 [(1,18299277569898053631)] .nil .nil) (.branch 70359497903131 [(1,4418951718972110164)] .nil .nil))) (.branch 85311592693807 [(1,22363922155125342207)] (.branch 78065109041281 [(1,306431574690041684)] (.branch 78055535560661 [(1,20461790314013917183)] .nil .nil) (.branch 80725882250401 [(1,309449215293202)] .nil .nil)) (.branch 89554135911481 [(1,23476079404379275263)] (.branch 85663993356289 [(1,5380155657406182740)] .nil .nil) (.branch 90246426851311 [(1,23657559320510070783)] .nil .nil))))
private def B230 : Prices := (.branch 57973125091969 [(1,222230312852546)] B228 B229)
private def B231 : Prices := (.branch 114637353027341 [(1,30051494271999279103)] (.branch 105148768830241 [(1,6449124488254780)] (.branch 105136453431343 [(1,27560890448305979391)] (.branch 105135327598339 [(1,1612075023174530)] (.branch 100391178877441 [(1,98517210205062100)] .nil .nil) .nil) (.branch 105148763087161 [(1,27564117350720733183)] .nil .nil)) (.branch 114505855057939 [(1,112368412430190804)] (.branch 109052743337903 [(1,13698187792502887764)] .nil .nil) (.branch 114637196467379 [(1,30051453230744600575)] .nil .nil))) (.branch 121885992462337 [(1,467229637772290)] (.branch 116659383290881 [(1,4008385888046902000222207)] (.branch 116056267548271 [(1,30423454200173953023)] .nil .nil) (.branch 120624165980089 [(1,31620901366684450815)] .nil .nil)) (.branch 133848433688089 [(1,33625581975699969364)] (.branch 122021911573921 [(1,31987311987633946623)] .nil .nil) (.branch 133936225946927 [(1,4107377595705760)] .nil .nil))))
private def B232 : Prices := (.branch 200746474588609 [(1,12312450441434684)] (.branch 161429098526569 [(1,42317669604148903935)] (.branch 154418993799437 [(1,40480012710559612927)] (.branch 153243739944319 [(1,402812116425065)] .nil .nil) (.branch 154910558952481 [(1,40608873566039179263)] .nil .nil)) (.branch 173464694815333 [(1,45472728957670653951)] (.branch 170634534002689 [(1,44730819281600905215)] .nil .nil) (.branch 177841381941439 [(1,46620051227656585215)] .nil .nil))) (.branch 220347044765423 [(1,6757309372806304)] (.branch 210259426850329 [(1,55118247192252645375)] (.branch 209455462582369 [(1,3211650426262990)] .nil .nil) (.branch 210296278968289 [(1,55127907753863151615)] .nil .nil)) (.branch 227524863410431 [(1,14289774888113255764)] (.branch 222743161502209 [(1,58390783328835076095)] .nil .nil) (.branch 232137968839877 [(1,1822437814038927700)] .nil .nil))))
private def B233 : Prices := (.branch 135384753389761 [(1,518974887994082)] B231 B232)
private def B234 : Prices := (.branch 100014120500761 [(1,25125680704361846100)] B230 B233)
private def B235 : Prices := (.branch 39430567424513 [(1,10336486666931535871)] B227 B234)
private def B236 : Prices := (.branch 455049725657599 [(1,6977429126749850)] (.branch 309812544764449 [(1,1187614754930386)] (.branch 294917002483927 [(1,1130515176188385)] (.branch 281472829095937 [(1,73786413310525308927)] (.branch 257547427442917 [(1,15796242216498908)] .nil .nil) .nil) (.branch 309764988023809 [(1,81203033020513386495)] .nil .nil)) (.branch 364740199812481 [(1,95614454939643019263)] (.branch 312222467261059 [(1,19149644658678284)] .nil .nil) (.branch 398356291402081 [(1,6254724916734541140)] .nil .nil))) (.branch 468390612697913 [(1,122785788775081705471)] (.branch 462500435591749 [(1,121241714187763449855)] (.branch 458576489779679 [(1,120213075336804171775)] .nil .nil) (.branch 462950312578561 [(1,1774642864884482)] .nil .nil)) (.branch 562845750335521 [(1,8837428741268127060)] (.branch 482492342279041 [(1,7398215914945294)] .nil .nil) (.branch 562944400171561 [(1,19342622305625530274152447)] .nil .nil))))
private def B237 : Prices := (.branch 890974878143041 [(1,3415403699548322)] (.branch 837826195619873 [(1,219631110224575987711)] (.branch 620119026573601 [(1,162560482102110060543)] (.branch 619621414734601 [(1,162430036144187244543)] (.branch 619512832872961 [(1,151987148331499764)] .nil .nil) .nil) (.branch 803165392557961 [(1,210544988666714128383)] .nil .nil)) (.branch 865606004221027 [(1,226913420370516901887)] (.branch 841184853439009 [(1,220511562219915575295)] .nil .nil) (.branch 884014142844607 [(1,12812492979862267115)] .nil .nil))) (.branch 976175956723459 [(1,61309056354002416980)] (.branch 927018991791619 [(1,14214291207471490)] (.branch 927018437802529 [(1,243012321359306162175)] .nil .nil) (.branch 933196299463321 [(1,3663106540826689364)] .nil .nil)) (.branch 1235374053130249 [(1,323845895783775993855)] (.branch 1125684824561929 [(1,4315125160820726)] .nil .nil) (.branch 1235502106044047 [(1,25980844287097672)] .nil .nil))))
private def B238 : Prices := (.branch 589837553433241 [(1,148179776623570048340)] B236 B237)
private def B239 : Prices := (.branch 2478500341338409 [(1,9500917975130566)] (.branch 1834185187492661 [(1,57598306047769535828)] (.branch 1682525520137089 [(1,441063969950817058815)] (.branch 1682359729292041 [(1,441020508875532795903)] (.branch 1653663339921409 [(1,1622794957576209364)] .nil .nil) .nil) (.branch 1684142224119841 [(1,6455878525792722)] .nil .nil)) (.branch 2251522787246209 [(1,552373590471069940)] (.branch 1929868075662277 [(1,1893843871583247828)] .nil .nil) (.branch 2251793370185731 [(1,590294121233968267263)] .nil .nil))) (.branch 3281481720373471 [(1,50316053045726554)] (.branch 2498088269660161 [(1,686669274925543713862057983)] (.branch 2498083340423329 [(1,9805809805608374100)] .nil .nil) (.branch 2583192781825153 [(1,677168488598772908031)] .nil .nil)) (.branch 3364760402011969 [(1,882051750825025601535)] (.branch 3338761579793281 [(1,12798586055874242)] .nil .nil) (.branch 3364778309851009 [(1,882056445257582903295)] .nil .nil))))
private def B240 : Prices := (.branch 4995261531953281 [(1,840345711432597671)] (.branch 4467597061931389 [(1,17125788737403656)] (.branch 4283420274430081 [(1,67255409535584845140)] (.branch 3737374074929281 [(1,979730189498261438463)] .nil .nil) (.branch 4316397181762597 [(1,264739027148105948)] .nil .nil)) (.branch 4956102629435401 [(1,77817419418975042900)] (.branch 4503043427008771 [(1,154723394011763476401225727)] .nil .nil) (.branch 4957143911251969 [(1,311335075727483663700)] .nil .nil))) (.branch 6729480893431081 [(1,103185373699276574)] (.branch 6676981960152961 [(1,1750330758962337808383)] (.branch 4996137050211721 [(1,1309707350890701389823)] .nil .nil) (.branch 6728301625662241 [(1,103167291593487694)] .nil .nil)) (.branch 7465523790738049 [(1,29304669386577088340)] (.branch 7328374748939401 [(1,1797894605073133044)] .nil .nil) (.branch 7465562179188431 [(1,1957052331901172056063)] .nil .nil))))
private def B241 : Prices := (.branch 3669068152696321 [(1,961824201820424372223)] B239 B240)
private def B242 : Prices := (.branch 1432866183572743 [(1,375617272826493140991)] B238 B241)
private def B243 : Prices := (.branch 14931035806748519 [(1,117218585106847039828)] (.branch 9913943139066121 [(1,2598880710247349223423)] (.branch 9882193061965463 [(1,310327214660547446100)] (.branch 9007128383586337 [(1,2361164662986856726527)] (.branch 8499912109035649 [(1,2085311770750079220)] .nil .nil) .nil) (.branch 9912472249040929 [(1,23057634213275255288)] .nil .nil)) (.branch 13125849002348791 [(1,3440862560871721467903)] (.branch 12850127679304129 [(1,441527025056284880742121471)] .nil .nil) (.branch 13459068142247449 [(1,3528213959081315270655)] .nil .nil))) (.branch 19984526784903229 [(1,4902870571229592180)] (.branch 19811273230465921 [(1,4594167208604882426012)] (.branch 19203035043246529 [(1,75378313556423708500)] .nil .nil) (.branch 19824944927858689 [(1,5196990363168588169215)] .nil .nil)) (.branch 20825292762414277 [(1,20436553964182543828)] (.branch 20665542237824041 [(1,81119141797538635604)] .nil .nil) (.branch 25499472119509441 [(1,6684533619296682901503)] .nil .nil))))
private def B244 : Prices := (.branch 43569866576718863 [(1,334035643754844615)] (.branch 39656083713047041 [(1,608059950266721294)] (.branch 29862281433928609 [(1,1831553261280954684)] (.branch 26917962328787209 [(1,7056382316717594116095)] .nil .nil) (.branch 36028726135226401 [(1,138110116851701202)] .nil .nil)) (.branch 39969052412180831 [(1,10477647275538731761663)] (.branch 39962048273821991 [(1,4902011254922164228)] .nil .nil) (.branch 41330839354467409 [(1,10834631551737504464895)] .nil .nil))) (.branch 72056838124208131 [(1,18889267773232416292863)] (.branch 71494503441104929 [(1,274062263190902226)] (.branch 59724124594169639 [(1,468874194147294445908)] .nil .nil) (.branch 72044397717362689 [(1,18886006595220324745215)] .nil .nil)) (.branch 79938214780354561 [(1,20955323375381266038783)] (.branch 72057024921207049 [(1,17677990114002796020)] .nil .nil) (.branch 107671872975598081 [(1,422647992053547667284)] .nil .nil))))
private def B245 : Prices := (.branch 26453750265769487 [(1,202812085370899399)] B243 B244)
private def B246 : Prices := (.branch 316230176406125327 [(1,2482617704905687900500)] (.branch 184857070857833677 [(1,48459171982955951423487)] (.branch 144096290353447171 [(1,35351623233379039284)] (.branch 142988158861050121 [(1,37483487916471122919423)] (.branch 124496134874442853 [(1,32635914780525947256831)] .nil .nil) .nil) (.branch 176105463604117633 [(1,2700283775263137038)] .nil .nil)) (.branch 237202931113050913 [(1,3637111610400113998)] (.branch 201320752898213807 [(1,52775027447749360222207)] .nil .nil) (.branch 238897988542849799 [(1,62625674308576817709055)] .nil .nil))) (.branch 554532065670323869 [(1,145367253823081380315135)] (.branch 430690178404434721 [(1,112902846127652135501823)] (.branch 317257210246840447 [(1,83167074122947742138367)] .nil .nil) (.branch 548307355507166377 [(1,33629517804439537788)] .nil .nil)) (.branch 639506248378616041 [(1,167642725974963923451903)] (.branch 571847907889422601 [(1,35073338350551252860)] .nil .nil) (.branch 819313314674174113 [(1,12562804158337336398)] .nil .nil))))
private def B247 : Prices := (.branch 27348935559272202241 [(1,7169359363249852184264703)] (.branch 3458056424574486529 [(1,868737545723501938464084)] (.branch 1722763193961351169 [(1,26415702307407384590)] (.branch 1693350128355640847 [(1,51929403936239652640)] .nil .nil) (.branch 2645194608183919369 [(1,693421895367765359067135)] .nil .nil)) (.branch 13782140751095267329 [(1,865591943919455296353620)] (.branch 9151314436407951361 [(1,2245122475065417400564)] .nil .nil) (.branch 18444474670973460481 [(1,4835108368147666824331263)] .nil .nil))) (.branch 187808817181058275199 [(1,49232954571111340493766655)] (.branch 110680464388570218497 [(1,54307214526658453875860)] (.branch 36598555129194455041 [(1,8978845525029039636724)] .nil .nil) (.branch 147572826618903134209 [(1,9051133365959392231484)] .nil .nil)) (.branch 430111778511173713967 [(1,112751222066033122074165247)] (.branch 216748961288031436801 [(1,56819439707889712968761343)] .nil .nil) (.branch 6935913847118983987201 [(1,1818208199539158938340818943)] .nil .nil))))
private def B248 : Prices := (.branch 988151382786968329 [(1,259037956089307025637375)] B246 B247)
private def B249 : Prices := (.branch 123518922948649057 [(1,32379744537450658398207)] B245 B248)
private def B250 : Prices := (.branch 7810356878557729 [(1,1916140887539496180)] B242 B249)
private def B251 : Prices := (.branch 233299856578561 [(1,894316116884482)] B235 B250)
private def B252 : Prices := (.branch 10731501265399 [(1,42124719633779540)] B220 B251)
private def B253 : Prices := (.branch 196065786179 [(1,53894152928213363326975)] B189 B252)
private def B254 : Prices := (.branch 3129469103 [(1,24568418771284)] B126 B253)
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C127 : B127.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C128 : B128.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C129 : B129.valid=true := branch_valid (by decide +kernel) C127 C128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C130 : B130.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C131 : B131.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C132 : B132.valid=true := branch_valid (by decide +kernel) C130 C131
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C133 : B133.valid=true := branch_valid (by decide +kernel) C129 C132
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C134 : B134.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C135 : B135.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C136 : B136.valid=true := branch_valid (by decide +kernel) C134 C135
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C137 : B137.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C138 : B138.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C139 : B139.valid=true := branch_valid (by decide +kernel) C137 C138
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C140 : B140.valid=true := branch_valid (by decide +kernel) C136 C139
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C141 : B141.valid=true := branch_valid (by decide +kernel) C133 C140
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C142 : B142.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C143 : B143.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C144 : B144.valid=true := branch_valid (by decide +kernel) C142 C143
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C145 : B145.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C146 : B146.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C147 : B147.valid=true := branch_valid (by decide +kernel) C145 C146
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C148 : B148.valid=true := branch_valid (by decide +kernel) C144 C147
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C149 : B149.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C150 : B150.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C151 : B151.valid=true := branch_valid (by decide +kernel) C149 C150
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C152 : B152.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C153 : B153.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C154 : B154.valid=true := branch_valid (by decide +kernel) C152 C153
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C155 : B155.valid=true := branch_valid (by decide +kernel) C151 C154
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C156 : B156.valid=true := branch_valid (by decide +kernel) C148 C155
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C157 : B157.valid=true := branch_valid (by decide +kernel) C141 C156
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C158 : B158.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C159 : B159.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C160 : B160.valid=true := branch_valid (by decide +kernel) C158 C159
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C161 : B161.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C162 : B162.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C163 : B163.valid=true := branch_valid (by decide +kernel) C161 C162
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C164 : B164.valid=true := branch_valid (by decide +kernel) C160 C163
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C165 : B165.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C166 : B166.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C167 : B167.valid=true := branch_valid (by decide +kernel) C165 C166
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C168 : B168.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C169 : B169.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C170 : B170.valid=true := branch_valid (by decide +kernel) C168 C169
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C171 : B171.valid=true := branch_valid (by decide +kernel) C167 C170
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C172 : B172.valid=true := branch_valid (by decide +kernel) C164 C171
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C173 : B173.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C174 : B174.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C175 : B175.valid=true := branch_valid (by decide +kernel) C173 C174
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C176 : B176.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C177 : B177.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C178 : B178.valid=true := branch_valid (by decide +kernel) C176 C177
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C179 : B179.valid=true := branch_valid (by decide +kernel) C175 C178
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C180 : B180.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C181 : B181.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C182 : B182.valid=true := branch_valid (by decide +kernel) C180 C181
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C183 : B183.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C184 : B184.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C185 : B185.valid=true := branch_valid (by decide +kernel) C183 C184
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C186 : B186.valid=true := branch_valid (by decide +kernel) C182 C185
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C187 : B187.valid=true := branch_valid (by decide +kernel) C179 C186
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C188 : B188.valid=true := branch_valid (by decide +kernel) C172 C187
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C189 : B189.valid=true := branch_valid (by decide +kernel) C157 C188
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C190 : B190.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C191 : B191.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C192 : B192.valid=true := branch_valid (by decide +kernel) C190 C191
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C193 : B193.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C194 : B194.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C195 : B195.valid=true := branch_valid (by decide +kernel) C193 C194
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C196 : B196.valid=true := branch_valid (by decide +kernel) C192 C195
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C197 : B197.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C198 : B198.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C199 : B199.valid=true := branch_valid (by decide +kernel) C197 C198
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C200 : B200.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C201 : B201.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C202 : B202.valid=true := branch_valid (by decide +kernel) C200 C201
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C203 : B203.valid=true := branch_valid (by decide +kernel) C199 C202
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C204 : B204.valid=true := branch_valid (by decide +kernel) C196 C203
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C205 : B205.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C206 : B206.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C207 : B207.valid=true := branch_valid (by decide +kernel) C205 C206
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C208 : B208.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C209 : B209.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C210 : B210.valid=true := branch_valid (by decide +kernel) C208 C209
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C211 : B211.valid=true := branch_valid (by decide +kernel) C207 C210
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C212 : B212.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C213 : B213.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C214 : B214.valid=true := branch_valid (by decide +kernel) C212 C213
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C215 : B215.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C216 : B216.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C217 : B217.valid=true := branch_valid (by decide +kernel) C215 C216
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C218 : B218.valid=true := branch_valid (by decide +kernel) C214 C217
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C219 : B219.valid=true := branch_valid (by decide +kernel) C211 C218
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C220 : B220.valid=true := branch_valid (by decide +kernel) C204 C219
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C221 : B221.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C222 : B222.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C223 : B223.valid=true := branch_valid (by decide +kernel) C221 C222
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C224 : B224.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C225 : B225.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C226 : B226.valid=true := branch_valid (by decide +kernel) C224 C225
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C227 : B227.valid=true := branch_valid (by decide +kernel) C223 C226
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C228 : B228.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C229 : B229.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C230 : B230.valid=true := branch_valid (by decide +kernel) C228 C229
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C231 : B231.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C232 : B232.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C233 : B233.valid=true := branch_valid (by decide +kernel) C231 C232
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C234 : B234.valid=true := branch_valid (by decide +kernel) C230 C233
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C235 : B235.valid=true := branch_valid (by decide +kernel) C227 C234
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C236 : B236.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C237 : B237.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C238 : B238.valid=true := branch_valid (by decide +kernel) C236 C237
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C239 : B239.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C240 : B240.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C241 : B241.valid=true := branch_valid (by decide +kernel) C239 C240
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C242 : B242.valid=true := branch_valid (by decide +kernel) C238 C241
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C243 : B243.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C244 : B244.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C245 : B245.valid=true := branch_valid (by decide +kernel) C243 C244
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C246 : B246.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C247 : B247.valid=true := branch_valid (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C248 : B248.valid=true := branch_valid (by decide +kernel) C246 C247
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C249 : B249.valid=true := branch_valid (by decide +kernel) C245 C248
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C250 : B250.valid=true := branch_valid (by decide +kernel) C242 C249
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C251 : B251.valid=true := branch_valid (by decide +kernel) C235 C250
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C252 : B252.valid=true := branch_valid (by decide +kernel) C220 C251
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C253 : B253.valid=true := branch_valid (by decide +kernel) C189 C252
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem C254 : B254.valid=true := branch_valid (by decide +kernel) C126 C253
def table := B254
theorem valid : table.valid=true := C254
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
private def a2 : Tree := (.step 1 true [] [a0])
private def a1 : Tree := (.step 1 true [] [a2])
private def a3 : Tree := (.step 1 true [] [a1])
private def a4 : Tree := (.step 1 true [] [a3])
private def a22 : Tree := (.step 1 true [] [a4])
private def a7 : Tree := (.step 1 true [] [a22])
private def a9 : Tree := (.step 1 true [] [a0,a0])
private def a5 : Tree := (.step 1 true [] [a9])
private def a12 : Tree := (.step 1 true [] [a5])
private def a10 : Tree := (.step 1 true [] [a0,a1])
private def a31 : Tree := (.step 2 true [] [(.step 2 true [] [a0])])
private def a16 : Tree := (.step 1 true [] [a0,a0,a0])
private def a65 : Tree := (.step 4 true [] [a2])
private def a32 : Tree := (.step 1 true [] [a10])
private def a6 : Tree := (.step 1 true [] [a0,a2])
private def a11 : Tree := (.step 1 true [] [a6])
private def a63 : Tree := (.step 2 true [] [a2])
private def a48 : Tree := (.step 2 true [] [a0,(.step 2 true [] [a0])])
private def a34 : Tree := (.step 1 true [] [a6,a1])
private def a35 : Tree := (.step 1 true [] [a2,a1])
private def a15 : Tree := (.step 1 true [] [a2,a0])
private def a62 : Tree := (.step 2 true [] [a0,a0,a0])
private def a30 : Tree := (.step 1 true [] [a1,a0])
private def a56 : Tree := (.step 1 true [] [a30])
private def a8 : Tree := (.step 1 true [] [a2,a2])
private def a55 : Tree := (.step 1 true [] [a8])
private def a33 : Tree := (.step 1 true [] [a2,a3])
private def a46 : Tree := (.step 1 true [] [a0,a3])
private def a25 : Tree := (.step 1 true [] [a46])
private def a59 : Tree := (.step 1 true [] [a7])
private def a13 : Tree := (.step 1 true [] [a59])
private def a41 : Tree := (.step 1 true [] [a13])
private def a20 : Tree := (.step 1 true [] [a1,a1])
private def a44 : Tree := (.step 1 true [] [a3,a2])
private def a57 : Tree := (.step 2 true [] [a0,a0])
private def a39 : Tree := (.step 1 true [] [a0,a9])
private def a64 : Tree := (.step 1 true [] [a0,a4])
private def a40 : Tree := (.step 1 true [] [a64])
private def a66 : Tree := (.step 4 true [] [a0,a0])
private def a18 : Tree := (.step 1 true [] [a0,a0,a2])
private def a38 : Tree := (.step 1 true [] [a1,a2])
private def a26 : Tree := (.ref 0)
private def a54 : Tree := (.step 1 true [] [a11])
private def a21 : Tree := (.step 1 true [] [a54])
private def a45 : Tree := (.step 1 true [] [a9,a0])
private def a50 : Tree := (.step 1 true [] [a1,a3])
private def a29 : Tree := (.step 1 true [] [a0,a2,a0])
private def a14 : Tree := (.step 1 true [] [a9,a2])
private def a42 : Tree := (.step 1 true [] [a2,a0,a0])
private def a27 : Tree := (.step 1 true [] [a15])
private def a23 : Tree := (.step 1 true [] [a0,a2,a2])
private def a37 : Tree := (.step 1 true [] [a3,a0])
private def a53 : Tree := (.step 1 true [] [a16])
private def a36 : Tree := (.step 1 true [] [a0,a0,a1])
private def a47 : Tree := (.ref 1)
private def a61 : Tree := (.step 4 true [] [(.step 2 true [] [a0])])
private def a43 : Tree := (.step 1 true [] [a12])
private def a60 : Tree := (.step 1 true [] [a37])
private def a52 : Tree := (.step 1 true [] [a14])
private def a24 : Tree := (.step 1 true [] [a43])
private def a17 : Tree := (.step 1 true [] [a35])
private def a49 : Tree := (.step 1 true [] [a20])
private def a58 : Tree := (.step 1 true [] [a21])
private def a19 : Tree := (.step 1 true [] [(.step 1 true [] [a32])])
private def a51 : Tree := (.ref 2)
private def a28 : Tree := (.step 1 true [] [a55])
private def atom (i : Nat) : Tree := (if i<33 then (if i<16 then (if i<8 then (if i<4 then (if i<2 then (if i<1 then a0 else a1) else (if i<3 then a2 else a3)) else (if i<6 then (if i<5 then a4 else a5) else (if i<7 then a6 else a7))) else (if i<12 then (if i<10 then (if i<9 then a8 else a9) else (if i<11 then a10 else a11)) else (if i<14 then (if i<13 then a12 else a13) else (if i<15 then a14 else a15)))) else (if i<24 then (if i<20 then (if i<18 then (if i<17 then a16 else a17) else (if i<19 then a18 else a19)) else (if i<22 then (if i<21 then a20 else a21) else (if i<23 then a22 else a23))) else (if i<28 then (if i<26 then (if i<25 then a24 else a25) else (if i<27 then a26 else a27)) else (if i<30 then (if i<29 then a28 else a29) else (if i<31 then a30 else (if i<32 then a31 else a32)))))) else (if i<50 then (if i<41 then (if i<37 then (if i<35 then (if i<34 then a33 else a34) else (if i<36 then a35 else a36)) else (if i<39 then (if i<38 then a37 else a38) else (if i<40 then a39 else a40))) else (if i<45 then (if i<43 then (if i<42 then a41 else a42) else (if i<44 then a43 else a44)) else (if i<47 then (if i<46 then a45 else a46) else (if i<48 then a47 else (if i<49 then a48 else a49))))) else (if i<58 then (if i<54 then (if i<52 then (if i<51 then a50 else a51) else (if i<53 then a52 else a53)) else (if i<56 then (if i<55 then a54 else a55) else (if i<57 then a56 else a57))) else (if i<62 then (if i<60 then (if i<59 then a58 else a59) else (if i<61 then a60 else a61)) else (if i<64 then (if i<63 then a62 else a63) else (if i<65 then a64 else (if i<66 then a65 else a66)))))))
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

namespace PP77After487
open Finset OMA.ElevenCensusReplay OMA.ElevenPartitionBridge OMA.ElevenReplaySound
open OMA.ElevenGuidedFullChunks

def residual : Node := ⟨[37,47,71,127,383,487],[1],2254985558610033,52,488⟩

private theorem single_cost {U : Finset Nat} (total : ∑ r∈U, cost r = 1) (j : Nat)
    (pos : 0<j) : ([1] : List Nat).count j = count U j := by
  have small (r : Nat) (hr : r∈U) : cost r≤1 := by
    rw [←total]
    exact Finset.single_le_sum (f:=cost) (fun _ _=>Nat.zero_le _) hr
  have high (k : Nat) (hk : 1<k) : count U k=0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p h
    obtain ⟨mem,eq⟩:=Finset.mem_filter.mp h
    have := small p mem
    omega
  have sum := (partition_value U (fun p hp=>(small p hp).trans (by decide))).trans total
  change count U 1+2*count U 2+3*count U 3+4*count U 4+5*count U 5=1 at sum
  rw [high 2 (by decide),high 3 (by decide),high 4 (by decide),high 5 (by decide)] at sum
  by_cases one : j=1
  · subst j
    have h : count U 1=1 := by omega
    rw [h];decide
  · rw [high j (by omega)]
    simp [Ne.symm one]

set_option maxRecDepth 60000 in
set_option maxHeartbeats 2000000 in
theorem uniform (closed : Closed true (81,residual)) : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1.H3 := by
  refine ⟨0,?_⟩
  intro p U prime large pr bal no total
  have hp : Odd p := prime.odd_of_ne_two (by omega)
  have dvd : 257 ∣ (2:Nat)^(8*p)+1 := by
    have h := hp.nat_add_dvd_pow_add_pow (256:Nat) 1
    rw [one_pow] at h
    rw [pow_mul,show (2:Nat)^8=256 by decide]
    exact h
  have restored : (2^(8*p)+1)*2^52*(∏ r∈U,(r+1)) =
      2^(8*p+1)*2254985558610033*(∏r∈U,r) := by
    calc
      _ = ((2^(8*p)+1)/257*257)*2^52*(∏r∈U,(r+1)) := by rw [Nat.div_mul_cancel dvd]
      _ = 257*(((2^(8*p)+1)/257)*2^52*(∏r∈U,(r+1))) := by ring
      _ = _ := by rw [bal];ring
  let O := ([37,47,71,127,383,487] : List Nat).toFinset
  have disj : Disjoint O U := by
    apply Finset.disjoint_left.mpr
    intro r slot mem
    have h : ∀q∈O,q≤487 := by decide
    exact (h r slot).not_gt (pr r mem).1
  have den : denominator 1 O=2254985558610033 := by decide
  have state : State (8*p) 52 1 O U :=
    ⟨by decide,fun r h=>⟨(pr r h).2.1,by have := (pr r h).1;omega⟩,
     disj,no,total,by simpa only [den] using restored⟩
  have st : Realizes true (8*p) residual U := by
    refine ⟨state,den.symm,by decide,by decide,single_cost total,by decide,
      fun r h=>(pr r h).1,?_,by decide⟩
    apply Finset.disjoint_left.mpr
    intro r old mem
    have h : ∀q∈(excluded true).toFinset,q≤487 ∨ q=661 := by decide
    rcases h r old with low | eq
    · exact low.not_gt (pr r mem).1
    · exact (pr r mem).2.2 (by simp [eq])
  exact (close closed (8*p) U (by omega) st).elim
end PP77After487

namespace PP77After487
open OMA.ElevenGuidedFullChunks OMA.ElevenCensusReplay
private def box0 : Box := ((78,⟨[37, 71, 127, 751, 15583, 98047],[1],295150476921383074809,69,98048⟩),PP77ShapeBook.unpack 270 0x1a3f65fc4df93fe09f87c3e0fb269cd887ccb4f93fe4bf8b65e2f88aa93f0162045fc47bcbf97d13f9e589f515c2fecbf8ac82a8bfa1fe69813a1feb47f805e1e9cbdbe05e5d07f9160adf43fc8ff124fcbca89fa927e01b91fe5c8ff11fe4bf91fec7f800bed3e99783cbfa612fe8bf92fe5365fc3ef390f80d493f758ad0ff2fd6c4be2f2fe993d3c1fd48cc93f36e3e2310bc3dbe3e089f172727f791fe49f83e0390f191fe5f24fc45e1f2dc817a27ea49fa788f0ff1185e17c8ff2f87d3d1c934c3c3e1f15e878787e43c3e1d826)
private def box1 : Box := ((79,⟨[37, 71, 127, 383, 751, 15583],[1],1152943309442305401,61,15584⟩),PP77ShapeBook.unpack 225 0x2afc09f81fe07f8a82c461f0f96d161e1f03fca221f059061f504fc2a558781fe1f0d887878787e16247fd8ff0f81fe07fa844a45fc13f50f0f88787879ac661f54591fe47ffacbc8d9798ff23fc3c3e1e07f88c46a4e5eaf94c8ff2fc9b60f0fb2f665e8b2f12fe47faa97f4c3c3ea1f898493f25fc25fd9bf17d74649fa3fea03550cdbeb64f9bc554faf4c5621e1e1ea34f1781f0787cec3e0f0f0f9ec487f8787c3e46a1e1f0f0f0f0f0f88f546de23fe961e1f0f827e08d531e1f57181788ff2f0ff189c)
private def box2 : Box := ((73,⟨[37, 47, 71, 127, 8191, 12241, 15583, 1048573],[1],19807040747235083636647820517,95,1048574⟩),PP77ShapeBook.unpack 214 0x1bdfa4c13f4981fe59a5a827e07f8ac66eb03fc562b28d4a7f5a3fc4f292fe03edf53a62229e238ecdf8165f524ff46111fe2f43fc56c4bd3c07f81fe08d4413f503fd4461f0fa88c4607fcacf43c3c1bf2a81fe10234dfe5649f970893f1709bf17dbdbe4e1722c440dcbc0f892d17f6181fe6b79a48b1027e09f82fe2305aa82c17fb5d0c3e0b0d87c0ff550597b73bd0f0f94e5168bf88803f21f03fc0ff51150b7993f458a00)
private def box3 : Box := ((73,⟨[37, 47, 71, 127, 12241, 15583, 524287, 1048447],[1],1267650607677759091538765404791,101,1048448⟩),PP77ShapeBook.unpack 81 0x131f8ec3e1f499659bf1291fee99a30f0f03fc1988f27f0f880e643e1f41a2c86d1be03e34b107c3e07fa88ac3ec9e81fea0f0fa8cd93f1d8edb7f580)
private def box4 : Box := ((74,⟨[37, 47, 71, 127, 8191, 12241, 15583, 524287],[1],9903529818377585818638450423,94,524288⟩),PP77ShapeBook.unpack 201 0x4cfd5753149fc23f4bec44607f81e1e1e1f10d8a9e92cfc13fc18ec22303fe00ff1118805fd0311854627cbe5e5e22f37d13f11aaa7cbcbc7c1af89aa8167e0ff87d1307c3ebb305e83e1f91191d17f11ff6182fea2328a60bc0b78465cb93847fe8c45fd0ff12fe2352fd7b7aa97803ffa625e04fc0ff9504fa89f97b27e87f8bca3f0d197c462e0d82f2fb7a7d53c03e5dd35)
private def box5 : Box := ((74,⟨[37, 47, 71, 127, 487, 16381, 391711],[1],37779061825910618380941,76,391712⟩),PP77ShapeBook.unpack 292 0x155f96cdd637f66fd43d3dbd38133f27feacb2f10ff50a89fa37ea5157ac552efc3e07f8a899f94c97f17893f46fca00bc277e23f5a37e8df8049fb2c232f4e9e43fc0a07f846a07fcac1622b4f2f4f4f27c8ff23fe3e05e9cbc5f2f6f17a517f20ff70ebc2e27c9c5f5b902e09fc86aa827e0a6faa9546f1b85c5c6e2de82c564df827e5b01fe5b281ff2a2f92fe0b0f806f343fc09e17491fe032f05e22ffa49fe2fedf52f02e25f50f2f03c0ff5481e07f9ecacbf827e09f94c16041187979787827e118bc2a)
private def box6 : Box := ((74,⟨[37, 47, 71, 127, 487, 8191, 24481, 131071],[1],154745377091458770285281391,88,131072⟩),PP77ShapeBook.unpack 118 0x91fa2fe1f07c0ff3da944bf87f168b10f97d7c5f52f1793c93f43fc6f05e2f97807c0ff90f8561e1f65a878787878787d4630bf87c0ff2a2c3c3e1f59acc51689f87e761e1f14580cbe47f82fe9f2782f13c23fcbeaa17a7dbc91b48e87f8)
private def box7 : Box := ((73,⟨[47, 8191, 12241, 36037, 36067, 131071],[1],618972454283565631196391123,90,131072⟩),PP77ShapeBook.unpack 194 0x51f937e1f501849faa1fe8f91fe52978801ff2f88ff17a7cde5e137e1dc27ea1f6e0fe8c85f49e87f845e49ff23fc93f124fc2f9447fa897850f0fbcd551bf26fc3f21e1f118ec43fc469f52f927e027e5fc61be437d223ff51bf5ac58ff43fd43e9f178de1b807f8787c2b59b7c11fe9e1327a2ff33d3789f0f8dad3d3323fc46132fa7fa61f4f8be87f88f469e0bcbd3d24f2f1)
private def box8 : Box := ((71,⟨[47, 71, 127, 72073, 97927, 131071, 262111],[1],79228460224716592887159800379,97,262112⟩),PP77ShapeBook.unpack 168 0x19ff0f0f0f0fe80ffdc5c937ede5f17b74a6cbc762cff91ffa47f897cbe49f978fac69d7938a164df81fe230fa96d4abf04fc1f1d9903fc0ff10f88d96552fa1fe20a64df957e59f97c0324fd3fe317cbc1468c050da4d3eb9e65a6de0f03fc461f50f7dadec2de9c3dc649fa1fe49f88c462392f169a30a5f23fd48ff13c169eed3c3f361f6b23fc454)
private def box9 : Box := ((72,⟨[47, 8191, 12241, 72073, 131071, 144271],[1],4951813899171548615931357771,93,144272⟩),PP77ShapeBook.unpack 179 0x27fc13f51181feae35b181fe1e1fcd80ff9078787f0610f0f81fe10f83c3e30b905fdf64bf827eaaa289f97da07f97803fd0b097f24fe3e08fff58787c3c3e018787c03093f11fe89f94fed1a1fea5f0188dfa891fe0301789e2b617f48ff4f8e80f82d517a5e34cbc1f0f87c3db7aaa34f24fd0ff54f91fe47f8aa5997b53c2f979b32f8787c3f0310f31b7cbe5fd69a3c)
private def box10 : Box := ((73,⟨[127, 8191, 12241, 72073, 106783],[1],75559076372451996247893,77,106784⟩),PP77ShapeBook.unpack 226 0x4bf83fe1f15981fe03fd163b990f80ff515a2c97f45fcbc8ff2f08787c3ea2392fd1fe5e10f0fc8cd3e9e1a603fd6760b43fd8ff4fc27f1c3b21ffa3178f8be2f69a450ff2986dbcbe5f517849f87c13f907c2650fa84c93f03fc0ff4580c517247f81ff4b0f0fc0c64be49fc1fe24fc47faa7011a7c8ff57cbe256d4bd1e5f6f98ff12fc82fa1ff49fa1fe37c3e0f81fe5351d13e89f927e5ee5a9784d5e91fed185e0fce9797a797c8ff14f1182f07878787c3ea2337ac61e1e1f15e2c5f4fa2c3d3c)
private def box11 : Box := ((73,⟨[47, 71, 127, 8191, 72073, 97927],[1],18889753095497505765669,75,97928⟩),PP77ShapeBook.unpack 191 0x2afd1bf097f4f2edf2e49f9788e48781fe1127f329e5f0fc979d307c3ea0b52bfcbc03fc3c3c3c3c3c3eb307c743e43d0f81fe1f0f827e519c81622b30f87c3e1e7350f81fe1e07f81fe9d88a81f11eeaac3c3e1f0f0f0f03fe96134e8787c3e07fa2c3c3c3c3e23dc1c8781fe1f0f0f96d52a324fd0ffdd2f87d3c3c3edb0bc70cbc06fd6717f08c93ff1a7844fc8ffd18d18bc4597d3cbd878787e6c23fcae)
private def box12 : Box := ((74,⟨[47, 71, 127, 8191, 12241, 72073],[1],2361243248971018902627,72,72074⟩),PP77ShapeBook.unpack 161 0xabf55d4c3c3e07f81fe0b03fcb20f0f03fca221e1f0f87c3f21f118ce87878787cb6251fdcc3e07f81fe07f9b30f83e1f29a8787c3c3c3f372130f0f03fd665361e1e1e1e1f0f87c3e1f10f0f96c528b0f0f0f0f03fc2350f0f8787c3ea230f0f91c878787c3c3e1f9103fc3e2030ff6c3c3e17b20f0f0f0f0f0f0f87c3ce62bd23fc5f219797cbc093f0f0f87dc7bbd09ab60)
private def box13 : Box := ((74,⟨[47, 71, 8191, 12241, 36037, 48767],[],151118565903738802438141,78,48768⟩),PP77ShapeBook.unpack 112 0x9f81fe2304fc44607fac89ec0ff03fca673503fcd7320f81fe21fd487c3e07fc0dc6aa1f11881fe07f816a07f81fea2350f49e878787cc7a1f0f81fe07f827e1e07fa88e56a5312987c57207f81fe2a03fc162b919a2c3c3e07f81feaa118c3c3c3c3c3c3c3c3e1e1fd0f81feb238b5)
private def box14 : Box := ((70,⟨[47, 71, 487, 75181, 97927, 131071, 524221],[1],633827563338063172931091441933,100,524222⟩),PP77ShapeBook.unpack 228 0x45fcabf44fc3c3e36a47fa1ff0df92fe87f8ccbcbda6010fb565f4701d97d0ff43fe413c320b63fcbc3e49fb7a974f93fea89f8a9e22fe501066f11fede4bfb37e09f8a6aa33164fe649f6e5e02f87c0ff15841627c5c0f03fc5997c0ff17a784d3d3e4ffa27e0b54f93d0ff0a89fa87ca612f9721fe27d7c61e1f0f827e03fc2301fe5b04609fa82fea1f02d263ad972d4f06c1f503fc9d2f2f87c330f2f4f4fb7c93f11ff5b28bcbe3b754f127e1f999ccde2b0)
private def box15 : Box := ((72,⟨[47, 71, 487, 8191, 75181, 97927, 131071],[1],9903612353000119128151237743,94,131072⟩),PP77ShapeBook.unpack 214 0x28fc0ff0f81ff2d0f0f0fb5887c468b0f03fc0ff1d0f87c8b0f0f0f83c3c3c3c3eaf303fc461e07fa8426a1f0f0fdd87c3e1f118a8787c3e09f81fea330f4987c3d461ea35d10f0f0fe89ff0f81fe11d0fa2fb60b55b2fe8bf81fe28b3987d51687f91fe87f9be5e89f88c1647f97d3e1f0f916268cd31780ff09780b6f8787a6f3c5f15b781e1f55190ff0f0f0f87c760bd2f0f0f87c3c3c3e1f1182c43c3c3c3e1b11a8787878787aec9e0787c3e1f04fc33917187c0ff81aa2c861e1e1f5458787878787accdf6f8)
private def box16 : Box := ((71,⟨[487, 12241, 75181, 106783, 131071, 262111],[1],1267658618416785760334946426591,101,262112⟩),PP77ShapeBook.unpack 188 0x7fc1fe47fb7c3d3d3ebd3af29787c3cbf489f927e5e07f98ff512f1783f225f52f2fa1febab55297c3e1e9f7983c8ff03fc2308d3f43194f4fa7cbc8ff0f87eec3e07f827e5058b0d43c3e1b92f937e44fc4687ff2e3e07e8d3e5f2f68c47e314fa7d4be87f953c4bf9544612f8f4c2f0be3187d5bc7a1fe07faca91ff5e9e9e47fa7a7d4be1f2fe8c2f05f0fa7972f2fb797a453c871e9edf6fb797d5b8be0f0f0f8acde1f1b)
private def box17 : Box := ((73,⟨[47, 71, 8191, 12241, 75181, 93503],[],604472847117325007405797,80,93504⟩),PP77ShapeBook.unpack 193 0x3fc3e07fa878781fe22878787c57a1f03fc456fb0f81fe07f88c258cd161f03fc13f0f5d87c3e3399c881fe1f10f84d643c3c3c3e25b0f82fe21b71a878787eacc61f0f82c3ea730fee8781fe1f03fc3e1f0587a8c3e8b0f87f543c0ff078781fe228787c3c3c3e0310f0fccd43c3e1f04c3c3c3dc61f0fa8787c1f20c3d461f03fc13f0f887c3c3d36a1f50fc18781fea9b50f0f0f0f87827e08c07f87878787c474303e1e07f82df621e1e1e1f1de8787878787f443c3c3c3d3723)
private def box18 : Box := ((73,⟨[47, 71, 487, 8191, 12241, 75181, 131071],[1],1237964185700312051300451369,91,131072⟩),PP77ShapeBook.unpack 133 0x8bf87c3e1f0f81fe1e1f04c0ff0f87827ea5b0f92c516a1f22c3c3c3c3c3e07f82c0ff14d640621f0f87c1e1e07fa96a1f10f0f0fa8ce43e07f81fea1f07c3c3e23150fa87e443e1e1f07878787c13f0fa88c16a90f0f917321e1e1f0f87d43c3e0f0f8781fe25ad8c3c3c3e09e87878787c8c860f0f0f0f91c7f66)
private def box19 : Box := ((74,⟨[47, 71, 8191, 12241, 37591, 46751],[],151118605630680170342239,78,46752⟩),PP77ShapeBook.unpack 200 0x5fc13f02fe078787b0c640ff05fc078787c0ff556887d4161e6b0f87c0ff0f83c3c13f190f81fe23281fe09fa84623288cd62330f0f86c6607f87c5621f03fc696a27b04fc0ff07eae40ff08c3ecb8187c3e2305e84c3e07f81fe1e1e1e1e09f943721f0f81fe210f0f49878787c3e09f8085607f827e1f15e81fe1f0f0f03fd4ab21e1fab29abcc3c3e1f5458787d5361f0f87c0ff07878787d8c261f5d90f0f878787e9650f87c3e1f191c87c3e2130f0f888d161e1e1e1e1f9d)
private def box20 : Box := ((75,⟨[37, 47, 71, 127, 487, 8191, 24481],[1],1180622541152953515921,71,24482⟩),PP77ShapeBook.unpack 228 0xd9f827e03fc0ff298281fe1f0f81fea2a0391187827e07f96c08c09fcce6c3c3c0ff0daa87d40ff4a87c0620bf80c17f01fe1e1f3580c1303fd5161e1f11878787d51607f80ff06fc0ff02c5e607f8644a81ff21f0f87c63081fe1f05fc17f5027ea2201f0fb58aa85ec3c3e23127c97f0f87acc3e1f05a878787c1f0f35a6649f87f49687f937e1e1f5bd87bec8ff524fd63e63fc3f13592a7b4c1e1e1e1e1f03fd44560ff5e5831fe1e731d97d4bc3781e1e1fa5878787827e1e1f56d88e4ab4f0787eae3c)
private def box21 : Box := ((75,⟨[37, 71, 127, 487, 8191, 12241, 18047],[],75558742326816302780027,77,18048⟩),PP77ShapeBook.unpack 164 0x37e209f87c3e13551187c3e09fa81fea4b027e09f80ff511881fe2bed80f86c3e031188b0fe0c07f81fecb3d882fe1f59e4c3c3e1f03fc4f67b101febb1d0f87c1f0f0feaa8c81fe1e1f03fc13f50fa82c3e1e1f22c3e2981fe07f87d4563350f8cd443e1f03fc22321f0f81fe23101ccecb209f846230fe8827e511887c0ff110d87c3c3e1f03fc413f7db6c3e07f8c9e61f1d32d5161e1e1f7b)
private def box22 : Box := ((75,⟨[47, 71, 127, 8191, 12241, 36037],[1],1180638005399644918263,71,36038⟩),PP77ShapeBook.unpack 215 0xabf29fd9bf6980c9c55827e04fc287c13f374377b03fc40ff1187c669988787cd7a07f81fe51187c0ff11b2d451609f81feaa249f927e0ff81fe4fab464df847f9784fb7970a4e9c5f2e23fcd427e49f9780f2f227e07cbe9e03297bac69978be8ff23fc46a5ed33861e730f4fa7a7a2d3d5303fc3e6b0f03fd43621f0f81fe20e878787c3c3ecb59b992fe5e47f8787e9607fa8c83e5f43fe64bee9b4625fc8ff0f81fea2b1458be0f2f97805e17e8c47fe8c4e)
private def box23 : Box := ((75,⟨[37, 47, 71, 127, 8191, 12241, 15583],[1],18889520088000629080329,75,15584⟩),PP77ShapeBook.unpack 258 0xaff25fdbc97f17ca10ff285c5f2f9797d7a6a5ea1aad1ff2a7fd628df92fe47f87c1f00c0ff4fe18a7a7f8c08ffa1fe0f2e008ff51ff210ff05e11fecdf846a2a72f17cbfa3178bda60bf8827e5158608fd2b08fc13f9d07c56027ea0b62a56c328be47fa79397a72f2edf46fc47f85f921fe5f29593f2f288ffd19a34e2b87fc17f08c0ff240ff550c1fe5f24fc23047f92ffa1f05fd3c5a323fcbcb83186e23fd3c9e06c93f2f9790ff09f23ffa65dd36f87f469e2e9d3cbfa71ede5f0f2e2f6fee1f91)
private def box24 : Box := ((75,⟨[37, 47, 71, 127, 487, 12241, 16381],[1],1180598696005401634371,71,16382⟩),PP77ShapeBook.unpack 197 0x377e4ff937e2e514bea49f81fe4bf86f0a170dc13f03fd446040ff0fa87c3e29a847f937e5f563fd5417aaaa5f4f4f895440ff29a81feaabaab03fc41ff1081fe035288c21f027f214d3e4bf843fd13f047fa1fe1b0f87a72785f2c7f8bc2f3797c40f03fc07fa2c148fc9ff03fcba07f843c0ff05fc28a230f878787e6d4bfa32f37dbfa367b861f98581fe535981fe22329ba7978a7b46)
private def box25 : Box := ((75,⟨[47, 71, 487, 8191, 12241, 37591],[1],4722557438908766205429,73,37592⟩),PP77ShapeBook.unpack 164 0x137eab46fea64df81fe287f91fea1e1e5d493f52f0fae5f37e8f45f9ef730f0f87cf621e1fb5eccd1a7c93f03fc0ff058ac561f58987878787c1f1983e07f8ac3e0f0fc878787c1e07fcac46a1e1f230f0f87d43e2391a2c0fff97a7d3e1f0f81fe15ea2c3c3c3c3e0197b787e3c8ff4fa7a7c9bf5517854591fe9ca5e6f4f2f97c44130f0f0f31827ff03e1e1f15a878787878787e2625f2faede4e9e)
private def box26 : Box := ((75,⟨[37, 47, 487, 8191, 12241, 36067],[1],2361276065299392316731,72,36068⟩),PP77ShapeBook.unpack 135 0x12fe07f81fe1f06fc13f5281bfd1550479b007fe83c0ff06d40ff0787c13f0fa8ae461a81fe09f8ac13f07878787c3e1d8cc3c3fa21e1f105e81fe07f83e07f88c3e1b11887827e2a2b50f758787c1e1e1f11887878787e1603fc0ffd0f92c2310f0f87fb61e1e1e1e07fa9ed5230f0f0fcec3c3e1e1ebbbda84d3f96de)
private def box27 : Box := ((73,⟨[47, 71, 127, 6121, 8191, 14207, 15583, 131071, 524287],[],83077134733370924108879024015326801,117,524288⟩),PP77ShapeBook.unpack 217 0x4fc13f03fc13f03fc3c0ff28ae0c0ff03fc34303fd436330f83c3ea031027ea1e1f0f0f96d41f0fa2c43c3c3c3e0bf80ff118253d0587ca6a1f0f0f87c3e2304fc2303e2304fc230207f827e1f0f0f81fe0f82c07878781fe06c3c3d36230f0f0f04fc1609ff6ca8b10fe2d160b103fc13f03fc2a07f87c0ff911a970b131c87c361e1e1e1e1f2d80da07f87c17f04fc461184561e1fd1188c3609f82fe6b1186c07030fbce4658781fe09fa4c0ff0781fe7b04fd4230f87d447830f92c0b12198c40ff03fc3e0b0f878781fe9328a84c)
private def box28 : Box := ((72,⟨[37, 47, 71, 127, 6121, 16381, 93497, 131071, 524287],[],2596156943702327296628271052735879,112,524288⟩),PP77ShapeBook.unpack 127 0x13f03fc3c3e0301fe1f0cfe413f6587c1e1f0d881fe5311104fc3edb10f83c0ff103fd4362db03fc3622211f827e280ff179c879ac07f43580ff5550d86c50f80c46230987878787c17630fa827e1e0bf8781fe07f880c2a0bf87e8607f82ca21f119ee408e4660f0f0f87cbb0f4d81feaa)
private def box29 : Box := ((74,⟨[37, 47, 71, 127, 6121, 16381, 93497],[],37779416056330294773127,76,93498⟩),PP77ShapeBook.unpack 153 0x2fe07faa81ff202ff20df82c3eba0bf827ea07f81fe1f1188ba07c5621f0f04fde615a18787e561e07fc807f87878787d8303fc0ff03db608c3e1e07f827e1f8180ff298cc3c3c3ce6a2304fc13f11836a0bf96c1f104fc13f59508c159544413f3d87c43e1f11cad16d50f03fc1f079ad43c13f0587b0e4ab03fc0ff126221f0f80ff508787d66b3d)
private def box30 : Box := ((76,⟨[37, 47, 71, 127, 6121, 8191, 15583],[1],9445531611686287934049,74,15584⟩),PP77ShapeBook.unpack 223 0x23fe4bfc17f504fc283ff43d103fe9613d81f11e81fe1f0f866481fea33b0f8781fe1f45ab0d65569f45fd961f103fe5c6a1e1f50f0f0f92c0ff08d4bec7faa97e3e87f97b4617887fc97c63e83c3fa8b87fe17f03fc3e1f1983c3e07f83eb3328cc87e643f861e5f2f03e07f827e143e1e09fc82e6601fe1f525a2d516c9f87c3fa5b0f87c0621e07f8443c3c3fb29f0f0fb8d493f23fe53c549e3662f0bca5e01fecb03fe1653c987c261e1e1e1e1e930f0fabcc93f2f87c561f0593e0fb584ed3)
private def box31 : Box := ((76,⟨[37, 47, 71, 127, 487, 8191, 12241],[1],590335383613957926081,70,12242⟩),PP77ShapeBook.unpack 150 0x9ffaac3ea07f894d6a7730f88787c161e1f078781fe07fa88c1f298c81fff49fc8ff21fe35f2f13c827e1f0f0f0f03fc38b03fd5544607f8461f0fc88d761f0f894e40ff01fea09f87d607a10f0f88e43e1f058cc07fa81fe05ea2c3e1f0f93621f0f88c061e1e1f6324fdb64bf91fe43ffa69f5117dc3904d3e2f4f2710ff4fd0b827ff05ffe0dffc3f1308)
private def box32 : Box := ((75,⟨[47, 71, 487, 12241, 18793],[1],288238877358947637,59,18794⟩),PP77ShapeBook.unpack 237 0x147e09f8d6934181fe1f1181fe09f81161f5618787c13f03fc46171609f96c0ff50da8798c497f23fc47fb7e43cbcbfc6123fc17f14e5e17963878787c3e1b092fe1f8347fc23511a3fe4df847f97c42f11fea9f26fd860fa27eba47f8bc17c823fc9f0f8be9ede5c2f074607f81fea58878787f26d924fc361f52f8f0f0fcecc78265e8b7ac03c3ef75f08ff0f0f8165f90f91fe4bf87d1fa2e5f2f8a8be3d32f8bcbc8ff2f2f84620b12f87c1725e5e5ede5e9190ff0f0f87c3e09f80ff0f0f0f959457a21e9b172c)
private def box33 : Box := ((77,⟨[37, 47, 71, 127, 487, 6121, 8191],[1],295191804844460131161,69,8192⟩),PP77ShapeBook.unpack 218 0x2afd3e1f0f81fe03fcedc87cb721e1f0f81fe1f03fd86a21fd50982c0ff5187f667662ac3e07f827ea09f827e511a81fe26b1192c3e0b99d03fc1ff07fc01feaab0b9107fd404fd54463d8c827ea1f5dccc161f0f82d4413f04fd42302d440ff05a85530987c0ff35827e288d43e1f3dee87c3c3e1f36c161e07f87ca6a2b1b989ff03fc3ecb03fc465302c3c3e0350f8787d16a1e1eb324fd3ea0c7fa791ff09f87c3e07f8ac9401793c3c3c3c3c3c0ff0f0fae87d43e1e09f81f19b5162a97)
private def box34 : Box := ((77,⟨[47, 71, 487, 6121, 9397],[1],72069440795500713,57,9398⟩),PP77ShapeBook.unpack 180 0xc7f92fe8ff81fe1f35827e23556d87c0ff15190f0f8ac3e860df92fe07fa893a7c47f9445e5f1f2e0f31acc3e26e1927e47fab7fad3dbea0587c4721e9e9e24df81fe1b03fc3e1f40c1f0f8ccdd7630f87c3c3e2236de87c0ff03fd446a07f83e53d50f87c1e1e09fa887e64b21e1f03fc5607f87e43c3c3c3e5301fe52d96530987c3e07fa827e0f0fc6caa231d0f0f0f0f87cb62b30f2f9797cccbc0ab17c3c3f764f8bc)
private def box35 : Box := ((77,⟨[37, 47, 71, 127, 487, 6121, 6143],[],73794947998189825651,67,6144⟩),PP77ShapeBook.unpack 136 0x6fc0ff2986607f827e03fc76db902304fc1ff1188c1ff504fcaa549cc813f0587c3c3e1e1f9915507c17f027f20013f2a81f0fd2d5443e07f837e07f88e43eb0b04fd443d7607f94560bf94c160b10f80e40ff03fca321ebb0fd2c0f87d960bd45a8c13f1d87c3c3e07f87c761ee38187c3e8b51150)
private def box36 : Box := ((77,⟨[47, 71, 127, 487, 6121, 7103],[],2306142854891492983,62,7104⟩),PP77ShapeBook.unpack 112 0x3fc13f04fc3c3e2721f04fe5161ee31543e07f827e08462303fc3e0308c361304fd413f0d87d5961f03fe570390f87c3e1e1e1fc183e0f83d463930f0f96d43e0b0f0f82c3c3e3b10781fe07fa82e40ff0f03fd516a1e1f03fc3f1b0f0fe887c3c3c3c3ef39158787878798f27a)
private def box37 : Box := ((76,⟨[37, 47, 71, 127, 3061, 6143, 8191, 15583],[],9672230028529789316021329,84,15584⟩),PP77ShapeBook.unpack 184 0x4fe2607f81fe1f0f80da0b0fcc8787c0ff0587c0ff0f82f779303fc17fb5882c3e1f03fc3eba23525eee83c3c3e1ee303fe40ff50f5987c6c1f0f87c0ff6d827ea2b03fd3a247203fc13f03fc11827e0bf8895160bf9ed40ff03fdc61f50588787c3ed6515a82fe09f8a2303fca1f51d87e06a1e1e1e1e1e1e1f998abac3e1f03fc2351d0f0f87c42721f10f82dd61e1f0f81fe07f846a07f81fe1e09fa80168b0f87c3faaa50f0f0f8ae4)
private def box38 : Box := ((78,⟨[37, 47, 71, 127, 3061, 5843],[],72076550048219293,57,5844⟩),PP77ShapeBook.unpack 199 0x4fc13f06fc17f4bec3ea07f87e443e0da817f05fc962dd87c460b0461fd90f87c3e21b07e6c17f04fd4409fa87d872a209f8ac43ea07f9443e1f0fa2d5643e07f921f0f0f83f21f07d7161e07fe87c161e07f9321e1f0f0f84c07f87c3e76230f80ff5c587a6c3c3c3c3e1b5987ead169b7d8a07feac13f03fc1e1f03fc41e1f11c82c3e0f81fe09f827e0f813f0a1f501e87827e1e1f50f03fc0b1743e07f81fe0b3583e07fa85650f0f85d8ec6aeb1046)
private def box39 : Box := ((78,⟨[37, 47, 71, 127, 487, 6121],[1],36038555102485671,56,6122⟩),PP77ShapeBook.unpack 195 0x1a3f55a2fe47f8a7d5b646fd17f25fc4512fea4bfa13fe5813c4df894c4649f87c3c3ecb03fdaa23fc7462f2f121fe07fa8bc5e17c70778b0992fe25f2f8407f8ad3e47f943cbcbe4f272f92961f0f81fe0f87b0caa1e1f05e8847f91fe2f87b6cbc3c3c3c3c3e4b105ea77303ffe3b85fc3c0ff0f8787c16a1e1e1f0f87878787c3e1b150f0f0f0f0f0f87d74561e1e1e1e1e1f0f0fa94d426389f80ffa58287fa1fe9e1edb0bb714c)
private def box40 : Box := ((78,⟨[37, 47, 71, 127, 487, 3061, 6143],[],36903502013144756791,66,6144⟩),PP77ShapeBook.unpack 104 0x7fa4c17f0f04fc3e1e09f88c50781ff20781fe23016ab04fc13f0f0f0f83c3c0ff0f83c0ff51183e0f03fc3e03d04fc063a0f86c76a07fe8787c3c0ff56a878787c1720f8782fe07f86c07c3e1f29a8787c3e6d8ac6d476508c1e1e63)
private def box41 : Box := ((79,⟨[37, 47, 71, 127, 487, 3061],[1],18022221396619611,55,3062⟩),PP77ShapeBook.unpack 228 0x9ff04fc3c3e1f35c87e7409f87c07f887c1650feec4555d4ee647f8787c6c93f23fd8ffd1940f878787c0622f927e9f04fd493f03fc5f56f2f8f8d319005e4f978bd21e1e1f0f81fe230f83fe07f8ac207f8827eaa902fea07c3e1eeb500ff06fd5f603141da8c61e1f12c3c3c3e535524fcbe47f81fe25fc3ea1e09f87c477b158787c47aa07f897e13f545fc09f97a78893c47f91fe9c42f21fe47fc97c9e5e5f52f9bc273178645e27c3c3c3c0ff03fc76ae30fa87c3e36a13e585ad85e)
private def box42 : Box := ((80,⟨[47, 71, 127, 383, 487, 887],[],18019569283667561,55,888⟩),PP77ShapeBook.unpack 195 0x3fc3c0ff3581fe2303fc0ff107a8caa1f2d88787c3e3d8787de607fa88c43c3c0ff0fc4c3e09f87c1304fe161f21ece061e1e07f81fea221f2dee87c0ff0f80c1fc987d4b0f0f0f887b8c0ff0787e17ba1f03fc0ff1587c3e1e6b5d0f81fe030fb18787c07f88b5443e460f81fe1e1f1187e960f04fc0ffb197609f81fe0bf82fea5305fdf607f9440ff52a813f03fca207fa954158787d4a7a1e1f1d881f50f0f88c3ef609f81fe1e07fbcf263b90184b9b687878787c561ebb5)
private def box43 : Box := ((81,⟨[37, 47, 71, 127, 383, 487],[1],2254985558610033,52,488⟩),PP77ShapeBook.unpack 203 0x237e51f81ffa1e1f03fc0ff07c3c13f11a80c1e07f887c1e1f9058787c56ba1e1e1e1f2cc1f10f0f0f0f6195624bf91fe43fc0ff03e1e1f3b69b1fea1e630f0f81fe1f10f0f0fc4c761f0f88c3e1f258ec3d66430f9dc8c5fa3598787878787c4607f943c3dc62f2f93cbe8d4be1e1e1e1e1f0fc0e43c3c3c3c3c3f0b019781f0f88cd6a98787c3f6b0fc87878787c473b427f730f0f8787c3e1e1e1f503fc2a1e07f87c0ff1181ff0303fe4525e87d43e07f88d543e6b9d8787c1e1f430f0f0fb2e75486)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts0 : ((rowGood true box0 [] ∧ rowGood true box1 [box0]) ∧ (rowGood true box2 [] ∧ (rowGood true box3 [] ∧ rowGood true box4 [box3,box2]))) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts1 : ((rowGood true box5 [] ∧ (rowGood true box6 [] ∧ rowGood true box7 [])) ∧ (rowGood true box8 [] ∧ (rowGood true box9 [] ∧ rowGood true box10 []))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts2 : ((rowGood true box11 [box8] ∧ rowGood true box12 [box11,box10,box9]) ∧ (rowGood true box13 [] ∧ (rowGood true box14 [] ∧ rowGood true box15 [box14]))) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts3 : ((rowGood true box16 [] ∧ (rowGood true box17 [] ∧ rowGood true box18 [])) ∧ (rowGood true box19 [] ∧ (rowGood true box20 [box6] ∧ rowGood true box21 []))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts4 : ((rowGood true box22 [box7,box13,box12] ∧ rowGood true box23 [box4]) ∧ (rowGood true box24 [box5] ∧ (rowGood true box25 [box19,box17,box15,box16,box18] ∧ rowGood true box26 []))) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts5 : ((rowGood true box27 [] ∧ (rowGood true box28 [] ∧ rowGood true box29 [box28])) ∧ (rowGood true box30 [box29] ∧ (rowGood true box31 [box23,box24,box21,box20,box22,box26,box25] ∧ rowGood true box32 []))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts6 : ((rowGood true box33 [box31,box27,box30] ∧ rowGood true box34 [box32]) ∧ (rowGood true box35 [] ∧ (rowGood true box36 [] ∧ rowGood true box37 []))) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts7 : ((rowGood true box38 [] ∧ (rowGood true box39 [box35,box36,box33,box34] ∧ rowGood true box40 [box37])) ∧ (rowGood true box41 [box38,box39,box40] ∧ (rowGood true box42 [] ∧ rowGood true box43 [box1,box42,box41]))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def ticket0 : Ticket true := giveRows box0 [] facts0.1.1
private def ticket1 : Ticket true := giveRows box1 [ticket0] facts0.1.2
private def ticket2 : Ticket true := giveRows box2 [] facts0.2.1
private def ticket3 : Ticket true := giveRows box3 [] facts0.2.2.1
private def ticket4 : Ticket true := giveRows box4 [ticket3,ticket2] facts0.2.2.2
private def ticket5 : Ticket true := giveRows box5 [] facts1.1.1
private def ticket6 : Ticket true := giveRows box6 [] facts1.1.2.1
private def ticket7 : Ticket true := giveRows box7 [] facts1.1.2.2
private def ticket8 : Ticket true := giveRows box8 [] facts1.2.1
private def ticket9 : Ticket true := giveRows box9 [] facts1.2.2.1
private def ticket10 : Ticket true := giveRows box10 [] facts1.2.2.2
private def ticket11 : Ticket true := giveRows box11 [ticket8] facts2.1.1
private def ticket12 : Ticket true := giveRows box12 [ticket11,ticket10,ticket9] facts2.1.2
private def ticket13 : Ticket true := giveRows box13 [] facts2.2.1
private def ticket14 : Ticket true := giveRows box14 [] facts2.2.2.1
private def ticket15 : Ticket true := giveRows box15 [ticket14] facts2.2.2.2
private def ticket16 : Ticket true := giveRows box16 [] facts3.1.1
private def ticket17 : Ticket true := giveRows box17 [] facts3.1.2.1
private def ticket18 : Ticket true := giveRows box18 [] facts3.1.2.2
private def ticket19 : Ticket true := giveRows box19 [] facts3.2.1
private def ticket20 : Ticket true := giveRows box20 [ticket6] facts3.2.2.1
private def ticket21 : Ticket true := giveRows box21 [] facts3.2.2.2
private def ticket22 : Ticket true := giveRows box22 [ticket7,ticket13,ticket12] facts4.1.1
private def ticket23 : Ticket true := giveRows box23 [ticket4] facts4.1.2
private def ticket24 : Ticket true := giveRows box24 [ticket5] facts4.2.1
private def ticket25 : Ticket true := giveRows box25 [ticket19,ticket17,ticket15,ticket16,ticket18] facts4.2.2.1
private def ticket26 : Ticket true := giveRows box26 [] facts4.2.2.2
private def ticket27 : Ticket true := giveRows box27 [] facts5.1.1
private def ticket28 : Ticket true := giveRows box28 [] facts5.1.2.1
private def ticket29 : Ticket true := giveRows box29 [ticket28] facts5.1.2.2
private def ticket30 : Ticket true := giveRows box30 [ticket29] facts5.2.1
private def ticket31 : Ticket true := giveRows box31 [ticket23,ticket24,ticket21,ticket20,ticket22,ticket26,ticket25] facts5.2.2.1
private def ticket32 : Ticket true := giveRows box32 [] facts5.2.2.2
private def ticket33 : Ticket true := giveRows box33 [ticket31,ticket27,ticket30] facts6.1.1
private def ticket34 : Ticket true := giveRows box34 [ticket32] facts6.1.2
private def ticket35 : Ticket true := giveRows box35 [] facts6.2.1
private def ticket36 : Ticket true := giveRows box36 [] facts6.2.2.1
private def ticket37 : Ticket true := giveRows box37 [] facts6.2.2.2
private def ticket38 : Ticket true := giveRows box38 [] facts7.1.1
private def ticket39 : Ticket true := giveRows box39 [ticket35,ticket36,ticket33,ticket34] facts7.1.2.1
private def ticket40 : Ticket true := giveRows box40 [ticket37] facts7.1.2.2
private def ticket41 : Ticket true := giveRows box41 [ticket38,ticket39,ticket40] facts7.2.1
private def ticket42 : Ticket true := giveRows box42 [] facts7.2.2.1
private def ticket43 : Ticket true := giveRows box43 [ticket1,ticket42,ticket41] facts7.2.2.2

theorem checked0 : Closed true (81,(⟨[37, 47, 71, 127, 383, 487],[1],2254985558610033,52,488⟩ : Node)) := ticket43.property
end PP77After487

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1.H3 := 
  PP77After487.uniform PP77After487.checked0
