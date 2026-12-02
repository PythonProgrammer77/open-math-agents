import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1_H4_R1_H2_R1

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
def trialBases : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53]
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

def factors : List Nat := [1,2,4,8,16]
def parentReject (p : Nat) := (excluded true).contains p || excludesComposite p
def multFloor (p : Nat) : Nat :=
  ((factors.filter (fun k=> !parentReject (2*k*p-1))).foldr min 23)
def shifted (p t : Nat) := 1 + 2*(t*p-1)/(t+1)
def enabled (s : Node) : Bool := s.parts.isEmpty && 23  ≤  s.first && s.openPrimes.all (fun p=>23  ≤  p)
def effect (s : Node) (p : Nat) : Nat := if enabled s then shifted p (multFloor p) else p

private theorem factors_ok : ∀ k : Fin 23, k.val=0 ∨ k.val∈factors ∨
    ∃c : Fin 23, 3  ≤  c.val ∧ c.val.Prime ∧ c.val ∣ k.val := by decide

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
theorem multi_pos (p : Nat) : 1 ≤ multFloor p := by
  apply default_lo
  intro x hx
  have h := (List.mem_filter.mp hx).1
  simp [factors] at h
  omega
private theorem mult_max (p : Nat) : multFloor p ≤ 23 := default_hi _
private theorem first_le {p k : Nat} (mem : k∈factors) (h : parentReject (2*k*p-1)=false) :
    multFloor p  ≤  k := item_hi _ (List.mem_filter.mpr ⟨mem, by simp [h]⟩)

private theorem parent_possible {a s S p} (r : Realizes side a s S) (hp : p∈S) :
    parentReject p=false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rcases Bool.or_eq_true_iff.mp h with fixed|bad
  · have incl : (excluded true).toFinset ⊆ (excluded side).toFinset := by cases side <;> decide
    exact Finset.disjoint_left.mp r.fixed (incl (List.mem_toFinset.mpr (List.contains_iff_mem.mp fixed))) hp
  · exact excludesComposite_sound bad (r.state.future _ hp).1

theorem edge_mult {a s S r p} (st : Realizes side a s S) (en : enabled s=true)
    (hr : r∈S) (hp : p∈S) (dv : r∣p+1) : 2*multFloor r*r  ≤  p+1 := by
  simp only [enabled,Bool.and_eq_true,List.isEmpty_iff,decide_eq_true_eq,List.all_eq_true] at en
  obtain ⟨⟨zero,lower⟩,old⟩ := en
  obtain ⟨rpr,r5⟩ := st.state.future _ hr
  obtain ⟨ppr,p5⟩ := st.state.future _ hp
  have odd := Nat.odd_iff.mp (ppr.odd_of_ne_two (by omega))
  have even : 2∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
  have co := (Nat.coprime_primes Nat.prime_two rpr).mpr (by omega)
  obtain ⟨k,form⟩ := co.mul_dvd_of_dvd_of_dvd even dv
  have kpos : 0  <  k := by by_contra! no; simp [Nat.eq_zero_of_le_zero no] at form
  have mult : multFloor r  ≤  k := by
    by_cases kbig : 23  ≤  k
    · exact (mult_max r).trans kbig
    rcases factors_ok ⟨k,by omega⟩ with zer|good|⟨c,lc,prime,dc⟩
    · exact False.elim (kpos.ne' zer)
    · apply first_le good
      have e : 2*k*r-1=p := by rw [mul_right_comm,←form]; omega
      rw [e]
      exact parent_possible st hp
    · have dp : c.val∣p+1 := form ▸ dvd_trans dc (dvd_mul_left k (2*r))
      have small := c.isLt
      by_cases c3 : c.val=3
      · rw [c3] at dp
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
  · exact shifted_ge hp (multi_pos _)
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
    · have mp := multi_pos p
      have step := shifted_cap (p:=p) (by omega) mp
      have h : 2  ≤  2*multFloor p*p-1 := by rw [Nat.mul_assoc]; have h:=Nat.mul_le_mul_right p mp; omega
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
      have t := multi_pos x
      have h : 2  ≤  2*multFloor x*x-1 := by rw [Nat.mul_assoc]; have h:=Nat.mul_le_mul_right x t; omega
      have hB := B_anti h (show 2*multFloor x*x-1 ≤ p by omega)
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

private def block32 : Cache := (row 47 42 [4, 14] (row 23 44 [4, 6, 12] (row 3 50 [1, 2, 3, 4, 6, 7, 11, 18, 34, 38, 43] (row 1 56 [1, 2, 3, 5, 7, 13, 17, 19, 31] .nil .nil) .nil) (row 37 45 [1] .nil .nil)) (row 141 35 [1, 2, 7, 10, 11, 13] (row 111 42 [2, 3, 6, 7, 21, 22, 23, 26, 29, 31] (row 69 43 [1, 4, 5, 7, 9, 11, 13, 17, 19, 23, 29, 37] .nil .nil) .nil) (row 743 28 [2, 4, 8, 22] .nil .nil)))
private def block33 : Cache := (row 1739 34 [4, 8, 16] (row 1471 38 [13] (row 1103 37 [] (row 1081 26 [1, 3, 5, 9, 15, 17] .nil .nil) .nil) (row 1487 27 [12, 16, 24] .nil .nil)) (row 2553 37 [2, 4, 11, 32, 34] (row 2229 22 [1, 5, 11, 21] .nil .nil) (row 3243 24 [3, 6, 12, 16] .nil .nil)))
private def block16 : Cache := (row 851 39 [14] block32 block33)
private def block34 : Cache := (row 7103 33 [2, 4] (row 5217 26 [1, 4, 16, 25] (row 4413 36 [4, 22, 23] (row 3967 28 [1, 5, 9, 17] .nil .nil) .nil) (row 6143 35 [2, 8, 12, 14] .nil .nil)) (row 8647 29 [1, 9, 21] (row 8191 35 [1, 5, 7] (row 7933 30 [3, 7] .nil .nil) .nil) (row 8831 24 [2, 6, 18] .nil .nil)))
private def block35 : Cache := (row 17089 18 [3] (row 14207 24 [2, 6, 8, 20] (row 13757 25 [10] (row 11887 24 [1, 5] .nil .nil) .nil) (row 16381 32 [11] .nil .nil)) (row 18429 26 [1, 7, 19, 20] (row 18047 32 [4, 10, 16, 22, 26, 28] .nil .nil) (row 23773 33 [7, 11, 31] .nil .nil)))
private def block17 : Cache := (row 10433 24 [10, 24] block34 block35)
private def block8 : Cache := (row 3309 21 [8, 9, 21] block16 block17)
private def block36 : Cache := (row 27491 18 [] (row 25941 21 [5, 10, 11, 13, 14, 21] (row 24573 25 [3, 16, 24] (row 24571 31 [1, 5, 23] .nil .nil) .nil) (row 25943 25 [4, 14] .nil .nil)) (row 34591 18 [9, 15] (row 28411 26 [1, 5, 21] (row 27823 27 [23] .nil .nil) .nil) (row 34921 23 [5, 15, 17, 19, 21] .nil .nil)))
private def block37 : Cache := (row 49143 22 [3] (row 40811 21 [2] (row 39997 19 [9] (row 35661 19 [3, 6, 7, 13, 14] .nil .nil) .nil) (row 49141 30 [5, 7, 19, 23, 25] .nil .nil)) (row 56821 33 [7, 9, 19, 25, 27] (row 51841 29 [1, 11, 19, 25] .nil .nil) (row 56827 30 [17] .nil .nil)))
private def block18 : Cache := (row 35327 23 [2] block36 block37)
private def block38 : Cache := (row 73713 21 [6, 7, 11, 12, 15] (row 71319 26 [4, 5, 7, 13, 16, 17] (row 70607 39 [2, 8, 16, 18, 20] (row 69137 25 [6, 12] .nil .nil) .nil) (row 71327 22 [6, 14] .nil .nil)) (row 94207 28 [] (row 85233 17 [2, 4, 7, 8] (row 83469 20 [7, 19] .nil .nil) .nil) (row 103681 22 [9, 17] .nil .nil)))
private def block39 : Cache := (row 141307 23 [9, 17] (row 131071 31 [5, 9, 19, 23] (row 126943 19 [7, 11, 15] (row 119991 16 [3, 5, 11] .nil .nil) .nil) (row 141289 15 [1, 13] .nil .nil)) (row 144383 27 [2, 8, 10, 22] (row 141311 18 [10, 18] .nil .nil) (row 147423 27 [3] .nil .nil)))
private def block19 : Cache := (row 113647 31 [] block38 block39)
private def block9 : Cache := (row 63463 32 [] block18 block19)
private def block4 : Cache := (row 23799 28 [3, 5, 13] block8 block9)
private def block40 : Cache := (row 190389 22 [1, 11, 21] (row 188393 26 [22] (row 170463 31 [4, 8, 10] (row 163243 24 [] .nil .nil) .nil) (row 190207 32 [5, 9] .nil .nil)) (row 227291 18 [] (row 207411 22 [2, 22] (row 196583 24 [4, 12, 24] .nil .nil) .nil) (row 262111 30 [1, 21] .nil .nil)))
private def block41 : Cache := (row 288751 28 [] (row 285287 17 [4] (row 282621 22 [1, 3, 5, 6, 13, 15, 22] (row 282427 33 [5] .nil .nil) .nil) (row 288721 22 [5] .nil .nil)) (row 303067 21 [9] (row 288767 18 [12] .nil .nil) (row 311043 15 [4, 6, 12] .nil .nil)))
private def block20 : Cache := (row 273401 15 [6] block40 block41)
private def block42 : Cache := (row 376763 18 [12] (row 340941 18 [9, 10, 18] (row 333841 25 [5, 17] (row 326747 17 [8] .nil .nil) .nil) (row 372851 24 [2, 14] .nil .nil)) (row 384977 26 [8, 12, 16, 24] (row 380777 26 [2, 6, 24] (row 380383 22 [3, 7, 11, 15] .nil .nil) .nil) (row 393143 23 [] .nil .nil)))
private def block43 : Cache := (row 524221 29 [19, 27] (row 439819 16 [3, 7, 9] (row 423921 16 [5] (row 415087 22 [1] .nil .nil) .nil) (row 445183 29 [] .nil .nil)) (row 546779 15 [4] (row 524287 37 [1, 5, 29] .nil .nil) (row 558689 16 [4] .nil .nil)))
private def block21 : Cache := (row 393213 23 [10, 18, 19] block42 block43)
private def block10 : Cache := (row 319939 23 [5, 9, 11, 21] block20 block21)
private def block44 : Cache := (row 606097 18 [13] (row 570621 26 [1, 9, 10, 21] (row 565247 21 [12, 18] (row 565183 24 [7, 19] .nil .nil) .nil) (row 577531 18 [1] .nil .nil)) (row 769907 20 [2, 8, 12, 14, 16, 20] (row 761567 27 [6] (row 639929 21 [4, 16] .nil .nil) .nil) (row 770047 27 [17, 21] .nil .nil)))
private def block45 : Cache := (row 909201 19 [5, 10] (row 879601 21 [3, 13] (row 786431 26 [] (row 786333 28 [7, 15, 22] .nil .nil) .nil) (row 909151 31 [19, 25] .nil .nil)) (row 959817 15 [1, 6, 14] (row 909247 27 [9] .nil .nil) (row 1015423 25 [3] .nil .nil)))
private def block22 : Cache := (row 786271 25 [11, 17, 25] block44 block45)
private def block46 : Cache := (row 1141149 19 [19] (row 1118553 22 [4, 18, 19] (row 1117331 21 [2, 6, 18] (row 1048573 24 [11, 23] .nil .nil) .nil) (row 1141103 13 [2, 8, 10] .nil .nil)) (row 1154837 20 [12, 18] (row 1141241 17 [6] .nil .nil) (row 1154931 16 [] .nil .nil)))
private def block47 : Cache := (row 1491403 17 [3] (row 1335317 13 [] (row 1319457 14 [5, 10, 12] (row 1155071 23 [2] .nil .nil) .nil) (row 1335549 18 [3, 9, 12] .nil .nil)) (row 1572511 20 [5, 7] (row 1523107 21 [] .nil .nil) (row 1572607 22 [13] .nil .nil)))
private def block23 : Cache := (row 1155061 23 [7] block46 block47)
private def block11 : Cache := (row 1048447 26 [1, 13, 17] block22 block23)
private def block5 : Cache := (row 565179 18 [7, 8] block10 block11)
private def block2 : Cache := (row 155523 14 [2, 3] block4 block5)
private def block48 : Cache := (row 2096893 27 [] (row 1919787 15 [1, 12] (row 1640337 14 [4, 6, 8, 9, 12] (row 1572861 28 [1, 9, 11, 19, 25] .nil .nil) .nil) (row 2031103 23 [3] .nil .nil)) (row 2309627 20 [8] (row 2282303 15 [] (row 2282207 14 [2] .nil .nil) .nil) (row 2310141 18 [1, 5] .nil .nil)))
private def block49 : Cache := (row 2670869 20 [16] (row 2638803 17 [2, 3, 8, 16] (row 2359293 16 [2, 3, 7, 10, 14] (row 2358813 17 [4, 6, 15] .nil .nil) .nil) (row 2670587 20 [10, 20] .nil .nil)) (row 2982761 22 [14] (row 2727407 17 [2, 12, 14] .nil .nil) (row 3014633 19 [2, 10] .nil .nil)))
private def block24 : Cache := (row 2348131 16 [1, 3] block48 block49)
private def block50 : Cache := (row 3145341 15 [1, 7] (row 3079627 18 [] (row 3046269 16 [] (row 3043063 21 [15] .nil .nil) .nil) (row 3145327 17 [9] .nil .nil)) (row 3318529 23 [9, 17, 21] (row 3145721 18 [6] (row 3145719 18 [1, 11, 13] .nil .nil) .nil) (row 3518551 18 [1, 11] .nil .nil)))
private def block51 : Cache := (row 4620283 20 [] (row 4427263 18 [] (row 4424767 16 [] (row 4194271 29 [3, 15] .nil .nil) .nil) (row 4620281 18 [] .nil .nil)) (row 4849627 25 [17] (row 4717533 16 [6, 7] .nil .nil) (row 5228359 15 [3, 5] .nil .nil)))
private def block25 : Cache := (row 3636991 21 [19] block50 block51)
private def block12 : Cache := (row 3042943 18 [] block24 block25)
private def block52 : Cache := (row 6290679 16 [1, 9, 11] (row 6160337 18 [8] (row 6086623 22 [] (row 6028553 16 [] .nil .nil) .nil) (row 6290047 19 [1] .nil .nil)) (row 6775729 17 [1] (row 6291437 17 [6, 10] (row 6290681 16 [] .nil .nil) .nil) (row 6970541 14 [2, 14] .nil .nil)))
private def block53 : Cache := (row 8948283 12 [] (row 8123383 33 [] (row 7273571 18 [2, 14] (row 7273087 22 [] .nil .nil) .nil) (row 8748463 24 [23] .nil .nil)) (row 9036353 18 [6] (row 9034673 23 [2] .nil .nil) (row 9043899 16 [5, 9, 12] .nil .nil)))
private def block26 : Cache := (row 7037659 25 [11, 21] block52 block53)
private def block54 : Cache := (row 9698107 18 [1, 5] (row 9129189 12 [1, 5, 9, 11] (row 9128831 18 [10] (row 9128829 13 [7, 8] .nil .nil) .nil) (row 9239071 16 [9] .nil .nil)) (row 12048961 15 [1] (row 11669443 19 [3] .nil .nil) (row 12050431 23 [1] .nil .nil)))
private def block55 : Cache := (row 13942783 17 [] (row 12580093 20 [] (row 12319217 18 [8] (row 12058601 25 [] .nil .nil) .nil) (row 12582813 24 [7, 8, 18] .nil .nil)) (row 14244149 14 [4, 8] (row 14074171 17 [3, 5, 9] .nil .nil) (row 14548881 15 [3, 5, 14] .nil .nil)))
private def block27 : Cache := (row 12058531 14 [] block54 block55)
private def block13 : Cache := (row 9043967 19 [10] block26 block27)
private def block6 : Cache := (row 5341409 17 [] block12 block13)
private def block56 : Cache := (row 19396213 14 [] (row 18481011 13 [3] (row 18480127 24 [] (row 18087913 15 [] .nil .nil) .nil) (row 19396177 21 [5] .nil .nil)) (row 24096451 19 [13, 19] (row 21819261 11 [7] (row 19398619 24 [13] .nil .nil) .nil) (row 24100861 24 [17] .nil .nil)))
private def block57 : Cache := (row 28491739 13 [1, 7, 11] (row 25161727 21 [] (row 24641489 20 [] (row 24638387 23 [] .nil .nil) .nil) (row 26547137 17 [] .nil .nil)) (row 29094431 23 [] (row 29092351 18 [5] .nil .nil) (row 29097947 17 [6] .nil .nil)))
private def block28 : Cache := (row 24117179 16 [] block56 block57)
private def block58 : Cache := (row 36175871 15 [] (row 36143941 14 [5] (row 35422207 19 [1] (row 33554167 23 [5] .nil .nil) .nil) (row 36151293 10 [2] .nil .nil)) (row 38797201 19 [3, 7] (row 36962257 16 [] (row 36954737 19 [14] .nil .nil) .nil) (row 47724881 15 [] .nil .nil)))
private def block59 : Cache := (row 50331549 23 [1, 16] (row 49282931 15 [] (row 49277009 17 [] (row 48689023 22 [15] .nil .nil) .nil) (row 50320351 17 [5, 9, 11] .nil .nil)) (row 67108351 25 [3, 15] (row 58195857 23 [1, 5, 17, 18, 20] .nil .nil) (row 70844413 14 [3, 7] .nil .nil)))
private def block29 : Cache := (row 48687103 25 [3, 11] block58 block59)
private def block14 : Cache := (row 33548287 21 [] block28 block29)
private def block60 : Cache := (row 83583691 23 [15] (row 73924511 15 [6] (row 73924467 14 [5] (row 72349183 25 [15, 23] .nil .nil) .nil) (row 77585041 11 [9] .nil .nil)) (row 98553971 14 [14] (row 97385983 18 [] (row 93354073 17 [11] .nil .nil) .nil) (row 98554111 17 [1, 5, 9] .nil .nil)))
private def block61 : Cache := (row 155170303 21 [7] (row 113967103 17 [15] (row 100663097 19 [8, 12] (row 100662501 19 [1, 3, 15, 18] .nil .nil) .nil) (row 146061309 20 [15, 19] .nil .nil)) (row 192805441 11 [3, 5] (row 155188027 23 [] .nil .nil) (row 197130737 17 [] .nil .nil)))
private def block30 : Cache := (row 100646911 18 [7] block60 block61)
private def block62 : Cache := (row 566755303 19 [7] (row 465567743 15 [6, 8] (row 389496823 18 [3] (row 232783871 11 [6] .nil .nil) .nil) (row 536866807 22 [17] .nil .nil)) (row 788527601 15 [2] (row 620755771 15 [5, 7] .nil .nil) (row 930955231 18 [3] .nil .nil)))
private def block63 : Cache := (row 2147483647 25 [] (row 1610600421 18 [7] (row 1241504179 17 [] (row 1073733343 16 [15] .nil .nil) .nil) (row 2147477503 18 [15] .nil .nil)) (row 4294434817 14 [] (row 2483008987 13 [] .nil .nil) (row 6442450941 16 [5, 9] .nil .nil)))
private def block31 : Cache := (row 1073602561 16 [1] block62 block63)
private def block15 : Cache := (row 201325053 24 [2, 12, 23] block30 block31)
private def block7 : Cache := (row 72286411 19 [1] block14 block15)
private def block3 : Cache := (row 16777183 25 [] block6 block7)
private def block1 : Cache := (row 1572663 26 [20, 22, 26] block2 block3)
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
private theorem verified32 : validate block32 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified33 : validate block33 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified16 : validate block16 = true :=
  checked_row (by decide +kernel) verified32 verified33
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified34 : validate block34 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified35 : validate block35 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
private theorem verified36 : validate block36 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified37 : validate block37 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified18 : validate block18 = true :=
  checked_row (by decide +kernel) verified36 verified37
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified38 : validate block38 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified39 : validate block39 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
private theorem verified40 : validate block40 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified41 : validate block41 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified20 : validate block20 = true :=
  checked_row (by decide +kernel) verified40 verified41
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified42 : validate block42 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified43 : validate block43 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
private theorem verified44 : validate block44 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified45 : validate block45 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified22 : validate block22 = true :=
  checked_row (by decide +kernel) verified44 verified45
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified46 : validate block46 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified47 : validate block47 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
private theorem verified48 : validate block48 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified49 : validate block49 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified24 : validate block24 = true :=
  checked_row (by decide +kernel) verified48 verified49
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified50 : validate block50 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified51 : validate block51 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
private theorem verified52 : validate block52 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified53 : validate block53 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified26 : validate block26 = true :=
  checked_row (by decide +kernel) verified52 verified53
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified54 : validate block54 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified55 : validate block55 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
private theorem verified56 : validate block56 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified57 : validate block57 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified28 : validate block28 = true :=
  checked_row (by decide +kernel) verified56 verified57
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified58 : validate block58 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified59 : validate block59 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
private theorem verified60 : validate block60 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified61 : validate block61 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified30 : validate block30 = true :=
  checked_row (by decide +kernel) verified60 verified61
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified62 : validate block62 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified63 : validate block63 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
open Finset OMA.ElevenCensusReplay OMA.ElevenReplaySound OMA.ElevenGuidedFullChunks
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem classify
    (closed743 : Closed true (80,after residual 743))
    (closed1103 : Closed true (80,after residual 1103))
    (closed1471 : Closed true (80,after residual 1471))
    (closed1487 : Closed true (80,after residual 1487))
    (closed2161 : Closed true (80,after residual 2161))
    (closed2207 : Closed true (80,after residual 2207))
    (closed2293 : Closed true (80,after residual 2293))
    (closed2851 : Closed true (80,after residual 2851))
    (closed3967 : Closed true (80,after residual 3967)) : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro a S ha pr bal no total small
  have real := realize pr bal no total small
  obtain ⟨p,mem,hit,least,short⟩ := OMA.Eleven283Prefix.next_in_prefix
    (C:=89920) (n:=12) (rich:=true) (codes:=[]) real ha
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel)
  have listed : (choices true residual (floor residual) 89920).take 12 = [743, 751, 887, 991, 1103, 1471, 1487, 2161, 2207, 2293, 2851, 3967] := by decide +kernel
  rw [listed] at mem
  have next := after_realizes real hit least short
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (close closed743 a _ ha next).elim
  · exact ⟨751,by decide,hit,least⟩
  · exact ⟨887,by decide,hit,least⟩
  · exact ⟨991,by decide,hit,least⟩
  · exact (close closed1103 a _ ha next).elim
  · exact (close closed1471 a _ ha next).elim
  · exact (close closed1487 a _ ha next).elim
  · exact (close closed2161 a _ ha next).elim
  · exact (close closed2207 a _ ha next).elim
  · exact (close closed2293 a _ ha next).elim
  · exact (close closed2851 a _ ha next).elim
  · exact (close closed3967 a _ ha next).elim
end PP77After47

namespace PP77After47
open OMA.ElevenGuidedFullChunks OMA.ElevenCensusReplay

private def box0 : Box := ((80,⟨[23, 47, 2293],[1, 1, 1],17199928287,35,2294⟩),unpack 1 0x180)
private def box1 : Box := ((80,⟨[23, 37, 47, 3967],[1, 1, 1],1100997938961,41,3968⟩),unpack 3 0x604302180)
private def box2 : Box := ((80,⟨[37, 47, 2851],[1, 1, 1],34402791771,36,2852⟩),unpack 2 0x282180)
private def box3 : Box := ((80,⟨[31, 37, 2161],[1, 1, 1],17199470313,35,2162⟩),unpack 14 0x3841410a085043001c10c107042821410c085042801c0)
private def box4 : Box := ((80,⟨[31, 37, 47, 2207],[1, 1],275194178019,39,2208⟩),unpack 30 0x3081810a086082801400c1850c2821410a006042861400a005002861400a005002821c00e005042821400a10500302140)
private def box5 : Box := ((77,⟨[37, 1487, 2161, 6143, 8191],[1],4612530795895659057,63,8192⟩),unpack 43 0x60c2841820a086042861410c085043001410c006043021420a005042841400a005042821400c086043021410a086042821800c105082821810a085042821c00e00500282140)
private def box6 : Box := ((79,⟨[37, 1487, 2161],[1, 1],275006584467,39,2162⟩),unpack 36 0xa1850c2841830a105003001420a105042801420a005003001420a085043021410a085042821410c0050028214000f85002821810c08600282180)
private def box7 : Box := ((80,⟨[23, 37, 47, 1487],[1, 1],137566921707,38,1488⟩),unpack 44 0xc1807c3861410a106042841810a186043021810c005082821410a085042821410c085003821c10c005003021410a085043001800a087003061400a005002841410c00608300140)
private def box8 : Box := ((77,⟨[47, 1103, 8191, 13757],[1],4503896601757257,53,13758⟩),unpack 49 0x1820c385002821400a085003101410a085002881400a005082801400a005082801400a105042801400a205002801810a005002801400a085002801410a005003041410a105002821400c08508280180)
private def box9 : Box := ((74,⟨[47, 1103, 3967, 6143, 8191, 113647, 131071],[],39614184889810878214605551599,96,131072⟩),unpack 48 0xa185083841420c085042821410a085042821400a086002841420c005002821400a185082821410c005043801410a085082801400a086043021800a105042841400a085002821400c08604282140)
private def box10 : Box := ((73,⟨[47, 1103, 6143, 7103, 8191, 126943, 131071, 524287],[],41538442589181139086948122641096673,116,524288⟩),unpack 54 0x2861810c285002801420c1850c2821400a005002841820a086002821400c086002821400a005083021400c005042801430c007103041800a0050c2801410a005043001410a085003021810c006042801810a10500282180)
private def box11 : Box := ((75,⟨[3967, 6143, 7103, 8191, 103681],[],37779286974961361801921,76,103682⟩),unpack 29 0x1440a085042821400a085042821410a086042821400c0850c2801410a105042801410a005043001810a08504302140)
private def box12 : Box := ((76,⟨[47, 1103, 3967, 6143, 7103, 8191],[],18889825677500911036481,75,8192⟩),unpack 37 0x14400f850c2861400a0860428018001f85082821810a105002821400a0050830405f0a085042821800c085043001410c085042821410a085042821c0)
private def box13 : Box := ((74,⟨[37, 47, 1103, 7933, 8191, 36857, 524287],[],618972949634535553600568713,90,524288⟩),unpack 42 0x3041840a205002801400a006082841410c105002821400e005042801420a105002801810a105082801410a006042821400a085042821410a085042801810a08504282140)
private def box14 : Box := ((73,⟨[37, 6143, 63463, 103681, 262111],[1],302232831672393061437513,79,262112⟩),unpack 42 0x2881420a085042821400a085002841450a2050c2801c20a005002801810e005002801410c005042801c10a005003001830c085043001420a105082801400a00500280140)
private def box15 : Box := ((71,⟨[37, 1103, 6143, 63463, 131071, 144383, 524287, 1048447],[],42535321337950482159278980027882893811,126,1048448⟩),unpack 36 0xa1850c2821c00c107002821410a085003021810c005042861430a085002841420a006002821420a006002821410c086003021400c08504280140)
private def box16 : Box := ((71,⟨[47, 6143, 63463, 131071, 163243, 524287, 1048447],[1],166153731929372317717611391999568361,118,1048448⟩),unpack 36 0xc305103801830c085003821400a005002801420a085042801410e085003061430a0850c2801400a005002801800a085002861800a00600280140)
private def box17 : Box := ((71,⟨[6143, 8191, 63463, 131071, 163243, 524287, 770047],[1],21267670353227876267286702709971204633,125,770048⟩),unpack 34 0x28e1410e006083081410a0050c2821410a086042801810a005002801410a005043801810a086003061400a105042801800a00500280180)
private def box18 : Box := ((72,⟨[47, 6143, 8191, 63463, 131071, 163243, 524287],[1],1298077268792307722207183493174633,111,524288⟩),unpack 49 0x18700f87083821410a005042821800e105082841400e0050c2821810a085042801420e005043801c00a105042801420a087042841400c006042821410c000fc2861410a087002821410a00500300180)
private def box19 : Box := ((69,⟨[37, 1103, 6143, 63463, 131071, 524221, 770047, 1048573],[1],680565076570949248940862942589596855009,130,1048574⟩),unpack 40 0xa2870030e1420c006003861400a105002821400a006082821c20a005082801c00c085002801810a005003001410c085002841810a086042841800a00504280140)
private def box20 : Box := ((70,⟨[37, 1103, 6143, 63463, 131071, 524221, 524287, 770047],[1],340282862805120167007407409480762871371,129,770048⟩),unpack 33 0x1880e085043001420c0850038214000f85142821410c085042801810a086003041410a086002841810a005003001c00e006002801c0)
private def box21 : Box := ((70,⟨[37, 47, 1103, 6143, 63463, 131071, 524221, 1048573],[1],41538449729477051011458467212665009,116,1048574⟩),unpack 24 0xc286082861410a006002801810a086003821820a006003041810a085042801810a08500280140)
private def box22 : Box := ((72,⟨[37, 47, 1103, 6143, 63463, 131071, 524221],[1],39614265987658514010429857733,96,524222⟩),unpack 54 0x30c1890a185002861420a085042801410a005042821400a005042821410a0850438001f0e085082821420a005042821400c006043021410a1050028214001f86002801810a005002801440a005002821400a00500280140)
private def box23 : Box := ((72,⟨[37, 47, 1103, 6143, 131071, 262111, 380777],[],39614237520262854629718950579,96,380778⟩),unpack 50 0x2861c00c105142821800a086003061800c106003041810a086042821800a085043001420a007003001410e005083821400c006082841c30a006082801800a086003041810c005042801c10a08604282140)
private def box24 : Box := ((72,⟨[1103, 6143, 63463, 131071, 262111, 445183],[1],5070624329130596992754942597691,103,445184⟩),unpack 32 0xa205143861c00a007083801c00c006002821400a006143021400c085043821400a186082801810a005002801810a00500280140)
private def box25 : Box := ((73,⟨[37, 47, 1103, 6143, 63463, 131071, 262111],[1],19807170777765791080074587703,95,262112⟩),unpack 54 0x3101420a086042821410c005082841810c006003021410c0870003e03f02f86183001850a085043021410a005042821810a085042821800a186082801800a005002821400a005002801830a005003001400a00604280140)
private def box26 : Box := ((73,⟨[47, 6143, 8191, 63463, 131071, 163243],[1],2475890626302593278504299159,92,163244⟩),unpack 48 0xc405083801810c005042801430a086043021400a185042801410a0060028218000f850c2821420a005042801410a105082801800a085043001430a106042821400c005042801400e00600302140)
private def box27 : Box := ((73,⟨[37, 1103, 6143, 8191, 63463, 131071, 144383],[],633827493156554834258717517709,100,144384⟩),unpack 45 0x1820c1007c3821410c105103021410a005083041420e007002821400a086082801410a006042821400a085042841400a006003041430a005083041400a005042801410a00704282140)
private def box28 : Box := ((74,⟨[37, 47, 1103, 6143, 8191, 63463, 131071],[1],618976448301214350931059543,90,131072⟩),unpack 53 0x14b00f80fc2841410a105002821400a086042841820a005042801c002f85043001420a085042821810c086002821410c005082861400a006043021800a005142801430a005002821800a005002821800a00504280140)
private def box29 : Box := ((74,⟨[47, 6143, 8191, 63463, 163243],[1],18889690521187701921129,75,163244⟩),unpack 46 0x28a1800c287042821800a105043041400a105002821400a085042821400c186103061c00a087003021400a005002821400a085002801830a105002801400a006002801400a10504280140)
private def box30 : Box := ((74,⟨[37, 6143, 8191, 63463, 103681],[1],9444812023259502906153,74,103682⟩),unpack 39 0x5143881840a106002821400a005002801420a086002801820c107002841400a005002821400a085082841410a085002801410a0860003e1410a08700302140)
private def box31 : Box := ((75,⟨[37, 47, 1103, 6143, 8191, 63463],[1],4722451559087932120233,73,63464⟩),unpack 48 0xc485082841400a0060003e03f0c1050c2801420a185002801400a085042821800a086002841810a085082821400a085042801410a0017c2801840a005003021410a085002821c20a00700280140)
private def box32 : Box := ((75,⟨[37, 47, 1103, 7933, 8191, 36857],[],1180599461048119738999,71,36858⟩),unpack 36 0xa285003081400e005043001820a085042801400a1050c2801410a085042801410c005082841800a0050428214000f87042841410a08604280180)
private def box33 : Box := ((76,⟨[37, 47, 1103, 6143, 7933, 8191],[1],590315746470298686003,70,8192⟩),unpack 47 0x52003e03f0a086002841430a086002801810a086042801400a286042821420a085042821410a085042821800c005103001400c105002821820a006002801400a006042801400a10500280140)
private def box34 : Box := ((73,⟨[47, 1103, 3967, 6143, 16381, 56827, 131071],[],39614206593122115291876457969,96,131072⟩),unpack 46 0x3021430a085103001410a085083001800a085083801410c085042801410a085042841810a105002801810a105042821410a005002841c10c086002821410a005042821420a085042801c0)
private def box35 : Box := ((74,⟨[3967, 6143, 14207, 16381, 103681],[],151118560223645320422659,78,103682⟩),unpack 50 0x2841410a0850c2821410a085042821410c005082841830e105083001800a086002821820a105002801410a005042801410a085003021820a105002801410a005042821410a086042821820a00504280140)
private def box36 : Box := ((70,⟨[47, 1103, 3967, 49141, 56827, 131071, 524287, 1048447],[],10633827159554996126803439950039610807,124,1048448⟩),unpack 55 0x5082841430a185003021800a105002801440a085042821c00a105002821410c085003021820a105002821400a085002821420a005042821400c086002801420a1050c2841410a085002821410a005043001410a00500282180)
private def box37 : Box := ((71,⟨[47, 1103, 3967, 8191, 49141, 56827, 131071, 524287],[],83076853921957879868650467434953271,117,524288⟩),unpack 46 0x28801f0a106082821800c0850c2841420a005003021410a005082841810c006043001810a085003801410a106002801410a107083001410a087003021410a085043021410a00504282140)
private def box38 : Box := ((71,⟨[8191, 14207, 49141, 103681, 126943, 131071],[],2535309404976654845150486884117,102,131072⟩),unpack 53 0x1430a205042841400a0050c2841410a085002821410a085042821400c085042801410a085042821400a185042821410c006003001410a085042821410e085002821420a086042821410a105042821400a00504300140)
private def box39 : Box := ((73,⟨[47, 1103, 3967, 8191, 49141, 56827],[],1208938865033611792480823,81,56828⟩),unpack 50 0x2881820a085002821400c106082801410a005042841410a085083021c10c087042841800e005002821400a1807c3021430a085042841800c007042821400c085042821c00c006042821410a08508280180)
private def box40 : Box := ((75,⟨[47, 1103, 3967, 8191, 14207, 24571],[],151123092614836483315333,78,24572⟩),unpack 43 0x60828801f0a1050807e1810a086002821810a085042821810a085042841800c085002821410a085043001400c105083021420a105043001410c006042821410e00700282180)
private def box41 : Box := ((74,⟨[1103, 3967, 16381, 24571, 27823],[1],37779768200306728230483,76,27824⟩),unpack 34 0x2861850a085043001410c005002841410a085042821410c005002801420c185042821400c1850c2801400c005002801410a00500302140)
private def box42 : Box := ((75,⟨[37, 47, 1103, 6143, 16381, 23801],[],1180658634958306295927,71,23802⟩),unpack 32 0xc1050c2841810c105042841400c005002841420a085002821400a087003001810c107042821410a085002801c10a08604282180)
private def box43 : Box := ((76,⟨[1103, 3967, 6143, 8191, 10433],[],590333575844090464753,70,10434⟩),unpack 42 0x2841410a105082821410c085042801420a006002801430a105102841410c005002821400a005043001800c086042841810a105002821410a086043021410a00504280180)
private def box44 : Box := ((76,⟨[37, 47, 1103, 3967, 6143, 16381],[1],590354120189857704627,70,16382⟩),unpack 37 0x1450c0860428214000f871407e1450c085042801420a085042801400a1860c3001420a005002801400a005082801800a005003001410c00504300140)
private def box45 : Box := ((76,⟨[47, 1103, 3967, 6143, 8191, 14207],[],37782310770133104757889,76,14208⟩),unpack 29 0x1420c1850c2821410a086002821420c105082841410a086002801410c005042821410c0050428001f01f850428005f)
private def box46 : Box := ((77,⟨[37, 47, 1103, 6143, 7933],[1],72068825109302733,57,7934⟩),unpack 45 0x18600f85042841410a085002801410a1860c2821400a086082841800c006042801410a085003041420c005042841400a005042801810a085002821410a085043001420a08600300180)
private def box47 : Box := ((77,⟨[37, 47, 1103, 3967, 6143, 8191],[1],295195079572378026897,69,8192⟩),unpack 36 0xa3807c07e05f0a085043021410a005042841420a105082861810e005043021410a006003021410a085043001800c005043001420a08500280140)
private def box48 : Box := ((72,⟨[47, 1103, 7933, 56821, 524287, 1048447],[1],9903521437110922300820936547,94,1048448⟩),unpack 23 0x7102801840a285042801420a085002821410a006082801400a085002801400a00500280180)
private def box49 : Box := ((73,⟨[47, 1103, 7933, 8191, 56821, 524287],[1],77371335023492426957227491,87,524288⟩),unpack 46 0x2921450a0050c3061400c005042821400c085002821400a0850030014000f86102801410a005082801400a005042821400a085042801450a085003001420a005042801400a00500280140)
private def box50 : Box := ((73,⟨[1103, 7933, 8191, 56821, 770047],[1],2417855691303203020772493,82,770048⟩),unpack 19 0x5142801400c185002821410a005003081400a185002821400a00500280140)
private def box51 : Box := ((72,⟨[1103, 8191, 28411, 63463, 524287, 770047],[1],5070610566770465665500134955591,103,770048⟩),unpack 22 0x30e1400a005082801400a285043001430c005002821400a005002801820a00500280140)
private def box52 : Box := ((73,⟨[47, 1103, 8191, 28411, 63463, 524287],[1],309485910130436046473145591,89,524288⟩),unpack 44 0xa5050c2801400a0007c2841400c005082801400a285102801400c085002801420a005002801400a0061430a1400a005002801410a005002801400a0060c2801400a00500280140)
private def box53 : Box := ((71,⟨[8191, 28411, 103681, 131071, 524287, 1015423],[1],1298074742928551143918530688273521,111,1015424⟩),unpack 23 0x6142801450e085042801410a0050c2801800c005002801410a085042801820a00504280140)
private def box54 : Box := ((72,⟨[7933, 8191, 28411, 103681, 131071, 524287],[1],10141218916306008653246680398291,104,524288⟩),unpack 54 0x3101420a105002801800c0050c2881400a185042801440a005003021400a005002801400a0850438018000f85142801450a085002821410a006082801400a005002801400a0050c2881410a005002801400a00500280140)
private def box55 : Box := ((73,⟨[7933, 8191, 28411, 103681, 131071],[1],19342876928678393042830893,85,131072⟩),unpack 44 0xa3860003e1420a005002861400a085002801420c085102821820a085002801400a006042801420a085042801400a1050c2821410c085002841420a006002801410a00500282140)
private def box56 : Box := ((72,⟨[1103, 7933, 8191, 28411, 131071, 144383, 524287],[],5192318202643012456355012483511713,113,524288⟩),unpack 36 0xc1860c2881410a085002821410a005042801c00a185042821410a005043001410c005082801410a085042841800c005082821810a00600282180)
private def box57 : Box := ((70,⟨[1103, 7933, 28411, 131071, 524221, 524287, 770047],[1],5316933332362019428940582109259435881,123,770048⟩),unpack 28 0xa306043021400c086042801820c1050c2821410a006042801400a005042801430a105002801400a00504280140)
private def box58 : Box := ((72,⟨[47, 1103, 7933, 28411, 131071, 524221],[1],618974489430759940600763463,90,524222⟩),unpack 45 0x1870c505042821410a0850428018000f86003001c20c1050c2801400a005002861400a006003061430a005002801400a0050c2801400a005002801400a0060c2801400c00500280180)
private def box59 : Box := ((73,⟨[47, 1103, 7933, 28411, 131071, 262111],[1],309487835090898530945549133,89,262112⟩),unpack 43 0x6202841410a105002801c00a105043041420c005002821410c0060003e1870a005003081400a006042821800a085042801400a006042821800c085042801400a00604280140)
private def box60 : Box := ((74,⟨[47, 1103, 7933, 8191, 28411, 131071],[1],9671531745060489132371373,84,131072⟩),unpack 55 0x52c2861440a085042821400a085042821400a0050428001f0a107042821410a085042801c00a105082841410a085042801400a105002801c00a0850007e1800c006182801400c185002801800a005003001400a00504280140)
private def box61 : Box := ((74,⟨[7933, 8191, 28411, 103681],[1],147575565370512112083,68,103682⟩),unpack 50 0x28c01f0a105002821410c005043001450a105042801c00c185142821400a105002821400a105082861400a005042801400a005082821400a006002801400a205003001410c006002801400c00608280140)
private def box62 : Box := ((74,⟨[47, 1103, 7933, 8191, 56821],[1],147574391551750142493,68,56822⟩),unpack 48 0xa5807c2841400a085002841400e000fc2841400c085002841400a085042801440a287042801420a005002801c20a105002801410a005002801400a006102801400c106002821400a00500280180)
private def box63 : Box := ((74,⟨[47, 1103, 8191, 28411, 63463],[1],590298653467349078793,70,63464⟩),unpack 43 0x62c2881400a005002801420a005002841400a005102801800a0850038001f0a085043001840c085042801810a085002821c10a005082801400c006003021810a00608280140)
private def box64 : Box := ((75,⟨[47, 1103, 7933, 8191, 28411],[1],73788494366110650963,67,28412⟩),unpack 25 0x14a00f80fc0be07f0a087042821410a087003001400a205002801410c185002801800c08500280140)
private def box65 : Box := ((77,⟨[47, 1103, 7103, 7933],[1],2252200327999689,52,7934⟩),unpack 34 0x2841460a0007c3061420c1050c2801420c006002801400c085003841c30c005002841400a005003021400c085043001810c08500300180)
private def box66 : Box := ((78,⟨[37, 47, 1103, 7933],[1, 1],35195584458393,46,7934⟩),unpack 53 0x1820c186042861810a085042841400a085002821810a005003041450a106082821410c085043001400a085002861430a086042801430a005002801400a085002821400a105043001410a005002801800a10600280140)
private def box67 : Box := ((78,⟨[37, 47, 1103, 3967, 6143],[1],36038954898349167,56,6144⟩),unpack 37 0x1860a1850c2821400a0870028214000f85042821810c105082821410a105083001810c005083821400a105042801800a0050428003f02f8500280140)
private def box68 : Box := ((79,⟨[37, 1103, 5827],[1, 1],550044577161,40,5828⟩),unpack 40 0xc105082821c20c085042841400a007042861820a185042841800a005043001c00a085042821400a105082801800a085043001800a105042821800e00504282140)
private def box69 : Box := ((79,⟨[37, 47, 1103, 3967],[1, 1],17600010531507,45,3968⟩),unpack 38 0x30801f0c100fc2861430a086082841810a005082801400a085002821420c105083001800a085003001410c0050028005f0a185043001420c08500280180)
private def box70 : Box := ((79,⟨[47, 1103, 2293],[1, 1],274949578269,39,2294⟩),unpack 34 0x2861440c085042801410a0050c2861810a085003001400c0050028014300f85043041410c085042821420a006002841810a00500280140)
private def box71 : Box := ((80,⟨[31, 37, 47, 1103],[1, 1],137534743251,38,1104⟩),unpack 49 0x1470a285043001410a086082801400e186042841410a005002841400a105042801400a0050028001f01f817c3881410a086042821800a305002801400a005003001400a005042841400a00708280140)
private def box72 : Box := ((73,⟨[37, 47, 1487, 49141, 131071, 282427],[],1208928148000811658453197,81,282428⟩),unpack 35 0x50c2841830a085002821400a085003001420a105043021400c085043021400a085002841420a005042821410a085082801400a08504282180)
private def box73 : Box := ((76,⟨[37, 47, 1471, 1487, 49141],[1],144119116558217733,58,49142⟩),unpack 39 0x51030214300f85043021430c005042801400c087042841420a005042801410a085083021410a105042801400c085082801410a085002821400c10500280140)
private def box74 : Box := ((74,⟨[37, 1471, 1487, 16381, 131071, 288751],[1],38685682530362090235107379,86,288752⟩),unpack 55 0x50c2841410a105042821400e005042821410e006142861400a106002801410a005042841400a085042821400a105082801410a085002821410e005083061810a005082841420a005003001410a005042821400a00604280180)
private def box75 : Box := ((75,⟨[37, 1471, 1487, 16381, 18047, 131071],[1],2417863531642988742802563,82,131072⟩),unpack 55 0x51803e1400a085082841420c005003821420a086002821800a085002881410a105042841800a085003001c10a086043021820a186002841400a005042821800e085082801400a1060c3861400a005002801400a00600280140)
private def box76 : Box := ((77,⟨[47, 1471, 1487, 8191, 14207],[1],9223912693990228413,64,14208⟩),unpack 35 0x70c2841430c105003821420c086003801820a105043021400c005042841400a085002841810a005042821410a005042801420a08600300140)
private def box77 : Box := ((78,⟨[37, 47, 1471, 1487, 8191],[1, 1],72066890197291149,57,8192⟩),unpack 50 0x28a1c20a085043021410a085002821810c085082821430a005042821400a085042821410c0050003e1830a200fc2861800c005082801400a005003021420c105082821400a085002801800c08500300140)
private def box78 : Box := ((78,⟨[37, 47, 1471, 1487, 6143],[1],18015989357504559,55,6144⟩),unpack 44 0xc285083041400a105002821400a005003081410a185102861410a085042821400a106042801400a005002861430a005042801400a006002801410a0050003e1400a00704300140)
private def box79 : Box := ((72,⟨[47, 1471, 13757, 16381, 49141, 131071],[1],77371258162940440200605049,87,131072⟩),unpack 46 0x30a1810e007102821410a085002881810a105042801400a185082861430e005002801400a005002841410a005002801410a005002821400a085003021410a086003041810a08700280180)
private def box80 : Box := ((73,⟨[47, 1471, 13757, 16381, 49141],[1],590300357538589315719,70,49142⟩),unpack 51 0x61c03e1410a106083001420c005043001410a085002821410a085042801410a005042841820a106042841400c085002801410a105002821410c005042821410a085002821420e005043001c30c08500280140)
private def box81 : Box := ((74,⟨[47, 1471, 13757, 16381, 24571],[1],295156184959212838089,69,24572⟩),unpack 34 0x30a01f0a085082861420a085002821410a085042801410c085042801410a085042841420c085002801400e005102801400a00500280140)
private def box82 : Box := ((75,⟨[1471, 6143, 8191, 13757, 18047],[],4722717770499308236669,73,18048⟩),unpack 43 0x5043021420a185002841820c185002801410a085042801430a185043021400c005002841800a005042821400a106042821810a105003001410a085002821800a08604282180)
private def box83 : Box := ((76,⟨[47, 1471, 6143, 8191, 13757],[1],36898277034432452007,66,13758⟩),unpack 43 0x5102881410c085042841440a005082821400a105002821400a186003801410a085042821400a085042821410e005042821410a0850428218000f850028003f0c08504280140)
private def box84 : Box := ((71,⟨[47, 1471, 7103, 16381, 24571, 63463, 524287],[1],5070603512755047996240980742411,103,524288⟩),unpack 54 0x30a1430c006042821400c006082821410a005042821410a006082801410e086082801400a105102841420a005002801450a005002801400a005002801410e085002841420e1050c2801410e085042801800a00504280180)
private def box85 : Box := ((69,⟨[1471, 24571, 113647, 131071, 1015423, 3079627],[1],1298074403665335156603972903406347,111,3079628⟩),unpack 44 0xa186102901410a0050c2801400a086002841800a086002821800a105042801400e007002801400a005002801420c207142821400a087002821410a006003001400a00500282140)
private def box86 : Box := ((70,⟨[47, 1471, 16381, 24571, 113647, 131071, 1015423],[1],324518706292277342163675979637427,109,1015424⟩),unpack 49 0x14700f85182861400a005002801400c185042821c00e185002801400a086002821820a085042821400a005083021410a006002861410a006042821800a005042821410a006042821c10a00504300140)
private def box87 : Box := ((70,⟨[1471, 7933, 16381, 24571, 113647, 131071, 770047],[1],41538381370232638642835443833369417,116,770048⟩),unpack 35 0x50c2821410c087042821800a206142821800a285043021410a005002801400a005002801400c186102801400a005002801400c08500280140)
private def box88 : Box := ((70,⟨[47, 1471, 7933, 16381, 113647, 131071, 786271],[1],81129653287675366996582103665317,107,786272⟩),unpack 29 0x1430a205082801400c205183001850a005002801400a005002801400a005043001810a005003041400c00500280140)
private def box89 : Box := ((71,⟨[47, 1471, 7933, 16381, 24571, 113647, 131071],[1],2535304889702750632381225899417,102,131072⟩),unpack 38 0x2961410a186043021810c105043801400a105002821400c0007c07e1410c0050428005f0a085042821420a005003041430c005002801400e00704280140)
private def box90 : Box := ((71,⟨[1471, 7103, 7933, 16381, 24571, 131071, 144383],[],162259816875805041520871173552979,108,144384⟩),unpack 49 0x1820a185083061410a005043021820a105002801820a005042801810a005042821c00a105083041800c086003041430c005002801810c086003801410a086003041410c086043041400a085002821c0)
private def box91 : Box := ((72,⟨[47, 1471, 7933, 16381, 24571, 113647],[1],19342988835842792321575527,85,113648⟩),unpack 44 0xa4807c2861410e005002801410c105003801410a085043001410a085042821410a106083821410a005043001410a006102801820a105002801400a185002801800a00500380180)
private def box92 : Box := ((72,⟨[47, 1471, 7103, 7933, 16381, 24571, 131071],[1],158457949893605970609024853833,98,131072⟩),unpack 27 0x71c03e1410a106042821410c005042821800a085002821800c205002841810a005003041400a00500280180)
private def box93 : Box := ((69,⟨[1471, 6143, 16381, 56821, 524287, 770047, 1015423],[1],2658460230474734194883811290214528861,122,1015424⟩),unpack 46 0x28a1470c0050c2801810a006003041420a106002801420a005002821820c105043001400c085003021810a086042821400a085042821800a086002801840c005002801410a00500280140)
private def box94 : Box := ((70,⟨[1471, 6143, 7933, 16381, 56821, 524287, 770047],[1],20769241004346037432688913847009431,115,770048⟩),unpack 46 0x28a1420a185082841410e005003041430c005003001410a006043841830c005002801420c086042821400a085043021410a006002821410c0007c2861430a005002801400a00604280140)
private def box95 : Box := ((70,⟨[47, 1471, 6143, 16381, 56821, 524287, 1015423],[1],162259746265244208677573097018861,108,1015424⟩),unpack 32 0xa205182821420a185042841400a005042801800a085043001c40c006042801410a005002801400a005002801430a00500280140)
private def box96 : Box := ((71,⟨[47, 1471, 6143, 7933, 16381, 56821, 524287],[1],1267655516097411923345430799431,101,524288⟩),unpack 53 0x1490c085042841410c1050c2801410a006003021410c0050003e1420c087082821800a105082801400a086002821410c087042821810a105002801410a0850430003f0a205002841410a005002821400a00500300140)
private def box97 : Box := ((71,⟨[47, 1471, 6143, 7933, 56821, 393143],[],19342875817135551732869113,85,393144⟩),unpack 50 0x2841840a086042821420a006042801840a105002821400a185082801400a085002821410a005083021410a085003021c10a105002801410c006082821400c085043001410a005042821420c08500282140)
private def box98 : Box := ((71,⟨[47, 1471, 6143, 16381, 28411, 380777],[],19342909846669090669525609,85,380778⟩),unpack 23 0x5043041820a105042801410a005082821810a085002821c00a105083041800a005042801c0)
private def box99 : Box := ((72,⟨[47, 1471, 6143, 16381, 28411, 63463],[1],9671480322596904496543413,84,63464⟩),unpack 35 0x5202821c00a086042821410e005042821410a0007c2821810e085042821800c2860c3001410c005042801400a006043801410a00504280140)
private def box100 : Box := ((72,⟨[47, 6143, 7933, 16381, 28411, 70607],[],19342991483455245745595437,85,70608⟩),unpack 30 0x3041840a086082801400a105003001420c087042801c00a085043021400a086082841420e005002821400e08504302140)
private def box101 : Box := ((73,⟨[47, 1471, 6143, 7933, 16381, 28411],[1],1208954089771382433403383,81,28412⟩),unpack 40 0xa405243821420a007003021410a0860003e03f0a005082801400a0050030005f03f85182821410a085042821410a087002801400a005003021400a00500280140)
private def box102 : Box := ((73,⟨[1471, 6143, 7103, 7933, 16381, 18047],[],38685748935998892079135753,86,18048⟩),unpack 30 0x2821420a106082881420c005043821420a005003001410c007003021420c087003821400c086043021420a00704280180)
private def box103 : Box := ((73,⟨[47, 1471, 7103, 7933, 16381, 24571],[1],1208947439888350364375223,81,24572⟩),unpack 30 0x29014600f86042801810a005002801400a185042801440a005042801400a086002821410a0860007e05f0c00500280140)
private def box104 : Box := ((70,⟨[1471, 7933, 18047, 24571, 113647, 131071, 262111],[],5192313863927810903832346235575009,113,262112⟩),unpack 36 0xc105083021400e085082801420a005002861820a006002841430a0050c3801400a005042821430a005002801410a085042821800a08504302180)
private def box105 : Box := ((72,⟨[1471, 7933, 8191, 18047, 24571, 113647],[],1237958261535504013241441599,91,113648⟩),unpack 42 0x28414300f850c3061410a085042821400c005043021800a105042821420a006002801800c086042821410a085043021410c086043021810a085002821810a08504282180)
private def box106 : Box := ((72,⟨[1471, 7103, 7933, 8191, 18047, 49141],[],154742995359554227429004321,88,49142⟩),unpack 33 0x1820a1850c3061400a006042801420a105002801410a006003021820c105002801c10a006042841410a005043001410c08504282140)
private def box107 : Box := ((68,⟨[1471, 6143, 7933, 18047, 56821, 131071, 524287, 2096893],[],2722260168423533666750304832584830898851,132,2096894⟩),unpack 46 0x2841430a185042801c00a085003061440a005042821810a005043021810a085002821400a185082821810a086002801810c005042821410a085042801810a085002821810c08500282180)
private def box108 : Box := ((69,⟨[1471, 6143, 8191, 18047, 56821, 131071, 524287, 1015423],[],1361130691107644909650580856452033171147,131,1015424⟩),unpack 40 0xa105102801c30c105082801410a006082821400e005042861800a085002801c10a0050c2861c00a086002821800a106002821800a085042801810c08604300180)
private def box109 : Box := ((71,⟨[1471, 6143, 7933, 8191, 18047, 56821, 131071],[],20282486494224394239699092830751,105,131072⟩),unpack 54 0x2861420a205003041400c006043001410e0050438014300f85082861820c005003821820a005042801410a085042821c001f85043041830c105082801400a085002801400c086042821800a085042821410a08504282180)
private def box110 : Box := ((72,⟨[1471, 6143, 8191, 18047, 28411, 63463],[],618978228661901066693221181,90,63464⟩),unpack 45 0x1420a185042821800a185082801800a105043001410a085003021810a087002841810a105083001420c086082801410a005042821c00a085042821800c005043821410c08604282140)
private def box111 : Box := ((73,⟨[1471, 7103, 7933, 8191, 18047, 24571],[],77373072159288718629211151,87,24572⟩),unpack 30 0x28801f0c186042821400a185002821810e005042801810a105082821410a005042801410a0860007e1410a08604282180)
private def box112 : Box := ((66,⟨[1471, 49141, 56821, 262111, 16777183, 2147483647, 6108790783],[1],182687704673803090988812459219009665472205333013,158,6108790784⟩),unpack 54 0x28c14a0a085002801420a005002821400a285002841400a005002801400a007042801410a005002801800a306042801420a006002861430a006082801400a005002821400c105002821400a005002801c10a10500280140)
private def box113 : Box := ((67,⟨[47, 1471, 7933, 49141, 56821, 262111, 16777183, 2147483647],[1],11150372601544726413700410769537885609558161,144,2147483648⟩),unpack 30 0x29601f0e086002801c00e0050c2801400a006103001440a005002821c00a085002801400a005102801400a00500280140)
private def box114 : Box := ((69,⟨[47, 1471, 7933, 49141, 56821, 262111, 524287],[1],162259286609366665372725092011407,108,524288⟩),unpack 52 0xa3052803e1400c105042801400c185182801400a005002801400c005082801410c085042801810a105003801840a105002821400a005002801400a005002801400a206043801410a086003021400a00500280140)
private def box115 : Box := ((69,⟨[47, 1471, 49141, 56821, 262111, 1015423],[1],39614120190445844125320932091,96,1015424⟩),unpack 45 0x1860a085002841400a105003001440c085002841810a085042801410a006043061800a105042801400a005042801420c085083021400c006042821410a085042801410a08600302180)
private def box116 : Box := ((69,⟨[1471, 7933, 49141, 56821, 262111, 770047],[1],5070605793167895518418989977761,103,770048⟩),unpack 30 0x2881460a005103021400a005002801800a105002801400a005082841410a006002821400a087042821400a08504282140)
private def box117 : Box := ((69,⟨[47, 1471, 7933, 49141, 56821, 262111, 786431],[],81129694885619794766185674916997,107,786432⟩),unpack 14 0x3061400a085042821810a105042841400a086002801c0)
private def box118 : Box := ((68,⟨[1471, 8191, 49141, 56821, 524287, 761567, 770047],[],2658459351176241970513294157084956711,122,770048⟩),unpack 35 0x6083841830a0050c2801410a005042821800a105002821800a087042821400c1060c2801420a085002821410e005082821400a086002821c0)
private def box119 : Box := ((66,⟨[1471, 56821, 524287, 770047, 1015423, 1048447, 6290047],[1],174224655359035102977693188397282757091103,138,6290048⟩),unpack 47 0x5102861820a085002841400a006042841410a006042801800c105083841810a085042801420a105002801400a085003021410a085002841420e086082841410a005002801410a00600282180)
private def box120 : Box := ((66,⟨[1471, 49141, 56821, 524287, 770047, 1015423, 2096893],[1],2722259374538703564732644813294211292671,132,2096894⟩),unpack 45 0x1460c106002821400c085042801830a205042801400c006003801400a2060c2801400a0050c3061c00c085042821400c105082801400a005002801410a005002821400a10504280140)
private def box121 : Box := ((66,⟨[1471, 49141, 56821, 524287, 1015423, 1048447, 4620281],[],2722260083575512848654112069073043037169,132,4620282⟩),unpack 22 0x3041430a185002821410a005002841410a005042821810a006043021c00c08504282140)
private def box122 : Box := ((66,⟨[1471, 8191, 56821, 770047, 1015423, 1048573, 6290047],[1],2722260240296923501936429945115630948061,132,6290048⟩),unpack 24 0xc186082841800a085003021410a086003041420c086042821810a086003001410a00704282180)
private def box123 : Box := ((66,⟨[1471, 8191, 56821, 770047, 1015423, 1048573, 1572511],[1],680564735482827945952320767940800114493,130,1572512⟩),unpack 21 0x1850a105002801430c085042821400c085042821400a085002841410a005003001c0)
private def box124 : Box := ((67,⟨[1471, 49141, 56821, 524287, 770047, 1015423, 1048447],[1],1361130336386730336899997880942840644309,131,1048448⟩),unpack 52 0xe406082841420a086043001410a085042821800c0050428001f0c1850c2801400a005082821410a086043801810a005043821400a1860c2801410a005042821c00e0850028214001f817c2821410a08600282180)
private def box125 : Box := ((66,⟨[1471, 7933, 49141, 56821, 770047, 1048573, 2096893],[1],42535304051469074576964819047334738039,126,2096894⟩),unpack 18 0x28a1440a005002821400a005002821400c185002841410a00500280140)
private def box126 : Box := ((67,⟨[1471, 7933, 49141, 56821, 770047, 1048447, 1048573],[1],21267662168193892980230766966040214781,125,1048574⟩),unpack 39 0x51c30a1400a205003061400c005042801400a006002821400a0007c2841420a085003001410a005043821410a0060c3021410e006042821410c00700280140)
private def box127 : Box := ((68,⟨[1471, 8191, 49141, 56821, 524287, 770047, 1015423],[1],10633840895480370671619912730736801877,124,1015424⟩),unpack 48 0xe3007c30c03f0a1850c2801400a005083021410a085082801400c005043801820a1850c2801410a105042801400e005082821400a085003001410a085000be1800c005003061800a00500280140)
private def box128 : Box := ((68,⟨[1471, 7933, 49141, 56821, 524287, 770047, 1048447],[1],10633841225337550717905427776916176639,124,1048448⟩),unpack 40 0xa3807c2821810a086043001840a285082821410a086002841410a005002841400e007042821810a007043821400a085002801400a0060c3001400a00500280140)
private def box129 : Box := ((68,⟨[47, 1471, 7933, 49141, 56821, 524287, 786431, 1048447],[],170141464208514312063962729195020731803,128,1048448⟩),unpack 51 0x7083081400a085042821810e105082841400a085043001410c085043001410c007083001400a086002841820a105042801410a085043001410c006042861420a105002801810a085002821810c08504280180)
private def box130 : Box := ((65,⟨[47, 1471, 56821, 1015423, 1048573, 2096893, 6290047],[1],42535310637172706718325158907346328903,126,6290048⟩),unpack 44 0xc2850c2801400c085003061430c185002821800c006043021800a006082821410a007002821400a185102861800c005002821400a006003021400a006083041800a00500282140)
private def box131 : Box := ((66,⟨[47, 1471, 49141, 56821, 1015423, 1048573, 2096893],[1],332307167183536781338075317062957709,119,2096894⟩),unpack 48 0xa3850c2821810a085042841400a005043021410a006003081420a105042801400c005002841400a0050428001f0e086042821810c006082841420a005002801810a005082841400a00500282140)
private def box132 : Box := ((66,⟨[47, 1471, 56821, 1015423, 1048447, 1048573, 1572511],[1],5316913829390610018482582036305467981,123,1572512⟩),unpack 29 0x1c50c0050c2801c00e0050c2801410e005043801420a086102801810a085003001810e005042801810c10600382180)
private def box133 : Box := ((67,⟨[1471, 49141, 56821, 524287, 1015423, 1048447, 1155071],[],680565462792339081022940786877739447879,130,1155072⟩),unpack 53 0x1820c1050c2821410e005082801410a085042801410c085042801810a085043001820a1860c3021400a185002801410a085042821400a105042801410a085003821410a005043001420a106042841400a006002821c0)
private def box134 : Box := ((67,⟨[47, 1471, 49141, 56821, 1015423, 1048447, 1048573],[1],166153662829756972713229073657409711,118,1048574⟩),unpack 38 0x3121410a085042821400a105002841400c0007c07e1420c085083021400e007043021410a085042801430c185002801800a005003061400a00600280140)
private def box135 : Box := ((68,⟨[47, 1471, 49141, 56821, 524287, 1015423, 1048447],[1],83076910643345569600686581993454309,117,1048448⟩),unpack 37 0x14700f80fc3801840a286082841810a006002821410a085042821400c085042821400a105043801400a086003001400a006002861400a00600280140)
private def box136 : Box := ((66,⟨[1471, 56821, 1048447, 1048573, 1491403, 1572511],[1],166153609390762942989736910956196703,118,1572512⟩),unpack 42 0x28a1460e005042801800c185082801400a086082841400a005042801400a205043001430a1050c2801400c005002801400a085002801400c085082821400c00500280180)
private def box137 : Box := ((67,⟨[1471, 49141, 56821, 1048447, 1048573, 1491403],[1],5192303595378017566464502659312693,113,1491404⟩),unpack 30 0x28a01f0a207043041420a105002801810a005042821800c206003041400c085043001400c005003001400a10500280140)
private def box138 : Box := ((69,⟨[1471, 7933, 8191, 49141, 56821, 524287, 770047],[1],83076963810988898752500945608810367,117,770048⟩),unpack 48 0xc3060c3061840a007002841400a086002841400e005083021400a085002821810c085003041430a006082801810a007002821800c086083001810a0007c07e1830a006082801400a00500282140)
private def box139 : Box := ((69,⟨[7933, 8191, 49141, 56821, 524287, 829643],[],20282463759950485089113429304871,105,829644⟩),unpack 47 0x5082841830c086083021420a005043001400e105082801410c085082801c00a005042841420a087002801410a085002841800a086042821410c085042801c10a185002821410a08500282180)
private def box140 : Box := ((69,⟨[47, 1471, 7933, 49141, 56821, 524287, 1048447],[1],649039003581424099751775028686639,110,1048448⟩),unpack 47 0x51830c1420a086042821800a106042841810a007003001810c0007c3061830c005042801400a006003041400c005002801400a1850c2841400a005002801420a005002801420c085002801c0)
private def box141 : Box := ((69,⟨[47, 1471, 7933, 8191, 49141, 56821, 524287, 786431],[],1329231456937680903389411877602220059,121,786432⟩),unpack 45 0x1430a105103001440a005003021800c086043001410a105082801410a005042821400c086042821410a085002861c10a005043021410a006042821410c0007c2821410c08604282140)
private def box142 : Box := ((69,⟨[47, 1471, 8191, 49141, 56821, 524287, 761567],[],162259692597053650769530723946711,108,761568⟩),unpack 24 0xa1007c2841440a085042801430c006043021410a006043021800a085043801800a08604282180)
private def box143 : Box := ((70,⟨[47, 1471, 7933, 49141, 56821, 262111],[1],309485618772478938773467761,89,262112⟩),unpack 47 0x52c2881400c186042801430a005002821400a0050028001f0a185042801410a0860030003f02f85082801410a001fc2821410c085043001410c005082841810a105042801800c00500282140)
private def box144 : Box := ((70,⟨[47, 1471, 7933, 8191, 49141, 56821, 524287],[1],5070622051792264941448436840367,103,524288⟩),unpack 39 0x52803e03f02f81fc28a09f0a206042841430c005082801410a085002801410a085002801420a006002801400a0060017e1440a005002821800a00500280180)
private def box145 : Box := ((70,⟨[1471, 7933, 8191, 49141, 56821, 288767],[],19807086577031349720076314667,95,288768⟩),unpack 32 0xa186043041820a005003021810a005043041430a105042821410a005002841400a005042821400a085042801410a08604282140)
private def box146 : Box := ((70,⟨[47, 1471, 7933, 49141, 56821, 196583],[],77371306297904611940367011,87,196584⟩),unpack 30 0x3081400a086042841820a105002801420a106003001400a087042821410a006083801420a085042821400a085042801c0)
private def box147 : Box := ((68,⟨[47, 1471, 49141, 63463, 262111, 524287, 909151],[1],20769204095845633146865122538778487,115,909152⟩),unpack 34 0x3061420a206142821820a0050028a1420a085002801800a005003001400a005002861400a085002801400a006042801420a08600300180)
private def box148 : Box := ((69,⟨[47, 1471, 28411, 49141, 63463, 262111, 524287],[1],649038341889378423755333268565107,110,524288⟩),unpack 53 0x1890c185042821410a005042821810c085003041800e085042821400e005082821c00a0850003e1860a005043001810a005102821400a087003001420a005002821410a005042801410a085042821400a00600282140)
private def box149 : Box := ((69,⟨[47, 1471, 28411, 49141, 63463, 524221],[1],2475884787496643508637662471,92,524222⟩),unpack 28 0xa405082821410c005082801410a006003021400a105043041420a005042801400a005042821410a00500300140)
private def box150 : Box := ((68,⟨[1471, 8191, 28411, 49141, 380777, 524287, 770047],[],664615189215330759026646732980190031,120,770048⟩),unpack 27 0x60c3041400a105002801430a105002821400a086042841400a005043021820a006042801420c08500282180)
private def box151 : Box := ((69,⟨[1471, 8191, 28411, 49141, 63463, 524287, 770047],[1],332308467316874726888242317275900067,119,770048⟩),unpack 54 0x30a1420c087082821800a005043021410a085042801820a205102821410a0050c3061400a085042801810a005002801420a005042801400a006042821400c006042801440c185002801410c005002801400a10500280140)
private def box152 : Box := ((70,⟨[47, 1471, 8191, 28411, 49141, 380777],[],77371639194455340657238913,87,380778⟩),unpack 46 0x30418300f86082881410c106003001420a005043021800c005082821410a085003001810a105002821410a085043001420c106082801410a005042821c00a087003021410c085082801c0)
private def box153 : Box := ((70,⟨[47, 1471, 28411, 49141, 63463, 262111],[1],1237944755237834284953342861,91,262112⟩),unpack 33 0x1ca0a085042821400a086042801820a085082801410a0060428214000f80fc2881410a086002841400c005002801800a00604280140)
private def box154 : Box := ((70,⟨[47, 1471, 8191, 28411, 49141, 63463, 524287],[1],20282525565183829251652676930067,105,524288⟩),unpack 32 0xa3807c3021410a087002821410a085043801820c1850c3001400c005002801410a005102861400a005002801400a00604280140)
private def box155 : Box := ((70,⟨[1471, 8191, 28411, 49141, 63463, 288767],[],79228492237643577755007534367,97,288768⟩),unpack 19 0x6043041820a105003001810a085002841410a085042801410a08504282180)
private def box156 : Box := ((68,⟨[7933, 8191, 28411, 49141, 282427, 524287, 770047],[],2658462563980460814559342284805574663,122,770048⟩),unpack 26 0x2861430c085082821400a085002821410e005043001420a105002821410a085042801410c00604302140)
private def box157 : Box := ((70,⟨[47, 7933, 8191, 28411, 49141, 282427],[],309486767154851828432875849,89,282428⟩),unpack 48 0xa1051003e1c20a106083001420a085002821400a085002841430e005042801410a085002841400a085002821410a105042821800a086043021400a085042821410a006043021410a08504282140)
private def box158 : Box := ((70,⟨[47, 7933, 28411, 49141, 70607, 262111],[],2475893457758063084484235589,92,262112⟩),unpack 41 0x1430c186002841c00a085002821410a086003041450a086042801800c005003001810a085003041820a105042801400a085042821400a105042821800a08504282140)
private def box159 : Box := ((67,⟨[1471, 7933, 28411, 49141, 131071, 144383, 524221, 524287],[],21778097534618252029107644600574499657711,135,524288⟩),unpack 44 0xa205082801420a085002841800a085042821c00a187002841400c106042821400e085082801810a005042821c10a006082821810a085002841420a005002821810a085002821c0)
private def box160 : Box := ((67,⟨[1471, 7933, 28411, 49141, 131071, 262111, 524287, 577531],[],43556202738755888136511675625520573864857,136,577532⟩),unpack 37 0x1840c105042801820a006003841420a005082801400a106083001800c087042801420a105003001410c005082841430a005002821410a086002801c0)
private def box161 : Box := ((68,⟨[1471, 7933, 28411, 49141, 131071, 144383, 262111, 524287],[],10889069539175890812465417894172844429701,134,524288⟩),unpack 50 0x28601f0a107083801420a185043021410a0060c2801410a007042801c00a087002821410a086042841410c1050c2801400a006042821400e005042821410c085043821420a085043021420a08500280140)
private def box162 : Box := ((68,⟨[1471, 7933, 28411, 49141, 131071, 144383, 524221],[],41538503786319805810763273933121553,116,524222⟩),unpack 39 0x50c03e1830a105042801420a006003041420a005042801420a106003001410e005083021420a005002801410c086042841410a085042801820a08500382140)
private def box163 : Box := ((65,⟨[1471, 49141, 131071, 524287, 577531, 909151, 1015423, 1048447],[],713625379902717926962349667806034731938034519,150,1048448⟩),unpack 55 0x5082861c20a085043021410a005082801810a086042821400a105002821410c006042821810a085043801420a105082821410c005082841410c085042801410a087002821410e005042821400c085043021410a08504282140)
private def box164 : Box := ((70,⟨[1471, 7933, 8191, 28411, 49141, 131071, 144383],[],649042835967550955409954917460763,110,144384⟩),unpack 47 0x50c28601f01f85083021420e105042821410a005082801810a085042801410a085043001800c0860828414202f85042821800a085043821410a085002821410a087042821420c00504300140)
private def box165 : Box := ((70,⟨[47, 1471, 7933, 28411, 49141, 131071, 262111],[1],20282651719746975128944862419521,105,262112⟩),unpack 37 0x1850c085043001810a086003081860a0060c2801810a086002821c00a005003021410c006043801400a085002801850a006082801800a00500300140)
private def box166 : Box := ((71,⟨[47, 1471, 7933, 8191, 49141, 56821],[1],9671462484845637869045841,84,56822⟩),unpack 45 0x14b0a105043021400a0850438001f01f817c0fe1800a186042821c10a0850c3801410a006042821c00c0850c2801420c085002801c00a105002801800a006043041400a00608280140)
private def box167 : Box := ((71,⟨[47, 1471, 8191, 28411, 49141, 63463],[1],38685921194276854569448941,86,63464⟩),unpack 44 0xc585043021410c085042801820e086083001420a085003801810a0860003e03f0c085082841420a006003001410a106042801420a0850028218002f81fc3041400a00500280180)
private def box168 : Box := ((71,⟨[47, 1471, 7933, 8191, 28411, 49141, 131071],[1],633835284427007921381351290401,100,131072⟩),unpack 37 0x14700f86042841410a105082841420a085003001410c006042821410a085042801410a105043001810a0850030014001f85002801830a00504280140)
private def box169 : Box := ((67,⟨[8191, 56821, 63463, 131071, 770047, 786271, 12050431],[1],21778073491995606661550943799447326761511,135,12050432⟩),unpack 47 0x51428a1450c285002801410c085042801420c005002821400c086082841410a105003001800a085002801400a005042821810a087003001420a005002801430c005082801400a005002801c0)
private def box170 : Box := ((67,⟨[1471, 24571, 56821, 63463, 770047, 1048447, 4194271],[1],340282453641765221873681932113039022467,129,4194272⟩),unpack 51 0x5183021410a086003021400a085003041400a185142841410a086002801410a085003001400a005002801410a105002821830a005083821810a005042821420a005002821400e105082821410a00504280180)
private def box171 : Box := ((68,⟨[1471, 24571, 56821, 63463, 131071, 770047, 1048447],[1],10633829211626957198570470178009036067,124,1048448⟩),unpack 40 0xa406143081800a185082821c00a085003021c00a006082801400a005043001400a005002841400a0850003e1810a085042801810a085042821400e00504300140)
private def box172 : Box := ((67,⟨[47, 1471, 56821, 63463, 131071, 786271, 2096893],[1],41538376661487353906887961009752773,116,2096894⟩),unpack 51 0x51830e1c20c186002841400a085043001410a085002821400a1850c2801410a085002801400c0070028a1400a086042821800a086042821800a006002801400a005043001410a085043801420a00500280140)
private def box173 : Box := ((68,⟨[47, 1471, 56821, 63463, 131071, 786271, 1048447],[1],20769198235487662814275674560786967,115,1048448⟩),unpack 47 0x51803e1420a085043041410c007042821400e006102881810a0060c3001400a005002801410c085003021430a105002801c30a005002801400c185002841410c006003001420a00500300140)
private def box174 : Box := ((69,⟨[47, 1471, 8191, 24571, 56821, 63463, 131071, 524287],[1],2658458220239326460779795128564902637,122,524288⟩),unpack 50 0x38a1820a185002861820a085002821800a105042821800c005042801410a085042821800a086003021820a085002821c10a085042801840a186042801810c005002821410c006042801400a10500300140)
private def box175 : Box := ((69,⟨[1471, 8191, 24571, 56821, 63463, 131071, 770047],[1],83076869953785366750527896238982051,117,770048⟩),unpack 31 0x6143081430c005082801400a0007c3041410a005003001420a005042821410a085042821410c0850428214001f8500282140)
private def box176 : Box := ((69,⟨[47, 1471, 8191, 24571, 56821, 131071, 380777],[],10141206013464566736463346742143,104,380778⟩),unpack 23 0x50c2841830a206002821400c085003001800c005042801410a086043821410a085002821c0)
private def box177 : Box := ((69,⟨[47, 1471, 8191, 56821, 63463, 131071, 786271],[1],162259515976372144812023927129751,108,786272⟩),unpack 21 0x1850a105043001410a087002821810a1050028001f0c086042841400a10500380140)
private def box178 : Box := ((67,⟨[1471, 24571, 56821, 63463, 524221, 524287, 770047],[1],21267678693543969157859955072520786857,125,770048⟩),unpack 55 0x7143061420c0050028a1c50a005002801400a005103061810a105082801410a006002801400a005002801420a005002801400e106042801400a105003021400e285082801410e006042821800c085043001800a08600280140)
private def box179 : Box := ((69,⟨[47, 1471, 24571, 56821, 63463, 524221],[1],2475891597246288183684783111,92,524222⟩),unpack 38 0x28818600f87142841410a085082801400a085042801800e185083001400a105002801800e005003001800c105002801400a105042801400c10500280140)
private def box180 : Box := ((69,⟨[47, 1471, 24571, 56821, 262111, 380777],[],2475889818034078862318533793,92,380778⟩),unpack 28 0xc1050c2841410c086042821c00a085002821400a085042801430a085042801410a105002821810a08600282180)
private def box181 : Box := ((70,⟨[47, 1471, 8191, 24571, 56821, 63463, 131071],[1],5070616323195742905660058572051,103,131072⟩),unpack 40 0xa4007c07e05f03f85043041410c006082821400a085042801410c105002821810e006103021420a105003001c10a085002861400a105042801400c00500380140)
private def box182 : Box := ((70,⟨[47, 1471, 24571, 56821, 63463, 262111],[1],1237948160119151735840041101,91,262112⟩),unpack 30 0x30c1420a005043021410a0007c07e1450a187082801420a005002801800e185002801410a005002801800a08700282140)
private def box183 : Box := ((70,⟨[1471, 8191, 24571, 56821, 63463, 144383],[],39614217890567293528904681503,96,144384⟩),unpack 27 0x50c3041420a105042821810a085002821c00c005042841410a085002821400a105002821410a08500282140)
private def box184 : Box := ((66,⟨[47, 8191, 56821, 70607, 131071, 524287, 786271, 8123383],[],174224581076821366002135169660136072298563,138,8123384⟩),unpack 44 0xc085082841c30c286043041400c005042801400a0850c2841400a005043001810a085042821410c005043001420a085042801400a105042801800c106042821400c086002821c0)
private def box185 : Box := ((68,⟨[47, 7933, 8191, 56821, 70607, 131071, 524287, 786271],[],170141380959438191760124852036874226113,128,786272⟩),unpack 40 0xa2050c2821410a0007c2821410c085043041420a005042821420a007002821800c085082801400a085042821400a085083041410a105003001400a08504282140)
private def box186 : Box := ((68,⟨[47, 8191, 24571, 56821, 70607, 131071, 524287, 1015423],[],680565719169985825877242890719774750903,130,1015424⟩),unpack 35 0x5082841410e087042821800a106042821400e087042801410a106002821410a085043021820a105083801410c085002821410c08500282140)
private def box187 : Box := ((70,⟨[47, 7933, 8191, 24571, 56821, 70607, 131071],[],10141248814442973733717871031899,104,131072⟩),unpack 55 0x6143801410a105042821c10a005042801840a1860c2801800a085003821400a0850003e03f0a107042821400a085083061400a085003021800a085042801820a105002821410a086042801410a085043001420a08504380180)
private def box188 : Box := ((64,⟨[1471, 24571, 56821, 131071, 524221, 524287, 1015423, 1155061],[],22300753329112201991380016597211136461573527,145,1155062⟩),unpack 38 0x2861430e006083001410a085042801410a0850c2861810a005042821400a086002841810a005003001420c085042801800a085042821410a085043021c0)
private def box189 : Box := ((66,⟨[1471, 7933, 24571, 56821, 131071, 524221, 524287, 577531],[],87112478899046778224548195863666956904107,137,577532⟩),unpack 51 0x50c2821c10a106042841420c006003021400a085042821410c005083061810c085043021410c005082821820a005042801410a0050430218000f85043021420a087002841410c005042821810c08604282140)
private def box190 : Box := ((71,⟨[47, 7933, 8191, 24571, 56821, 70607],[],77372178547832653552028069,87,70608⟩),unpack 38 0x28601f0c106082861410c105003001420a085003001410c006083041810a005042821410a005082821c00a005043021810a085002821810c08604282180)
private def box191 : Box := ((71,⟨[47, 1471, 7933, 8191, 24571, 56821, 131071],[1],633837027747062516278796222241,100,131072⟩),unpack 38 0x30a1420a1050828401f0a085042821410e007002821810c086043021410c006002821800a0050c2801810c185002821410a005042801430a00600300140)
private def box192 : Box := ((70,⟨[47, 8191, 24571, 28411, 63463, 70607, 131071],[],40565069973836141348304533062799,106,131072⟩),unpack 54 0x3861440c006002801400c205002861400a085002821410c005082821810a205002821410c005082821410a085043021400a006002821800a085042801430a186082801410a087002821410e006002841410e00600282180)
private def box193 : Box := ((72,⟨[47, 1471, 7933, 8191, 28411, 49141],[1],4835816347071495001803231,83,49142⟩),unpack 44 0xa4807c07e1440a285082801410a006042821420a085002821400c085043021420a006002841400a085002821410a085000be07f0a0850438009f0a086002801400c10500280140)
private def box194 : Box := ((72,⟨[47, 1471, 8191, 24571, 28411, 63463],[1],19343354218770000480778371,85,63464⟩),unpack 41 0x1460c1007c3021420c086083041800c006042801410a085042801460c085082821410c086043021400c005003081400a005003801400a005002801400a10500280140)
private def box195 : Box := ((73,⟨[47, 1471, 7933, 8191, 24571, 28411],[1],2417957377014991629989361,82,28412⟩),unpack 47 0x61803e1470e400fc0be1410c0850430007f0a086002821810c085042821410a086042821400c185083021400a006082801400a0060013e0bf0c005002801410a0037c2821400c10500280140)
private def box196 : Box := ((74,⟨[47, 1471, 7103, 7933, 8191, 24571],[1],604510620848878446651453,80,24572⟩),unpack 39 0x61003e1c30a185083021810e085083021420a005042821810a005042821420a007003001820a186002801810a005003021400c005043021400a10500380140)
private def box197 : Box := ((74,⟨[47, 1471, 6143, 7103, 7933, 16381],[1],302249160523956545861259,79,16382⟩),unpack 33 0x18700f80fc0be1820a105042821420e085042821c00c005042821410a085042801410a0050c3021410c006043021400c00500282180)
private def box198 : Box := ((75,⟨[47, 1471, 6143, 7103, 7933, 8191],[1],151133805863605888965849,78,8192⟩),unpack 50 0x28c01f0c100fc28614302f86082841c10c085043021810a006043021820a105002821400a086042841400c005042801410a001fc28009f0a206043021410a086003041420c006002801410a00500280180)
private def box199 : Box := ((74,⟨[1471, 3967, 6143, 7103, 16381, 18047],[],19345312747902130956502147,85,18048⟩),unpack 53 0x1810a086043041420a085043001410a085042841810a1850c2821c20e105002821400a185082841400c085002841400c085002821410c085042801400c006003021c20a006082801400a085042821c00a085043801c0)
private def box200 : Box := ((74,⟨[1471, 6143, 7933, 10433, 16381],[1],9445710657907323075867,74,16382⟩),unpack 51 0x60c2881830c085042821430a105042801810c085002861410c085042801430c085003021420a085002801c00a087002821410a085042821410a085002841410a106002801410a006003001410a00500280140)
private def box201 : Box := ((67,⟨[1471, 16381, 18047, 49141, 131071, 524287, 909247, 1015423],[],348449455203981098564890534940327465580193,139,1015424⟩),unpack 54 0x2841430a007083041800a106082821c10c006042821400c086082801400a105083841420a005002821410a085043801810c007003821420a105042821410a085003021400a085043801410a085042821410a08504282140)
private def box202 : Box := ((66,⟨[1471, 14207, 16381, 18047, 131071, 1015423, 1048573, 1572511],[],348449284536466098832076738010505898240297,139,1572512⟩),unpack 43 0x50c2861410a206082801400c006082801400c085003041400a086082841400a007003801820a105002801430c005082801400a085043021c10c105082801400a08500282180)
private def box203 : Box := ((69,⟨[1471, 7933, 14207, 16381, 18047, 49141, 131071, 524287],[],42535422557361390576853015583258980643,126,524288⟩),unpack 49 0x1420a1007c3021420a105082881400a005042821410a005003801420a305042801800a005002821800a005042821810c086042821400a0050430403f0c085042841810a106082801810a00504380180)
private def box204 : Box := ((71,⟨[1471, 7933, 14207, 16381, 18047, 49141],[],618977766280460089516372259,90,49142⟩),unpack 41 0x1410a1050c2841810c085042801810a106042801410a0050c2861400c085042801410a085002861810a005042821410c006002841810a085043001800a0850430001f)
private def box205 : Box := ((74,⟨[47, 1471, 6143, 7933, 14207, 16381],[1],604540873372356841764171,80,16382⟩),unpack 53 0x1440a0860c03e1410c085042841420a006042821820a105042801400e005042841810a005043001410a085043001440c1850c3041410a005082801400a006002841400a085002801420c085002801410a00500280180)
private def box206 : Box := ((77,⟨[47, 1471, 3967, 6143, 7103],[1],9226764567440517261,64,7104⟩),unpack 31 0x50c28601f0a086002821410c0060c28803f0a085043021810c085042801810a105082821400a006002821400a08500300140)
private def box207 : Box := ((78,⟨[37, 47, 1471, 3967, 6143],[1, 1],144188493169913757,58,6144⟩),unpack 45 0x18400f850c30814301f85083021400a0050028805f0a086003021810c005002861420c086042821400a006042821800c006002801800c185042821400a105082801400a00604300140)
private def box208 : Box := ((79,⟨[47, 1471, 2293],[1, 1, 1],1100047587399,41,2294⟩),unpack 50 0x2841420a1807c2861820a1850c2841410c085082841c10a007042801c10a105042801410a005042821800a085042821400a085042801800a005003021410a085002801810a085042801410a00504282140)
private def box209 : Box := ((80,⟨[31, 37, 47, 1471],[1, 1, 1],550263664521,40,1472⟩),unpack 54 0x38a14500f85082821420a0860c2801400c105082801c00c086002801810a0850007e1400a085000be14403f85082821810a086002821800a085082801c00c085003021c10a085043801420a085082801400a18500280180)
private def box210 : Box := ((75,⟨[23, 37, 47, 6143, 131071, 3043063],[1],75557898064587207726993,77,3043064⟩),unpack 30 0x30c1400a505003001430a105103021400a005002801400a005042801400a005083001800c006002801400a00500300140)
private def box211 : Box := ((74,⟨[37, 6143, 11887, 524287, 770047, 12058531],[1],10141206050309530076399109532413,104,12058532⟩),unpack 30 0x2841460e305002821410a106042821410a085042801800c107002801c00c005002801420a006002821c00a00500302140)
private def box212 : Box := ((74,⟨[23, 37, 6143, 11887, 131071, 770047, 16777183],[1],81129650294750455223250314108631,107,16777184⟩),unpack 21 0x1840a2060c3021410a005082801400a005042801410a005003861400a00600280140)
private def box213 : Box := ((73,⟨[23, 47, 6143, 131071, 1048573, 7037101],[1],4951760774485432811062721619,93,7037102⟩),unpack 42 0x30a1800c185143001c20a005002841810a105103801400a005002801400a087042801400a005002821440a005082821410a005002821400a085002821400a10504300140)
private def box214 : Box := ((72,⟨[23, 37, 47, 1048573, 4194271, 4564607, 25161727],[],5192297137585554190413689449299223,113,25161728⟩),unpack 30 0x2841810a106082841400a005042801430c185082801400a185002801410c005042801410a105042821400c00600302140)
private def box215 : Box := ((73,⟨[23, 37, 47, 6143, 1048573, 4194271, 4564607],[],1267650718735961939008053552407,101,4564608⟩),unpack 31 0x5182821400a105003021430a005042801400a085042821820a105002801410a0007c2821810a085043021810a10600280140)
private def box216 : Box := ((74,⟨[23, 37, 47, 6143, 11887, 1048573, 4194271],[1],9903523409757540727376135061,94,4194272⟩),unpack 39 0x73003e1420a0050038c1420a005043021410a005043001800c005002801410c085042801440c005003021410a005003001830a005002801400a00500280140)
private def box217 : Box := ((74,⟨[23, 47, 6143, 131071, 1048573, 3518551],[1],2475880739075152410459584169,92,3518552⟩),unpack 29 0x1470c285102801400a005003041410c005043001430a005002801400a005082801410a0860003e1800a08500280140)
private def box218 : Box := ((75,⟨[23, 37, 47, 11887, 131071, 524287, 1572607],[1],39614115672808734442600935591,96,1572608⟩),unpack 45 0x1c90a086003021420a085002821400a0060c3861440a085042801810a105042841410a005042801400a007002801400a105002801400a006142801400a005082801400a00500280140)
private def box219 : Box := ((75,⟨[23, 37, 6143, 11887, 131071, 524287, 770047],[1],2535301722826998544250976903159,102,770048⟩),unpack 43 0x6243001810a185042821810a085002821800a085043001420a0050003e1410a085042801420a205102861400a005002801400a006082801400a0050030003f0a08500282140)
private def box220 : Box := ((75,⟨[23, 37, 47, 6143, 11887, 131071, 1048573],[1],309485180342503052539503861,89,1048574⟩),unpack 36 0xc586183021410a005002821830a005082801400a085003801400a086003041410c005002821410e0007c2821810a000fc3001400a00500302140)
private def box221 : Box := ((76,⟨[23, 37, 47, 6143, 11887, 131071, 524287],[1],154742737745707640676213159,88,524288⟩),unpack 52 0xa7007c3061430a005042801410c0060c2801400a085003001810a000fc2861410a085003041410c085003021800a085082821810a0050428214002f85042821410a086042801400a085003001400a08600280180)
private def box222 : Box := ((76,⟨[23, 37, 47, 6143, 131071, 380383],[1],9444740361767691249513,74,380384⟩),unpack 44 0xc3071c3041410e005082801400c185042801c10a005082801800c085002801420a085003001400e005042841410a085003001420a106003021400e0850430001f0a00608280140)
private def box223 : Box := ((76,⟨[23, 6143, 11887, 131071, 445183],[1],75557951807222325047829,77,445184⟩),unpack 19 0x51828c1c00a005102801400a005002801400a005043801400a00500282140)
private def box224 : Box := ((77,⟨[23, 37, 47, 6143, 11887, 131071],[1],295148912228812922457,69,131072⟩),unpack 45 0x18900f80fc0be1440a105042801c00a185002821410a085002821400a005002841420a085042801800e007142841800c005142801400e085042801810a005002801400a00500280140)
private def box225 : Box := ((77,⟨[37, 47, 11887, 282577],[1],4503633416122431,53,282578⟩),unpack 41 0x1450a105002821400a105002801440a105082841400a005002801440a185042821400a105082801400a006003001410a005002821400a005043021400a10504280140)
private def box226 : Box := ((77,⟨[37, 47, 6143, 11887, 94207],[1],9223375971250821903,64,94208⟩),unpack 18 0x30e1800a287082801400a005002801800a086002801810a00704280140)
private def box227 : Box := ((77,⟨[37, 47, 6143, 11887, 141311],[],4611704303195533573,63,141312⟩),unpack 17 0x1430a087082821400a087002801420c085042821400a08504282140)
private def box228 : Box := ((75,⟨[24571, 27823, 131071, 136711],[1],9444766786597945462983,74,136712⟩),unpack 30 0x2861460a205003001430c085002841400a085002801400c005142801800a185002801400a005002801400a00504280140)
private def box229 : Box := ((76,⟨[743, 24571, 27823, 94207],[1],36893779981502776743,66,94208⟩),unpack 35 0x51028c1810c186002801400a085002801400a0050028a1450a005002801420a005002801400a185002801400a005002861400a08500280140)
private def box230 : Box := ((70,⟨[37, 94207, 131071, 144383, 190207, 1048573, 1572511],[],5316913002913473589210434398606689039,123,1572512⟩),unpack 50 0x2841430a005042861420c005042841400e006003001820c005082841810a085043001820c005042821800a085042801820c106082841c00e005042801410e085043001410a085043041420c00600282140)
private def box231 : Box := ((76,⟨[37, 47, 743, 49141, 94207],[1],4611794401653127629,63,94208⟩),unpack 46 0x3081470c085082841400a1007c3021410a085042821400a085042821420a085043001800c205002841430a005003001400c185003021400a005002801400a006003021400a00604280140)
private def box232 : Box := ((77,⟨[23, 743, 24571, 27823],[1],9007366114774527,54,27824⟩),unpack 46 0x28e1410a085042841400c0850003e1410a0051007e1410a085002881450a085002861410a085002861400a005002801400a085002801400a085002801420a005042801400c00504282140)
private def box233 : Box := ((77,⟨[37, 743, 24571, 34591],[1],18014858909688621,55,34592⟩),unpack 36 0xa185102821410a185002821400a0850028c1410a087003001c30a005002821400a005003001400a005042821810a085042821410a08600302180)
private def box234 : Box := ((77,⟨[23, 37, 47, 743, 49141],[1],1125938319212181,51,49142⟩),unpack 33 0x1880a105042821820a105003021400c085082801400a005083021410a0870030001f0c006142821400a005003021400a00500280140)
private def box235 : Box := ((77,⟨[47, 743, 24571, 40847],[],9007469335628989,54,40848⟩),unpack 23 0x6042841820a105042861410a085002801410a005042821400c085002821410a08508280140)
private def box236 : Box := ((78,⟨[23, 37, 47, 6143, 11887],[1],2251824676921767,52,11888⟩),unpack 49 0x1cb00f80fc0be1440a085002801420a085043001410a085003001410a0850428214003f86002821c00a205082861400a005002801840c085002801810a005002801400c085082801400e18600280180)
private def box237 : Box := ((78,⟨[23, 37, 47, 743, 24571],[1],562980615806811,50,24572⟩),unpack 37 0x14b0c085082841400a085043001410e0007c07e1420a186002821410e005002821410a105042821400c0017c0fe1800c005042821400a00508280140)
private def box238 : Box := ((74,⟨[47, 94207, 113647, 131071, 380383],[1],19342878242554110034747389,85,380384⟩),unpack 39 0x51430c1430c006083001410c005002801440a005102821810c005002801400c105002801400a105082801400c005002821400a085043001420c00500280140)
private def box239 : Box := ((77,⟨[47, 7103, 11887, 94207],[1],288236839662787299,59,94208⟩),unpack 55 0x71030a1470a086042821810e0050428001f0a285042821400c186002861400a006002801400a085002801400a085002801420c085043001800a005002821810a006103821410a085082821c00e005002801410a08500280140)
private def box240 : Box := ((78,⟨[23, 47, 7103, 11887],[1],70371069158811,47,11888⟩),unpack 38 0x28e1440a005082801400a185002841400a005002801420a0860030001f0e205183001810a087002801400a006002801400a007102801800a00500280140)
private def box241 : Box := ((72,⟨[37, 8647, 190207, 524287, 3145327, 67108351],[1],5192296884661744192392335563203417,113,67108352⟩),unpack 44 0xa605002841410c005002841400a085002821420a005002821420a0050030e1810a085002861400a085042801400a085042801800c005003021400e006082801400a00500280140)
private def box242 : Box := ((72,⟨[37, 8647, 190207, 196583, 4194271, 16777183],[1],649037133174405210618094232046177,110,16777184⟩),unpack 48 0xa485042821400a205042801400a005003161420a005042821400a085042821400e185042801810a105002801420c006002821410e006002801400a005002801400a005002801820a00500280140)
private def box243 : Box := ((73,⟨[37, 8647, 131071, 190207, 524287, 3145327],[1],10141205003971852520129064333657,104,3145328⟩),unpack 37 0x14c0c085042841420c005002861400a0050428014000f850030e1c10a006042801820a105002801400a005002801400a005003021400a00500280140)
private def box244 : Box := ((73,⟨[37, 8647, 190207, 196583, 524287, 4194271],[1],20282411620628408515263186354753,105,4194272⟩),unpack 35 0x61828c1400a205042801400a005002821400c0060428014000f85042821420c005042821410a005042801810a105003001440a00500280180)
private def box245 : Box := ((73,⟨[37, 131071, 190207, 196583, 524287, 4427263],[1],324518590001875525014179223920937,109,4427264⟩),unpack 25 0x1830a305102861800c005003001400a006102801c20a005002801400a006082801400a00500280180)
private def box246 : Box := ((71,⟨[37, 8647, 190207, 262111, 786431, 4194271, 16777183],[1],680564761064437699963496666854304270679,130,16777184⟩),unpack 45 0x1880a005302821430c005002821400a005142821410a005042801800a005003021410a085002821810c085002801800c005082801400a005002801400a005003061400a00500280140)
private def box247 : Box := ((72,⟨[37, 8647, 190207, 262111, 524287, 786431, 4194271],[1],21267650050916822472566567162976205431,125,4194272⟩),unpack 42 0x2901c50a005042801800c1050028014000f85042821810a006102821400a306103001c00a005002801400a005002801400a085002801450a005002801410a00500280140)
private def box248 : Box := ((72,⟨[37, 131071, 190207, 262111, 524287, 786431, 4427263],[1],340282405084282925365051842584193221199,129,4427264⟩),unpack 33 0x1450c0051c3021410a005142801430a005002801400a005002801430a005002801400a005002821400c105083021400a00504280180)
private def box249 : Box := ((71,⟨[37, 190207, 262111, 1048573, 4194271, 4427263],[1, 1],83076765655852679418237805413405273,117,4427264⟩),unpack 37 0x1430a105042801400a286202841400a005042821410a005082821400a007043001800a085043001810a086002841800a005002841400a00500280180)
private def box250 : Box := ((73,⟨[37, 8647, 131071, 190207, 262111, 524287, 786431],[1],664614222548738228479221424800270231,120,786432⟩),unpack 48 0xa405083061400a085003801c10a0007c07e1850a106002821800a186103041400a085002801400a006002801450a085003061800a005042801400a005002801410a006002821410a00604280140)
private def box251 : Box := ((73,⟨[37, 131071, 190207, 262111, 524287, 830111],[1],81129671266783509701036365386513,107,830112⟩),unpack 44 0xc185042821800a2861c2801410a006003001800a005042801440a206002881400c105002801400a005003001800a185002801800a005082801410a005003001420e08604280140)
private def box252 : Box := ((73,⟨[37, 8647, 131071, 190207, 262111, 1048573],[1, 1],5070605726798777796698323925937,103,1048574⟩),unpack 37 0x1450a0060c03e1c20a1850c2801440a086042841400a005002801800a005002841400a005002841400a005082821410a085042801400a08504280140)
private def box253 : Box := ((74,⟨[37, 8647, 131071, 190207, 524221],[1, 1],9671422121622887611760559,84,524222⟩),unpack 46 0x3081450a2050c3001420a005002801410a085043801400c105002801420a005002861400a086002801400a005082841440a205002801400a005042801800c005002801420a00504280140)
private def box254 : Box := ((75,⟨[37, 8647, 131071, 190207, 196583],[1],1208928533916670078321119,81,196584⟩),unpack 47 0x51428e01f0a1060c2821400c087003021410a0060428003f02f86102841440a185002801400a005002801410c0060c2801400a085002801400a085042801800a085042821410a00500280140)
private def box255 : Box := ((75,⟨[37, 8647, 131071, 190207, 262111],[1, 1],4835720285377153328092869,83,262112⟩),unpack 27 0x71003e18601f817c0fe1440a005043001420a106042821400a005002801810a005043001820a00500282140)
private def box256 : Box := ((76,⟨[37, 743, 8647, 131071, 262111],[1, 1],18889631675149836350781,75,262112⟩),unpack 34 0x3861820a1050c3801400c085043001400a105002801430a207082801400a185003021400a005043001800a085003001820e08500302140)
private def box257 : Box := ((77,⟨[37, 8191, 8647, 71327],[1],144116081465137833,58,71328⟩),unpack 51 0x5142801450a105043801810a085003081400a185082801400a005002861430a0060c2841400a005002801410a007002821400a005002801400a205042821410c085042801410c005042801810c08500280140)
private def box258 : Box := ((77,⟨[37, 743, 8191, 8647, 131071],[1, 1],590303241951510274461,70,131072⟩),unpack 51 0x51430801f01f870c2881410e0060c3061400a005042821400a005002821400a005082841810a005003001420c086042801800c085002881410a005102801400a0050028014002f85043021400a10504280180)
private def box259 : Box := ((76,⟨[37, 47, 743, 8191, 105971, 131071],[],37779142002796657528759,76,131072⟩),unpack 38 0x28a1410a086042821400e0070c2821400a185042821410c0850c3021400a085002821410a085003801c00a086002821810c005082821410a005042821c0)
private def box260 : Box := ((68,⟨[37, 47, 190207, 524221, 16777183, 33554167, 72343423],[1],5444517872499562710250961923280103416229,133,72343424⟩),unpack 39 0x62030c1400c005142861400a086002801440a005002801400a005082801400a006082881400a005002801400a105002801400a087002801400a00500280140)
private def box261 : Box := ((68,⟨[37, 47, 524221, 565183, 16777183, 33554167, 97385983],[1],21778071567409242570246295988399241790821,135,97385984⟩),unpack 33 0x1c80a085042801c10a006042821410a086042821400e085083001800c185043801420a006042821400c085042841400a00500300180)
private def box262 : Box := ((71,⟨[37, 47, 190207, 524221, 524287, 565183, 4194271],[1],166153516679036379090867729018527613,118,4194272⟩),unpack 49 0x1820e2863803e1c001f860038a1400e005002801400a086042821400a206002801400a005002801400a005002801400c285003081410c006002801400a005002801400c105002801400c086082801c0)
private def box263 : Box := ((72,⟨[37, 47, 8831, 131071, 190207, 524221, 1048573],[1],162259464666351057160712745802839,108,1048574⟩),unpack 23 0x6142821420a006043041400a085002841410a085043041420a005003801400a00500302140)
private def box264 : Box := ((74,⟨[37, 47, 8831, 131071, 190207, 262111, 524287],[1],40564982233674006471403283064831,106,524288⟩),unpack 55 0x51828a1440c1050c2801410a006003041400a006003021400a005043041420a105002801410c085042801420e006003841800a105042801410a005002801840a085042821c00e185002801400a005002801420a00500280140)
private def box265 : Box := ((74,⟨[37, 47, 8831, 131071, 190207, 524221],[1],154743126769763342333545443,88,524222⟩),unpack 50 0x30a1c70a1850c2861400c006042821410c006043001c10a0850003e1410c005143021410a005043001410a087002841400a0050028003f0a005002801440c106002821400a005002801420a00500280140)
private def box266 : Box := ((74,⟨[8831, 131071, 190207, 262111, 445183],[1],19807113518371169270062008861,95,445184⟩),unpack 34 0x2881830a205042801800a005003801400c285142821400a005002801400a085043801430c005082821400a006002801400a10500280140)
private def box267 : Box := ((75,⟨[37, 47, 8831, 131071, 190207, 196583],[],19342903145670996981524563,85,196584⟩),unpack 47 0x5082841420a085042821810a085002821c00a085042801420c0850c3061420a005003021830a005082801400e005042821410a006082801810a006042801410a105042821430a00500280180)
private def box268 : Box := ((75,⟨[37, 47, 8831, 131071, 190207, 262111],[1],77371710978288621444749313,87,262112⟩),unpack 32 0xc406083001410a087002861400a085042801810c085083841410c005042801410a0850003e03f02f87083821400a00504280140)
private def box269 : Box := ((75,⟨[37, 47, 8191, 8831, 131071, 190207, 524287],[1],1267660531133847061005697172511,101,524288⟩),unpack 22 0x3081c30e107002841810a005002801420c085002801820a006042821400a00604282140)
private def box270 : Box := ((76,⟨[37, 47, 743, 8831, 131071, 262111],[1],302234834979093544051737,79,262112⟩),unpack 52 0xa406042821800c085042821410a085042821410a006003801420a105083021400a005002821410a0050c3081440a005082801800a006002801810a005003021400a005102861400a085002801400a08500280180)
private def box271 : Box := ((76,⟨[37, 47, 8191, 8831, 131071, 190207],[1],2417875192659453812521953,82,190208⟩),unpack 51 0x62403e1430a006042801420c085042821800c000fc2821410a085042821410c005082821410a006003041830a185042821810a006082841800a085002801800a007042821400a085000be1420a08500280180)
private def box272 : Box := ((77,⟨[37, 47, 743, 8191, 8831, 131071],[1],9444874626832735823097,74,131072⟩),unpack 53 0x18b0c1860c2801410a005082801800c1850c3001400a005082801400a085002841410c085082821410a085002821410c0060003e1800c086083821410c005043021c001f85002801400a005042821400a10604280140)
private def box273 : Box := ((77,⟨[37, 47, 8191, 8831, 71327],[],2305862858975201941,62,71328⟩),unpack 49 0x1440c0860c2861410a085082821410a085042821410a005042801420c105002801400a105042801410e005042801800a186082801400a105043021800a007042821400a085042821410a08504280180)
private def box274 : Box := ((77,⟨[37, 47, 743, 8191, 105971],[],288234178443718729,59,105972⟩),unpack 28 0xa1807c3061440c005002821800a085002841410c085003021410a085002821400c086083021410a08600282140)
private def box275 : Box := ((77,⟨[37, 47, 8191, 8831, 190207],[1],18447064512054182943,65,190208⟩),unpack 26 0x28c1400a0860028a1400a005082821810a085002821800c086082841410a005003001410c00500280140)
private def box276 : Box := ((77,⟨[23, 743, 8191, 62597],[],2251853945616571,52,62598⟩),unpack 28 0xa106082861410c005082821400a105002801810a086002821420a085003001420a087042821810a005042821c0)
private def box277 : Box := ((72,⟨[47, 524287, 8748463, 67108351, 155170303],[1, 1],5192296865108376185163756289720023,113,155170304⟩),unpack 22 0x3081420a005002861450c0050c2801400a005042801400a005002801420a00604280140)
private def box278 : Box := ((73,⟨[37, 47, 8191, 524287, 8748463, 67108351],[1, 1],10141204880020117285644690192147,104,67108352⟩),unpack 51 0x62403e1430a105042801800c085042801400a285142801420c086042801400a085002841400a005003001800a005002861420a005002801400c106042801400e185043001800a105002801810e00700302140)
private def box279 : Box := ((71,⟨[47, 8191, 131071, 524287, 9043967, 389496823, 465567743],[],11150372611441756222633820854827956114819239,144,465567744⟩),unpack 16 0xa205042821810a085002841410a085042801410a00504300180)
private def box280 : Box := ((71,⟨[47, 8191, 524287, 9043967, 389496823, 465564191],[],85070591823132122015596754983746136633,127,465564192⟩),unpack 14 0x2861410a085042801420e105003001410a08504280180)
private def box281 : Box := ((72,⟨[37, 47, 8191, 131071, 524287, 9043967, 389496823],[1],2658456000183060235580698542695006103,122,389496824⟩),unpack 52 0xa7050c2821400a0850028218000f80fc2801830a085002821c00c0060c3001410c006003021410e086042821c10a006083001410c006082801810a005143801800e105002821c00a006002801400c08704280180)
private def box282 : Box := ((72,⟨[37, 23773, 524287, 9043967, 67108351, 98554111],[1],21267647960178659250397280866516498899,125,98554112⟩),unpack 28 0xc405003001410a005002821400c2051c2841400a085002801400c005003001400a005002801430a00500280140)
private def box283 : Box := ((72,⟨[8191, 23773, 524287, 9043967, 67108351, 113967103],[1],5444517885276967069790067220730569491561,133,113967104⟩),unpack 18 0x30e1830a085002881400c005042801400a005042801800c00600280140)
private def box284 : Box := ((73,⟨[37, 47, 8191, 23773, 524287, 9043967, 67108351],[1],83076750687403589914581990356028093,117,67108352⟩),unpack 46 0x2a001f0c0850428003f0a085082801400c285042821400c186002801400a005002801830c105002801400a0060c3041400a005002801400a005002801440a005002801400a00500280140)
private def box285 : Box := ((73,⟨[37, 47, 8191, 131071, 524287, 9043967, 48687103],[1],332307000876052518007115387331777183,119,48687104⟩),unpack 25 0x18c0a185002801800c185042801410a085042801410a0050428001f0a005003001400a00500280140)
private def box286 : Box := ((72,⟨[23, 37, 524287, 9128831, 67108351, 98554111],[1],20769187482460543436564183821761657,115,98554112⟩),unpack 49 0x1490a085043021400c286102801400c286142801400a005002801400a005002801430a005002801410a005002801400a105042821410a006002841c10a007002821410c005042801410a00600282180)
private def box287 : Box := ((72,⟨[37, 8191, 524287, 9128831, 67108351, 141688831],[1],10633824023867582973834084141315903249,124,141688832⟩),unpack 30 0x2901420c005003021810a105002801850a085042801410a087002821c00a186002801410a005002801400a00500282140)
private def box288 : Box := ((73,⟨[23, 37, 47, 8191, 524287, 9128831, 67108351],[1],81129639426560426592231853170999,107,67108352⟩),unpack 43 0x63c2821410c0850003e1850a285042801400a085042821400a085002801400a0050028018001f85002881800c085002801400a005082821400a005002801400a00504280140)
private def box289 : Box := ((73,⟨[47, 8191, 131071, 524287, 13942783, 48687103],[1, 1],41538376723241359190593670043914073,116,48687104⟩),unpack 26 0x2841420a0860c2881410a185002801400a105002801800c007083021800a005002821410c00504282140)
private def box290 : Box := ((72,⟨[23, 47, 8191, 16777183, 21110423, 67108351],[1],162259279269854741190089448114819,108,67108352⟩),unpack 48 0xa405042801410c0061830a1420a085042801410a005082801410a005042801420a105042801400a005042801420a085042801400c085042801800a005002861410a085002801400a00700280140)
private def box291 : Box := ((69,⟨[37, 8191, 131071, 70844413, 100663097, 389496823],[1],85070591894052842010348155990756971341,127,389496824⟩),unpack 31 0x5183061410a005002821400a105083001410a005042821410a086002841410a005043001410a005082841400c00500302140)
private def box292 : Box := ((70,⟨[37, 8191, 131071, 48687103, 70844413, 100663097],[1],10633824014058044849317160506292632101,124,100663098⟩),unpack 29 0x1480a085042841400a0860003e1410a005042841410a085002801410a105002821410a087003061800c00500280140)
private def box293 : Box := ((71,⟨[37, 8191, 16777183, 35422207, 48687103, 67108351],[1, 1],1361129486251438446207841021003769706003,131,67108352⟩),unpack 53 0x1840c386142801400a106002821410c005082801420a005002801400c205082801410a005042821400a085002821400a005002801400c106082821820a106003001400a086002801810c105042801400c10604280180)
private def box294 : Box := ((72,⟨[37, 8191, 23773, 16777183, 35422207, 67108351],[1, 1],664614020609430102705001868612363673,120,67108352⟩),unpack 39 0x5083061460a207082861420a005042801430a085002841410c006002801400c085003041400a085002801400c005003821810a007042801400c00500282140)
private def box295 : Box := ((70,⟨[37, 16777183, 36175871, 48687103, 67108351, 98554111],[1],5575186322395100592542424957257855907208113,143,98554112⟩),unpack 25 0x1850a306003021400c087042801430e005043821400c005003001410c007082821400a08500280140)
private def box296 : Box := ((71,⟨[37, 47, 8191, 16777183, 36175871, 48687103, 67108351],[1],21778071792831641907004824311897629451391,135,67108352⟩),unpack 39 0x5242821410a0850003e1810a105043801400a205143061410a006002841400a006003001400a006042801400a006042841410a005002821800a00500382140)
private def box297 : Box := ((73,⟨[23, 47, 23773, 131071, 16777183, 29094431],[1],1267650654663700824760041965409,101,29094432⟩),unpack 54 0x30e1c20e1050c2881800a086002801400a005002801400a107003001850e285042801420a005042801440c105043001410a005002801400c085002801410a085043001410c005002801800c185042801400a00504280140)
private def box298 : Box := ((73,⟨[23, 37, 47, 8191, 131071, 16777183, 48687103],[1, 1],81129643020622983461379257458629,107,48687104⟩),unpack 53 0x1860c305082841430a085042821410a0050c2801800a005002801c00a106002801410a005082841420a006002801800c205042801410a005002801800a105082801400a006042801400c086042801840a00500280140)
private def box299 : Box := ((73,⟨[37, 23773, 131071, 16777183, 17708941],[1, 1],79228164165712314670964697669,97,17708942⟩),unpack 48 0xc285103041410a005002861800a085002801410a185003001400a0850028e1420a006042801420a005002861810a005002801820c086002801810a006002801840a005002801400a08500302140)
private def box300 : Box := ((73,⟨[23, 47, 8191, 131071, 16777183, 21110423],[1],316912659546337694730812474499,99,21110424⟩),unpack 46 0x3141430a185043801410c085002821800a085003001820a0060003e1430a086002801800c007142861820e005042801400a005042861400a085002801400a005002841400c00500280140)
private def box301 : Box := ((73,⟨[37, 8191, 23773, 131071, 16777183, 35422207],[1, 1],1298074278345754807649010775438233,111,35422208⟩),unpack 44 0xa2071003e14601f85082841420a085042801800a005002841420a086042841400a005003001420c085002801810c085003001440a005043001400c005000be1810c10500280140)
private def box302 : Box := ((73,⟨[37, 47, 8191, 23773, 131071, 16777183, 36175871],[1],20769188465747335732069622061508701,115,36175872⟩),unpack 34 0x28e18700f85003081410a085042801800c105002821400a005002801400a006003081c10c005002841400c005002821400a00604280140)
private def box303 : Box := ((73,⟨[47, 23773, 131071, 16777183, 27882163],[1, 1],158456331596167948754869180977,98,27882164⟩),unpack 28 0xc207083021420e085082821400c005043001420a085042801800a105002801420a085082821410a006002801c0)
private def box304 : Box := ((73,⟨[37, 47, 8191, 131071, 16777183, 26245391],[1],633825324966991672068108120177,100,26245392⟩),unpack 24 0xc3850030a1400c205003881400a005003001400a006003801400a0050c2801400c00500280140)
private def box305 : Box := ((74,⟨[23, 37, 47, 8191, 23773, 131071, 16777183],[1, 1],39614084319809913229533683439,96,16777184⟩),unpack 53 0x15100f850c2841410e085002801410a205102801410e006002821400c0050028014001f817c0fe09f05f837c1fe1c20a105002801400a305042801420e006003801800c085042801800c006043001800a00504380180)
private def box306 : Box := ((74,⟨[23, 37, 47, 8191, 131071, 524287, 9128831],[1],158456329366202153795589780279,98,9128832⟩),unpack 36 0xc6807c3881400a006142821410a005002801400a005003001400e286003001830a005002801400a006042801400a005082801400a00500300140)
private def box307 : Box := ((74,⟨[37, 47, 8191, 23773, 131071, 524287, 9043967],[1],162259281104205286368818331685053,108,9043968⟩),unpack 35 0x63403e1410c000fc30c1400a005002841400a005002801400a306003001800c285002801400a005002801400a005042801400a00500280140)
private def box308 : Box := ((74,⟨[23, 37, 8191, 131071, 524287, 13407971],[1],4951760465810071685575792437,93,13407972⟩),unpack 35 0x6143141400a0850c2801400a006082801400c105002801420a086002801420a085002801410c006042821400a006002821800a00600282140)
private def box309 : Box := ((74,⟨[47, 8191, 23773, 131071, 524287, 13942783],[1, 1],20282410925982119577703839104043,105,13942784⟩),unpack 33 0x1460a205142821400c085042801810a085002801400a086003061420a006002801410a0060428001f0a085042801420c00500280140)
private def box310 : Box := ((74,⟨[37, 47, 8191, 23773, 524287, 12058531],[1, 1],4951760424480994780170568197,93,12058532⟩),unpack 32 0xe305042821810a086003041c00a105042821410a085002801840a0060c2841810c005002841410a007003001400a00500280140)
private def box311 : Box := ((74,⟨[37, 47, 8191, 131071, 524287, 8748463],[1, 1],19807041076439455243755507987,95,8748464⟩),unpack 31 0x62003e1400a285042801420e005003081420a085002801830a005042801400c005002821400c006002801410a00604280140)
private def box312 : Box := ((74,⟨[37, 8191, 23773, 131071, 524287, 13283327],[1],5070602713440881084372896491219,103,13283328⟩),unpack 31 0x51430c1400a105002801410a085002841410a005003001410a005042801810a085002861430a005043001410a00500280140)
private def box313 : Box := ((74,⟨[23, 47, 8191, 131071, 524287, 10555211],[1],4951760365995294385704881127,93,10555212⟩),unpack 16 0xa305002821400c185043041410a005002801410c00500280140)
private def box314 : Box := ((72,⟨[37, 47, 8191, 23773, 565247, 201325001],[],9903520333510322503499761783,94,201325002⟩),unpack 13 0x1c30a185002821800a085042821400a08500282180)
private def box315 : Box := ((72,⟨[37, 565247, 4194271, 48687103, 98554111],[1],324518555613676755356207220581967,109,98554112⟩),unpack 44 0xc205143001400a185202841400a005003001400a005002801400a005003041400a005002821400c285083021420a085082801c00c085082801410a006003001400a00504380140)
private def box316 : Box := ((73,⟨[37, 47, 8191, 23773, 565247, 33554167],[1],4951760191351014435206024283,93,33554168⟩),unpack 46 0x2a21440a085002801400a0050c2801400a0007c3061410a005042801810a086003041810a085003821410a085042821410a085002801400a005002801400a005002841400a00500280140)
private def box317 : Box := ((74,⟨[23, 37, 8191, 131071, 770047, 2282207],[1],1237940419920586446826260249,91,2282208⟩),unpack 34 0x30a1860a1060c3021400a006002801c00a285003041400a005002801400a005002801420e005042801410a005002881410a00600280140)
private def box318 : Box := ((74,⟨[23, 37, 47, 8191, 131071, 786431, 3042943],[1],79228197697306875140408946231,97,3042944⟩),unpack 25 0x1850a005282821400a006143001800a005003021400a006042801410a005002801400a00500280140)
private def box319 : Box := ((72,⟨[23, 37, 47, 131071, 2096893, 9128827],[1],77371257551438638033807047,87,9128828⟩),unpack 54 0x38a1420a205002821410a005003001400a205082801410a085002861450a105042801410a085002881810c005082841410a006002801420a005002801400a086003021410a005002801430a005002801400c00600302140)
private def box320 : Box := ((71,⟨[23, 37, 47, 2096893, 3042943, 33554167],[1, 1],19807040959913463105987855513,95,33554168⟩),unpack 54 0x30c1430c206042801410a006082821400a085002801810a006003081850a005083021400c0060c2821800a186003021410a006002801800c085003841400c087042801810a0050030a1400a005002801400a08500280140)
private def box321 : Box := ((72,⟨[23, 37, 47, 2096893, 3042943, 4194271],[1, 1],2475880193776743163226635569,92,4194272⟩),unpack 50 0x30601f0a0851428a1410a006003001420a005002801450c285043001410a0050c2801400a005002801430a085002841400a005002841410a005003021410a005002861400a005042801410a00500282140)
private def box322 : Box := ((73,⟨[23, 37, 47, 23773, 2096893, 4194271],[1, 1],19342820370494785876497459,85,4194272⟩),unpack 53 0x18a0c206082801850a085042801800a005002801440a085003801410a005002841410a185042801400a006002821800c185002801400e105043001810a006003061400a005003021400c085003061400a00500280140)
private def box323 : Box := ((74,⟨[23, 37, 47, 23773, 131071, 2096893],[1, 1],604463280694338081544659,80,2096894⟩),unpack 48 0xe4861828001f0a086003021800a0050028c1410a000fc2841400a005042801800e0050c3061400c085002841420a005042801410a0050028005f0a205042801410a006002801810a00600280180)
private def box324 : Box := ((74,⟨[23, 37, 23773, 131071, 1048447, 1155071],[1],2475880634974342831454001291,92,1155072⟩),unpack 29 0x18b0c505002801400a005002801800a005002801410a005002841400a005043001400c085002801420a00500300140)
private def box325 : Box := ((75,⟨[23, 37, 47, 23773, 131071, 1048447],[1, 1],302231784480246096763761,79,1048448⟩),unpack 51 0x62030c1410a106002801420a006042801400a0050028001f01f85102821410a005102801800a006002801400e106042821410a085043821400a105042801800a085042801430a105042801400a08500300180)
private def box326 : Box := ((75,⟨[23, 37, 47, 8191, 23773, 131071, 524287],[1, 1],1237940208781186923774541071,91,524288⟩),unpack 47 0x54c03e03f02f81fc13e0bf06f83fc23e1420a106042861800e005002801410a006003061420a085042801400c006082801400a085002801820c085042821400a005043001420c00500300140)
private def box327 : Box := ((75,⟨[23, 37, 8191, 23773, 131071, 770047],[1, 1],38685655073495219671660833,86,770048⟩),unpack 46 0x30a01f0c186103061c00a185042801400a005002821800a005043001840a005002801400a007183101400c086002801400a005002801400a085003001400e005003081400a00500280140)
private def box328 : Box := ((75,⟨[23, 37, 47, 8191, 23773, 131071, 786431],[1],618970497921938183762542341,90,786432⟩),unpack 38 0x3121810c286003001400a0060428001f0a0062830a1400a005002821400a005003041400a006002801400a005002801400a185002801400a00500280140)
private def box329 : Box := ((75,⟨[37, 47, 8191, 23773, 131071, 565247],[1],19342818435652681022803779,85,565248⟩),unpack 34 0x28c1470c0007c3101410a0860007e1c10a105002801420a005002801400a005002801400a006002861400a085042801400a00500280140)
private def box330 : Box := ((75,⟨[8191, 23773, 131071, 959927],[1],18889484868606923721201,75,959928⟩),unpack 18 0x28a1810a085082841420a005002801c00a005042821400a08504280180)
private def box331 : Box := ((75,⟨[23, 37, 8191, 23773, 577531],[1],73787051276113416393,67,577532⟩),unpack 41 0x1450c286002801810c005042821800a085002801cb0a185002881400a085003801400a005082801400a086002821400a006042801410a085002801400a00500280140)
private def box332 : Box := ((73,⟨[23, 37, 23773, 196583, 770047, 1048573],[1],2475881136134626136720766009,92,1048574⟩),unpack 39 0x62838a1420a005002801410a005002801850a006082841410a187002821400a085002821c00a005002801400a105002801400c085002821400a00500280140)
private def box333 : Box := ((74,⟨[23, 37, 23773, 196583, 524287, 770047],[1],1237941748662815782346980371,91,770048⟩),unpack 26 0x30e1820c006082801810c105082801400a0850003e1410c005002861420a005002801400a10500280140)
private def box334 : Box := ((75,⟨[23, 23773, 196583, 445183],[1],36893574497837474601,66,445184⟩),unpack 43 0x51028e1430a005102821400a005002801400c3050c2841c00a006082801400a005003001410c085042801430a007002821400a005043801410a005002801400a08500280140)
private def box335 : Box := ((74,⟨[23, 23773, 262111, 445183, 524287],[1, 1],77371384366180136643072237,87,524288⟩),unpack 38 0x28a1470c185003061400a005002801410c005082801400a005002801400c1860c3001400a085002841420a005002801420a005002841400c00504280140)
private def box336 : Box := ((73,⟨[23, 37, 23773, 524221, 524287, 770047],[1, 1],9903527692004445230325863331,94,770048⟩),unpack 47 0x61428a1c10a005043001410e005082821c20a005002841400a005003061c30a185002801400a005003061400c005042801800a386042801400a085002801400a005003081400c00500280140)
private def box337 : Box := ((73,⟨[23, 37, 47, 23773, 524221, 1048573],[1, 1],1208927137228200792321849,81,1048574⟩),unpack 44 0xc305142801420a085002821400a0050028014a0c405043001400c185002801400a005002801400a006002801810a005042801400a005002801400a185002801400e08600280180)
private def box338 : Box := ((73,⟨[23, 37, 47, 23773, 524221, 524287, 786431],[1],158456447359050876005286583887,98,786432⟩),unpack 18 0x3121400c285003001400a005002801400a185002801400a00600280140)
private def box339 : Box := ((74,⟨[23, 37, 47, 23773, 524221, 524287],[1, 1],604464145077130260653331,80,524288⟩),unpack 54 0x3121840e085043001410a085002821410a005043001850a085002821400a0050028001f01f86142821400a005003821800a0017c3041420a105002821410e005082801410a085042801400a205002841400c00500300180)
private def box340 : Box := ((74,⟨[23, 37, 23773, 262111, 524287, 770047],[1, 1],4951773291949344157837901121,93,770048⟩),unpack 51 0x60c28c14b0c2850c2801400a005003061400a005002801400a105002801400c085002841400a006042801400a005002801400a005002841400a005002801830c1850c2801400a005002801410a00600282140)
private def box341 : Box := ((74,⟨[37, 47, 23773, 262111, 524287, 565247],[1],2475885481032299760955938723,92,565248⟩),unpack 21 0x1450a285042821400a005082801400a005002801830c005082801410a00500280140)
private def box342 : Box := ((75,⟨[23, 37, 23773, 262111, 288767],[1],1180594448860909872021,71,288768⟩),unpack 42 0x3081860a005082801400a005002801400a505002881400c0860c2801400a006083061400a085002801400a085003041800a085002801410a005002801400a00500280140)
private def box343 : Box := ((75,⟨[23, 37, 47, 23773, 262111, 524287],[1, 1],302232649074172323791121,79,524288⟩),unpack 38 0x30e1430c185003021400a007082841420a105002801400a0060038001f01f86103801840a005002801800a005002841810a005002841410a00700282140)
private def box344 : Box := ((75,⟨[23, 37, 47, 23773, 524221],[1, 1],1152926059728984813,61,524222⟩),unpack 27 0x71803e1810a105002801440c185042821410a005003001400a005003821830a005003801430a00500280140)
private def box345 : Box := ((76,⟨[37, 47, 8191, 23773, 141311],[1],36893583964610562237,66,141312⟩),unpack 52 0xa385083001400c205042841410a085082801400e005083001400c005003081c10a0051828a1400c005003041400a005002801410a005002801400a005002821810a0060c2821410c005042821800c08500280140)
private def box346 : Box := ((76,⟨[23, 37, 47, 23773, 196583],[1],144115849104164733,58,196584⟩),unpack 44 0xe4050003e1890a205042821400a106002801810a0050028003f0a085083001810a005043021810a005142801810a085002801410c006002801400a006042801400e08500280140)
private def box347 : Box := ((76,⟨[23, 37, 47, 8191, 23773, 131071],[1, 1],2361188068331251630833,72,131072⟩),unpack 41 0x1c900f86102821400c0850028014001f817c0fe09f05f850c2861410a005082801400a105002801400a085002881800a105083041400a005003001420e08500280180)
private def box348 : Box := ((76,⟨[23, 37, 47, 23773, 262111],[1, 1],576464129520991983,60,262112⟩),unpack 32 0xa4007c2881420c285082801400c085002801400a0050428003f0a105002801410a0017c0fe1410a006083021400a005043001c0)
private def box349 : Box := ((76,⟨[23, 37, 47, 8191, 23773, 524287],[1, 1],9444806317043334710001,74,524288⟩),unpack 31 0x7143021810c086042801830c107002841810a005002801420c085002801c10c085083021400a006082801420e08500280140)
private def box350 : Box := ((76,⟨[23, 8191, 23773, 445183],[1, 1],4611720271515646131,63,445184⟩),unpack 26 0x3041430a185042821410a006083041400c085002801400a105082841400a085002801400a08600282140)
private def box351 : Box := ((76,⟨[37, 8191, 23773, 207551],[1],1152927102758091411,61,207552⟩),unpack 24 0xa186042801830c085043001830c205003061410a005042801400a006002801c10a00504280140)
private def box352 : Box := ((73,⟨[37, 25943, 131071, 380383, 524287, 1048447],[1],20282411074989076644094954532697,105,1048448⟩),unpack 43 0x50c3141410a006082821830a085042801800a086042821410a005042801850a005002841400a085002801400a085042821400a005002801400a006002841820c00500280140)
private def box353 : Box := ((73,⟨[37, 11887, 131071, 415087, 524287, 1048447],[1],10141207766483110806905508251697,104,1048448⟩),unpack 29 0x1450c105002801820c385002881820c005042801400a005003041400a005002801400a005002821410a08500280140)
private def box354 : Box := ((74,⟨[37, 8191, 11887, 131071, 415087, 524287],[1],79228261242831693561394155441,97,524288⟩),unpack 53 0x1470c285002821410c085042801420a107002801400c206082801400a0050028014000f85142821400c1850030a1420a005003041c20a005082821400a005002821400a085002801400a005002801400c00504300140)
private def box355 : Box := ((75,⟨[37, 8191, 11887, 131071, 415087],[1],151116203992911694475343,78,415088⟩),unpack 31 0x51003e1420a085042821400c085042821800a086102881400c085042801420c005002801400c085042801410a00504282140)
private def box356 : Box := ((75,⟨[37, 8191, 25943, 131071, 380383],[1],302232341556597290114343,79,380384⟩),unpack 30 0x2881420a105002801410a0051003e1820a085042841420a005003821410a005043001420c005002801410c08500282180)
private def box357 : Box := ((76,⟨[37, 11887, 25943, 262111],[1],2305864630889907177,62,262112⟩),unpack 53 0x1440a105082821410a087003021410c085042821400a085002861430a185082841400a085002801400a0050c2821400a105042801c00a005002821810c005042801420a106083021800c086042801400a105002801c0)
private def box358 : Box := ((76,⟨[37, 8191, 11887, 25943, 131071],[1],9444785503251386070327,74,131072⟩),unpack 33 0x1470a105003001810a086002841400a085042821410c0007c07e1820c085082821800e006083841430a005042821400c00500380140)
private def box359 : Box := ((74,⟨[11887, 27823, 94207, 524287, 1048447],[1, 1],39614173181114037076083208599,96,1048448⟩),unpack 27 0x60c2881440c185002801400c185002801400c085002801820a005003021400c006082841400a00600282140)
private def box360 : Box := ((75,⟨[8191, 11887, 27823, 94207, 524287],[1, 1],309486023162358304893044247,89,524288⟩),unpack 42 0x2881840a005142821410a005002801400a006082801400a0051028e1430c005002801870a005002801400a005002801400a005002801400c185002801400a0050003e1c0)
private def box361 : Box := ((75,⟨[8191, 27823, 94207, 380383],[1, 1],18889514150692843303929,75,380384⟩),unpack 36 0xa2060c3821410c0050c2841400c005082841400a005003001420a005002821400a185102801400a005002801400a105082821810a00500282140)
private def box362 : Box := ((73,⟨[23, 27823, 131071, 380383, 3145327],[1],77371262770034554616935749,87,3145328⟩),unpack 26 0x3881810c006082841420a005003021400a085042801420a0850c2801410a005002821810a08500282140)
private def box363 : Box := ((74,⟨[23, 27823, 131071, 196583, 380383],[1],4835705460552019821869421,83,380384⟩),unpack 34 0x28e1460a0050c2841800a005082801400a005083021410a005002801400a0007c2801440a005082821410a005042801400a00500280140)
private def box364 : Box := ((72,⟨[23, 11887, 27823, 524221, 524287, 4194271],[1, 1],20282415658707436742369321641683,105,4194272⟩),unpack 32 0xa3060c2841c20a005002801820c005042821400a005082821810a005002821400c186003041810a086002841400c00500300180)
private def box365 : Box := ((73,⟨[23, 11887, 27823, 131071, 524221, 524287],[1, 1],633825640451568923719780948083,100,524288⟩),unpack 47 0x71c30a1820a085002821400a005003021400c185002841430a086002801400a005042801850a006003021400a005003021400c105082881400a005002801400c0007c2881400c00600280180)
private def box366 : Box := ((74,⟨[23, 11887, 27823, 131071, 262111, 524287],[1, 1],316913424766274495232193109553,99,524288⟩),unpack 49 0x1450a205003001810a0050028e14a0a005042821410a005002841810a105002801400a085003021400a085002801c00a005002801400a006042801400a205082801410a006002821800a08500380180)
private def box367 : Box := ((74,⟨[23, 27823, 131071, 262111, 380383],[1, 1],19342846441005841820452671,85,380384⟩),unpack 45 0x1420a3861c2801410a085042821410a0050c2861410c005002801430a005002801400a085002821400a005002801450a005042801420a085042801410c005002801400a00500280180)
private def box368 : Box := ((71,⟨[23, 27823, 131071, 285287, 1048573, 2096893],[1],40564834221110443785173724702027,106,2096894⟩),unpack 32 0xe385003081400c085082801800a085002801460a0060c2821400a105082801400a006002821410a006002801400a00500280140)
private def box369 : Box := ((73,⟨[23, 27823, 131071, 285287, 524287, 1048447],[1],10141223063022385479636895051827,104,1048448⟩),unpack 37 0x1840c2807c3021410a086043001430c205042821410a005042821410a005002841400a005002801c30a005002801400a186002801410a08500280140)
private def box370 : Box := ((71,⟨[23, 27823, 131071, 380383, 786431, 1048447, 1048573],[1],21267657540398756369215503733194935007,125,1048574⟩),unpack 48 0xa4861c2801410a085002861430a005002801c20a005002801410a005002801400a0051c2821c00a085042821810a086002801410a005082821410a086002821400a005002801400a00500280140)
private def box371 : Box := ((72,⟨[23, 27823, 131071, 380383, 524287, 786431, 1048447],[1],10633838911437775701402657521951807733,124,1048448⟩),unpack 47 0x51803e1c50c405043001410a085042801860a006002861400a105002801400a005003021400a005002821400a006002801400a205002801400a005002881400a005082801400a005002801c0)
private def box372 : Box := ((73,⟨[8191, 27823, 131071, 380383, 524287, 565247],[1],2596153262407717624656393808085331,112,565248⟩),unpack 43 0x5102821410a005102881440a006002821410a005002801430a085082801400a085042821800c005002861410a006082801400a005002821400a105082841400a00500300180)
private def box373 : Box := ((75,⟨[23, 8191, 27823, 131071, 380383],[1, 1],604466257418722794355551,80,380384⟩),unpack 50 0x28614400f860c07e1430a185003021400a005003001410a0050c3061430a185082841400a005003041430a005002801800c005042801c00a105042821400a086002801810a086003001400a08504280180)
private def box374 : Box := ((75,⟨[23, 11887, 27823, 131071, 196583],[1],151116192914987945367069,78,196584⟩),unpack 36 0xa2007c30e1880c006043021410a005002821400c085003001400c005042821410a0850028a1800a005003021400a005002801400a08500280140)
private def box375 : Box := ((75,⟨[23, 11887, 27823, 131071, 262111],[1, 1],604465540374402751226319,80,262112⟩),unpack 33 0x1460a185042821410c085002821420a005082801400a1050028001f0c180fc3841400a085003081400a0050028214002f8504280140)
private def box376 : Box := ((76,⟨[23, 8191, 11887, 27823, 131071],[1, 1],18889620203679864390639,75,131072⟩),unpack 53 0x1470a185042821410a0050028001f01f850c2881420a005002841430a005042821400a086042821410a085042821410a005082821400c0017c3021400c005000fe1820a105043001410a086002821810a08604280180)
private def box377 : Box := ((76,⟨[8191, 11887, 27823, 141311],[1],295150478858975019171,69,141312⟩),unpack 36 0xa285082801400a205002861410a0050c2821400a005002801420a185042801400a005002841400a005042821400a085082821800a08600282140)
private def box378 : Box := ((76,⟨[8191, 11887, 27823, 94207],[1, 1],590298869059042671081,70,94208⟩),unpack 35 0x51c2861800a005003041430c005002801410a006082821800a205102801400a005002821400a185002801400a0007c07e1810c00504282140)
private def box379 : Box := ((68,⟨[47, 262111, 380383, 16777183, 33554167, 41826871],[1],85070593550980364914993453792382236611,127,41826872⟩),unpack 30 0x28a1440a305042801440a005002801400a085002881400a005002801400a006002821400a005042821c00a08600280140)
private def box380 : Box := ((69,⟨[37, 47, 141307, 262111, 380383, 16777183, 33554167],[1],10633824448106819889218829184628364819,124,33554168⟩),unpack 47 0x51803e1c40c3850c2821400e006042821400a105042801400c185042801410a005042821400a086002801400a006003001800c1850c2801400a005002801440a085002821400c00500280140)
private def box381 : Box := ((70,⟨[37, 47, 141307, 262111, 380383, 4194271, 16777183],[1],1329228095627748397496315372783368347,121,16777184⟩),unpack 39 0x6183081810a005042841400a005042841410a105002801400a0007c3061820a105002801400a106042801400a085003041420a005002801810a08500282140)
private def box382 : Box := ((71,⟨[37, 47, 131071, 141307, 262111, 524287, 3043063],[1],10384594179416397744602951948250963,114,3043064⟩),unpack 39 0x6103081840a085042801820a005002801400a187002801400a005003081850c005103001810a005002801400a005002801400a005142801400a00500280140)
private def box383 : Box := ((71,⟨[37, 47, 131071, 141307, 262111, 380383, 3145721],[],2596148572695498405080389821444863,112,3145722⟩),unpack 27 0x6103801430a005082821410a005042821410c005042821800c086043041410a005042821400a10700282140)
private def box384 : Box := ((72,⟨[37, 47, 131071, 141307, 380383, 524221],[1],4951762003645530176549621199,93,524222⟩),unpack 53 0x1420e205142881410a106002821800a086003001400c206002821400a005002801400a0061028a1430c005042801400a005002801400a005002801840a005002801400a006082821810a085042821400a10504280140)
private def box385 : Box := ((72,⟨[37, 47, 131071, 141307, 262111, 380383, 524287],[1],1298074698995370001634966042744283,111,524288⟩),unpack 31 0x61003e03f0e2050c2841400c005003021410a087000be1820a186042821400a085042801800c0050c2841800c00600280140)
private def box386 : Box := ((72,⟨[37, 47, 11887, 131071, 141307, 524221, 524287],[1],81129727208919035800940218525857,107,524288⟩),unpack 54 0x28c1830e2060c2801400a0061828c1840c005142801400a005002801400a007002801400a005002861410c105002821400a085002801400a005002801840a005002801400a005002801410c005002821800a08504280180)
private def box387 : Box := ((73,⟨[37, 47, 11887, 131071, 141307, 262111, 524287],[1],40564940985685383440991951138987,106,524288⟩),unpack 43 0x51028c1420a085003001850a086083001810c005102881400a006082801420c085002801400a005002801430a005002801400a005002801410c005002821410c00604300140)
private def box388 : Box := ((73,⟨[37, 47, 131071, 141307, 262111, 380383],[1],2475885724794568626792131109,92,380384⟩),unpack 29 0x1460c185042801420a185082821410a006002801410a0050028214000f80fc2841420a105002801400a08500280140)
private def box389 : Box := ((70,⟨[131071, 141307, 380383, 445183, 1048447, 1048573],[1],2658456083489433896912823965175417933,122,1048574⟩),unpack 31 0x50c2841440a005042821410a005082801400a005002821840c085082801c00a105043021410a006042821400a00504280140)
private def box390 : Box := ((70,⟨[37, 131071, 141307, 380383, 770047, 1048447, 1048573],[1],170141350576601442212737427459546067489,128,1048574⟩),unpack 50 0x3081440a2050c2821410a006082821400a085042821410a005043021400c005002801440c1050c2821400a086002801410a006042821400a005002801400a2060c2801400a005002801400a10500280140)
private def box391 : Box := ((73,⟨[8191, 131071, 141307, 380383, 445183],[1],19807116873827150559889194513,95,445184⟩),unpack 48 0xa105102821410a085042821400a2807c3881840a085042821410a006002801410a005003061400a005002801830c0050c2801400a005002801410a005082841420a005002801410a00600282140)
private def box392 : Box := ((74,⟨[37, 47, 8191, 131071, 141307, 380383],[1],77371724085567990744586629,87,380384⟩),unpack 53 0x14400f86102861420a106002821420c105042821410a005043001410a005042821410a0850028803f0c106082801410a005002841400a005002821800a085042821410a006082841410e007002801410a00504280140)
private def box393 : Box := ((74,⟨[37, 47, 11887, 131071, 141307, 262111],[1],77371632303843855447478101,87,262112⟩),unpack 35 0x5202821800a0007c2861430a085002821400a005102821410c005002841400a0050028014401f86083021410a0050028014002f8504280140)
private def box394 : Box := ((74,⟨[37, 47, 11887, 131071, 141307, 196583],[],19342883477084818563422351,85,196584⟩),unpack 33 0x1430a085043801400a107082821c10a085042821810a086002821400a105082821410a085043041820a005042801810a08500380180)
private def box395 : Box := ((74,⟨[37, 47, 8191, 131071, 141307, 285287],[],19342914070992863662458527,85,285288⟩),unpack 23 0x5083021420c005002841810a106002841410c105082821410a005002841c10a00500280180)
private def box396 : Box := ((75,⟨[37, 8191, 11887, 35327, 131071, 144383],[],618975513243346112616675083,90,144384⟩),unpack 45 0x1430c1850c2821400c086002821c00a105042841410a105002801810c085002821410a085042801410a106043001410c085042801810a087042841810a006042821810c08500282180)
private def box397 : Box := ((75,⟨[37, 47, 8191, 11887, 131071, 141307],[1],2417872734073674969651381,82,141308⟩),unpack 34 0x3101420a086002841420a0070030001f01f817c2841c10a085043001410e001fc3021420e005042821c00a185083001410a00500282180)
private def box398 : Box := ((75,⟨[37, 8191, 11887, 141307, 144383],[],18889644022383808609993,75,144384⟩),unpack 34 0x2861430a185002821800a085042841400a005083021420a105042801410a005002801410a085042801810a085042821410a08504280180)
private def box399 : Box := ((76,⟨[37, 47, 8191, 11887, 35327, 131071],[1],604472461212966913549041,80,131072⟩),unpack 40 0xc3807c07e1800c286042821410a005043021410c0050c2841410e086002821400c086083021400a005082821400a005042821410a005043021800a00500302180)
private def box400 : Box := ((77,⟨[37, 47, 8191, 11887, 35327],[1],4611794075065933071,63,35328⟩),unpack 54 0x30c1430a185002821410a005043021400a185002821410a005042821800c086042821410a0007c28c03f0c005143001410e007083021410a085002821420a085002801410c006002801400e005043801400a18500280180)
private def box401 : Box := ((77,⟨[23, 37, 47, 8191, 23773],[1, 1],18014572776062223,55,23774⟩),unpack 52 0xc5807c07e1850c205003041400a005002801410c0850428218002f85043021420a005003041800c085000fe09f05f850c3061410a085042821400a086003041420a006002801400a0037c1fe1400a10504280140)
private def box402 : Box := ((77,⟨[23, 8191, 11887, 27823],[1, 1],144117464608341009,58,27824⟩),unpack 36 0xa3807c07e05f0a185002821420a005002821400c185082841420a005002801410a005083021420a085002801410c005042821800a08504280180)
private def box403 : Box := ((77,⟨[47, 8191, 11887, 40847],[1],144119116137506163,58,40848⟩),unpack 32 0xa205142841820a106042821410e005043801410c006002801440a005003021410a105042801400a005002801400a00508280140)
private def box404 : Box := ((77,⟨[37, 8191, 11887, 25943],[1],72058544630401737,57,25944⟩),unpack 31 0x51c03e1820a185002801410a005042821410a005083021410a0850028214001f85042821400a085042841800c00504282140)
private def box405 : Box := ((75,⟨[23, 743, 14207, 16381, 524287, 770047],[1],1237941553916445098211905097,91,770048⟩),unpack 35 0x51c2801440a006142801830a005002801400a005002801c00c285002801410a085043021410a085042841400a005002801400a00604280140)
private def box406 : Box := ((75,⟨[23, 47, 743, 16381, 524287, 909247],[1],4835710156376607173390937,83,909248⟩),unpack 23 0x51c30c1420a005002821800a005002801400a185002801400a0050c2801400a00500280140)
private def box407 : Box := ((76,⟨[23, 47, 743, 14207, 16381, 524287],[1],75558054292884615635097,77,524288⟩),unpack 43 0x62c3841800a0850030214000f85102821410a085002821400a086042801400c1050030214001f86183821810a005003041400a005082801410a005002821400c00500300180)
private def box408 : Box := ((72,⟨[34591, 56827, 131071, 190207, 262111, 524287],[1],5192298720702510658749200463406863,113,524288⟩),unpack 52 0xa2860030a1410a085043001850a185042801800a006002801430c105002801400a007002861410a085042801430c105003021400a005042801400a005002881400a185083001410a005002801410a005002801c0)
private def box409 : Box := ((74,⟨[8191, 34591, 56827, 131071, 190207],[1],309486891855270059057897169,89,190208⟩),unpack 50 0x28a1400c285082881410a085002841410a085002841410a085003001400a0050c2801410a0050003e1400a005003881410a085042821c00a205102801400a005002801400a005082801400a00500282140)
private def box410 : Box := ((77,⟨[743, 8191, 14207, 34591],[1],2305927324170099051,62,34592⟩),unpack 37 0x1440a205082801410c0051003e1400a105082861400c085002801400e085002821400a105002841410a105003001410a005002821800a10500280140)
private def box411 : Box := ((77,⟨[23, 743, 8191, 14207, 18047],[],9223464867006339647,64,18048⟩),unpack 34 0x28a1430a106042801800a086002801420a005042801430a005082801410a005082821800a085042821c00c105082801400a08600282180)
private def box412 : Box := ((77,⟨[743, 8191, 14207, 25943],[],576476275822659841,60,25944⟩),unpack 33 0x1420a205042821410a106043021410a005002861400a105003001410a085003041420a006002821400a085003021410a08604282180)
private def box413 : Box := ((77,⟨[47, 743, 8191, 14207, 35327],[],36894859407601044503,66,35328⟩),unpack 31 0x5083041430a105042801420c085042801810c085002841420a005042801c00c005082841420a086003021410a00500300180)
private def box414 : Box := ((77,⟨[23, 47, 743, 14207, 16381],[1],144115826432630631,58,16382⟩),unpack 23 0x5282801430a005002801410e0850828014000f85083001400c0050c2801400a00500280180)
private def box415 : Box := ((71,⟨[23, 37, 16381, 131071, 288751, 1048573, 6086623],[1],2596148507557941805830155794278159,112,6086624⟩),unpack 46 0x29214b0a306002801400a005002801400c085002821400a085042821800a005083041400a105002801400a005002801400a005003001410a0061c2801400a005003801800a00500280140)
private def box416 : Box := ((72,⟨[23, 37, 16381, 131071, 190207, 288751, 1048573],[1],81129654190357023436729438173231,107,1048574⟩),unpack 37 0x1890a0007c2861420a105042801c00c006042841400a086002821810a085002841810a085042801800a007042821400a105042821400c00504300180)
private def box417 : Box := ((75,⟨[23, 37, 16381, 18047, 131071, 190207],[1],4835734800884352846103659,83,190208⟩),unpack 41 0x1440c205042821c00c2807c2841430c085082801400c106082801400a106042821400c005042821400a005002841400a085002801400a005042801430a00500300140)
private def box418 : Box := ((76,⟨[37, 743, 16381, 18047, 94207],[1],590300999457934749189,70,94208⟩),unpack 51 0x51c3061800a005082801400c285083001420a005002801c40c086043001440a085042801820a005002801400a005002801400e285042801410a007102801400a005042801400a005002801430a00500280140)
private def box419 : Box := ((76,⟨[23, 37, 743, 16381, 18047, 131071],[1],18889688376647937061491,75,131072⟩),unpack 35 0x51c2881820a085002801410a0050c2821410a085083001800a105002801400a0060428001f0c206003001830a005002801400a00500302140)
private def box420 : Box := ((77,⟨[23, 743, 16381, 27823],[1, 1],18015098814796491,55,27824⟩),unpack 48 0xc285102861800a185043001400a085002801820a006082801420a005003041410a005082801800a0050c3041830a085002861400a005002801400a105002801400c085042821800c00508280180)
private def box421 : Box := ((78,⟨[23, 37, 47, 8191, 11887],[1, 1],9007665275272437,54,11888⟩),unpack 55 0x52803e03f02f87082881820a005042821400a185082821420a005002821400a105043021810a085002821400c0050028014003f827c3041810a105002841400e005042801420c105082801420a006003001400c08504280140)
private def box422 : Box := ((78,⟨[23, 37, 47, 743, 16381],[1, 1],1125984144015063,51,16382⟩),unpack 52 0xc406243021410a0007c3021410c0860430003f0a106042801400a085042821400c105082801410a005002841400a005003041410a0060428005f0c086002881800c006043021400c005082801400c10500300180)
private def box423 : Box := ((78,⟨[37, 47, 743, 8191, 8831],[1],72059224594553607,57,8832⟩),unpack 51 0x52c03e1430a105082801400a085043001420a006042821800c0850430003f02f85082841820c105082821400a105002821400a086003821410e0860030018003f85002801460a005002801400a00600280140)
private def box424 : Box := ((78,⟨[23, 743, 8191, 10433],[1],1125944959724157,51,10434⟩),unpack 43 0x5203861420a085002821410a085002841400a086003021420a0050003e1420a086042841410a085042801800a005083021420a006042821410a005003001820a00500280140)
private def box425 : Box := ((78,⟨[23, 47, 743, 8191, 14207],[1],72062312087764941,57,14208⟩),unpack 40 0xa6007c07e05f03f827c30c1810a086002861820c005082801810a005002801400a205042801400a006002801400a005082841400a005002801820a00500280140)
private def box426 : Box := ((77,⟨[37, 47, 8831, 23773],[1],281480189790147,49,23774⟩),unpack 46 0x30c1800e085042821400a3850c2841810e105042801410a005042821410c005042841400c005003021410a006003001810a106042801400a185082821400a005042801400a00500280140)
private def box427 : Box := ((79,⟨[37, 743, 8647],[1, 1],549834047901,40,8648⟩),unpack 54 0x2861420c186002841400a005002821410a105082801400a005083081400a205042801830a105042821410a005002841410c085003001410a085002821410a085002841400a085002821410a085002841400a08500300140)
private def box428 : Box := ((79,⟨[23, 37, 47, 11887],[1, 1],1099702756107,41,11888⟩),unpack 50 0x3081850a106042821410a006042821800a305083021410a005002841410a1050c2801c10a005002801400c085042821800a105042821400a085002821400a005002801400a085082801400c10500300140)
private def box429 : Box := ((79,⟨[23, 37, 47, 743, 6143],[1],140750882052063,48,6144⟩),unpack 49 0x14b00f850c3041430a105002801400a005042841400a005042841430c085042861400a085003001c00a085042801800c085002821410a000fc2801830a085003021410c005002821400a00500280140)
private def box430 : Box := ((79,⟨[23, 47, 743, 7103],[1],4398561822579,43,7104⟩),unpack 48 0xa405082821400a005042861410a0050038001f0a0850c3061400a005083021400a005042841410a105002821800a086003001410a085042801440a106043001400c0060c2801800a00500280140)
private def box431 : Box := ((79,⟨[23, 37, 47, 4457],[1],137443570959,38,4458⟩),unpack 43 0x51c2841440c087003041410a005002821400a005002841410a105002801410a085042801410a105002801810a085042841400a005083061410c005003001400a10500280140)
private def box432 : Box := ((79,⟨[23, 37, 47, 743, 8191],[1, 1],563026440609693,50,8192⟩),unpack 42 0x39814500f80fc2841410a085003021410c085042801410a0060430005f0a185043001820c005082801410a005000fe09f05f837c2861400a005002801410a08500280180)
private def box433 : Box := ((79,⟨[37, 47, 743, 8831],[1],8797365961977,44,8832⟩),unpack 35 0x6142821410a005182861400c085002821410a0850003e1820a086043021410a085043001c20a005002841410a006042801400a00600280180)
private def box434 : Box := ((80,⟨[23, 37, 47, 743],[1, 1],68737204323,37,744⟩),unpack 32 0xc5007c07e05f03f827c17e1420a105043001410c005002821430a205042801420a085043001400a085002801400a0037c282140)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts :
  ((((((((rowGood true box0 [] ∧ (rowGood true box1 [] ∧ rowGood true box2 [])) ∧ (rowGood true box3 [] ∧ (rowGood true box4 [] ∧ rowGood true box5 []))) ∧ ((rowGood true box6 [box5] ∧ (rowGood true box7 [box6] ∧ rowGood true box8 [])) ∧ ((rowGood true box9 [] ∧ rowGood true box10 []) ∧ (rowGood true box11 [] ∧ rowGood true box12 [box11,box9,box10])))) ∧ (((rowGood true box13 [] ∧ (rowGood true box14 [] ∧ rowGood true box15 [])) ∧ ((rowGood true box16 [] ∧ rowGood true box17 []) ∧ (rowGood true box18 [box17,box16] ∧ rowGood true box19 []))) ∧ ((rowGood true box20 [box19] ∧ (rowGood true box21 [] ∧ rowGood true box22 [box20,box21])) ∧ ((rowGood true box23 [] ∧ rowGood true box24 []) ∧ (rowGood true box25 [box23,box24,box22] ∧ rowGood true box26 [box18]))))) ∧ ((((rowGood true box27 [box15] ∧ (rowGood true box28 [box27,box26,box25] ∧ rowGood true box29 [])) ∧ (rowGood true box30 [box14] ∧ (rowGood true box31 [box30,box28,box29] ∧ rowGood true box32 [box13]))) ∧ ((rowGood true box33 [box32,box31] ∧ (rowGood true box34 [] ∧ rowGood true box35 [])) ∧ ((rowGood true box36 [] ∧ rowGood true box37 [box36]) ∧ (rowGood true box38 [] ∧ rowGood true box39 [box37])))) ∧ (((rowGood true box40 [box39,box38] ∧ (rowGood true box41 [] ∧ rowGood true box42 [])) ∧ ((rowGood true box43 [] ∧ rowGood true box44 [box42,box41]) ∧ (rowGood true box45 [box34,box35,box40] ∧ rowGood true box46 [box33]))) ∧ ((rowGood true box47 [box43,box45,box44] ∧ (rowGood true box48 [] ∧ rowGood true box49 [box48])) ∧ ((rowGood true box50 [] ∧ rowGood true box51 []) ∧ (rowGood true box52 [box51] ∧ rowGood true box53 [])))))) ∧ (((((rowGood true box54 [box53] ∧ (rowGood true box55 [box54] ∧ rowGood true box56 [])) ∧ (rowGood true box57 [] ∧ (rowGood true box58 [box57] ∧ rowGood true box59 [box58]))) ∧ ((rowGood true box60 [box56,box59] ∧ (rowGood true box61 [box55] ∧ rowGood true box62 [box49,box50])) ∧ ((rowGood true box63 [box52] ∧ rowGood true box64 [box62,box63,box61,box60]) ∧ (rowGood true box65 [box64] ∧ rowGood true box66 [])))) ∧ (((rowGood true box67 [box12,box46,box47] ∧ (rowGood true box68 [] ∧ rowGood true box69 [box67,box65,box66])) ∧ ((rowGood true box70 [box8] ∧ rowGood true box71 [box70,box69,box68]) ∧ (rowGood true box72 [] ∧ rowGood true box73 [box72]))) ∧ ((rowGood true box74 [] ∧ (rowGood true box75 [box74] ∧ rowGood true box76 [])) ∧ ((rowGood true box77 [box76,box75] ∧ rowGood true box78 [box73]) ∧ (rowGood true box79 [] ∧ rowGood true box80 [box79]))))) ∧ ((((rowGood true box81 [box80] ∧ (rowGood true box82 [] ∧ rowGood true box83 [box81,box82])) ∧ (rowGood true box84 [] ∧ (rowGood true box85 [] ∧ rowGood true box86 [box85]))) ∧ ((rowGood true box87 [] ∧ (rowGood true box88 [] ∧ rowGood true box89 [box87,box88,box86])) ∧ ((rowGood true box90 [] ∧ rowGood true box91 [box89]) ∧ (rowGood true box92 [box90] ∧ rowGood true box93 [])))) ∧ (((rowGood true box94 [box93] ∧ (rowGood true box95 [] ∧ rowGood true box96 [box94,box95])) ∧ ((rowGood true box97 [] ∧ rowGood true box98 []) ∧ (rowGood true box99 [box98] ∧ rowGood true box100 []))) ∧ ((rowGood true box101 [box97,box96,box99,box100] ∧ (rowGood true box102 [] ∧ rowGood true box103 [box84,box91,box92])) ∧ ((rowGood true box104 [] ∧ rowGood true box105 [box104]) ∧ (rowGood true box106 [] ∧ rowGood true box107 []))))))) ∧ ((((((rowGood true box108 [] ∧ (rowGood true box109 [box108,box107] ∧ rowGood true box110 [])) ∧ (rowGood true box111 [box106,box105] ∧ (rowGood true box112 [] ∧ rowGood true box113 [box112]))) ∧ ((rowGood true box114 [box113] ∧ (rowGood true box115 [] ∧ rowGood true box116 [])) ∧ ((rowGood true box117 [] ∧ rowGood true box118 []) ∧ (rowGood true box119 [] ∧ rowGood true box120 [])))) ∧ (((rowGood true box121 [] ∧ (rowGood true box122 [] ∧ rowGood true box123 [])) ∧ ((rowGood true box124 [box120,box121,box119] ∧ rowGood true box125 []) ∧ (rowGood true box126 [box125] ∧ rowGood true box127 [box124,box123,box122]))) ∧ ((rowGood true box128 [box126] ∧ (rowGood true box129 [] ∧ rowGood true box130 [])) ∧ ((rowGood true box131 [box130] ∧ rowGood true box132 []) ∧ (rowGood true box133 [] ∧ rowGood true box134 [box132,box131]))))) ∧ ((((rowGood true box135 [box134,box133] ∧ (rowGood true box136 [] ∧ rowGood true box137 [box136])) ∧ (rowGood true box138 [box127,box128] ∧ (rowGood true box139 [] ∧ rowGood true box140 [box137]))) ∧ ((rowGood true box141 [box129] ∧ (rowGood true box142 [box118] ∧ rowGood true box143 [box114,box116,box117,box115])) ∧ ((rowGood true box144 [box142,box138,box141,box139,box135,box140] ∧ rowGood true box145 []) ∧ (rowGood true box146 [] ∧ rowGood true box147 [])))) ∧ (((rowGood true box148 [box147] ∧ (rowGood true box149 [] ∧ rowGood true box150 [])) ∧ ((rowGood true box151 [] ∧ rowGood true box152 [box150]) ∧ (rowGood true box153 [box149,box148] ∧ rowGood true box154 [box151]))) ∧ ((rowGood true box155 [] ∧ (rowGood true box156 [] ∧ rowGood true box157 [box156])) ∧ ((rowGood true box158 [] ∧ rowGood true box159 []) ∧ (rowGood true box160 [] ∧ rowGood true box161 [box160])))))) ∧ (((((rowGood true box162 [box159] ∧ (rowGood true box163 [] ∧ rowGood true box164 [box162,box161,box163])) ∧ (rowGood true box165 [] ∧ (rowGood true box166 [box146,box143,box145,box144] ∧ rowGood true box167 [box153,box155,box152,box154]))) ∧ ((rowGood true box168 [box164,box165] ∧ (rowGood true box169 [] ∧ rowGood true box170 [])) ∧ ((rowGood true box171 [box170] ∧ rowGood true box172 []) ∧ (rowGood true box173 [box172] ∧ rowGood true box174 [])))) ∧ (((rowGood true box175 [box169,box171] ∧ (rowGood true box176 [] ∧ rowGood true box177 [box173])) ∧ ((rowGood true box178 [] ∧ rowGood true box179 [box178]) ∧ (rowGood true box180 [] ∧ rowGood true box181 [box176,box174,box175,box177]))) ∧ ((rowGood true box182 [box180,box179] ∧ (rowGood true box183 [] ∧ rowGood true box184 [])) ∧ ((rowGood true box185 [box184] ∧ rowGood true box186 []) ∧ (rowGood true box187 [box185,box186] ∧ rowGood true box188 []))))) ∧ ((((rowGood true box189 [box188] ∧ (rowGood true box190 [box187] ∧ rowGood true box191 [box189])) ∧ ((rowGood true box192 [] ∧ rowGood true box193 [box166,box167,box158,box157,box168]) ∧ (rowGood true box194 [box192] ∧ rowGood true box195 [box193,box181,box183,box182,box190,box191,box194]))) ∧ ((rowGood true box196 [box195] ∧ (rowGood true box197 [box102,box103,box101] ∧ rowGood true box198 [box197,box111,box109,box110,box196])) ∧ ((rowGood true box199 [] ∧ rowGood true box200 []) ∧ (rowGood true box201 [] ∧ rowGood true box202 [])))) ∧ (((rowGood true box203 [box201,box202] ∧ (rowGood true box204 [box203] ∧ rowGood true box205 [box204])) ∧ ((rowGood true box206 [box198,box199] ∧ rowGood true box207 [box206,box200,box205]) ∧ (rowGood true box208 [box83] ∧ rowGood true box209 [box78,box77,box208,box207]))) ∧ ((rowGood true box210 [] ∧ (rowGood true box211 [] ∧ rowGood true box212 [])) ∧ ((rowGood true box213 [] ∧ rowGood true box214 []) ∧ (rowGood true box215 [box214] ∧ rowGood true box216 [box215])))))))) ∧ (((((((rowGood true box217 [box213] ∧ (rowGood true box218 [] ∧ rowGood true box219 [box211,box212])) ∧ (rowGood true box220 [box217,box216] ∧ (rowGood true box221 [box219,box220,box218] ∧ rowGood true box222 [box210]))) ∧ ((rowGood true box223 [] ∧ (rowGood true box224 [box222,box223,box221] ∧ rowGood true box225 [])) ∧ ((rowGood true box226 [] ∧ rowGood true box227 []) ∧ (rowGood true box228 [] ∧ rowGood true box229 [])))) ∧ (((rowGood true box230 [] ∧ (rowGood true box231 [box230] ∧ rowGood true box232 [box229,box228])) ∧ ((rowGood true box233 [] ∧ rowGood true box234 [box231]) ∧ (rowGood true box235 [] ∧ rowGood true box236 [box226,box224,box227,box225]))) ∧ ((rowGood true box237 [box232,box233,box235,box234] ∧ (rowGood true box238 [] ∧ rowGood true box239 [box238])) ∧ ((rowGood true box240 [box239] ∧ rowGood true box241 []) ∧ (rowGood true box242 [] ∧ rowGood true box243 [box241]))))) ∧ ((((rowGood true box244 [box242] ∧ (rowGood true box245 [] ∧ rowGood true box246 [])) ∧ (rowGood true box247 [box246] ∧ (rowGood true box248 [] ∧ rowGood true box249 []))) ∧ ((rowGood true box250 [box247,box248] ∧ (rowGood true box251 [] ∧ rowGood true box252 [box249])) ∧ ((rowGood true box253 [] ∧ rowGood true box254 [box243,box244,box245]) ∧ (rowGood true box255 [box253,box250,box251,box252] ∧ rowGood true box256 [])))) ∧ (((rowGood true box257 [] ∧ (rowGood true box258 [box254,box255,box256] ∧ rowGood true box259 [])) ∧ ((rowGood true box260 [] ∧ rowGood true box261 []) ∧ (rowGood true box262 [box260,box261] ∧ rowGood true box263 []))) ∧ ((rowGood true box264 [] ∧ (rowGood true box265 [box262,box263] ∧ rowGood true box266 [])) ∧ ((rowGood true box267 [] ∧ rowGood true box268 [box266,box265,box264]) ∧ (rowGood true box269 [] ∧ rowGood true box270 [])))))) ∧ (((((rowGood true box271 [box267,box268,box269] ∧ (rowGood true box272 [box271,box270] ∧ rowGood true box273 [])) ∧ (rowGood true box274 [box259] ∧ (rowGood true box275 [] ∧ rowGood true box276 []))) ∧ ((rowGood true box277 [] ∧ (rowGood true box278 [box277] ∧ rowGood true box279 [])) ∧ ((rowGood true box280 [] ∧ rowGood true box281 [box280,box279]) ∧ (rowGood true box282 [] ∧ rowGood true box283 [])))) ∧ (((rowGood true box284 [box282,box283] ∧ (rowGood true box285 [box281] ∧ rowGood true box286 [])) ∧ ((rowGood true box287 [] ∧ rowGood true box288 [box286,box287]) ∧ (rowGood true box289 [] ∧ rowGood true box290 []))) ∧ ((rowGood true box291 [] ∧ (rowGood true box292 [box291] ∧ rowGood true box293 [])) ∧ ((rowGood true box294 [] ∧ rowGood true box295 []) ∧ (rowGood true box296 [box295] ∧ rowGood true box297 []))))) ∧ ((((rowGood true box298 [] ∧ (rowGood true box299 [] ∧ rowGood true box300 [box290])) ∧ ((rowGood true box301 [box293,box292,box294] ∧ rowGood true box302 [box296]) ∧ (rowGood true box303 [] ∧ rowGood true box304 []))) ∧ ((rowGood true box305 [box299,box300,box304,box303,box297,box301,box302,box298] ∧ (rowGood true box306 [box288] ∧ rowGood true box307 [box285,box284])) ∧ ((rowGood true box308 [] ∧ rowGood true box309 [box289]) ∧ (rowGood true box310 [] ∧ rowGood true box311 [box278])))) ∧ (((rowGood true box312 [] ∧ (rowGood true box313 [] ∧ rowGood true box314 [])) ∧ ((rowGood true box315 [] ∧ rowGood true box316 [box314]) ∧ (rowGood true box317 [] ∧ rowGood true box318 []))) ∧ ((rowGood true box319 [] ∧ (rowGood true box320 [] ∧ rowGood true box321 [box320])) ∧ ((rowGood true box322 [] ∧ rowGood true box323 [box319,box321,box322]) ∧ (rowGood true box324 [] ∧ rowGood true box325 [box324,box323]))))))) ∧ ((((((rowGood true box326 [box311,box307,box306,box313,box310,box312,box308,box309,box305] ∧ (rowGood true box327 [box317] ∧ rowGood true box328 [box318])) ∧ (rowGood true box329 [box316,box315] ∧ (rowGood true box330 [] ∧ rowGood true box331 []))) ∧ ((rowGood true box332 [] ∧ (rowGood true box333 [box332] ∧ rowGood true box334 [])) ∧ ((rowGood true box335 [] ∧ rowGood true box336 []) ∧ (rowGood true box337 [] ∧ rowGood true box338 [])))) ∧ (((rowGood true box339 [box336,box338,box337] ∧ (rowGood true box340 [] ∧ rowGood true box341 [])) ∧ ((rowGood true box342 [] ∧ rowGood true box343 [box341,box340]) ∧ (rowGood true box344 [box339] ∧ rowGood true box345 []))) ∧ ((rowGood true box346 [box334,box333] ∧ (rowGood true box347 [box326,box329,box327,box328,box330,box325] ∧ rowGood true box348 [box342,box335,box344,box343])) ∧ ((rowGood true box349 [] ∧ rowGood true box350 []) ∧ (rowGood true box351 [] ∧ rowGood true box352 []))))) ∧ ((((rowGood true box353 [] ∧ (rowGood true box354 [box353] ∧ rowGood true box355 [box354])) ∧ (rowGood true box356 [box352] ∧ (rowGood true box357 [] ∧ rowGood true box358 [box356,box355]))) ∧ ((rowGood true box359 [] ∧ (rowGood true box360 [box359] ∧ rowGood true box361 [])) ∧ ((rowGood true box362 [] ∧ rowGood true box363 [box362]) ∧ (rowGood true box364 [] ∧ rowGood true box365 [box364])))) ∧ (((rowGood true box366 [] ∧ (rowGood true box367 [] ∧ rowGood true box368 [])) ∧ ((rowGood true box369 [box368] ∧ rowGood true box370 []) ∧ (rowGood true box371 [box370] ∧ rowGood true box372 []))) ∧ ((rowGood true box373 [box372,box371] ∧ (rowGood true box374 [box363] ∧ rowGood true box375 [box367,box365,box366])) ∧ ((rowGood true box376 [box374,box375,box369,box373] ∧ rowGood true box377 []) ∧ (rowGood true box378 [box361,box360] ∧ rowGood true box379 [])))))) ∧ (((((rowGood true box380 [box379] ∧ (rowGood true box381 [box380] ∧ rowGood true box382 [])) ∧ (rowGood true box383 [] ∧ (rowGood true box384 [] ∧ rowGood true box385 [box382,box383,box381]))) ∧ ((rowGood true box386 [] ∧ (rowGood true box387 [] ∧ rowGood true box388 [box384,box385])) ∧ ((rowGood true box389 [] ∧ rowGood true box390 []) ∧ (rowGood true box391 [box389] ∧ rowGood true box392 [box391,box390])))) ∧ (((rowGood true box393 [box388,box386,box387] ∧ (rowGood true box394 [] ∧ rowGood true box395 [])) ∧ ((rowGood true box396 [] ∧ rowGood true box397 [box394,box393,box395,box392]) ∧ (rowGood true box398 [] ∧ rowGood true box399 [box397,box396]))) ∧ ((rowGood true box400 [box399,box398] ∧ (rowGood true box401 [box347,box345,box331,box346,box351,box348,box350,box349] ∧ rowGood true box402 [box378,box376,box377])) ∧ ((rowGood true box403 [] ∧ rowGood true box404 [box358,box357]) ∧ (rowGood true box405 [] ∧ rowGood true box406 []))))) ∧ ((((rowGood true box407 [box405,box406] ∧ (rowGood true box408 [] ∧ rowGood true box409 [box408])) ∧ ((rowGood true box410 [box409] ∧ rowGood true box411 []) ∧ (rowGood true box412 [] ∧ rowGood true box413 []))) ∧ ((rowGood true box414 [box407] ∧ (rowGood true box415 [] ∧ rowGood true box416 [box415])) ∧ ((rowGood true box417 [box416] ∧ rowGood true box418 []) ∧ (rowGood true box419 [box417] ∧ rowGood true box420 [])))) ∧ (((rowGood true box421 [box401,box404,box402,box400,box403] ∧ (rowGood true box422 [box418,box419,box420] ∧ rowGood true box423 [box273,box274,box272,box275])) ∧ ((rowGood true box424 [box276] ∧ rowGood true box425 [box414,box411,box412,box410,box413]) ∧ (rowGood true box426 [] ∧ rowGood true box427 []))) ∧ ((rowGood true box428 [] ∧ (rowGood true box429 [box236,box237] ∧ rowGood true box430 [box240])) ∧ ((rowGood true box431 [] ∧ rowGood true box432 [box257,box258,box423,box424,box421,box425,box422]) ∧ (rowGood true box433 [box426] ∧ rowGood true box434 [box431,box429,box430,box432,box427,box433,box428]))))))))) :=
  ⟨⟨⟨⟨⟨⟨⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩,⟨⟨⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩,⟨⟨⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩,⟨⟨⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩,⟨⟨⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩,⟨⟨⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩,⟨⟨⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩,⟨⟨⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩,⟨⟨⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩⟩⟩⟩⟩

private def ticket0 : Ticket true := giveRows box0 [] facts.1.1.1.1.1.1.1.1
private def ticket1 : Ticket true := giveRows box1 [] facts.1.1.1.1.1.1.1.2.1
private def ticket2 : Ticket true := giveRows box2 [] facts.1.1.1.1.1.1.1.2.2
private def ticket3 : Ticket true := giveRows box3 [] facts.1.1.1.1.1.1.2.1
private def ticket4 : Ticket true := giveRows box4 [] facts.1.1.1.1.1.1.2.2.1
private def ticket5 : Ticket true := giveRows box5 [] facts.1.1.1.1.1.1.2.2.2
private def ticket6 : Ticket true := giveRows box6 [ticket5] facts.1.1.1.1.1.2.1.1
private def ticket7 : Ticket true := giveRows box7 [ticket6] facts.1.1.1.1.1.2.1.2.1
private def ticket8 : Ticket true := giveRows box8 [] facts.1.1.1.1.1.2.1.2.2
private def ticket9 : Ticket true := giveRows box9 [] facts.1.1.1.1.1.2.2.1.1
private def ticket10 : Ticket true := giveRows box10 [] facts.1.1.1.1.1.2.2.1.2
private def ticket11 : Ticket true := giveRows box11 [] facts.1.1.1.1.1.2.2.2.1
private def ticket12 : Ticket true := giveRows box12 [ticket11,ticket9,ticket10] facts.1.1.1.1.1.2.2.2.2
private def ticket13 : Ticket true := giveRows box13 [] facts.1.1.1.1.2.1.1.1
private def ticket14 : Ticket true := giveRows box14 [] facts.1.1.1.1.2.1.1.2.1
private def ticket15 : Ticket true := giveRows box15 [] facts.1.1.1.1.2.1.1.2.2
private def ticket16 : Ticket true := giveRows box16 [] facts.1.1.1.1.2.1.2.1.1
private def ticket17 : Ticket true := giveRows box17 [] facts.1.1.1.1.2.1.2.1.2
private def ticket18 : Ticket true := giveRows box18 [ticket17,ticket16] facts.1.1.1.1.2.1.2.2.1
private def ticket19 : Ticket true := giveRows box19 [] facts.1.1.1.1.2.1.2.2.2
private def ticket20 : Ticket true := giveRows box20 [ticket19] facts.1.1.1.1.2.2.1.1
private def ticket21 : Ticket true := giveRows box21 [] facts.1.1.1.1.2.2.1.2.1
private def ticket22 : Ticket true := giveRows box22 [ticket20,ticket21] facts.1.1.1.1.2.2.1.2.2
private def ticket23 : Ticket true := giveRows box23 [] facts.1.1.1.1.2.2.2.1.1
private def ticket24 : Ticket true := giveRows box24 [] facts.1.1.1.1.2.2.2.1.2
private def ticket25 : Ticket true := giveRows box25 [ticket23,ticket24,ticket22] facts.1.1.1.1.2.2.2.2.1
private def ticket26 : Ticket true := giveRows box26 [ticket18] facts.1.1.1.1.2.2.2.2.2
private def ticket27 : Ticket true := giveRows box27 [ticket15] facts.1.1.1.2.1.1.1.1
private def ticket28 : Ticket true := giveRows box28 [ticket27,ticket26,ticket25] facts.1.1.1.2.1.1.1.2.1
private def ticket29 : Ticket true := giveRows box29 [] facts.1.1.1.2.1.1.1.2.2
private def ticket30 : Ticket true := giveRows box30 [ticket14] facts.1.1.1.2.1.1.2.1
private def ticket31 : Ticket true := giveRows box31 [ticket30,ticket28,ticket29] facts.1.1.1.2.1.1.2.2.1
private def ticket32 : Ticket true := giveRows box32 [ticket13] facts.1.1.1.2.1.1.2.2.2
private def ticket33 : Ticket true := giveRows box33 [ticket32,ticket31] facts.1.1.1.2.1.2.1.1
private def ticket34 : Ticket true := giveRows box34 [] facts.1.1.1.2.1.2.1.2.1
private def ticket35 : Ticket true := giveRows box35 [] facts.1.1.1.2.1.2.1.2.2
private def ticket36 : Ticket true := giveRows box36 [] facts.1.1.1.2.1.2.2.1.1
private def ticket37 : Ticket true := giveRows box37 [ticket36] facts.1.1.1.2.1.2.2.1.2
private def ticket38 : Ticket true := giveRows box38 [] facts.1.1.1.2.1.2.2.2.1
private def ticket39 : Ticket true := giveRows box39 [ticket37] facts.1.1.1.2.1.2.2.2.2
private def ticket40 : Ticket true := giveRows box40 [ticket39,ticket38] facts.1.1.1.2.2.1.1.1
private def ticket41 : Ticket true := giveRows box41 [] facts.1.1.1.2.2.1.1.2.1
private def ticket42 : Ticket true := giveRows box42 [] facts.1.1.1.2.2.1.1.2.2
private def ticket43 : Ticket true := giveRows box43 [] facts.1.1.1.2.2.1.2.1.1
private def ticket44 : Ticket true := giveRows box44 [ticket42,ticket41] facts.1.1.1.2.2.1.2.1.2
private def ticket45 : Ticket true := giveRows box45 [ticket34,ticket35,ticket40] facts.1.1.1.2.2.1.2.2.1
private def ticket46 : Ticket true := giveRows box46 [ticket33] facts.1.1.1.2.2.1.2.2.2
private def ticket47 : Ticket true := giveRows box47 [ticket43,ticket45,ticket44] facts.1.1.1.2.2.2.1.1
private def ticket48 : Ticket true := giveRows box48 [] facts.1.1.1.2.2.2.1.2.1
private def ticket49 : Ticket true := giveRows box49 [ticket48] facts.1.1.1.2.2.2.1.2.2
private def ticket50 : Ticket true := giveRows box50 [] facts.1.1.1.2.2.2.2.1.1
private def ticket51 : Ticket true := giveRows box51 [] facts.1.1.1.2.2.2.2.1.2
private def ticket52 : Ticket true := giveRows box52 [ticket51] facts.1.1.1.2.2.2.2.2.1
private def ticket53 : Ticket true := giveRows box53 [] facts.1.1.1.2.2.2.2.2.2
private def ticket54 : Ticket true := giveRows box54 [ticket53] facts.1.1.2.1.1.1.1.1
private def ticket55 : Ticket true := giveRows box55 [ticket54] facts.1.1.2.1.1.1.1.2.1
private def ticket56 : Ticket true := giveRows box56 [] facts.1.1.2.1.1.1.1.2.2
private def ticket57 : Ticket true := giveRows box57 [] facts.1.1.2.1.1.1.2.1
private def ticket58 : Ticket true := giveRows box58 [ticket57] facts.1.1.2.1.1.1.2.2.1
private def ticket59 : Ticket true := giveRows box59 [ticket58] facts.1.1.2.1.1.1.2.2.2
private def ticket60 : Ticket true := giveRows box60 [ticket56,ticket59] facts.1.1.2.1.1.2.1.1
private def ticket61 : Ticket true := giveRows box61 [ticket55] facts.1.1.2.1.1.2.1.2.1
private def ticket62 : Ticket true := giveRows box62 [ticket49,ticket50] facts.1.1.2.1.1.2.1.2.2
private def ticket63 : Ticket true := giveRows box63 [ticket52] facts.1.1.2.1.1.2.2.1.1
private def ticket64 : Ticket true := giveRows box64 [ticket62,ticket63,ticket61,ticket60] facts.1.1.2.1.1.2.2.1.2
private def ticket65 : Ticket true := giveRows box65 [ticket64] facts.1.1.2.1.1.2.2.2.1
private def ticket66 : Ticket true := giveRows box66 [] facts.1.1.2.1.1.2.2.2.2
private def ticket67 : Ticket true := giveRows box67 [ticket12,ticket46,ticket47] facts.1.1.2.1.2.1.1.1
private def ticket68 : Ticket true := giveRows box68 [] facts.1.1.2.1.2.1.1.2.1
private def ticket69 : Ticket true := giveRows box69 [ticket67,ticket65,ticket66] facts.1.1.2.1.2.1.1.2.2
private def ticket70 : Ticket true := giveRows box70 [ticket8] facts.1.1.2.1.2.1.2.1.1
private def ticket71 : Ticket true := giveRows box71 [ticket70,ticket69,ticket68] facts.1.1.2.1.2.1.2.1.2
private def ticket72 : Ticket true := giveRows box72 [] facts.1.1.2.1.2.1.2.2.1
private def ticket73 : Ticket true := giveRows box73 [ticket72] facts.1.1.2.1.2.1.2.2.2
private def ticket74 : Ticket true := giveRows box74 [] facts.1.1.2.1.2.2.1.1
private def ticket75 : Ticket true := giveRows box75 [ticket74] facts.1.1.2.1.2.2.1.2.1
private def ticket76 : Ticket true := giveRows box76 [] facts.1.1.2.1.2.2.1.2.2
private def ticket77 : Ticket true := giveRows box77 [ticket76,ticket75] facts.1.1.2.1.2.2.2.1.1
private def ticket78 : Ticket true := giveRows box78 [ticket73] facts.1.1.2.1.2.2.2.1.2
private def ticket79 : Ticket true := giveRows box79 [] facts.1.1.2.1.2.2.2.2.1
private def ticket80 : Ticket true := giveRows box80 [ticket79] facts.1.1.2.1.2.2.2.2.2
private def ticket81 : Ticket true := giveRows box81 [ticket80] facts.1.1.2.2.1.1.1.1
private def ticket82 : Ticket true := giveRows box82 [] facts.1.1.2.2.1.1.1.2.1
private def ticket83 : Ticket true := giveRows box83 [ticket81,ticket82] facts.1.1.2.2.1.1.1.2.2
private def ticket84 : Ticket true := giveRows box84 [] facts.1.1.2.2.1.1.2.1
private def ticket85 : Ticket true := giveRows box85 [] facts.1.1.2.2.1.1.2.2.1
private def ticket86 : Ticket true := giveRows box86 [ticket85] facts.1.1.2.2.1.1.2.2.2
private def ticket87 : Ticket true := giveRows box87 [] facts.1.1.2.2.1.2.1.1
private def ticket88 : Ticket true := giveRows box88 [] facts.1.1.2.2.1.2.1.2.1
private def ticket89 : Ticket true := giveRows box89 [ticket87,ticket88,ticket86] facts.1.1.2.2.1.2.1.2.2
private def ticket90 : Ticket true := giveRows box90 [] facts.1.1.2.2.1.2.2.1.1
private def ticket91 : Ticket true := giveRows box91 [ticket89] facts.1.1.2.2.1.2.2.1.2
private def ticket92 : Ticket true := giveRows box92 [ticket90] facts.1.1.2.2.1.2.2.2.1
private def ticket93 : Ticket true := giveRows box93 [] facts.1.1.2.2.1.2.2.2.2
private def ticket94 : Ticket true := giveRows box94 [ticket93] facts.1.1.2.2.2.1.1.1
private def ticket95 : Ticket true := giveRows box95 [] facts.1.1.2.2.2.1.1.2.1
private def ticket96 : Ticket true := giveRows box96 [ticket94,ticket95] facts.1.1.2.2.2.1.1.2.2
private def ticket97 : Ticket true := giveRows box97 [] facts.1.1.2.2.2.1.2.1.1
private def ticket98 : Ticket true := giveRows box98 [] facts.1.1.2.2.2.1.2.1.2
private def ticket99 : Ticket true := giveRows box99 [ticket98] facts.1.1.2.2.2.1.2.2.1
private def ticket100 : Ticket true := giveRows box100 [] facts.1.1.2.2.2.1.2.2.2
private def ticket101 : Ticket true := giveRows box101 [ticket97,ticket96,ticket99,ticket100] facts.1.1.2.2.2.2.1.1
private def ticket102 : Ticket true := giveRows box102 [] facts.1.1.2.2.2.2.1.2.1
private def ticket103 : Ticket true := giveRows box103 [ticket84,ticket91,ticket92] facts.1.1.2.2.2.2.1.2.2
private def ticket104 : Ticket true := giveRows box104 [] facts.1.1.2.2.2.2.2.1.1
private def ticket105 : Ticket true := giveRows box105 [ticket104] facts.1.1.2.2.2.2.2.1.2
private def ticket106 : Ticket true := giveRows box106 [] facts.1.1.2.2.2.2.2.2.1
private def ticket107 : Ticket true := giveRows box107 [] facts.1.1.2.2.2.2.2.2.2
private def ticket108 : Ticket true := giveRows box108 [] facts.1.2.1.1.1.1.1.1
private def ticket109 : Ticket true := giveRows box109 [ticket108,ticket107] facts.1.2.1.1.1.1.1.2.1
private def ticket110 : Ticket true := giveRows box110 [] facts.1.2.1.1.1.1.1.2.2
private def ticket111 : Ticket true := giveRows box111 [ticket106,ticket105] facts.1.2.1.1.1.1.2.1
private def ticket112 : Ticket true := giveRows box112 [] facts.1.2.1.1.1.1.2.2.1
private def ticket113 : Ticket true := giveRows box113 [ticket112] facts.1.2.1.1.1.1.2.2.2
private def ticket114 : Ticket true := giveRows box114 [ticket113] facts.1.2.1.1.1.2.1.1
private def ticket115 : Ticket true := giveRows box115 [] facts.1.2.1.1.1.2.1.2.1
private def ticket116 : Ticket true := giveRows box116 [] facts.1.2.1.1.1.2.1.2.2
private def ticket117 : Ticket true := giveRows box117 [] facts.1.2.1.1.1.2.2.1.1
private def ticket118 : Ticket true := giveRows box118 [] facts.1.2.1.1.1.2.2.1.2
private def ticket119 : Ticket true := giveRows box119 [] facts.1.2.1.1.1.2.2.2.1
private def ticket120 : Ticket true := giveRows box120 [] facts.1.2.1.1.1.2.2.2.2
private def ticket121 : Ticket true := giveRows box121 [] facts.1.2.1.1.2.1.1.1
private def ticket122 : Ticket true := giveRows box122 [] facts.1.2.1.1.2.1.1.2.1
private def ticket123 : Ticket true := giveRows box123 [] facts.1.2.1.1.2.1.1.2.2
private def ticket124 : Ticket true := giveRows box124 [ticket120,ticket121,ticket119] facts.1.2.1.1.2.1.2.1.1
private def ticket125 : Ticket true := giveRows box125 [] facts.1.2.1.1.2.1.2.1.2
private def ticket126 : Ticket true := giveRows box126 [ticket125] facts.1.2.1.1.2.1.2.2.1
private def ticket127 : Ticket true := giveRows box127 [ticket124,ticket123,ticket122] facts.1.2.1.1.2.1.2.2.2
private def ticket128 : Ticket true := giveRows box128 [ticket126] facts.1.2.1.1.2.2.1.1
private def ticket129 : Ticket true := giveRows box129 [] facts.1.2.1.1.2.2.1.2.1
private def ticket130 : Ticket true := giveRows box130 [] facts.1.2.1.1.2.2.1.2.2
private def ticket131 : Ticket true := giveRows box131 [ticket130] facts.1.2.1.1.2.2.2.1.1
private def ticket132 : Ticket true := giveRows box132 [] facts.1.2.1.1.2.2.2.1.2
private def ticket133 : Ticket true := giveRows box133 [] facts.1.2.1.1.2.2.2.2.1
private def ticket134 : Ticket true := giveRows box134 [ticket132,ticket131] facts.1.2.1.1.2.2.2.2.2
private def ticket135 : Ticket true := giveRows box135 [ticket134,ticket133] facts.1.2.1.2.1.1.1.1
private def ticket136 : Ticket true := giveRows box136 [] facts.1.2.1.2.1.1.1.2.1
private def ticket137 : Ticket true := giveRows box137 [ticket136] facts.1.2.1.2.1.1.1.2.2
private def ticket138 : Ticket true := giveRows box138 [ticket127,ticket128] facts.1.2.1.2.1.1.2.1
private def ticket139 : Ticket true := giveRows box139 [] facts.1.2.1.2.1.1.2.2.1
private def ticket140 : Ticket true := giveRows box140 [ticket137] facts.1.2.1.2.1.1.2.2.2
private def ticket141 : Ticket true := giveRows box141 [ticket129] facts.1.2.1.2.1.2.1.1
private def ticket142 : Ticket true := giveRows box142 [ticket118] facts.1.2.1.2.1.2.1.2.1
private def ticket143 : Ticket true := giveRows box143 [ticket114,ticket116,ticket117,ticket115] facts.1.2.1.2.1.2.1.2.2
private def ticket144 : Ticket true := giveRows box144 [ticket142,ticket138,ticket141,ticket139,ticket135,ticket140] facts.1.2.1.2.1.2.2.1.1
private def ticket145 : Ticket true := giveRows box145 [] facts.1.2.1.2.1.2.2.1.2
private def ticket146 : Ticket true := giveRows box146 [] facts.1.2.1.2.1.2.2.2.1
private def ticket147 : Ticket true := giveRows box147 [] facts.1.2.1.2.1.2.2.2.2
private def ticket148 : Ticket true := giveRows box148 [ticket147] facts.1.2.1.2.2.1.1.1
private def ticket149 : Ticket true := giveRows box149 [] facts.1.2.1.2.2.1.1.2.1
private def ticket150 : Ticket true := giveRows box150 [] facts.1.2.1.2.2.1.1.2.2
private def ticket151 : Ticket true := giveRows box151 [] facts.1.2.1.2.2.1.2.1.1
private def ticket152 : Ticket true := giveRows box152 [ticket150] facts.1.2.1.2.2.1.2.1.2
private def ticket153 : Ticket true := giveRows box153 [ticket149,ticket148] facts.1.2.1.2.2.1.2.2.1
private def ticket154 : Ticket true := giveRows box154 [ticket151] facts.1.2.1.2.2.1.2.2.2
private def ticket155 : Ticket true := giveRows box155 [] facts.1.2.1.2.2.2.1.1
private def ticket156 : Ticket true := giveRows box156 [] facts.1.2.1.2.2.2.1.2.1
private def ticket157 : Ticket true := giveRows box157 [ticket156] facts.1.2.1.2.2.2.1.2.2
private def ticket158 : Ticket true := giveRows box158 [] facts.1.2.1.2.2.2.2.1.1
private def ticket159 : Ticket true := giveRows box159 [] facts.1.2.1.2.2.2.2.1.2
private def ticket160 : Ticket true := giveRows box160 [] facts.1.2.1.2.2.2.2.2.1
private def ticket161 : Ticket true := giveRows box161 [ticket160] facts.1.2.1.2.2.2.2.2.2
private def ticket162 : Ticket true := giveRows box162 [ticket159] facts.1.2.2.1.1.1.1.1
private def ticket163 : Ticket true := giveRows box163 [] facts.1.2.2.1.1.1.1.2.1
private def ticket164 : Ticket true := giveRows box164 [ticket162,ticket161,ticket163] facts.1.2.2.1.1.1.1.2.2
private def ticket165 : Ticket true := giveRows box165 [] facts.1.2.2.1.1.1.2.1
private def ticket166 : Ticket true := giveRows box166 [ticket146,ticket143,ticket145,ticket144] facts.1.2.2.1.1.1.2.2.1
private def ticket167 : Ticket true := giveRows box167 [ticket153,ticket155,ticket152,ticket154] facts.1.2.2.1.1.1.2.2.2
private def ticket168 : Ticket true := giveRows box168 [ticket164,ticket165] facts.1.2.2.1.1.2.1.1
private def ticket169 : Ticket true := giveRows box169 [] facts.1.2.2.1.1.2.1.2.1
private def ticket170 : Ticket true := giveRows box170 [] facts.1.2.2.1.1.2.1.2.2
private def ticket171 : Ticket true := giveRows box171 [ticket170] facts.1.2.2.1.1.2.2.1.1
private def ticket172 : Ticket true := giveRows box172 [] facts.1.2.2.1.1.2.2.1.2
private def ticket173 : Ticket true := giveRows box173 [ticket172] facts.1.2.2.1.1.2.2.2.1
private def ticket174 : Ticket true := giveRows box174 [] facts.1.2.2.1.1.2.2.2.2
private def ticket175 : Ticket true := giveRows box175 [ticket169,ticket171] facts.1.2.2.1.2.1.1.1
private def ticket176 : Ticket true := giveRows box176 [] facts.1.2.2.1.2.1.1.2.1
private def ticket177 : Ticket true := giveRows box177 [ticket173] facts.1.2.2.1.2.1.1.2.2
private def ticket178 : Ticket true := giveRows box178 [] facts.1.2.2.1.2.1.2.1.1
private def ticket179 : Ticket true := giveRows box179 [ticket178] facts.1.2.2.1.2.1.2.1.2
private def ticket180 : Ticket true := giveRows box180 [] facts.1.2.2.1.2.1.2.2.1
private def ticket181 : Ticket true := giveRows box181 [ticket176,ticket174,ticket175,ticket177] facts.1.2.2.1.2.1.2.2.2
private def ticket182 : Ticket true := giveRows box182 [ticket180,ticket179] facts.1.2.2.1.2.2.1.1
private def ticket183 : Ticket true := giveRows box183 [] facts.1.2.2.1.2.2.1.2.1
private def ticket184 : Ticket true := giveRows box184 [] facts.1.2.2.1.2.2.1.2.2
private def ticket185 : Ticket true := giveRows box185 [ticket184] facts.1.2.2.1.2.2.2.1.1
private def ticket186 : Ticket true := giveRows box186 [] facts.1.2.2.1.2.2.2.1.2
private def ticket187 : Ticket true := giveRows box187 [ticket185,ticket186] facts.1.2.2.1.2.2.2.2.1
private def ticket188 : Ticket true := giveRows box188 [] facts.1.2.2.1.2.2.2.2.2
private def ticket189 : Ticket true := giveRows box189 [ticket188] facts.1.2.2.2.1.1.1.1
private def ticket190 : Ticket true := giveRows box190 [ticket187] facts.1.2.2.2.1.1.1.2.1
private def ticket191 : Ticket true := giveRows box191 [ticket189] facts.1.2.2.2.1.1.1.2.2
private def ticket192 : Ticket true := giveRows box192 [] facts.1.2.2.2.1.1.2.1.1
private def ticket193 : Ticket true := giveRows box193 [ticket166,ticket167,ticket158,ticket157,ticket168] facts.1.2.2.2.1.1.2.1.2
private def ticket194 : Ticket true := giveRows box194 [ticket192] facts.1.2.2.2.1.1.2.2.1
private def ticket195 : Ticket true := giveRows box195 [ticket193,ticket181,ticket183,ticket182,ticket190,ticket191,ticket194] facts.1.2.2.2.1.1.2.2.2
private def ticket196 : Ticket true := giveRows box196 [ticket195] facts.1.2.2.2.1.2.1.1
private def ticket197 : Ticket true := giveRows box197 [ticket102,ticket103,ticket101] facts.1.2.2.2.1.2.1.2.1
private def ticket198 : Ticket true := giveRows box198 [ticket197,ticket111,ticket109,ticket110,ticket196] facts.1.2.2.2.1.2.1.2.2
private def ticket199 : Ticket true := giveRows box199 [] facts.1.2.2.2.1.2.2.1.1
private def ticket200 : Ticket true := giveRows box200 [] facts.1.2.2.2.1.2.2.1.2
private def ticket201 : Ticket true := giveRows box201 [] facts.1.2.2.2.1.2.2.2.1
private def ticket202 : Ticket true := giveRows box202 [] facts.1.2.2.2.1.2.2.2.2
private def ticket203 : Ticket true := giveRows box203 [ticket201,ticket202] facts.1.2.2.2.2.1.1.1
private def ticket204 : Ticket true := giveRows box204 [ticket203] facts.1.2.2.2.2.1.1.2.1
private def ticket205 : Ticket true := giveRows box205 [ticket204] facts.1.2.2.2.2.1.1.2.2
private def ticket206 : Ticket true := giveRows box206 [ticket198,ticket199] facts.1.2.2.2.2.1.2.1.1
private def ticket207 : Ticket true := giveRows box207 [ticket206,ticket200,ticket205] facts.1.2.2.2.2.1.2.1.2
private def ticket208 : Ticket true := giveRows box208 [ticket83] facts.1.2.2.2.2.1.2.2.1
private def ticket209 : Ticket true := giveRows box209 [ticket78,ticket77,ticket208,ticket207] facts.1.2.2.2.2.1.2.2.2
private def ticket210 : Ticket true := giveRows box210 [] facts.1.2.2.2.2.2.1.1
private def ticket211 : Ticket true := giveRows box211 [] facts.1.2.2.2.2.2.1.2.1
private def ticket212 : Ticket true := giveRows box212 [] facts.1.2.2.2.2.2.1.2.2
private def ticket213 : Ticket true := giveRows box213 [] facts.1.2.2.2.2.2.2.1.1
private def ticket214 : Ticket true := giveRows box214 [] facts.1.2.2.2.2.2.2.1.2
private def ticket215 : Ticket true := giveRows box215 [ticket214] facts.1.2.2.2.2.2.2.2.1
private def ticket216 : Ticket true := giveRows box216 [ticket215] facts.1.2.2.2.2.2.2.2.2
private def ticket217 : Ticket true := giveRows box217 [ticket213] facts.2.1.1.1.1.1.1.1
private def ticket218 : Ticket true := giveRows box218 [] facts.2.1.1.1.1.1.1.2.1
private def ticket219 : Ticket true := giveRows box219 [ticket211,ticket212] facts.2.1.1.1.1.1.1.2.2
private def ticket220 : Ticket true := giveRows box220 [ticket217,ticket216] facts.2.1.1.1.1.1.2.1
private def ticket221 : Ticket true := giveRows box221 [ticket219,ticket220,ticket218] facts.2.1.1.1.1.1.2.2.1
private def ticket222 : Ticket true := giveRows box222 [ticket210] facts.2.1.1.1.1.1.2.2.2
private def ticket223 : Ticket true := giveRows box223 [] facts.2.1.1.1.1.2.1.1
private def ticket224 : Ticket true := giveRows box224 [ticket222,ticket223,ticket221] facts.2.1.1.1.1.2.1.2.1
private def ticket225 : Ticket true := giveRows box225 [] facts.2.1.1.1.1.2.1.2.2
private def ticket226 : Ticket true := giveRows box226 [] facts.2.1.1.1.1.2.2.1.1
private def ticket227 : Ticket true := giveRows box227 [] facts.2.1.1.1.1.2.2.1.2
private def ticket228 : Ticket true := giveRows box228 [] facts.2.1.1.1.1.2.2.2.1
private def ticket229 : Ticket true := giveRows box229 [] facts.2.1.1.1.1.2.2.2.2
private def ticket230 : Ticket true := giveRows box230 [] facts.2.1.1.1.2.1.1.1
private def ticket231 : Ticket true := giveRows box231 [ticket230] facts.2.1.1.1.2.1.1.2.1
private def ticket232 : Ticket true := giveRows box232 [ticket229,ticket228] facts.2.1.1.1.2.1.1.2.2
private def ticket233 : Ticket true := giveRows box233 [] facts.2.1.1.1.2.1.2.1.1
private def ticket234 : Ticket true := giveRows box234 [ticket231] facts.2.1.1.1.2.1.2.1.2
private def ticket235 : Ticket true := giveRows box235 [] facts.2.1.1.1.2.1.2.2.1
private def ticket236 : Ticket true := giveRows box236 [ticket226,ticket224,ticket227,ticket225] facts.2.1.1.1.2.1.2.2.2
private def ticket237 : Ticket true := giveRows box237 [ticket232,ticket233,ticket235,ticket234] facts.2.1.1.1.2.2.1.1
private def ticket238 : Ticket true := giveRows box238 [] facts.2.1.1.1.2.2.1.2.1
private def ticket239 : Ticket true := giveRows box239 [ticket238] facts.2.1.1.1.2.2.1.2.2
private def ticket240 : Ticket true := giveRows box240 [ticket239] facts.2.1.1.1.2.2.2.1.1
private def ticket241 : Ticket true := giveRows box241 [] facts.2.1.1.1.2.2.2.1.2
private def ticket242 : Ticket true := giveRows box242 [] facts.2.1.1.1.2.2.2.2.1
private def ticket243 : Ticket true := giveRows box243 [ticket241] facts.2.1.1.1.2.2.2.2.2
private def ticket244 : Ticket true := giveRows box244 [ticket242] facts.2.1.1.2.1.1.1.1
private def ticket245 : Ticket true := giveRows box245 [] facts.2.1.1.2.1.1.1.2.1
private def ticket246 : Ticket true := giveRows box246 [] facts.2.1.1.2.1.1.1.2.2
private def ticket247 : Ticket true := giveRows box247 [ticket246] facts.2.1.1.2.1.1.2.1
private def ticket248 : Ticket true := giveRows box248 [] facts.2.1.1.2.1.1.2.2.1
private def ticket249 : Ticket true := giveRows box249 [] facts.2.1.1.2.1.1.2.2.2
private def ticket250 : Ticket true := giveRows box250 [ticket247,ticket248] facts.2.1.1.2.1.2.1.1
private def ticket251 : Ticket true := giveRows box251 [] facts.2.1.1.2.1.2.1.2.1
private def ticket252 : Ticket true := giveRows box252 [ticket249] facts.2.1.1.2.1.2.1.2.2
private def ticket253 : Ticket true := giveRows box253 [] facts.2.1.1.2.1.2.2.1.1
private def ticket254 : Ticket true := giveRows box254 [ticket243,ticket244,ticket245] facts.2.1.1.2.1.2.2.1.2
private def ticket255 : Ticket true := giveRows box255 [ticket253,ticket250,ticket251,ticket252] facts.2.1.1.2.1.2.2.2.1
private def ticket256 : Ticket true := giveRows box256 [] facts.2.1.1.2.1.2.2.2.2
private def ticket257 : Ticket true := giveRows box257 [] facts.2.1.1.2.2.1.1.1
private def ticket258 : Ticket true := giveRows box258 [ticket254,ticket255,ticket256] facts.2.1.1.2.2.1.1.2.1
private def ticket259 : Ticket true := giveRows box259 [] facts.2.1.1.2.2.1.1.2.2
private def ticket260 : Ticket true := giveRows box260 [] facts.2.1.1.2.2.1.2.1.1
private def ticket261 : Ticket true := giveRows box261 [] facts.2.1.1.2.2.1.2.1.2
private def ticket262 : Ticket true := giveRows box262 [ticket260,ticket261] facts.2.1.1.2.2.1.2.2.1
private def ticket263 : Ticket true := giveRows box263 [] facts.2.1.1.2.2.1.2.2.2
private def ticket264 : Ticket true := giveRows box264 [] facts.2.1.1.2.2.2.1.1
private def ticket265 : Ticket true := giveRows box265 [ticket262,ticket263] facts.2.1.1.2.2.2.1.2.1
private def ticket266 : Ticket true := giveRows box266 [] facts.2.1.1.2.2.2.1.2.2
private def ticket267 : Ticket true := giveRows box267 [] facts.2.1.1.2.2.2.2.1.1
private def ticket268 : Ticket true := giveRows box268 [ticket266,ticket265,ticket264] facts.2.1.1.2.2.2.2.1.2
private def ticket269 : Ticket true := giveRows box269 [] facts.2.1.1.2.2.2.2.2.1
private def ticket270 : Ticket true := giveRows box270 [] facts.2.1.1.2.2.2.2.2.2
private def ticket271 : Ticket true := giveRows box271 [ticket267,ticket268,ticket269] facts.2.1.2.1.1.1.1.1
private def ticket272 : Ticket true := giveRows box272 [ticket271,ticket270] facts.2.1.2.1.1.1.1.2.1
private def ticket273 : Ticket true := giveRows box273 [] facts.2.1.2.1.1.1.1.2.2
private def ticket274 : Ticket true := giveRows box274 [ticket259] facts.2.1.2.1.1.1.2.1
private def ticket275 : Ticket true := giveRows box275 [] facts.2.1.2.1.1.1.2.2.1
private def ticket276 : Ticket true := giveRows box276 [] facts.2.1.2.1.1.1.2.2.2
private def ticket277 : Ticket true := giveRows box277 [] facts.2.1.2.1.1.2.1.1
private def ticket278 : Ticket true := giveRows box278 [ticket277] facts.2.1.2.1.1.2.1.2.1
private def ticket279 : Ticket true := giveRows box279 [] facts.2.1.2.1.1.2.1.2.2
private def ticket280 : Ticket true := giveRows box280 [] facts.2.1.2.1.1.2.2.1.1
private def ticket281 : Ticket true := giveRows box281 [ticket280,ticket279] facts.2.1.2.1.1.2.2.1.2
private def ticket282 : Ticket true := giveRows box282 [] facts.2.1.2.1.1.2.2.2.1
private def ticket283 : Ticket true := giveRows box283 [] facts.2.1.2.1.1.2.2.2.2
private def ticket284 : Ticket true := giveRows box284 [ticket282,ticket283] facts.2.1.2.1.2.1.1.1
private def ticket285 : Ticket true := giveRows box285 [ticket281] facts.2.1.2.1.2.1.1.2.1
private def ticket286 : Ticket true := giveRows box286 [] facts.2.1.2.1.2.1.1.2.2
private def ticket287 : Ticket true := giveRows box287 [] facts.2.1.2.1.2.1.2.1.1
private def ticket288 : Ticket true := giveRows box288 [ticket286,ticket287] facts.2.1.2.1.2.1.2.1.2
private def ticket289 : Ticket true := giveRows box289 [] facts.2.1.2.1.2.1.2.2.1
private def ticket290 : Ticket true := giveRows box290 [] facts.2.1.2.1.2.1.2.2.2
private def ticket291 : Ticket true := giveRows box291 [] facts.2.1.2.1.2.2.1.1
private def ticket292 : Ticket true := giveRows box292 [ticket291] facts.2.1.2.1.2.2.1.2.1
private def ticket293 : Ticket true := giveRows box293 [] facts.2.1.2.1.2.2.1.2.2
private def ticket294 : Ticket true := giveRows box294 [] facts.2.1.2.1.2.2.2.1.1
private def ticket295 : Ticket true := giveRows box295 [] facts.2.1.2.1.2.2.2.1.2
private def ticket296 : Ticket true := giveRows box296 [ticket295] facts.2.1.2.1.2.2.2.2.1
private def ticket297 : Ticket true := giveRows box297 [] facts.2.1.2.1.2.2.2.2.2
private def ticket298 : Ticket true := giveRows box298 [] facts.2.1.2.2.1.1.1.1
private def ticket299 : Ticket true := giveRows box299 [] facts.2.1.2.2.1.1.1.2.1
private def ticket300 : Ticket true := giveRows box300 [ticket290] facts.2.1.2.2.1.1.1.2.2
private def ticket301 : Ticket true := giveRows box301 [ticket293,ticket292,ticket294] facts.2.1.2.2.1.1.2.1.1
private def ticket302 : Ticket true := giveRows box302 [ticket296] facts.2.1.2.2.1.1.2.1.2
private def ticket303 : Ticket true := giveRows box303 [] facts.2.1.2.2.1.1.2.2.1
private def ticket304 : Ticket true := giveRows box304 [] facts.2.1.2.2.1.1.2.2.2
private def ticket305 : Ticket true := giveRows box305 [ticket299,ticket300,ticket304,ticket303,ticket297,ticket301,ticket302,ticket298] facts.2.1.2.2.1.2.1.1
private def ticket306 : Ticket true := giveRows box306 [ticket288] facts.2.1.2.2.1.2.1.2.1
private def ticket307 : Ticket true := giveRows box307 [ticket285,ticket284] facts.2.1.2.2.1.2.1.2.2
private def ticket308 : Ticket true := giveRows box308 [] facts.2.1.2.2.1.2.2.1.1
private def ticket309 : Ticket true := giveRows box309 [ticket289] facts.2.1.2.2.1.2.2.1.2
private def ticket310 : Ticket true := giveRows box310 [] facts.2.1.2.2.1.2.2.2.1
private def ticket311 : Ticket true := giveRows box311 [ticket278] facts.2.1.2.2.1.2.2.2.2
private def ticket312 : Ticket true := giveRows box312 [] facts.2.1.2.2.2.1.1.1
private def ticket313 : Ticket true := giveRows box313 [] facts.2.1.2.2.2.1.1.2.1
private def ticket314 : Ticket true := giveRows box314 [] facts.2.1.2.2.2.1.1.2.2
private def ticket315 : Ticket true := giveRows box315 [] facts.2.1.2.2.2.1.2.1.1
private def ticket316 : Ticket true := giveRows box316 [ticket314] facts.2.1.2.2.2.1.2.1.2
private def ticket317 : Ticket true := giveRows box317 [] facts.2.1.2.2.2.1.2.2.1
private def ticket318 : Ticket true := giveRows box318 [] facts.2.1.2.2.2.1.2.2.2
private def ticket319 : Ticket true := giveRows box319 [] facts.2.1.2.2.2.2.1.1
private def ticket320 : Ticket true := giveRows box320 [] facts.2.1.2.2.2.2.1.2.1
private def ticket321 : Ticket true := giveRows box321 [ticket320] facts.2.1.2.2.2.2.1.2.2
private def ticket322 : Ticket true := giveRows box322 [] facts.2.1.2.2.2.2.2.1.1
private def ticket323 : Ticket true := giveRows box323 [ticket319,ticket321,ticket322] facts.2.1.2.2.2.2.2.1.2
private def ticket324 : Ticket true := giveRows box324 [] facts.2.1.2.2.2.2.2.2.1
private def ticket325 : Ticket true := giveRows box325 [ticket324,ticket323] facts.2.1.2.2.2.2.2.2.2
private def ticket326 : Ticket true := giveRows box326 [ticket311,ticket307,ticket306,ticket313,ticket310,ticket312,ticket308,ticket309,ticket305] facts.2.2.1.1.1.1.1.1
private def ticket327 : Ticket true := giveRows box327 [ticket317] facts.2.2.1.1.1.1.1.2.1
private def ticket328 : Ticket true := giveRows box328 [ticket318] facts.2.2.1.1.1.1.1.2.2
private def ticket329 : Ticket true := giveRows box329 [ticket316,ticket315] facts.2.2.1.1.1.1.2.1
private def ticket330 : Ticket true := giveRows box330 [] facts.2.2.1.1.1.1.2.2.1
private def ticket331 : Ticket true := giveRows box331 [] facts.2.2.1.1.1.1.2.2.2
private def ticket332 : Ticket true := giveRows box332 [] facts.2.2.1.1.1.2.1.1
private def ticket333 : Ticket true := giveRows box333 [ticket332] facts.2.2.1.1.1.2.1.2.1
private def ticket334 : Ticket true := giveRows box334 [] facts.2.2.1.1.1.2.1.2.2
private def ticket335 : Ticket true := giveRows box335 [] facts.2.2.1.1.1.2.2.1.1
private def ticket336 : Ticket true := giveRows box336 [] facts.2.2.1.1.1.2.2.1.2
private def ticket337 : Ticket true := giveRows box337 [] facts.2.2.1.1.1.2.2.2.1
private def ticket338 : Ticket true := giveRows box338 [] facts.2.2.1.1.1.2.2.2.2
private def ticket339 : Ticket true := giveRows box339 [ticket336,ticket338,ticket337] facts.2.2.1.1.2.1.1.1
private def ticket340 : Ticket true := giveRows box340 [] facts.2.2.1.1.2.1.1.2.1
private def ticket341 : Ticket true := giveRows box341 [] facts.2.2.1.1.2.1.1.2.2
private def ticket342 : Ticket true := giveRows box342 [] facts.2.2.1.1.2.1.2.1.1
private def ticket343 : Ticket true := giveRows box343 [ticket341,ticket340] facts.2.2.1.1.2.1.2.1.2
private def ticket344 : Ticket true := giveRows box344 [ticket339] facts.2.2.1.1.2.1.2.2.1
private def ticket345 : Ticket true := giveRows box345 [] facts.2.2.1.1.2.1.2.2.2
private def ticket346 : Ticket true := giveRows box346 [ticket334,ticket333] facts.2.2.1.1.2.2.1.1
private def ticket347 : Ticket true := giveRows box347 [ticket326,ticket329,ticket327,ticket328,ticket330,ticket325] facts.2.2.1.1.2.2.1.2.1
private def ticket348 : Ticket true := giveRows box348 [ticket342,ticket335,ticket344,ticket343] facts.2.2.1.1.2.2.1.2.2
private def ticket349 : Ticket true := giveRows box349 [] facts.2.2.1.1.2.2.2.1.1
private def ticket350 : Ticket true := giveRows box350 [] facts.2.2.1.1.2.2.2.1.2
private def ticket351 : Ticket true := giveRows box351 [] facts.2.2.1.1.2.2.2.2.1
private def ticket352 : Ticket true := giveRows box352 [] facts.2.2.1.1.2.2.2.2.2
private def ticket353 : Ticket true := giveRows box353 [] facts.2.2.1.2.1.1.1.1
private def ticket354 : Ticket true := giveRows box354 [ticket353] facts.2.2.1.2.1.1.1.2.1
private def ticket355 : Ticket true := giveRows box355 [ticket354] facts.2.2.1.2.1.1.1.2.2
private def ticket356 : Ticket true := giveRows box356 [ticket352] facts.2.2.1.2.1.1.2.1
private def ticket357 : Ticket true := giveRows box357 [] facts.2.2.1.2.1.1.2.2.1
private def ticket358 : Ticket true := giveRows box358 [ticket356,ticket355] facts.2.2.1.2.1.1.2.2.2
private def ticket359 : Ticket true := giveRows box359 [] facts.2.2.1.2.1.2.1.1
private def ticket360 : Ticket true := giveRows box360 [ticket359] facts.2.2.1.2.1.2.1.2.1
private def ticket361 : Ticket true := giveRows box361 [] facts.2.2.1.2.1.2.1.2.2
private def ticket362 : Ticket true := giveRows box362 [] facts.2.2.1.2.1.2.2.1.1
private def ticket363 : Ticket true := giveRows box363 [ticket362] facts.2.2.1.2.1.2.2.1.2
private def ticket364 : Ticket true := giveRows box364 [] facts.2.2.1.2.1.2.2.2.1
private def ticket365 : Ticket true := giveRows box365 [ticket364] facts.2.2.1.2.1.2.2.2.2
private def ticket366 : Ticket true := giveRows box366 [] facts.2.2.1.2.2.1.1.1
private def ticket367 : Ticket true := giveRows box367 [] facts.2.2.1.2.2.1.1.2.1
private def ticket368 : Ticket true := giveRows box368 [] facts.2.2.1.2.2.1.1.2.2
private def ticket369 : Ticket true := giveRows box369 [ticket368] facts.2.2.1.2.2.1.2.1.1
private def ticket370 : Ticket true := giveRows box370 [] facts.2.2.1.2.2.1.2.1.2
private def ticket371 : Ticket true := giveRows box371 [ticket370] facts.2.2.1.2.2.1.2.2.1
private def ticket372 : Ticket true := giveRows box372 [] facts.2.2.1.2.2.1.2.2.2
private def ticket373 : Ticket true := giveRows box373 [ticket372,ticket371] facts.2.2.1.2.2.2.1.1
private def ticket374 : Ticket true := giveRows box374 [ticket363] facts.2.2.1.2.2.2.1.2.1
private def ticket375 : Ticket true := giveRows box375 [ticket367,ticket365,ticket366] facts.2.2.1.2.2.2.1.2.2
private def ticket376 : Ticket true := giveRows box376 [ticket374,ticket375,ticket369,ticket373] facts.2.2.1.2.2.2.2.1.1
private def ticket377 : Ticket true := giveRows box377 [] facts.2.2.1.2.2.2.2.1.2
private def ticket378 : Ticket true := giveRows box378 [ticket361,ticket360] facts.2.2.1.2.2.2.2.2.1
private def ticket379 : Ticket true := giveRows box379 [] facts.2.2.1.2.2.2.2.2.2
private def ticket380 : Ticket true := giveRows box380 [ticket379] facts.2.2.2.1.1.1.1.1
private def ticket381 : Ticket true := giveRows box381 [ticket380] facts.2.2.2.1.1.1.1.2.1
private def ticket382 : Ticket true := giveRows box382 [] facts.2.2.2.1.1.1.1.2.2
private def ticket383 : Ticket true := giveRows box383 [] facts.2.2.2.1.1.1.2.1
private def ticket384 : Ticket true := giveRows box384 [] facts.2.2.2.1.1.1.2.2.1
private def ticket385 : Ticket true := giveRows box385 [ticket382,ticket383,ticket381] facts.2.2.2.1.1.1.2.2.2
private def ticket386 : Ticket true := giveRows box386 [] facts.2.2.2.1.1.2.1.1
private def ticket387 : Ticket true := giveRows box387 [] facts.2.2.2.1.1.2.1.2.1
private def ticket388 : Ticket true := giveRows box388 [ticket384,ticket385] facts.2.2.2.1.1.2.1.2.2
private def ticket389 : Ticket true := giveRows box389 [] facts.2.2.2.1.1.2.2.1.1
private def ticket390 : Ticket true := giveRows box390 [] facts.2.2.2.1.1.2.2.1.2
private def ticket391 : Ticket true := giveRows box391 [ticket389] facts.2.2.2.1.1.2.2.2.1
private def ticket392 : Ticket true := giveRows box392 [ticket391,ticket390] facts.2.2.2.1.1.2.2.2.2
private def ticket393 : Ticket true := giveRows box393 [ticket388,ticket386,ticket387] facts.2.2.2.1.2.1.1.1
private def ticket394 : Ticket true := giveRows box394 [] facts.2.2.2.1.2.1.1.2.1
private def ticket395 : Ticket true := giveRows box395 [] facts.2.2.2.1.2.1.1.2.2
private def ticket396 : Ticket true := giveRows box396 [] facts.2.2.2.1.2.1.2.1.1
private def ticket397 : Ticket true := giveRows box397 [ticket394,ticket393,ticket395,ticket392] facts.2.2.2.1.2.1.2.1.2
private def ticket398 : Ticket true := giveRows box398 [] facts.2.2.2.1.2.1.2.2.1
private def ticket399 : Ticket true := giveRows box399 [ticket397,ticket396] facts.2.2.2.1.2.1.2.2.2
private def ticket400 : Ticket true := giveRows box400 [ticket399,ticket398] facts.2.2.2.1.2.2.1.1
private def ticket401 : Ticket true := giveRows box401 [ticket347,ticket345,ticket331,ticket346,ticket351,ticket348,ticket350,ticket349] facts.2.2.2.1.2.2.1.2.1
private def ticket402 : Ticket true := giveRows box402 [ticket378,ticket376,ticket377] facts.2.2.2.1.2.2.1.2.2
private def ticket403 : Ticket true := giveRows box403 [] facts.2.2.2.1.2.2.2.1.1
private def ticket404 : Ticket true := giveRows box404 [ticket358,ticket357] facts.2.2.2.1.2.2.2.1.2
private def ticket405 : Ticket true := giveRows box405 [] facts.2.2.2.1.2.2.2.2.1
private def ticket406 : Ticket true := giveRows box406 [] facts.2.2.2.1.2.2.2.2.2
private def ticket407 : Ticket true := giveRows box407 [ticket405,ticket406] facts.2.2.2.2.1.1.1.1
private def ticket408 : Ticket true := giveRows box408 [] facts.2.2.2.2.1.1.1.2.1
private def ticket409 : Ticket true := giveRows box409 [ticket408] facts.2.2.2.2.1.1.1.2.2
private def ticket410 : Ticket true := giveRows box410 [ticket409] facts.2.2.2.2.1.1.2.1.1
private def ticket411 : Ticket true := giveRows box411 [] facts.2.2.2.2.1.1.2.1.2
private def ticket412 : Ticket true := giveRows box412 [] facts.2.2.2.2.1.1.2.2.1
private def ticket413 : Ticket true := giveRows box413 [] facts.2.2.2.2.1.1.2.2.2
private def ticket414 : Ticket true := giveRows box414 [ticket407] facts.2.2.2.2.1.2.1.1
private def ticket415 : Ticket true := giveRows box415 [] facts.2.2.2.2.1.2.1.2.1
private def ticket416 : Ticket true := giveRows box416 [ticket415] facts.2.2.2.2.1.2.1.2.2
private def ticket417 : Ticket true := giveRows box417 [ticket416] facts.2.2.2.2.1.2.2.1.1
private def ticket418 : Ticket true := giveRows box418 [] facts.2.2.2.2.1.2.2.1.2
private def ticket419 : Ticket true := giveRows box419 [ticket417] facts.2.2.2.2.1.2.2.2.1
private def ticket420 : Ticket true := giveRows box420 [] facts.2.2.2.2.1.2.2.2.2
private def ticket421 : Ticket true := giveRows box421 [ticket401,ticket404,ticket402,ticket400,ticket403] facts.2.2.2.2.2.1.1.1
private def ticket422 : Ticket true := giveRows box422 [ticket418,ticket419,ticket420] facts.2.2.2.2.2.1.1.2.1
private def ticket423 : Ticket true := giveRows box423 [ticket273,ticket274,ticket272,ticket275] facts.2.2.2.2.2.1.1.2.2
private def ticket424 : Ticket true := giveRows box424 [ticket276] facts.2.2.2.2.2.1.2.1.1
private def ticket425 : Ticket true := giveRows box425 [ticket414,ticket411,ticket412,ticket410,ticket413] facts.2.2.2.2.2.1.2.1.2
private def ticket426 : Ticket true := giveRows box426 [] facts.2.2.2.2.2.1.2.2.1
private def ticket427 : Ticket true := giveRows box427 [] facts.2.2.2.2.2.1.2.2.2
private def ticket428 : Ticket true := giveRows box428 [] facts.2.2.2.2.2.2.1.1
private def ticket429 : Ticket true := giveRows box429 [ticket236,ticket237] facts.2.2.2.2.2.2.1.2.1
private def ticket430 : Ticket true := giveRows box430 [ticket240] facts.2.2.2.2.2.2.1.2.2
private def ticket431 : Ticket true := giveRows box431 [] facts.2.2.2.2.2.2.2.1.1
private def ticket432 : Ticket true := giveRows box432 [ticket257,ticket258,ticket423,ticket424,ticket421,ticket425,ticket422] facts.2.2.2.2.2.2.2.1.2
private def ticket433 : Ticket true := giveRows box433 [ticket426] facts.2.2.2.2.2.2.2.2.1
private def ticket434 : Ticket true := giveRows box434 [ticket431,ticket429,ticket430,ticket432,ticket427,ticket433,ticket428] facts.2.2.2.2.2.2.2.2.2

theorem checked2293 : Closed true (80,(⟨[23, 47, 2293],[1, 1, 1],17199928287,35,2294⟩ : Node)) := ticket0.property
theorem checked3967 : Closed true (80,(⟨[23, 37, 47, 3967],[1, 1, 1],1100997938961,41,3968⟩ : Node)) := ticket1.property
theorem checked2851 : Closed true (80,(⟨[37, 47, 2851],[1, 1, 1],34402791771,36,2852⟩ : Node)) := ticket2.property
theorem checked2161 : Closed true (80,(⟨[31, 37, 2161],[1, 1, 1],17199470313,35,2162⟩ : Node)) := ticket3.property
theorem checked2207 : Closed true (80,(⟨[31, 37, 47, 2207],[1, 1],275194178019,39,2208⟩ : Node)) := ticket4.property
theorem checked1487 : Closed true (80,(⟨[23, 37, 47, 1487],[1, 1],137566921707,38,1488⟩ : Node)) := ticket7.property
theorem checked1103 : Closed true (80,(⟨[31, 37, 47, 1103],[1, 1],137534743251,38,1104⟩ : Node)) := ticket71.property
theorem checked1471 : Closed true (80,(⟨[31, 37, 47, 1471],[1, 1, 1],550263664521,40,1472⟩ : Node)) := ticket209.property
theorem checked743 : Closed true (80,(⟨[23, 37, 47, 743],[1, 1],68737204323,37,744⟩ : Node)) := ticket434.property
end PP77After47

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1_H4_R1_H2_R1.H1 :=
  PP77After47.classify PP77After47.checked743 PP77After47.checked1103 PP77After47.checked1471 PP77After47.checked1487 PP77After47.checked2161 PP77After47.checked2207 PP77After47.checked2293 PP77After47.checked2851 PP77After47.checked3967
