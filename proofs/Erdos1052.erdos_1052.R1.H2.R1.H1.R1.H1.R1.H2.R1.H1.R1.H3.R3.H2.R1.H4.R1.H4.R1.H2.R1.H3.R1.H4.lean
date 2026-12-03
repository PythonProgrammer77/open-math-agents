import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1

/-! The general forest enumeration and soundness argument are from the merged four-unit least-prime proof, with its original credits below. The certificates cover the final residual after cancelling 6121, with checked dyadic prices. -/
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
private def w0x15 (i : Nat) : Nat := if i<7 then if i<3 then if i<1 then 0x1c6da8000000800cca7c1170180f4880e0d86385680138e60300bf1c6c37404a001000c0f40140f40140e0c006b68128 else if i<2 then 0xad8166201a0746403ee00400006080010302148c3b6051401562070342241c8210158350b30a04d3d080422002032005 else 0x112084d037a801b0d3a15c1114040d010a00bc10180901571a40456bad6f030206600638e287b26e0743140380940414 else if i<5 then if i<4 then 0xe62239bed033d721700021c0a37000c86b2f604663304002dfc88581a02b040680488fc201e68294037e7e3928002640 else 0x1b614c307a0100000080180003e020020bc000d806064050e4293207a28000e401800181a06000f0c38940a05020001 else if i<6 then 0x60702d1421b0a3f2004828000001932020d42863e0a1886cd65002055a00800c2a02583b78f400824cc003e01781e027 else 0x811585f42c00002c5a28b33ad1c038ed018232c2eb9d648175900004f87044028017642905000808b60128c2f860656 else if i<11 then if i<9 then if i<8 then 0x3c39800381e73001c8460d43407c2d402acb241085921038b5aad72d91852e68c25416e820400303318603e91e5c081e else 0xc93360006035080200103e77b20ac7068680d475d280650063103d0220808001ad0361f90c009b702c3e18115802821c else if i<10 then 0x2a8606942e280009100c0e4814f963078198c029030811032241261e003b490018a00fb8a009ac4000e803616d4d7144 else 0xb3e70642087fd0c03006e905c2e6b5d823fe70205210640000500e80d000025a8ef8800ec3d3a00600cfd8f4068361c else if i<13 then if i<12 then 0x178004013050080d87154780a00802ac5525574d620a77401ca168fc01266004f041173021963c0c0502030a075104c0 else 0x43b7e7415818004f80ab0020001f08400a39210160345180c382310161c6011e25045a005501a0020dc70d8ce0a05d05 else if i<14 then 0x3f80d5460c6da810159015810e001c272261850061e1080032183e136c66851880b014002f070143125a04606008140 else 0x34e2f108629e23182800a4b02c6c059410e02851e07ebd6ba0027103143c02160246148940ac0c2fa06c202204300a8
private def w15x31 (i : Nat) : Nat := if i<23 then if i<19 then if i<17 then if i<16 then 0x71b8011fc150841706c00125930000901a8d60c000004c3004646001100085e0b207300eada82073c07a0058763001c else 0xb9a6bc846409a036381b0dde01014282c00817f010810eb6634591d75cd8e1ea81178c349b0549a200230003bf0d21c0 else if i<18 then 0x56da2b080c00a0019a806a00b0ade8b3a200842204199cf81ff0f002876fdee4370951800151800c118043880f8a5238 else 0x24887e1400e0604e2b027024a007c553e08704f48735c10062e00083400020b0287201e01ada02538c284048005ad980 else if i<21 then if i<20 then 0x5c3100631030180005a04c90830680215d080880b8800402c34cc70b0eaaa1d40576fc2cd1faa8faba469e8140cc1900 else 0x606200100a00186ff814002012048108019058e046848c0078355a615000fbcf78380a0502a840faaa04c3017ae54141 else if i<22 then 0x7b5208032638b6819e8000181460e86b0e45202a00024700505a8714402948804402b090a8a60b7819491c0db8028 else 0xc812b8c21004c41c773c3c018514010c00845d11bc4c000147000603042002b000d000084443d905cc0028040a080cc else if i<27 then if i<25 then if i<24 then 0x383b2028397d0271b01b00fd01b90501bc280c00b8617e00aa20c10a67b60c10303800842381b4ae8007028c55b4ca40 else 0x3b0a030c082310dc2001809800380201c1b00500381e402f4300801248c658a4c84175bc80301b0f820717d010183010 else if i<26 then 0x8011c22001db145d5318108e596143804a860006006ed2220263c422ee18186040cfd814080541884f450a4002a77180 else 0x6b0030a0201e07cc28080707081e00c2e845cac00003561ea1303730063016072821e02704609d7c66d01120200e0420 else if i<29 then if i<28 then 0xa36bc21161e21e513f3401540ef406420c9474001379b803100cc7b20d53029005498807b3fc426d0142020620016821 else 0x103ad402b1a04001622e3c2ce0085163b9970031e5c056831e6810168cc8b280c501882e5f3004c20a80e301b4e5042e else if i<30 then 0x6051ca013f59400b84033400c00824146e381430b877096310315e8301829b0b850080dd2b8110bb0006c1840a001c30 else 0xb5c00f908902c47027dc00030c8b822448c71e25c0eb121006be8100002bc34c003ad184bec15e5d34301e16000e8201
private def w31x46 (i : Nat) : Nat := if i<38 then if i<34 then if i<32 then 0x381220207e80c2802fc980013148650d803301c4b4988c8004210958580413723008508001c0685c81002031830320df else if i<33 then 0x102231010f68f900005400c1a588d5001230420012c1d602831008012c021000190481a4000162be30c581b115008100 else 0x606006df002110725b03001098241d00412c0340c008512dc98000c5ca0040415b405190d810f885f13f1830fae78800 else if i<36 then if i<35 then 0x2e013638141470080038028df8e28610eb6410c048380af0e32a8014600004a03438e28e80cc5238b87005e20401cb8 else 0x630008001ad8178170210100a9c82f4c2240000fe18a094a0c0ec1d04821426004009aa8030800aa001803a01e02e6f4 else if i<37 then 0x271a79bcd834e85f0e258d0c304c63d80c40dc08002c000a0c024a21ec00ba798c104d01c4a00c38000e10c0867811f else 0xe161a8404100421f460c0046c3303dd148306000c5a06e0d080bf5e18210a011c74019dac024410010003064cc010012 else if i<42 then if i<40 then if i<39 then 0xc041aaaf7b750e80064059f01c2620403ea04e8ac7980160011be500080590011d0189c215db460310c84c8089000013 else 0x618c10a63040170040636a771061d50001d81f0a037476025c040358c93cc22003228600f801208c56404186280d4 else if i<41 then 0x1fe1807b0004800c46d82004090001f7fa02860006a0655c600c070019738030389e8140a00b30b004c24c30b6cc923b else 0xd3016881a1c1012990948d2a298c1009f1001685c2229418568603031880606128800306014e31a030f019ac04d80630 else if i<44 then if i<43 then 0x28d80e29e500c143810401390495b033c962c65e090505ac01b00012ecb01d61ae88046043beeb5a232a00a3ec2ad80 else 0xe4f007c0303e4e0ab8220a11814cc521d03df80130003e1d531005b285c00941c6228606c01c04a30c38008c10004827 else if i<45 then 0x21470a8816280d007294aa935ac8a2010015c818010c010000040040150988883802c70c9167003601000033e00000 else 0xab80000c30360b209e168035102008000adf8c001880144a700038405400407d4245d718d408f6024100000f788d0000
private def w46x62 (i : Nat) : Nat := if i<54 then if i<50 then if i<48 then if i<47 then 0x1a22101781da0100006f81c0524818b0001500601018702080007da28201ef4078833d1b700e0225861f1f2400a00208 else 0x66d0c6003435fc7043141592418a30140018fc10c018020ed10038140003240130dea9328040031bc43420ee23007540 else if i<49 then 0xac74b194000c080888200581fdb040f8416100fa5910003df0138a1403060903077509071009a04ab7f394405a00a80 else 0x8480c70057ac0288000058bc080103f3501cc14d93080c1600b61a0001409080200300ad546051fe42e7c0c03043ea18 else if i<52 then if i<51 then 0x1ff21e21cc2b01899200090b0031040a70828081700800251c8ec300513c0f60019406225ff021311dd1600e4c14589c else 0x8383704d40841e2028c49510017027c71aa48515083002218020e2181bda0ce00b70826a9c033544a442d4b452283a6 else if i<53 then 0xc825800288c4ba01ee6b03aa000ff8a112077001970a2817800ed01801f8600b2a203b03ac813002363522068201a166 else 0x2ff080630a082aa185ef08331006c7000c00c0e42cd200368327881f28285c0165f5c176200d500f602ea1c5070b8437 else if i<58 then if i<56 then if i<55 then 0xa101a40020048c5038652a01205024615eea0000b80001c5d80860005e698024870420fa4aae2dcc01835c81f4004d04 else 0x980870007650c8016bc0f800036c474011f7055b8a00143a010a039820d610e3b03b4c0f55e234001a8037d05c141c2 else if i<57 then 0x81c64588181c401f2203c00032c06000c06056001c09901c4ff4ec649c81800200cbc0a070a81b3a008ed04a018083 else 0x4430c5e90e0203c08ca0103b05f4004bc20f080245768100e4047432510202800001a4206220180000220700180dd180 else if i<60 then if i<59 then 0xb86a321eb1ed145d00841618afaf46b40198643c2a031a1f938f05cc4140082e001332032c2111ad8800400178c0128d else 0x4e1000028480a300a86007c2100841018958838a0000507bc81183a01a00c42118020800fe72d8d480907c0402f00600 else if i<61 then 0x8060d10b4ae0a8082956102d030e88c130208d8038400dd818328702cf004d5510001c39170602550a10d1d138a08380 else 0x18042b001810bc0040008c87614cd30dca8071ac02643017428a3700063081a043cb6c33410120d5ac008031d8818e0f
private def w62x77 (i : Nat) : Nat := if i<69 then if i<65 then if i<63 then 0x6ac701f94201819880061d09042900000380401482509bc318c1e28f1380b22d5804201a0f800001520201c0c01017 else if i<64 then 0x52c010fb08c8433d229f8001a2c018e50fb0aa2810fcd715104016a0a197037207ed1142678c2b59c400ca8c004c69c0 else 0xcf00c40c6883791e00403800805084c2ef8600081a400018180000225a2a1d24004301380c0030b05a43721205615d74 else if i<67 then if i<66 then 0x8a81789c4620a100181725506008800a28240408276f80c022029e006a0307c5000006523c06c899008c62801e82818f else 0xc3a4e4168837601a010252f8c5cc448e80541690b1029070820020807726056ad9030a029a40f823ee265c0178104805 else if i<68 then 0x29007c301296102980d80a101000c1101b014661020c59096c02cb58c040008e94a8c041e85014ddd8a640047b84440 else 0x593ce0020a1c41c012040d80000408e06242e400009d12800014050a0dfb000efeb72219026003d4023fef1004188c37 else if i<73 then if i<71 then if i<70 then 0x6309c5cba020a4409fa388804dcf80a281c21b03849e0004087c100ec012146002200128158a000058cc1b00051a06a9 else 0x41d0809ff088000180100044d8460090038d1c6e010a020e050ca06041b83280e6c0c030027080463a3d8700040ded8a else if i<72 then 0x186900164b440187200883844a00591220d000012e384830c18770808c0869af402042b881d3b8903de08f0028e02d02 else 0x100608a001a8c46e0257d0805341b404877a200004c058c4a30d45e281001980860269786000304045a6d04eb702b0d7 else if i<75 then if i<74 then 0xc70416e044331cbe85000834e2021f1de186fc4286d0002c0000d01bd17cb9e5404361687800a561e13602c9c1043a03 else 0x7b08871bb2888011e8c08ae7e32a3000e1c3407e8a83d80c4c0430002030127234d000380c428d17207b0122a0b18400 else if i<76 then 0x2159275e0698e257b02008206aa098620440c8819042a145058c0109363881ab86000802c08030084033600ac5c23088 else 0x8302022f3150084a220361f7b75e40b58a014335b99400df00ed987ff408025200c8000604842419580c4001cc1f0f30
private def w77x93 (i : Nat) : Nat := if i<85 then if i<81 then if i<79 then if i<78 then 0xd19608d403b2c9a5660229c2fe5000b722018380201c0e033c0606c0a104d03022805a6ddc2a40a0201d004170c02c38 else 0x740100687192007008a8008100002c480a5080001ecaf17bca8238000480050146200e18008150a07a30029f002007a7 else if i<80 then 0x17a010c10d800829041e80430b4c50c800c4000b49002c180188a61b06406075411c00759801143a62285852e85801b0 else 0x8c60b40a80129320051d35dd0b84a0da5328002990006cc97000b060093f8d2404005a430300fc030966946f40c2d058 else if i<83 then if i<82 then 0x18a08400c820c0100011c7800001300d07800b2001e08020061ed88060d4011b7008ed0e0a546c3961b01c150198169 else 0x8006308c160a156c28017c2842da02403e0207e0e34008181ca031a88cceb82e509c0004e0319ecc202e1c1c31241805 else if i<84 then 0x1a006cfe0c6c1010005bbe0007030b5202400f002219421fe2b9631200017c30001780400601803009c4a81488807c0 else 0x600a06605280ef5028200141a0381f1400c408620ca28460013c23046178030a001d700414391c082003e0476410d038 else if i<89 then if i<87 then if i<86 then 0xb2101bc29c50c4017d80281c03e022d81a8800c3ca4041d000880194083b18ec40008c10050b2a80125006080606c80 else 0xd804180181816086679101a00256286469409e118303c786a029866003300c06f0e0c144c2e135c41c1b838a05f430c0 else if i<88 then 0x238b28005084030ac800300201acc080249f147000108918400040000df68070b800c028c02181025a60878f40624158 else 0x190c00c17b115858c58140326016022c400500bf580000101027db102010002a42000026002600ad00073423c0806210 else if i<91 then if i<90 then 0xa61000840f01c568002f004744141170000a0019eb30438795005a05180006020a36180060c020300c7f45810127682 else 0x2920010010069eae28e28a2e0d8000e2960d02eac0f41020a85246fb61c5bd89040090001b034841d1d0030b44010588 else if i<92 then 0x1858041c070d1c3550112185000d20a2463de1e0c0198e0300c76bc0017012210708db08580100905c91cc01c6024be8 else 0x2d8984180434014182038da008412901bc04027bc004415902f528c38146120f9a76fc071449c07c0820600084987800
private def w93x108 (i : Nat) : Nat := if i<100 then if i<96 then if i<94 then 0xa2e022384044345741082000d00185020040001621280b64072680206007e00b5a00062b004139000957ab8543b5cd87 else if i<95 then 0xfc017ae08039038185df3814200a1b778005017c25e000080181f1d0008619de154c88068a0c88e4000616d1009f86ce else 0x80079ae10003020c000a91a088762001043059c830911a0015c415000c04d771b0405e25f407011bc010600341e00083 else if i<98 then if i<97 then 0x104601828241014142284e0042a2cb43024800403027b40dd8180800e181001840018006040000154b0080c00640a36 else 0x8220daca5004646d4f036282045a18803009c825180007408c1a02b50031005016183c00000aa4434030029022a18619 else if i<99 then 0x1d100523d601020922c44002075a06abf540a29d10080b1f038511a01a308c00dcd5525b158101400fc2a260b4e32103 else 0x7870281e818015de014430282010201761886288870337b081b1db128022fb810643102501ad3ca006c8507c06de7806 else if i<104 then if i<102 then if i<101 then 0x1014308884a1012806080a083a8b0011857e146bc458703e0810056325848cc00003c032c581011b01b0fc4097138200 else 0x8e11b808000051070040c036c058a58032146400ea201cdf01e7403002f4004362e106020f031f81356806f0d80580 else if i<103 then 0x6041079416111f80a09451bda009189ba80160a5414ac8c31decd13a7103818280e48100050c050406e500021c96d01e else 0x3b028016d2e6068581e2023a420064449c0a08f96c28eb0028422e40a360411866280725c402393f02e047182000828 else if i<106 then if i<105 then 0x80c2e7a1b00002f98076711600300c4250a8c08232000112c1b60000082f12860800522f004cee58001d6b8f40100e18 else 0x1703832250f7b48130002a06008d1cd60980a2e9469c61f85ce038004318039830942a1001d0000000050181646e1405 else if i<107 then 0x39b9e860140c00084dc00c0980f067c70a0a251019c0a004f0e2acc51ce0180370008168e010571659800e01a042d04 else 0xc6b0c4d86e3d7af0010c7110600018838720040d23bf062817600060302e020646060cc74230517781844820c0606e07
private def w108x124 (i : Nat) : Nat := if i<116 then if i<112 then if i<110 then if i<109 then 0x51c001e6132f01c71c6000c207710861400018c0180810c3b1c0844d4a013140918687837043e16d7bfa3090680d43 else 0xe38228084a3d828c00002101b138151732c6000068a86108600280168103038900c47018c1548114094000413d1e80d5 else if i<111 then 0xc3012f608000c4603a740cd040c083400080a00408381600820b331d589301e150006a183700b10bc1191833882d81c1 else 0x68600049024704c7055c86731e001e6c6fa88306030326181db40f002080036940d80430047150d7e1c41ae1728d0a80 else if i<114 then if i<113 then 0x100680290db081001b082c206875c0c41f74c80083b3db5405156ec60069d7120de83664c0a33017e45480844104c18 else 0x903c731389003380de6281c08102000101588030b3240421600547f291404825125000131240c3500630b4043401b else if i<115 then 0x310564220216839e4a03ab0181c01600711001ea2cc75b84e000d00583243b86a020046012018400192af10598f80d5 else 0xa03028062180afe08619883aec8004140a1b3f8a401e4081a020280380448384b2002b286331630c013c498800c250f4 else if i<120 then if i<118 then if i<117 then 0xcb8201982d9014449e1850001c76043401a87eac0021281e172b03a4e15cd78e07010f00833f62f8400080019008d100 else 0x18d0390e0404140200c101c881640eac408a0026ec01e000e007840005c600aa0502daf518d778415702b300021bd720 else if i<119 then 0x8005c265269b42020f900210001801b6c3068b411acb54c1023218ea14a28427e8095e1a851804042d6289808021c3 else 0xdc0c01a43225c00080047778192b860175f17046d8c080000416a4235ac1008500040c2423e880b58a17002000060f06 else if i<122 then if i<121 then 0x1e010063004b13002403660088501b1d6e0500002b8a50000b0df0616d00102238235150e40759c181440071871d5082 else 0xe1ac924e0e0049403054d034480e4f8a8380203aef1805ee000000c0003480a000028c30800a300001a6200808180ac5 else if i<123 then 0xd800e06e5000b105a0ea5198508004a1009f8188813a6c9ff217a00802281007436004860ef10414020584ea38545c40 else 0x20d4800bac3b1d000aad038106c00038358bf8a008be4225b07407da29ae000802288800330281101281f0480a04034
private def w124x139 (i : Nat) : Nat := if i<131 then if i<127 then if i<125 then 0x308c043a000044c358005a800000035403401d20bba8d6140e47620c07001013067628003e38a38a560021ed617190 else if i<126 then 0xa20028e230020b41f10a034301500500706320501b000b0200540802a8c04004770a54070800e4e004c31578584e8610 else 0x11c540110900905dc8f630216402c1400006a2d1855c4018ba0020850400003028020822a08028068c18423a3804cbd0 else if i<129 then if i<128 then 0x8055b0383205023c28d20c05403ba2a1f0089c62170001608800c0180a20c40fd240568443017df868d09a83e50200a0 else 0xac48325e0028602b060000c8cc16241204e0a20170d84804134407090208005d2cec34807bf8200981c01108500c0000 else if i<130 then 0xd65000cb0038c000b0f00000234007ac80008701c0e80876429540d6c1f8110ce0600434e10e00002040a18086073800 else 0xbd8148f500000810c0210004200a201319909a9bb0c7bf6eba88180800d0d5c9405c80b312f2a0220000002b00004030 else if i<135 then if i<133 then if i<132 then 0x9015970d3140b214057411c00252001060d0c1e402ac200818ae209baac000fc2842a9c41074868297c0a18180230d26 else 0xc009c062a8000008000268141c061a13a154192548952068030770a044da4f100062b0400d037b145400a00350000008 else if i<134 then 0x22803945c02878801010b7fc25745200028140a001a5100043b400481b202b6c140202ca00100c304ebc4f14c418507 else 0xe8619e436000165f9c942c87dab63d107e020061c0019d541801886b89250c356d12e0181206f95f800d42e430000c00 else if i<137 then if i<136 then 0x3c01c2380001c45418cd0348dd8000200718000018f438e715c000028038dbc1404abc20e600a1007838b70b0d00091a else 0x601f80f0002e0337758c718fe0d8001820528b8a05c2de38185439768b860071a6022158c0e03200c1022c20d402703c else if i<138 then 0xc7d0007be178c1ac00640801a061408031820c219c580a2b220776a0315001000300400382e147c1e004800c84e29000 else 0x94401c0000a0165000010a0612c6001062f69191e0a3300300158ad06e05080230c60213412601a08007134085982048
private def w139x155 (i : Nat) : Nat := if i<147 then if i<143 then if i<141 then if i<140 then 0xc0078e04000d012c00f00238004d471f2080000808c0850023ae05b102361c058340123655a48454336ea25060058bad else 0x13acae000304d60c000580c007478902286b128806800038ce3da29d7180800da881e80a60c15308460098d12801ba00 else if i<142 then 0x20868070d0040002841a30698118005e83135166828600837c008831fa4144301456060c0c1da02bb06180f0200000 else 0xd5027802018422310001f4005f5230c171441a04cb0010e465e55e037cb801100285d61611ca00280f00d82cc108f108 else if i<145 then if i<144 then 0x180144212418100198804bc51b0000fe60dc698f48005487a19021045085cd0f4b7d8008d4b1ef4c831a08612b002008 else 0xc0c1851c0b821841280e0600000035a5c8c5a4100000860160f70321803d000078cc4018f84820f2dcf84b3c826411fe else if i<146 then 0xc191868a41a06681cf1460a2100d3f0380c01c7a18a6c0070f6fc0029ea8030278a0fc152070686031950330200e0003 else 0x2e8d50460400c41870006e860a086205000149158308f901018026001b0028a0700060218617b1dd6082284100c7602 else if i<151 then if i<149 then if i<148 then 0x8040009381200006e22482350ee101688780a180ab00d00761b000d670206ee030800cc51243c0c090804f0001008810 else 0x9c30e05068a8028437a82003479804f99020945dc5a1100042904fe191ebb80b40830a12bc0e04400003041803007b86 else if i<150 then 0xc839b1a2480014604c0601001401404301e01939908711407c2021e2903c4200101000002827a810248ec26ad8180108 else 0xe02000a1815de30d47b00014e1c004604004120604d08c08d38e110370041061810301c6085880e0819dec01e9183148 else if i<153 then if i<152 then 0x3a01410706a01fc40710e1076343fdcf0a288811ba2a0118f00008b10010e0408008002077d08080700001b000603 else 0xbd0144a352037386430280c0d6214b61a1b01809c010623000d6200806e86076cb148107e20133cdbc181c0404d72bba else if i<154 then 0x616030200280e32d901572c6b80c43025180845a02090100a08803120004001e03234f001d182022c0009854b402ef00 else 0x2c88cfcc200201106055c0103494a00054a00e30147a03e001c69aa490c0468301b0001382a82dc5809f515a009f00
private def w155x170 (i : Nat) : Nat := if i<162 then if i<158 then if i<156 then 0x7e1ca36db8f0062d0836862c6e0009f8342067001002e800ddc01241a7001006a33c300009f81f20f80060c6a007c0 else if i<157 then 0x80008088098d86505c1d718905318000682bd8d9c00410214412735a0e81e016e140cc0010cc0880823c9800818016a else 0x5c3304000086e0e638a423601d9d9615803203b12c01318042007601e0c3a10018f338251f8c054040c07147b901663d else if i<160 then if i<159 then 0x188148211c85198340258043c12f41587210ef0ccd17300502f0c142e60e82825d0098040021001261c01b4c00829001 else 0x1070801a8010e00a2801bce0703090b0000464a046057eb0e10c80003000010f00170e06b310d7003416080804d608ca else if i<161 then 0xa30a66090000006c04940205c0100080114a0080201b742c985800a80bc0b42cd78001c4f81a03030f054180014c201c else 0x4590cf0376142150008800250c0e140045f3220000c403b80021f0cd3175118d4701c02a088a2043b440033a28498163 else if i<166 then if i<164 then if i<163 then 0x30800005418442026192481028932012143625002e01d404315858ddc33101405a03185c74003e38000b404340c8d80 else 0x61aac1d8dd9007ed59000230a841a6bc2605085d03c071a6e00006006000005a90005180800a050e004de000482289b8 else if i<165 then 0x2980801f44012c52800006739e6630b6daf84801d2b181401430f81459665002e0387125607a80752b22560024005604 else 0x5b8010036080000a35b96c0403a020e38c1aace0b3100121038f272c141e1b80281800161ab000644a35020800203600 else if i<168 then if i<167 then 0x4180001e012a000742c15019ae8000502104422c40c1d02555bdf900134009814383000e637968381f0507a000405cc4 else 0xc0cc4600044a82158085190eb9a040fb4c0e3002908b22affd2000040307592a2f801f4d83010d400181001c0ba0ac2 else if i<169 then 0xf414900be0050f2603190000a05605e38620a068074186180874b1116d83e3c0045380286c1a28207000c22006180a18 else 0x89340e083c20a0701bcf0cca4c0e380420064225ed1810080331e00ae170085c0903a012c079af3e0a00005000a0551e
private def w170x186 (i : Nat) : Nat := if i<178 then if i<174 then if i<172 then if i<171 then 0x5480740201c016be33180028618043041a6b7d899a207da20c700a6864d8962107165e00200a08d08c350a1d80008041 else 0x10663e026400c08811000404f004f0a76f9f2d06c80222f03b82022d0000a18cc0c00078ab2007405a021605384071f4 else if i<173 then 0x709184140dbf1e60145d057a6069400006422401830d8207926068428e5f030e98493a28010001a00080028c00a06968 else 0x28aaca35426215018029e7700402a41009800050368a4000040b003d0183dc400010030dc601e59e041c34c1813800d else if i<176 then if i<175 then 0xa00140650469e001d82e39c8b0103f00001a140015410690018423608e00673087c40a0c0061801d2180103ba6c30662 else 0x3058379bca2810101df40a390100e0a0365c1800e80b28000a372802d1509931b472302b024000d80670d300281e0103 else if i<177 then 0x718a04e1d000a200000c3001c081ca8000840f02a55449046060c780811873f214803e281e016db00003412600000005 else 0x107c00740f484c3940000402d688250e4105018100007b014422000251000001d5a3dc000050ee0f66203881c0ab0018 else if i<182 then if i<180 then if i<179 then 0x1ec0020029a5083a0260800d060c86a0b8047441280208301002074544076d72471a81800385b8e651303c3cb613cc31 else 0x1f200441000dfd5a09102218cccfadba51580261aae00c10d1a90a1b03ed200583d56000010c80038e071c6601042d80 else if i<181 then 0x626602000c060f70801001822841813000c79f0156bd7229428e98086a1a0c7ab641521000c000006200e401061008a2 else 0xec50e00f6108e00c40032009a1e18c1c01c4c2b009178030820e462914034b402095d145a908000c50300005f0410880 else if i<184 then if i<183 then 0x10034830607710001007040c0003608e0100060910d613f1b010714103008018037d607e05f401c03800d2400004652 else 0x180082422405006de881802c408044412000c2b0d480401081b03eac5010ac6000030a02200808a35228a23990617406 else if i<185 then 0x103424000600808800201400028a01005f988c0485a02140002e0a10880a6361000246006897810406c07cc800038082 else 0x401a0c988eb19007202c0087401801aac030001861a860529600308050020618664018408300880000013e7a2ec0288
private def w186x201 (i : Nat) : Nat := if i<193 then if i<189 then if i<187 then 0x40cc6003105a05830403000016400583480039c8503d00b5e00c0916003c18048900138a071b0c00833604dc0c40507 else if i<188 then 0x8150b0460db7c845184fa7c0052505ce00cc8144a36a32a3a92003d0e041a0001b2100144a030388986001f5490c00 else 0xaf504000513d096038008ed51a8c26b40f40980b75a0100434700de00e00599e180b1c03c00940903000d401bb22d083 else if i<191 then if i<190 then 0x80402802f08022001901ebc7ff80184860281d80aa5885a4500430b5500c140000640106a00e000006d8ac7000006160 else 0xc3d168005c06001000696404e0003022001ca81018287a20420d98cf01a6c07b587790bb42163bd3e690f3dfbb140019 else if i<192 then 0x91c420982141e86a0da4208e1980d0e0d798100ddba7b2187c2047a108a01871a008062b6180c0e0502d0c0140280d47 else 0xf33800025004128ec02011408401c3cc0304c3a185204400045d00420c5ac4508d001b00820468fc803ee081d4da8140 else if i<197 then if i<195 then if i<194 then 0xa79077643415020fc1e102780203000078037c0203a2b613040600182080836195b1d0080180d0006384c371e80601b0 else 0xbbc08442108041ee8190328289a0699028d4070720007e81ca290d2b04740628985ca07d41f3002d02702e00918128 else if i<196 then 0x73e090601080747841e07c20028c8c002406041eb1180a170fd8808058300000a8700010b43f7838082c0800a6d04025 else 0x80a18b68547000580600400cc094c0e81000f8000106000120006153b9809f9041c413d015e98003206bc0c00050040 else if i<199 then if i<198 then 0x92103002880d7f8ba8f807e0a830853c70061f20032001828c30154006020070020831000d003915281331c014540001 else 0x27a0701f18042c1970081281050281bda800800c0c100347c70f0de01601e981c085a03240000a185805e809c1001c2 else if i<200 then 0x5008a30030f30004132240000200f8323e94500bbc32007e0381a045200450115d50c0005758ac1446445c08c101c0 else 0x6520448181000281aa005a63003604a004b79c10e0a806170200008020e800415ed7600b04320e0306832358c0cc0140
private def w201x217 (i : Nat) : Nat := if i<209 then if i<205 then if i<203 then if i<202 then 0x19a0401c00500d8170c007109808007e3008109600a98c40007cc71017704860772086079737c22c277820020f423008 else 0x32806000229fc5581c2000c0420603b0051808a7102200060020d1e0809c07480600050040020c11f01601bc000344 else if i<204 then 0x56ac023fc0cc001b12080008014080a4000860020c5004255620101013880da87062000a5601f05ea014604a0c0005 else 0x2f61400baa00170013c2203400502a0280380a00c4b44140093014e38090cc008600086c152629030e040c01c05c0966 else if i<207 then if i<206 then 0x1002e028060c9c881b000008008900a07035a8180faa05aff51b0d23940026c800181400000c0fc51180d703f00204c else 0x140a00593d83c024c4030e2fab7d50136200980e00c10000628000000013e360e0a280010a0a058be00bd01570090 else if i<208 then 0x511d040076007004df8e0002510420a8a8000245300040428090de062081fe20140e3870a13da00c98a008fc00619d else 0xa0800683b4c0740904008f58f3802aa2318314009001000612fe450180400370006071b81e1080a136d0160db600007e else if i<213 then if i<211 then if i<210 then 0xa03340b80580003f80720018f871c1170003040280c06428181c0680300c886961e3022e1ae04000000c40000083482f else 0xa2840707a381a0e38100d744c4187600b98a28700110210d1386716c1422804c3e10001000358a1a45d8200151f0086 else if i<212 then 0xcdd958200bd861eba9033446f821a0602c6082d578008000b40540400149928a241c1300028022900b8f3101b80b6417 else 0x10000016419f0176100102008321d0830ac4fcea12186585c0472143c000030a08a00630f90815680a431b01400c001c else if i<215 then if i<214 then 0x28a000004800406e4d28e800ba1301005da836001701fbca74049120615210e1c4ca11841e4b5185c331a500000001a else 0x9856170a701a180980bc0a381d0a45c093a5038aa619f140015030c040c5004a1052da10ac3ec46020802401401ba203 else if i<216 then 0x1810000020280040060042a0c100300851c50b0efc000f428022027030040439d5002c68dc0000b6d00903d7f7420060 else 0x190748090404c00175f80593001c207c084003282f801b2b1b802a0801f80c02020ee000a106000007e2132e28c84b80
private def w217x232 (i : Nat) : Nat := if i<224 then if i<220 then if i<218 then 0xc784006b900823800011095307cac08c4068610d050381d0ca2804668018a001d70e001022a0831bc004600346001a40 else if i<219 then 0x264406e03ac800b0000006830ffb98080188400a35c7d600822aa000441c000a05138f30ac8820a08045e05682a00dc1 else 0x71400030b8e2eda8c402c2a28a08ae5004820b8000002800000003d020808540c15a1480b49610a9dee201c4040005 else if i<222 then if i<221 then 0x62a8281e4000100922a80aa0008c28798a075820808314c115020062c0c8600e10001898072e60f848001d7085940f43 else 0x8008c501b87800283080515a9a083dc010050001441c7102030171a0c0001300266473c8f10744002140d6a2c5800030 else if i<223 then 0xc00b808008dc000cc13b0c05e005c0f8700900d1c34f01400a0a37a214e810006e0c2013024008bae101000845648006 else 0x980300a81668084947401f82ea0dc70103d00041089d806569800775412ab901f01c31480c80000000e81cc178b58fc0 else if i<228 then if i<226 then if i<225 then 0x39804501c8286001840c013cbb17c7106a00400400401e25030bf1a33019a031951406410850100f80c17f8611170738 else 0x90600f740fe00c882800010402a8051800201301020008d00020c30c17186000a67063a98f0008e05ac0c99818018086 else if i<227 then 0x40eb8680082c00c0c150e280c0760181a0680e0084a1ca89985c02300025756809140640428c8c039e801802a400025 else 0x7c9dc0708600790715d0a8000682000e00044cc10b0688c255c2da110500d0dfb701406e7c80c03c00607400020084 else if i<230 then if i<229 then 0x104adc00001001200690d0034ed6000431421821c04055aa110001427030a371c604e00100b000140fc10d5086140170 else 0xab06a9d04601009410c05c0140140f9830250438aa04ac4a3cc00901000a8080805214d400541850000000900020d70 else if i<231 then 0xc028810d8438b2d4d0a5872c6003409281d57154c06c0e20784c1c701020020d045da6c81a906508303b1598074006b8 else 0x32a29c2cd1dade1c34001840251681c00204280c40030ae018740ca300029221efc004260b0290c7000cd1010085016
private def w232x248 (i : Nat) : Nat := if i<240 then if i<236 then if i<234 then if i<233 then 0xcd81a00c0b83ac6118e28c281780c09c49c600475002b1801a260e03940490473e08070014719b000ffc2730a2c800f2 else 0x14301093004018a8850f80988509f80802001b0a030071c08280380c51bc000206000c0311656e820d8fe2e000801633 else if i<235 then 0x8f0043c0c1014062c1801a4740a30f82d9a2d283c8035720008980067d6016a3720520001010022306413801a040b40 else 0x1461700321400a9cc204600b0075003a09c0127028f8014225b5586c33c53ff6441120c03800a8200700000d00004ef2 else if i<238 then if i<237 then 0x406cd25c40ee218e30428858e34600402500611dd8e10bf50040200202342c01cae60158290029004002000217088a02 else 0x680027f9b6000b018169d5c4e203c2802b87c46a40a08715098029a00f67820d70000445ee4f246280a8101b001a0000 else if i<239 then 0x33c30006a20425021e01010e34184a0c1ed7e6080128c0616406e08b0d3cbd140255dc6e000000c3405d42213e289d1 else 0x4010088d0138000e001040000071c86ca140c08400100281e0000015e214b3008018d8e80680026f8c061e0ce10186c7 else if i<244 then if i<242 then if i<241 then 0xc075af188093030184b38800800ae3a40b061b00c5010115083010200977cc000240010381c6f6038e07024740030426 else 0xc0f407fc05462040261f21006c21407042063c3628088027000f81800176082d760708c2b84740de6da0630d43010006 else if i<243 then 0xc37e0003fc00e0016f0c1405100c001068004a10494572240201668b00380200f8168118e0203cafc1c0101cd8600200 else 0xcb3002f068220e04a20261520ea02ba80a00004311a007200f66606c70310c358d7a01184c08026271584e1005e00622 else if i<246 then if i<245 then 0x80fc031ad8c00f820060500100008101006d002238a330160d303d510f525c0004a104e980202878202efb0048840b0f else 0x420e0801598471cbed1a89843426e8179e04300f86810004003127137020804422581013020410e2401fcf86030900a4 else if i<247 then 0x1ba61208b06fda801741900000003c028a28120b482032c602d0071148e11f463a0d062408000ba4810007c80091b1c0 else 0x701015b41003200cb81c50c103000004c020
private def w0x248 (i : Nat) : Nat := if i<124 then if i<62 then if i<31 then if i<15 then w0x15 i else w15x31 i else if i<46 then w31x46 i else w46x62 i else if i<93 then if i<77 then w62x77 i else w77x93 i else if i<108 then w93x108 i else w108x124 i else if i<186 then if i<155 then if i<139 then w124x139 i else w139x155 i else if i<170 then w155x170 i else w170x186 i else if i<217 then if i<201 then w186x201 i else w201x217 i else if i<232 then w217x232 i else w232x248 i
private def word (i : Nat) : Nat := w0x248 i
private def cell (i : Nat) : Nat := (word (i/128) >>> (3*(i%128)))%8
def keep (p : Nat) : Bool :=
  (cell (0+((p*778336783)%1000000007)%10555) ^^^ cell (10555+((p*22341340)%1000000009)%10555) ^^^ cell (21110+((p*146625205)%998244353)%10555)) == p%7+1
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
def table : Tree := (.branch 12581357 24114268 24114268 (.branch 1048447 1377959 1321330 (.branch 393143 753525 753525 (.branch 113647 217824 217824 (.branch 24571 47095 47095 (.branch 127 244 215 (.branch 7 9 9 (.branch 3 6 5 .nil .nil) (.branch 31 39 39 .nil .nil)) (.branch 18047 33885 33885 (.branch 8191 10765 10765 .nil .nil) .nil)) (.branch 56767 108804 96121 (.branch 36857 65524 65524 (.branch 35327 56036 56036 .nil .nil) .nil) (.branch 94207 180564 160501 (.branch 83471 159987 159987 .nil .nil) .nil))) (.branch 253951 333764 331691 (.branch 190207 364564 324057 (.branch 141311 270847 270847 (.branch 131071 251220 251220 .nil .nil) (.branch 144383 209185 206877 .nil .nil)) (.branch 207551 397807 397807 (.branch 196583 369095 369095 .nil .nil) .nil)) (.branch 288383 457435 452612 (.branch 282577 541606 541606 (.branch 262111 344488 340036 .nil .nil) .nil) (.branch 288767 553471 553471 (.branch 288751 553440 553440 .nil .nil) .nil)))) (.branch 730111 1399380 1399380 (.branch 565247 1083391 1083391 (.branch 553471 1060820 1060820 (.branch 524221 1004757 976136 (.branch 445183 853268 853268 .nil .nil) (.branch 524287 689063 660745 .nil .nil)) (.branch 565241 1083379 1083379 (.branch 565183 1083268 1083268 .nil .nil) .nil)) (.branch 577531 759040 748350 (.branch 576703 1105348 922725 (.branch 576671 1105287 1086288 .nil .nil) .nil) (.branch 681931 1307035 1307035 (.branch 589711 650715 650715 .nil .nil) .nil))) (.branch 786431 1507327 1442226 (.branch 761623 1459778 1459778 (.branch 761087 1207242 1159752 (.branch 745231 1422802 1371225 .nil .nil) .nil) (.branch 786271 1507020 1486376 (.branch 770047 1475924 1311932 .nil .nil) .nil)) (.branch 909151 1742540 1742540 (.branch 908287 1740884 1547452 (.branch 830111 1591047 1588518 .nil .nil) .nil) (.branch 1015423 1796518 1796518 (.branch 909247 1742724 1549088 .nil .nil) .nil))))) (.branch 2282207 3620053 3477649 (.branch 1491967 2859604 2441401 (.branch 1173343 2056144 2056144 (.branch 1153531 2210935 2113788 (.branch 1117471 2141820 2141820 (.branch 1048573 2009765 1786458 .nil .nil) (.branch 1153343 2210575 2210575 .nil .nil)) (.branch 1155071 1832182 1781314 (.branch 1155061 2213867 2125313 .nil .nil) .nil)) (.branch 1363727 2613811 2509258 (.branch 1362407 2611281 2611281 (.branch 1179421 1507038 1504643 .nil .nil) .nil) (.branch 1491403 2638636 2540909 (.branch 1363847 2614041 2614041 .nil .nil) .nil))) (.branch 1816543 3481708 3094851 (.branch 1660367 3182371 2737704 (.branch 1572607 3014164 2667669 (.branch 1521983 2414180 2414180 .nil .nil) .nil) (.branch 1695467 2456425 2393600 (.branch 1694207 3247231 3247231 .nil .nil) .nil)) (.branch 2096893 4019045 3572485 (.branch 2031103 3593490 3593490 (.branch 2029567 3890004 3457781 .nil .nil) .nil) (.branch 2260967 4333521 4333521 (.branch 2259967 4331604 3850314 .nil .nil) .nil)))) (.branch 3047423 5840895 5840895 (.branch 2727727 5228144 5228144 (.branch 2610583 4574736 4574736 (.branch 2306671 4421120 4421120 (.branch 2282303 4374415 3888368 .nil .nil) (.branch 2358911 4521247 4340397 .nil .nil)) (.branch 2727407 3951519 3927466 (.branch 2613901 5009977 5009977 .nil .nil) .nil)) (.branch 3043063 5832538 5184478 (.branch 3042943 5832308 5832308 (.branch 2979967 5711604 5711604 .nil .nil) .nil) (.branch 3047411 5840872 5760860 (.branch 3047167 5840404 5840404 .nil .nil) .nil))) (.branch 4194271 7420634 7254955 (.branch 3145721 6029299 5693240 (.branch 3145327 6028544 6028544 (.branch 3079627 5902619 5902619 .nil .nil) .nil) (.branch 3636991 6970900 6970900 (.branch 3389951 6497407 6497407 .nil .nil) .nil)) (.branch 6291437 12058588 12058588 (.branch 6290681 12057139 12057139 (.branch 6152191 10337928 10316338 .nil .nil) .nil) (.branch 9228287 17687551 17687551 (.branch 7273087 13940084 13940084 .nil .nil) .nil)))))) (.branch 3221219327 5109520312 5109520312 (.branch 402603647 771656991 685917325 (.branch 98435053 188667185 188667185 (.branch 42676021 48471530 48471530 (.branch 29092351 55760340 53529926 (.branch 19396213 37176075 32827283 (.branch 16777183 32156268 28583349 .nil .nil) (.branch 25161727 48226644 48226644 .nil .nil)) (.branch 33554167 64312154 55454791 (.branch 33548287 64300884 64300884 .nil .nil) .nil)) (.branch 67108351 118730160 118730160 (.branch 49217527 64685892 64685892 (.branch 49211527 94322094 94322094 .nil .nil) .nil) (.branch 77585077 148704731 148704731 (.branch 73814287 97013063 96047506 .nil .nil) .nil))) (.branch 196870111 377334380 356302627 (.branch 100663097 192937603 192937603 (.branch 100650623 188976680 188976680 (.branch 100646911 192906580 190264024 .nil .nil) .nil) (.branch 155170303 297409748 297409748 (.branch 116372917 223048091 223048091 .nil .nil) .nil)) (.branch 295305161 566001559 565310914 (.branch 201326143 385875108 385875108 (.branch 201325001 319343105 319343105 .nil .nil) .nil) (.branch 310377607 594890414 594890414 (.branch 310339423 594817228 594817228 .nil .nil) .nil)))) (.branch 1073733343 2057988908 2057988908 (.branch 620677663 1098122019 1053825597 (.branch 465534463 892274388 892274388 (.branch 402651967 771749604 681791061 (.branch 402650111 771746047 771746047 .nil .nil) (.branch 455262133 872585755 872585755 .nil .nil)) (.branch 590610431 936830339 936830339 (.branch 536866807 1028994714 1028994714 .nil .nil) .nil)) (.branch 805300211 1543492072 1543492072 (.branch 805300007 1543491681 1368297357 (.branch 805300003 1543491673 1543491673 .nil .nil) .nil) (.branch 930955231 1564344863 1561077767 (.branch 805304831 1543500927 1543500927 .nil .nil) .nil))) (.branch 2147477503 4115998548 4115998548 (.branch 1610416127 2554453167 2484642025 (.branch 1610283007 3086375764 3086375764 (.branch 1574961151 3018675540 3016384449 .nil .nil) .nil) (.branch 2147205121 4115476482 4115476482 (.branch 1610600063 3086983455 3086983455 .nil .nil) .nil)) (.branch 2362441271 4528012437 4528012437 (.branch 2362179583 4527510868 4527510868 (.branch 2147483647 4116010324 4116010324 .nil .nil) .nil) (.branch 3220676611 4115309003 4115309003 (.branch 2362441727 4528013311 4016636037 .nil .nil) .nil))))) (.branch 51539607551 98784247807 98784247807 (.branch 12882796543 24692026708 21948468185 (.branch 6442432511 10219030880 10219030880 (.branch 6441271103 12345769615 12176649483 (.branch 4966041727 9518246644 9518246644 (.branch 4294148101 8198425428 8198425428 .nil .nil) (.branch 6299826583 12074667618 11828245830 .nil .nil)) (.branch 6442431487 8467195668 8467195668 (.branch 6441664507 12346523639 10927221468 .nil .nil) .nil)) (.branch 8588877823 16462015828 16462015828 (.branch 7448428543 14276154708 14080590945 (.branch 7447641847 9788329284 9782991343 .nil .nil) .nil) (.branch 12879921631 24686516460 24672238544 (.branch 12599687167 24149400404 24149400404 .nil .nil) .nil))) (.branch 25769730043 49391982583 49391982583 (.branch 14897119231 28552811860 28552811860 (.branch 14568387991 27922743650 27352891739 (.branch 12882804607 24692042164 24670626689 .nil .nil) .nil) (.branch 19864184671 38073020620 38073020620 (.branch 19861779967 26104053671 26104053671 .nil .nil) .nil)) (.branch 29790568447 39153318530 39153318530 (.branch 25769752831 49199839387 48715423160 (.branch 25769730047 36650282733 36650282733 .nil .nil) .nil) (.branch 51539200463 98783467555 98783467555 (.branch 39723540991 76136786900 76063194219 .nil .nil) .nil)))) (.branch 206158430111 395136991047 395136991047 (.branch 137437872127 263422588244 227142830581 (.branch 103058112511 182333583674 182333583674 (.branch 79456738687 152292082484 135370739985 (.branch 68718952447 131711325524 131711325524 .nil .nil) (.branch 100797496831 193195202260 193195202260 .nil .nil)) (.branch 137422045183 240815774416 240815774416 (.branch 103078428671 197566988287 197566988287 .nil .nil) .nil)) (.branch 206156853887 395133969951 395133969951 (.branch 206116487167 395056600404 395056600404 (.branch 201595027327 386390469044 386390469044 .nil .nil) .nil) (.branch 206157807103 395135796948 395135796948 (.branch 206156857343 387070017869 387070017869 .nil .nil) .nil))) (.branch 2199006445567 4214762354004 4214762354004 (.branch 635655159511 1218339055730 1169605493501 (.branch 412249747423 790145349228 790145349228 (.branch 274842779647 526781994324 505710714551 .nil .nil) .nil) (.branch 1099503239167 2107381208404 2107381208404 (.branch 824633720831 1580547964927 1580547964927 .nil .nil) .nil)) (.branch 26388279066623 50577534877695 44957808780173 (.branch 8796067856383 16859130058068 16859130058068 (.branch 3298534881791 6322191856767 6322191856767 .nil .nil) .nil) (.branch 2305843009213693951 4419532434326246740 4358990894129996784 (.branch 70359751589887 134856190547284 134856190547284 .nil .nil) .nil)))))))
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

private def B0 : Cache := (row 53321 43 [22] (row 18793 48 [3] (row 16381 57 [11,43,47] (leaf 15607 51 [5]) .nil) (row 24571 55 [5,23,35,49] (leaf 24481 48 [9,13,15]) (row 28411 41 [1,5,21,37] (row 27787 44 [] (leaf 24573 27 [3,16,24]) .nil) (row 37591 46 [1,7,13,23,29,41] (leaf 36067 47 [9,13,21,33,37]) (row 46821 29 [19,22,23] .nil (leaf 49143 25 [3,23,24])))))) (row 138521 43 [10,18,30] (row 97927 44 [9,21,33] (row 75181 42 [5,7,19,31] (row 72187 44 [9] (row 56821 39 [7,9,19,25,27] (leaf 56379 30 [1,19]) .nil) (leaf 73443 30 [6,11])) (leaf 95377 45 [1,45])) (row 131071 48 [5,9,19,23,45] (leaf 113647 38 []) .nil)) (row 262111 42 [1,21,31] (row 247777 44 [5,25,41] (row 168127 28 [1,13] (row 150343 41 [3] (leaf 144271 44 [19,35,37]) .nil) (row 218111 29 [6,18] (leaf 190753 39 [23]) (leaf 227291 43 []))) (leaf 249727 43 [9,13])) (row 391711 44 [1,11,17,27,37] (row 333629 40 [28,40] (row 303067 32 [9] (leaf 288383 26 [2,20,24,26]) (leaf 333407 24 [20])) (leaf 336253 32 [31])) (row 436153 44 [11,39] (row 434591 28 [26] (row 393143 30 [28] .nil (leaf 393213 27 [10,18,19])) .nil) (leaf 451029 22 [5,9,16]))))))
private def B1 : Cache := (row 12241 53 [1,3,5,7,13,17,19,37] (row 213 38 [4,10,19,30,36] (row 37 66 [1] (row 1 61 [1,2,3,5,7,13,17,19,31,61] .nil (leaf 3 45 [1,2,3,4,6,7,11,18,34,38,43])) (row 71 61 [2,14] .nil (leaf 127 61 [25]))) (row 2627 51 [6,10,22,28,30,46] (row 751 59 [3,13,21,31,39,57] .nil (row 1951 54 [3,7,11,17,21,23,27,29,33,51] .nil (leaf 2253 30 [2,7,12,18,20,30]))) (row 6143 53 [2,8,12,14,38,42] (row 4699 54 [1,3,15] .nil (leaf 6121 38 [1,7,11,19,33,35,37])) (row 9011 43 [6,18] (row 8191 51 [1,5,7,37,41] (leaf 7103 35 [2,4,34]) .nil) (row 9017 51 [2,4,10,16,46] .nil (leaf 9397 41 [1,9])))))) B0)
private def B2 : Cache := (row 1048573 49 [11,23] (row 581561 41 [] (row 524287 49 [1,5,29] (row 499423 42 [7] .nil (leaf 524221 49 [19,27])) (row 576703 40 [23] .nil (leaf 577459 33 [13,23]))) (row 869111 47 [6,46] (row 783421 43 [3,19,25] (row 606097 43 [13,25] .nil (row 780161 37 [2,6,30] (row 667187 30 [4,6,20] (leaf 639781 36 [1,9,19]) .nil) .nil)) (row 786271 48 [11,17,25] (leaf 783487 38 [33]) (leaf 786431 28 []))) (row 909127 41 [21] (row 905797 42 [5] (leaf 902081 28 [2,22]) (leaf 905833 38 [3])) (row 1048447 45 [1,13,17] (row 1040257 34 [17] (leaf 909247 38 [9,29]) .nil) .nil)))) (row 1554607 42 [1] (row 1163263 49 [7] (row 1163051 44 [] (leaf 1108097 36 []) .nil) (row 1465201 43 [1,3,19,25,29,31,33,35] (row 1334303 42 [6,8,18,24] (row 1202743 36 [3,27,35] .nil (leaf 1279561 35 [1,15,31,35])) (leaf 1334479 36 [3,5,9,13,27,35])) .nil)) (row 1744541 44 [10,34] (row 1572607 45 [13] (leaf 1566847 42 []) (row 1738151 42 [22] (leaf 1572861 26 [1,9,11,19,25]) .nil)) (row 2080387 43 [5,13,41] (row 1972877 37 [8] .nil (leaf 1982089 35 [])) (row 2096893 43 [] .nil (row 2405791 38 [1,9,13,25,33] .nil (leaf 2559121 26 [5,13,21])))))))
private def B3 : Cache := (row 4849627 39 [17,33] (row 4034291 31 [10] (row 3120517 42 [1,41] (row 2930401 34 [27] (leaf 2690047 36 [1]) (row 3109087 38 [] .nil (leaf 3109213 26 []))) (row 3995647 43 [37] (row 3528949 35 [35] (row 3145341 23 [1,7,18,21] (leaf 3120643 28 []) (leaf 3489789 16 [3,9,16])) (row 3623299 28 [13,17,19] (leaf 3608323 26 []) .nil)) .nil)) (row 4613393 40 [4,20] (leaf 4194271 49 [3,15]) (row 4811581 37 [1,5,23,25] (row 4811263 38 [] (leaf 4700351 26 [2,18]) .nil) (leaf 4811647 39 [])))) (row 6267367 35 [5] (row 6152191 42 [3,5,11,17,23,27] (row 5380093 38 [19] (row 5125277 35 [18] .nil (leaf 5337851 35 [26])) (leaf 6151441 35 [3])) (leaf 6241033 46 [])) (row 9192991 38 [7,9,15,17] (row 7273087 41 [] (row 6952817 32 [20] (row 6771767 35 [10,16,18] (leaf 6291437 30 [6,10,18]) .nil) (row 7216267 31 [13] (row 7057147 28 [] .nil (leaf 7057861 19 [19])) (leaf 7246663 26 []))) (row 9167749 36 [1,11,13,33] (leaf 7928863 37 [19]) .nil)) (row 9306041 41 [2] (row 9233407 41 [29] (leaf 9228287 34 [16,18,26,30]) (leaf 9239899 32 [3,15])) (leaf 9621943 33 [])))))
private def B4 : Cache := (row 16777183 47 [] (row 12302131 45 [] (row 11720857 30 [5,29] (row 9623167 47 [13] .nil (row 10674353 32 [2,30] (leaf 9698107 30 [1,5,29]) (row 10675831 39 [1,3,5,21,25] (leaf 10674991 30 [9]) .nil))) (row 11984993 42 [10] (leaf 11721607 31 [25]) .nil)) (row 12534271 45 [13,17,25,37] (leaf 12436729 26 [15,23]) (row 16646017 38 [1,9] (row 14493307 29 [] (row 14113543 34 [7,15] (row 13543463 20 [8,10,12,18] (leaf 12535807 26 [9]) .nil) .nil) (row 15980641 29 [9,13,15,25] .nil (leaf 16137661 37 [5]))) .nil))) (row 25161727 37 [] (row 18478651 26 [3,9,25] (row 18385231 34 [9,21] (row 17730617 37 [4,24,36] (leaf 17592167 32 [4,8,26]) (row 18335497 32 [] (leaf 18333547 29 []) .nil)) (row 18452821 33 [31,33] .nil (row 18466303 33 [3] (leaf 18456573 18 []) .nil))) (row 21336661 31 [7,11] (row 19398619 36 [13] (row 18609881 32 [6] .nil (row 19396213 31 [] (leaf 19396177 32 [5]) .nil)) .nil) (row 23882191 40 [5,11,35] (row 21351661 27 [9,15] (leaf 21338011 25 [1]) (leaf 21352129 21 [1,17])) .nil))) (row 31959331 38 [1,5,11,13,15,19,21,33] (row 28985503 36 [] (row 27811481 32 [] (leaf 27086317 27 [1]) (row 28230841 27 [15,21] (leaf 27918311 26 []) (leaf 28865957 31 [2]))) (row 29092351 35 [5] (row 29092027 35 [9,29] (leaf 28986577 26 [5]) .nil) (leaf 31715329 25 []))) (row 33292033 39 [23] (row 32157107 29 [] .nil (leaf 33288097 27 [])) .nil))))
private def B5 : Cache := (row 9623161 37 [3,7,13] B3 B4)
private def B6 : Cache := (row 2668961 35 [22] B2 B5)
private def B7 : Cache := (row 452917 44 [1] B1 B6)
private def B8 : Cache := (row 49217527 40 [1] (row 37224377 39 [16,26] (row 33554167 42 [5] .nil (row 37219691 33 [6,30] (row 35459033 34 [14,34] .nil (leaf 36959743 36 [])) (leaf 37224163 38 [3,15]))) (row 42703327 27 [] (row 38797201 41 [3,7] (row 38792539 33 [1,9,15] (row 37602813 21 [3,19] .nil (leaf 38489509 19 [15])) .nil) (row 42672571 28 [17] (row 40945913 33 [] .nil (leaf 40999589 22 [])) (row 42697411 37 [17] .nil (leaf 42699967 31 [])))) (row 47762431 32 [17,27] (row 43040731 40 [1,9,33] (leaf 43032887 37 [16,34]) .nil) (row 47938021 36 [1] .nil (leaf 49211527 44 []))))) (row 64548017 33 [10,30] (row 57973339 34 [] (row 54212437 28 [13] (row 50138623 33 [] (row 49930303 42 [] (leaf 49747297 28 [13]) .nil) (row 50317313 33 [] .nil (row 54172633 28 [3] (leaf 50331549 16 [1,16]) .nil))) (row 55825241 40 [14,30] (row 55622891 36 [] (row 55429861 27 [11] (leaf 55391431 26 [9]) .nil) (row 55623103 28 [] .nil (leaf 55627577 32 [2,12,14,22]))) (row 57520459 37 [9,11,15,21,35] (leaf 56460931 27 []) .nil))) (row 63926143 44 [7] (row 63426721 26 [] (leaf 58186459 30 [1,9,21]) (leaf 63918661 31 [9,13])) (row 64311587 36 [] .nil (leaf 64314143 23 [4,6])))) (row 67108351 44 [3,15] (row 66576067 34 [5] (leaf 66572383 35 [35]) (leaf 66584449 42 [23])) (row 73814287 40 [1] (row 73340041 27 [1] (row 73337293 21 [] (leaf 70366717 20 [5]) .nil) (leaf 73543177 31 [29])) (leaf 73919191 34 [3,7,27])))))
private def B9 : Cache := (row 104029271 29 [14] (row 98435053 43 [] (row 75196463 39 [14,18,28,36] (leaf 74448683 38 [4,8,34]) (row 86081461 40 [9,11,21,23,33,35] (row 76985287 37 [37] (row 76974319 32 [3] (leaf 76970827 21 []) .nil) (row 77585077 28 [25] (leaf 77585041 33 [9]) (row 85395391 34 [9,27] (leaf 85394753 24 []) .nil))) (row 98434321 32 [7,27,31] (row 95876041 36 [9] (leaf 95873801 33 []) .nil) .nil))) (row 100628483 39 [14,18,20,26] (row 100278271 42 [9,19,25] (row 99856417 38 [33] (leaf 99494467 29 []) (leaf 100266031 25 [])) .nil) (row 100646911 36 [7,31] .nil (leaf 100663097 24 [8,12])))) (row 141845503 33 [] (row 116372917 34 [21] (row 111655097 34 [10,20,22,32,34] (row 111246137 34 [6,10,22,30] (row 108424837 24 [1,9,21] (leaf 108347521 28 []) (row 110377097 30 [22] .nil (leaf 110856521 21 [14,18]))) .nil) (row 115459129 33 [] (row 115036219 30 [9,11,15,27] (row 112907593 21 [] (leaf 111673343 22 [2]) .nil) (leaf 115040791 23 [5])) (leaf 115463827 25 []))) (row 133168771 39 [11] (row 127860223 38 [7,19] (leaf 127836937 37 []) (leaf 133152769 25 [5,11,23,25])) (row 140728319 25 [24] (leaf 140634677 28 [2,4,14,22,28]) .nil))) (row 148897663 41 [31] (row 147730423 32 [] (row 147628573 38 [] (row 146678131 30 [5,19,29] .nil (leaf 147609191 22 [10])) (leaf 147707477 37 [14,28])) (row 147829207 26 [5] (leaf 147734401 41 [5,13,21]) (row 148879403 31 [8,10,22] (leaf 147838939 32 [27]) .nil))) (row 153976831 38 [19] (row 153933463 31 [11,15] (row 150386783 29 [20] .nil (leaf 150411263 26 [4,6])) (leaf 153970591 33 [3,31])) (row 170695541 32 [] (row 155188027 39 [] (leaf 155170303 30 [7]) .nil) (row 186080527 27 [] (leaf 170811161 30 [14]) .nil))))))
private def B10 : Cache := (row 74439737 36 [2,10] B8 B9)
private def B11 : Cache := (row 465420811 25 [1,3] (row 393739537 37 [25] (row 341626937 25 [14] (row 327550903 29 [] (row 310377607 38 [] (leaf 310339423 30 [19]) .nil) (row 341599673 30 [4,10] (row 341581567 28 [1] (leaf 340140667 23 []) .nil) (leaf 341622251 25 [18]))) (row 375066673 29 [3,7,15] (row 341636059 29 [13] (leaf 341635969 25 [9,15]) (row 344323517 25 [2,8,22] .nil (leaf 372160927 22 [5]))) (row 383479597 24 [9] (row 382074967 30 [] (leaf 375067423 24 [7]) .nil) (leaf 393689971 29 [9,21])))) (row 436805561 34 [] (row 402497551 38 [5,11,31] (leaf 401023261 27 []) (leaf 433699459 26 [9,15])) (row 455262133 36 [] (row 455178847 28 [17] (row 443444741 29 [] (leaf 443113343 29 [4,16,20]) (row 444983057 27 [2,10] .nil (leaf 446693371 27 [5,9,21]))) .nil) (row 463768027 33 [25] (row 460071433 29 [19] .nil (leaf 461836883 25 [6,20])) (leaf 465400591 25 [15]))))) (row 536866807 41 [17] (row 511442941 40 [39] (row 507447169 26 [3] (leaf 505056511 24 [7,23]) .nil) (row 532672417 30 [] (row 516389177 35 [2,14,16,18,22] .nil (leaf 532610821 36 [5,13,17])) .nil)) (row 590938111 39 [1,5,7,31,37] (row 588349171 25 [5] (row 567379741 32 [9,15,29] (row 562897669 33 [9,21,25] .nil (leaf 562949273 29 [14,18,22,24,26])) (row 585900911 27 [14,22,26] .nil (leaf 586682737 28 [9]))) (leaf 590489521 26 [3,7])) (row 615807571 23 [1] (row 615778171 22 [] (row 601522651 27 [9] (leaf 591353527 28 [9]) (leaf 601565561 23 [10])) (leaf 615794551 29 [5,13])) (row 615902629 28 [3] .nil (leaf 620677663 26 [3]))))))
private def B12 : Cache := (row 307945471 35 [7,17] (row 230918221 30 [27] (row 200519821 39 [11,15,31,37] (row 196870111 38 [9,15] (row 196845361 28 [9,25] (leaf 191045287 28 [9]) .nil) (row 199721089 33 [5,31] (leaf 198989569 32 [7,9]) .nil)) (row 200555743 37 [3] (row 200548351 42 [19,27] (leaf 200523871 27 [7,15,25]) .nil) (row 221556707 36 [2,16,26] (row 208058471 24 [] (leaf 201261061 22 [17,19]) (leaf 220745177 24 [])) (leaf 227631067 29 [1])))) (row 283690937 29 [8,16] (row 255721471 39 [1,33] (row 255658267 28 [] (row 250555379 25 [8] (row 230926847 23 [2] (leaf 230921513 22 [6]) (leaf 231892579 20 [])) .nil) (leaf 255719521 29 [13])) (row 281472721 27 [1,5,21] (leaf 266305411 24 [1,17,19]) (row 283689871 24 [1,3,7] (leaf 281474671 26 [21,25]) .nil))) (row 297793303 30 [3] (row 295460863 28 [] (row 293367931 26 [13] (leaf 293302351 28 [7,9,17]) (row 294174961 26 [] .nil (leaf 295305161 23 []))) (row 297793241 36 [2] (leaf 297758947 28 [5]) .nil)) (row 300773611 38 [] .nil (row 307907881 33 [5,7] (row 307848133 27 [] (leaf 300822503 28 [18]) .nil) .nil))))) B11)
private def B13 : Cache := (row 873451301 29 [] (row 787478323 36 [3] (row 683244857 27 [2] (row 682754377 23 [5] (row 655208377 27 [] (row 652702361 21 [10] (leaf 650910179 21 [12]) .nil) (row 680253547 26 [5] .nil (leaf 680280583 28 []))) (row 683244431 29 [] (row 683163133 34 [19] (leaf 683157953 19 [10]) .nil) .nil)) (row 781328257 33 [] (row 683271811 27 [7] (row 683253211 24 [9,11] .nil (leaf 683253247 31 [])) (row 764230111 30 [17] (leaf 695545861 22 []) .nil)) (leaf 787383697 26 [1,13,21]))) (row 802193407 32 [] (row 802120057 28 [] (leaf 795955609 22 []) .nil) (row 805169153 34 [2] (leaf 802224127 29 []) (row 850934503 31 [19,23,31] (row 832234097 22 [] (leaf 832180847 22 [4,16]) .nil) .nil)))) (row 1073602561 29 [1,21,29] (row 923682049 31 [7,9,25] (row 886226827 30 [] (row 873610513 38 [3,7] .nil (leaf 883641067 23 [])) (row 889933241 33 [14] (leaf 886805347 24 [17]) (row 893241343 35 [19] .nil (row 920290621 29 [13,23] (leaf 920265271 27 [3,7,13,27]) .nil)))) (row 1002061553 25 [] (row 930955231 40 [3,25] (row 930784801 23 [1,21] (leaf 927570463 28 []) .nil) (leaf 930983899 30 [3,21])) (row 1022698591 31 [7,11] .nil (leaf 1022883937 33 [21])))) (row 1176702097 32 [9,17] (row 1073733343 38 [15] .nil (row 1167509857 21 [5] (leaf 1134625511 22 []) (leaf 1173349867 22 []))) (row 1181027857 35 [9] (leaf 1176702847 31 []) (row 1181876221 36 [11] (row 1181867207 28 [6] (leaf 1181723761 31 [19,23]) .nil) .nil)))))
private def B14 : Cache := (row 1574961151 40 [7,31] (row 1241286619 41 [1] (row 1191179993 31 [10] (row 1191178927 32 [] (leaf 1191172963 31 []) .nil) (row 1231764727 29 [] (row 1231764607 25 [] (row 1231539961 27 [17,19,25] .nil (leaf 1231659589 20 [7,17])) .nil) (row 1231805221 31 [1] (leaf 1231764991 32 [13,27]) .nil))) (row 1522094111 23 [14,18] (row 1310150291 20 [] (row 1241504179 27 [] .nil (row 1305351401 24 [] (leaf 1301820287 24 [2]) .nil)) (row 1377301949 23 [4] (leaf 1377294031 27 [13]) (row 1488548839 17 [] .nil (leaf 1488644089 22 [13])))) (row 1534072961 27 [14] (row 1528346689 27 [] .nil (row 1534014721 23 [11,13] (leaf 1528454371 25 [19]) .nil)) (row 1562370637 27 [9,13,21] .nil (row 1574766643 23 [3] (leaf 1562457823 18 []) (leaf 1574767393 30 [3,11])))))) (row 1610283007 30 [] (row 1604452351 40 [17,31] (row 1604440111 27 [1] (row 1591852417 30 [] .nil (leaf 1604142187 24 [9])) (leaf 1604445943 35 [19])) (leaf 1610147873 26 [22])) (row 1786482617 31 [20,30] (row 1773706777 29 [] (row 1695635561 30 [] .nil (leaf 1767209947 21 [5])) (leaf 1786409983 28 [19])) (row 1821048499 32 [3,17] (leaf 1806749041 29 [5,11,29]) (row 1855129051 20 [9,19] (leaf 1847421211 35 [15,27]) (row 2045520097 31 [13,21,29] (leaf 1861569601 24 [3]) .nil))))))
private def B15 : Cache := (row 1182495247 30 [1,21] B13 B14)
private def B16 : Cache := (row 620755771 37 [5,7,17,27,37] B12 B15)
private def B17 : Cache := (row 187544977 27 [] B10 B16)
private def B18 : Cache := (row 3710296027 31 [9] (row 3068156257 23 [1] (row 2483008987 31 [] (row 2463610441 25 [5,23] (row 2463178171 25 [3,7,13,19,23] (row 2382346423 33 [] .nil (leaf 2462768683 27 [])) (leaf 2463217303 31 [31])) (row 2482573237 37 [9] (leaf 2463624613 29 [7]) .nil)) (row 2754601271 29 [22] (row 2731128619 35 [] (leaf 2624141753 26 [24]) (leaf 2732979427 34 [17,25])) (row 3000730897 24 [1,13] (leaf 2977082071 21 []) (row 3056918497 24 [13] (leaf 3033038257 24 [21]) (leaf 3067955489 22 []))))) (row 3403599491 25 [] (row 3220545541 27 [5] (row 3195539329 29 [27,29] (row 3149897521 29 [23] (leaf 3124724893 20 [3]) .nil) (row 3208880221 24 [1] (leaf 3208749151 26 [1,11,19,25]) .nil)) (row 3220695041 28 [26] (leaf 3220676611 30 [1,9,19,29]) (leaf 3391132601 23 [14]))) (row 3613497331 25 [3] (row 3545051513 30 [16] (leaf 3494444417 27 []) (row 3547413517 31 [21] .nil (leaf 3559842233 23 [4,14,16]))) (row 3642096961 28 [1,13,21] (leaf 3642069877 25 []) (row 3681158881 27 [1] .nil (leaf 3681173857 26 [])))))) (row 4261412863 36 [] (row 4091543551 39 [5,17,21,35] (row 4090766377 28 [5,17] (row 3723935707 26 [9] .nil (leaf 4058835037 20 [])) (row 4090773793 27 [7] .nil (leaf 4090777987 25 []))) (row 4260632449 36 [29,31] (row 4131238589 21 [] (leaf 4116107069 20 []) .nil) (leaf 4261379209 29 [1,11,27]))) (row 4764692921 31 [] (row 4706811391 27 [] (row 4538224931 22 [] (row 4294434817 29 [] (leaf 4294148101 26 [5,13]) .nil) (row 4538756153 32 [14,26] .nil (leaf 4687015783 36 [3]))) (row 4727468701 31 [11,21] (row 4726639193 29 [] .nil (leaf 4727337757 25 [9])) (row 4727500831 36 [3,9,11,23] (leaf 4727495879 26 [20]) (row 4729966669 18 [] .nil (leaf 4730828251 18 [13]))))) (row 4966041727 31 [] (row 4927244527 34 [] (row 4812555203 21 [] .nil (leaf 4927089961 25 [1,15])) (leaf 4965146623 29 [19])) (row 5248283611 27 [9,23] (row 5240814377 31 [2,4] .nil (leaf 5248262561 24 [])) (row 5462257201 29 [3,21,27] (leaf 5338948873 27 [3,7,11,27]) .nil))))))
private def B19 : Cache := (row 2382345857 36 [4,32] (row 2147483647 40 [] (row 2147074051 28 [1,25] (row 2045765923 34 [11] (leaf 2045763583 30 [15,23]) (row 2130702241 37 [21,31] (row 2057970713 23 [8] .nil (row 2058054811 23 [] .nil (leaf 2130434143 26 []))) .nil)) (row 2147477503 39 [15] (leaf 2147205121 22 [7]) .nil)) (row 2381928377 33 [10] (row 2346403201 25 [3,9] (row 2269526113 32 [19,31] (row 2269112501 25 [14] (leaf 2251637497 30 []) .nil) (leaf 2343508267 24 [1])) (row 2364990457 25 [] (row 2363734343 30 [24] (row 2363454887 19 [4] (leaf 2363303251 22 [7]) .nil) .nil) (leaf 2365267291 27 [15]))) (leaf 2382060223 23 [3,23]))) B18)
private def B20 : Cache := (row 7119757241 30 [10] (row 6417809407 33 [33] (row 6250625929 30 [1,7,25] (row 5509213531 34 [13] (row 5466172837 27 [17] (leaf 5466025651 26 []) .nil) (row 6088128667 28 [1,13] (leaf 5564310971 24 [6,22]) (leaf 6136312513 28 []))) (row 6416617891 30 [27] (leaf 6299826583 32 []) (row 6417797167 26 [] (row 6417760441 26 [5,7,19] (leaf 6417001411 20 []) .nil) .nil))) (row 6807198911 24 [] (row 6441383939 33 [] (row 6440345761 23 [5,11,13] (leaf 6440329381 17 [13]) (row 6441353221 26 [3,9,19] (leaf 6440609921 25 [6]) .nil)) .nil) (row 6988888763 29 [12] (row 6988884103 32 [] (leaf 6988836791 24 [2]) .nil) (leaf 7089805607 31 [])))) (row 7284194107 33 [25] (row 7145930681 27 [22,26] (row 7145924609 25 [] (leaf 7144622293 24 []) .nil) (row 7226998417 27 [13] (leaf 7226993911 23 []) (leaf 7284193921 22 []))) (row 7447871191 24 [3,5,7] (row 7420288987 26 [] (row 7388336399 17 [] (leaf 7362317761 28 [1,11,17]) (leaf 7419233377 21 [13,17])) (row 7447585291 20 [19] (leaf 7446659257 17 []) (leaf 7447641847 29 [1,9]))) (row 8181517147 26 [] (row 8118620161 24 [] (row 8117669947 23 [] (leaf 7698163427 17 [8,16]) .nil) (leaf 8181048163 23 [])) (leaf 8182546303 35 [])))))
private def B21 : Cache := (row 9625141121 20 [10] (row 9000603721 21 [9,17] (row 8588345347 28 [] (row 8522760577 29 [] (row 8183022721 28 [] .nil (leaf 8197598159 25 [])) (leaf 8522760703 33 [])) (row 8588877823 28 [] (leaf 8588861443 30 []) .nil)) (row 9454982741 31 [] (row 9078075833 27 [] (row 9076422527 23 [12,18] (leaf 9000729743 23 [4]) .nil) (row 9413237521 28 [9] (row 9374414449 33 [11,17,29] .nil (leaf 9385656439 27 [5,9,11])) (leaf 9413238271 24 [3]))) (row 9461694427 28 [5,21] (row 9461622277 23 [1] .nil (leaf 9461656447 25 [17,25])) (leaf 9528287233 28 [15])))) (row 12599664433 27 [19,23] (row 11018436607 35 [21,25] (row 10838776213 20 [] (row 9854048851 19 [1,17,19] (row 9852925591 27 [7,15,21,25] (leaf 9851685253 25 [11]) .nil) (row 10481628683 22 [2] .nil (leaf 10496564669 17 []))) (row 10932355001 30 [] (row 10931911961 27 [14] .nil (leaf 10932051931 20 [])) (leaf 11018352211 22 []))) (row 12226851547 23 [13] (row 12002924641 20 [1,17] (leaf 11128623607 26 [1]) (leaf 12176257207 29 [])) (row 12501251731 28 [] (leaf 12227881609 23 [3,15]) (row 12599593087 32 [] (leaf 12501251857 32 [5]) .nil)))) (row 12834043777 27 [9,21] (row 12735340417 29 [] (leaf 12599687167 30 [29]) (row 12833219401 22 [15] (row 12782157697 24 [13] (leaf 12779817341 20 []) .nil) .nil)) (row 12835582093 30 [] (row 12835070047 27 [] .nil (leaf 12835389817 24 [21])) (row 12879921631 33 [7,9,13,17,21] (leaf 12879905251 31 [7,11]) .nil)))))
private def B22 : Cache := (row 8182547209 28 [] B20 B21)
private def B23 : Cache := (row 17176674313 30 [11] (row 14238932921 26 [2,10] (row 12882804607 31 [5] (leaf 12882796543 33 [11]) (row 13977777881 28 [26] .nil (row 14236907291 28 [6] (leaf 14188745089 18 []) .nil))) (row 16365078811 30 [9,23] (row 14892409387 24 [1] (row 14568362869 23 [11] (row 14239502383 25 [] (leaf 14239457753 22 [2]) .nil) (row 14568387991 25 [] .nil (leaf 14724635521 23 []))) (row 16363112329 23 [5,21] (leaf 14895517957 22 []) .nil)) (row 16366174207 40 [1] (leaf 16366108543 24 []) (row 17042530303 26 [] (leaf 16395966337 19 []) .nil)))) (row 18910019551 28 [3,11,15] (row 18748828771 24 [1] (row 18156224441 30 [6] (row 18155045641 25 [1] (row 18001453343 18 [] .nil (leaf 18014378881 18 [7])) .nil) .nil) (row 18907078807 25 [17] (row 18896456977 27 [1] (leaf 18774798817 26 []) .nil) (row 18910003201 32 [] (row 18909744241 22 [13] (leaf 18909459229 23 [3,19,21]) .nil) .nil))) (row 19055411203 35 [3,27] (leaf 18923388817 31 [29]) (row 19249437391 20 [3,13] (row 19058862847 28 [13] .nil (leaf 19248700351 22 [1,3,7,19])) (row 19708472617 27 [25] (row 19250282287 27 [5,13,25] .nil (leaf 19708239871 24 [5])) (leaf 19708879429 22 [1]))))))
private def B24 : Cache := (row 25764487183 27 [] (row 25194763537 34 [] (row 22036854271 29 [11,15,19] (row 21768112753 27 [15] (row 20824466921 21 [10] (leaf 19864184671 29 [9,25]) (row 21354926381 22 [] (leaf 20829123101 19 []) .nil)) (row 21864710107 25 [1,25] (row 21864128441 21 [] (row 21861459551 20 [] (leaf 21861201559 19 []) .nil) .nil) (leaf 22036810097 23 [22]))) (row 24545259521 24 [] (row 24453781129 27 [] (leaf 24001457581 20 [15]) (leaf 24454362721 30 [1,3,15,19])) (row 25002504097 24 [21] (row 25002316783 24 [19] (leaf 25002186463 17 []) .nil) .nil))) (row 25666520707 22 [1,9] (row 25199179417 31 [1,29] .nil (leaf 25469640577 24 [5,17])) (row 25760875267 31 [29] (leaf 25670115613 26 []) .nil))) (row 32726354431 32 [1,7] (row 29555588609 26 [8] (row 28276514107 19 [] (row 25765406753 28 [] .nil (row 27955346413 17 [7] .nil (leaf 27955507127 22 [22]))) (row 28582535173 25 [] (row 28477841503 20 [] (leaf 28472651531 17 []) (leaf 28577326121 23 [])) (leaf 29136697951 22 []))) (row 29790568447 28 [1,5] (row 29681156059 26 [15] (row 29557542083 17 [4] (leaf 29556713161 22 [3]) (leaf 29558833151 26 [])) (leaf 29682292699 24 [3,15])) (row 32476626817 26 [25] (leaf 32323588981 22 [5,11]) (leaf 32726209051 17 [3])))) (row 33049911299 22 [] (row 32732348413 39 [19] (row 32732284033 29 [] (leaf 32728344577 17 [5,13]) .nil) (row 32927529917 18 [] (leaf 32790392599 18 [3]) .nil)) (row 36312448811 27 [] (leaf 34355273761 17 []) (row 37819749481 23 [5] (row 37497657553 26 [] .nil (leaf 37818882391 24 [7])) (row 37839847867 18 [] (leaf 37820006647 27 []) .nil))))))
private def B25 : Cache := (row 19864071859 31 [7,25] B23 B24)
private def B26 : Cache := (row 12882255877 29 [17] B22 B25)
private def B27 : Cache := (row 5465955377 28 [4,10,14] B19 B26)
private def B28 : Cache := (row 58898539429 24 [13,21] (row 51117188977 19 [5] (row 44515690117 18 [1] (row 39728133691 25 [] (row 38498997637 20 [13] (leaf 38198248597 20 [17]) (row 39416907643 22 [11] (leaf 39412200577 17 [13]) (leaf 39417020287 26 [1,25]))) (row 44073620299 21 [] (row 43729420177 24 [] .nil (leaf 44065659907 22 [1,21])) (leaf 44073659741 18 []))) (row 49998459583 17 [] (row 48906996121 20 [] (row 48002898781 20 [] .nil (leaf 48008533393 22 [19])) (row 49088532991 27 [7] (leaf 48910714927 22 []) (leaf 49995859633 21 []))) (row 50398371601 26 [9,17] (row 50392596481 25 [1,15] (leaf 50004921199 22 []) .nil) .nil))) (row 54260337881 23 [] (row 51342474751 35 [5,31,35] (row 51341853049 25 [] (row 51335389867 19 [1,5] .nil (leaf 51336003097 18 [])) (row 51342071311 29 [21] .nil (leaf 51342344191 24 [5,15,19]))) (leaf 51522757903 22 [])) (row 57815950537 20 [] (row 56955731897 25 [2] (leaf 55910960933 21 []) (row 56957913017 22 [4,14] .nil (leaf 57167009863 17 []))) (leaf 58273562587 31 [])))) (row 65459987497 19 [] (row 65452693507 22 [1,5,13] (row 59364736987 30 [25] (leaf 59115114881 21 [6]) (row 64953253507 27 [] (row 64141268509 17 [1,9] .nil (leaf 64952756383 23 [])) .nil)) (row 65452707937 26 [1] .nil (row 65459872033 23 [] (row 65452708861 25 [7] .nil (leaf 65452709887 26 [])) .nil))) (row 68706353251 24 [] (row 68182084489 28 [25] (row 66097169371 23 [] (row 66097144837 17 [] (leaf 65464179817 25 []) .nil) .nil) .nil) (row 75094344667 17 [1] (row 68718952447 34 [] (leaf 68718821377 25 [9]) (leaf 72611599961 25 [])) (row 75571990733 24 [] (row 75308970031 21 [1,7,11,17] (leaf 75095374729 17 []) .nil) (row 75585830161 26 [3] .nil (row 75693339151 21 [1,5] (leaf 75640078207 21 [17]) .nil)))))))
private def B29 : Cache := (row 102665738827 21 [17] (row 79456894939 35 [3] (row 79456667611 30 [11,13,17] (row 78832934911 30 [1,17,19] (row 78818508361 21 [] (leaf 76396472623 17 []) (leaf 78819589507 25 [1])) (row 78835982917 30 [17] (leaf 78832984063 31 [7,31]) (leaf 79441739887 21 [9]))) (leaf 79456738687 29 [21])) (row 88131349949 26 [] (row 87455287097 18 [8] (row 83972466181 24 [] (leaf 83545902137 24 []) (leaf 87455286031 30 [1,5])) (row 88131303433 18 [] (leaf 87458170691 25 []) .nil)) (row 98177042437 20 [] (row 96017244937 22 [9] (leaf 88146817651 20 []) (row 97814796769 19 [11,15] (leaf 96023395177 21 [13]) .nil)) (row 100797496831 35 [] (leaf 100779040771 25 [15,17]) (row 101878562689 17 [17] .nil (leaf 102234361573 17 [])))))) (row 113916116921 27 [] (row 111822144913 26 [3] (row 103057432741 22 [] (row 102680748031 32 [] (leaf 102679948351 17 [13]) (leaf 102683608171 19 [])) (row 103062235169 20 [] (leaf 103058112511 28 [3,11,15,23]) (leaf 110948535151 25 [7]))) (row 111822241721 30 [14] (leaf 111822145663 26 [15]) (row 113914855801 24 [] (leaf 113511068809 17 [7]) .nil))) (row 130929393631 26 [1,11,19] (row 129882704803 22 [7] (row 115636600081 20 [] (row 114330093497 24 [14] .nil (leaf 115631913841 23 [17])) (row 117791786041 20 [3] (leaf 116546208277 18 []) (row 117797187247 23 [1] .nil (leaf 129294443429 20 [])))) (row 130905415873 24 [11] (leaf 130904261953 19 []) (row 130928392801 24 [11,21] .nil (leaf 130928619649 21 [])))) (row 137421905953 17 [] (row 136364134561 25 [9,17] (row 132194265103 17 [] (leaf 131710056733 24 [3,7,23]) .nil) (leaf 137421389857 20 [1])) (row 137437872127 32 [13] (row 137437511683 26 [3] (leaf 137422045183 27 [3]) .nil) (row 146708299313 26 [] (leaf 145249380533 21 [4]) (row 150198294937 23 [5] (leaf 150169664401 17 [13]) .nil)))))))
private def B30 : Cache := (row 76235067353 22 [] B28 B29)
private def B31 : Cache := (row 192046824721 23 [7] (row 152471338937 28 [] (row 152470902713 30 [2,8,14,24] (row 151279723729 20 [1] (row 151252440067 21 [1] (row 151165485061 20 [11] (leaf 150617362993 20 []) .nil) .nil) (row 152443289623 26 [] (row 151387111387 34 [13,17] (leaf 151280156407 24 []) .nil) (row 152470173187 30 [5,21] (leaf 152470044673 22 [7]) .nil))) .nil) (row 157672275931 24 [] (row 157643400613 23 [3,19] (leaf 157637098627 23 []) (row 157665869821 25 [23] (leaf 157655188651 17 [3,15]) .nil)) (row 176293638077 24 [8,14,24] (row 174917530747 25 [] (row 174885650141 17 [] (leaf 158913486847 27 []) .nil) (leaf 176262699827 21 [])) (row 178057944929 20 [20] .nil (leaf 192011644267 17 [13]))))) (row 206087127041 25 [2,22] (row 203765448577 24 [] (row 201595027327 31 [] (row 200018445469 19 [9] (row 196326170333 25 [6] (leaf 194820092773 17 []) .nil) (leaf 200020066177 31 [])) .nil) (row 205343261731 19 [1,7,13,15] (row 204512958719 26 [8] .nil (leaf 205323893251 31 [11,25,29])) (leaf 205369497103 25 []))) (row 237458948059 28 [3,5] (row 206123247881 24 [18] (row 206116487167 31 [9] (leaf 206099705857 18 []) .nil) (row 226874067841 20 [1,5,11] (row 223644483583 26 [3,7,23] (leaf 221895907039 19 []) (leaf 226043036767 25 [])) (row 235556554903 25 [3,19] (row 228668033309 17 [] .nil (leaf 233093582857 20 [])) (leaf 236444748619 17 [15])))) (row 261840986401 21 [17] (leaf 261808024483 19 [7,11]) (row 261841495081 20 [] .nil (row 261858787327 29 [] (leaf 261858787261 27 []) .nil))))))
private def B32 : Cache := (row 410664581167 24 [1,13] (row 274842779647 28 [] (row 274827034723 29 [] (row 272730423169 30 [25] (leaf 272729643007 27 [13]) .nil) (leaf 274842517603 18 [])) (row 315342141349 18 [17] (row 302560313273 22 [] (row 302357885761 20 [11] (row 302343268361 25 [] (row 300353776357 18 [1] (leaf 288018742369 17 [7,17]) .nil) .nil) (row 302504903879 26 [] .nil (leaf 302557995721 22 [15]))) (row 315286801099 19 [] (row 308001561089 21 [] (leaf 304904028193 17 [7]) (leaf 308004700207 18 [5])) (leaf 315293600119 17 []))) (row 392699073289 21 [17] (row 384093648691 30 [17] (row 317768777839 17 [15] .nil (leaf 352588962617 23 [])) (leaf 391258466083 19 [])) (row 403186972057 24 [9,13,21] (leaf 403140763657 22 [1]) .nil)))) (row 474811524643 19 [] (row 412232163493 31 [] (row 412174249987 19 [13] (row 410722217023 24 [11] (leaf 410685460993 20 [3]) (leaf 410736558247 29 [5])) .nil) (row 457338259669 22 [21] (row 447287687393 26 [2,4] (row 412246600193 17 [8] .nil (leaf 412249747423 32 [15])) (row 455664467897 26 [] (leaf 451839303361 17 [5]) .nil)) (row 472920618041 24 [] (row 466187584021 18 [1,7] .nil (leaf 466188425179 20 [])) .nil))) (row 549684503041 18 [7] (row 545356792573 19 [] (row 523588115209 19 [3,9] (row 476663472091 19 [9] (leaf 474916537441 19 [17]) (leaf 519626030977 27 [])) (row 523681473379 18 [11] (leaf 523679884369 26 []) (leaf 526840518077 19 [2]))) (leaf 549650809627 28 [])) (row 604686530579 17 [] (row 602447248657 22 [] (row 580960851839 17 [] (leaf 580960297249 17 [7,17]) .nil) (leaf 602471748007 24 [21])) (row 605548445659 27 [] (row 605437550083 22 [] (leaf 605116000967 22 [22]) .nil) (row 609772519637 17 [] (leaf 609769014103 17 []) (leaf 609883610851 21 [])))))))
private def B33 : Cache := (row 272729642881 28 [7,19] B31 B32)
private def B34 : Cache := (row 150611811601 23 [3] B30 B33)
private def B35 : Cache := (row 821295614047 23 [] (row 806232309787 19 [] (row 671780304317 22 [] (row 635536949581 23 [7,9] (row 615984238687 17 [] .nil (leaf 630573621121 22 [7])) (row 635655159511 31 [7,13,25] .nil (leaf 670824248593 17 [7]))) (row 768137943889 26 [19] (row 699670118437 27 [5] .nil (leaf 705050214511 23 [])) (leaf 782513489161 19 [3,19]))) (row 806373740593 28 [11] (leaf 806281519123 17 []) (row 815061794689 22 [1,13] (row 806379978751 29 [] .nil (leaf 815022259873 18 [])) (leaf 817908293443 28 [3])))) (row 911162050243 17 [3,15] (row 824314959877 30 [5,13] (row 821477513089 23 [7] (row 821439562327 20 [] (leaf 821320783363 17 [7]) (leaf 821473324591 21 [1,9])) .nil) (row 887589041971 18 [] (row 824497406209 21 [19] .nil (leaf 887588281081 25 [])) (row 894575374177 22 [] .nil (row 894577788857 18 [] .nil (leaf 907507988489 18 []))))) (row 932206250869 19 [19] (row 914678343809 23 [12] (leaf 911326328603 24 [2,18]) (row 914678554553 27 [4] .nil (row 924944984911 19 [] .nil (leaf 925092651589 19 [])))) (row 1047236592739 17 [17] (row 942376898167 23 [13] .nil (leaf 953286025771 20 [1])) (row 1047360034057 20 [1,17] .nil (leaf 1047435149311 28 [9]))))))
private def B36 : Cache := (row 1099301897731 22 [9,21] B35 (row 1261095986347 22 [13] (row 1209151835347 21 [1,5] (row 1201635192229 20 [3,13] (row 1099503239167 34 [] (leaf 1099373740291 18 [13]) (row 1201364005399 22 [9] (leaf 1161998368697 20 [6,12]) (leaf 1201509374209 17 [17]))) (row 1204943715601 25 [3] (row 1204894278487 23 [] .nil (leaf 1204943483773 26 [11])) .nil)) (row 1219620757633 19 [7] (row 1219543876223 24 [] (row 1210875113947 26 [1,25] (leaf 1209323855917 21 [1]) (leaf 1211096891281 22 [3])) .nil) (row 1222343747743 22 [3,11] (leaf 1219766173699 18 [17]) (leaf 1231968520193 23 [10])))) (row 1612464603193 26 [] (row 1536275872171 17 [5] (row 1410349101989 22 [] (row 1343560606007 22 [] (leaf 1271077497343 28 [23]) .nil) (leaf 1410356671489 17 [1,9])) (row 1570896996353 21 [] (leaf 1536371149087 17 []) .nil)) (row 1642879540831 22 [21] (row 1612760219647 27 [13] (leaf 1612760218897 27 []) (row 1642658357251 22 [] .nil (leaf 1642691543041 17 []))) (row 1648697049091 17 [5,11,17] (leaf 1642959192031 27 [1,11,15,17,21]) (row 1742713425991 17 [1,11,17] (leaf 1648919292421 29 [1,13]) .nil))))))
private def B37 : Cache := (row 2522649367747 17 [5] (row 2409788532493 17 [] (row 2094865778689 17 [7] (row 1822656292783 22 [] (leaf 1822655141761 17 [13]) (row 2094853752193 23 [15] (leaf 1899671565823 27 [23]) .nil)) (row 2323845826441 24 [1] (row 2323571184643 17 [] (leaf 2198745383689 17 [13]) .nil) (row 2402439557041 17 [5] (leaf 2323996737323 21 []) (leaf 2403270379759 22 [17])))) (row 2439092617603 20 [7] (row 2418303654313 24 [] .nil (leaf 2418647687263 29 [19])) (row 2522294468611 24 [7] (row 2463937396741 22 [] (leaf 2439238041859 17 [7]) (leaf 2522192251171 19 [1])) .nil))) (row 3645163687903 17 [15] (row 3272092468471 17 [] (row 3129958114057 22 [] (row 2522737126093 17 [] .nil (row 3072749205601 24 [5,21] (leaf 2798233780759 19 []) .nil)) (row 3130286526511 20 [15] (row 3130067229241 17 [] .nil (leaf 3130073481001 23 [1,11])) (leaf 3141793986563 17 []))) (row 3285303626083 17 [] (leaf 3285182537731 18 []) (row 3297972795401 18 [] (row 3285918384061 27 [3] (leaf 3285899042329 17 []) .nil) (leaf 3632346928801 17 [])))) (row 4188973416451 25 [7,17] (row 3768905160343 18 [7] (leaf 3729507382747 29 [9]) (leaf 3813184963969 22 [])) (row 4189740595297 22 [5] (leaf 4189727561731 20 []) (leaf 4214896326077 17 [4])))))
private def B38 : Cache := (row 7566979472603 18 [6,8,14] (row 5641439540669 19 [] (row 4878152096443 17 [3] (row 4840927998719 22 [] (row 4611680998997 19 [18] (leaf 4611375824161 17 [7]) (leaf 4647988316161 17 [7])) (row 4840955255809 17 [5,11] .nil (leaf 4844387564347 17 []))) (row 5084295580267 24 [5] (row 5044659629641 17 [] (leaf 4927874099201 19 [6]) (leaf 5045472978757 17 [17])) (row 5597134148803 17 [] (leaf 5596764231169 17 [9,17]) (leaf 5641423400381 19 [18])))) (row 6571786584487 24 [] (row 6260567515009 17 [17] (row 6260317331551 17 [9] (leaf 6145486169209 17 []) .nil) (row 6570766196737 18 [17] (leaf 6260573040781 17 []) .nil)) (row 7290596138521 17 [] (row 6595943926049 23 [4] .nil (leaf 7156622275001 22 [])) (row 7459016011099 20 [1] (leaf 7317412148561 17 []) (leaf 7539321597349 17 [9]))))) (row 8794415165467 23 [] (row 8377946816521 26 [9] (row 7626310025179 23 [7] (leaf 7625223700517 18 []) .nil) (row 8378880256849 21 [] .nil (leaf 8378911065409 17 [9]))) (row 10168600284751 19 [] (row 9856150792193 17 [4] (row 9674986350593 22 [] (leaf 8796067856383 24 []) (leaf 9756946591057 17 [])) (row 10090996786597 23 [] .nil (leaf 10091025657253 23 [7]))) (row 11194731591101 17 [] (row 11192681443523 17 [6,16] (leaf 10662127016731 20 [1,7]) .nil) (leaf 12518853448291 17 [])))))
private def B39 : Cache := (row 4397476016137 22 [17] B37 B38)
private def B40 : Cache := (row 1822322970197 17 [6] B36 B39)
private def B41 : Cache := (row 19363860044999 20 [] (row 16758962388991 23 [3,9,15,17] (row 13191954300929 19 [] (row 13141233424387 17 [] (row 12642114089959 17 [] (row 12520634638621 17 [] .nil (leaf 12566345183521 17 [5,9])) (row 13140730200067 18 [5] (leaf 12801282097537 22 []) .nil)) (row 13143569851663 22 [15] (row 13143036302167 19 [] (leaf 13142016719113 17 []) .nil) (row 13191354314797 23 [1] (leaf 13189828110337 17 []) .nil))) (row 14313246940217 22 [4] (row 13191966363649 18 [] .nil (leaf 13191992043521 19 [])) (row 14632186439683 17 [] (row 14520420069049 17 [1,13] (leaf 14467346848967 18 [2]) (leaf 14632186019911 17 [13])) (row 16757722745641 17 [9,11] (row 15250447249519 17 [13] (leaf 14634270588857 19 [4,10]) .nil) (leaf 16757756284201 17 [1]))))) (row 17588930746369 24 [3,13,15] (row 17588825891683 22 [] (leaf 17454580105471 17 [7]) .nil) (row 17592013553929 17 [9] (row 17590038552577 17 [] (leaf 17589988227073 17 []) .nil) (row 19363804644551 20 [14] (leaf 19275569336707 17 [5,17]) .nil)))) (row 26282533961731 26 [7] (row 20177536027267 17 [17] (row 19516276228129 23 [] (row 19512702003187 18 [] .nil (leaf 19512719465333 17 [])) .nil) (row 25804109578249 17 [] (row 24580364986921 17 [] (row 20177537992987 17 [9] .nil (leaf 22565695733797 17 [])) (row 25602568470529 24 [7] (leaf 25040587832401 17 [11]) (leaf 25799438614531 21 []))) (row 26176793870209 23 [3,7,17] (leaf 26173065134207 17 []) .nil))) (row 30387937719739 17 [15,17] (row 26287347322927 20 [] (row 26287272114223 23 [11] (leaf 26287028236801 17 [17]) (leaf 26287278852001 17 [3,11])) (row 29264371749077 17 [10] (row 29161251311887 17 [] (leaf 26383915426081 17 [5,11]) (leaf 29263181931523 17 [])) (leaf 29269706035201 17 [7]))) (row 34903034965921 17 [7] (row 33515777278729 19 [] (row 33515645735041 21 [] (leaf 33511653253123 17 []) (leaf 33515681389321 20 [13])) (leaf 34903033409821 17 [5])) (leaf 35177828976643 20 [7])))))
private def B42 : Cache := (row 52572547162207 17 [] (row 39032320966921 17 [] (row 39025480980481 23 [3] (row 39025207483517 17 [] (row 35184094183423 29 [] (leaf 35179957592419 17 [1,7,17]) (row 37183766688001 17 [] .nil (leaf 38727390183679 17 []))) (leaf 39025216755163 17 [])) .nil) (row 51608218632211 17 [9] (row 44768935993687 20 [] (row 39424576464769 17 [5,13,15,17] (leaf 39422998716421 24 [5,13]) (leaf 40357660178071 17 [7,13,17])) (row 49160729474419 17 [3,15] (leaf 45582835247141 17 [10]) .nil)) (row 52565032841089 17 [17] (row 52163954855983 17 [] (leaf 52154401808209 17 []) .nil) (leaf 52572396750943 17 [])))) (row 77116334527369 17 [] (row 57252928110601 17 [1,3,13,15] (row 52765669726213 19 [] (row 52758270974209 17 [13] (row 52758205466621 17 [] (leaf 52574245901449 17 [15]) .nil) .nil) (row 52767517903369 20 [9] (leaf 52765820690437 19 []) (leaf 52767867027457 17 []))) (row 69806204108803 20 [] (row 58311988597337 17 [8,10] (leaf 58082074058689 21 []) (leaf 67035700922401 17 [17])) (row 74362917548449 17 [11,15] (leaf 70368052118593 25 [7]) .nil))) (row 80724779243617 17 [1,9] (row 78065109041281 17 [11] (row 77455225897087 22 [5] (leaf 77399827482889 17 []) .nil) .nil) (row 103203887843611 17 [3,9] (row 89537815030637 17 [8] (leaf 85865428938481 17 []) (row 103197459256123 17 [7] (leaf 100537379002369 17 []) .nil)) (row 105130135896067 17 [] (leaf 104323648299103 17 [7]) (leaf 105148763087161 17 []))))))
private def B43 : Cache := (row 804298749117187 17 [] (row 268142885208067 17 [] (row 134071442866177 17 [] (row 134047112306689 18 [7] (row 117078827630593 17 [3] .nil (leaf 122021911573921 17 [])) .nil) (row 209375966260471 21 [] (row 154992016408687 17 [1] (leaf 140710607263777 17 [17]) (row 171730856713699 18 [9] .nil (leaf 206395475482627 17 []))) (row 234157507117441 17 [15] (leaf 233299856578561 17 [1,11]) (leaf 268094299684867 23 [])))) (row 562845750335521 21 [13,19,21] (row 422142898475041 17 [1] (row 309984032211277 17 [] (leaf 297417112568021 17 []) (leaf 322897156690777 17 [])) (row 536188599353353 17 [] (leaf 531999623889277 17 []) (leaf 536284648714369 17 [1]))) (row 594942649876483 19 [] (row 562944400171561 17 [] .nil (leaf 594834223972991 17 [])) (leaf 722102220440773 17 [])))) (row 2582724503053369 17 [17] (row 1651462897795699 19 [3,7] (row 1072502725435681 17 [] (row 844132838811649 17 [] (leaf 825731457286441 17 [15]) .nil) (row 1301583395995759 17 [9] (leaf 1125684824561929 17 [1]) (leaf 1651163721226249 17 [1,13]))) (row 2498083340423329 17 [11] (row 2476791585249859 17 [3] (row 2251370219444737 19 [] (leaf 1832094033395713 18 [11]) .nil) (leaf 2497633003126997 17 [])) (leaf 2498088269660161 17 []))) (row 9007128383586337 18 [] (row 4503043427008771 17 [] (row 3376531455891457 17 [] (row 3302327408904211 19 [] .nil (leaf 3302328142643587 17 [])) (row 3377147815657729 17 [] .nil (leaf 3746522347344001 17 [1,7]))) (row 4995261531953281 17 [7,13] .nil (leaf 8579017301170177 17 []))) (row 52837248707598337 17 [] (row 36028726135226401 17 [1,11] (leaf 17158034568792067 17 []) .nil) (leaf 72044397717362689 17 [])))))
private def B44 : Cache := (row 114505855057939 17 [9] B42 B43)
private def B45 : Cache := (row 35177929621507 22 [] B41 B44)
private def B46 : Cache := (row 12519832503049 17 [15] B40 B45)
private def B47 : Cache := (row 609883668481 29 [19,27] B34 B46)
private def B48 : Cache := (row 38117543297 30 [2] B27 B47)
private def B49 : Cache := (row 2045625097 34 [29] B17 B48)
private def B50 : Cache := (row 33548287 46 [37] B7 B49)
def table : Cache := B50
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
private theorem v4 : validate B4=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v5 : validate B5=true := checked_row (by decide +kernel) v3 v4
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
private theorem v9 : validate B9=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v10 : validate B10=true := checked_row (by decide +kernel) v8 v9
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v11 : validate B11=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v12 : validate B12=true := checked_row (by decide +kernel) (by decide +kernel) v11
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v13 : validate B13=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v14 : validate B14=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v15 : validate B15=true := checked_row (by decide +kernel) v13 v14
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v16 : validate B16=true := checked_row (by decide +kernel) v12 v15
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v17 : validate B17=true := checked_row (by decide +kernel) v10 v16
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v18 : validate B18=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v19 : validate B19=true := checked_row (by decide +kernel) (by decide +kernel) v18
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v20 : validate B20=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v21 : validate B21=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v22 : validate B22=true := checked_row (by decide +kernel) v20 v21
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v23 : validate B23=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v24 : validate B24=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v25 : validate B25=true := checked_row (by decide +kernel) v23 v24
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v26 : validate B26=true := checked_row (by decide +kernel) v22 v25
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v27 : validate B27=true := checked_row (by decide +kernel) v19 v26
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v28 : validate B28=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v29 : validate B29=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v30 : validate B30=true := checked_row (by decide +kernel) v28 v29
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v31 : validate B31=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v32 : validate B32=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v33 : validate B33=true := checked_row (by decide +kernel) v31 v32
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v34 : validate B34=true := checked_row (by decide +kernel) v30 v33
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v35 : validate B35=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v36 : validate B36=true := checked_row (by decide +kernel) v35 (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v37 : validate B37=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v38 : validate B38=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v39 : validate B39=true := checked_row (by decide +kernel) v37 v38
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v40 : validate B40=true := checked_row (by decide +kernel) v36 v39
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v41 : validate B41=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v42 : validate B42=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v43 : validate B43=true := checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v44 : validate B44=true := checked_row (by decide +kernel) v42 v43
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v45 : validate B45=true := checked_row (by decide +kernel) v41 v44
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v46 : validate B46=true := checked_row (by decide +kernel) v40 v45
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v47 : validate B47=true := checked_row (by decide +kernel) v34 v46
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v48 : validate B48=true := checked_row (by decide +kernel) v27 v47
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v49 : validate B49=true := checked_row (by decide +kernel) v17 v48
set_option maxRecDepth 60000 in
set_option maxHeartbeats 30000000 in
private theorem v50 : validate B50=true := checked_row (by decide +kernel) v7 v49
theorem all_checked : validate table = true := v50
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

private def B0 : Prices := (.branch 391711 [(18,100767907534164),(12,98023256355),(2,1537596244)] (.branch 36067 [(14,144972797268),(10,566299988),(1,32671152)] (.branch 9011 [(19,20777951356024596201471),(7,4527510868),(1,1105348)] (.branch 2627 [(23,1351594890580),(11,21118670164),(7,3535490)] (.branch 127 [(26,76766789545528952593842175),(7,8167707988)] (.branch 71 [(15,42916866596319335702069247),(8,2229588)] (.branch 37 [(9,715684085211860471426056191)] .nil .nil) .nil) (.branch 1951 [(30,29650471918984),(28,2007584036180),(24,501896009044),(22,21509828957),(18,7811611034),(12,336091076),(8,7658324),(4,478644)] (.branch 751 [(32,791327681107284),(22,3091123754324),(14,3018675540),(5,10337928)] .nil .nil) .nil)) (.branch 6143 [(15,3236435382850900),(13,192906580),(9,48226644),(3,3014164)] (.branch 6121 [(12,4217762141),(8,24026964),(2,1501684)] (.branch 4699 [(16,1297961431806189589844),(5,295122260)] .nil .nil) .nil) (.branch 8191 [(8,2157711396787540),(6,1377959),(2,344488)] (.branch 7103 [(5,233888170726740)] .nil .nil) .nil))) (.branch 18793 [(4,1386678645508894414077951)] (.branch 12241 [(20,3224581273113940),(18,12300801364),(14,3075200340),(8,192200020),(6,3003124)] (.branch 9397 [(10,5417001689395270516735),(2,9221588)] (.branch 9017 [(17,1216153685312492884),(11,776661517),(5,17697364)] .nil .nil) .nil) (.branch 16381 [(12,276170199610512724),(2,64300884)] (.branch 15607 [(6,9212746712268319106269183),(1,957228)] .nil .nil) .nil)) (.branch 27787 [(1,1873863948862051668)] (.branch 24571 [(24,1618151835260244),(6,395056600404),(1,1507020)] (.branch 24481 [(16,6762160845296302904660),(14,1537537364),(10,384384340),(1,24024020)] .nil .nil) .nil) (.branch 28411 [(6,114199188820)] .nil .nil)))) (.branch 144271 [(1,144975811924)] (.branch 95377 [(2,6431911392040015188),(1,365610)] (.branch 56821 [(10,39153318530),(8,55760340),(2,13940084)] (.branch 53321 [(23,122949855094283375214591),(1,391910333136)] (.branch 37591 [(14,604394313044),(8,590228820),(2,9222324)] .nil .nil) .nil) (.branch 75181 [(20,309445772268884),(8,75548284244),(6,18444404),(1,2654666)] (.branch 72187 [(10,4868054013621654868),(1,70839508)] .nil .nil) .nil)) (.branch 131071 [(24,8838997431939323220),(20,2107381208404),(10,131711325524),(6,118730160),(1,7420634)] (.branch 113647 [(1,122623682266571035988)] (.branch 97927 [(10,393621624148),(1,96099028)] .nil .nil) .nil) (.branch 138521 [(19,285076933137748),(11,69598860628),(1,271870548)] .nil .nil))) (.branch 249727 [(14,68979786014186913748308),(10,3921046868),(1,245065428)] (.branch 190753 [(1,3066958271828)] (.branch 168127 [(2,2639818068)] (.branch 150343 [(4,86666838883553597456383),(2,2127930)] .nil .nil) .nil) (.branch 247777 [(6,15935198287188),(1,15196988)] (.branch 227291 [(1,490488255141819798868)] .nil .nil) .nil)) (.branch 333629 [(1,171652551103828)] (.branch 303067 [(10,341223107067073527807),(1,297409748)] (.branch 262111 [(2,1053565998420)] .nil .nil) .nil) (.branch 336253 [(1,1384020819924308)] .nil .nil))))) (.branch 1048447 [(18,9670216741924279131570175),(14,240815774416),(2,16462015828),(1,4019045)] (.branch 639781 [(2,627838420)] (.branch 524221 [(1,526781994324)] (.branch 436153 [(12,459573824364827988),(1,1712045908)] (.branch 434591 [(1,55899407603028)] (.branch 393143 [(1,202272580916564)] .nil .nil) .nil) (.branch 499423 [(8,575795516595265337294847),(1,122525108)] (.branch 452917 [(2,2088710996408077247315967)] .nil .nil) .nil)) (.branch 577459 [(1,6217286567)] (.branch 576703 [(1,9272326182228)] (.branch 524287 [(6,539492676359508),(2,32156268),(1,2009765)] .nil .nil) .nil) (.branch 606097 [(14,38979711096148),(1,9516531028)] (.branch 581561 [(1,335247091570331267104767)] .nil .nil) .nil))) (.branch 869111 [(7,117219978440237995348),(1,106610948)] (.branch 783421 [(4,787248272724),(1,12012454)] (.branch 780161 [(7,1605575365711188),(3,95699748)] (.branch 667187 [(1,20460400)] .nil .nil) .nil) (.branch 786271 [(18,50567180539220),(12,182333583674),(1,3086375764)] (.branch 783487 [(1,12899362327057748)] .nil .nil) .nil)) (.branch 909127 [(1,3654273553748)] (.branch 905833 [(4,65272146580158376050687)] (.branch 905797 [(6,1044312840108368170319871),(1,55555548)] .nil .nil) .nil) (.branch 1040257 [(1,261334750548)] .nil .nil)))) (.branch 1566847 [(1,1806451600728724363804671)] (.branch 1279561 [(2,80363255124)] (.branch 1163051 [(1,156864673378771227988)] (.branch 1108097 [(1,583800152764274004)] (.branch 1048573 [(24,154742062188814765333151743),(12,16859130058068),(1,4115998548)] .nil .nil) .nil) (.branch 1202743 [(4,309406412920148),(1,18442058)] (.branch 1163263 [(8,171667318811324753131864063),(1,285387188)] .nil .nil) .nil)) (.branch 1465201 [(4,1472358995284),(2,22466414),(1,5616602)] (.branch 1334479 [(6,1309568724),(1,14031092)] (.branch 1334303 [(9,618840699194),(1,163674500)] .nil .nil) .nil) (.branch 1554607 [(2,1792339841512336556818431)] .nil .nil))) (.branch 2080387 [(14,8768403837633779028),(6,32664849748),(1,127597068)] (.branch 1744541 [(11,57444390151738708),(1,3423952468)] (.branch 1738151 [(1,13973139576148)] (.branch 1572607 [(14,14504739428762078419091455),(1,24692026708)] .nil .nil) .nil) (.branch 1982089 [(1,17853070563630318092287)] (.branch 1972877 [(9,71080384976382576295935),(1,968024980)] .nil .nil) .nil)) (.branch 2559121 [(1,156959420)] (.branch 2405791 [(14,154722821821780),(10,37774126420),(2,2360882900)] (.branch 2096893 [(1,4835106065119130352091135)] .nil .nil) .nil) (.branch 2668961 [(1,21455998113108)] .nil .nil))))))
private def B1 : Prices := (.branch 12436729 [(1,781092910420)] (.branch 6771767 [(1,13290721364)] (.branch 4811263 [(1,346688036063703275143167)] (.branch 3528949 [(1,232403048345195860)] (.branch 3109213 [(1,54697853547716804607)] (.branch 3109087 [(1,224033328874599252754431)] (.branch 2930401 [(1,753847548335444)] .nil .nil) .nil) (.branch 3120643 [(1,219595728936817917951)] (.branch 3120517 [(2,13152338116995274068),(1,11961980)] .nil .nil) .nil)) (.branch 4034291 [(1,7917968468)] (.branch 3995647 [(1,1052551955736778068)] (.branch 3623299 [(1,56890625364)] .nil .nil) .nil) (.branch 4613393 [(5,9271861925204),(1,97013063)] (.branch 4194271 [(16,74146866891415924984075604),(4,263422588244),(1,64312154)] .nil .nil) .nil))) (.branch 5380093 [(1,5406376547668)] (.branch 4849627 [(1,1218329761108)] (.branch 4811647 [(1,5191706537848774939988)] (.branch 4811581 [(6,77361394832724),(2,272409507)] .nil .nil) .nil) (.branch 5337851 [(1,686582807221588)] (.branch 5125277 [(1,2575157843284)] .nil .nil) .nil)) (.branch 6241033 [(1,115126738506575744050659327)] (.branch 6152191 [(18,98915944060244),(12,1545561625940),(6,24149400404),(4,377334380),(1,64685892)] (.branch 6151441 [(4,4551310214957189996776),(1,94322094)] .nil .nil) .nil) (.branch 6267367 [(6,56451423371588286808063),(1,354829392)] .nil .nil)))) (.branch 9306041 [(3,5364567395826503419691007),(1,65230914)] (.branch 7928863 [(1,7967598138708)] (.branch 7057861 [(1,7092341003604)] (.branch 7057147 [(1,7261822479848788)] (.branch 6952817 [(1,13973567657300)] .nil .nil) .nil) (.branch 7273087 [(1,4192649203588249426067455)] (.branch 7216267 [(1,113305013588)] .nil .nil) .nil)) (.branch 9228287 [(1,1159171282260)] (.branch 9192991 [(10,577368864084),(8,9021388500),(1,2255347124)] (.branch 9167749 [(2,33218280683)] .nil .nil) .nil) (.branch 9233407 [(1,9501199637501268)] .nil .nil))) (.branch 10674991 [(1,9669899538)] (.branch 9623167 [(14,355032197655134649391775743),(1,151096552788)] (.branch 9623161 [(14,10139911689816331604),(8,103609000168),(4,2360882164),(1,147555134)] (.branch 9621943 [(1,21666689454690076196863)] .nil .nil) .nil) (.branch 10674353 [(3,21967873582126420),(1,81836705)] (.branch 9698107 [(6,9979377137046868),(2,594817228),(1,37176075)] .nil .nil) .nil)) (.branch 11984993 [(11,25863313129234876421460),(1,23522546260)] (.branch 11721607 [(1,753847741273428)] (.branch 11720857 [(6,12060792108438868),(1,718879228)] .nil .nil) .nil) (.branch 12302131 [(1,113467131059124279965646847)] .nil .nil))))) (.branch 25161727 [(1,106051510410463761748)] (.branch 18385231 [(10,73900195927380),(1,16654190787)] (.branch 16646017 [(10,1199471935334447067430911),(2,16335291348),(1,63809730)] (.branch 14113543 [(8,886405772628),(1,3462522548)] (.branch 13543463 [(1,6645325844)] (.branch 12534271 [(18,806112325883220),(14,3148876272980),(1,196804767060)] .nil .nil) .nil) (.branch 15980641 [(1,15682335700)] (.branch 14493307 [(1,2039751625142693789695)] .nil .nil) .nil)) (.branch 17730617 [(5,570151583176020),(1,372849544)] (.branch 17592167 [(5,8631889940),(1,539493120)] (.branch 16777183 [(1,618968802157581272619155455)] .nil .nil) .nil) (.branch 18335497 [(1,20643934364213211824127)] .nil .nil))) (.branch 19396213 [(1,10919097204899846291455)] (.branch 18478651 [(4,18133716180),(1,283339314)] (.branch 18466303 [(4,41582417654855336198143),(1,283149978)] (.branch 18452821 [(1,75952001767527764)] .nil .nil) .nil) (.branch 19396177 [(1,1098122019)] (.branch 18609881 [(7,20952863284252318367743),(1,2282812068)] .nil .nil) .nil)) (.branch 21351661 [(1,20953096660)] (.branch 21336661 [(1,5234594164)] (.branch 19398619 [(14,349454453199608894980095),(1,304584183124)] .nil .nil) .nil) (.branch 23882191 [(12,1572789515961324884),(6,93745560404),(1,1464774380)] .nil .nil)))) (.branch 32157107 [(1,271071200143050364244)] (.branch 28986577 [(1,1777843388)] (.branch 28230841 [(1,1773047379284)] (.branch 27811481 [(1,31312943867055407366143)] (.branch 27086317 [(2,953015055844055711743)] .nil .nil) .nil) (.branch 28985503 [(1,522156402039785575677951)] (.branch 28865957 [(3,950500616501024084)] .nil .nil) .nil)) (.branch 31715329 [(1,130540621635343700)] (.branch 29092351 [(6,262040602245863353352191),(1,1564344863)] (.branch 29092027 [(1,28548975828)] .nil .nil) .nil) (.branch 31959331 [(12,501804109140),(6,125451027284),(2,1960172300),(1,122510767)] .nil .nil))) (.branch 36959743 [(1,159516389602404743861588)] (.branch 33548287 [(1,8837446124111746388)] (.branch 33292033 [(1,535274810856788)] (.branch 33288097 [(1,1171220790977132232703)] .nil .nil) .nil) (.branch 35459033 [(1,1113508193620)] (.branch 33554167 [(6,579272380325388342351188),(1,2057988908)] .nil .nil) .nil)) (.branch 37224377 [(1,4675778811220)] (.branch 37224163 [(4,2337875965268),(1,526865075)] (.branch 37219691 [(7,76598316230858068),(1,4214414241)] .nil .nil) .nil) (.branch 38792539 [(2,26104053671),(1,148704731)] .nil .nil))))))
private def B2 : Prices := (.branch 2690047 [(2,48459578667236482613247)] B0 B1)
private def B3 : Prices := (.branch 77585041 [(1,76136786900)] (.branch 56460931 [(1,59492806393326818644)] (.branch 49217527 [(2,14185986320467028856537087),(1,188667185)] (.branch 42703327 [(1,1502489746599065944063)] (.branch 42672571 [(1,10720260183380)] (.branch 40999589 [(1,45079524839536984063)] (.branch 40945913 [(1,92201999264572373991423)] .nil .nil) .nil) (.branch 42699967 [(1,24037944433741559496703)] (.branch 42697411 [(1,10726500521300)] .nil .nil) .nil)) (.branch 47762431 [(1,11998941599060)] (.branch 43040731 [(10,708624372823577940),(2,42237304020),(1,164989467)] (.branch 43032887 [(1,5405389624660)] .nil .nil) .nil) (.branch 49211527 [(1,226948111011361897377169407)] (.branch 47938021 [(2,50512227689483818324),(1,183762412)] .nil .nil) .nil))) (.branch 55429861 [(1,217580681044)] (.branch 50138623 [(1,112902141929834890133503)] (.branch 49930303 [(1,57565720060235765386313727)] (.branch 49747297 [(1,721014362426)] .nil .nil) .nil) (.branch 54212437 [(1,785730040752)] (.branch 50317313 [(1,113304516038542307098623)] .nil .nil) .nil)) (.branch 55627577 [(1,426478089)] (.branch 55623103 [(1,3663124260401272148)] (.branch 55622891 [(1,1002012924723478862495743)] .nil .nil) .nil) (.branch 55825241 [(1,1753061434708)] .nil .nil)))) (.branch 66584449 [(1,734095391760616)] (.branch 63926143 [(8,70630915597469439459939668),(1,15683213748)] (.branch 58186459 [(2,57100311764),(1,223048091)] (.branch 57973339 [(1,261088707917823443206143)] (.branch 57520459 [(1,38706338580)] .nil .nil) .nil) (.branch 63918661 [(10,1003608202580),(1,43011780109)] (.branch 63426721 [(1,1115814676019267239935)] .nil .nil) .nil)) (.branch 66572383 [(1,4046955556579130130)] (.branch 64548017 [(1,86870565506)] (.branch 64311587 [(1,1158534556995220938948607)] .nil .nil) .nil) (.branch 66576067 [(6,299831950532993175519231),(1,4083332108)] .nil .nil))) (.branch 74439737 [(3,100183124903),(1,570704649)] (.branch 73340041 [(2,4829893856261920084)] (.branch 73337293 [(1,4829712883519935828)] (.branch 67108351 [(16,18536720866165638426875220),(4,4214762354004),(1,1028994714)] .nil .nil) .nil) (.branch 73814287 [(2,21275519707380406212886527)] (.branch 73543177 [(1,75676118972454228)] .nil .nil) .nil)) (.branch 76974319 [(4,86665378591374422573055),(1,1180272890)] (.branch 75196463 [(1,2361369462100)] (.branch 74448683 [(9,2451452383483745620),(5,36529487124),(1,2283092944)] .nil .nil) .nil) (.branch 76985287 [(1,20279823116208002388)] .nil .nil))))) (.branch 127860223 [(8,128484862809428),(1,31368374708)] (.branch 100628483 [(1,3160002708820)] (.branch 95876041 [(10,1727149210085433586745343),(1,94086354900)] (.branch 85395391 [(1,83801343700)] (.branch 85394753 [(1,375570095498237837311)] (.branch 77585077 [(1,4989702781621588)] .nil .nil) .nil) (.branch 95873801 [(1,215888607229096543387647)] (.branch 86081461 [(1,84474607060)] .nil .nil) .nil)) (.branch 99494467 [(1,14002601390832065970175)] (.branch 98435053 [(1,226975778821629452490899455)] (.branch 98434321 [(8,25322292600198484),(1,24149220084)] .nil .nil) .nil) (.branch 100278271 [(10,100768163779924),(1,97722479824)] (.branch 99856417 [(1,1644040173691163988)] .nil .nil) .nil))) (.branch 111655097 [(1,219141737044)] (.branch 108347521 [(1,445959515160270164)] (.branch 104029271 [(1,3266796520788)] (.branch 100646911 [(8,414263724888905044),(1,24692042164)] .nil .nil) .nil) (.branch 111246137 [(1,13646192804)] (.branch 110377097 [(1,887330607289684)] .nil .nil) .nil)) (.branch 116372917 [(1,467765749962068)] (.branch 115459129 [(1,259990845170461014228991)] (.branch 115036219 [(1,112888876244)] .nil .nil) .nil) (.branch 127836937 [(1,4605811054699084582486015)] .nil .nil)))) (.branch 147829207 [(1,8369407410)] (.branch 146678131 [(1,8996258700)] (.branch 140634677 [(1,1078199189)] (.branch 133168771 [(12,19191642478495581247373311),(1,522731815764)] (.branch 133152769 [(1,8166703164)] .nil .nil) .nil) (.branch 141845503 [(1,319407677227490286239743)] (.branch 140728319 [(1,4525306359928148)] .nil .nil) .nil)) (.branch 147730423 [(1,39849816649489511175508)] (.branch 147707477 [(1,4638408664404)] (.branch 147628573 [(1,10637759781632609068515327)] .nil .nil) .nil) (.branch 147734401 [(6,1590601422788),(1,8364039932)] .nil .nil))) (.branch 153933463 [(1,604240153428)] (.branch 148897663 [(1,612864318326003028)] (.branch 148879403 [(1,73050160404)] (.branch 147838939 [(1,38031662463145300)] .nil .nil) .nil) (.branch 150411263 [(1,3162933986)] (.branch 150386783 [(1,302242945127764)] .nil .nil) .nil)) (.branch 155188027 [(1,22364951698225999112044543)] (.branch 153976831 [(1,106099926270887)] (.branch 153970591 [(4,633744542353675604),(1,2360882394)] .nil .nil) .nil) (.branch 170695541 [(1,192186093710351305539583)] .nil .nil))))))
private def B4 : Prices := (.branch 341635969 [(1,335258764244)] (.branch 266305411 [(2,45875383148776),(1,1020837407)] (.branch 201261061 [(1,50561072092500)] (.branch 198989569 [(1,48818774260)] (.branch 191045287 [(1,187479108308)] (.branch 187544977 [(1,6598652254159439396863)] (.branch 186080527 [(1,6547126500453949374463)] .nil .nil) .nil) (.branch 196870111 [(10,12364492944724),(1,193195202260)] (.branch 196845361 [(1,193170914260)] .nil .nil) .nil)) (.branch 200523871 [(1,33733844354)] (.branch 200519821 [(1,787107137364)] (.branch 199721089 [(6,822054064510817620),(1,12249560124)] .nil .nil) .nil) (.branch 200555743 [(4,7225782155534503692468223),(1,3075188058)] (.branch 200548351 [(1,201528096544084)] .nil .nil) .nil))) (.branch 230921513 [(1,28326372260)] (.branch 221556707 [(3,27829885670740),(1,1698601419)] (.branch 220745177 [(1,454294713899767124)] (.branch 208058471 [(1,915050832487182761983)] .nil .nil) .nil) (.branch 230918221 [(1,59403861371475284)] (.branch 227631067 [(2,32036224641223387774975),(1,872585755)] .nil .nil) .nil)) (.branch 255719521 [(1,2379340704627)] (.branch 255658267 [(1,17990351187427918348287)] (.branch 250555379 [(1,122939172628)] .nil .nil) .nil) (.branch 255721471 [(2,4210208860181714260),(1,980265637)] .nil .nil)))) (.branch 300773611 [(1,316924745846730610004)] (.branch 294174961 [(1,5175180643520821067775)] (.branch 283690937 [(1,139197686420)] (.branch 283689871 [(4,69598581684),(2,2982796356)] (.branch 281474671 [(1,1131399074370900)] .nil .nil) .nil) (.branch 293367931 [(1,4606267673940)] (.branch 293302351 [(1,71956843444)] .nil .nil) .nil)) (.branch 297793241 [(3,2510274672169938408788),(1,2283081513)] (.branch 295460863 [(1,1216119962839897428)] (.branch 295305161 [(1,649382916523527503871)] .nil .nil) .nil) (.branch 297793303 [(4,83821363026514325536767),(1,4566163978)] .nil .nil))) (.branch 327550903 [(1,1348202898820257108)] (.branch 307945471 [(8,53048552104168),(1,51805226663)] (.branch 307907881 [(1,18885016700)] (.branch 307848133 [(1,5190066561280365647188)] .nil .nil) .nil) (.branch 310377607 [(1,22365063603669540014129151)] (.branch 310339423 [(1,311855534527828)] .nil .nil) .nil)) (.branch 341622251 [(1,171645594785108)] (.branch 341599673 [(1,10475723304)] (.branch 341581567 [(2,24036665904028595519487)] .nil .nil) .nil) (.branch 341626937 [(1,10727996826964)] .nil .nil))))) (.branch 507447169 [(1,7780856590)] (.branch 402497551 [(6,1083385408130),(1,24686516460)] (.branch 382074967 [(1,100647968590297126228)] (.branch 372160927 [(1,22825870188)] (.branch 344323517 [(1,2639813629)] (.branch 341636059 [(1,3678268553858)] .nil .nil) .nil) (.branch 375067423 [(1,92016541108)] (.branch 375066673 [(1,5751022318)] .nil .nil) .nil)) (.branch 393739537 [(1,25322437496624468)] (.branch 393689971 [(1,356622546037)] (.branch 383479597 [(1,376321311188)] .nil .nil) .nil) (.branch 401023261 [(1,1650615882974844244)] .nil .nil))) (.branch 455262133 [(1,8201273490138788760911871)] (.branch 443113343 [(1,13588809184)] (.branch 436805561 [(1,1967197361752960460128255)] (.branch 433699459 [(1,425603735764)] .nil .nil) .nil) (.branch 455178847 [(1,114350636848468)] (.branch 444983057 [(1,3411536769)] .nil .nil) .nil)) (.branch 463768027 [(1,29826156057679188)] (.branch 461836883 [(1,52294145520)] (.branch 460071433 [(1,426756032591398)] .nil .nil) .nil) (.branch 465400591 [(1,29229639251284)] .nil .nil)))) (.branch 615794551 [(1,37768732460)] (.branch 562949273 [(1,17678108370260)] (.branch 532672417 [(1,149933956169483841175551)] (.branch 516389177 [(3,16215997195604),(1,3958983689)] (.branch 511442941 [(1,538906733049560782164)] .nil .nil) .nil) (.branch 562897669 [(1,552390245844)] (.branch 536866807 [(1,134872395076948)] .nil .nil) .nil)) (.branch 590489521 [(1,9054172654)] (.branch 588349171 [(1,36085415820)] (.branch 585900911 [(1,16983554776456)] .nil .nil) .nil) (.branch 590938111 [(8,2432307366508975444),(6,144976816564),(2,33456188437),(1,2265262757)] .nil .nil))) (.branch 682754377 [(1,41875601788)] (.branch 650910179 [(1,5110078845268)] (.branch 620755771 [(8,155947092464980),(6,152292082484),(1,38073020620)] (.branch 615902629 [(1,9443840310)] .nil .nil) .nil) (.branch 680253547 [(1,41722217548)] (.branch 652702361 [(1,1182495846635)] .nil .nil) .nil)) (.branch 683244857 [(3,24039541276468811137023),(1,5238210569)] (.branch 683244431 [(1,96158105151705205178367)] (.branch 683163133 [(1,686500612625748)] .nil .nil) .nil) (.branch 683253211 [(1,670499151060)] .nil .nil))))))
private def B5 : Prices := (.branch 170811161 [(1,5363925951828)] B3 B4)
private def B6 : Prices := (.branch 38797201 [(8,22365063675727134052057087),(4,9518246644),(1,594890414)] B2 B5)
private def B7 : Prices := (.branch 1231805221 [(2,693444691786078934269951),(1,4721920012)] (.branch 930983899 [(4,3742128262698324),(1,13177002877)] (.branch 873451301 [(1,122927342303433591881727)] (.branch 802120057 [(1,56444181090806265806847)] (.branch 787383697 [(2,12362973887828),(1,2786126926)] (.branch 781328257 [(1,205821131090348561748)] (.branch 764230111 [(1,191990907458900)] .nil .nil) .nil) (.branch 795955609 [(1,3276161505150981460)] (.branch 787478323 [(4,14185948328100572359032831),(1,12074667618)] .nil .nil) .nil)) (.branch 805169153 [(3,424202822065650488660),(1,4115309003)] (.branch 802224127 [(1,112903008732025670598655)] (.branch 802193407 [(1,903189482211067159379967)] .nil .nil) .nil) (.branch 850934503 [(1,855091601691988)] (.branch 832234097 [(1,915051066683159478271)] .nil .nil) .nil))) (.branch 893241343 [(1,897605124707668)] (.branch 886226827 [(1,233454001313241453908)] (.branch 883641067 [(1,1943147255893782953983)] (.branch 873610513 [(8,60327343705810800391574868),(4,214325779188),(1,13395361198)] .nil .nil) .nil) (.branch 889933241 [(1,27946276922708)] (.branch 886805347 [(1,222784421680468)] .nil .nil) .nil)) (.branch 927570463 [(1,65271968617604350738431)] (.branch 923682049 [(1,226609996020)] (.branch 920290621 [(1,14449789803860)] .nil .nil) .nil) (.branch 930955231 [(4,59872208487798100),(1,9788329284)] .nil .nil)))) (.branch 1181867207 [(1,144975710724)] (.branch 1173349867 [(1,19318080671201973588)] (.branch 1022883937 [(1,4111524263974228)] (.branch 1022698591 [(1,250902054324)] (.branch 1002061553 [(1,8814226634166211969023)] .nil .nil) .nil) (.branch 1073733343 [(16,77370641334881231514370047),(1,67436180518228)] (.branch 1073602561 [(2,4315389869512020),(1,4115476482)] .nil .nil) .nil)) (.branch 1181027857 [(1,1158982003668)] (.branch 1176702847 [(1,309972548358472291668)] (.branch 1176702097 [(1,1154736991188)] .nil .nil) .nil) (.branch 1181723761 [(1,814283571757991)] .nil .nil))) (.branch 1231539961 [(1,309389111055700)] (.branch 1191172963 [(1,670570764037576202387455)] (.branch 1182495247 [(2,4753088521786708)] (.branch 1181876221 [(1,4639258126164)] .nil .nil) .nil) (.branch 1191179993 [(1,2337889266260)] (.branch 1191178927 [(1,5020574477159916459348)] .nil .nil) .nil)) (.branch 1231764727 [(1,173355473922666272915455)] (.branch 1231764607 [(1,10834716064635479392255)] (.branch 1231659589 [(1,302167152500)] .nil .nil) .nil) (.branch 1231764991 [(1,19340352712020)] .nil .nil))))) (.branch 1610283007 [(1,453254371892890112622591)] (.branch 1534072961 [(1,48173981836628)] (.branch 1377301949 [(1,42237259768)] (.branch 1305351401 [(1,5740996174932768456703)] (.branch 1241504179 [(1,43681544983775887228927)] (.branch 1241286619 [(2,715553018212913003544707071),(1,4758265371)] .nil .nil) .nil) (.branch 1377294031 [(1,21625352678740)] (.branch 1310150291 [(1,360131369772152520703)] .nil .nil) .nil)) (.branch 1522094111 [(1,44121059079718)] (.branch 1488644089 [(1,23373697056084)] (.branch 1488548839 [(1,95732537360733524)] .nil .nil) .nil) (.branch 1534014721 [(1,6021519118164)] (.branch 1528346689 [(1,402604208167232820564)] .nil .nil) .nil))) (.branch 1604142187 [(1,1574198199508)] (.branch 1574766643 [(1,24146421858)] (.branch 1562457823 [(1,107371284018629705727)] (.branch 1562370637 [(1,1533206385108)] .nil .nil) .nil) (.branch 1591852417 [(1,448066622001876463255551)] (.branch 1574961151 [(8,6482556359514871124),(1,386390469044)] .nil .nil) .nil)) (.branch 1604452351 [(1,403072658888020)] (.branch 1604445943 [(1,1612284196246868)] (.branch 1604440111 [(2,6603892063254959444),(1,4217385433)] .nil .nil) .nil) (.branch 1610147873 [(1,12944111856604500)] .nil .nil)))) (.branch 2057970713 [(1,1009777629844)] (.branch 1847421211 [(1,116027904963924)] (.branch 1786409983 [(1,1795137191236948)] (.branch 1773706777 [(1,249627036873803857657855)] (.branch 1695635561 [(1,477278980042235121238015)] .nil .nil) .nil) (.branch 1821048499 [(4,457486231983444),(1,27922743650)] (.branch 1786482617 [(1,3590420360156500)] .nil .nil) .nil)) (.branch 2045763583 [(1,118601412693699)] (.branch 2045625097 [(1,1943034004849154204)] (.branch 2045520097 [(1,29646824199718)] .nil .nil) .nil) (.branch 2045765923 [(1,8030313169748)] .nil .nil))) (.branch 2251637497 [(1,633779612028914769068031)] (.branch 2147074051 [(2,138084046299551060),(1,8198425428)] (.branch 2130702241 [(1,8564445726725460)] (.branch 2058054811 [(1,8470974852177941844)] .nil .nil) .nil) (.branch 2147483647 [(1,618970019354459761297850367)] (.branch 2147477503 [(1,134873040401748)] .nil .nil) .nil)) (.branch 2346403201 [(1,24670753655)] (.branch 2269526113 [(1,2280613504570708)] (.branch 2269112501 [(1,71256183498068)] .nil .nil) .nil) (.branch 2363303251 [(1,579797064244)] .nil .nil))))))
private def B8 : Prices := (.branch 4116107069 [(1,1131426895884122587135)] (.branch 3124724893 [(1,47912448358)] (.branch 2482573237 [(10,89444127240585328424124415),(1,2436231869908)] (.branch 2382346423 [(1,5364567231445117020667903)] (.branch 2365267291 [(1,148551400633684)] (.branch 2364990457 [(1,20802676056406209069055)] (.branch 2363734343 [(1,76009023141664084)] .nil .nil) .nil) (.branch 2382345857 [(5,19611520291854177620),(1,73058606280)] (.branch 2381928377 [(11,5019669398495471949140),(1,4674931427924)] .nil .nil) .nil)) (.branch 2463217303 [(1,10138627852687725908)] (.branch 2463178171 [(1,37768731954)] (.branch 2462768683 [(1,86650969711394743648255)] .nil .nil) .nil) (.branch 2463624613 [(1,604409238388)] (.branch 2463610441 [(1,151101440380)] .nil .nil) .nil))) (.branch 2977082071 [(1,1636668176953977602047)] (.branch 2731128619 [(1,24599819661658594683650047)] (.branch 2624141753 [(1,84382769925674324)] (.branch 2483008987 [(1,167445964855500151805268)] .nil .nil) .nil) (.branch 2754601271 [(1,22144467331274068)] (.branch 2732979427 [(1,686582735623508)] .nil .nil) .nil)) (.branch 3067955489 [(1,3373252733654704062463)] (.branch 3056918497 [(1,44305565810056)] (.branch 3000730897 [(2,47115476057428),(1,11502801770)] .nil .nil) .nil) (.branch 3068156257 [(2,6746946960810378788863),(1,11761265650)] .nil .nil)))) (.branch 3547413517 [(1,14258975258006868)] (.branch 3220695041 [(1,414262938859558228)] (.branch 3208880221 [(2,14112804460519682473983)] (.branch 3195539329 [(1,822054554573296980)] (.branch 3149897521 [(1,50644573125694804)] .nil .nil) .nil) (.branch 3220676611 [(2,3160557314260)] (.branch 3220545541 [(1,182332424474)] .nil .nil) .nil)) (.branch 3494444417 [(1,29456730729831260837204)] (.branch 3403599491 [(1,29938377733175800496127)] (.branch 3391132601 [(1,106490606691668)] .nil .nil) .nil) (.branch 3545051513 [(1,305346023256413)] .nil .nil))) (.branch 3723935707 [(1,3654422240468)] (.branch 3681158881 [(2,15151687963388499284),(1,9676189057)] (.branch 3642096961 [(2,57185778416980),(1,13961371682)] (.branch 3559842233 [(1,109168495144)] .nil .nil) .nil) (.branch 3710296027 [(1,3641037167828)] (.branch 3681173857 [(1,64759895354184420032511)] .nil .nil) .nil)) (.branch 4090777987 [(1,35982863706852788535295)] (.branch 4090773793 [(1,1003603170548)] (.branch 4090766377 [(1,250900337788)] .nil .nil) .nil) (.branch 4091543551 [(6,1027883026273620),(1,172078631629)] .nil .nil))))) (.branch 5465955377 [(5,10727848419924),(1,99331929813)] (.branch 4727468701 [(1,12724724896679)] (.branch 4294434817 [(1,604387970050252630654975)] (.branch 4261379209 [(2,16727333855060)] (.branch 4260632449 [(1,4384201788133561684)] (.branch 4131238589 [(1,2271172432861207724031)] .nil .nil) .nil) (.branch 4294148101 [(1,180599600132)] (.branch 4261412863 [(1,76766789527514554084360191)] .nil .nil) .nil)) (.branch 4706811391 [(1,3400841675586276066215)] (.branch 4538756153 [(1,131565273742098)] (.branch 4538224931 [(1,4989831081097435283455)] .nil .nil) .nil) (.branch 4726639193 [(1,622556663120422851924)] .nil .nil))) (.branch 4965146623 [(1,4989403019302228)] (.branch 4764692921 [(1,40164403732231455331668)] (.branch 4729966669 [(1,325040834472400912383)] (.branch 4727500831 [(4,4639254148820),(1,72488346074)] .nil .nil) .nil) (.branch 4927244527 [(1,5316434814192623581222228)] (.branch 4812555203 [(1,38688529114813780)] .nil .nil) .nil)) (.branch 5248283611 [(1,5150315650260)] (.branch 5240814377 [(1,40179576889)] (.branch 4966041727 [(1,81761116097472714068)] .nil .nil) .nil) (.branch 5462257201 [(4,15055384177863181),(1,83754610414)] .nil .nil)))) (.branch 6440345761 [(1,395007873340)] (.branch 6299826583 [(1,106209899575039638197588)] (.branch 5509213531 [(1,86501998054740)] (.branch 5466172837 [(1,1373219228341588)] (.branch 5466025651 [(1,96159340175942081314815)] .nil .nil) .nil) (.branch 6250625929 [(2,1533486894580),(1,23960732726)] (.branch 6136312513 [(1,431804605421495498309631)] .nil .nil) .nil)) (.branch 6417797167 [(1,112903081757189940969471)] (.branch 6417001411 [(1,1763891916712374697983)] (.branch 6416617891 [(1,1650679093317162324)] .nil .nil) .nil) (.branch 6417809407 [(1,105663079140933588308)] .nil .nil))) (.branch 7119757241 [(1,13973710211668)] (.branch 6807198911 [(1,29938377420914498207743)] (.branch 6441383939 [(1,14504707153715348868431871)] (.branch 6440609921 [(1,790048150308)] .nil .nil) .nil) (.branch 6988888763 [(1,54867436048724)] (.branch 6988884103 [(1,7868783960501595796406271)] .nil .nil) .nil)) (.branch 7145930681 [(1,57446727474828628)] (.branch 7145924609 [(1,62856217590449330716671)] (.branch 7144622293 [(1,470517426057515455828)] .nil .nil) .nil) (.branch 7226993911 [(1,15892327678021700943871)] .nil .nil))))))
private def B9 : Prices := (.branch 2363454887 [(1,72479283200)] B7 B8)
private def B10 : Prices := (.branch 12599664433 [(1,12661217993643348)] (.branch 9374414449 [(1,36797701517140)] (.branch 8183022721 [(1,33681406012073268564)] (.branch 7447585291 [(1,7483969227674964)] (.branch 7362317761 [(2,28899551317844)] (.branch 7284194107 [(1,468465908689753428)] (.branch 7284193921 [(1,8009055915114753949695)] .nil .nil) .nil) (.branch 7446659257 [(1,255865263786165272575)] (.branch 7420288987 [(1,130539104362635137646591)] .nil .nil) .nil)) (.branch 8181517147 [(1,2155213379452397770068)] (.branch 8181048163 [(1,17990315165227969150975)] (.branch 7447641847 [(2,7308619199188)] .nil .nil) .nil) (.branch 8182547209 [(1,575795571271779563339775)] (.branch 8182546303 [(1,137951007009448320652628)] .nil .nil) .nil))) (.branch 8588877823 [(1,604388546299898701545471)] (.branch 8522760703 [(1,19191550963099353265209343)] (.branch 8522760577 [(1,1199471917460786046304255)] (.branch 8197598159 [(1,72106835965245046915071)] .nil .nil) .nil) (.branch 8588861443 [(1,2417549574639476285636607)] (.branch 8588345347 [(1,604351076632473955729407)] .nil .nil) .nil)) (.branch 9076422527 [(1,71255967785300)] (.branch 9000729743 [(1,189272488308)] (.branch 9000603721 [(1,6056634823912)] .nil .nil) .nil) (.branch 9078075833 [(1,319406397958905508397055)] .nil .nil)))) (.branch 10496564669 [(1,360659215789632520191)] (.branch 9625141121 [(1,18890943640148)] (.branch 9454982741 [(1,5322682093645258861576191)] (.branch 9413237521 [(1,9237523753940)] (.branch 9385656439 [(1,575653594924)] .nil .nil) .nil) (.branch 9528287233 [(1,598427255764308)] (.branch 9461694427 [(1,580317258188)] .nil .nil) .nil)) (.branch 9854048851 [(1,37773853927)] (.branch 9852925591 [(1,2417251078324)] (.branch 9851685253 [(1,38671148513108)] .nil .nil) .nil) (.branch 10481628683 [(1,80359153235)] .nil .nil))) (.branch 12176257207 [(1,1713655856881641136848895)] (.branch 10932355001 [(1,359981488514604029268)] (.branch 10931911961 [(1,343291187340628)] (.branch 10838776213 [(1,2979340119263854723071)] .nil .nil) .nil) (.branch 11018436607 [(1,44289061370549588)] (.branch 11018352211 [(1,177154888549356884)] .nil .nil) .nil)) (.branch 12501251731 [(1,879697384959318251536383)] (.branch 12227881609 [(1,128567440916)] (.branch 12226851547 [(1,191977871756628)] .nil .nil) .nil) (.branch 12599593087 [(1,14185880682908269347340287)] .nil .nil))))) (.branch 16366108543 [(1,71978906577890518761471)] (.branch 12882796543 [(1,50569270696788)] (.branch 12835389817 [(1,51592379898877268)] (.branch 12833219401 [(1,805994622219604)] (.branch 12735340417 [(1,209675170612027675988)] (.branch 12599687167 [(1,12965110618835473748)] .nil .nil) .nil) (.branch 12835070047 [(1,451593880319870426415103)] (.branch 12834043777 [(1,12594474959828)] .nil .nil) .nil)) (.branch 12879921631 [(1,3159874106804)] (.branch 12879905251 [(1,3159870088244)] (.branch 12835582093 [(1,52831388426451637588)] .nil .nil) .nil) (.branch 12882255877 [(1,3236297497761108)] .nil .nil))) (.branch 14239457753 [(1,109169176105)] (.branch 14188745089 [(1,228128989413463380)] (.branch 13977777881 [(1,1797896190106621268)] (.branch 12882804607 [(6,7252374253446513645584383),(1,790145349228)] .nil .nil) .nil) (.branch 14238932921 [(3,27946279012948),(1,109165152393)] (.branch 14236907291 [(1,1746393961028)] .nil .nil) .nil)) (.branch 14568387991 [(1,15350690660971042919764)] (.branch 14568362869 [(1,57185680381780)] (.branch 14239502383 [(1,125251987550820487921663)] .nil .nil) .nil) (.branch 16365078811 [(1,16059597339860)] .nil .nil)))) (.branch 18909744241 [(1,296908197576020)] (.branch 18155045641 [(1,69594341622)] (.branch 17176674313 [(1,67424172236628)] (.branch 17042530303 [(1,299815363757973383938047)] (.branch 16366174207 [(2,4717228547848052663551787007),(1,62737001125)] .nil .nil) .nil) (.branch 18014378881 [(1,4419527618804)] (.branch 18001453343 [(1,1237050454218477928447)] .nil .nil) .nil)) (.branch 18896456977 [(2,664859973439373510180863),(1,72436418410)] (.branch 18774798817 [(1,19319316446707012948)] (.branch 18156224441 [(1,2227163531428)] .nil .nil) .nil) (.branch 18907078807 [(1,4749861547332948)] .nil .nil))) (.branch 19249437391 [(1,295158039994)] (.branch 18923388817 [(1,19472215940267332948)] (.branch 18910019551 [(4,74228130077524),(1,289953633114)] (.branch 18910003201 [(1,21290770842399621643239423)] .nil .nil) .nil) (.branch 19058862847 [(1,299249558515028)] (.branch 19055411203 [(4,4524938611443488924),(1,292182971778)] .nil .nil) .nil)) (.branch 19864184671 [(1,19493386557140)] (.branch 19864071859 [(1,4873318962740)] (.branch 19708472617 [(1,1267504324814394708)] .nil .nil) .nil) (.branch 20824466921 [(1,40871487076948)] .nil .nil))))))
private def B11 : Prices := (.branch 44065659907 [(1,168918362975)] (.branch 32476626817 [(1,2088658301730772308)] (.branch 25670115613 [(1,432777055910332045022548)] (.branch 25002316783 [(1,25124461434590548)] (.branch 22036810097 [(1,121478220397314983)] (.branch 21864128441 [(1,2812280575549068628)] (.branch 21861201559 [(1,3004580663909414862847)] .nil .nil) .nil) (.branch 24545259521 [(1,107951193000476288221183)] (.branch 24453781129 [(1,860390934221594273251327)] .nil .nil) .nil)) (.branch 25199179417 [(2,25930020667574801748),(1,96596854430)] (.branch 25194763537 [(1,113467127676920959810404351)] (.branch 25002504097 [(1,100498598654727508)] .nil .nil) .nil) (.branch 25666520707 [(1,98388329375)] (.branch 25469640577 [(1,1562137955388)] .nil .nil) .nil))) (.branch 28582535173 [(1,251414638192240030121983)] (.branch 25765406753 [(1,52819015835274057533)] (.branch 25764487183 [(1,906507303724615001440255)] (.branch 25760875267 [(1,24468929674291405429)] .nil .nil) .nil) (.branch 28477841503 [(1,7827929466627615096831)] (.branch 28276514107 [(1,1818537875450713428)] .nil .nil) .nil)) (.branch 29557542083 [(1,906431290544)] (.branch 29556713161 [(1,453202935134)] (.branch 29136697951 [(1,32036138192121653886975)] .nil .nil) .nil) (.branch 29681156059 [(1,1864134900004180)] .nil .nil)))) (.branch 36312448811 [(1,1277630710422889144778751)] (.branch 32790392599 [(1,502786019850)] (.branch 32728344577 [(1,1852927816050)] (.branch 32726354431 [(2,8028865620404)] (.branch 32726209051 [(1,501801872114)] .nil .nil) .nil) (.branch 32732348413 [(1,32892256845780308)] (.branch 32732284033 [(1,2155622704825142433108)] .nil .nil) .nil)) (.branch 34355150881 [(1,9005996672548863)] (.branch 33049911299 [(1,36338761770215904641023)] (.branch 32927529917 [(1,264707135011902804)] .nil .nil) .nil) (.branch 34355273761 [(1,1180438217988975362047)] .nil .nil))) (.branch 38498997637 [(1,604485594897748)] (.branch 37839847867 [(1,2600334545190085722111)] (.branch 37819749481 [(1,2319611301500)] (.branch 37497657553 [(1,659665767902176815874047)] .nil .nil) .nil) (.branch 38198248597 [(1,9596214943536468)] (.branch 38117543297 [(3,289647141760232103304),(1,292234498609)] .nil .nil) .nil)) (.branch 39728133691 [(1,10465370142616260531540)] (.branch 39416907643 [(1,154724501467988)] (.branch 39406554073 [(1,2474941764072788)] .nil .nil) .nil) (.branch 43729420177 [(1,192324023842055712145407)] .nil .nil))))) (.branch 58273562587 [(1,15350693459331214824788)] (.branch 51335389867 [(1,196785661155)] (.branch 48906996121 [(1,13443452728658806964223)] (.branch 44515690117 [(1,170643478780)] (.branch 44073659741 [(1,3028718835242029285375)] (.branch 44073620299 [(1,24229728998467422912511)] .nil .nil) .nil) (.branch 48008533393 [(1,48243071081469268)] (.branch 48002898781 [(1,12645147329825720325460)] .nil .nil) .nil)) (.branch 49998459583 [(1,1717933990074902380543)] (.branch 49995859633 [(1,27485514503570119983103)] (.branch 49088532991 [(1,12043053427124)] .nil .nil) .nil) (.branch 50398371601 [(1,49457601997780)] .nil .nil))) (.branch 54260337881 [(1,119319744854428129165311)] (.branch 51342071311 [(1,190496841021703403)] (.branch 51341853049 [(1,52830899317857670484)] (.branch 51336003097 [(1,3527783270543515451391)] .nil .nil) .nil) (.branch 51522757903 [(1,56649871409436298313727)] (.branch 51342474751 [(6,211326156203281962324),(1,2099336745373)] .nil .nil) .nil)) (.branch 56957913017 [(1,1746709332520)] (.branch 56955731897 [(1,299424419114)] (.branch 55910960933 [(1,30737375832981586837503)] .nil .nil) .nil) (.branch 57815950537 [(1,15892327471588392828927)] .nil .nil)))) (.branch 68182084489 [(1,4384971308741776724)] (.branch 65452707937 [(2,1151456215138527757729791),(1,250902047090)] (.branch 64141268509 [(1,168599905793)] (.branch 59364736987 [(1,3817904224987338068)] (.branch 59115114881 [(1,7251454092068)] .nil .nil) .nil) (.branch 65452693507 [(1,250901991775)] (.branch 64953253507 [(1,1069393048395222177108)] .nil .nil) .nil)) (.branch 66097144837 [(1,68014132656036205908)] (.branch 65459987497 [(1,8996752175877884739583)] (.branch 65459872033 [(1,143947780906024976777215)] .nil .nil) .nil) (.branch 66097169371 [(1,145349212572988360097791)] .nil .nil))) (.branch 75095374729 [(1,1236373351077359474004)] (.branch 72005831801 [(1,18875896771641343)] (.branch 68718952447 [(1,309482648633600034274803711)] (.branch 68706353251 [(1,4524736950353846949204)] .nil .nil) .nil) (.branch 75094344667 [(1,287861654555)] (.branch 72611599961 [(1,9339690474326545748)] .nil .nil) .nil)) (.branch 76235067353 [(1,83821342998910025596927)] (.branch 75585830161 [(1,1158982729134)] (.branch 75571990733 [(1,622110188326045963604)] .nil .nil) .nil) (.branch 78818508361 [(1,20276112140077978964)] .nil .nil))))))
private def B12 : Prices := (.branch 21768112753 [(1,1367153577489748)] B10 B11)
private def B13 : Prices := (.branch 7226998417 [(1,113473511144788)] B9 B12)
private def B14 : Prices := (.branch 683271811 [(1,167629350964)] B6 B13)
private def B15 : Prices := (.branch 137421905953 [(1,2209492124334118228)] (.branch 102683608171 [(1,105661697868579558740)] (.branch 96017244937 [(1,94224923031508)] (.branch 83545902137 [(1,367438763410669067829247)] (.branch 78835982917 [(1,19805280743052628)] (.branch 78832984063 [(1,19340358756788)] (.branch 78832934911 [(2,19804515018921300)] .nil .nil) .nil) (.branch 79456894939 [(4,715684084878594099000639487),(1,1218339055730)] (.branch 79456667611 [(1,311893905929044)] .nil .nil) .nil)) (.branch 88131303433 [(1,6056337055977400434687)] (.branch 87458170691 [(1,769290204950181317705727)] (.branch 87455287097 [(1,39610517725163)] .nil .nil) .nil) (.branch 88146817651 [(1,24229612739681314668543)] (.branch 88131349949 [(1,1550423104648340553334783)] .nil .nil) .nil))) (.branch 101878562689 [(1,25594068356814164)] (.branch 98177042437 [(1,5828332505500685232)] (.branch 97814796769 [(1,383955682250580)] (.branch 96023395177 [(1,1507695335472468)] .nil .nil) .nil) (.branch 100797496831 [(1,27189807528289890840434004)] (.branch 100779040771 [(1,6329461248636244)] .nil .nil) .nil)) (.branch 102679948351 [(1,1612212095708500)] (.branch 102665738827 [(1,25791823795770708)] (.branch 102234361573 [(1,3512745915867792932863)] .nil .nil) .nil) (.branch 102680748031 [(1,115608244642633847714873343)] .nil .nil)))) (.branch 129294443429 [(1,35540185989252934270975)] (.branch 113914855801 [(1,501002834118503305314303)] (.branch 111822144913 [(1,1714606221998)] (.branch 103062235169 [(1,13574567171441158346068)] (.branch 103057432741 [(1,26511591079018845524)] .nil .nil) .nil) (.branch 113511068809 [(1,27848048881140)] (.branch 111822241721 [(1,3511516582683988)] .nil .nil) .nil)) (.branch 115636600081 [(1,1305494235208696785421)] (.branch 114330093497 [(1,2461899302437799)] (.branch 113916116921 [(1,234439956734357624148)] .nil .nil) .nil) (.branch 117791786041 [(1,1238496493229)] .nil .nil))) (.branch 130929393631 [(2,513941513132884)] (.branch 130905415873 [(1,513847392440148)] (.branch 130904261953 [(1,17991344767844866850815)] (.branch 129882704803 [(1,31864556911668)] .nil .nil) .nil) (.branch 130928619649 [(1,71978769856368383885311)] (.branch 130928392801 [(1,513937584541524)] .nil .nil) .nil)) (.branch 136364134561 [(1,133818670715860)] (.branch 132194265103 [(1,544112960113799943508)] (.branch 131710056733 [(1,1864203879912)] .nil .nil) .nil) (.branch 137421389857 [(1,526781994450)] .nil .nil))))) (.branch 200020066177 [(1,112601286937669893802164223)] (.branch 152471338937 [(1,5141082975290083771766100)] (.branch 151252440067 [(1,579801020255)] (.branch 150611811601 [(1,2309381111214)] (.branch 150169664401 [(1,2357863957314900)] (.branch 137437872127 [(1,2157957842890068)] .nil .nil) .nil) (.branch 151165485061 [(1,593374917359444)] (.branch 150617362993 [(1,41401385488940523323391)] .nil .nil) .nil)) (.branch 151387111387 [(1,2376979498257748)] (.branch 151280156407 [(1,9729229465457087828)] (.branch 151279723729 [(1,579905607626)] .nil .nil) .nil) (.branch 152470902713 [(3,74812389597844),(1,1168943587465)] (.branch 152470173187 [(1,9351503955468)] .nil .nil) .nil))) (.branch 178057944929 [(1,357855634685252948)] (.branch 174885650141 [(1,6009025183162342309887)] (.branch 157672275931 [(1,693450003056161743437823)] (.branch 157643400613 [(1,2417198809398)] .nil .nil) .nil) (.branch 176293638077 [(1,86501411749780)] (.branch 176262699827 [(1,1450998184918123894100)] .nil .nil) .nil)) (.branch 194820092773 [(1,3132349661859632468)] (.branch 192046824721 [(1,32307762970205)] (.branch 192011644267 [(1,3014838830517588)] .nil .nil) .nil) (.branch 200018445469 [(1,134595269362452)] .nil .nil)))) (.branch 226874067841 [(1,869683926722)] (.branch 205369497103 [(1,1806449200442064370663423)] (.branch 204512958719 [(1,100347691744788)] (.branch 203765448577 [(1,13104698285767349588)] (.branch 201595027327 [(1,113487911243702769784193023)] .nil .nil) .nil) (.branch 205343261731 [(1,787149169967)] (.branch 205323893251 [(1,805964722307924)] .nil .nil) .nil)) (.branch 206116487167 [(1,202268979406548)] (.branch 206099705857 [(1,14163063941936554442751)] (.branch 206087127041 [(3,1656751450818434388),(1,1580001307313)] .nil .nil) .nil) (.branch 206123247881 [(1,103565114327323988)] .nil .nil))) (.branch 261808024483 [(1,64230235339828)] (.branch 237458948059 [(1,1899671584471)] (.branch 233093582857 [(1,936929290828469588)] (.branch 228668033309 [(1,7856973797622349299711)] .nil .nil) .nil) (.branch 258588884231 [(1,468483492416038)] (.branch 238331205743 [(1,62477095598292991)] .nil .nil) .nil)) (.branch 261858787261 [(1,17245015554328651715924)] (.branch 261841495081 [(1,68975507030663245419860)] (.branch 261840986401 [(1,65780041724974420)] .nil .nil) .nil) (.branch 261858787327 [(1,36853348032173973759328255)] .nil .nil))))))
private def B16 : Prices := (.branch 580960851839 [(1,4782481729567545709908)] (.branch 410685460993 [(1,6297177068558)] (.branch 308004700207 [(1,17271730236368)] (.branch 302343268361 [(1,2659439513141752876761087)] (.branch 274842517603 [(1,276185214915663188)] (.branch 274827034723 [(1,38678466599057536418054143)] (.branch 272730423169 [(1,12027441833530000295)] .nil .nil) .nil) (.branch 300353776357 [(1,1151356142700)] (.branch 288018742369 [(1,70660598127860)] .nil .nil) .nil)) (.branch 302557995721 [(1,19002255773922644)] (.branch 302504903879 [(1,2490226615659863037268)] (.branch 302357885761 [(1,1186855487573844)] .nil .nil) .nil) (.branch 304904028193 [(1,74803121583348)] (.branch 302560313273 [(1,155667671683469497684)] .nil .nil) .nil))) (.branch 391258466083 [(1,53774154115507527090175)] (.branch 317768777839 [(1,19957574015104340)] (.branch 315342141349 [(1,79220673205884244)] (.branch 315286801099 [(1,43332687986581179465727)] .nil .nil) .nil) (.branch 384093648691 [(1,96492518549017940)] (.branch 352588962617 [(1,775351328445737765699583)] .nil .nil) .nil)) (.branch 403186972057 [(1,395660815245268)] (.branch 403140763657 [(1,1545372927350)] (.branch 392699073289 [(1,98654384790426964)] .nil .nil) .nil) (.branch 410664581167 [(2,6447981477096788),(1,1574214227805)] .nil .nil)))) (.branch 457338259669 [(1,1260541740380076674)] (.branch 412246600193 [(1,202275665161364)] (.branch 410736558247 [(1,25191842239148)] (.branch 410722217023 [(1,1612221609220948)] (.branch 410687834017 [(1,1453203104982)] .nil .nil) .nil) (.branch 412232163493 [(1,25059719503335681768210)] (.branch 412174249987 [(1,6471685290462548)] .nil .nil) .nil)) (.branch 451839303361 [(1,19003070129924)] (.branch 447287687393 [(1,3429205603345)] (.branch 412249747423 [(1,23899830280139066)] .nil .nil) .nil) (.branch 455664467897 [(1,8016134093073845848113151)] .nil .nil))) (.branch 523681473379 [(1,2055624343503700)] (.branch 474811524643 [(1,65257599043378658410495)] (.branch 472920618041 [(1,2079926874204367449227263)] (.branch 462546314047 [(1,121253740949536767)] .nil .nil) .nil) (.branch 523679884369 [(1,34487548979714721142100)] (.branch 523588115209 [(1,8028351099870)] .nil .nil) .nil)) (.branch 549684503041 [(1,92472638683010)] (.branch 549650809627 [(1,38678237209688259929571327)] (.branch 545356792573 [(1,74953266840079702163455)] .nil .nil) .nil) (.branch 580960297249 [(1,97734120862916)] .nil .nil))))) (.branch 806379978751 [(1,13276273274724759721300)] (.branch 635536949581 [(1,155918398297204)] (.branch 609769014103 [(1,20951503789492382203903)] (.branch 604686530579 [(1,1215281251686110548)] (.branch 602471748007 [(1,2421660093279720788)] (.branch 602447248657 [(1,662397755020030699896831)] .nil .nil) .nil) (.branch 605437550083 [(1,665685626208472853905407)] (.branch 605116000967 [(1,4864577554696459604)] .nil .nil) .nil)) (.branch 615984238687 [(1,21165057280096983842815)] (.branch 609883668481 [(1,612863153496085844)] (.branch 609772519637 [(1,1225502923305866580)] .nil .nil) .nil) (.branch 630573621121 [(1,154700728381684)] .nil .nil))) (.branch 782513489161 [(1,11998540167134)] (.branch 671780304317 [(1,86407958403885651284)] (.branch 670824248593 [(1,164575548988148)] (.branch 635655159511 [(1,155947399133364)] .nil .nil) .nil) (.branch 768137943889 [(1,768887088601031281)] (.branch 699670118437 [(1,42913100597468)] .nil .nil) .nil)) (.branch 806281519123 [(1,27703622048019868811263)] (.branch 806232309787 [(1,110807724912438583230463)] (.branch 785302303991 [(1,1422726143353539)] .nil .nil) .nil) (.branch 806373740593 [(1,3165285723074388)] .nil .nil)))) (.branch 894575374177 [(1,983596025829677546340351)] (.branch 821473324591 [(1,3148981077597)] (.branch 817908293443 [(1,12541260499458)] (.branch 815061794689 [(1,3124403546306)] (.branch 815022259873 [(1,56007903226664769814527)] .nil .nil) .nil) (.branch 821439562327 [(1,225795587573441194098687)] (.branch 821295614047 [(1,1806048154972212841938943)] .nil .nil) .nil)) (.branch 824497406209 [(1,828525350870799700)] (.branch 824314959877 [(1,50557984205788)] (.branch 821477513089 [(1,201535816544500)] .nil .nil) .nil) (.branch 887589041971 [(1,60994654520854662086655)] .nil .nil))) (.branch 945841340513 [(1,29701940335682900)] (.branch 914678343809 [(1,7180834784463188)] (.branch 911326328603 [(1,6986835185955)] (.branch 911162050243 [(1,13971151437058)] .nil .nil) .nil) (.branch 932206250869 [(1,936760389139912020)] (.branch 914678554553 [(1,28050142339624)] .nil .nil) .nil)) (.branch 1047360034057 [(1,4014880130550)] (.branch 1047236592739 [(1,263088173143348564)] (.branch 949794277681 [(1,58254049031100)] .nil .nil) .nil) (.branch 1047435149311 [(1,1027883026523860)] .nil .nil))))))
private def B17 : Prices := (.branch 272729642881 [(1,66909672386804)] B15 B16)
private def B18 : Prices := (.branch 2418303654313 [(1,159260204975098239997268)] (.branch 1612760218897 [(1,26552550853067595404628)] (.branch 1219766173699 [(1,306431284511561044)] (.branch 1204894278487 [(1,2649590538874460856909823)] (.branch 1161998368697 [(1,142538466560164)] (.branch 1099503239167 [(1,4951722378205154542807416831)] (.branch 1099373740291 [(1,17261633554222420)] .nil .nil) .nil) (.branch 1201635192229 [(1,18425072947510)] (.branch 1201509374209 [(1,301844787001283924)] .nil .nil) .nil)) (.branch 1209323855917 [(1,4635741447680)] (.branch 1209151835347 [(1,4635082035495)] (.branch 1204943715601 [(1,18475803639214)] .nil .nil) .nil) (.branch 1219620757633 [(1,276197193113195)] (.branch 1219543876223 [(1,5363610689960813571080191)] .nil .nil) .nil))) (.branch 1410356671489 [(1,5406367240706)] (.branch 1261095986347 [(1,19800888446963028)] (.branch 1231968520193 [(1,2231947891352732)] (.branch 1222343747743 [(1,18742604132058)] .nil .nil) .nil) (.branch 1410349101989 [(1,1550695236860345229246463)] (.branch 1343560606007 [(1,1477260508926465573650431)] .nil .nil) .nil)) (.branch 1570896996353 [(1,863609756764258082750463)] (.branch 1536371149087 [(1,52789310718772842070015)] (.branch 1536275872171 [(1,64611373823876)] .nil .nil) .nil) (.branch 1612464603193 [(1,1699051764730087467210068)] .nil .nil)))) (.branch 1822655141761 [(1,26416722399233889)] (.branch 1648993239811 [(1,6472848130671444)] (.branch 1642691543041 [(1,56442451638214971097087)] (.branch 1642658357251 [(1,289765661118866031527)] (.branch 1612760219647 [(1,25322485795417428)] .nil .nil) .nil) (.branch 1648697049091 [(1,101120085677580)] (.branch 1642879540831 [(1,6603622220057892180)] .nil .nil) .nil)) (.branch 1807047560047 [(1,473706675580960767)] (.branch 1742713425991 [(1,6166524430428)] (.branch 1736218460159 [(1,455139252019920895)] .nil .nil) .nil) (.branch 1822578208523 [(1,55892398394704)] .nil .nil))) (.branch 2323845826441 [(1,8908075668022)] (.branch 2181437637751 [(1,133794841782060)] (.branch 2094865778689 [(1,342626936247799)] (.branch 1822656292783 [(1,2004031787354005971140607)] .nil .nil) .nil) (.branch 2323571184643 [(1,79837297983757299482623)] (.branch 2198745383689 [(1,23673074869322663)] .nil .nil) .nil)) (.branch 2403270379759 [(1,603752789163562324)] (.branch 2403047179681 [(1,9211680855442)] (.branch 2323996737323 [(1,1277630717800062411341823)] .nil .nil) .nil) (.branch 2409788532493 [(1,82799703498666146791423)] .nil .nil))))) (.branch 3632346928801 [(1,14600368617322009940)] (.branch 3129958114057 [(1,3441425340857511137247231)] (.branch 2522332023769 [(1,661214206038900735)] (.branch 2463937396741 [(1,158462371343138903380)] (.branch 2439238041859 [(1,598426399602740)] (.branch 2439092617603 [(1,598390722185268)] .nil .nil) .nil) (.branch 2522294468611 [(1,618802909632564)] (.branch 2522192251171 [(1,6629762488791)] .nil .nil) .nil)) (.branch 2522737126093 [(1,86680587623795706036223)] (.branch 2522683970689 [(1,661306466812297215)] (.branch 2522649367747 [(1,154722494555148)] .nil .nil) .nil) (.branch 2798233780759 [(1,384586322397514849845247)] .nil .nil))) (.branch 3285303626083 [(1,112882173051653580652543)] (.branch 3130286526511 [(1,196598688726365524)] (.branch 3130073481001 [(1,11998615010502)] (.branch 3130067229241 [(1,107548291070971439218687)] .nil .nil) .nil) (.branch 3285182537731 [(1,211278831967274358100)] (.branch 3272092468471 [(1,210436974776126100820)] .nil .nil) .nil)) (.branch 3297972795401 [(1,226634964789519907291135)] (.branch 3285899042329 [(1,52831228071207327060)] (.branch 3285510506371 [(1,861276866182119423)] .nil .nil) .nil) (.branch 3408205813451 [(1,893440704761298943)] .nil .nil)))) (.branch 4611375824161 [(1,1131324202194164)] (.branch 4189727561731 [(1,17244961904418446726484)] (.branch 3768905160343 [(1,924638066004148)] (.branch 3729507382747 [(1,3659889911602388)] (.branch 3645163687903 [(1,228935720473310548)] .nil .nil) .nil) (.branch 4188973416451 [(1,1027694811502644)] (.branch 3813184963969 [(1,4192641206744523099602943)] .nil .nil) .nil)) (.branch 4397476016137 [(1,1104739788075291988)] (.branch 4214896326077 [(1,129256820666360)] (.branch 4189740595297 [(1,256970756511548)] .nil .nil) .nil) (.branch 4591490015647 [(1,281611387626348)] .nil .nil))) (.branch 5044659629641 [(1,173333185030076537765887)] (.branch 4840955255809 [(1,296911922356284)] (.branch 4647988316161 [(1,1140306466898164)] (.branch 4611680998997 [(1,2317105298952050004)] .nil .nil) .nil) (.branch 4878152096443 [(1,74798332145458)] (.branch 4844387564347 [(1,166451889264155684765695)] .nil .nil) .nil)) (.branch 5597134148803 [(1,192316064963469460373503)] (.branch 5596764231169 [(1,5492291298853844)] (.branch 5084295580267 [(1,311836795589708)] .nil .nil) .nil) (.branch 5641439540669 [(1,743047148772394920138068)] .nil .nil))))))
private def B19 : Prices := (.branch 14632186439683 [(1,14703669547836331348)] (.branch 10091025657253 [(1,2475664961246068)] (.branch 7626310025179 [(1,1870988059510580)] (.branch 7156622275001 [(1,7868789406964329822027775)] (.branch 6570766196737 [(1,1650716644965864788)] (.branch 6260567515009 [(1,1572788118543914324)] (.branch 6260317331551 [(1,6143458074695380)] .nil .nil) .nil) (.branch 6595943926049 [(1,184937703983696)] (.branch 6571786584487 [(1,28903023059623122879643647)] .nil .nil) .nil)) (.branch 7539321597349 [(1,7398587594198484)] (.branch 7399510661761 [(1,28364790870082)] (.branch 7290596138521 [(1,250502975866332646473727)] .nil .nil) .nil) (.branch 7598354196967 [(1,119304292031311188)] (.branch 7566979472603 [(1,856814906436277)] .nil .nil) .nil))) (.branch 9674986350593 [(1,10637759991051091252871167)] (.branch 8378911065409 [(1,5436834807748951)] (.branch 8378880256849 [(1,4606338135074116481318911)] (.branch 8377946816521 [(1,8221558475945940)] .nil .nil) .nil) (.branch 8796067856383 [(1,38685515547199293286776831)] (.branch 8794415165467 [(1,565592244161409799508)] .nil .nil) .nil)) (.branch 10089337903951 [(1,2644859395493330943)] (.branch 9856150792193 [(1,302255290960584)] (.branch 9778743832951 [(1,9596207281402580)] .nil .nil) .nil) (.branch 10090996786597 [(1,648978858852167800148)] .nil .nil)))) (.branch 13143036302167 [(1,1806365154814337245773823)] (.branch 12519832503049 [(1,786312253631493460)] (.branch 10748478225409 [(1,2700247031091549524)] (.branch 10662127016731 [(1,24154907223743)] (.branch 10168600284751 [(1,1397561781411258640105471)] .nil .nil) .nil) (.branch 12518853448291 [(1,430144529150613376729087)] (.branch 11194731591101 [(1,384648048570214717063167)] .nil .nil) .nil)) (.branch 13140730200067 [(1,805964785604108)] (.branch 12566345183521 [(1,770735837922620)] (.branch 12520634638621 [(1,430205730384335788310527)] .nil .nil) .nil) (.branch 13141233424387 [(1,451529342294754030780415)] .nil .nil))) (.branch 13191992043521 [(1,1813093580672476918054911)] (.branch 13191354314797 [(1,50566858206720)] (.branch 13189828110337 [(1,453199042990071156310015)] (.branch 13143569851663 [(1,825486285723645268)] .nil .nil) .nil) (.branch 13191966363649 [(1,906545025628871971569663)] (.branch 13191954300929 [(1,1813088393370131117375487)] .nil .nil) .nil)) (.branch 14467346848967 [(1,110916325842079)] (.branch 14313246940217 [(1,438939572833320)] (.branch 13635311723641 [(1,3574415156482146303)] .nil .nil) .nil) (.branch 14520420069049 [(1,55661610264686)] .nil .nil))))) (.branch 20177536027267 [(1,5069027504151385428)] (.branch 17592013553929 [(1,17263629300922324)] (.branch 17454580105471 [(1,4282190319208884)] (.branch 15250885218691 [(1,3831347719153177940)] (.branch 15250447249519 [(1,239452355747114324)] (.branch 15196722411361 [(1,3983729599803817983)] .nil .nil) .nil) (.branch 16757756284201 [(1,64238065756102)] (.branch 16757722745641 [(1,16444911921055700)] .nil .nil) .nil)) (.branch 17589988227073 [(1,17675921182891660628)] (.branch 17588930746369 [(1,269696938110990)] (.branch 17588825891683 [(1,19339118586833029990187007)] .nil .nil) .nil) (.branch 17590038552577 [(1,604389122549579132174335)] .nil .nil))) (.branch 19361466504451 [(1,5075492275342802943)] (.branch 19224108572161 [(1,4829506187643049300)] (.branch 18590746150751 [(1,4873452558942470143)] (.branch 18590710034471 [(1,4873443091276365823)] .nil .nil) .nil) (.branch 19275569336707 [(1,1182234919318028)] (.branch 19225379187907 [(1,1179156590191628)] .nil .nil) .nil)) (.branch 19512719465333 [(1,2509829837332604605780)] (.branch 19512702003187 [(1,1340902671364509644357631)] (.branch 19363860044999 [(1,5322697319525874774573055)] .nil .nil) .nil) (.branch 19516276228129 [(1,42916745287432340617822207)] .nil .nil)))) (.branch 26177808768961 [(1,6862355501930512383)] (.branch 25040587832401 [(1,98292654104784724)] (.branch 22565695733797 [(1,775351401505158695223295)] (.branch 20178201325201 [(1,5289594408193490943)] (.branch 20177537992987 [(1,19800890617117908)] .nil .nil) .nil) (.branch 25040381514529 [(1,6290678031255328084)] (.branch 24580364986921 [(1,98801793053348418900)] .nil .nil) .nil)) (.branch 25804109578249 [(1,886622453927838463557631)] (.branch 25799438614531 [(1,6796208366413638649861460)] (.branch 25602568470529 [(1,6281163464769780)] .nil .nil) .nil) (.branch 26176793870209 [(1,401377506009870)] .nil .nil))) (.branch 26383915426081 [(1,1618213479466300)] (.branch 26287272114223 [(1,103186305472363348)] (.branch 26287028236801 [(1,6603862283020129620)] (.branch 26282533961731 [(1,6447981665278004)] .nil .nil) .nil) (.branch 26287347322927 [(1,7225811011236135423705087)] (.branch 26287278852001 [(1,403071609064014)] .nil .nil) .nil)) (.branch 29263181931523 [(1,1005475274982315171774463)] (.branch 29161251311887 [(1,1875437679677611005268)] (.branch 27881634203519 [(1,7309003116647284735)] .nil .nil) .nil) (.branch 29264371749077 [(1,57436206952855124)] .nil .nil))))))
private def B20 : Prices := (.branch 6145486169209 [(1,211157296918183817510911)] B18 B19)
private def B21 : Prices := (.branch 1099301897731 [(1,1078781595640020)] B17 B20)
private def B22 : Prices := (.branch 58324903429319 [(1,15289523484575399935)] (.branch 44768935993687 [(1,12305991422054587357462527)] (.branch 37183766688001 [(1,597846748525772494164)] (.branch 33515777278729 [(1,4606373353989149806297087)] (.branch 33511653253123 [(1,1151451638056442358923263)] (.branch 30387937719739 [(1,1908524557800781140)] (.branch 29830595462119 [(1,7819911616821723135)] .nil .nil) .nil) (.branch 33515681389321 [(1,526240885387525460)] (.branch 33515645735041 [(1,18425421099049340956049407)] .nil .nil) .nil)) (.branch 35177828976643 [(1,8630294042269748)] (.branch 34903034965921 [(1,8562877911639284)] (.branch 33711618249653 [(1,8837298454437036031)] .nil .nil) .nil) (.branch 35179957592419 [(1,134856504104271)] (.branch 35177929621507 [(1,38678542659932729148178431)] .nil .nil) .nil))) (.branch 39422998716421 [(1,2417943921273820)] (.branch 39025216755163 [(1,1340896237461890593193983)] (.branch 39025207483517 [(1,1340895918890559792480255)] (.branch 38727390183679 [(1,1330662994386661903695871)] .nil .nil) .nil) (.branch 39032320966921 [(1,1341140336319206342524927)] (.branch 39025480980481 [(1,598390708367374)] .nil .nil) .nil)) (.branch 40362385165369 [(1,10580757096790491135)] (.branch 40357660178071 [(1,9901079297020084)] (.branch 39424576464769 [(1,2418040689839164)] .nil .nil) .nil) (.branch 42986066055893 [(1,5399508414658090324)] .nil .nil)))) (.branch 52761449214211 [(1,13831097342810128383)] (.branch 52572396750943 [(1,1806373797741094737281023)] (.branch 49163873840383 [(1,12888014544013361151)] (.branch 49160729474419 [(1,753797851941090)] (.branch 45131410797601 [(1,173003741390802)] .nil .nil) .nil) (.branch 52565032841089 [(1,9055170951119200020)] (.branch 51608218632211 [(1,50644865217743060)] .nil .nil) .nil)) (.branch 52758205466621 [(1,1812758136598284917014527)] (.branch 52574245901449 [(1,3301943038589138260)] (.branch 52572547162207 [(1,1806378965832773377458175)] .nil .nil) .nil) (.branch 52758270974209 [(1,828375198656380244)] .nil .nil))) (.branch 57242493994877 [(1,15005776345793036287)] (.branch 52767517903369 [(1,51782524235839444)] (.branch 52765820690437 [(1,7252079174784865758347263)] (.branch 52765669726213 [(1,7252058426419907485761535)] .nil .nil) .nil) (.branch 54537794016119 [(1,26759877597242388)] (.branch 52767867027457 [(1,1813090105300836392370175)] .nil .nil) .nil)) (.branch 58123188865061 [(1,15236645221842550783)] (.branch 58082074058689 [(1,31930957896437662673272831)] (.branch 57252928110601 [(1,219469557757302)] .nil .nil) .nil) (.branch 58311988597337 [(1,28611749071760020)] .nil .nil))))) (.branch 103203887843611 [(1,1582459613602034)] (.branch 77455225897087 [(1,4750587188354668)] (.branch 69806204108803 [(1,19188183277133421485228031)] (.branch 67023574908931 [(1,17569828020926808063)] (.branch 67023244188919 [(1,17569741324659982335)] (.branch 59661190318141 [(1,914804918211494)] .nil .nil) .nil) (.branch 67686228231169 [(1,17743538613431566335)] (.branch 67035700922401 [(1,11547975885709811944)] .nil .nil) .nil)) (.branch 77116334527369 [(1,2649697078259563775393791)] (.branch 74362917548449 [(1,291899239016845140)] (.branch 70368052118593 [(1,17263628786428148)] .nil .nil) .nil) (.branch 77399827482889 [(1,2659437822040402036785151)] (.branch 77399741652451 [(1,20289877875740114943)] .nil .nil) .nil))) (.branch 89554135911481 [(1,23476079404379275263)] (.branch 85865428938481 [(1,1380558562890482013524)] (.branch 80724779243617 [(1,309444987100530)] (.branch 78065109041281 [(1,306431574690041684)] .nil .nil) .nil) (.branch 89537815030637 [(1,43933221241699220)] (.branch 87469764933703 [(1,1341203062316778)] .nil .nil) .nil)) (.branch 100537379002369 [(1,1108427384077771776232)] (.branch 98309933773087 [(1,376854746130165)] (.branch 90246468799489 [(1,22140467012141300)] .nil .nil) .nil) (.branch 103197459256123 [(1,25317776670835508)] .nil .nil)))) (.branch 134071442866177 [(1,4606659699502101756379135)] (.branch 117078827630593 [(1,1795208690335758)] (.branch 109075586924141 [(1,836246166418413)] (.branch 105148763087161 [(1,3612883989393667939893247)] (.branch 105130135896067 [(1,422574926613191677268)] .nil .nil) .nil) (.branch 114505855057939 [(1,112368412430190804)] (.branch 114484986826703 [(1,30011552386699231231)] .nil .nil) .nil)) (.branch 134047112306689 [(1,32886224885907700)] (.branch 122021911573921 [(1,4192640956843156651900927)] (.branch 121069348234369 [(1,31737603223550427135)] .nil .nil) .nil) (.branch 134070606711049 [(1,35145805125661229055)] .nil .nil))) (.branch 157697777462809 [(1,604508146940766)] (.branch 154232667487891 [(1,40431168385945698303)] (.branch 148735470286919 [(1,38990111122894094335)] (.branch 140710607263777 [(1,32630313573183762746)] .nil .nil) .nil) (.branch 154992016408687 [(1,594136062899965)] (.branch 154910558952481 [(1,40608873566039179263)] .nil .nil) .nil)) (.branch 196655545693081 [(1,12351017099102516564)] (.branch 179110561918919 [(1,46952759143673102335)] (.branch 171730856713699 [(1,168525214055043284)] .nil .nil) .nil) (.branch 196655864104969 [(1,51552154839932993535)] .nil .nil))))))
private def B23 : Prices := (.branch 1125684824561929 [(1,4315125160820726)] (.branch 486295088178049 [(1,119304394966348020)] (.branch 307606031045689 [(1,80637075402441097215)] (.branch 234157507117441 [(1,14706340287013254484)] (.branch 227382988260733 [(1,14280864372044756308)] (.branch 210259426850329 [(1,55118247192252645375)] (.branch 209375966260471 [(1,115105654740111662407221247)] .nil .nil) .nil) (.branch 233299856578561 [(1,894316116884482)] (.branch 231631741267387 [(1,887921674858315)] .nil .nil) .nil)) (.branch 268142885208067 [(1,17244982565329289172308)] (.branch 268094299684867 [(1,589545599687949758008131583)] (.branch 241249354942081 [(1,14796627103114300)] .nil .nil) .nil) (.branch 297471325519873 [(1,77980323157081587711)] (.branch 297417112568021 [(1,38255372070650023073108)] .nil .nil) .nil))) (.branch 393311724214291 [(1,24123119085143180)] (.branch 309984032211277 [(1,10650970245037162219175935)] (.branch 309764988023809 [(1,81203033020513386495)] (.branch 308464304541409 [(1,1182446500742066)] .nil .nil) .nil) (.branch 322840768364929 [(1,3394440078808395)] (.branch 312222467261059 [(1,19149644658678284)] .nil .nil) .nil)) (.branch 444500293565639 [(1,55833978208308958548)] (.branch 422142898475041 [(1,1109632761705820)] (.branch 400676419671937 [(1,105034919358480252927)] .nil .nil) .nil) (.branch 463263481628977 [(1,121441742128146546687)] .nil .nil)))) (.branch 825731457286441 [(1,35561375601390186845)] (.branch 594942649876483 [(1,81768295174882333583998975)] (.branch 562944400171561 [(1,19342622305625530274152447)] (.branch 562845750335521 [(1,8837428741268127060)] (.branch 536188599353353 [(1,18423299989685583063547903)] .nil .nil) .nil) (.branch 594942500472961 [(1,155960606843983888383)] (.branch 594834223972991 [(1,20438348308044284258418687)] .nil .nil) .nil)) (.branch 801352837777027 [(1,210069838306220965887)] (.branch 722102220440773 [(1,185761262205021778695508)] (.branch 620080371943969 [(1,8776522187514637)] .nil .nil) .nil) (.branch 804298749117187 [(1,27635494589376216292130815)] .nil .nil))) (.branch 972413973483361 [(1,61072783742613648724)] (.branch 844280789766409 [(1,142032151146989032)] (.branch 844132838811649 [(1,3474459480501685627213140)] (.branch 837689830676449 [(1,3211144350926386)] .nil .nil) .nil) (.branch 933197644646401 [(1,244632163358186143743)] (.branch 933196299463321 [(1,3663106540826689364)] .nil .nil) .nil)) (.branch 1072502725435681 [(1,1077742258750342780244)] (.branch 1072500599595169 [(1,16839689414443613524)] (.branch 1063999245698167 [(1,16706206823122152788)] .nil .nil) .nil) (.branch 1116897052337089 [(1,292787860887853858815)] .nil .nil))))) (.branch 2476791585249859 [(1,37977470973831170)] (.branch 1675076126785441 [(1,439111156180042645503)] (.branch 1301583395995759 [(1,1277287172603838164)] (.branch 1239936065610241 [(1,325041799983331016703)] (.branch 1238397977989129 [(1,324638599541982232575)] (.branch 1238395801013521 [(1,324638028860888449023)] .nil .nil) .nil) (.branch 1291596248306521 [(1,19804475807366654)] (.branch 1261574344081921 [(1,4836034985647362)] .nil .nil) .nil)) (.branch 1651453120285009 [(1,432918526763993399295)] (.branch 1651163721226249 [(1,6329460931367286)] (.branch 1432866331624201 [(1,332276852602222099218)] .nil .nil) .nil) (.branch 1651462897795699 [(1,25322431099534050)] .nil .nil))) (.branch 1944906215120293 [(1,509845494856494088191)] (.branch 1832094033395713 [(1,6638381334543974241)] (.branch 1682064914188801 [(1,412666592280985844)] (.branch 1675076135040961 [(1,439111158344177680383)] .nil .nil) .nil) (.branch 1937082774510649 [(1,118807743503319804)] (.branch 1866059823274561 [(1,7153229322552482)] .nil .nil) .nil)) (.branch 2460498166577569 [(1,37727638554189390)] (.branch 2251370219444737 [(1,309425966838511638218276863)] (.branch 2157543578101469 [(1,1058634715655120788)] .nil .nil) .nil) (.branch 2476342884976369 [(1,649158429239245275135)] .nil .nil)))) (.branch 3302327408904211 [(1,453868423101696174133870591)] (.branch 2583177176540929 [(1,2534957869245498324)] (.branch 2498083340423329 [(1,9805809805608374100)] (.branch 2497633003126997 [(1,85818016526725742797520895)] (.branch 2476795930816531 [(1,38888998508393958740)] .nil .nil) .nil) (.branch 2582724503053369 [(1,648835493289738098004)] (.branch 2498088269660161 [(1,85833659365692964232757247)] .nil .nil) .nil)) (.branch 3205404426375169 [(1,840277537947692302335)] (.branch 3146286669108361 [(1,824780172586742185983)] (.branch 2583192781825153 [(1,677168488598772908031)] .nil .nil) .nil) (.branch 3276528057756841 [(1,858922171172609327103)] .nil .nil))) (.branch 3569077822663681 [(1,935612336744347992063)] (.branch 3376531455891457 [(1,116016737415752594726322175)] (.branch 3364778309851009 [(1,882056445257582903295)] (.branch 3302906207015851 [(1,865837044731963244543)] .nil .nil) .nil) (.branch 3377147815657729 [(1,3393646308453155558740)] (.branch 3377123259728137 [(1,885292599798172745727)] .nil .nil) .nil)) (.branch 3789025441525249 [(1,993270285343194873855)] (.branch 3746522347344001 [(1,14361668998152002)] (.branch 3732117331717319 [(1,1831225570762631188)] .nil .nil) .nil) (.branch 4290285915996193 [(1,1124672711162906017791)] .nil .nil))))))
private def B24 : Prices := (.branch 206395475482627 [(1,7091694537922022249332735)] B22 B23)
private def B25 : Prices := (.branch 20825292762414277 [(1,20436553964182543828)] (.branch 9007128383586337 [(1,618965149414026569718956031)] (.branch 6553056048941299 [(1,6430732336027728084)] (.branch 4959743155347493 [(1,1300166909715413204991)] (.branch 4952685736404451 [(1,18985295322883727)] (.branch 4921697036143369 [(1,75466021220864990)] (.branch 4921696556665729 [(1,1236435171227639993684)] .nil .nil) .nil) (.branch 4957143911251969 [(1,311335075727483663700)] (.branch 4956236084521087 [(1,18998904990664165)] .nil .nil) .nil)) (.branch 5046328853648161 [(1,77377042422605134)] (.branch 4996137050211721 [(1,1309707350890701389823)] (.branch 4995261531953281 [(1,840345711432597671)] .nil .nil) .nil) (.branch 6434393841340417 [(1,394642822268878908)] (.branch 5165449576427617 [(1,1354091613763041230847)] .nil .nil) .nil))) (.branch 7809636614247289 [(1,5255216043964347156)] (.branch 7465523790738049 [(1,29304669386577088340)] (.branch 7328374748939401 [(1,1797894605073133044)] (.branch 6729480893431081 [(1,103185373699276574)] .nil .nil) .nil) (.branch 7746910751637427 [(1,2030806172077241663487)] (.branch 7578050806065211 [(1,1986540550505158672383)] .nil .nil) .nil)) (.branch 8580571815215203 [(1,538905673045195896148)] (.branch 8580520943419657 [(1,2249332082191802564607)] (.branch 8579017301170177 [(1,294772789922752741964251135)] .nil .nil) .nil) (.branch 8580586591684609 [(1,2155626404345129719124)] .nil .nil)))) (.branch 14986089836068993 [(1,3928513533986470100991)] (.branch 10990774830311281 [(1,2881165677117120446463)] (.branch 9990455195721961 [(1,2618937886827337744383)] (.branch 9518453297303809 [(1,2335193875605201140)] (.branch 9517344973774919 [(1,4669843933798893588)] .nil .nil) .nil) (.branch 10412637038009209 [(1,39915108645701966)] (.branch 10092691998114049 [(1,154754610637748750)] .nil .nil) .nil)) (.branch 14656649930821681 [(1,230128946113808153940)] (.branch 12868787657519107 [(1,11657141804226538770)] (.branch 12585978403422217 [(1,3299338722586713653247)] .nil .nil) .nil) (.branch 14656749348981139 [(1,3842178901339311702015)] .nil .nil))) (.branch 19824961347065857 [(1,5196994667365232017407)] (.branch 17158034568792067 [(1,589545578692795119913926655)] (.branch 17023987708735393 [(1,4176551651209749748)] (.branch 15273264698116171 [(1,4003794701022965530623)] .nil .nil) .nil) (.branch 19741759000740001 [(1,4959551018511237371220)] (.branch 17161041853285147 [(1,4498664155587581575167)] .nil .nil) .nil)) (.branch 20665542237824041 [(1,81119141797538635604)] (.branch 20665540224562081 [(1,5417347376627602161663)] (.branch 20184571508133889 [(1,5291264313428250198015)] .nil .nil) .nil) (.branch 20665593764850049 [(1,5417361411892851245055)] .nil .nil))))) (.branch 41323596577872649 [(1,10832732901309847699455)] (.branch 30993324769596289 [(1,8124714128401049583615)] (.branch 26912214647543809 [(1,103163489482251266)] (.branch 25171956757626907 [(1,6598677432271347908607)] (.branch 25171956551122963 [(1,6598677378137578012671)] (.branch 22925861170628833 [(1,6009876950713324797951)] .nil .nil) .nil) (.branch 26423411448217633 [(1,5983886407965593195)] (.branch 25737576132526081 [(1,6746951157684916977663)] .nil .nil) .nil)) (.branch 30552036195058171 [(1,8009032976317329178623)] (.branch 29731391939295349 [(1,7793906008534639968255)] (.branch 26913245250920449 [(1,6602716168225816820)] .nil .nil) .nil) (.branch 30552063919598317 [(1,27675469593629983152)] .nil .nil))) (.branch 39373581597009067 [(1,38638608073864897748)] (.branch 36028726135226401 [(1,138110116851701202)] (.branch 34047975350898403 [(1,2138394441238291166548)] (.branch 31232915036031013 [(1,8187521279205313871871)] .nil .nil) .nil) (.branch 38076329410822273 [(1,583837050965941518)] (.branch 37751796031098067 [(1,9896406818776171675647)] .nil .nil) .nil)) (.branch 39962012511348049 [(1,10039310065784205333844)] (.branch 39961812429364381 [(1,39215858597349579220)] (.branch 39476364824873089 [(1,10348492180651531042815)] .nil .nil) .nil) (.branch 41323592552078209 [(1,9358204344101403637)] .nil .nil)))) (.branch 72044397717362689 [(1,72396358615011244856660)] (.branch 58626881001453529 [(1,15368685093245033906175)] (.branch 51475152164405251 [(1,197321416630220127)] (.branch 50343913003810873 [(1,13197354730470997491711)] (.branch 43617892785996829 [(1,2675230757541138844)] .nil .nil) .nil) (.branch 54034397262778369 [(1,848412082888637431124)] (.branch 52837248707598337 [(1,1815474041678024992951894015)] .nil .nil) .nil)) (.branch 62245893692569441 [(1,3817748146477592380)] (.branch 59933431555627079 [(1,15711189481718304997375)] (.branch 58626933467337311 [(1,15368698846861672054783)] .nil .nil) .nil) (.branch 71494503441104929 [(1,274062263190902226)] .nil .nil))) (.branch 92429265977425957 [(1,24229777500386350071807)] (.branch 79370218227499897 [(1,20806426487029732999167)] (.branch 76152658672746883 [(1,19962962555108558897151)] (.branch 72057024921207049 [(1,17677990114002796020)] .nil .nil) .nil) (.branch 92429083595663173 [(1,24229729690101526822911)] (.branch 91624686744125653 [(1,24018861881852075180031)] .nil .nil) .nil)) (.branch 113787527319198721 [(1,29828717561564029517823)] (.branch 107224509182255041 [(1,379409801721825528)] (.branch 105693834378280969 [(1,27707004519260086337535)] .nil .nil) .nil) (.branch 117253199397355921 [(1,1797882390759457454)] .nil .nil))))))
private def B26 : Prices := (.branch 955555881796734289 [(1,250493241077723113455615)] (.branch 239767376510912641 [(1,60234680016906821555540)] (.branch 183373439716789199 [(1,48070246981117987782655)] (.branch 158740436144622187 [(1,41612852892695838588927)] (.branch 142963101753415681 [(1,2192100893552373774)] (.branch 137280346708283521 [(1,35987219207496275329023)] (.branch 119449297712515201 [(1,31312916699549584850943)] .nil .nil) .nil) (.branch 158514974247464689 [(1,2488896448984192236884)] (.branch 142963103834320801 [(1,2244711347670615670100)] .nil .nil) .nil)) (.branch 166602193111371649 [(1,638641740260257986)] (.branch 165324644892101689 [(1,43338863710595105161215)] (.branch 158740578891859141 [(1,2492438742707377659220)] .nil .nil) .nil) (.branch 176070924839224357 [(1,46155936521053629841407)] (.branch 175820344833322199 [(1,46090248475986414534655)] .nil .nil) .nil))) (.branch 211387257343510561 [(1,55413901189057232502783)] (.branch 205138078064541697 [(1,53775716336151218618367)] (.branch 184824676682271397 [(1,48450680044197353095167)] (.branch 183406871348413441 [(1,48079010882758493077503)] .nil .nil) .nil) (.branch 211348390256713321 [(1,829612881221018689364)] (.branch 209736202642849801 [(1,54981087105607218233343)] .nil .nil) .nil)) (.branch 215344248616648969 [(1,825486286363821046)] (.branch 215306511897335809 [(1,52821864252146385140)] (.branch 211387666609078291 [(1,51860440874760540724)] .nil .nil) .nil) (.branch 234465089697181561 [(1,61463616473577963126783)] .nil .nil)))) (.branch 549057109388433409 [(1,143932026883521487568895)] (.branch 410276155326889987 [(1,107551432462012248752127)] (.branch 304610027436641617 [(1,298923973591157640148)] (.branch 272415688062177409 [(1,71412138131371434704895)] (.branch 248982870015837049 [(1,65269365477431587373055)] .nil .nil) .nil) (.branch 317423640143296549 [(1,83210702721724330541055)] (.branch 315868707769876489 [(1,82803086529626502332415)] .nil .nil) .nil)) (.branch 430690178404434721 [(1,112902846127652135501823)] (.branch 422697921188732929 [(1,110807723852099204939775)] (.branch 419472401024286739 [(1,109962173094110622908415)] .nil .nil) .nil) (.branch 476145143328206959 [(1,1869028402610988383060)] .nil .nil))) (.branch 634847279045306479 [(1,9967948744050038795604)] (.branch 609216986982795647 [(1,4670663566868099959)] (.branch 609110228383082567 [(1,159674591709254796443647)] (.branch 549157677159284737 [(1,143958390121243538096127)] .nil .nil) .nil) (.branch 609220598880279413 [(1,159703524672871966441471)] (.branch 609220053682104307 [(1,2335343539114733175)] .nil .nil) .nil)) (.branch 913683923683856597 [(1,239516758490180903763967)] (.branch 666530835427492729 [(1,174727059322304653950975)] (.branch 639506248378616041 [(1,167642725974963923451903)] .nil .nil) .nil) (.branch 931362392391549631 [(1,3570222504167606917)] .nil .nil))))) (.branch 5116049984881444681 [(1,1341141807236761434456063)] (.branch 1862724781141002301 [(1,488302125027426907193343)] (.branch 1259775087983240911 [(1,330242480664278705373183)] (.branch 1098315352171085827 [(1,287916779679537123033087)] (.branch 1089734765864681473 [(1,285667430462831060058111)] (.branch 1089535197248612479 [(1,285615114747540269694975)] .nil .nil) .nil) (.branch 1218220454384236757 [(1,37358760601116593880)] (.branch 1100061501753927913 [(1,288374522315781678825471)] .nil .nil) .nil)) (.branch 1722693700292976673 [(1,451593817369602076966911)] (.branch 1641171662155677697 [(1,430223304204137974202367)] (.branch 1478594462919877813 [(1,22671781764771459798)] .nil .nil) .nil) (.branch 1722697223263715329 [(1,451594740895243391205375)] .nil .nil))) (.branch 2933975071197552839 [(1,368538564676505410475348)] (.branch 2558037266383506769 [(1,670574121158837998452735)] (.branch 2179469527467950083 [(1,571334859808558306557951)] (.branch 2179070390236592509 [(1,571230228378181306679295)] .nil .nil) .nil) (.branch 2665642715542419493 [(1,698782244023152015572991)] (.branch 2645194350485881729 [(1,693421827813770979966975)] .nil .nil) .nil)) (.branch 3574417823270571983 [(1,937012185863440821911551)] (.branch 3381583352567978497 [(1,53095367413120686374228)] (.branch 3282343317893545987 [(1,860446606725885719216127)] .nil .nil) .nil) (.branch 3910671871996395853 [(1,1025159167212623194488831)] .nil .nil)))) (.branch 18444474670973460481 [(1,4835108368147666824331263)] (.branch 13528774565928388201 [(1,3546487079810731396562943)] (.branch 7821343664535896767 [(1,2050318313596098122088447)] (.branch 7760239497785442637 [(1,2034300222907467074633727)] (.branch 7504262240857948799 [(1,1967197320867466129965055)] .nil .nil) .nil) (.branch 10664493399052138369 [(1,2795632957601123760603135)] (.branch 9151314436407951361 [(1,2245122475065417400564)] .nil .nil) .nil)) (.branch 15180217747094929519 [(1,14896853682482490834644)] (.branch 15008514321970763641 [(1,235653686207370283515220)] (.branch 13782140751095267329 [(1,865591943919455296353620)] .nil .nil) .nil) (.branch 17571884376512807041 [(1,994838992393340460166)] .nil .nil))) (.branch 216460976103106822657 [(1,56743946119572834918596607)] (.branch 40637668030330175599 [(1,2552262286534230121887060)] (.branch 35146091473485692929 [(1,134726683981695156226)] (.branch 26846233659352942957 [(1,26345103964378354688468)] .nil .nil) .nil) (.branch 147572826618903134209 [(1,9051133365959392231484)] (.branch 77980390004147093717 [(1,20442091357247135735349247)] .nil .nil) .nil)) (.branch 432922024501250621569 [(1,113487911190855842940583935)] (.branch 338598634147094200357 [(1,88761600349855862058385407)] (.branch 220505227258299949057 [(1,57804122294399781845598207)] .nil .nil) .nil) (.branch 41910884050241868906463 [(1,642633555437041989899098)] .nil .nil))))))
private def B27 : Prices := (.branch 117253760811728131 [(1,6638366765956300338)] B25 B26)
private def B28 : Prices := (.branch 4758673644303361 [(1,1167461267402424564)] B24 B27)
private def B29 : Prices := (.branch 29269706035201 [(1,7180834547302644)] B21 B28)
private def B30 : Prices := (.branch 78822880441 [(1,4950497280390484)] B14 B29)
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
def table := B30
theorem valid : table.valid=true := C30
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
private def a4 : Tree := (.step 1 true [] [a0,a0])
private def a28 : Tree := (.step 1 true [] [a4])
private def a11 : Tree := (.step 1 true [] [a28])
private def a27 : Tree := (.step 1 true [] [(.step 1 true [] [a11])])
private def a2 : Tree := (.step 1 true [] [a0])
private def a1 : Tree := (.step 1 true [] [a2])
private def a39 : Tree := (.step 1 true [] [a4,a1])
private def a3 : Tree := (.step 1 true [] [a1])
private def a60 : Tree := (.step 1 true [] [(.step 1 true [] [a3,a0])])
private def a12 : Tree := (.step 1 true [] [a3])
private def a45 : Tree := (.step 1 true [] [a0,a4])
private def a23 : Tree := (.step 1 true [] [a0,a1])
private def a14 : Tree := (.step 1 true [] [a23])
private def a17 : Tree := (.step 1 true [] [a2,a1])
private def a7 : Tree := (.step 1 true [] [a0,a2])
private def a5 : Tree := (.step 1 true [] [a12])
private def a62 : Tree := (.step 1 true [] [a0,a0,a1])
private def a8 : Tree := (.step 1 true [] [a2,a2])
private def a26 : Tree := (.step 1 true [] [a1,a1])
private def a59 : Tree := (.step 1 true [] [a26])
private def a58 : Tree := (.step 1 true [] [a1,a3])
private def a16 : Tree := (.step 1 true [] [a2,a0])
private def a13 : Tree := (.step 1 true [] [a0,a0,a0])
private def a47 : Tree := (.step 1 true [] [(.step 1 true [] [a13])])
private def a51 : Tree := (.step 1 true [] [a3,a2])
private def a6 : Tree := (.ref 0)
private def a15 : Tree := (.step 1 true [] [a7])
private def a54 : Tree := (.step 1 true [] [a15])
private def a25 : Tree := (.step 1 true [] [a54])
private def a24 : Tree := (.step 1 true [] [a4,a2])
private def a38 : Tree := (.step 1 true [] [a2,a0,a0])
private def a9 : Tree := (.step 1 true [] [a5])
private def a41 : Tree := (.step 1 true [] [a4,a0])
private def a22 : Tree := (.step 1 true [] [a0,a3])
private def a44 : Tree := (.step 1 true [] [a22])
private def a57 : Tree := (.step 1 true [] [a24])
private def a32 : Tree := (.step 1 true [] [(.step 1 true [] [a14])])
private def a31 : Tree := (.step 1 true [] [a1,a2])
private def a34 : Tree := (.step 1 true [] [a16])
private def a40 : Tree := (.step 1 true [] [a0,a2,a0])
private def a19 : Tree := (.step 1 true [] [a0,a0,a2])
private def a52 : Tree := (.step 1 true [] [a2,a0,a1])
private def a68 : Tree := (.step 1 true [] [a19])
private def a56 : Tree := (.step 1 true [] [a9])
private def a10 : Tree := (.ref 1)
private def a67 : Tree := (.step 1 true [] [a34])
private def a66 : Tree := (.step 1 true [] [a2,a4])
private def a29 : Tree := (.step 1 true [] [a2,a12])
private def a37 : Tree := (.step 1 true [] [a1,a0])
private def a20 : Tree := (.step 1 true [] [a56])
private def a50 : Tree := (.step 1 true [] [a8])
private def a18 : Tree := (.step 1 true [] [a50])
private def a55 : Tree := (.step 1 true [] [a18])
private def a64 : Tree := (.step 1 true [] [a37])
private def a63 : Tree := (.step 1 true [] [a20])
private def a36 : Tree := (.step 1 true [] [a2,a7])
private def a46 : Tree := (.step 1 true [] [a2,a3])
private def a42 : Tree := (.step 1 true [] [a7,a1])
private def a33 : Tree := (.step 1 true [] [a2,a2,a2])
private def a53 : Tree := (.step 1 true [] [a17])
private def a49 : Tree := (.ref 3)
private def a21 : Tree := (.ref 2)
private def a30 : Tree := (.step 1 true [] [a0,a12])
private def a43 : Tree := (.step 1 true [] [a2,a0,a2])
private def a35 : Tree := (.step 1 true [] [a0,a2,a2])
private def a61 : Tree := (.step 1 true [] [a0,a5])
private def a65 : Tree := (.ref 4)
private def a48 : Tree := (.step 1 true [] [a16,a2])
private def atom (i : Nat) : Tree := (if i<34 then (if i<17 then (if i<8 then (if i<4 then (if i<2 then (if i<1 then a0 else a1) else (if i<3 then a2 else a3)) else (if i<6 then (if i<5 then a4 else a5) else (if i<7 then a6 else a7))) else (if i<12 then (if i<10 then (if i<9 then a8 else a9) else (if i<11 then a10 else a11)) else (if i<14 then (if i<13 then a12 else a13) else (if i<15 then a14 else (if i<16 then a15 else a16))))) else (if i<25 then (if i<21 then (if i<19 then (if i<18 then a17 else a18) else (if i<20 then a19 else a20)) else (if i<23 then (if i<22 then a21 else a22) else (if i<24 then a23 else a24))) else (if i<29 then (if i<27 then (if i<26 then a25 else a26) else (if i<28 then a27 else a28)) else (if i<31 then (if i<30 then a29 else a30) else (if i<32 then a31 else (if i<33 then a32 else a33)))))) else (if i<51 then (if i<42 then (if i<38 then (if i<36 then (if i<35 then a34 else a35) else (if i<37 then a36 else a37)) else (if i<40 then (if i<39 then a38 else a39) else (if i<41 then a40 else a41))) else (if i<46 then (if i<44 then (if i<43 then a42 else a43) else (if i<45 then a44 else a45)) else (if i<48 then (if i<47 then a46 else a47) else (if i<49 then a48 else (if i<50 then a49 else a50))))) else (if i<60 then (if i<55 then (if i<53 then (if i<52 then a51 else a52) else (if i<54 then a53 else a54)) else (if i<57 then (if i<56 then a55 else a56) else (if i<58 then a57 else (if i<59 then a58 else a59)))) else (if i<64 then (if i<62 then (if i<61 then a60 else a61) else (if i<63 then a62 else a63)) else (if i<66 then (if i<65 then a64 else a65) else (if i<67 then a66 else (if i<68 then a67 else a68)))))))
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

namespace PP77After6121
open Finset OMA.ElevenCensusReplay OMA.ElevenPartitionBridge OMA.ElevenReplaySound
open OMA.ElevenGuidedFullChunks

def residual : Node := ⟨[37,71,127,751,1951,6121],[1],2306947746721879839,62,6122⟩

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
theorem uniform (closed : Closed true (81,residual)) : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1.H4 := by
  refine ⟨0,?_⟩
  intro p U prime large pr bal no total
  have hp : Odd p := prime.odd_of_ne_two (by omega)
  have dvd : 257 ∣ (2:Nat)^(8*p)+1 := by
    have h := hp.nat_add_dvd_pow_add_pow (256:Nat) 1
    rw [one_pow] at h
    rw [pow_mul,show (2:Nat)^8=256 by decide]
    exact h
  have restored : (2^(8*p)+1)*2^62*(∏ r∈U,(r+1)) =
      2^(8*p+1)*2306947746721879839*(∏r∈U,r) := by
    calc
      _ = ((2^(8*p)+1)/257*257)*2^62*(∏r∈U,(r+1)) := by rw [Nat.div_mul_cancel dvd]
      _ = 257*(((2^(8*p)+1)/257)*2^62*(∏r∈U,(r+1))) := by ring
      _ = _ := by rw [bal];ring
  let O := ([37,71,127,751,1951,6121] : List Nat).toFinset
  have disj : Disjoint O U := by
    apply Finset.disjoint_left.mpr
    intro r slot mem
    have h : ∀q∈O,q≤6121 := by decide
    exact (h r slot).not_gt (pr r mem).1
  have den : denominator 1 O=2306947746721879839 := by decide
  have state : State (8*p) 62 1 O U :=
    ⟨by decide,fun r h=>⟨(pr r h).2.1,by have := (pr r h).1;omega⟩,
     disj,no,total,by simpa only [den] using restored⟩
  have st : Realizes true (8*p) residual U := by
    refine ⟨state,den.symm,by decide,by decide,single_cost total,by decide,
      fun r h=>(pr r h).1,?_,by decide⟩
    apply Finset.disjoint_left.mpr
    intro r old mem
    have h : ∀q∈(excluded true).toFinset,q≤6121 := by decide
    exact (h r old).not_gt (pr r mem).1
  exact (close closed (8*p) U (by omega) st).elim
end PP77After6121

namespace PP77After6121
open OMA.ElevenGuidedFullChunks OMA.ElevenCensusReplay
private def box0 : Box := ((75,⟨[71, 751, 1951, 6143, 8191, 9397, 391711, 524287],[],2596152522090669769514959423824419,112,524288⟩),PP77ShapeBook.unpack 31 0x4fc17f09a4c3e632581fe1f0f8ee4a2a07fd0c761fddc87c1e1f1303fc4b3)
private def box1 : Box := ((76,⟨[71, 751, 6143, 8191, 9397, 12241, 249727],[],19807080884077631136211278419,95,249728⟩),PP77ShapeBook.unpack 37 0xff0f87c3e21b2581fe07f84c5203fc3e07f81fe0319c82feddd0fe583e130f98d4065)
private def box2 : Box := ((76,⟨[71, 751, 1951, 6143, 8191, 9397, 391711],[],4951777408348232493872553437,93,391712⟩),PP77ShapeBook.unpack 34 0x3fc161f03fc13f03e930f87ee7730fa987878781fe2dc81feabab49ecc3c3c3c3e3b5)
private def box3 : Box := ((75,⟨[37, 71, 127, 751, 6143, 8191, 24481, 499423],[],39614300196325257080205809357,96,499424⟩),PP77ShapeBook.unpack 43 0xf0f0f03fc3e1e09fa82fe0bf8878787827ebaa207f87c0ff85a881fe5b4d884c1ea3516b52335)
private def box4 : Box := ((74,⟨[37, 71, 127, 751, 8191, 24571, 391711, 499423],[],2535309119486957069709021271999,102,499424⟩),PP77ShapeBook.unpack 48 0x1fe07f87c3c3e09f87c3f4720fc4c52878787c13f516e61f0f03fe762a07fc8e861f0fec8ec3c0ff0f88ca)
private def box5 : Box := ((72,⟨[37, 71, 127, 751, 12241, 499423, 524287, 786271, 1048447],[],170141446062393176142350964721087241251,128,1048448⟩),PP77ShapeBook.unpack 45 0x27e07f8787827eba1314583e21e1f04fc3e1f91da87d5b607f8a61e430f8ec43e1e1e1e1e1f0f896f64b603)
private def box6 : Box := ((75,⟨[37, 71, 127, 751, 8191, 12241, 24571, 499423],[],79228612246375111983855774769,97,499424⟩),PP77ShapeBook.unpack 46 0x1e07f81fe1f0180c161f0f0fc8d41e1f758787c3f2321e1f0f878781fe09f94930f1983c3c3c0ff0261e1ed3)
private def box7 : Box := ((75,⟨[37, 71, 127, 751, 12241, 15607, 24571, 262111],[],79228468615996569779815974841,97,262112⟩),PP77ShapeBook.unpack 27 0x4fc8607f87d160787878781fe04c0ff04c09fc6c07f976223)
private def box8 : Box := ((75,⟨[37, 71, 127, 751, 8191, 15607, 24571, 391711],[],79228568623857809886506418391,97,391712⟩),PP77ShapeBook.unpack 18 0x3fc1607f81febb04fc0fb5728b0f9cd67603)
private def box9 : Box := ((74,⟨[37, 751, 6143, 8191, 15607, 36067, 97927, 131071],[],2596155722934010646590699773291391,112,131072⟩),PP77ShapeBook.unpack 50 0x1f0f0f827f200c3e07f84b90f03fc13f151609f80ff03fdaa07fca4d43e07f8d307c0ff2d9cd43c0ff5098)
private def box10 : Box := ((66,⟨[37, 6143, 262111, 499423, 783421, 1048573, 4194271, 6152191, 18466303],[],2993155527084985404872776939222072932494299190853229,172,18466304⟩),PP77ShapeBook.unpack 31 0x13f01febb09813f03fc261301fe1fdd981fe13143f1b287c3e1f9d19)
private def box11 : Box := ((66,⟨[37, 751, 6143, 262111, 499423, 1048573, 4194271, 6267367, 18466303],[],2923003453150178836289696496822542811370367295463,162,18466304⟩),PP77ShapeBook.unpack 51 0x7fa87c3e09f8a43281fe07fa81fe09f937b907c3e09fa8b0b01fe07f87c26a50983e1f0f0f0f87f6446a)
private def box12 : Box := ((67,⟨[37, 751, 6143, 36067, 262111, 499423, 1048573, 4194271, 6267367],[],5708991428591174968181800306801997756545803307,153,6267368⟩),PP77ShapeBook.unpack 37 0x4fc0ff0f03fc20981607f87d76a1f1987c7360f0f878781fe09f85098878787ff6bb)
private def box13 : Box := ((68,⟨[37, 751, 6143, 36067, 262111, 499423, 783421, 1048573, 4194271],[],713624042437330841603492212623758571092273641,150,4194272⟩),PP77ShapeBook.unpack 31 0x7f82fe07f920b03fc361f098787e64761f0fa87c0ff2181f1daa456)
private def box14 : Box := ((71,⟨[37, 751, 6143, 36067, 131071, 262111, 391711, 499423, 524287],[],5575201594183496707094708533941992000001889,143,524288⟩),PP77ShapeBook.unpack 36 0x787c3e0b0f03fc3e07f8cc3fa1b1d8787cb721e1f0ffac3e761e1e1e1e1ff307878787c06)
private def box15 : Box := ((66,⟨[37, 6143, 15607, 36067, 524221, 1048573, 4194271, 6152191, 6267367],[],2923003413184120555552462868810918876744367163513,162,6267368⟩),PP77ShapeBook.unpack 46 0x13f04fc3e3b01fe09aef407f82fe1f09a827e1f2dc8ef61f06c3c3eeb58181e1f618543c3c0ff03fdb2a)
private def box16 : Box := ((75,⟨[37, 751, 6143, 8191, 12241, 15607, 36067, 131071],[],324522779258378428062911719187353,109,131072⟩),PP77ShapeBook.unpack 55 0xf0f87c3e1e1e1f04fc09f8781fe04fc14827e1f9085160f04fc0ff0ec07fa44aa7b058787878787c3e2b0f98c47203)
private def box17 : Box := ((73,⟨[71, 751, 6143, 12241, 75181, 262111, 499423],[],10141231735726025352132643205723,104,499424⟩),PP77ShapeBook.unpack 45 0x7f81feaa1e1e0bf8bb0781fe0787cd303fc26a1f0f82fe083c0ff550f0f0ffd8787c43ea8b59)
private def box18 : Box := ((73,⟨[71, 751, 6143, 12241, 15607, 75181, 262111, 524287],[],166153956535816761209948684503480109,118,524288⟩),PP77ShapeBook.unpack 23 0x7c3e07f878cc3c661e1e1e07f8781fe0d8ec0ff2186e439b)
private def box19 : Box := ((72,⟨[71, 751, 6143, 8191, 75181, 391711, 499423, 524287],[],5316922674421643485213068890509211051,123,524288⟩),PP77ShapeBook.unpack 35 0x27e1f10f87c9302fe0fc4c3c3c3eed878787c0ff0a8ec66030f8787f43f26a03)
private def box20 : Box := ((70,⟨[751, 6143, 15607, 75181, 524287, 783421, 1048447, 1163263],[],696898930844507360618636272482761575836049,140,1163264⟩),PP77ShapeBook.unpack 19 0xff0ff4d43ea1e1f2988787c3f13518787d7793)
private def box21 : Box := ((72,⟨[71, 751, 6143, 8191, 15607, 75181, 524287, 783421],[],332307908359149026336534828411647049,119,783422⟩),PP77ShapeBook.unpack 49 0x1f03fc0ff0fca43c3e1f5298787c13f5d2d84d4161f9d878787e4c3c3e1f910f0f8787c8621e07f87c1e1f06d761eb3)
private def box22 : Box := ((73,⟨[71, 751, 6143, 8191, 75181, 391711, 499423],[],10141244536716804889713208396373,104,499424⟩),PP77ShapeBook.unpack 35 0x1fe0b0f87c0ff2d8787df721f0f81fe03fdab21f90fa6c3c3c3c13f5d8a6d406c359)
private def box23 : Box := ((74,⟨[71, 751, 6143, 8191, 12241, 15607, 75181, 131071],[],1298075310130106618848285647938957,111,131072⟩),PP77ShapeBook.unpack 39 0x3fc3c0ff00f43c3f21f40c3e1fcb0f827e07f921f04fd4a1e430181ffa1f0faaed5b63b1)
private def box24 : Box := ((74,⟨[71, 751, 6143, 12241, 15607, 75181, 262111],[],316914126300703166795950852307,99,262112⟩),PP77ShapeBook.unpack 31 0x27e0bfa5a61f2d8787d27531182c3e07f87d40721e1f0f8792e961e1f19b362b)
private def box25 : Box := ((72,⟨[71, 751, 6143, 8191, 15607, 37591, 97927, 131071, 1048573],[],5444523709551998509873401627786060027437,133,1048574⟩),PP77ShapeBook.unpack 32 0xf87c07f878781fed1e8c0ff0fe8787c360d887cac3e1e1f0f87e454061ec3)
private def box26 : Box := ((73,⟨[71, 751, 6143, 8191, 37591, 97927, 131071, 499423],[],166153820338946105659332156646941641,118,499424⟩),PP77ShapeBook.unpack 46 0x3fc17f50f03fd2040ff687c3e07fb443e1f0980c3c3c3c3ea1e1e1f57188c3c3e1e07f88d443c3f139)
private def box27 : Box := ((69,⟨[71, 751, 6143, 37591, 131071, 499423, 524221, 524287, 783421],[],44601520873833432617770843031032930865992871,146,783422⟩),PP77ShapeBook.unpack 38 0x3fc461f0f81feba21f03fc0ff1284461e1f03fe861f2de0cf61e1e1e1ea30f0f0f0f87cc7739)
private def box28 : Box := ((75,⟨[71, 751, 6143, 8191, 15607, 37591, 97927],[],39614539312308036192295514639,96,97928⟩),PP77ShapeBook.unpack 62 0x3e07f81607f827e0f80ff103fd43621e1f0f83c3e1301887c3c3e1f0f0f0feaec21e07faac87878787878781ffa0ac3c3c3ebb0187878787c26db)
private def box29 : Box := ((75,⟨[71, 751, 6143, 8191, 12241, 15607, 75181],[],9903604230761240997995633267,94,75182⟩),PP77ShapeBook.unpack 49 0x13f058ac3e830fd8c3e1f0f87c1e1e1e1f15587878787c3e430f86c476078787c3e1f0fe8ee7361e1e1e1e1e1e1e1fa3)
private def box30 : Box := ((76,⟨[37, 71, 127, 751, 6143, 8191, 15607, 24481],[],1237949359889408952432651413,91,24482⟩),PP77ShapeBook.unpack 56 0x2fedd81fe50981fe1e1e1e09f8cd413f04fd40ff0f218aa219443e1f0f81fec30a87d8b0f0f03fc3e09f8a83fb60fc80b)
private def box31 : Box := ((76,⟨[71, 751, 6143, 8191, 12241, 15607, 37591],[],4951867980454447405004640137,93,37592⟩),PP77ShapeBook.unpack 47 0xff058ac3c3c3e1f0f03fd07430f0f87e43ea1fd0f0f59878787d5661e1e1e1f078cc3c3c3c3c3fa1e1e1e1e1e1ecb)
private def box32 : Box := ((69,⟨[37, 71, 127, 751, 16381, 1048573, 25161727, 67108351, 200548351, 255721471],[],95780971533362483508613118034971297459911391164775563,177,255721472⟩),PP77ShapeBook.unpack 37 0x6fc0bf827e154a07fd761f2d813f528013f92d827eaa0863b)
private def box33 : Box := ((70,⟨[37, 71, 127, 751, 16381, 24481, 1048573, 25161727, 67108351, 255721471],[],11692013184931383249191401940842347455233330575253,164,255721472⟩),PP77ShapeBook.unpack 27 0x13f03fdc6d31903fc0ff03fc0ff1138e43e07fd0c2a1f01ae4c23)
private def box34 : Box := ((71,⟨[37, 71, 127, 751, 1951, 16381, 24481, 1048573, 25161727, 67108351],[],89202981801247063525504376543272034772395893,147,67108352⟩),PP77ShapeBook.unpack 52 0x37e07fa87f40ff04fcd4c8e43e430f81ff0b51905fc161e07feb43e1f1ed81fe1107c3e1f9987a8c3c3f2309856a)
private def box35 : Box := ((71,⟨[71, 127, 751, 1951, 6143, 131071, 1048573, 28985503, 33548287],[],2787593154350754580741753422168748101074021,142,33548288⟩),PP77ShapeBook.unpack 45 0x17f05fc39aa81ff0304fc4430d81fea2a07f81ff21f48f43e1f91c2d961ec30f0f05fe4a1f50f94c5f3)
private def box36 : Box := ((71,⟨[71, 127, 751, 1951, 6143, 16381, 1048573, 28985503, 67108351],[],696898298976007108308424929930113360898863,140,67108352⟩),PP77ShapeBook.unpack 28 0x1f0f81fe3cbc1e81fe07f81ffa7304fca8181fe63027eaa1ccd603)
private def box37 : Box := ((70,⟨[37, 71, 751, 1951, 6143, 1048573, 33292033, 33548287, 200548351],[],1427247694280364805879036482362103492223232441,151,200548352⟩),PP77ShapeBook.unpack 30 0x1bf02fe09f9aa0bfac90d407f826d103fc403fc454)
private def box38 : Box := ((69,⟨[37, 71, 127, 1951, 1048573, 33548287, 67108351, 73814287, 200548351],[],5846006565058336109200263240057180343197179937511,163,200548352⟩),PP77ShapeBook.unpack 24 0x7c13f03fd43e09813fd03fc730526207f83e9319)
private def box39 : Box := ((69,⟨[37, 71, 127, 751, 1951, 1048573, 33548287, 67108351, 100646911, 200548351],[],5986310744241021933968753864674647678293630804709433,173,200548352⟩),PP77ShapeBook.unpack 42 0xbf837e03fc07f98c505fcaa1b027e3b68ee643c0ff55d0f8787e263b5583c3c3c3e1ea35)
private def box40 : Box := ((69,⟨[37, 71, 127, 751, 24481, 1048573, 33548287, 67108351, 100646911, 255721471],[],95780972010899824992696525343059906842971923588418183,177,255721472⟩),PP77ShapeBook.unpack 29 0x9f81fe07faa878787b4c3e535258ec3e1f03fce607f83621b0f88ef261f93)
private def box41 : Box := ((70,⟨[37, 71, 127, 1951, 24481, 1048573, 33548287, 67108351, 73814287],[],713623851832085751177937356262978357681984441,150,73814288⟩),PP77ShapeBook.unpack 41 0x23f21827e09fa89982ffabaa14582c13f503fc09fae9440ff503fca23130fad7ab5)
private def box42 : Box := ((71,⟨[37, 127, 751, 1951, 6143, 24481, 1048573, 33548287, 37224163],[],348449146954509272527498824084834263991997,139,37224164⟩),PP77ShapeBook.unpack 48 0x17f0dc81ffa0bf81fe690c17f17407fa4f44440ff04fc0bf9baa1f0f87c0ff098511da4c061e1fa3)
private def box43 : Box := ((71,⟨[37, 71, 127, 751, 1951, 6143, 24481, 1048573, 33548287, 67108351],[],44601491343744627376594966687439933064469799,146,67108352⟩),PP77ShapeBook.unpack 34 0xdf82c1bf0fa87c0ff04fc284c360f90c3d862b41a83ebbd9878cc3c3c3c3e4723)
private def box44 : Box := ((72,⟨[71, 127, 751, 1951, 6143, 16381, 131071, 1048573, 28985503],[],1361129510470078868322864377801056210223,131,28985504⟩),PP77ShapeBook.unpack 57 0x47e09fa8a6130587c0ff2e827ea07feeccc3e07f81303fc1307827e09a81f04fc51603fd55b303fc0ff5d5078787d5262b5)
private def box45 : Box := ((72,⟨[37, 71, 127, 751, 1951, 6143, 24481, 131071, 1048573, 33548287],[],87112289078835390469923465690424124215079,137,33548288⟩),PP77ShapeBook.unpack 45 0x37e1f930581fe09f8827e1f10f0f03fc2650fc8787827fa430a1f55a8c88ac0ff0f98c1f10fb4c5)
private def box46 : Box := ((72,⟨[37, 71, 751, 1951, 6143, 16381, 24481, 1048573, 33292033],[],85070594784032000405896910096608393973,127,33292034⟩),PP77ShapeBook.unpack 34 0x4fc17f0583fe39a82fe503fe3601feaa027fb03d26da72507c76373)
private def box47 : Box := ((72,⟨[37, 127, 751, 1951, 6143, 16381, 24481, 1048573, 37224163],[],170141190107912704850562362165724589111,128,37224164⟩),PP77ShapeBook.unpack 29 0x13f0f96c761f03fca3b6187c0ff4de87c3e09887c3c3f8350ff987f56)
private def box48 : Box := ((72,⟨[37, 71, 127, 751, 1951, 16381, 24481, 131071, 1048573, 25161727],[],174224576426728975405033929948646910868853,138,25161728⟩),PP77ShapeBook.unpack 27 0x4fc0ff01fe1ecb007f887c13f027eb23020fc816)
private def box49 : Box := ((69,⟨[37, 127, 1951, 16381, 131071, 1163263, 12534271, 16777183, 147628573],[],182687704712632572216106818583636417098044603501,158,147628574⟩),PP77ShapeBook.unpack 26 0x2bf4d827e0988b8c17f04fd236d0d5554961f39a46a)
private def box50 : Box := ((70,⟨[37, 751, 1951, 16381, 131071, 1163263, 12534271, 16777183, 49930303],[],365375409532448626471757316478267540406156422943,159,49930304⟩),PP77ShapeBook.unpack 36 0x5fc1bf03fc3f215d827e1a1809f87e64b7aa1b00ff0f81fe43d0f9198c4a)
private def box51 : Box := ((71,⟨[37, 127, 751, 1951, 6143, 16381, 131071, 1163263, 12534271, 16777183],[],5708990888283707248418513698605067199187783841,153,16777184⟩),PP77ShapeBook.unpack 53 0x9fc160f0f0f0f0f03fd5443e13504fc560dffac0ff8180ff0a81fe93911dc843c3e160f87c3c1bf0aa07b0c7623)
private def box52 : Box := ((71,⟨[37, 127, 751, 1951, 16381, 24481, 131071, 1163263, 16777183, 25161727],[],45671928934898886752034396584523118351452987839,156,25161728⟩),PP77ShapeBook.unpack 38 0x2fe07f8640ff04fd7609f90c44664a07f80ff0fc8ec0ff0fa2d030f0f03fd4b6d5806)
private def box53 : Box := ((72,⟨[37, 127, 751, 1951, 6143, 16381, 131071, 524287, 1163263, 12534271],[],178405975892710952854933828372770021442846849,148,12534272⟩),PP77ShapeBook.unpack 47 0x47e0b69837ea1f0f04fc13d110787cf61503fc0ff03ff54665101fef30f6587c0ff50f87c7e6522c)
private def box54 : Box := ((72,⟨[37, 127, 751, 1951, 6143, 16381, 24481, 131071, 1163263, 16777183],[],11150373718269968564468857730581271946594751,144,16777184⟩),PP77ShapeBook.unpack 29 0xdf81fe207f8864160bfdcc3f21f03fc656490fa58787e476)
private def box55 : Box := ((71,⟨[37, 71, 127, 751, 1951, 16381, 524287, 1572607, 4194271, 12534271],[],89202986638947797794739176837737281860195417,147,12534272⟩),PP77ShapeBook.unpack 46 0x27e09f82fe209fc6c3c3c13f52810787c0ff112807c0ff05fd413f19083e135d8c843)
private def box56 : Box := ((69,⟨[37, 71, 127, 1951, 131071, 1572607, 6152191, 12534271, 16777183, 33548287],[],1496577754429334778548409608305545538879083609275971,171,33548288⟩),PP77ShapeBook.unpack 46 0x3fc3e1187c3e4b0f87c0ff03fc606a1f8d9446a0f81fe07f881fe1f03fd540f81fe8b5186207f93655)
private def box57 : Box := ((71,⟨[37, 1951, 16381, 24481, 131071, 524287, 1572607, 6152191, 9233407],[],45671931321963139103490879310523716954028691857,156,9233408⟩),PP77ShapeBook.unpack 43 0x4fc17f550987f0e417fd03fc07f80d43e5b193187c3e1e1e09fc8441f0f8787d6361f31cb0c3b5)
private def box58 : Box := ((71,⟨[37, 71, 16381, 24481, 131071, 524287, 1572607, 6152191, 7928863],[],1427247828379074773082677252967308516380646473,151,7928864⟩),PP77ShapeBook.unpack 31 0x4fcb60bf83e1f03fd40ff4a943e1f5818c607fe8030f87ca6a26b)
private def box59 : Box := ((72,⟨[37, 71, 127, 751, 1951, 16381, 24481, 524287, 1572607, 4194271],[],174224597179052618043204091260245322382087,138,4194272⟩),PP77ShapeBook.unpack 49 0x6fc09f83eb587c3fa1e1f6583e07f8c8878787d0c09fc2c1e1f09a41609f87c0ff2881fe210f9962a)
private def box60 : Box := ((72,⟨[37, 71, 127, 1951, 16381, 24481, 131071, 524287, 1572607, 6152191],[],44601500262052958923632117455993476273110967,146,6152192⟩),PP77ShapeBook.unpack 20 0x4fc162b0f837fa07fc0d4506630f03fe473b559d)
private def box61 : Box := ((69,⟨[127, 1951, 6143, 16381, 24481, 524287, 5380093, 6152191, 33554167],[],91343855186152245397866884616781596885786748369,157,33554168⟩),PP77ShapeBook.unpack 26 0x4fc0ff5d81fe25dc87c3fa1310f0f88787d1721f03fc772139)
private def box62 : Box := ((70,⟨[127, 1951, 6143, 16381, 24481, 524287, 4194271, 5380093, 6152191],[],11417982238554095664397108591863215234988419497,154,6152192⟩),PP77ShapeBook.unpack 27 0xdf87e9603fe4367303fc3f7b0fcfcc0ff5dc8cac1607f98c43c3ee6)
private def box63 : Box := ((72,⟨[127, 751, 1951, 6143, 16381, 24481, 524287, 2690047, 4194271],[],696898572799107236227195156714748343162643,140,4194272⟩),PP77ShapeBook.unpack 44 0x3e09f82c0ff5d50f9cd361e07fe8787e4743e07f827e51903fd7d6531d8781fe1f10f81fe00c1e1fc31)
private def box64 : Box := ((72,⟨[127, 751, 6143, 16381, 24481, 131071, 524287, 2690047, 3995647],[],44601508130530198966552659411791936582228371,146,3995648⟩),PP77ShapeBook.unpack 35 0x7f87c0ffdd10f1987c1bf510981fedb9a43c3e07f92a1e1e07f81feaa323b)
private def box65 : Box := ((73,⟨[37, 127, 751, 1951, 6143, 16381, 24481, 131071, 524287, 1163263],[],348449199465166888193308972846827940367839,139,1163264⟩),PP77ShapeBook.unpack 41 0xff81fe03fd446531d82fe0df96c260f04fc3a482ff1b2aa4c13f55515d87c768b058aca)
private def box66 : Box := ((73,⟨[37, 71, 127, 751, 1951, 6143, 16381, 24481, 131071, 1048573],[],42535298669657933094700671049905993077,126,1048574⟩),PP77ShapeBook.unpack 40 0x15f87827e07f92bb0f84c376b058ad076304fc3ff61f530f8ed43c3e1f0f9f623e300c3c3c3f23b)
private def box67 : Box := ((73,⟨[37, 71, 127, 751, 1951, 16381, 24481, 131071, 524287, 1572607],[],5444519959930010650132240726832294491687,133,1572608⟩),PP77ShapeBook.unpack 35 0x3fe1e1e1e1f7306fca07fc87609f8acaaed40ff903fc1f13103fc873bb058ac03)
private def box68 : Box := ((75,⟨[37, 71, 127, 751, 1951, 6143, 16381, 24481, 131071],[],40564937939140081896730767481049,106,131072⟩),PP77ShapeBook.unpack 50 0x783fe0b15a0c17f0f827e2a87c17f0103fc2629304fc7643498787ef6b1f8c3c3c3f2b1d8787bec3ea61e1e1e1e1e1f93)
private def box69 : Box := ((70,⟨[37, 71, 1951, 12241, 16381, 24571, 1048573, 33292033, 49217527],[],11150372628810963996236194739717693660625457,144,49217528⟩),PP77ShapeBook.unpack 27 0x5fc13f2dc6e46a09fe81fe432dad6c43e1f09943e1f0f9cdabb9)
private def box70 : Box := ((68,⟨[37, 1951, 12241, 24571, 131071, 33548287, 49217527, 590938111, 2147477503],[],1532495541971268245702399458867341878462890105606449743,181,2147477504⟩),PP77ShapeBook.unpack 22 0x7f81fe07fa82607f98c3ebb500ff50f03fd645b7f3)
private def box71 : Box := ((69,⟨[37, 1951, 12241, 24571, 131071, 1048573, 33548287, 49217527, 590938111],[],748288839201608464161359881674581284554424534386413,170,590938112⟩),PP77ShapeBook.unpack 46 0x2fe09f946504fc0ff0d96c07f86e4651a82c0ff03fd43c0ff5116d87c3c3f432a878787878781fe07f9aa)
private def box72 : Box := ((67,⟨[37, 71, 127, 1951, 24571, 1048573, 33548287, 196870111, 536866807, 1604452351],[],24519928671764918178311696173731621959634746851946543701,185,1604452352⟩),PP77ShapeBook.unpack 40 0x5fc07f81fe0f96c6303fda205fc0ff01ffa2bb03fdc61f0f90c01febb03283ea5b1)
private def box73 : Box := ((67,⟨[37, 71, 127, 1951, 12241, 24571, 33548287, 196870111, 536866807, 2147477503],[],383123885556708322865514711757578243845867781222155401,179,2147477504⟩),PP77ShapeBook.unpack 34 0x3e09f94c3e07f83e07f837e2850781fe518ec3e1b107c0ff2c0e5ab)
private def box74 : Box := ((68,⟨[37, 71, 127, 1951, 12241, 24571, 1048573, 33548287, 196870111, 536866807],[],187072209831599021054825624337066264430241678280091,168,536866808⟩),PP77ShapeBook.unpack 28 0x47ea1b04fc13f55126a05827e8b03fd8b04c4561f0f86dd62)
private def box75 : Box := ((68,⟨[37, 71, 127, 12241, 24571, 1048573, 6152191, 33548287, 67108351, 511442941],[],191561943073753453581843492917083387562522052184958473,178,511442942⟩),PP77ShapeBook.unpack 32 0x37e0df96c0ff539813f4590f41f7349813f51b980ff8daac87c3e3b555)
private def box76 : Box := ((69,⟨[37, 71, 127, 1951, 12241, 24571, 1048573, 33548287, 67108351, 196870111],[],23384026272506353696408778428736022012334008127363,165,196870112⟩),PP77ShapeBook.unpack 29 0xdf82c17f5d827e50f81fe930940ff0187c760ed40ffd1b98ec)
private def box77 : Box := ((69,⟨[37, 71, 127, 12241, 24571, 1048573, 6152191, 33548287, 67108351, 255721471],[],95780971724152694173716705771357287923055415979778563,177,255721472⟩),PP77ShapeBook.unpack 22 0x17f79837e5d098c82c17f04fc4289c87b4c3b)
private def box78 : Box := ((70,⟨[37, 71, 127, 1951, 12241, 24571, 1048573, 6152191, 33548287, 67108351],[],730750824727665931238606448341281709340241972003,160,67108352⟩),PP77ShapeBook.unpack 37 0x23f03fc861fa9a8827fa1f1d88c3eab90f2582c561f2ec3e07f81fe0d940f87e96a5)
private def box79 : Box := ((70,⟨[37, 71, 127, 1951, 12241, 24571, 131071, 1048573, 33548287, 49217527],[],11417981574522113570947164809039874977410698811,154,49217528⟩),PP77ShapeBook.unpack 28 0xff82c17f591a87c3621e1ffb03fc3e9390f0fa4cb20f0f8ec3b)
private def box80 : Box := ((70,⟨[37, 127, 1951, 12241, 16381, 24571, 1048573, 37224163, 49217527],[],22300745328380974975682575017422860347429899,145,49217528⟩),PP77ShapeBook.unpack 36 0x7f87c1f75a82fe09f95440ff0fee87e66a207f81fe59f980c3e1f0fad6c8b15)
private def box81 : Box := ((70,⟨[37, 127, 12241, 24571, 1048573, 6152191, 37224163, 63918661],[],5575186358148544886985964474499462467881077,143,63918662⟩),PP77ShapeBook.unpack 33 0x27e07f87878787878787b8c3c3e1f0f81fe1308c3c3e4723b10f04fcaaa1fdb5)
private def box82 : Box := ((70,⟨[37, 1951, 12241, 24571, 1048573, 6152191, 37224163, 66572383],[],89202981786007225216383355805476685996780303,147,66572384⟩),PP77ShapeBook.unpack 16 0x2fe07fa8b4f361f018ec3e07fb8e5d65)
private def box83 : Box := ((67,⟨[37, 71, 127, 12241, 16381, 24571, 1048573, 98435053, 255721471, 536866807],[],5986310717603244987856099224335159922098662701492739,173,536866808⟩),PP77ShapeBook.unpack 31 0x3fe1f0f96c104fda4307cb61f0980ff03ff486a1f21aaec3e1ef319)
private def box84 : Box := ((68,⟨[37, 71, 127, 12241, 16381, 24571, 1048573, 67108351, 98435053, 255721471],[],748288841094212858244443196201384179993325072902827,170,255721472⟩),PP77ShapeBook.unpack 42 0x6fd41ffd027e5507f43e7301fe07f9a1f03fc4ab230f87c86abb90587c0ff21aed6526)
private def box85 : Box := ((68,⟨[37, 71, 127, 16381, 24571, 1048573, 49217527, 67108351, 100278271, 255721471],[],3064991093694229540972404077234631778780435969027635583,182,255721472⟩),PP77ShapeBook.unpack 32 0x17f0d837e0bf81ff5b03fd2303e1b287c3606c1351182fe9304d2a)
private def box86 : Box := ((69,⟨[37, 71, 127, 1951, 12241, 16381, 24571, 1048573, 67108351, 98435053],[],5708990814364622853412683035085859236149072587,153,98435054⟩),PP77ShapeBook.unpack 32 0x6fc17fdd3980bf827ba20b103fc13f03fc0ff2c8ec3f23b09a8aad0b)
private def box87 : Box := ((70,⟨[37, 71, 1951, 12241, 24571, 131071, 1048573, 49217527, 66572383],[],178405964739914411381462097208827885746664037,148,66572384⟩),PP77ShapeBook.unpack 39 0x13f03fc17f21827f2a4cc3f0b503fe163a1303e5b03fd417f7de81fe107cc6531d83fbeb)
private def box88 : Box := ((70,⟨[37, 71, 127, 12241, 24571, 131071, 1048573, 49217527, 63918661],[],11150372789290837287743602991460590028230983,144,63918662⟩),PP77ShapeBook.unpack 33 0x1fe0df837e204ff061e1e1fb9a87ceb001a4c7060f880c3e07fa8d6)
private def box89 : Box := ((70,⟨[37, 71, 127, 1951, 12241, 16381, 24571, 1048573, 49217527, 67108351],[],2854495436181080870984605142862880606905005233,152,67108352⟩),PP77ShapeBook.unpack 30 0x17f0fc2e4160df81fe1303fcbaa09f9742b50f87c3eb9b0a)
private def box90 : Box := ((71,⟨[37, 71, 127, 1951, 12241, 24571, 131071, 1048573, 6152191, 33548287],[],1427247725814033208376337332302206843451344163,151,33548288⟩),PP77ShapeBook.unpack 49 0x7fc1607fc86c2b03fc0ff0d81fe03c9a83c0ff5d5505fc3e9b07d261e07fc807f827ea0bf90cb6034a)
private def box91 : Box := ((71,⟨[37, 127, 1951, 12241, 16381, 24571, 1048573, 6152191, 37224163],[],2787593222685842765253515416957332387377267,142,37224164⟩),PP77ShapeBook.unpack 28 0x37e0b15a0c3e07f9ce86a981fe1f0fa81fe6187f4e43c3e1f2db2c2)
private def box92 : Box := ((71,⟨[37, 71, 127, 1951, 12241, 16381, 24571, 131071, 1048573, 49217527],[],5575186481868559858382203143095866325602993,143,49217528⟩),PP77ShapeBook.unpack 35 0x1bf03fd43e0dfee90c28162b418787c13f03fc3e9607cc6320781feabb9)
private def box93 : Box := ((71,⟨[37, 71, 1951, 12241, 16381, 24571, 1048573, 6152191, 33292033],[],1393796606920480856321130298804702996955881,141,33292034⟩),PP77ShapeBook.unpack 22 0xbf82c0ffad81f03fc6d6081fe1f8d83c3ebab5)
private def box94 : Box := ((71,⟨[71, 127, 12241, 16381, 24571, 131071, 1048573, 6152191, 36959743],[],356811932435210669865080494121005782410417941,149,36959744⟩),PP77ShapeBook.unpack 14 0x27e0781ff20187c0ff0986fb7d3)
private def box95 : Box := ((71,⟨[37, 71, 751, 1951, 12241, 131071, 1048573, 6241033, 33548287],[],348449152616319768590521506055703515948207,139,33548288⟩),PP77ShapeBook.unpack 34 0x1f0f0fad607f82fe09fac8cb04fd7372030fa80cb61f01ffae30d81fe1f0984c673b)
private def box96 : Box := ((70,⟨[37, 127, 751, 1951, 16381, 24571, 1163263, 4194271, 16777183, 100278271],[],5846006558544678138535607522848571358593427175877,163,100278272⟩),PP77ShapeBook.unpack 39 0xff5d87c17f027e07f87c67a430f81ffab43098781fe4a80ff018787c43c3f76a1fe18ec5)
private def box97 : Box := ((70,⟨[37, 127, 751, 12241, 16381, 1163263, 4194271, 16777183, 95876041],[],1427247694303682435909902248219648850362332807,151,95876042⟩),PP77ShapeBook.unpack 34 0x9f81fe4b69813f03fca7bf3a1e813f03fc07f817f04c175409fb8f16a)
private def box98 : Box := ((67,⟨[127, 751, 1951, 24571, 524287, 1163263, 100278271, 1073733343, 2482573237],[],191561942653753478919267604356859338465663799444386329,178,2482573238⟩),PP77ShapeBook.unpack 25 0x27e0f258787c17f903fc3e43500ff2d621e1f08c4613)
private def box99 : Box := ((69,⟨[37, 127, 751, 1951, 24571, 524287, 1163263, 33548287, 33554167, 100278271],[],2993155357958179765061882348296844670531145485241487,172,100278272⟩),PP77ShapeBook.unpack 55 0x3fc13f05fc3fc30787c1e1f39bcd23027e1f05ff43c3e0f0fb1607fe90c52e81607f878787c3303e1f758787e36a5)
private def box100 : Box := ((71,⟨[37, 127, 751, 1951, 12241, 24571, 524287, 1163263, 4194271, 33548287],[],45671928054967650795564490888691091183443560601,156,33548288⟩),PP77ShapeBook.unpack 50 0xff04fc17f0fbaf52609f81fe1501f4d813f05fcd1540b0f05fc1f50f7996c0ff06c0f04fd4aaa)
private def box101 : Box := ((68,⟨[37, 127, 1951, 12241, 24571, 1163263, 16777183, 33548287, 49217527, 67108351],[],1532495575192683354167582714073408595000736080075550033,181,67108352⟩),PP77ShapeBook.unpack 40 0x2fe07fa81fe1f4b01a8787c3c3e2992c0ff90f03ff9600ff0f04fe443e3a1f9018ed43eabb5)
private def box102 : Box := ((70,⟨[37, 1951, 12241, 16381, 24571, 1163263, 6152191, 16777183, 33292033],[],365375430301286062841996826392727292739835618203,159,33292034⟩),PP77ShapeBook.unpack 24 0x7f82fea1f04fc13f5505d187d786339103fc26631)
private def box103 : Box := ((72,⟨[37, 127, 1951, 12241, 16381, 24571, 131071, 524287, 1163263, 6152191],[],5708991610222861839098147186371800802633021883,153,6152192⟩),PP77ShapeBook.unpack 47 0x4fc13f04fe161f16cb59417f03fda20b03fc3e1f2ae413f1598c3c3c3f0b0ec261e1f0d881fe4b0f0f98c5446)
private def box104 : Box := ((72,⟨[37, 127, 751, 1951, 12241, 16381, 24571, 524287, 1163263, 4194271],[],22300746785325435175934375583696680688226763,145,4194272⟩),PP77ShapeBook.unpack 41 0x4fc13f058ac3e09f81fe1300ff03fd540d81ffa027e07fcb5540f79aa0c13f50987d26a)
private def box105 : Box := ((72,⟨[37, 71, 127, 751, 1951, 16381, 24571, 524287, 1566847, 4194271],[],174224622838256029186593426562817543248957,138,4194272⟩),PP77ShapeBook.unpack 55 0x13f04fc4b609f80ff06fc0ff03fc5dca543e09f940ff24c07c3f23281f72c3e04fd57603fc41e1f1d844c69)
private def box106 : Box := ((73,⟨[37, 71, 127, 751, 1951, 12241, 16381, 24571, 131071, 1048573],[],85070610067086232383131207719254070009,127,1048574⟩),PP77ShapeBook.unpack 55 0x9f84fe0b15a0ec7e303fca61f04fc4b20f81fe098061e1e1f0f03fe4198787c3c3fa1303fe07835904fc17ff81fe07faea8d62a1)
private def box107 : Box := ((73,⟨[127, 751, 1951, 12241, 16381, 24571, 131071, 524287, 2690047],[],43556177701246095771735558133519729054031,136,2690048⟩),PP77ShapeBook.unpack 40 0x2fe07f83e1f078cd47607fbec3ea07fa88acc3e1f90f0f880c3c3e861f0f87c0ff31dec4c63b51)
private def box108 : Box := ((73,⟨[37, 71, 127, 751, 1951, 16381, 24571, 131071, 524287, 1566847],[],5444520761780308425830373624645393254557,133,1566848⟩),PP77ShapeBook.unpack 23 0xbf86c3ea0303ff43e04fd40ff2caec43c3c3ff60bd)
private def box109 : Box := ((73,⟨[37, 127, 751, 1951, 12241, 16381, 131071, 786271, 1163263],[],42535336065240119023314824639756305649,126,1163264⟩),PP77ShapeBook.unpack 49 0x7f81fe1f0787ef603fc1f03fc3e07f81fe07f840187c3efb03e07f84543c3e1b5c180da1f0faad41e1feb1)
private def box110 : Box := ((74,⟨[37, 71, 127, 751, 1951, 12241, 16381, 24571, 131071, 524287],[],42535345598487124422862987604586956371,126,524288⟩),PP77ShapeBook.unpack 46 0xff827e07f82fe3b50fe81ffa3ec62c3d4605827e1f07c0ff0f04ff6442629856830f87d3b01d8fc6a)
private def box111 : Box := ((74,⟨[37, 71, 127, 751, 1951, 16381, 24571, 131071, 391711],[],2596149788809458333385200881587843,112,391712⟩),PP77ShapeBook.unpack 28 0x2ffa1f907c3e07f876a09f83c3f4b91da881fe07fc80c0625)
private def box112 : Box := ((71,⟨[37, 71, 127, 751, 16381, 24571, 249727, 783421, 1048573],[],5316912042987726213499641811090621723,123,1048574⟩),PP77ShapeBook.unpack 25 0x7f837f0301fe07f806cb03ff5030fc8c734b0f03fc869395)
private def box113 : Box := ((70,⟨[71, 127, 751, 16381, 391711, 786271, 1048573, 73919191],[],680564735444362945218110409635124148537,130,73919192⟩),PP77ShapeBook.unpack 38 0x17f04fc260f0f9d87c43e760bf8787c3e0f84c2ea82ffa1f0f21aece61e1f62c40603)
private def box114 : Box := ((72,⟨[37, 71, 127, 751, 16381, 249727, 391711, 524287, 786271],[],42535337105638266688036237759468976167,126,786272⟩),PP77ShapeBook.unpack 39 0x3fc17f06ff43e3b46e66b330581fe09f881ff250f83c3f4621e1f2301e1e07faec3c86a)
private def box115 : Box := ((75,⟨[37, 71, 127, 751, 1951, 12241, 16381, 24571, 131071],[],81129888016462594767489919842733,107,131072⟩),PP77ShapeBook.unpack 27 0x9f82c5609f81fe21f0fbcd8b0f0f87c3ebb5dfac830f03fc44f61)
private def box116 : Box := ((75,⟨[37, 71, 127, 751, 12241, 16381, 24571, 249727],[],79228693474234821531286049971,97,249728⟩),PP77ShapeBook.unpack 33 0xf0f03fc0ff058787c13f0f0faad41f03ff426a507c3e1f10f0fca4c4062b5)
private def box117 : Box := ((71,⟨[751, 1951, 6143, 16381, 131071, 391711, 1163263, 2405791],[],5444518104933731648789821639601948818963,133,2405792⟩),PP77ShapeBook.unpack 35 0x4fc3e1f2d88c1f0f518787d4361f0f0f87d43e130f0f0f0f9db4c43e1f0fb2eb61f135)
private def box118 : Box := ((72,⟨[751, 1951, 6143, 16381, 75181, 131071, 391711, 1163263],[],170141261500696809942205112865961388233,128,1163264⟩),PP77ShapeBook.unpack 27 0x4fc1621e07fa84c3f0b50f827e8b0fa2c7607fa2c3e1e4b16d8ec3e135)
private def box119 : Box := ((72,⟨[71, 751, 1951, 6143, 16381, 131071, 391711, 2405791],[],332307298908582966245876759092086971,119,2405792⟩),PP77ShapeBook.unpack 32 0x7c3c3c3c3de61e1e1f04fc1f0781ffaa0f83c0ffdd1d887878787d363b)
private def box120 : Box := ((68,⟨[751, 1951, 12241, 131071, 1048573, 1163263, 9623167, 33548287, 100646911],[],23945242991059077454592936207267663522618545580792387,175,100646912⟩),PP77ShapeBook.unpack 29 0x1f04fdf703b9878787c1ecb0f05fc20f87c07faa2c6b0f87d6d6)
private def box121 : Box := ((69,⟨[751, 1951, 6143, 12241, 131071, 1048573, 1163263, 9623167, 33548287],[],1461501661924586168407735902806249632633491608131,161,33548288⟩),PP77ShapeBook.unpack 27 0x27e0bfaec36313907c0ff03c3c3c3c3e918781fea1f1d8ee760b)
private def box122 : Box := ((70,⟨[751, 1951, 6143, 12241, 16381, 131071, 1048573, 1163263, 9623167],[],713623879633158200437689167970608312495038153,150,9623168⟩),PP77ShapeBook.unpack 50 0x13f0f81fe07f977443c17f04d7607f8a84c3fa07f854161f03fc3c0ff1992d61f0f81feabb0fd9e8c3c3c3c3c3e2bb)
private def box123 : Box := ((67,⟨[71, 751, 1951, 12241, 16381, 1048573, 1572607, 9623167, 1073733343],[],91343852446907127052470791495750410358898923617,157,1073733344⟩),PP77ShapeBook.unpack 43 0x1bf6581feaa03fc661f0d8d0c0ff0f0fe987c3e1e1e1f45ca8ccc3e09f8c61d81ff2a0f827ec35515)
private def box124 : Box := ((67,⟨[71, 751, 12241, 1048573, 1572607, 9623167, 33554167, 1022698591],[],91343852442661896949416684553526381550580790653,157,1022698592⟩),PP77ShapeBook.unpack 18 0x1ff99807f8ee06a07faee46a1f0fa94c53)
private def box125 : Box := ((68,⟨[71, 751, 1951, 12241, 1048573, 1572607, 4194271, 9623167, 33548287],[],730750820252010059358372228662553761263892606923,160,33548288⟩),PP77ShapeBook.unpack 40 0x6fc17f0aa07f86c440ff03fd526930fad0c3c0ff5507c3f29310f87d76bb0f0f0f8b61e33)
private def box126 : Box := ((67,⟨[71, 751, 6143, 12241, 131071, 1048573, 3995647, 9623161, 33548287],[],182687705161492869880710137862699966947942155277,158,33548288⟩),PP77ShapeBook.unpack 41 0x2fe0bfa827e10c13f003fc1f4987cedb623b3187c13fd50fa90c1b03fc0ffd0f86cb23d3)
private def box127 : Box := ((66,⟨[71, 751, 1951, 6143, 12241, 1048573, 4194271, 33548287, 76985287],[],22835963119208557313658198307653376179182266547,155,76985288⟩),PP77ShapeBook.unpack 44 0x1ff16c3f83c1827e1f0cda4303fc3e1983e3b01fea30f0f827fa5b9104fc0461f0f04fd54b61)
private def box128 : Box := ((65,⟨[71, 751, 1951, 6143, 12241, 16381, 1048573, 76985287, 1073733343],[],2854495387257503091810454473519600311130143513,152,1073733344⟩),PP77ShapeBook.unpack 40 0xbf87c17f505fcabba684c3ea18787c1f565827e07f81e07f94261f07d5165d)
private def box129 : Box := ((66,⟨[71, 751, 1951, 12241, 16381, 1048573, 9623161, 33554167, 100646911],[],182687705512509005295081368471304374621554116607,158,100646912⟩),PP77ShapeBook.unpack 37 0x4fc13f0f87d0c1f0f83ea1fa307c43c3eb2303fc4d61f4983f561f03fc369b907c23)
private def box130 : Box := ((66,⟨[71, 751, 1951, 6143, 12241, 16381, 1048573, 33554167, 76985287],[],89202980934874377600122940161292678244520897,147,76985288⟩),PP77ShapeBook.unpack 33 0x23f48c260b0fcc81fe01ff201fe21e1f04fc499f721f0f03fd5431)
private def box131 : Box := ((67,⟨[71, 751, 1951, 6143, 12241, 1048573, 4194271, 9623161, 33548287],[],2854495426979523238083925585475520422049420941,152,33548288⟩),PP77ShapeBook.unpack 41 0x13f06fc7721b0787c3e1b06c4161f03fc3c3c3ea4b2813f04ff56530f83c3ebb503fc331d80c)
private def box132 : Box := ((67,⟨[71, 751, 1951, 6143, 12241, 16381, 1048573, 9623161, 33554167],[],11150372761697006473727592558893563790548991,144,33554168⟩),PP77ShapeBook.unpack 31 0x4fc1ff103fc4b6a21f21a88781fe135482c0ff03fca61d87c3f130ec762b)
private def box133 : Box := ((66,⟨[71, 1951, 12241, 131071, 1048573, 6152191, 9623161, 25161727, 33548287],[],2993155504994627923328308406799301396442321594324509,172,33548288⟩),PP77ShapeBook.unpack 42 0x13f03fd40ff5458787d6d6609fa81fe1f03fd4426a1f03fd7564a61f0f83c0ff55150ec3c3c3e2a3)
private def box134 : Box := ((70,⟨[71, 751, 1951, 6143, 12241, 16381, 1048573, 2405791, 4194271],[],348449267815992527511276402569024129803073,139,4194272⟩),PP77ShapeBook.unpack 44 0x1e1f07fc17f04fc772a07f922c30162b03fd772a1f0fc943c3c0ff504fd55476203fd43e3b51)
private def box135 : Box := ((70,⟨[71, 751, 1951, 6143, 12241, 16381, 131071, 1048573, 4811581],[],21778079904659464102265296419068488067843,135,4811582⟩),PP77ShapeBook.unpack 45 0xf0f03fc0ff058787c3fa307c3e0f0f03fdaa030f87c77321f0f0f0f87c3e3587878781fed51187c06a)
private def box136 : Box := ((71,⟨[71, 751, 1951, 6143, 12241, 16381, 131071, 1048573, 2405791],[],10889042215419546465507476593936005021473,134,2405792⟩),PP77ShapeBook.unpack 44 0x27e1f505fc07fe8c31d80c3f21e0df82c3c0ff5d81fe43d190f84c3e1b903ff661e1f03fd426232d45683)
private def box137 : Box := ((71,⟨[71, 751, 1951, 12241, 16381, 75181, 131071, 1048573, 1572607],[],87112318539221747629292628429603406985107,137,1572608⟩),PP77ShapeBook.unpack 40 0x13f3992c3e07f82c1ff04fd4aa2b41aac3e1fadd0d761f0f8787d760f0faec1e1f430f0fdd8361fd3)
private def box138 : Box := ((70,⟨[751, 1951, 6143, 16381, 75181, 524287, 1163263, 1566847, 4194271],[],11417984140189992112435698328213294696474312567,154,4194272⟩),PP77ShapeBook.unpack 20 0x7f82ffa1b0fa2c361f318a87f40ff58187d16039)
private def box139 : Box := ((69,⟨[1951, 12241, 16381, 75181, 524287, 1163263, 1572607, 4194271, 6152191],[],187072222182763618375278011774034108261396721822409,168,6152192⟩),PP77ShapeBook.unpack 37 0x3fc3e07fa8ec46a1f03fc0ff03fd77163b018c87c3f1b10f0ff587c0ff0fd587e36bb0f87fac779b)
private def box140 : Box := ((68,⟨[6143, 12241, 16381, 131071, 524287, 1163263, 3995647, 4811581, 6152191],[],2993155556538077906094586082054644228333826733140377,172,6152192⟩),PP77ShapeBook.unpack 47 0x13f0f8ec3c0ff5f580ff0f86d3607fb6440ff04fc43e07fb407feaaa4c3e21f4b0f81fe2da87f6643c3e9b1)
private def box141 : Box := ((67,⟨[1951, 6143, 12241, 16381, 524287, 1163263, 4811581, 6152191, 33554167],[],374144437851121481296679394811915443608691737297857,169,33554168⟩),PP77ShapeBook.unpack 28 0x7c13f04fc081fe8b0f98c0ff929c878787c530fb2e43c3c3e56b3)
private def box142 : Box := ((67,⟨[1951, 6143, 12241, 524287, 1163263, 4194271, 4811581, 6152191, 33548287],[],95780976089386788547426042778980690640146063659235507,177,33548288⟩),PP77ShapeBook.unpack 31 0x1f04fc13f458207fa443c3e07fb543e4308c0ff03ff7643fb21ea3)
private def box143 : Box := ((66,⟨[751, 1951, 6143, 12241, 1163263, 4194271, 9623161, 16777183, 33548287],[],748288874967249711110017348063090755941216355518983,170,33548288⟩),PP77ShapeBook.unpack 32 0x1f04fed61efb0f0f0f0fa4c1f04fce607f881fe2207f9443e1f8359843c966b)
private def box144 : Box := ((68,⟨[1951, 6143, 12241, 16381, 524287, 1163263, 4194271, 4811581, 6152191],[],46768056125197837469179454878351395210617837769241,166,6152192⟩),PP77ShapeBook.unpack 41 0xbf827e04fc3fa3b140ff288787c0ff6aaec13f04fd4504fd5516209f837b931d82c57d3)
private def box145 : Box := ((70,⟨[751, 1951, 6143, 12241, 16381, 524287, 1163263, 2405791, 4194271],[],2854496670345880659281247050314711532244390211,152,4194272⟩),PP77ShapeBook.unpack 41 0x3c0ff0581fe07fea6d3607f81fe1f7b0f82ffa09fa886a07fa81fe6a843c9622b03fc3f5b2d9ac2eb)
private def box146 : Box := ((70,⟨[751, 6143, 12241, 16381, 131071, 524287, 1163263, 2405791, 3995647],[],182687784736938801717021972439104571503394454467,158,3995648⟩),PP77ShapeBook.unpack 22 0x7c3c0ff1a5b8c3e0b0f03fda607f81fe1f49e87fec626223)
private def box147 : Box := ((71,⟨[751, 1951, 12241, 16381, 75181, 131071, 524287, 1163263, 1572607],[],713624180572623246094077353681291580564469049,150,1572608⟩),PP77ShapeBook.unpack 50 0x27e1e1f0f827e0d87cac3c3e1350f81fef3595aae6061f0fd0c661e1e1e1e1e07f826207f82c3e1b0f0f0fc87c13f0aa)
private def box148 : Box := ((71,⟨[751, 1951, 6143, 16381, 75181, 131071, 524287, 1163263, 1566847],[],356812089452217669332539412826983461288406167,149,1566848⟩),PP77ShapeBook.unpack 31 0xbf827ea07fc81fe9150f0f83c3c3f20311fac3e07f8276b0f0f9a60b5)
private def box149 : Box := ((69,⟨[71, 1951, 16381, 131071, 524287, 1566847, 1572607, 2405791, 6152191],[],1461501800376462079113741630369726255382057776661,161,6152192⟩),PP77ShapeBook.unpack 33 0x1e07f87d40ff10f03fc3c13f14a21f990f87d43ea1f54987cec3e21fbb)
private def box150 : Box := ((71,⟨[71, 751, 1951, 16381, 75181, 131071, 524287, 1566847, 1572607],[],5575190145216943574731549955471952921012511,143,1572608⟩),PP77ShapeBook.unpack 42 0xff04fc1f0f03fc0ff0361310f03ff4b721f0f82ff221f1d0f87c3e935143c3ead32582ca61f13)
private def box151 : Box := ((72,⟨[71, 751, 1951, 6143, 12241, 16381, 75181, 131071, 1048573],[],340282710674974227945535417585610218643,129,1048574⟩),PP77ShapeBook.unpack 52 0x5fc3e0b0fbac3da609f87c0ff088787f743c3e1f04fd6426207da7a1e1f03fc3e1f0f8e6a1f03fd7421ecb53d8ad06)
private def box152 : Box := ((72,⟨[751, 1951, 6143, 12241, 16381, 75181, 131071, 524287, 1163263],[],2787596227956269176441359591852366280582201,142,1163264⟩),PP77ShapeBook.unpack 27 0xff058ac13f0f87c0ff2f0c461f03fc07f8aa887c3fa3b11a0ec67b)
private def box153 : Box := ((72,⟨[71, 751, 1951, 6143, 16381, 75181, 131071, 524287, 1566847],[],21778100353150968029250735483476931486239,135,1566848⟩),PP77ShapeBook.unpack 35 0x3e0b03fc3c3df61f0f0f81fea130987c0ff6e887878787e0c3c3c3c3c3c3c3c3c3e28b)
private def box154 : Box := ((73,⟨[71, 751, 1951, 6143, 16381, 75181, 131071, 391711],[],10384607407395811184484130427498561,114,391712⟩),PP77ShapeBook.unpack 49 0x9f82fe1e1e1ed350f887c43e1f966c4960b03fc0ff2983c3e21f10f0f81ffa50fc8a878781fe1f55d87e46aa2b)
private def box155 : Box := ((68,⟨[71, 751, 6143, 16381, 249727, 783421, 1048573, 4811581],[],1361129715972647105349269571717775453721,131,4811582⟩),PP77ShapeBook.unpack 49 0x1fe07f81fe48cc40ff04fc26458790c0ff0f7d87c17f504fc2521ec87e862350f0f0f87cac1e1e1e09f943f32)
private def box156 : Box := ((69,⟨[751, 6143, 16381, 249727, 524287, 783421, 1163263, 2405791],[],5575188999539146422428684976104822222796217,143,2405792⟩),PP77ShapeBook.unpack 48 0x1f0f81fe4303fc3fa3303fc1fd1988792db61f03fd21e07fb543e9b03fc13f9098ca6c3c3c3eb61e1e1e1e1e07f9fb)
private def box157 : Box := ((70,⟨[71, 751, 6143, 16381, 75181, 249727, 783421, 1048573],[],21267665072361783377909139567912101321,125,1048574⟩),PP77ShapeBook.unpack 36 0x7c3ea1f50f03fd43e735a587c161e1f0f03fc3b0787c0ff01fe1f398c8ec07f876)
private def box158 : Box := ((74,⟨[71, 751, 6143, 12241, 16381, 75181, 249727],[],316915025734370911338422068817,99,249728⟩),PP77ShapeBook.unpack 47 0x1e1e1f03fc161f0f87cac3ed3018ac3c3c3c3c3c3e07fcaac3c3f961e1f03ff538b0f0f0f0f03fd43e07f88887c37203)
private def box159 : Box := ((71,⟨[71, 751, 6143, 16381, 37591, 97927, 131071, 249727, 1048573],[],174224588475042210500138262353369604793487,138,1048574⟩),PP77ShapeBook.unpack 36 0x3e1f0f87c3e1b1da87c3c3e09878787c3e134988c3c3e130187c3c3e3b0f84c061e1e1f99)
private def box160 : Box := ((75,⟨[71, 751, 1951, 6143, 12241, 16381, 75181],[],2475908552970874787352835121,92,75182⟩),PP77ShapeBook.unpack 47 0x7f81fe07f81fe0362c43eb4b0f87d7603687c1609f8ad07630f0f8787c4c3e1e1f03fc0ff28ec0ff28ec43c3fbb3e3)
private def box161 : Box := ((76,⟨[37, 71, 127, 751, 1951, 12241, 16381, 24571],[],618976646370765423072151123,90,24572⟩),PP77ShapeBook.unpack 48 0x6fc13f110f0f0f0f0f03fd23550587c07faa8827fa4b0f81ffa1f07c3c3e65dad571607f90c3e5b10f0fa4d262b)
private def box162 : Box := ((76,⟨[71, 751, 1951, 6143, 12241, 16381, 37591],[],1237970742803742356863840931,91,37592⟩),PP77ShapeBook.unpack 51 0x3e0b0f0f0f03fc561f04fc1f2d80ff154987c3e0f0f0f0fb9943e1e1f01887827e228b0f03fc0ff5150f0f0f03fda5)
private def box163 : Box := ((73,⟨[37, 751, 1951, 24481, 24571, 36067, 524287, 1048447],[],166153552038496401534585286613195717,118,1048448⟩),PP77ShapeBook.unpack 43 0x7f81fe223027e1f0f0faec1304fc0ff07c3c0ff14d83b0fe8ec03fc13f0fc840ff99aa2e451)
private def box164 : Box := ((70,⟨[71, 1951, 8191, 24481, 37591, 786271, 1048573, 196870111],[],43556143012309822896855580140480603065821,136,196870112⟩),PP77ShapeBook.unpack 20 0x7f81fea9ed87827e09faa9a1f0facad26)
private def box165 : Box := ((72,⟨[71, 751, 1951, 8191, 24481, 37591, 786271, 1048573],[],166153527501412730932724169010606861,118,1048574⟩),PP77ShapeBook.unpack 38 0xf827e0b03ff43e07faa813f5550781fe23207fc0ef6a1e1f0fa4c061e1e07f83e3a1)
private def box166 : Box := ((72,⟨[751, 1951, 8191, 24481, 37591, 524287, 786271, 1163263],[],1361129825273340540507968435211690293927,131,1163264⟩),PP77ShapeBook.unpack 35 0x27e1e1f03fd4132983e07f8781fe0987721e07f827ea1e07f80ffdd264772)
private def box167 : Box := ((72,⟨[71, 751, 1951, 24481, 24571, 37591, 1048447, 1048573],[],664614321375645848926420589437659937,120,1048574⟩),PP77ShapeBook.unpack 49 0x9f827e1f130f81fe09f828a4c3e0bfa801fe1f990f83c0ff280f161f03fc13f19281fe3bd51adb)
private def box168 : Box := ((75,⟨[71, 751, 1951, 8191, 24481, 24571, 37591],[],4951781457389290969990589557,93,37592⟩),PP77ShapeBook.unpack 33 0x13f1181fed6d81fe07f87c17f0fa4c643f03501e6fb60b1587d0607feab0ed61e1e1fc3)
private def box169 : Box := ((75,⟨[37, 751, 1951, 8191, 24481, 24571, 36067],[],2475887945711984410541057723,92,36068⟩),PP77ShapeBook.unpack 34 0xf87c1607f87c3e6329a81fe5303fc0ff8187d2621543c3c3fa1f0f81ff2155)
private def box170 : Box := ((70,⟨[71, 751, 24571, 75181, 97927, 131071, 249727, 524221],[],42535477890281188845765584651810040733,126,524222⟩),PP77ShapeBook.unpack 53 0x1e1f03fc3c3e0f0f0f0fee8c3f21f0f8ed4761e1e1f0f87c3c3fa1f4ec3ff61e1f0f0f9761e1e07f81b90f0f83c3c3fabb)
private def box171 : Box := ((77,⟨[37, 71, 127, 751, 6143, 8191, 12241, 15607],[],618999963825262652127285893,90,15608⟩),PP77ShapeBook.unpack 44 0x13f05847e09f87e4621f06c3e0fed8abec17f5504fc2a84c5683b1e6c3e1ff18787878781fef30d817ff837ff)
private def box172 : Box := ((77,⟨[37, 71, 127, 751, 1951, 8191, 12241, 24571],[],309507216312980866881386353,89,24572⟩),PP77ShapeBook.unpack 41 0x3e0f0f0f0f0f0f82c3c3c3c3c3c3c3c3c3e07f81fe030781ffbaa1f07c3f0b49883c3fa1e1f43)
private def box173 : Box := ((78,⟨[71, 751, 1951, 6121, 6143, 8191, 9397],[],77378040229913204109646907,87,9398⟩),PP77ShapeBook.unpack 51 0x9f827e0b03fc0ff81cef6607f81fe0f03fd54260fa4c3e1e1e09f8aa0fb4c3e6356c561e1f0f87c0ff5098b61e1f43c98)
private def box174 : Box := ((78,⟨[37, 71, 127, 751, 1951, 6143, 8191, 12241],[],77379953189151498321287549,87,12242⟩),PP77ShapeBook.unpack 47 0x4fc1609f827e2b0f0f0f9587c060f65a0e6c607f81ffe305ffe1f07c3e1f03fd46a21e1e1e1e1e1e1f2188787cec3fa6037ff)
private def box175 : Box := ((75,⟨[71, 751, 6143, 12241, 15607, 150343],[],2417861749324509775086311,82,150344⟩),PP77ShapeBook.unpack 29 0xff03ffe6aa07f8787c13f01fe0fa87c2c07faea880c26207f9cc266b)
private def box176 : Box := ((76,⟨[71, 751, 9397, 12241, 15607, 24571],[],604477021275819228181993,80,24572⟩),PP77ShapeBook.unpack 36 0x1e1e1f0f03fc0ff0f87c2617587c3e0fa5b2c3c3c3c0ff0fc6c1f7b0787878787e27203)
private def box177 : Box := ((71,⟨[71, 127, 751, 15607, 56821, 131071, 262111, 391711, 524287],[],10889053963461241976580507305528647136581,134,524288⟩),PP77ShapeBook.unpack 29 0xf81fe1303fc3f3b03fc643e07fae610f03fc0f03fc41187fb69)
private def box178 : Box := ((68,⟨[71, 127, 12241, 131071, 499423, 524221, 524287, 6152191, 7273087],[],22835963457515637597161843336767608766852997563,155,7273088⟩),PP77ShapeBook.unpack 32 0x3fc1bf0f8781fe1266a09f80ff9104c09f97443fb207f90c4eb)
private def box179 : Box := ((69,⟨[71, 127, 12241, 56821, 131071, 499423, 524221, 524287, 6152191],[],178405989041447743428386474716784261997877129,148,6152192⟩),PP77ShapeBook.unpack 30 0x3fc1607f8787a8c3e81881fe09f9cc3e1f0f25ba607fef0c3c3c3e1b006)
private def box180 : Box := ((72,⟨[71, 127, 751, 12241, 56821, 131071, 262111, 499423],[],20769273239415948278737611057206317,115,499424⟩),PP77ShapeBook.unpack 41 0x3e1e07f87c3ea09f827f2cb077a329878787c3e09f8787c66a6b2e8787d26058ec3e1f0f9f72)
private def box181 : Box := ((68,⟨[127, 751, 56821, 131071, 499423, 524287, 783421, 1048447, 1163263],[],45671944270583615543477990211030452469597771119,156,1163264⟩),PP77ShapeBook.unpack 52 0x3fc43e09f881ffa730f03fea60f0f0f0f04fd740ff083721e1e1e1edb0f03fc07f8782fe116043c3c3ea1e1f91)
private def box182 : Box := ((68,⟨[71, 127, 751, 56821, 131071, 499423, 783421, 1048447, 1048573],[],5575187985379336961721697607600098433854117,143,1048574⟩),PP77ShapeBook.unpack 31 0x27ea1f0f87e641f90f0f0f0f0f6187c0ff05ff40ff5928641b5)
private def box183 : Box := ((69,⟨[71, 127, 751, 8191, 56821, 131071, 499423, 783421, 1048573],[],43556197679274344867658951862948156913701,136,1048574⟩),PP77ShapeBook.unpack 48 0x3c3ebb0f03fc0ffd03fc118781ffb30f0f0f0fd5878787c3e07f80c5761f15d8787e4761e1f901878787878787f43e1b1)
private def box184 : Box := ((70,⟨[71, 127, 751, 56821, 131071, 391711, 499423, 524287, 1048447],[],1393800104694936486755917199953633301008093,141,1048448⟩),PP77ShapeBook.unpack 34 0x3c3c3c3e1e1e07fa8b4c3e07fc87c3c3ea1e1f16c3c0ffa1d0c761e1e1e07fb0c276b9)
private def box185 : Box := ((73,⟨[71, 127, 751, 12241, 15607, 56821, 131071, 262111],[],649041088311040350136573397240053,110,262112⟩),PP77ShapeBook.unpack 54 0x1fe07f87827ea1fd0faaccc60f03fc261f0f03fc443e07fa86c23282c561e1e1f0fdac3c3c3c3c3e1e1f0f827eba1b13183c3f06)
private def box186 : Box := ((73,⟨[751, 8191, 12241, 15607, 56821, 131071, 144271],[],324519532884342183928534777503059,109,144272⟩),PP77ShapeBook.unpack 37 0x1fe1e1e1f50187c3c3e1e07f87c0ff90aa80c3c3ee5c81fe1e1ed30f0f0f8a4c3c3fc31)
private def box187 : Box := ((73,⟨[71, 127, 751, 8191, 15607, 56821, 131071, 391711],[],649041907577299471455824742842203,110,391712⟩),PP77ShapeBook.unpack 34 0x1e1e1f0f81fe0b15878787c3e1f0fbcc3ee304fca221e1e1f0b0f81fe34311d80d0763)
private def box188 : Box := ((74,⟨[71, 127, 751, 8191, 12241, 15607, 56821, 131071],[],20282611391188204646003688119893,105,131072⟩),PP77ShapeBook.unpack 29 0x9f82c13f0f80d413f551d887e43c3ea230f87c0ff9590fca45683)
private def box189 : Box := ((75,⟨[71, 127, 751, 8191, 12241, 15607, 56821],[],154745225039773898467271083,88,56822⟩),PP77ShapeBook.unpack 40 0x4fc13f01fe153987878787878781fe1f0da84fa60b0f87c0ff45ac878787c3ea63b118787c3f5b99)
private def box190 : Box := ((76,⟨[71, 127, 751, 7103, 12241, 15607, 16381],[],38685987157904584647630179,86,16382⟩),PP77ShapeBook.unpack 40 0xbfc8787c3c13f1503fc1e331d8b40ff5510f0f0f0f87878787c3ea030fc8c3c3e261e1e1edb)
private def box191 : Box := ((76,⟨[71, 127, 751, 8191, 12241, 15607, 28411],[],77373974210327453394935653,87,28412⟩),PP77ShapeBook.unpack 32 0x4fc0ff04fcaa130f87c3e28b0fad61f0f83c3f32a1e1fdb058787c76235)
private def box192 : Box := ((74,⟨[751, 1951, 12241, 16381, 28411, 36067, 131071],[],10141233697343406124387164354419,104,131072⟩),PP77ShapeBook.unpack 40 0x3e07f8787b4c0ff00c061e1e1e1f4b0f81fe209fc0c3ea61e1f0f21c8ec3e1f03fc3d96a1f2d887e4c46)
private def box193 : Box := ((70,⟨[751, 1951, 16381, 56821, 131071, 144271, 524287, 783421],[],2722259773975710255331506979928509992899,132,783422⟩),PP77ShapeBook.unpack 36 0x5fd43e0fcbac3ea1e1f0fcec3e1e1fb3d0fa8cc0ff9d0f0f0f0f81ffa1f798ec063b1)
private def box194 : Box := ((73,⟨[71, 1951, 12241, 16381, 56821, 131071, 190753],[],10141283231832900140751196305751,104,190754⟩),PP77ShapeBook.unpack 39 0xf87c3c3c3e1b07c3e1f04fc76aab5581fe9b0fcac772c58787878787c3ea07f87e160fb56031)
private def box195 : Box := ((74,⟨[71, 127, 751, 1951, 16381, 56821, 97927],[],309488226600846799409224063,89,97928⟩),PP77ShapeBook.unpack 48 0xff0f03fc3c3e1fd1d8ec3c3e07f827e21f1d836207f827e11310f0f0f0f0f0f0fbf63b75878787c1e1e1fd95)
private def box196 : Box := ((77,⟨[71, 127, 751, 1951, 7103, 12241, 16381],[],4836058239576590289455147,83,16382⟩),PP77ShapeBook.unpack 47 0x1f3181fe07f87c1e1f6586c163303fc561f0f878787878781fe09f976bb104c3c3e8303fd76630f0f0f0f0f0f0fe84ec61)
private def box197 : Box := ((77,⟨[71, 127, 751, 1951, 7103, 8191, 24481],[],4836155915884960249503497,83,24482⟩),PP77ShapeBook.unpack 30 0xf0f0f0f81fe1e07f878787e0621f03fc3e035a18787c3ea1fb396d9ec223)
private def box198 : Box := ((76,⟨[71, 1951, 8191, 9011, 9397, 24481],[],604473182090629004364329,80,24482⟩),PP77ShapeBook.unpack 40 0x1e1f0fa2c3e1f0f0fa87c3c3ea1f09a8787d7960f0f8787b8e261f0f04fd406230f0f87e47763b)
private def box199 : Box := ((73,⟨[71, 6121, 9011, 15607, 131071, 150343, 262111],[],81129975326659710573057105402317,107,262112⟩),PP77ShapeBook.unpack 46 0x13f06fc57603fc2cd88c17f0f0f9d603fc2482fe04fc3c13f0feea6c1f91080ff4ab1653)
private def box200 : Box := ((73,⟨[71, 6121, 8191, 9011, 131071, 150343, 499423],[],81130122404209874594172410905253,107,499424⟩),PP77ShapeBook.unpack 48 0x1f03fc0ff04fc3c0ff076081fe931a87c13f03fc1f0f2188f6a21f0f59a8787c3c3c3c3c3c3c0ff04c43f8603)
private def box201 : Box := ((77,⟨[71, 6121, 8191, 9011, 9397, 15607],[],1209017046988880932339673,81,15608⟩),PP77ShapeBook.unpack 33 0xf8787c3c3e1f10f86d7961e1e1e1eb30f87c0ff058ac3e1f0f87c263b53d8792f3603)
private def box202 : Box := ((75,⟨[71, 9011, 12241, 15607, 16381, 37591],[],19343055565584087191136209,85,37592⟩),PP77ShapeBook.unpack 47 0x1f2181fe09faa83e1f50f0f0faaccb61f04fc13f01eed43c3de61e1e1e1e1e1fdb58187c3c3c3c3eabb10f87c46ac3)
private def box203 : Box := ((76,⟨[37, 71, 127, 8191, 9011, 15607, 24481],[],2417995102945589953071551,82,24482⟩),PP77ShapeBook.unpack 50 0xf83c3c3c3e1f0f04fc3e1f0cc3c3e0f1987c3c3e3b1981fe1fc198c441e1e1e1e07f81fe0d8883c3c3c3c3c3c3e77d3)
private def box204 : Box := ((78,⟨[37, 71, 127, 1951, 8191, 9011, 12241],[],151140550607209086972023,78,12242⟩),PP77ShapeBook.unpack 38 0x3e07f87c3e03fc1e09fa81fe91d0f0f6981fe07faec0ff4587c3e93590787cac33058acbb)
private def box205 : Box := ((70,⟨[71, 751, 18793, 131071, 1048447, 12534271, 63926143],[1],85070591785130129357790857101676997843,127,63926144⟩),PP77ShapeBook.unpack 74 0x8bf927e5f52ea437e9cb649f964be3927eaa9f5505f0a3f547fd748ff17cb8bc07fca8ec3e1f55d85f2713feaa321f1787623fc05)
private def box206 : Box := ((70,⟨[71, 15607, 18793, 24481, 524287, 1048447, 6152191, 67108351],[1],89202982005752148625922495167470299149527579,147,67108352⟩),PP77ShapeBook.unpack 83 0x85fc93f24fd17f2b1fe17801f4f97c5ea5f023207f86b44fd1ff2f44fc2f803fcbd0ff0a08ff0bc57a7a790ff0997cbe5f8185e6f4f08ff4f1ea)
private def box207 : Box := ((70,⟨[71, 8191, 15607, 18793, 24481, 1048573, 6152191, 67108351],[1],1393796593999621257063919418362456351454673,141,67108352⟩),PP77ShapeBook.unpack 72 0x149fa27e0dfb2fe17c17c50978a0ff172f8f7507ecc3e1f91d8cd0ff45fd13f0bc213f23fc5f003279789f6f4fe1ffa5f2e6f13d3c)
private def box208 : Box := ((72,⟨[71, 751, 8191, 15607, 18793, 24481, 131071, 1048573],[1],332307062464201896850842477369900513,119,1048574⟩),PP77ShapeBook.unpack 63 0x227e8dfa7c8ff2f8bea44fd50ffd1b83b237e07fed2c89f979420f0f90f53c40b4f00ff03fc1e07f96543fab30f81febaa15)
private def box209 : Box := ((72,⟨[71, 751, 15607, 18793, 24481, 131071, 524287, 1048447],[1],21267651995271421961050930107445789899,125,1048448⟩),PP77ShapeBook.unpack 46 0x12ff8df97cbc43fe45fd381f65e6f888165f179781f0f976530f83c0ff54a97b7c7)
private def box210 : Box := ((73,⟨[71, 751, 8191, 18793, 24481, 131071, 499423],[1],10141215448684899335492622857709,104,499424⟩),PP77ShapeBook.unpack 84 0x49fa7d37e0b84fca60f4e1e5e23fd1605d3e87f927e09faa7cf927e54f897c5e535390ff23fc8ff23fc27c9f54f0bcbcbc54f4f847f97c8ff68bd25edf23fc1476)
private def box211 : Box := ((72,⟨[71, 751, 24481, 150343, 499423, 1048447],[1],79228247609980522225214128893,97,1048448⟩),PP77ShapeBook.unpack 45 0x97f25fc5f52fa27e07fc7d4bc3cbc5b31fe4f05e2f2fa395517f17d39553c2f94c)
private def box212 : Box := ((72,⟨[71, 751, 15607, 24481, 150343, 524287, 1048447],[1],1298075732104863097370942747532219,111,1048448⟩),PP77ShapeBook.unpack 78 0x117f46fc47fa97a1fe4fa8df54f0244fd48ff2f927e1e9f43fc93f4f054ede2e0897848df948ff47a27eaa8f2f8bc5ede47fa7cb8512f517c)
private def box213 : Box := ((73,⟨[71, 751, 8191, 24481, 150343, 499423],[1],618971274822046758249800829,90,499424⟩),PP77ShapeBook.unpack 56 0x11bf25fc43fd3d93f297ca23fd0ff017c127e25f2f97cbca4f27c8ff06f00b2f24fe463d3c45e)
private def box214 : Box := ((74,⟨[71, 751, 8191, 15607, 18793, 24481, 131071],[1],316913617329648862645559705781,99,131072⟩),PP77ShapeBook.unpack 59 0x25fc1709f8ad0649fa7c49faa1ff2c7f90ff2b7922f24cbe9f17c8ff8fb42f2f85f45a797cbfa9e0443c3d671e5e5e5e)
private def box215 : Box := ((74,⟨[71, 751, 8191, 15607, 24481, 150343],[1],19342891068588518662545861,85,150344⟩),PP77ShapeBook.unpack 57 0x337e89f88ff54f4f93c87fa97c280b26fca2b23ff0ff17cbe463fe4be6ea2f63fc3e1f90c69e9e9e5fd1780623)
private def box216 : Box := ((74,⟨[71, 751, 15607, 18793, 24481, 262111],[1],77371783720895569880156331,87,262112⟩),PP77ShapeBook.unpack 61 0x18ff03fd574be47fa27e5e47f93fe1f17db978078787c76d313c8623fd3e47f9bc23fcb8bd0ff5178265e5e0ef94bd3e5)
private def box217 : Box := ((71,⟨[71, 16381, 18793, 24481, 131071, 249727, 524287, 6152191],[1],43556143192373541693749924279442982234377,136,6152192⟩),PP77ShapeBook.unpack 50 0x55fb7c4fa97b58ff0f86d38bdbc3e2bb43fdbe47f83e2f879785eadf17a7ca5f4fa7178ec6477)
private def box218 : Box := ((73,⟨[71, 751, 16381, 18793, 24481, 131071, 249727],[1],10141225845802839360505346179431,104,249728⟩),PP77ShapeBook.unpack 73 0x4bf937e0b0f0f80ff50f87c8c5448ffb5f2fe87f97972f17e99bf63fda5e1e9ea58b27eac7f97cb89f07a7378bc2f8bc2f2e2f4f2e1787878787d572)
private def box219 : Box := ((69,⟨[71, 16381, 24481, 150343, 249727, 1048573, 49217527],[1],42535296256196736526373678108712536931,126,49217528⟩),PP77ShapeBook.unpack 46 0x227f41fe47fa1fea2780f23fc97f0046fc07f8bd43edf1b4b3f62f0faa6c)
private def box220 : Box := ((71,⟨[751, 16381, 24481, 150343, 249727, 524287, 1163263],[1],5316913504212884793821413973038662321,123,1163264⟩),PP77ShapeBook.unpack 72 0x49f96e0ff23fc493f03fc8ff52fa821fe5f52f2f05f047f91fe5f527c3797c2f12c0ff543fc9ffcf511fe9ed227ea5c46f273b7a78765e)
private def box221 : Box := ((71,⟨[71, 751, 16381, 24481, 249727, 524287, 1202743],[1],2596149245237051442610093825195257,112,1202744⟩),PP77ShapeBook.unpack 56 0x193f524fd0ff24fc3ef997c5e9c065e5e5e5e523fc76dfd6f10ff227e52f27d3d45e5f6faecbd429e5f9af4f12d3e2de)
private def box222 : Box := ((73,⟨[71, 751, 16381, 24481, 150343, 249727],[1],618971909412385399265951511,90,249728⟩),PP77ShapeBook.unpack 57 0xcbf897f26fd1ff543fc93f11fe5d3d41f6e2f57c5f2f17c5e02d961e1f911da783e1fd5d8ec54be0568303b2f5)
private def box223 : Box := ((77,⟨[71, 751, 8191, 9397, 12241, 15607],[1],604526223752012774983359,80,15608⟩),PP77ShapeBook.unpack 50 0x2fa782ff436f83c3c3e23b63fc93f43fc87f84b788427b3fea0b15c87c0ffd98761e1e1fb34187878787c363b)
private def box224 : Box := ((79,⟨[71, 751, 1951, 6121, 8191, 9397],[1],37788396661198048564047,76,9398⟩),PP77ShapeBook.unpack 50 0x4f2f82cbcbc9bf525fc2b3d8787c3f21e1e1f0983e0f0f0faac7647f825fc3c3f21f13418790e48ff02f8)
private def box225 : Box := ((79,⟨[37, 71, 127, 751, 1951, 8191, 12241],[1],37789330875379211291529,76,12242⟩),PP77ShapeBook.unpack 37 0x2f87878787c3c3e1e1e1f90fe878787d2c3e1e1f03fc3e136aac1e1f0f0fae8c4625e)
private def box226 : Box := ((80,⟨[71, 127, 751, 1951, 6121, 7103],[],147623872477166779247,68,7104⟩),PP77ShapeBook.unpack 65 0x1e1f03fc13f0581fe0f87c3e07face643c3c3c3c3c3c3c0ff0d61e07faad476515907630f0f0f0f0f0f83c13f1d81ffa1f0feea887c0ff07d760faec5)
private def box227 : Box := ((80,⟨[37, 71, 127, 751, 1951, 6121, 6143],[],4723860002704169283659,73,6144⟩),PP77ShapeBook.unpack 63 0x7f827e0b1587c0ff03fc630f83c3c3c3c3e21e1e1e1e1e1e1f06c510f0f81fe07f80ff90f878787878787bcc07f8ec3c3c3e2430f0fc1a0d630f8f63b)
private def box228 : Box := ((81,⟨[37, 71, 127, 751, 1951, 6121],[1],2306947746721879839,62,6122⟩),PP77ShapeBook.unpack 56 0x227e0b1591fe1f03fc3e0bfb413f14b607f827eaa01ffa2130dca0ec61e1e1e1e1e1e1e1f31e4fc60bffc1bff8787878787878787878787d261fab)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts0 : ((rowGood true box0 [] ∧ rowGood true box1 []) ∧ (rowGood true box2 [box0] ∧ (rowGood true box3 [] ∧ rowGood true box4 []))) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts1 : ((rowGood true box5 [] ∧ (rowGood true box6 [box5] ∧ rowGood true box7 [])) ∧ (rowGood true box8 [box4] ∧ (rowGood true box9 [] ∧ rowGood true box10 []))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts2 : ((rowGood true box11 [] ∧ (rowGood true box12 [box11] ∧ rowGood true box13 [box10,box12])) ∧ (rowGood true box14 [box13] ∧ (rowGood true box15 [] ∧ rowGood true box16 [box14,box15]))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts3 : ((rowGood true box17 [] ∧ rowGood true box18 []) ∧ (rowGood true box19 [] ∧ (rowGood true box20 [] ∧ rowGood true box21 [box20]))) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts4 : ((rowGood true box22 [box19] ∧ (rowGood true box23 [] ∧ rowGood true box24 [box17,box18])) ∧ (rowGood true box25 [] ∧ (rowGood true box26 [] ∧ rowGood true box27 []))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts5 : ((rowGood true box28 [box26,box25] ∧ (rowGood true box29 [box23,box24,box22,box21] ∧ rowGood true box30 [box3])) ∧ (rowGood true box31 [box29,box28,box27] ∧ (rowGood true box32 [] ∧ rowGood true box33 []))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts6 : ((rowGood true box34 [box32,box33] ∧ (rowGood true box35 [] ∧ rowGood true box36 [])) ∧ (rowGood true box37 [] ∧ (rowGood true box38 [] ∧ rowGood true box39 []))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts7 : ((rowGood true box40 [] ∧ rowGood true box41 [box38]) ∧ (rowGood true box42 [] ∧ (rowGood true box43 [box41,box39,box40] ∧ rowGood true box44 [box35,box36]))) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts8 : ((rowGood true box45 [box42,box43] ∧ (rowGood true box46 [box37] ∧ rowGood true box47 [])) ∧ (rowGood true box48 [box34] ∧ (rowGood true box49 [] ∧ rowGood true box50 []))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts9 : ((rowGood true box51 [box50,box49] ∧ (rowGood true box52 [] ∧ rowGood true box53 [box51])) ∧ (rowGood true box54 [box52] ∧ (rowGood true box55 [] ∧ rowGood true box56 []))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts10 : ((rowGood true box57 [] ∧ rowGood true box58 []) ∧ (rowGood true box59 [box55] ∧ (rowGood true box60 [box58,box57,box56] ∧ rowGood true box61 []))) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts11 : ((rowGood true box62 [box61] ∧ (rowGood true box63 [box62] ∧ rowGood true box64 [])) ∧ (rowGood true box65 [box53,box54] ∧ (rowGood true box66 [box48,box44,box46,box45,box47] ∧ rowGood true box67 [box59,box60]))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts12 : ((rowGood true box68 [box66,box65,box67,box64,box63] ∧ (rowGood true box69 [] ∧ rowGood true box70 [])) ∧ (rowGood true box71 [box70] ∧ (rowGood true box72 [] ∧ rowGood true box73 []))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts13 : ((rowGood true box74 [box72,box73] ∧ (rowGood true box75 [] ∧ rowGood true box76 [box74])) ∧ (rowGood true box77 [box75] ∧ (rowGood true box78 [box76,box77] ∧ rowGood true box79 [box71]))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts14 : ((rowGood true box80 [] ∧ rowGood true box81 []) ∧ (rowGood true box82 [] ∧ (rowGood true box83 [] ∧ rowGood true box84 [box83]))) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts15 : ((rowGood true box85 [] ∧ (rowGood true box86 [box84] ∧ rowGood true box87 [])) ∧ (rowGood true box88 [] ∧ (rowGood true box89 [box86,box85] ∧ rowGood true box90 [box79,box78]))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts16 : ((rowGood true box91 [box80,box81,box82] ∧ (rowGood true box92 [box88,box87,box89] ∧ rowGood true box93 [box69])) ∧ (rowGood true box94 [] ∧ (rowGood true box95 [] ∧ rowGood true box96 []))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts17 : ((rowGood true box97 [] ∧ (rowGood true box98 [] ∧ rowGood true box99 [box98])) ∧ (rowGood true box100 [box99] ∧ (rowGood true box101 [] ∧ rowGood true box102 []))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts18 : ((rowGood true box103 [box102,box101] ∧ rowGood true box104 [box97,box96,box100]) ∧ (rowGood true box105 [] ∧ (rowGood true box106 [box93,box90,box94,box91,box92,box95] ∧ rowGood true box107 []))) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts19 : ((rowGood true box108 [box105] ∧ (rowGood true box109 [] ∧ rowGood true box110 [box106,box104,box103,box108,box107])) ∧ (rowGood true box111 [] ∧ (rowGood true box112 [] ∧ rowGood true box113 []))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts20 : ((rowGood true box114 [box113] ∧ (rowGood true box115 [box111,box110,box109] ∧ rowGood true box116 [box112,box114])) ∧ (rowGood true box117 [] ∧ (rowGood true box118 [box117] ∧ rowGood true box119 []))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts21 : ((rowGood true box120 [] ∧ rowGood true box121 [box120]) ∧ (rowGood true box122 [box121] ∧ (rowGood true box123 [] ∧ rowGood true box124 []))) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts22 : ((rowGood true box125 [] ∧ (rowGood true box126 [] ∧ rowGood true box127 [])) ∧ (rowGood true box128 [] ∧ (rowGood true box129 [] ∧ rowGood true box130 [box128]))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts23 : ((rowGood true box131 [box127] ∧ (rowGood true box132 [box130,box129] ∧ rowGood true box133 [])) ∧ (rowGood true box134 [box131,box132] ∧ (rowGood true box135 [box133] ∧ rowGood true box136 [box126,box134,box135]))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts24 : ((rowGood true box137 [box125,box124,box123] ∧ (rowGood true box138 [] ∧ rowGood true box139 [])) ∧ (rowGood true box140 [] ∧ (rowGood true box141 [] ∧ rowGood true box142 []))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts25 : ((rowGood true box143 [] ∧ rowGood true box144 [box142,box141]) ∧ (rowGood true box145 [box144,box143] ∧ (rowGood true box146 [box140] ∧ rowGood true box147 [box139]))) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts26 : ((rowGood true box148 [box138] ∧ (rowGood true box149 [] ∧ rowGood true box150 [box149])) ∧ (rowGood true box151 [box122,box137,box136] ∧ (rowGood true box152 [box148,box147,box146,box145] ∧ rowGood true box153 [box150]))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts27 : ((rowGood true box154 [box118,box119] ∧ (rowGood true box155 [] ∧ rowGood true box156 [])) ∧ (rowGood true box157 [box155] ∧ (rowGood true box158 [box157,box156] ∧ rowGood true box159 []))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts28 : ((rowGood true box160 [box154,box151,box152,box153,box158] ∧ (rowGood true box161 [box115,box116] ∧ rowGood true box162 [box160,box159])) ∧ (rowGood true box163 [] ∧ (rowGood true box164 [] ∧ rowGood true box165 [box164]))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts29 : ((rowGood true box166 [] ∧ rowGood true box167 []) ∧ (rowGood true box168 [box165,box166,box167] ∧ (rowGood true box169 [box163] ∧ rowGood true box170 []))) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts30 : ((rowGood true box171 [box30,box7,box8,box6,box9,box16,box31] ∧ (rowGood true box172 [box170] ∧ rowGood true box173 [box1,box2])) ∧ (rowGood true box174 [box171,box68,box161,box162,box169,box168,box172] ∧ (rowGood true box175 [] ∧ rowGood true box176 []))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts31 : ((rowGood true box177 [] ∧ (rowGood true box178 [] ∧ rowGood true box179 [box178])) ∧ (rowGood true box180 [box179] ∧ (rowGood true box181 [] ∧ rowGood true box182 []))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts32 : ((rowGood true box183 [] ∧ rowGood true box184 []) ∧ (rowGood true box185 [box177,box180] ∧ (rowGood true box186 [] ∧ rowGood true box187 [box182,box181,box183,box184]))) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts33 : ((rowGood true box188 [box186,box185,box187] ∧ (rowGood true box189 [box188] ∧ rowGood true box190 [])) ∧ (rowGood true box191 [box189] ∧ (rowGood true box192 [] ∧ rowGood true box193 []))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts34 : ((rowGood true box194 [] ∧ (rowGood true box195 [] ∧ rowGood true box196 [box192,box195,box193,box194])) ∧ (rowGood true box197 [] ∧ (rowGood true box198 [] ∧ rowGood true box199 []))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts35 : ((rowGood true box200 [] ∧ (rowGood true box201 [box199,box200] ∧ rowGood true box202 [])) ∧ (rowGood true box203 [] ∧ (rowGood true box204 [box202,box203] ∧ rowGood true box205 []))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts36 : ((rowGood true box206 [] ∧ rowGood true box207 []) ∧ (rowGood true box208 [box207] ∧ (rowGood true box209 [box206] ∧ rowGood true box210 [box205]))) :=
 ⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts37 : ((rowGood true box211 [] ∧ (rowGood true box212 [] ∧ rowGood true box213 [box211])) ∧ (rowGood true box214 [box210,box209,box208] ∧ (rowGood true box215 [box213,box212] ∧ rowGood true box216 []))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts38 : ((rowGood true box217 [] ∧ (rowGood true box218 [box217] ∧ rowGood true box219 [])) ∧ (rowGood true box220 [] ∧ (rowGood true box221 [] ∧ rowGood true box222 [box219,box220,box221]))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts39 : ((rowGood true box223 [box214,box215,box216] ∧ (rowGood true box224 [box223,box218,box222] ∧ rowGood true box225 [])) ∧ (rowGood true box226 [box190,box191,box196,box197] ∧ (rowGood true box227 [box173,box174,box175,box176] ∧ rowGood true box228 [box227,box226,box198,box201,box204,box224,box225]))) :=
 ⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩
private def ticket0 : Ticket true := giveRows box0 [] facts0.1.1
private def ticket1 : Ticket true := giveRows box1 [] facts0.1.2
private def ticket2 : Ticket true := giveRows box2 [ticket0] facts0.2.1
private def ticket3 : Ticket true := giveRows box3 [] facts0.2.2.1
private def ticket4 : Ticket true := giveRows box4 [] facts0.2.2.2
private def ticket5 : Ticket true := giveRows box5 [] facts1.1.1
private def ticket6 : Ticket true := giveRows box6 [ticket5] facts1.1.2.1
private def ticket7 : Ticket true := giveRows box7 [] facts1.1.2.2
private def ticket8 : Ticket true := giveRows box8 [ticket4] facts1.2.1
private def ticket9 : Ticket true := giveRows box9 [] facts1.2.2.1
private def ticket10 : Ticket true := giveRows box10 [] facts1.2.2.2
private def ticket11 : Ticket true := giveRows box11 [] facts2.1.1
private def ticket12 : Ticket true := giveRows box12 [ticket11] facts2.1.2.1
private def ticket13 : Ticket true := giveRows box13 [ticket10,ticket12] facts2.1.2.2
private def ticket14 : Ticket true := giveRows box14 [ticket13] facts2.2.1
private def ticket15 : Ticket true := giveRows box15 [] facts2.2.2.1
private def ticket16 : Ticket true := giveRows box16 [ticket14,ticket15] facts2.2.2.2
private def ticket17 : Ticket true := giveRows box17 [] facts3.1.1
private def ticket18 : Ticket true := giveRows box18 [] facts3.1.2
private def ticket19 : Ticket true := giveRows box19 [] facts3.2.1
private def ticket20 : Ticket true := giveRows box20 [] facts3.2.2.1
private def ticket21 : Ticket true := giveRows box21 [ticket20] facts3.2.2.2
private def ticket22 : Ticket true := giveRows box22 [ticket19] facts4.1.1
private def ticket23 : Ticket true := giveRows box23 [] facts4.1.2.1
private def ticket24 : Ticket true := giveRows box24 [ticket17,ticket18] facts4.1.2.2
private def ticket25 : Ticket true := giveRows box25 [] facts4.2.1
private def ticket26 : Ticket true := giveRows box26 [] facts4.2.2.1
private def ticket27 : Ticket true := giveRows box27 [] facts4.2.2.2
private def ticket28 : Ticket true := giveRows box28 [ticket26,ticket25] facts5.1.1
private def ticket29 : Ticket true := giveRows box29 [ticket23,ticket24,ticket22,ticket21] facts5.1.2.1
private def ticket30 : Ticket true := giveRows box30 [ticket3] facts5.1.2.2
private def ticket31 : Ticket true := giveRows box31 [ticket29,ticket28,ticket27] facts5.2.1
private def ticket32 : Ticket true := giveRows box32 [] facts5.2.2.1
private def ticket33 : Ticket true := giveRows box33 [] facts5.2.2.2
private def ticket34 : Ticket true := giveRows box34 [ticket32,ticket33] facts6.1.1
private def ticket35 : Ticket true := giveRows box35 [] facts6.1.2.1
private def ticket36 : Ticket true := giveRows box36 [] facts6.1.2.2
private def ticket37 : Ticket true := giveRows box37 [] facts6.2.1
private def ticket38 : Ticket true := giveRows box38 [] facts6.2.2.1
private def ticket39 : Ticket true := giveRows box39 [] facts6.2.2.2
private def ticket40 : Ticket true := giveRows box40 [] facts7.1.1
private def ticket41 : Ticket true := giveRows box41 [ticket38] facts7.1.2
private def ticket42 : Ticket true := giveRows box42 [] facts7.2.1
private def ticket43 : Ticket true := giveRows box43 [ticket41,ticket39,ticket40] facts7.2.2.1
private def ticket44 : Ticket true := giveRows box44 [ticket35,ticket36] facts7.2.2.2
private def ticket45 : Ticket true := giveRows box45 [ticket42,ticket43] facts8.1.1
private def ticket46 : Ticket true := giveRows box46 [ticket37] facts8.1.2.1
private def ticket47 : Ticket true := giveRows box47 [] facts8.1.2.2
private def ticket48 : Ticket true := giveRows box48 [ticket34] facts8.2.1
private def ticket49 : Ticket true := giveRows box49 [] facts8.2.2.1
private def ticket50 : Ticket true := giveRows box50 [] facts8.2.2.2
private def ticket51 : Ticket true := giveRows box51 [ticket50,ticket49] facts9.1.1
private def ticket52 : Ticket true := giveRows box52 [] facts9.1.2.1
private def ticket53 : Ticket true := giveRows box53 [ticket51] facts9.1.2.2
private def ticket54 : Ticket true := giveRows box54 [ticket52] facts9.2.1
private def ticket55 : Ticket true := giveRows box55 [] facts9.2.2.1
private def ticket56 : Ticket true := giveRows box56 [] facts9.2.2.2
private def ticket57 : Ticket true := giveRows box57 [] facts10.1.1
private def ticket58 : Ticket true := giveRows box58 [] facts10.1.2
private def ticket59 : Ticket true := giveRows box59 [ticket55] facts10.2.1
private def ticket60 : Ticket true := giveRows box60 [ticket58,ticket57,ticket56] facts10.2.2.1
private def ticket61 : Ticket true := giveRows box61 [] facts10.2.2.2
private def ticket62 : Ticket true := giveRows box62 [ticket61] facts11.1.1
private def ticket63 : Ticket true := giveRows box63 [ticket62] facts11.1.2.1
private def ticket64 : Ticket true := giveRows box64 [] facts11.1.2.2
private def ticket65 : Ticket true := giveRows box65 [ticket53,ticket54] facts11.2.1
private def ticket66 : Ticket true := giveRows box66 [ticket48,ticket44,ticket46,ticket45,ticket47] facts11.2.2.1
private def ticket67 : Ticket true := giveRows box67 [ticket59,ticket60] facts11.2.2.2
private def ticket68 : Ticket true := giveRows box68 [ticket66,ticket65,ticket67,ticket64,ticket63] facts12.1.1
private def ticket69 : Ticket true := giveRows box69 [] facts12.1.2.1
private def ticket70 : Ticket true := giveRows box70 [] facts12.1.2.2
private def ticket71 : Ticket true := giveRows box71 [ticket70] facts12.2.1
private def ticket72 : Ticket true := giveRows box72 [] facts12.2.2.1
private def ticket73 : Ticket true := giveRows box73 [] facts12.2.2.2
private def ticket74 : Ticket true := giveRows box74 [ticket72,ticket73] facts13.1.1
private def ticket75 : Ticket true := giveRows box75 [] facts13.1.2.1
private def ticket76 : Ticket true := giveRows box76 [ticket74] facts13.1.2.2
private def ticket77 : Ticket true := giveRows box77 [ticket75] facts13.2.1
private def ticket78 : Ticket true := giveRows box78 [ticket76,ticket77] facts13.2.2.1
private def ticket79 : Ticket true := giveRows box79 [ticket71] facts13.2.2.2
private def ticket80 : Ticket true := giveRows box80 [] facts14.1.1
private def ticket81 : Ticket true := giveRows box81 [] facts14.1.2
private def ticket82 : Ticket true := giveRows box82 [] facts14.2.1
private def ticket83 : Ticket true := giveRows box83 [] facts14.2.2.1
private def ticket84 : Ticket true := giveRows box84 [ticket83] facts14.2.2.2
private def ticket85 : Ticket true := giveRows box85 [] facts15.1.1
private def ticket86 : Ticket true := giveRows box86 [ticket84] facts15.1.2.1
private def ticket87 : Ticket true := giveRows box87 [] facts15.1.2.2
private def ticket88 : Ticket true := giveRows box88 [] facts15.2.1
private def ticket89 : Ticket true := giveRows box89 [ticket86,ticket85] facts15.2.2.1
private def ticket90 : Ticket true := giveRows box90 [ticket79,ticket78] facts15.2.2.2
private def ticket91 : Ticket true := giveRows box91 [ticket80,ticket81,ticket82] facts16.1.1
private def ticket92 : Ticket true := giveRows box92 [ticket88,ticket87,ticket89] facts16.1.2.1
private def ticket93 : Ticket true := giveRows box93 [ticket69] facts16.1.2.2
private def ticket94 : Ticket true := giveRows box94 [] facts16.2.1
private def ticket95 : Ticket true := giveRows box95 [] facts16.2.2.1
private def ticket96 : Ticket true := giveRows box96 [] facts16.2.2.2
private def ticket97 : Ticket true := giveRows box97 [] facts17.1.1
private def ticket98 : Ticket true := giveRows box98 [] facts17.1.2.1
private def ticket99 : Ticket true := giveRows box99 [ticket98] facts17.1.2.2
private def ticket100 : Ticket true := giveRows box100 [ticket99] facts17.2.1
private def ticket101 : Ticket true := giveRows box101 [] facts17.2.2.1
private def ticket102 : Ticket true := giveRows box102 [] facts17.2.2.2
private def ticket103 : Ticket true := giveRows box103 [ticket102,ticket101] facts18.1.1
private def ticket104 : Ticket true := giveRows box104 [ticket97,ticket96,ticket100] facts18.1.2
private def ticket105 : Ticket true := giveRows box105 [] facts18.2.1
private def ticket106 : Ticket true := giveRows box106 [ticket93,ticket90,ticket94,ticket91,ticket92,ticket95] facts18.2.2.1
private def ticket107 : Ticket true := giveRows box107 [] facts18.2.2.2
private def ticket108 : Ticket true := giveRows box108 [ticket105] facts19.1.1
private def ticket109 : Ticket true := giveRows box109 [] facts19.1.2.1
private def ticket110 : Ticket true := giveRows box110 [ticket106,ticket104,ticket103,ticket108,ticket107] facts19.1.2.2
private def ticket111 : Ticket true := giveRows box111 [] facts19.2.1
private def ticket112 : Ticket true := giveRows box112 [] facts19.2.2.1
private def ticket113 : Ticket true := giveRows box113 [] facts19.2.2.2
private def ticket114 : Ticket true := giveRows box114 [ticket113] facts20.1.1
private def ticket115 : Ticket true := giveRows box115 [ticket111,ticket110,ticket109] facts20.1.2.1
private def ticket116 : Ticket true := giveRows box116 [ticket112,ticket114] facts20.1.2.2
private def ticket117 : Ticket true := giveRows box117 [] facts20.2.1
private def ticket118 : Ticket true := giveRows box118 [ticket117] facts20.2.2.1
private def ticket119 : Ticket true := giveRows box119 [] facts20.2.2.2
private def ticket120 : Ticket true := giveRows box120 [] facts21.1.1
private def ticket121 : Ticket true := giveRows box121 [ticket120] facts21.1.2
private def ticket122 : Ticket true := giveRows box122 [ticket121] facts21.2.1
private def ticket123 : Ticket true := giveRows box123 [] facts21.2.2.1
private def ticket124 : Ticket true := giveRows box124 [] facts21.2.2.2
private def ticket125 : Ticket true := giveRows box125 [] facts22.1.1
private def ticket126 : Ticket true := giveRows box126 [] facts22.1.2.1
private def ticket127 : Ticket true := giveRows box127 [] facts22.1.2.2
private def ticket128 : Ticket true := giveRows box128 [] facts22.2.1
private def ticket129 : Ticket true := giveRows box129 [] facts22.2.2.1
private def ticket130 : Ticket true := giveRows box130 [ticket128] facts22.2.2.2
private def ticket131 : Ticket true := giveRows box131 [ticket127] facts23.1.1
private def ticket132 : Ticket true := giveRows box132 [ticket130,ticket129] facts23.1.2.1
private def ticket133 : Ticket true := giveRows box133 [] facts23.1.2.2
private def ticket134 : Ticket true := giveRows box134 [ticket131,ticket132] facts23.2.1
private def ticket135 : Ticket true := giveRows box135 [ticket133] facts23.2.2.1
private def ticket136 : Ticket true := giveRows box136 [ticket126,ticket134,ticket135] facts23.2.2.2
private def ticket137 : Ticket true := giveRows box137 [ticket125,ticket124,ticket123] facts24.1.1
private def ticket138 : Ticket true := giveRows box138 [] facts24.1.2.1
private def ticket139 : Ticket true := giveRows box139 [] facts24.1.2.2
private def ticket140 : Ticket true := giveRows box140 [] facts24.2.1
private def ticket141 : Ticket true := giveRows box141 [] facts24.2.2.1
private def ticket142 : Ticket true := giveRows box142 [] facts24.2.2.2
private def ticket143 : Ticket true := giveRows box143 [] facts25.1.1
private def ticket144 : Ticket true := giveRows box144 [ticket142,ticket141] facts25.1.2
private def ticket145 : Ticket true := giveRows box145 [ticket144,ticket143] facts25.2.1
private def ticket146 : Ticket true := giveRows box146 [ticket140] facts25.2.2.1
private def ticket147 : Ticket true := giveRows box147 [ticket139] facts25.2.2.2
private def ticket148 : Ticket true := giveRows box148 [ticket138] facts26.1.1
private def ticket149 : Ticket true := giveRows box149 [] facts26.1.2.1
private def ticket150 : Ticket true := giveRows box150 [ticket149] facts26.1.2.2
private def ticket151 : Ticket true := giveRows box151 [ticket122,ticket137,ticket136] facts26.2.1
private def ticket152 : Ticket true := giveRows box152 [ticket148,ticket147,ticket146,ticket145] facts26.2.2.1
private def ticket153 : Ticket true := giveRows box153 [ticket150] facts26.2.2.2
private def ticket154 : Ticket true := giveRows box154 [ticket118,ticket119] facts27.1.1
private def ticket155 : Ticket true := giveRows box155 [] facts27.1.2.1
private def ticket156 : Ticket true := giveRows box156 [] facts27.1.2.2
private def ticket157 : Ticket true := giveRows box157 [ticket155] facts27.2.1
private def ticket158 : Ticket true := giveRows box158 [ticket157,ticket156] facts27.2.2.1
private def ticket159 : Ticket true := giveRows box159 [] facts27.2.2.2
private def ticket160 : Ticket true := giveRows box160 [ticket154,ticket151,ticket152,ticket153,ticket158] facts28.1.1
private def ticket161 : Ticket true := giveRows box161 [ticket115,ticket116] facts28.1.2.1
private def ticket162 : Ticket true := giveRows box162 [ticket160,ticket159] facts28.1.2.2
private def ticket163 : Ticket true := giveRows box163 [] facts28.2.1
private def ticket164 : Ticket true := giveRows box164 [] facts28.2.2.1
private def ticket165 : Ticket true := giveRows box165 [ticket164] facts28.2.2.2
private def ticket166 : Ticket true := giveRows box166 [] facts29.1.1
private def ticket167 : Ticket true := giveRows box167 [] facts29.1.2
private def ticket168 : Ticket true := giveRows box168 [ticket165,ticket166,ticket167] facts29.2.1
private def ticket169 : Ticket true := giveRows box169 [ticket163] facts29.2.2.1
private def ticket170 : Ticket true := giveRows box170 [] facts29.2.2.2
private def ticket171 : Ticket true := giveRows box171 [ticket30,ticket7,ticket8,ticket6,ticket9,ticket16,ticket31] facts30.1.1
private def ticket172 : Ticket true := giveRows box172 [ticket170] facts30.1.2.1
private def ticket173 : Ticket true := giveRows box173 [ticket1,ticket2] facts30.1.2.2
private def ticket174 : Ticket true := giveRows box174 [ticket171,ticket68,ticket161,ticket162,ticket169,ticket168,ticket172] facts30.2.1
private def ticket175 : Ticket true := giveRows box175 [] facts30.2.2.1
private def ticket176 : Ticket true := giveRows box176 [] facts30.2.2.2
private def ticket177 : Ticket true := giveRows box177 [] facts31.1.1
private def ticket178 : Ticket true := giveRows box178 [] facts31.1.2.1
private def ticket179 : Ticket true := giveRows box179 [ticket178] facts31.1.2.2
private def ticket180 : Ticket true := giveRows box180 [ticket179] facts31.2.1
private def ticket181 : Ticket true := giveRows box181 [] facts31.2.2.1
private def ticket182 : Ticket true := giveRows box182 [] facts31.2.2.2
private def ticket183 : Ticket true := giveRows box183 [] facts32.1.1
private def ticket184 : Ticket true := giveRows box184 [] facts32.1.2
private def ticket185 : Ticket true := giveRows box185 [ticket177,ticket180] facts32.2.1
private def ticket186 : Ticket true := giveRows box186 [] facts32.2.2.1
private def ticket187 : Ticket true := giveRows box187 [ticket182,ticket181,ticket183,ticket184] facts32.2.2.2
private def ticket188 : Ticket true := giveRows box188 [ticket186,ticket185,ticket187] facts33.1.1
private def ticket189 : Ticket true := giveRows box189 [ticket188] facts33.1.2.1
private def ticket190 : Ticket true := giveRows box190 [] facts33.1.2.2
private def ticket191 : Ticket true := giveRows box191 [ticket189] facts33.2.1
private def ticket192 : Ticket true := giveRows box192 [] facts33.2.2.1
private def ticket193 : Ticket true := giveRows box193 [] facts33.2.2.2
private def ticket194 : Ticket true := giveRows box194 [] facts34.1.1
private def ticket195 : Ticket true := giveRows box195 [] facts34.1.2.1
private def ticket196 : Ticket true := giveRows box196 [ticket192,ticket195,ticket193,ticket194] facts34.1.2.2
private def ticket197 : Ticket true := giveRows box197 [] facts34.2.1
private def ticket198 : Ticket true := giveRows box198 [] facts34.2.2.1
private def ticket199 : Ticket true := giveRows box199 [] facts34.2.2.2
private def ticket200 : Ticket true := giveRows box200 [] facts35.1.1
private def ticket201 : Ticket true := giveRows box201 [ticket199,ticket200] facts35.1.2.1
private def ticket202 : Ticket true := giveRows box202 [] facts35.1.2.2
private def ticket203 : Ticket true := giveRows box203 [] facts35.2.1
private def ticket204 : Ticket true := giveRows box204 [ticket202,ticket203] facts35.2.2.1
private def ticket205 : Ticket true := giveRows box205 [] facts35.2.2.2
private def ticket206 : Ticket true := giveRows box206 [] facts36.1.1
private def ticket207 : Ticket true := giveRows box207 [] facts36.1.2
private def ticket208 : Ticket true := giveRows box208 [ticket207] facts36.2.1
private def ticket209 : Ticket true := giveRows box209 [ticket206] facts36.2.2.1
private def ticket210 : Ticket true := giveRows box210 [ticket205] facts36.2.2.2
private def ticket211 : Ticket true := giveRows box211 [] facts37.1.1
private def ticket212 : Ticket true := giveRows box212 [] facts37.1.2.1
private def ticket213 : Ticket true := giveRows box213 [ticket211] facts37.1.2.2
private def ticket214 : Ticket true := giveRows box214 [ticket210,ticket209,ticket208] facts37.2.1
private def ticket215 : Ticket true := giveRows box215 [ticket213,ticket212] facts37.2.2.1
private def ticket216 : Ticket true := giveRows box216 [] facts37.2.2.2
private def ticket217 : Ticket true := giveRows box217 [] facts38.1.1
private def ticket218 : Ticket true := giveRows box218 [ticket217] facts38.1.2.1
private def ticket219 : Ticket true := giveRows box219 [] facts38.1.2.2
private def ticket220 : Ticket true := giveRows box220 [] facts38.2.1
private def ticket221 : Ticket true := giveRows box221 [] facts38.2.2.1
private def ticket222 : Ticket true := giveRows box222 [ticket219,ticket220,ticket221] facts38.2.2.2
private def ticket223 : Ticket true := giveRows box223 [ticket214,ticket215,ticket216] facts39.1.1
private def ticket224 : Ticket true := giveRows box224 [ticket223,ticket218,ticket222] facts39.1.2.1
private def ticket225 : Ticket true := giveRows box225 [] facts39.1.2.2
private def ticket226 : Ticket true := giveRows box226 [ticket190,ticket191,ticket196,ticket197] facts39.2.1
private def ticket227 : Ticket true := giveRows box227 [ticket173,ticket174,ticket175,ticket176] facts39.2.2.1
private def ticket228 : Ticket true := giveRows box228 [ticket227,ticket226,ticket198,ticket201,ticket204,ticket224,ticket225] facts39.2.2.2

theorem checked0 : Closed true (81,(⟨[37, 71, 127, 751, 1951, 6121],[1],2306947746721879839,62,6122⟩ : Node)) := ticket228.property
end PP77After6121

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1.H4 := 
  PP77After6121.uniform PP77After6121.checked0
