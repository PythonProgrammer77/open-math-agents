import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1_H4_R1_H2_R1

/-! Exclude all realizations of the normalized minimum-751 branch of Erdős 1052. The balance leaves the four open primes 23, 31, 37, 751 and three units of ternary valuation. The verified tree excludes every continuation at exponent at least 262, giving the uniform bound zero. The existing forest and row arguments retain their credits below. -/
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
private def block64 : Memo := (.branch 131071 16 16 (.branch 94207 23 3 (.branch 36857 8 6 .nil .nil) (.branch 113647 23 23 .nil .nil)) (.branch 141311 23 23 (.branch 141307 23 18 .nil .nil) (.branch 144383 2 2 .nil .nil)))
private def block65 : Memo := (.branch 253951 1 1 (.branch 196583 8 8 (.branch 190271 23 23 .nil .nil) (.branch 207551 23 23 .nil .nil)) (.branch 288383 2 2 (.branch 262111 1 1 .nil .nil) (.branch 288751 23 12 .nil .nil)))
private def block32 : Memo := (.branch 190207 16 3 block64 block65)
private def block66 : Memo := (.branch 524287 1 1 (.branch 445183 23 12 (.branch 393143 23 23 .nil .nil) (.branch 524221 23 9 .nil .nil)) (.branch 565183 23 23 (.branch 553471 23 23 .nil .nil) (.branch 565241 23 23 .nil .nil)))
private def block33 : Memo := (.branch 565247 23 23 block66 (.branch 745231 16 6 (.branch 577531 1 1 (.branch 576703 23 3 .nil .nil) (.branch 589711 1 1 .nil .nil)) (.branch 770047 23 3 (.branch 761087 2 2 .nil .nil) .nil)))
private def block16 : Memo := (.branch 288767 23 23 block32 block33)
private def block68 : Memo := (.branch 909151 23 23 (.branch 830111 23 12 (.branch 786431 23 6 .nil .nil) (.branch 908287 23 3 .nil .nil)) (.branch 1015423 4 4 (.branch 909247 23 3 .nil .nil) (.branch 1048447 1 1 .nil .nil)))
private def block34 : Memo := (.branch 1048573 23 3 block68 (.branch 1155071 2 2 (.branch 1153531 23 6 (.branch 1153343 23 12 .nil .nil) (.branch 1155061 23 6 .nil .nil)) (.branch 1179383 23 23 (.branch 1173343 4 4 .nil .nil) .nil)))
private def block70 : Memo := (.branch 1521983 2 2 (.branch 1363847 23 23 (.branch 1363727 23 6 .nil .nil) (.branch 1491403 4 3 .nil .nil)) (.branch 1572607 23 3 (.branch 1572511 16 9 .nil .nil) (.branch 1660367 23 3 .nil .nil)))
private def block35 : Memo := (.branch 1816063 23 23 block70 (.branch 2096893 23 3 (.branch 2029567 16 3 (.branch 1816543 23 3 .nil .nil) (.branch 2031103 4 4 .nil .nil)) (.branch 2260967 23 12 (.branch 2259967 23 3 .nil .nil) .nil)))
private def block17 : Memo := (.branch 1362407 23 23 block34 block35)
private def block8 : Memo := (.branch 786271 23 9 block16 block17)
private def block72 : Memo := (.branch 2727407 2 2 (.branch 2610583 4 4 (.branch 2358911 23 6 .nil .nil) (.branch 2613901 23 23 .nil .nil)) (.branch 2979967 23 23 (.branch 2727727 23 12 .nil .nil) (.branch 3042943 23 23 .nil .nil)))
private def block36 : Memo := (.branch 3043063 23 3 block72 (.branch 3047423 23 23 (.branch 3047167 16 16 (.branch 3044347 16 3 .nil .nil) (.branch 3047411 23 9 .nil .nil)) (.branch 3145327 23 23 (.branch 3079627 23 23 .nil .nil) .nil)))
private def block74 : Memo := (.branch 3518551 1 1 (.branch 3391103 23 3 (.branch 3389951 23 23 .nil .nil) (.branch 3460207 23 23 .nil .nil)) (.branch 3633151 23 9 (.branch 3518623 23 23 .nil .nil) (.branch 3636991 23 23 .nil .nil)))
private def block37 : Memo := (.branch 3915887 2 2 block74 (.branch 4427263 23 9 (.branch 4194271 4 4 (.branch 4000883 2 2 .nil .nil) (.branch 4424767 23 23 .nil .nil)) (.branch 4521343 23 23 (.branch 4469951 23 23 .nil .nil) .nil)))
private def block18 : Memo := (.branch 3145721 23 6 block36 block37)
private def block76 : Memo := (.branch 4696261 1 1 (.branch 4620281 23 23 (.branch 4619441 23 23 .nil .nil) (.branch 4620283 23 3 .nil .nil)) (.branch 5228543 23 3 (.branch 4717631 23 23 .nil .nil) (.branch 5449721 23 12 .nil .nil)))
private def block38 : Memo := (.branch 5449727 23 23 block76 (.branch 6087931 23 23 (.branch 5840767 23 6 (.branch 5835007 23 18 .nil .nil) (.branch 6086623 23 23 .nil .nil)) (.branch 6290047 1 1 (.branch 6152191 4 4 .nil .nil) .nil)))
private def block78 : Memo := (.branch 6930023 23 23 (.branch 6640511 2 2 (.branch 6291437 23 23 .nil .nil) (.branch 6920383 23 3 .nil .nil)) (.branch 6971317 23 3 (.branch 6930047 23 3 .nil .nil) (.branch 7036807 23 12 .nil .nil)))
private def block39 : Memo := (.branch 7040063 23 23 block78 (.branch 8126401 1 1 (.branch 7839263 8 8 (.branch 7273087 23 23 .nil .nil) (.branch 8123383 23 23 .nil .nil)) (.branch 9037663 23 23 (.branch 8126431 1 1 .nil .nil) .nil)))
private def block19 : Memo := (.branch 6290681 23 23 block38 block39)
private def block9 : Memo := (.branch 4564607 8 8 block18 block19)
private def block4 : Memo := (.branch 2282303 23 3 block8 block9)
private def block80 : Memo := (.branch 9228287 23 18 (.branch 9043967 23 6 (.branch 9043871 23 23 .nil .nil) (.branch 9128831 23 23 .nil .nil)) (.branch 9386743 4 4 (.branch 9239071 23 23 .nil .nil) (.branch 9435263 23 23 .nil .nil)))
private def block40 : Memo := (.branch 9435641 23 9 block80 (.branch 10682911 23 6 (.branch 10238047 23 6 (.branch 9437171 23 6 .nil .nil) (.branch 10456351 4 4 .nil .nil)) (.branch 10684031 2 2 (.branch 10683391 4 4 .nil .nil) .nil)))
private def block82 : Memo := (.branch 10909823 23 23 (.branch 10899257 23 23 (.branch 10897681 23 12 .nil .nil) (.branch 10899443 23 23 .nil .nil)) (.branch 12058531 23 12 (.branch 12050431 1 1 .nil .nil) (.branch 12177343 23 23 .nil .nil)))
private def block41 : Memo := (.branch 12177401 23 23 block82 (.branch 12580093 23 9 (.branch 12189623 2 2 (.branch 12189503 23 3 .nil .nil) (.branch 12189647 8 8 .nil .nil)) (.branch 13265663 23 23 (.branch 12581357 23 23 .nil .nil) .nil)))
private def block20 : Memo := (.branch 10684391 23 23 block40 block41)
private def block84 : Memo := (.branch 13565471 23 9 (.branch 13283327 8 8 (.branch 13282943 8 8 .nil .nil) (.branch 13551457 23 12 .nil .nil)) (.branch 13942783 23 3 (.branch 13860047 23 18 .nil .nil) (.branch 14080127 23 23 .nil .nil)))
private def block42 : Memo := (.branch 15678527 23 3 block84 (.branch 16249951 23 23 (.branch 16248703 23 23 (.branch 16003387 23 12 .nil .nil) (.branch 16248823 23 23 .nil .nil)) (.branch 16252861 23 12 (.branch 16252801 23 23 .nil .nil) .nil)))
private def block86 : Memo := (.branch 18087743 23 23 (.branch 17710591 4 4 (.branch 17138353 23 9 .nil .nil) (.branch 18075391 23 23 .nil .nil)) (.branch 18785047 23 23 (.branch 18480127 23 23 .nil .nil) (.branch 18792373 4 3 .nil .nil)))
private def block43 : Memo := (.branch 18874343 23 3 block86 (.branch 21798911 23 9 (.branch 20884663 4 4 (.branch 19396213 23 3 .nil .nil) (.branch 21344767 23 3 .nil .nil)) (.branch 21821567 23 3 (.branch 21819647 23 23 .nil .nil) .nil)))
private def block21 : Memo := (.branch 16777183 23 3 block42 block43)
private def block10 : Memo := (.branch 13281823 23 18 block20 block21)
private def block88 : Memo := (.branch 24100861 23 9 (.branch 23847391 1 1 (.branch 23363551 16 6 .nil .nil) (.branch 24097921 23 23 .nil .nil)) (.branch 24373247 2 2 (.branch 24351727 16 16 .nil .nil) (.branch 24379247 23 23 .nil .nil)))
private def block44 : Memo := (.branch 24379391 23 6 block88 (.branch 26565887 23 23 (.branch 26531327 23 23 (.branch 25161727 23 23 .nil .nil) (.branch 26563583 23 23 .nil .nil)) (.branch 28156703 23 3 (.branch 27720191 23 23 .nil .nil) .nil)))
private def block90 : Memo := (.branch 29094283 23 23 (.branch 29064703 23 23 (.branch 29061667 23 23 .nil .nil) (.branch 29092351 16 6 .nil .nil)) (.branch 31366847 23 23 (.branch 29094431 23 12 .nil .nil) (.branch 32505727 23 23 .nil .nil)))
private def block45 : Memo := (.branch 32505793 23 18 block90 (.branch 35422207 1 1 (.branch 33554167 16 3 (.branch 33548287 23 23 .nil .nil) (.branch 35416063 23 18 .nil .nil)) (.branch 36169247 23 23 (.branch 36138691 23 9 .nil .nil) .nil)))
private def block22 : Memo := (.branch 28156927 23 23 block44 block45)
private def block92 : Memo := (.branch 41826871 1 1 (.branch 37741007 2 2 (.branch 36962047 23 12 .nil .nil) (.branch 37741471 23 9 .nil .nil)) (.branch 43638527 23 23 (.branch 42676021 1 1 .nil .nil) (.branch 43639247 23 23 .nil .nil)))
private def block46 : Memo := (.branch 48228331 23 6 block92 (.branch 48746111 2 2 (.branch 48689023 23 23 (.branch 48687103 4 4 .nil .nil) (.branch 48709567 23 3 .nil .nil)) (.branch 49209343 23 23 (.branch 48758783 23 3 .nil .nil) .nil)))
private def block94 : Memo := (.branch 55363487 23 3 (.branch 53084671 23 9 (.branch 50320351 16 12 .nil .nil) (.branch 53127167 23 12 .nil .nil)) (.branch 56313793 23 12 (.branch 56296831 16 16 .nil .nil) (.branch 56983477 23 23 .nil .nil)))
private def block47 : Memo := (.branch 64946143 23 18 block94 (.branch 72336931 23 23 (.branch 67108351 4 4 (.branch 65011447 16 6 .nil .nil) (.branch 70844413 4 4 .nil .nil)) (.branch 72349183 23 23 (.branch 72343423 23 3 .nil .nil) .nil)))
private def block23 : Memo := (.branch 49217527 1 1 block46 block47)
private def block11 : Memo := (.branch 36175871 23 9 block22 block23)
private def block5 : Memo := (.branch 21821927 8 8 block10 block11)
private def block2 : Memo := (.branch 9042127 23 18 block4 block5)
private def block96 : Memo := (.branch 83641891 23 12 (.branch 77585077 23 23 (.branch 75480511 16 16 .nil .nil) (.branch 81899647 23 6 .nil .nil)) (.branch 85361663 23 23 (.branch 83647231 23 23 .nil .nil) (.branch 87171023 8 8 .nil .nil)))
private def block48 : Memo := (.branch 87194111 23 6 block96 (.branch 97517183 23 9 (.branch 97385983 23 23 (.branch 93355543 23 23 .nil .nil) (.branch 97419103 23 23 .nil .nil)) (.branch 98554111 1 1 (.branch 98435053 23 12 .nil .nil) .nil)))
private def block98 : Memo := (.branch 106170367 23 23 (.branch 100663097 23 23 (.branch 100650623 8 8 .nil .nil) (.branch 106125311 2 2 .nil .nil)) (.branch 108527477 23 3 (.branch 106254311 23 23 .nil .nil) (.branch 113967103 23 3 .nil .nil)))
private def block49 : Memo := (.branch 116372917 23 23 block98 (.branch 141684727 23 3 (.branch 116391713 23 3 (.branch 116391047 23 23 .nil .nil) (.branch 129860113 23 9 .nil .nil)) (.branch 144572821 1 1 (.branch 141688831 4 4 .nil .nil) .nil)))
private def block24 : Memo := (.branch 100646911 23 9 block48 block49)
private def block100 : Memo := (.branch 147848191 23 9 (.branch 147847807 23 3 (.branch 144703073 23 18 .nil .nil) (.branch 147848087 8 8 .nil .nil)) (.branch 150961127 23 6 (.branch 150187903 4 4 .nil .nil) (.branch 150964031 23 23 .nil .nil)))
private def block50 : Memo := (.branch 150964223 23 3 block100 (.branch 174342143 23 23 (.branch 167307487 16 3 (.branch 155170303 23 23 .nil .nil) (.branch 167311631 23 23 .nil .nil)) (.branch 174554111 23 9 (.branch 174352267 1 1 .nil .nil) .nil)))
private def block102 : Memo := (.branch 196870111 23 6 (.branch 195033647 2 2 (.branch 195032063 23 23 .nil .nil) (.branch 195033983 23 3 .nil .nil)) (.branch 201281407 16 16 (.branch 197096191 23 23 .nil .nil) (.branch 201325001 2 2 .nil .nil)))
private def block51 : Memo := (.branch 201326143 23 23 block102 (.branch 232783871 23 23 (.branch 212533247 23 23 (.branch 212508671 2 2 .nil .nil) (.branch 232479151 23 6 .nil .nil)) (.branch 260045791 16 16 (.branch 259979263 23 18 .nil .nil) .nil)))
private def block25 : Memo := (.branch 186908671 23 23 block50 block51)
private def block12 : Memo := (.branch 144702463 23 23 block24 block25)
private def block104 : Memo := (.branch 301922111 23 12 (.branch 289404767 23 23 (.branch 283185151 16 6 .nil .nil) (.branch 295644287 23 3 .nil .nil)) (.branch 301989503 23 23 (.branch 301928447 8 8 .nil .nil) (.branch 310339423 23 23 .nil .nil)))
private def block52 : Memo := (.branch 310377607 23 23 block104 (.branch 402650111 23 23 (.branch 390068663 23 23 (.branch 334579711 23 6 .nil .nil) (.branch 402603647 23 3 .nil .nil)) (.branch 425017343 23 23 (.branch 402651967 23 3 .nil .nil) .nil)))
private def block106 : Memo := (.branch 465567743 23 23 (.branch 465534463 23 12 (.branch 465042943 23 12 .nil .nil) (.branch 465564191 2 2 .nil .nil)) (.branch 536866807 23 23 (.branch 519962623 4 4 .nil .nil) (.branch 578807743 23 23 .nil .nil)))
private def block53 : Memo := (.branch 578809397 23 23 block106 (.branch 603844223 2 2 (.branch 590610431 2 2 (.branch 578813951 23 23 .nil .nil) (.branch 591264511 4 4 .nil .nil)) (.branch 669135871 16 16 (.branch 620677663 4 3 .nil .nil) .nil)))
private def block26 : Memo := (.branch 455262133 23 23 block52 block53)
private def block108 : Memo := (.branch 805300003 23 23 (.branch 779353727 23 23 (.branch 698302463 2 2 .nil .nil) (.branch 805203967 23 23 .nil .nil)) (.branch 805300211 23 23 (.branch 805300007 23 3 .nil .nil) (.branch 805304831 23 23 .nil .nil)))
private def block54 : Memo := (.branch 900767743 23 23 block108 (.branch 1073733343 23 23 (.branch 931021823 2 2 (.branch 930955231 4 4 .nil .nil) (.branch 931135487 23 3 .nil .nil)) (.branch 1133509183 4 4 (.branch 1133477887 23 23 .nil .nil) .nil)))
private def block110 : Memo := (.branch 1560279103 23 23 (.branch 1395130367 23 6 (.branch 1394736383 23 9 .nil .nil) (.branch 1543221247 1 1 .nil .nil)) (.branch 1574961151 23 12 (.branch 1560281087 2 2 .nil .nil) (.branch 1576865791 16 16 .nil .nil)))
private def block55 : Memo := (.branch 1577046271 1 1 block110 (.branch 1610416127 2 2 (.branch 1610283007 23 23 (.branch 1610251231 16 16 .nil .nil) (.branch 1610407423 23 23 .nil .nil)) (.branch 1862268607 16 16 (.branch 1610600063 23 23 .nil .nil) .nil)))
private def block27 : Memo := (.branch 1182728191 23 12 block54 block55)
private def block13 : Memo := (.branch 698302271 23 6 block26 block27)
private def block6 : Memo := (.branch 260046847 23 23 block12 block13)
private def block112 : Memo := (.branch 2147483647 23 23 (.branch 2147205121 23 23 (.branch 2080366303 23 9 .nil .nil) (.branch 2147477503 23 18 .nil .nil)) (.branch 2315231231 2 2 (.branch 2314993663 4 4 .nil .nil) (.branch 2315251711 4 4 .nil .nil)))
private def block56 : Memo := (.branch 2362179583 23 23 block112 (.branch 2987522623 23 23 (.branch 2402705407 23 23 (.branch 2362441727 23 3 .nil .nil) (.branch 2415916031 23 12 .nil .nil)) (.branch 3086983363 23 23 (.branch 3086442493 23 12 .nil .nil) .nil)))
private def block114 : Memo := (.branch 3153731551 4 4 (.branch 3153539071 4 4 (.branch 3115974583 23 9 .nil .nil) (.branch 3153719551 23 23 .nil .nil)) (.branch 3154110403 23 3 (.branch 3154092541 4 4 .nil .nil) (.branch 3220676611 1 1 .nil .nil)))
private def block57 : Memo := (.branch 3220827647 8 8 block114 (.branch 4159668223 23 23 (.branch 3221219327 2 2 (.branch 3221200127 23 23 .nil .nil) (.branch 3720347647 23 23 .nil .nil)) (.branch 4160716831 23 23 (.branch 4159700983 23 23 .nil .nil) .nil)))
private def block28 : Memo := (.branch 3086984191 23 23 block56 block57)
private def block116 : Memo := (.branch 4731168703 23 23 (.branch 4528012483 23 23 (.branch 4294148101 16 16 .nil .nil) (.branch 4531945471 4 4 .nil .nil)) (.branch 5578948607 23 23 (.branch 4966041727 23 23 .nil .nil) (.branch 6441005023 23 23 .nil .nil)))
private def block58 : Memo := (.branch 6441271103 23 9 block116 (.branch 7440687103 23 23 (.branch 6442431487 1 1 (.branch 6441664507 16 3 .nil .nil) (.branch 6442432511 2 2 .nil .nil)) (.branch 7448428543 23 9 (.branch 7447641847 1 1 .nil .nil) .nil)))
private def block118 : Memo := (.branch 8588877823 23 23 (.branch 8319974911 16 16 (.branch 8312046097 23 23 .nil .nil) (.branch 8321465311 1 1 .nil .nil)) (.branch 9259710463 4 4 (.branch 9068084863 23 9 .nil .nil) (.branch 9260908543 23 23 .nil .nil)))
private def block59 : Memo := (.branch 9260924927 8 8 block118 (.branch 12614156287 16 6 (.branch 9663663103 23 23 (.branch 9261022207 23 23 .nil .nil) (.branch 12599687167 23 23 .nil .nil)) (.branch 12882804607 16 12 (.branch 12882796543 23 3 .nil .nil) .nil)))
private def block29 : Memo := (.branch 7449083903 23 12 block58 block59)
private def block14 : Memo := (.branch 4160741383 23 3 block28 block29)
private def block120 : Memo := (.branch 16624123903 23 23 (.branch 14897119231 23 23 (.branch 14881390591 23 23 .nil .nil) (.branch 14898167743 4 4 .nil .nil)) (.branch 18521391103 23 23 (.branch 18134073343 23 12 .nil .nil) (.branch 19864184671 23 23 .nil .nil)))
private def block60 : Memo := (.branch 25229852671 1 1 block120 (.branch 25769752831 16 9 (.branch 25764036607 1 1 (.branch 25764019711 23 23 .nil .nil) (.branch 25769730047 2 2 .nil .nil)) (.branch 29796335551 23 23 (.branch 29790568447 1 1 .nil .nil) .nil)))
private def block122 : Memo := (.branch 37044092927 23 23 (.branch 33285865471 23 23 (.branch 33285860863 4 4 .nil .nil) (.branch 37043830783 23 23 .nil .nil)) (.branch 50456625151 23 23 (.branch 38654656511 23 6 .nil .nil) (.branch 50465480671 4 4 .nil .nil)))
private def block61 : Memo := (.branch 51528039391 4 4 block122 (.branch 59582185471 23 9 (.branch 51539509183 23 23 (.branch 51539200463 23 18 .nil .nil) (.branch 51539607551 23 23 .nil .nil)) (.branch 59592671231 23 6 (.branch 59592595423 23 9 .nil .nil) .nil)))
private def block30 : Memo := (.branch 33277345663 23 3 block60 block61)
private def block124 : Memo := (.branch 100931600383 4 4 (.branch 79456738687 23 3 (.branch 72532097023 23 23 .nil .nil) (.branch 100797496831 23 23 .nil .nil)) (.branch 103058112511 4 4 (.branch 103056078847 23 23 .nil .nil) (.branch 103078428671 23 23 .nil .nil)))
private def block62 : Memo := (.branch 119017570303 23 3 block124 (.branch 201595027327 23 23 (.branch 137437872127 23 3 (.branch 137422045183 4 4 .nil .nil) (.branch 148176109567 23 23 .nil .nil)) (.branch 206156857343 8 8 (.branch 206116487167 23 23 .nil .nil) .nil)))
private def block126 : Memo := (.branch 274842779647 23 6 (.branch 265985982463 4 4 (.branch 206158430111 23 23 .nil .nil) (.branch 266287972351 23 23 .nil .nil)) (.branch 412224585727 23 23 (.branch 296318664703 23 23 .nil .nil) (.branch 412249747423 23 23 .nil .nil)))
private def block63 : Memo := (.branch 635655159511 23 6 block126 (.branch 3298534881791 23 23 (.branch 1099503239167 23 23 (.branch 824633720831 23 23 .nil .nil) (.branch 2199006445567 23 12 .nil .nil)) (.branch 26388279066623 23 3 (.branch 8796067856383 23 23 .nil .nil) .nil)))
private def block31 : Memo := (.branch 206157807103 23 23 block62 block63)
private def block15 : Memo := (.branch 68718952447 23 23 block30 block31)
private def block7 : Memo := (.branch 12883310591 23 23 block14 block15)
private def block3 : Memo := (.branch 2079833983 23 9 block6 block7)
private def block1 : Memo := (.branch 73924511 23 23 block2 block3)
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
private theorem valid33 : valid block33=true := by
  apply valid_branch (by decide +kernel) valid66 (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid16 : valid block16=true := by
  apply valid_branch (by decide +kernel) valid32 valid33
set_option maxRecDepth 6000 in
private theorem valid68 : valid block68=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid34 : valid block34=true := by
  apply valid_branch (by decide +kernel) valid68 (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid70 : valid block70=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid35 : valid block35=true := by
  apply valid_branch (by decide +kernel) valid70 (by decide +kernel)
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
private theorem valid36 : valid block36=true := by
  apply valid_branch (by decide +kernel) valid72 (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid74 : valid block74=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid37 : valid block37=true := by
  apply valid_branch (by decide +kernel) valid74 (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid18 : valid block18=true := by
  apply valid_branch (by decide +kernel) valid36 valid37
set_option maxRecDepth 6000 in
private theorem valid76 : valid block76=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid38 : valid block38=true := by
  apply valid_branch (by decide +kernel) valid76 (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid78 : valid block78=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid39 : valid block39=true := by
  apply valid_branch (by decide +kernel) valid78 (by decide +kernel)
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
private theorem valid40 : valid block40=true := by
  apply valid_branch (by decide +kernel) valid80 (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid82 : valid block82=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid41 : valid block41=true := by
  apply valid_branch (by decide +kernel) valid82 (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid20 : valid block20=true := by
  apply valid_branch (by decide +kernel) valid40 valid41
set_option maxRecDepth 6000 in
private theorem valid84 : valid block84=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid42 : valid block42=true := by
  apply valid_branch (by decide +kernel) valid84 (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid86 : valid block86=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid43 : valid block43=true := by
  apply valid_branch (by decide +kernel) valid86 (by decide +kernel)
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
private theorem valid44 : valid block44=true := by
  apply valid_branch (by decide +kernel) valid88 (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid90 : valid block90=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid45 : valid block45=true := by
  apply valid_branch (by decide +kernel) valid90 (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid22 : valid block22=true := by
  apply valid_branch (by decide +kernel) valid44 valid45
set_option maxRecDepth 6000 in
private theorem valid92 : valid block92=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid46 : valid block46=true := by
  apply valid_branch (by decide +kernel) valid92 (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid94 : valid block94=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid47 : valid block47=true := by
  apply valid_branch (by decide +kernel) valid94 (by decide +kernel)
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
private theorem valid48 : valid block48=true := by
  apply valid_branch (by decide +kernel) valid96 (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid98 : valid block98=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid49 : valid block49=true := by
  apply valid_branch (by decide +kernel) valid98 (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid24 : valid block24=true := by
  apply valid_branch (by decide +kernel) valid48 valid49
set_option maxRecDepth 6000 in
private theorem valid100 : valid block100=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid50 : valid block50=true := by
  apply valid_branch (by decide +kernel) valid100 (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid102 : valid block102=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid51 : valid block51=true := by
  apply valid_branch (by decide +kernel) valid102 (by decide +kernel)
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
private theorem valid52 : valid block52=true := by
  apply valid_branch (by decide +kernel) valid104 (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid106 : valid block106=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid53 : valid block53=true := by
  apply valid_branch (by decide +kernel) valid106 (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid26 : valid block26=true := by
  apply valid_branch (by decide +kernel) valid52 valid53
set_option maxRecDepth 6000 in
private theorem valid108 : valid block108=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid54 : valid block54=true := by
  apply valid_branch (by decide +kernel) valid108 (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid110 : valid block110=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid55 : valid block55=true := by
  apply valid_branch (by decide +kernel) valid110 (by decide +kernel)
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
private theorem valid56 : valid block56=true := by
  apply valid_branch (by decide +kernel) valid112 (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid114 : valid block114=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid57 : valid block57=true := by
  apply valid_branch (by decide +kernel) valid114 (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid28 : valid block28=true := by
  apply valid_branch (by decide +kernel) valid56 valid57
set_option maxRecDepth 6000 in
private theorem valid116 : valid block116=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid58 : valid block58=true := by
  apply valid_branch (by decide +kernel) valid116 (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid118 : valid block118=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid59 : valid block59=true := by
  apply valid_branch (by decide +kernel) valid118 (by decide +kernel)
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
private theorem valid60 : valid block60=true := by
  apply valid_branch (by decide +kernel) valid120 (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid122 : valid block122=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid61 : valid block61=true := by
  apply valid_branch (by decide +kernel) valid122 (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid30 : valid block30=true := by
  apply valid_branch (by decide +kernel) valid60 valid61
set_option maxRecDepth 6000 in
private theorem valid124 : valid block124=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid62 : valid block62=true := by
  apply valid_branch (by decide +kernel) valid124 (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid126 : valid block126=true := by
  apply valid_branch (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 6000 in
private theorem valid63 : valid block63=true := by
  apply valid_branch (by decide +kernel) valid126 (by decide +kernel)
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

private def block64 : Cache := (row 47 46 [4, 14] (row 23 47 [4, 6, 12, 46] (row 3 55 [1, 2, 3, 4, 6, 7, 11, 18, 34, 38, 43, 55] (row 1 62 [1, 2, 3, 5, 7, 13, 17, 19, 31, 61] .nil .nil) .nil) (row 37 46 [1] (row 31 47 [1, 5, 7, 11, 13, 23, 33, 35, 37, 47] .nil .nil) .nil)) (row 111 45 [2, 3, 6, 7, 21, 22, 23, 26, 29, 31] (row 93 36 [3, 4, 7, 10, 15, 18, 19, 24, 27] (row 69 43 [1, 4, 5, 7, 9, 11, 13, 17, 19, 23, 29, 37] .nil .nil) .nil) (row 141 42 [1, 2, 7, 10, 11, 13, 38] .nil .nil)))
private def block65 : Cache := (row 1081 35 [1, 3, 5, 9, 15, 17, 27, 29] (row 851 39 [14] (row 751 39 [3, 13, 21, 31, 39] (row 743 28 [2, 4, 8, 22] .nil .nil) .nil) (row 991 41 [3, 11] (row 887 41 [2, 6, 10, 12, 22, 24, 34] .nil .nil) .nil)) (row 1457 30 [2, 4, 10] (row 1147 24 [1, 9, 17] (row 1103 37 [] .nil .nil) .nil) (row 1471 38 [13] .nil .nil)))
private def block32 : Cache := (row 713 29 [2, 6, 10, 18] block64 block65)
private def block66 : Cache := (row 2253 37 [2, 7, 12, 18, 20, 30] (row 2161 34 [5, 21] (row 2139 25 [5, 8, 20] (row 1739 34 [4, 8, 16] .nil .nil) .nil) (row 2229 20 [1, 5, 11] (row 2207 41 [4, 10, 24, 28, 30] .nil .nil) .nil)) (row 2973 31 [6, 8, 23] (row 2661 37 [11, 13, 19, 26, 34] (row 2553 37 [2, 4, 11, 32, 34] .nil .nil) .nil) (row 3243 25 [3, 6, 12, 16] .nil .nil)))
private def block67 : Cache := (row 5217 27 [1, 4, 16, 25] (row 3967 34 [1, 5, 9, 17] (row 3547 38 [9, 25, 33] (row 3441 22 [2, 3, 15, 21] .nil .nil) .nil) (row 4413 36 [4, 22, 23] (row 4371 27 [1, 2, 5, 9, 14, 19, 25] .nil .nil) .nil)) (row 6143 38 [2, 8, 12, 14, 38] (row 6007 32 [13, 29] (row 5827 29 [25] .nil .nil) .nil) (row 6483 30 [2, 10, 14, 19, 22] .nil .nil)))
private def block33 : Cache := (row 3309 21 [8, 9, 21] block66 block67)
private def block16 : Cache := (row 1487 27 [12, 16, 24] block32 block33)
private def block68 : Cache := (row 8831 31 [2, 6, 18, 30] (row 7933 30 [3, 7] (row 7927 38 [21, 25] (row 7103 35 [2, 4, 34] .nil .nil) .nil) (row 8647 39 [1, 9, 21] (row 8191 35 [1, 5, 7] .nil .nil) .nil)) (row 10433 27 [10, 24] (row 10211 26 [6, 10] (row 9011 33 [6, 18] .nil .nil) .nil) (row 10641 27 [14, 19] .nil .nil)))
private def block69 : Cache := (row 17273 28 [18] (row 13757 25 [10] (row 11903 28 [8, 26] (row 11901 29 [1, 11, 23] .nil .nil) .nil) (row 16381 39 [11] (row 14207 36 [2, 6, 8, 20, 30] .nil .nil) .nil)) (row 18021 26 [3, 5, 6, 14, 15, 17, 18] (row 17483 28 [2, 6] (row 17293 33 [11] .nil .nil) .nil) (row 18047 34 [4, 10, 16, 22, 26, 28] .nil .nil)))
private def block34 : Cache := (row 11887 24 [1, 5] block68 block69)
private def block70 : Cache := (row 23773 33 [7, 11, 31] (row 22793 29 [4, 8, 16] (row 21309 26 [25] (row 20401 25 [1, 5, 21] .nil .nil) .nil) (row 23311 21 [5] (row 23281 25 [3, 7, 15, 23] .nil .nil) .nil)) (row 23801 24 [2, 14] (row 23799 25 [3, 5, 13] (row 23781 33 [6] .nil .nil) .nil) (row 24571 33 [1, 5, 23] .nil .nil)))
private def block71 : Cache := (row 27497 21 [2, 10] (row 26493 25 [2, 3, 4, 7, 10, 23] (row 25943 25 [4, 14] (row 25941 30 [5, 10, 11, 13, 14, 21] .nil .nil) .nil) (row 27491 18 [] (row 27033 25 [2, 3, 4, 18, 23, 24] .nil .nil) .nil)) (row 28411 35 [1, 5, 21] (row 27823 27 [23] (row 27787 29 [] .nil .nil) .nil) (row 34591 26 [9, 15, 21] .nil .nil)))
private def block35 : Cache := (row 24573 32 [3, 16, 24] block70 block71)
private def block17 : Cache := (row 18429 35 [1, 7, 19, 20] block34 block35)
private def block8 : Cache := (row 6621 39 [1, 3, 9, 27] block16 block17)
private def block72 : Cache := (row 39997 19 [9] (row 35661 19 [3, 6, 7, 13, 14] (row 35327 31 [2] (row 35323 38 [7] .nil .nil) .nil) (row 36857 33 [4, 10, 12, 18, 28, 30] (row 36667 25 [5, 17] .nil .nil) .nil)) (row 40847 27 [] (row 40811 21 [2] (row 40801 31 [11, 17] .nil .nil) .nil) (row 41689 29 [9, 21] .nil .nil)))
private def block73 : Cache := (row 51841 29 [1, 11, 19, 25] (row 49141 34 [5, 7, 19, 23, 25] (row 46577 24 [4, 14] (row 45631 28 [7, 17] .nil .nil) .nil) (row 51819 26 [8, 9, 11, 20] (row 49143 38 [3, 23, 24, 36] .nil .nil) .nil)) (row 56767 33 [5, 9] (row 54141 20 [7, 9] (row 51879 24 [3, 7] .nil .nil) .nil) (row 56821 34 [7, 9, 19, 25, 27] .nil .nil)))
private def block36 : Cache := (row 42621 28 [2, 14, 26] block72 block73)
private def block74 : Cache := (row 71319 27 [4, 5, 7, 13, 16, 17, 27] (row 69137 25 [6, 12] (row 63487 30 [] (row 63463 32 [] .nil .nil) .nil) (row 70607 39 [2, 8, 16, 18, 20] (row 69843 22 [6] .nil .nil) .nil)) (row 81581 25 [2] (row 79957 24 [9] (row 73713 24 [6, 7, 11, 12, 15, 22] .nil .nil) .nil) (row 81659 35 [12] .nil .nil)))
private def block75 : Cache := (row 95203 21 [3, 11] (row 85233 26 [2, 4, 7, 8, 22] (row 83471 22 [] (row 83469 18 [7] .nil .nil) .nil) (row 94207 34 [] (row 91241 19 [] .nil .nil) .nil)) (row 103773 22 [4, 7, 8, 14, 18] (row 103681 22 [9, 17] (row 95231 21 [] .nil .nil) .nil) (row 105969 21 [12] .nil .nil)))
private def block37 : Cache := (row 83361 25 [10, 11, 18, 21, 25] block74 block75)
private def block18 : Cache := (row 56827 32 [17] block36 block37)
private def block76 : Cache := (row 113647 36 [] (row 109957 28 [5, 13] (row 108131 29 [6, 18] (row 105981 19 [] .nil .nil) .nil) (row 110001 20 [3, 6, 7, 11, 13, 17] (row 109987 28 [9] .nil .nil) .nil)) (row 136893 25 [16, 19] (row 131071 38 [5, 9, 19, 23] (row 126943 27 [7, 11, 15] .nil .nil) .nil) (row 141289 20 [1, 13] .nil .nil)))
private def block77 : Cache := (row 163369 20 [1, 11, 15, 19] (row 144383 27 [2, 8, 10, 22] (row 144167 16 [4, 6, 16] (row 141311 26 [10, 18] .nil .nil) .nil) (row 163243 24 [] (row 147423 27 [3] .nil .nil) .nil)) (row 170463 31 [4, 8, 10] (row 170301 20 [1, 3, 9] (row 166709 20 [12] .nil .nil) .nil) (row 170481 25 [3, 7, 11] .nil .nil)))
private def block38 : Cache := (row 141307 30 [9, 17, 25] block76 block77)
private def block78 : Cache := (row 190271 24 [6] (row 186449 21 [] (row 186247 23 [13, 17] (row 182321 25 [22] .nil .nil) .nil) (row 190207 32 [5, 9] (row 188393 26 [22] .nil .nil) .nil)) (row 190461 27 [6, 10, 18] (row 190433 24 [2, 14] (row 190389 22 [1, 11, 21] .nil .nil) .nil) (row 196583 24 [4, 12, 24] .nil .nil)))
private def block79 : Cache := (row 244977 34 [2, 5, 6, 17, 26] (row 220193 30 [4, 8, 10, 16] (row 216263 15 [4, 8] (row 207457 21 [1, 9] .nil .nil) .nil) (row 244743 21 [4] (row 227291 29 [] .nil .nil) .nil)) (row 262111 33 [1, 21, 31] (row 253951 35 [1, 5, 7, 17, 25, 27, 33, 35] (row 253921 21 [] .nil .nil) .nil) (row 268057 25 [] .nil .nil)))
private def block39 : Cache := (row 207411 22 [2, 22] block78 block79)
private def block19 : Cache := (row 170483 22 [2, 4, 8, 18] block38 block39)
private def block9 : Cache := (row 105971 18 [2, 14, 18] block18 block19)
private def block4 : Cache := (row 34921 23 [5, 15, 17, 19, 21] block8 block9)
private def block80 : Cache := (row 288751 28 [] (row 282621 27 [1, 3, 5, 6, 13, 15, 22] (row 282577 20 [] (row 282427 33 [5] .nil .nil) .nil) (row 288721 22 [5] (row 288383 22 [2, 20] .nil .nil) .nil)) (row 303067 29 [9] (row 293299 29 [13, 15] (row 288767 33 [12, 22, 28] .nil .nil) .nil) (row 319939 23 [5, 9, 11, 21] .nil .nil)))
private def block81 : Cache := (row 333841 29 [5, 17] (row 326761 26 [5] (row 326747 20 [8, 20] (row 326737 28 [1, 25] .nil .nil) .nil) (row 333407 21 [20] (row 329871 20 [1, 6, 9, 14, 15, 18] .nil .nil) .nil)) (row 340941 21 [9, 10, 18] (row 340931 24 [] (row 340601 25 [22] .nil .nil) .nil) (row 364687 23 [1] .nil .nil)))
private def block40 : Cache := (row 326323 24 [3, 15] block80 block81)
private def block82 : Cache := (row 384977 26 [8, 12, 16, 24] (row 380383 22 [3, 7, 11, 15] (row 376763 26 [12, 24] (row 372851 23 [2, 14] .nil .nil) .nil) (row 380829 23 [7] (row 380777 26 [2, 6, 24] .nil .nil) .nil)) (row 414913 22 [] (row 393213 35 [10, 18, 19, 30] (row 393143 29 [28] .nil .nil) .nil) (row 415031 24 [] .nil .nil)))
private def block83 : Cache := (row 439819 16 [3, 7, 9] (row 423921 17 [5] (row 415087 36 [1] (row 415081 21 [] .nil .nil) .nil) (row 432527 18 [] (row 423933 22 [] .nil .nil) .nil)) (row 490107 16 [4, 6, 10] (row 445183 29 [] (row 440411 23 [6] .nil .nil) .nil) (row 507811 22 [5, 19] .nil .nil)))
private def block41 : Cache := (row 415057 21 [5, 13, 21] block82 block83)
private def block20 : Cache := (row 372569 26 [] block40 block41)
private def block84 : Cache := (row 558741 19 [1, 11, 17] (row 546779 17 [4] (row 524287 37 [1, 5, 29] (row 524221 34 [19, 27] .nil .nil) .nil) (row 553471 30 [25, 27] (row 546963 21 [2, 6, 20] .nil .nil) .nil)) (row 565179 18 [7, 8] (row 565133 25 [4, 16, 18] (row 559457 27 [10, 24] .nil .nil) .nil) (row 565183 29 [7, 19] .nil .nil)))
private def block85 : Cache := (row 589711 19 [1, 9] (row 576703 23 [23] (row 570621 30 [1, 9, 10, 21] (row 565247 27 [12, 18] .nil .nil) .nil) (row 587263 20 [] (row 577531 24 [1] .nil .nil) .nil)) (row 639841 23 [7, 17] (row 606097 21 [13] (row 589749 19 [5, 8] .nil .nil) .nil) (row 639929 21 [4, 16] .nil .nil)))
private def block42 : Cache := (row 565241 28 [14] block84 block85)
private def block86 : Cache := (row 681931 27 [11, 15, 19, 25] (row 653503 30 [27] (row 653473 26 [7] (row 653453 22 [10, 22] .nil .nil) .nil) (row 681873 26 [4, 10, 11, 23] (row 667729 16 [1, 9, 15] .nil .nil) .nil)) (row 745231 20 [5, 9] (row 730111 21 [5, 9] (row 729373 20 [] .nil .nil) .nil) (row 761087 25 [2, 6, 10, 20, 22] .nil .nil)))
private def block87 : Cache := (row 786431 43 [] (row 770047 32 [17, 21] (row 769907 30 [2, 8, 12, 14, 16, 20] (row 761853 24 [2, 4, 7, 20] .nil .nil) .nil) (row 786333 25 [7, 15, 22] (row 786271 27 [11, 17, 25] .nil .nil) .nil)) (row 866253 22 [3, 4, 10, 19] (row 830173 19 [11] (row 830111 19 [] .nil .nil) .nil) (row 879601 21 [3, 13] .nil .nil)))
private def block43 : Cache := (row 761623 21 [7] block86 block87)
private def block21 : Cache := (row 652831 19 [5, 11] block42 block43)
private def block10 : Cache := (row 507901 28 [19] block20 block21)
private def block88 : Cache := (row 1015423 25 [3] (row 909201 27 [5, 10, 22] (row 909151 31 [19, 25] (row 908287 34 [9, 13] .nil .nil) .nil) (row 978969 22 [1, 4, 5, 12, 20] (row 909247 29 [9, 29] .nil .nil) .nil)) (row 1117707 21 [8, 18] (row 1048573 42 [11, 23] (row 1048447 33 [1, 13, 17] .nil .nil) .nil) (row 1118911 18 [3, 5] .nil .nil)))
private def block89 : Cache := (row 1155061 23 [7] (row 1153531 21 [19] (row 1141149 19 [19] (row 1130289 19 [5] .nil .nil) .nil) (row 1154931 17 [] (row 1154837 24 [12, 18] .nil .nil) .nil)) (row 1179383 22 [6, 22] (row 1173343 22 [3, 7, 15, 19] (row 1155071 23 [2] .nil .nil) .nil) (row 1179421 23 [1, 5] .nil .nil)))
private def block44 : Cache := (row 1130243 22 [] block88 block89)
private def block90 : Cache := (row 1335317 23 [] (row 1306951 20 [1, 9] (row 1305641 18 [] (row 1244739 20 [1] .nil .nil) .nil) (row 1307099 17 [] (row 1307021 17 [] .nil .nil) .nil)) (row 1363727 18 [8, 16] (row 1362407 21 [12] (row 1335549 23 [3, 9, 12, 20] .nil .nil) .nil) (row 1491403 17 [3] .nil .nil)))
private def block91 : Cache := (row 1572663 32 [20, 22, 26] (row 1523703 25 [3, 4, 7, 10, 12, 22] (row 1523433 17 [3, 4, 7] (row 1523371 16 [7, 9] .nil .nil) .nil) (row 1572607 26 [13] (row 1572511 27 [5, 7] .nil .nil) .nil)) (row 1660413 25 [4, 7, 10] (row 1660181 23 [14] (row 1572861 28 [1, 9, 11, 19, 25] .nil .nil) .nil) (row 1695723 22 [19] .nil .nil)))
private def block45 : Cache := (row 1521983 22 [2, 4, 14, 16] block90 block91)
private def block22 : Cache := (row 1179429 19 [13] block44 block45)
private def block92 : Cache := (row 1919523 18 [2, 3, 6, 14] (row 1816063 33 [] (row 1761637 22 [5] (row 1730109 21 [1, 4, 5, 8, 17] .nil .nil) .nil) (row 1818217 20 [] (row 1816543 37 [23] .nil .nil) .nil)) (row 2096893 28 [] (row 2031103 32 [3] (row 2029567 34 [5] .nil .nil) .nil) (row 2187137 19 [4, 16] .nil .nil)))
private def block93 : Cache := (row 2349019 20 [] (row 2309721 28 [1, 7, 25, 26] (row 2309627 27 [8] (row 2260967 21 [10, 12] .nil .nil) .nil) (row 2348131 16 [1, 3] (row 2310141 21 [1, 5] .nil .nil) .nil)) (row 2359293 36 [2, 3, 7, 10, 14] (row 2358911 20 [] (row 2358813 22 [4, 6, 15] .nil .nil) .nil) (row 2529011 16 [] .nil .nil)))
private def block46 : Cache := (row 2259967 21 [] block92 block93)
private def block94 : Cache := (row 2724861 26 [1, 2, 9, 17, 19, 25] (row 2668049 20 [] (row 2638803 16 [2, 3, 8, 16] (row 2613901 22 [13, 21] .nil .nil) .nil) (row 2670869 20 [16] (row 2670587 20 [10, 20] .nil .nil) .nil)) (row 2727727 21 [] (row 2727453 23 [4, 10] (row 2727407 25 [2, 12, 14, 18] .nil .nil) .nil) (row 2727741 18 [1, 3, 7, 18] .nil .nil)))
private def block95 : Cache := (row 3042943 18 [] (row 2982761 22 [14] (row 2979967 22 [9, 17] (row 2920417 18 [] .nil .nil) .nil) (row 3014633 23 [2, 10] .nil .nil)) (row 3047167 22 [5, 21] (row 3044347 17 [5, 9] (row 3043063 21 [15] .nil .nil) .nil) (row 3047411 21 [] .nil .nil)))
private def block47 : Cache := (row 2919689 20 [8] block94 block95)
private def block23 : Cache := (row 2610583 21 [3] block46 block47)
private def block11 : Cache := (row 1695741 17 [] block22 block23)
private def block5 : Cache := (row 879897 26 [5, 14] block10 block11)
private def block2 : Cache := (row 279341 18 [6, 18] block4 block5)
private def block96 : Cache := (row 3460217 21 [2, 4, 6, 14, 16] (row 3145341 32 [1, 7, 18, 21] (row 3145327 21 [9] (row 3079627 27 [] .nil .nil) .nil) (row 3145721 30 [6, 30] (row 3145719 30 [1, 11, 13] .nil .nil) .nil)) (row 3518729 18 [] (row 3518623 22 [11, 15] (row 3485659 21 [1, 15] .nil .nil) .nil) (row 3520029 17 [4] .nil .nil)))
private def block97 : Cache := (row 4424767 16 [] (row 4000847 19 [2] (row 3636991 27 [19] (row 3633151 27 [] .nil .nil) .nil) (row 4194271 30 [3, 15] (row 4063201 17 [1] .nil .nil) .nil)) (row 4521343 21 [11] (row 4427729 19 [] (row 4427263 31 [19] .nil .nil) .nil) (row 4619441 19 [] .nil .nil)))
private def block48 : Cache := (row 3523087 20 [1, 5] block96 block97)
private def block98 : Cache := (row 4849627 25 [17] (row 4717533 18 [6, 7] (row 4696891 22 [5, 13, 15] (row 4620283 20 [] .nil .nil) .nil) (row 4717821 17 [1, 9, 13] (row 4717631 16 [] .nil .nil) .nil)) (row 5341409 17 [] (row 5334353 17 [8] (row 5228359 15 [3, 5] .nil .nil) .nil) (row 5342171 18 [] .nil .nil)))
private def block99 : Cache := (row 5966321 16 [] (row 5449727 19 [10, 12] (row 5449629 21 [1, 11, 19] (row 5448841 18 [1, 7, 11] .nil .nil) .nil) (row 5840873 17 [8] (row 5835007 18 [] .nil .nil) .nil)) (row 6087931 23 [21] (row 6086623 22 [] (row 6028553 16 [] .nil .nil) .nil) (row 6088701 29 [1, 7, 10, 13, 17] .nil .nil)))
private def block49 : Cache := (row 5448189 31 [4, 8, 9, 12, 29] block98 block99)
private def block24 : Cache := (row 4620281 19 [] block48 block49)
private def block100 : Cache := (row 6290681 22 [] (row 6160337 27 [8] (row 6152191 25 [3, 5, 11, 17, 23] (row 6151441 23 [3] .nil .nil) .nil) (row 6290679 25 [1, 9, 11, 24] (row 6290047 29 [1] .nil .nil) .nil)) (row 6641273 23 [6, 16] (row 6640511 19 [2] (row 6291437 26 [6, 10, 18] .nil .nil) .nil) (row 6641429 24 [] .nil .nil)))
private def block101 : Cache := (row 7273087 24 [] (row 7040027 15 [] (row 7037659 26 [11, 21] (row 6971317 21 [9] .nil .nil) .nil) (row 7265417 22 [2, 22] (row 7047057 18 [12] .nil .nil) .nil)) (row 8117281 17 [17] (row 7669889 27 [] (row 7273571 18 [2, 14] .nil .nil) .nil) (row 8123383 33 [] .nil .nil)))
private def block50 : Cache := (row 6775729 17 [1] block100 block101)
private def block102 : Cache := (row 9043899 16 [5, 9, 12] (row 9034673 23 [2] (row 8126431 30 [1, 3, 5, 15, 17, 19, 25, 27, 29] (row 8126401 16 [1] .nil .nil) .nil) (row 9043871 21 [6] (row 9042289 22 [] .nil .nil) .nil)) (row 9238881 19 [5, 7, 17] (row 9228287 20 [16, 18] (row 9043967 27 [10] .nil .nil) .nil) (row 9386743 18 [3] .nil .nil)))
private def block103 : Cache := (row 10669457 17 [8] (row 9698107 18 [1, 5] (row 9437171 25 [10] (row 9437163 20 [2, 8, 20] .nil .nil) .nil) (row 10456977 17 [4] (row 10456351 22 [3, 15] .nil .nil) .nil)) (row 11669443 19 [3] (row 10910973 20 [6, 18] (row 10899453 20 [10, 20] .nil .nil) .nil) (row 11681723 17 [8] .nil .nil)))
private def block51 : Cache := (row 9396187 16 [1] block102 block103)
private def block25 : Cache := (row 8125441 25 [] block50 block51)
private def block12 : Cache := (row 6093309 23 [7, 11, 13, 17] block24 block25)
private def block104 : Cache := (row 12177401 20 [] (row 12058531 23 [15] (row 12057083 18 [2, 10] (row 12050431 23 [1] .nil .nil) .nil) (row 12177343 20 [] (row 12058601 25 [] .nil .nil) .nil)) (row 12189623 18 [2] (row 12189603 14 [4, 6, 11] (row 12189503 16 [] .nil .nil) .nil) (row 12302131 19 [] .nil .nil)))
private def block105 : Cache := (row 13942783 17 [] (row 12582813 24 [7, 8, 18] (row 12581357 18 [] (row 12580093 25 [] .nil .nil) .nil) (row 13564029 19 [9] (row 13281789 25 [3, 17, 23] .nil .nil) .nil)) (row 15338891 20 [14] (row 14548881 21 [3, 5, 14] (row 14529947 18 [4] .nil .nil) .nil) (row 16233571 27 [27] .nil .nil)))
private def block52 : Cache := (row 12319217 18 [8] block104 block105)
private def block106 : Cache := (row 16252897 24 [1] (row 16250851 19 [17] (row 16249951 19 [9, 11, 17] (row 16248823 19 [] .nil .nil) .nil) (row 16252861 29 [] (row 16252801 22 [17] .nil .nil) .nil)) (row 17707861 18 [17] (row 17137363 20 [] (row 16777183 27 [] .nil .nil) .nil) (row 17710591 18 [3, 15] .nil .nil)))
private def block107 : Cache := (row 18480127 27 [] (row 18087913 24 [] (row 18087743 26 [] (row 18084233 19 [2, 10] .nil .nil) .nil) (row 18477721 23 [7, 17] (row 18456573 17 [] .nil .nil) .nil)) (row 18870727 24 [] (row 18870141 20 [3, 7] (row 18481011 25 [3, 17] .nil .nil) .nil) (row 18874311 17 [11, 14] .nil .nil)))
private def block53 : Cache := (row 17711081 23 [6, 14] block106 block107)
private def block26 : Cache := (row 16248703 22 [7] block52 block53)
private def block108 : Cache := (row 20912681 19 [6] (row 19398619 24 [13] (row 19396213 17 [] (row 19396177 27 [5] .nil .nil) .nil) (row 20911771 18 [3, 11] (row 20910473 14 [2, 12] .nil .nil) .nil)) (row 23847391 20 [1, 11] (row 21798911 28 [] (row 21338011 16 [1] .nil .nil) .nil) (row 24096451 19 [13, 19] .nil .nil)))
private def block109 : Cache := (row 24638387 23 [] (row 24379293 20 [11, 19] (row 24117179 24 [] (row 24114281 15 [] .nil .nil) .nil) (row 24379391 18 [10] (row 24379361 23 [6, 22] .nil .nil) .nil)) (row 26563583 17 [12] (row 25161727 25 [] (row 24641489 20 [] .nil .nil) .nil) (row 26563601 19 [] .nil .nil)))
private def block54 : Cache := (row 24100861 24 [17] block108 block109)
private def block110 : Cache := (row 29097947 25 [6] (row 29064703 28 [23] (row 29061667 22 [] (row 28491739 14 [1, 7, 11] .nil .nil) .nil) (row 29094321 14 [5, 11] (row 29092351 18 [5] .nil .nil) .nil)) (row 32505793 13 [] (row 32505763 15 [] (row 32505727 24 [] .nil .nil) .nil) (row 33548287 28 [] .nil .nil)))
private def block111 : Cache := (row 36175803 24 [10, 16] (row 36167753 17 [6, 12, 16] (row 35422207 21 [1] (row 35416063 28 [11, 23] .nil .nil) .nil) (row 36175593 18 [3, 10] .nil .nil)) (row 36962047 24 [] (row 36954737 22 [14] (row 36175871 17 [] .nil .nil) .nil) (row 36962257 23 [] .nil .nil)))
private def block55 : Cache := (row 33554167 29 [5] block110 block111)
private def block27 : Cache := (row 28155301 23 [] block54 block55)
private def block13 : Cache := (row 18874343 34 [24] block26 block27)
private def block6 : Cache := (row 12048961 15 [1] block12 block13)
private def block112 : Cache := (row 43588067 24 [2] (row 41769449 16 [16] (row 38797201 25 [3, 7] (row 38792539 17 [1, 9, 15] .nil .nil) .nil) (row 42730097 14 [6] (row 42689489 15 [] .nil .nil) .nil)) (row 48687103 25 [3, 11] (row 48228539 12 [] (row 46680041 21 [6] .nil .nil) .nil) (row 48695561 21 [14] .nil .nil)))
private def block113 : Cache := (row 50317313 21 [] (row 49217527 23 [1] (row 48758783 20 [12] (row 48758583 22 [3] .nil .nil) .nil) (row 49282931 23 [18] (row 49277009 18 [] .nil .nil) .nil)) (row 53133243 13 [6] (row 50331549 26 [1, 16, 24, 25] (row 50320351 37 [5, 9, 11, 27] .nil .nil) .nil) (row 58103407 17 [] .nil .nil)))
private def block56 : Cache := (row 48746109 15 [7] block112 block113)
private def block114 : Cache := (row 65011447 23 [5, 9] (row 64930057 21 [1, 5] (row 58195857 23 [1, 5, 17, 18, 20] (row 58188531 22 [9, 15, 21] .nil .nil) .nil) (row 64983427 15 [13] (row 64946143 24 [15] .nil .nil) .nil)) (row 70827577 21 [] (row 70749457 17 [] (row 67108351 29 [3, 15] .nil .nil) .nil) (row 70831421 18 [2] .nil .nil)))
private def block115 : Cache := (row 73924467 17 [5] (row 72349183 23 [15, 23] (row 72343423 27 [] (row 72286411 19 [1] .nil .nil) .nil) (row 73908017 16 [] (row 72351537 16 [1] .nil .nil) .nil)) (row 75485181 17 [] (row 75093979 25 [25] (row 73924511 20 [6] .nil .nil) .nil) (row 77585041 16 [9] .nil .nil)))
private def block57 : Cache := (row 70844413 18 [3, 7] block114 block115)
private def block28 : Cache := (row 58180673 20 [12, 14, 16] block56 block57)
private def block116 : Cache := (row 98434321 16 [7] (row 95389649 21 [] (row 93354073 17 [11] (row 87293841 19 [] .nil .nil) .nil) (row 97385983 18 [] (row 96468233 20 [14, 16] .nil .nil) .nil)) (row 98554111 19 [1, 5, 9] (row 98553971 16 [14] (row 98435053 21 [] .nil .nil) .nil) (row 100628483 24 [14, 18, 20] .nil .nil)))
private def block117 : Cache := (row 106248189 23 [15] (row 100662501 22 [1, 3, 15, 18, 21] (row 100650623 18 [4, 6, 18] (row 100646911 25 [7] .nil .nil) .nil) (row 106230899 16 [4, 8] (row 100663097 19 [8, 12] .nil .nil) .nil)) (row 129852187 19 [] (row 116391603 19 [10, 16] (row 116259977 24 [] .nil .nil) .nil) (row 129891361 19 [13, 17] .nil .nil)))
private def block58 : Cache := (row 100644861 19 [6] block116 block117)
private def block118 : Cache := (row 147848191 17 [] (row 141684727 16 [13] (row 141646507 24 [1] (row 141500393 19 [12] .nil .nil) .nil) (row 147652581 18 [1] (row 141688831 17 [3, 9] .nil .nil) .nil)) (row 194774317 15 [] (row 167289691 15 [] (row 155188027 23 [] .nil .nil) .nil) (row 196870111 21 [9, 15] .nil .nil)))
private def block119 : Cache := (row 232724867 22 [] (row 201325001 20 [2] (row 201281407 28 [5] (row 197130737 20 [] .nil .nil) .nil) (row 201326143 21 [] (row 201325053 22 [2, 12] .nil .nil) .nil)) (row 259979263 16 [7] (row 232783871 14 [6] (row 232783169 17 [4, 16] .nil .nil) .nil) (row 260045791 19 [5, 9, 11, 17] .nil .nil)))
private def block59 : Cache := (row 197096191 19 [9, 15] block118 block119)
private def block29 : Cache := (row 130022401 25 [5, 7, 21] block58 block59)
private def block14 : Cache := (row 83583691 23 [15] block28 block29)
private def block120 : Cache := (row 301989503 19 [8, 18] (row 295305159 20 [3] (row 289404699 12 [1, 12] (row 289342139 12 [] .nil .nil) .nil) (row 301940733 23 [4, 10, 18] (row 295632209 15 [] .nil .nil) .nil)) (row 389496823 18 [3] (row 385875209 16 [] (row 310377607 16 [] .nil .nil) .nil) (row 393739537 16 [] .nil .nil)))
private def block121 : Cache := (row 465534463 18 [] (row 465042569 16 [] (row 402651967 17 [9] (row 402650111 18 [10] .nil .nil) .nil) (row 465400591 21 [15] (row 465042943 33 [23] .nil .nil) .nil)) (row 519962623 20 [3, 11] (row 519568417 19 [] (row 465567743 15 [6, 8] .nil .nil) .nil) (row 536866807 27 [17] .nil .nil)))
private def block60 : Cache := (row 402497551 13 [5, 11] block120 block121)
private def block122 : Cache := (row 788527601 22 [2] (row 771610601 17 [] (row 620755771 22 [5, 7, 17] (row 590609681 11 [] .nil .nil) .nil) (row 787478323 19 [3] (row 771745841 15 [2] .nil .nil) .nil)) (row 805300211 19 [] (row 805300007 18 [10] (row 805300003 13 [] .nil .nil) .nil) (row 805304831 19 [6, 18] .nil .nil)))
private def block123 : Cache := (row 1073602561 16 [1] (row 1038999817 15 [] (row 931135487 19 [12] (row 930955231 18 [3] .nil .nil) .nil) (row 1039996897 13 [13] (row 1039135843 18 [] .nil .nil) .nil)) (row 1133370937 20 [] (row 1132003121 18 [2] (row 1073733343 27 [15] .nil .nil) .nil) (row 1133510647 20 [1] .nil .nil)))
private def block61 : Cache := (row 930084251 15 [] block122 block123)
private def block30 : Cache := (row 566755303 19 [7] block60 block61)
private def block124 : Cache := (row 1574961151 25 [7] (row 1543204867 17 [17] (row 1310394331 20 [7] (row 1241504179 18 [] .nil .nil) .nil) (row 1543492073 14 [6] (row 1543221247 11 [1] .nil .nil) .nil)) (row 1577046271 17 [1, 5, 7] (row 1577045849 15 [] (row 1576769489 17 [] .nil .nil) .nil) (row 1610251231 21 [5] .nil .nil)))
private def block125 : Cache := (row 2080366303 16 [7] (row 1610600421 18 [7] (row 1610600063 13 [] (row 1610416127 16 [2, 16] .nil .nil) .nil) (row 2079833983 21 [11] (row 1862268607 19 [5, 9, 13] .nil .nil) .nil)) (row 2147477503 23 [15] (row 2147205121 13 [7] (row 2147074051 22 [1] .nil .nil) .nil) (row 2147483647 31 [] .nil .nil)))
private def block62 : Cache := (row 1610283007 26 [] block124 block125)
private def block126 : Cache := (row 6442432509 16 [9] (row 3221200029 14 [4, 11] (row 3154092497 16 [8] (row 2789470757 18 [4, 16, 18] .nil .nil) .nil) (row 4294434817 14 [] (row 4156023049 12 [1] .nil .nil) .nil)) (row 8588861443 14 [] (row 8588345347 17 [] (row 6442450941 24 [5, 9, 17] .nil .nil) .nil) (row 8588877823 20 [] .nil .nil)))
private def block127 : Cache := (row 49392123881 16 [] (row 17176674313 17 [11] (row 16624123903 16 [] (row 12882804607 20 [5] .nil .nil) .nil) (row 25764036607 14 [1] .nil .nil)) (row 79456894939 15 [3] (row 68718952447 22 [] (row 51539607551 21 [] .nil .nil) .nil) (row 137422045183 21 [3] .nil .nil)))
private def block63 : Cache := (row 9259710463 16 [3] block126 block127)
private def block31 : Cache := (row 2483008987 13 [] block62 block63)
private def block15 : Cache := (row 1182728191 20 [] block30 block31)
private def block7 : Cache := (row 260046847 25 [] block14 block15)
private def block3 : Cache := (row 37740279 17 [8, 12] block6 block7)
private def block1 : Cache := (row 3047423 21 [] block2 block3)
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
private theorem verified64 : validate block64 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified65 : validate block65 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified32 : validate block32 = true :=
  checked_row (by decide +kernel) verified64 verified65
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified66 : validate block66 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified67 : validate block67 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
private theorem verified68 : validate block68 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified69 : validate block69 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified34 : validate block34 = true :=
  checked_row (by decide +kernel) verified68 verified69
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified70 : validate block70 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified71 : validate block71 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
private theorem verified72 : validate block72 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified73 : validate block73 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified36 : validate block36 = true :=
  checked_row (by decide +kernel) verified72 verified73
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified74 : validate block74 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified75 : validate block75 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
private theorem verified76 : validate block76 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified77 : validate block77 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified38 : validate block38 = true :=
  checked_row (by decide +kernel) verified76 verified77
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified78 : validate block78 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified79 : validate block79 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
private theorem verified80 : validate block80 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified81 : validate block81 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified40 : validate block40 = true :=
  checked_row (by decide +kernel) verified80 verified81
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified82 : validate block82 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified83 : validate block83 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
private theorem verified84 : validate block84 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified85 : validate block85 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified42 : validate block42 = true :=
  checked_row (by decide +kernel) verified84 verified85
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified86 : validate block86 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified87 : validate block87 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
private theorem verified88 : validate block88 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified89 : validate block89 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified44 : validate block44 = true :=
  checked_row (by decide +kernel) verified88 verified89
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified90 : validate block90 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified91 : validate block91 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
private theorem verified92 : validate block92 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified93 : validate block93 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified46 : validate block46 = true :=
  checked_row (by decide +kernel) verified92 verified93
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified94 : validate block94 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified95 : validate block95 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
private theorem verified96 : validate block96 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified97 : validate block97 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified48 : validate block48 = true :=
  checked_row (by decide +kernel) verified96 verified97
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified98 : validate block98 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified99 : validate block99 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
private theorem verified100 : validate block100 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified101 : validate block101 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified50 : validate block50 = true :=
  checked_row (by decide +kernel) verified100 verified101
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified102 : validate block102 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified103 : validate block103 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
private theorem verified104 : validate block104 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified105 : validate block105 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified52 : validate block52 = true :=
  checked_row (by decide +kernel) verified104 verified105
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified106 : validate block106 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified107 : validate block107 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
private theorem verified108 : validate block108 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified109 : validate block109 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified54 : validate block54 = true :=
  checked_row (by decide +kernel) verified108 verified109
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified110 : validate block110 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified111 : validate block111 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
private theorem verified112 : validate block112 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified113 : validate block113 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified56 : validate block56 = true :=
  checked_row (by decide +kernel) verified112 verified113
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified114 : validate block114 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified115 : validate block115 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
private theorem verified116 : validate block116 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified117 : validate block117 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified58 : validate block58 = true :=
  checked_row (by decide +kernel) verified116 verified117
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified118 : validate block118 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified119 : validate block119 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
private theorem verified120 : validate block120 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified121 : validate block121 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified60 : validate block60 = true :=
  checked_row (by decide +kernel) verified120 verified121
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified122 : validate block122 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified123 : validate block123 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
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
private theorem verified124 : validate block124 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified125 : validate block125 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified62 : validate block62 = true :=
  checked_row (by decide +kernel) verified124 verified125
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified126 : validate block126 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
private theorem verified127 : validate block127 = true :=
  checked_row (by decide +kernel) (by decide +kernel) (by decide +kernel)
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

private def readScale (b : ℕ) : ℕ × ℕ :=
  if b%2=0 then (2,b/2) else if b%4=1 then (8,b/4) else (32,b/4)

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
open Finset OMA.ElevenCensusReplay OMA.ElevenPartitionBridge OMA.ElevenReplaySound OMA.ElevenGuidedFullChunks

private theorem unit_counts {S : Finset ℕ} {k : ℕ} (total : ∑ p ∈ S, cost p = k)
    (small : ∀p∈S, cost p≤1) (j : ℕ) (pos : 0<j) :
    (List.replicate k 1).count j = count S j := by
  have vanish (n : ℕ) (hn : 1 < n) : count S n = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨inside,eq⟩ := Finset.mem_filter.mp hp
    have := small p inside
    omega
  have sum := (partition_value S (fun p hp => (small p hp).trans (by decide))).trans total
  change count S 1 + 2*count S 2 + 3*count S 3 + 4*count S 4 + 5*count S 5 = k at sum
  rw [vanish 2 (by decide),vanish 3 (by decide),vanish 4 (by decide),vanish 5 (by decide)] at sum
  by_cases h : j=1
  · subst j
    simp only [List.count_replicate_self]
    omega
  · rw [vanish j (by omega)]
    simp [List.count_replicate,Ne.symm h]

private theorem realize_units {a : ℕ} {S : Finset ℕ} (s : Node) (k : ℕ)
    (units : s.parts=List.replicate k 1) (budget : k≤5)
    (d : s.denominator=denominator k s.openPrimes.toFinset)
    (nd : s.openPrimes.Nodup)
    (slots : ∀ q∈s.openPrimes.toFinset, q.Prime ∧ 5≤q ∧ q<s.first)
    (s2 : 2 ≤ s.first)
    (pr : ∀p∈S,s.first≤p ∧ p.Prime ∧ 5≤p ∧ p∉(excluded true).toFinset)
    (bal : (2^a+1)*2^s.twos*(∏p∈S,(p+1))=2^(a+1)*s.denominator*(∏p∈S,p))
    (no : ∀p∈S, ¬257∣p+1) (total : ∑p∈S,cost p=k) (small : ∀p∈S,cost p≤1) :
    Realizes true a s S := by
  have sum : s.parts.sum=k := by simp [units]
  have disj : Disjoint s.openPrimes.toFinset S := by
    apply Finset.disjoint_left.mpr
    intro p h hp
    exact (not_lt_of_ge (pr p hp).1) (slots p h).2.2
  have state : State a s.twos k s.openPrimes.toFinset S :=
    ⟨fun q h=>⟨(slots q h).1,(slots q h).2.1⟩,fun q h=>⟨(pr q h).2.1,(pr q h).2.2.1⟩,
      disj,no,total,by simpa only [←d] using bal⟩
  refine ⟨sum.symm ▸ state,?_,nd,?_,?_,sum ▸ budget,fun q h=>(pr q h).1,?_,s2⟩
  · simpa only [sum] using d
  · simp [units]
  · rw [units]
    exact unit_counts total small
  · exact Finset.disjoint_left.mpr (fun {q} hm hp => (pr q hp).2.2.2 hm)

def after751 : Node := ⟨[23, 31, 37, 751],[1, 1, 1],137476377009,38,752⟩

set_option maxRecDepth 6000 in
theorem uniform751 (closed : Closed true (80,after751)) : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1_H4_R1_H2_R1.H2 := by
  refine ⟨0,?_⟩
  intro a S ha pr bal no total small
  apply False.elim
  apply close closed a S ha
  apply realize_units after751 3 rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · intro q mem
    obtain ⟨bound,prime,_,free⟩ := pr q mem
    exact ⟨bound,prime,by omega,fun bad => free
      ((show (excluded true).toFinset⊆({3,5,7,11,17,19,37,43,67,83,257,331,661}:Finset ℕ) by decide) bad)⟩
  · exact bal
  · exact no
  · exact total
  · exact small
end PP77After47

namespace PP77After47
open OMA.ElevenGuidedFullChunks OMA.ElevenCensusReplay

private def box0 : Box := ((75,⟨[37, 751, 94207, 131071, 786431, 2031103],[1, 1],1267650852382052909404246714851,101,2031104⟩),PP77Packing.unpack 89 0x9b9a5e2750ccc8422a86bc628b0225e1f0c04bc0407d208451422547d2a3206a938001f280d4c024)
private def box1 : Box := ((76,⟨[37, 751, 3967, 94207, 131071, 524287],[1, 1, 1],4951760431833427306023252009,93,524288⟩),PP77Packing.unpack 90 0x62f54938a8508a4244dcc06e3f50207c86020f8025e07c05ad540861f00224e182914139309564608)
private def box2 : Box := ((77,⟨[37, 751, 3967, 94207, 131071],[1, 1, 1],9444751504106390786007,74,131072⟩),PP77Packing.unpack 147 0xc9c03fc3e69387d270f804c810d67a054885e61f00280a09514914c112701ff49d274400fa955521520093a4e1f0f87cccc43210094b3285212413992a1a2164810e860450924)
private def box3 : Box := ((70,⟨[23, 37, 126943, 786431, 4194271, 6291437, 196870111],[1],340282367801054912446237929475064178021,129,196870112⟩),PP77Packing.unpack 109 0x2fa7e8f903e222920a018061322524e330581982c06e644b081f330533407c03214a488f87c26584344021148484)
private def box4 : Box := ((71,⟨[126943, 786431, 1048573, 4194271, 6152191, 13942783],[1, 1],87112294197881818198974350447031936490971,137,13942784⟩),PP77Packing.unpack 147 0x11f31387c124e1f003e1f3961806a0432822cc9022a90c5e09f18007d018093a5e1f004eb107c4007c3e002c00f9aa8428339103e270353483ea609488a91610cac9521a82)
private def box5 : Box := ((71,⟨[23, 37, 126943, 1048573, 4194271, 6152191, 9437171],[1],21267649222402290322446883764410385489,125,9437172⟩),PP77Packing.unpack 138 0x13a6ea1f081af121389e37138023ea012198e11f0f842190209d459908b2885009c3e02c3e120a438aa936b0f81086428aa9427516480142098124a530)
private def box6 : Box := ((71,⟨[37, 126943, 786431, 1048573, 4194271, 6152191, 9043967],[1],696898326509075972532082678991406211564941,140,9043968⟩),PP77Packing.unpack 129 0x1393486e8f87c5140f809470fa50a8b34883f0f860f801f0809cf61f50013a3e400462711f139005808912d4052105599c10a903e94840502421394a)
private def box7 : Box := ((71,⟨[23, 37, 126943, 786431, 4194271, 6152191, 6291437],[1],10633824047797381608920477388134984901,124,6291438⟩),PP77Packing.unpack 120 0x4dc5e2730c013a0032027461e8b031388f87d1120d00b024401fea49c475d2aa0dc0c0c920b003e42112401f2409520fd24fb19141010)
private def box8 : Box := ((72,⟨[23, 37, 126943, 786431, 1048573, 4194271, 6152191],[1, 1],5316912869001649619543470785597407487,123,6152192⟩),PP77Packing.unpack 99 0x4dc03fc07fc0bfc0ffd61f47d3741f508a07d248fa3e8f9a4197992425400300fa4e1f004e07c000089381f040670441260a4d2486bc8)
private def box9 : Box := ((75,⟨[23, 37, 751, 126943, 131071, 524287, 786431],[1, 1],10141220229174067944922198025733,104,786432⟩),PP77Packing.unpack 152 0x2c5eb21f511f260604845226e93851f300f98120a431001fe3f098a42a484a89c8105913ac3e40522a3e18103fb02505a4b54670625a3e49389243e010549d2d695229464a0c0)
private def box10 : Box := ((78,⟨[23, 37, 751, 126943],[1, 1, 1],562956894408177,50,126944⟩),PP77Packing.unpack 101 0x3e1f2693a3e6642048189c102eac0934116ab93ac32831387c3eb12486b1c6a138a1664a08ab5ac14c6001fe43210e)
private def box11 : Box := ((78,⟨[37, 751, 3967, 94207],[1, 1, 1],72058285235531817,57,94208⟩),PP77Packing.unpack 99 0x2728f8dcc442607c00fa86108923e1f0f90922d1f34860293459586228944a00ff35a3eb02124acd226c857b03022)
private def box12 : Box := ((74,⟨[37, 6007, 11903, 94207, 131071, 1048573],[1, 1],79228216562834233327347622881,97,1048574⟩),PP77Packing.unpack 139 0x49d4ec9801f1b8b164f97a878c0274000bc5e810008f80187c90c8510c998713892428cc8e60a60272110a40a904f900561248a661309092b8d68944)
private def box13 : Box := ((76,⟨[37, 6007, 11903, 94207, 131071],[1, 1],75558131444195333398197,77,131072⟩),PP77Packing.unpack 159 0x5ea4a49d3747c9224e3f0209c10025e8000c7e480001992f01381a4eb00f80048b03e02914856a003fc4e74303eb0c2b02ab39484288b0f93227320400f92484920421245908552)
private def box14 : Box := ((75,⟨[23, 31, 56827, 131071, 144167],[1],590297727723331497297,70,144168⟩),PP77Packing.unpack 100 0x178dd529940dc49c893a6e488fa47cc0ccc1f4108548490d4261b49d2c22cf622140280c4642431331800640)
private def box15 : Box := ((76,⟨[23, 31, 6007, 56827, 131071],[1, 1],73787727783072110211,67,131072⟩),PP77Packing.unpack 149 0x13a3e9389d27139e98ca151f282682d48824c920121925124353248708003fd1f138bd490f105e9b90941f02640e009c06ab0344218100f89c2a8c032a7114c0c11f2186)
private def box16 : Box := ((77,⟨[23, 31, 6007, 56827],[1, 1],562959981865341,50,56828⟩),PP77Packing.unpack 149 0x23a4e8fa13ac82022708600940fa3e900275a0f802f0f913980808938bca8b42440f98968f95c6804272504c1f28465078207c3e04212111f00f8001fe643587d040c14d68f910182)
private def box17 : Box := ((77,⟨[23, 6007, 14207, 63487],[1, 1],288236042793098937,59,63488⟩),PP77Packing.unpack 149 0x49c4e1f139092400facaa3178417e0f980104422330440f8656061787c584088285e274b0200a0b30209c3e8f98a29a400f89cc916067152109530047c4e484ad4023c8a)
private def box18 : Box := ((77,⟨[31, 6007, 14207, 94207],[1, 1],576475046507770929,60,94208⟩),PP77Packing.unpack 134 0x1387c4e91f40001f0f9ad1984242a09c3e2f3093606688f8bc5e108080894d27063e4992a124acc087004347c4e2fd26903e18020209c080452486504)
private def box19 : Box := ((78,⟨[23, 31, 6007, 14207],[1, 1],140742472105881,48,14208⟩),PP77Packing.unpack 139 0x14f1789c30093998247c3e49909d084922c90a922ac1807d1f321c1f595d14cc81f0033587c916800a288645098400ff01ff0f87d49909095243800bfc3e1f001679144)
private def box20 : Box := ((78,⟨[31, 6007, 10211],[1, 1],4398081113331,43,10212⟩),PP77Packing.unpack 93 0x9c4e0450c9082f1398430802f47ca219986c4518aba4903e2144e40cd611566040a4604900f99038)
private def box21 : Box := ((75,⟨[31, 751, 6143, 10211, 131071, 1048573],[1],154742669260319009338723509,88,1048574⟩),PP77Packing.unpack 97 0x1370fad4e94424a1570a3203f0f8793864219300c1486b21f080548009405e55408b2884a2412a52288)
private def box22 : Box := ((77,⟨[31, 751, 6143, 10211, 131071],[1],147574531539834622233,68,131072⟩),PP77Packing.unpack 154 0x5e49241f91d54840c3e4902889383f1381f21842199244506501f0984e8d65141119a8aa065452a20e154926007d512a1516b0932824d600ff33521aa9003e400c2b310)
private def box23 : Box := ((75,⟨[23, 751, 14207, 36857, 131071, 253951],[],77371283193186445330765519,87,253952⟩),PP77Packing.unpack 96 0x139a942ccd1f0f844e5044a910aacc0819938207d27139909315350254a903e109240f86224991484a900)
private def box24 : Box := ((73,⟨[31, 751, 6143, 56827, 94207, 131071, 1048573],[1],81129670343174181472349271293091,107,1048574⟩),PP77Packing.unpack 138 0x570faa90952147cc03e1f478829085499470f987c3828d6116270223530552148d14611601473d9520a5523e1f0f8043eb322903009460a51280038c00)
private def box25 : Box := ((76,⟨[31, 751, 6143, 56827, 94207],[1],590302235173611044577,70,94208⟩),PP77Packing.unpack 152 0x6e09c9e91f0f87cc11f04a43184d45212007fac9844470faacd121248a66129247c49c26510c2a64008612417893806000ba084294a01f13a08007cc90c24587c84e20608)
private def box26 : Box := ((77,⟨[23, 31, 751, 14207, 36857],[],72058456173339409,57,36858⟩),PP77Packing.unpack 145 0x4e507c03fc3eb3d148b28f9a462726a8486a45caa4855152a551451f35982905ab33210c52b3021249807ccac8a8c248743e19212568c9a2093526325661215522)
private def box27 : Box := ((77,⟨[23, 31, 751, 6143, 56827],[1],144118286422378953,58,56828⟩),PP77Packing.unpack 121 0x11c4e6b0fa32b00434049003fc95254942f5865450fea30fa21950f8155524249889c19ac2060270f990d1514ca842292484c08410a4)
private def box28 : Box := ((77,⟨[23, 751, 6143, 14207, 63487],[1],73788698860739308821,67,63488⟩),PP77Packing.unpack 105 0x270f89cc504e1f352892193d4493240ac848492a51926485529807f1f4dccdc47c9828a40003e0021409010271100)
private def box29 : Box := ((73,⟨[23, 751, 49141, 131071, 440431, 524287],[1],19807046566748756020787413161,95,524288⟩),PP77Packing.unpack 151 0xfc4f9f9245a3892525e371b92007c00201048c218f807c51025e6064044160938dca2a1a0c90c9115a2280b154c840fa8b1f242512a0dc20b1386a2ca8604291302)
private def box30 : Box := ((73,⟨[23, 751, 49141, 131071, 880861],[1],75557944716414233801493,77,880862⟩),PP77Packing.unpack 141 0x59266664252249090d2749c7e6881f22c342ca02447d433100c8482717a179084290037590d1587c01668244012446693866071089390843282aa4034)
private def box31 : Box := ((74,⟨[23, 751, 27527, 49141, 131071, 524287],[1],1237943221169474916579929937,91,524288⟩),PP77Packing.unpack 163 0x17acc30c9a95240ae32a6192203e1f161f0953045499030ad9992945855484cc95a124e24a9998498121f0a107d2c3e1f47d4d203b0f849044c3e1f302484008195995210e21512)
private def box32 : Box := ((73,⟨[37, 751, 49141, 131071, 141307, 253951],[1],4951767504948407949010531479,93,253952⟩),PP77Packing.unpack 103 0x3e1f47cd49090c14cc107c8a4909530347c088a90f87c3e1243330090c2490d425519330e2491232554924926)
private def box33 : Box := ((75,⟨[31, 37, 751, 35327, 49141, 131071],[1],151117616168690790636939,78,131072⟩),PP77Packing.unpack 143 0x9c5e1f0947c9810a3302007fed27d22d0aa486b508a8c22d1f3324a2a1391f03e6b5ac3e02a90d548287d15024e41953a42056b0aa911091665665484d481e5890)
private def box34 : Box := ((77,⟨[23, 751, 24571, 27527],[1],9007491601426911,54,27528⟩),PP77Packing.unpack 122 0x27321248370f9900a1787c90864cc44a98104e01fe8f866549261044924587cd1f02124553a68272a95200ff817f8293249090a242430fa2214)
private def box35 : Box := ((78,⟨[23, 31, 751, 6143, 14207],[1],36030205627654773,56,14208⟩),PP77Packing.unpack 118 0x9e27313a93273c43088911f3123f8294110f9242424a22927007f9ac87c3eb5308444929664acc08b053308b0989c00ff817f903e40fa08230)
private def box36 : Box := ((78,⟨[23, 31, 37, 751, 24571],[1, 1],1125977353162713,51,24572⟩),PP77Packing.unpack 102 0x4bc03fc4e375a86a61223249348e99819920401ff0f922ccaa0a044ae42c3e1fd99ac912308485228c210911f32525a4)
private def box37 : Box := ((75,⟨[23, 31, 751, 7103, 131071, 2096893],[1, 1],2417852464818301617204771,82,2096894⟩),PP77Packing.unpack 149 0xbe9387c2111d0d6604ca89223eb205127a19f87c86028620f84502a141f005e27151f24522a5212ab08b24209cc909142493949a3657649c945228cc00f9145210a)
private def box38 : Box := ((76,⟨[23, 31, 751, 7103, 8191, 131071, 786431],[1],2475881317937577601551698229,92,786432⟩),PP77Packing.unpack 132 0x14f1390084e08e2f3207184904e938640903e80921840c03faa842242027e93f0f8a54d149a8452272401484a0f95110f8a080011f2a4d9c7094)
private def box39 : Box := ((76,⟨[23, 751, 7103, 8191, 253951, 524287],[1, 1],309486110493160667130270849,89,524288⟩),PP77Packing.unpack 102 0x3e1f2447c5e148facaa3212b152192204971fcfc4fd4e52a2a91270f89f9800100992512a4c8028a291f00c7c4620a)
private def box40 : Box := ((76,⟨[23, 751, 7103, 8191, 507901],[1, 1],1180595746798922916477,71,507902⟩),PP77Packing.unpack 80 0x7c3e9ba6e4d9509c880001271f84514d01f0c02b0bc4e49087000ab0515543099a9104a)
private def box41 : Box := ((76,⟨[23, 31, 751, 7103, 524221],[1, 1],4611702983954455197,63,524222⟩),PP77Packing.unpack 137 0xbc5e475819aa8103e183e1533146a424352049329213c4f8084aa3b109f8bc84842b0f91213802aa30f882090436002f1690353322148884c2510)
private def box42 : Box := ((77,⟨[23, 31, 751, 7103, 8191, 131071],[1, 1],9444749703168787604577,74,131072⟩),PP77Packing.unpack 150 0x2f55c8190c0cc08b249214b24296649204d32482e09acd108a007fa9ea401ff5d41f13ad48a4a8014124a0fa4eb0f9811199092213802c982a2287d4904ba6c84c02a8)
private def box43 : Box := ((77,⟨[23, 751, 7103, 8191, 253951],[1, 1],590299035629646867327,70,253952⟩),PP77Packing.unpack 149 0x4dca6e0bd54893a3e23e004c249900447c00179823e512449c0081a5e10d00a0bd56a1f210a12732411f53055208fac3e52092b2281f05240a0d2f52a055006561248803fc07fce)
private def box44 : Box := ((77,⟨[23, 31, 751, 7103, 196583],[1],576463239546373677,60,196584⟩),PP77Packing.unpack 103 0x8e3703e0482755225e27448b104cd326481089010c05248a92f264883e284a5207c95321020bc9248060010)
private def box45 : Box := ((77,⟨[23, 31, 751, 7103, 262111],[1, 1],2305855890602028927,62,262112⟩),PP77Packing.unpack 93 0x1b8fc3e4808f986048a1f059a220882747c2882f30c092aa430a0f81341007f89d52cc2509cc2802542a04)
private def box46 : Box := ((77,⟨[23, 31, 7103, 8191, 288383],[1],9223426768152422757,64,288384⟩),PP77Packing.unpack 81 0x6e271791430c003f898a278897e9a0d6424272cc0c90914d492424866b218a04028)
private def box47 : Box := ((77,⟨[23, 31, 9011, 113647],[1],562956546096591,50,113648⟩),PP77Packing.unpack 133 0x127cfc4eb47d48847c49c3e1240866108425100a4dd52a179107c248674843254904e0222266640a24559084a460430909849223ea4587c8a0184)
private def box48 : Box := ((77,⟨[23, 31, 7103, 9011, 131071],[1],4611745420043528289,63,131072⟩),PP77Packing.unpack 126 0x939924461f099450509c4e645511f13acd10d1f2410610219254a081f0fa3f89324219990c851ad0494424c03e0124a0c8230fa20686124)
private def box49 : Box := ((78,⟨[23, 31, 7103, 9011],[1],35185093728159,46,9012⟩),PP77Packing.unpack 165 0x15c6e8d040fad1399b01204d507e4127178492507c3e40842544bd41ba0c84030a08a7292a1127035456c990225127300fa3e07c01103e432100503e2a223e430c921245321003fc07fc8484)
private def box50 : Box := ((78,⟨[23, 31, 751, 7103, 8191],[1, 1],72058271495363487,57,8192⟩),PP77Packing.unpack 147 0x570f8a7001fe1f49c90e0c2450c992f461127220fac04ea008ed064212807fc0bfc0ffc13fcd666978bc4ea715094b0faa38a0fac9a1209043040b41513941f202242627283ea000447c856)
private def box51 : Box := ((78,⟨[31, 751, 7103, 8831],[1],1125920452769043,51,8832⟩),PP77Packing.unpack 142 0x8e270d20209c50c1660499787f1f09320aa2cc09cc7f0420a24e1f088c3aba60b308433482b2713849b0f9224114a1387f1a84998e324ef019e958864e08444)
private def box52 : Box := ((73,⟨[37, 751, 35323, 253951, 524287, 786431, 1048447],[1],83076796754606862067193541011445339,117,1048448⟩),PP77Packing.unpack 165 0x11c5e68f94649204109c002a41f987d1f2a1880a80693ec5807c4e2002482210469481f464c21424e9b90cc8560a1f30f82a36007c842712a8f52926261f30a2023ea28482c9a9b49292)
private def box53 : Box := ((71,⟨[37, 751, 253951, 1048573, 2096893, 4521343],[1, 1],162259306973721834519091454955387,108,4521344⟩),PP77Packing.unpack 162 0x25e1f587cc207c87c10a065043e104b023717ae4e411228026e1f0819323eb047c8640520bd642441344608f82f0820d87f1f5003e8f81f0098590c03e222d2f302a096037462585440a884)
private def box54 : Box := ((74,⟨[37, 751, 35323, 253951, 524287, 1048447],[1, 1],316913232392696353782570401007,99,1048448⟩),PP77Packing.unpack 128 0xd271b8007faf1f0f9084928ca344844e64448b090d2793aa90a3e8f806045300d690cc99248021387c901664a2892519115ab30905aa9214aa4)
private def box55 : Box := ((75,⟨[37, 751, 8191, 35323, 253951, 524287],[1, 1],2475886989546038887834133871,92,524288⟩),PP77Packing.unpack 107 0xbd807fa5e373138a488f86b014028a014138dc932192441f0f99024829324849095219082090f9a862a2495c2c4195801ff)
private def box56 : Box := ((76,⟨[37, 751, 8191, 35323, 253951],[1, 1],4722388671750470425233,73,253952⟩),PP77Packing.unpack 81 0xbf54926230f87c8a080f88f9a4e5004810d9aac2130f99c54008bd4c7c047d1f219211028007fa)
private def box57 : Box := ((76,⟨[31, 37, 751, 35323, 262111],[1, 1],18446833010413311633,65,262112⟩),PP77Packing.unpack 69 0x9ccc82c807d2f549c3340207cda2240590f80bd1d4c7c3280cc4100f8a0286)
private def box58 : Box := ((76,⟨[31, 37, 751, 8191, 35323, 131071],[1, 1],75557939812976452867983,77,131072⟩),PP77Packing.unpack 65 0x12fc7d472023e00028df273484c090140388b29492912ab22a4e1f44088)
private def box59 : Box := ((76,⟨[37, 751, 8191, 8831, 63487, 131071],[1, 1],38686151026379355198870627,86,131072⟩),PP77Packing.unpack 114 0x24e2727126a5281c1f0fa3589c8651f2284c3012602a2492111f47cca988903e8f94654e24e3e2c0a21f110a0ccf2285242a434a4)
private def box60 : Box := ((77,⟨[31, 37, 751, 8191, 35323],[1, 1],576465730886133873,60,35324⟩),PP77Packing.unpack 165 0x3f00ff0f89cd4ca8640903e22430911f3081294c2a142732093a3e4c013f03e1030304bc2064201845a12a003fe05fe1f47c4e71910430f90c433cbd37598115489192088181a4533014911928)
private def box61 : Box := ((76,⟨[31, 37, 8191, 9011, 35327, 131071],[1],302232443788389230140029,79,131072⟩),PP77Packing.unpack 103 0x12f292752a26e484e34aa1a47cec20144e178a94d29911249842061f2484892717e9289584507d56501272a32284e)
private def box62 : Box := ((76,⟨[31, 37, 8191, 9011, 141307],[1],9223407312614185359,64,141308⟩),PP77Packing.unpack 97 0x1ba5eb2051090a9911c2f324827500409d3f0f8421981207cc8004c9413330210c807c10103e482e8a2)
private def box63 : Box := ((76,⟨[31, 8191, 9011, 40847, 131071],[1],9444799997111416108137,74,131072⟩),PP77Packing.unpack 153 0x3f3514a3266084dc34447cd7a007c3e1f4442533084cb50987c3e0181081f2a4c34c884e1a0d2986411249c70bc3465403ea8d6b024283e1087a4412961f27484a855444)
private def box64 : Box := ((75,⟨[37, 9011, 45631, 131071, 262111],[1, 1],1208932890211343967576201,81,262112⟩),PP77Packing.unpack 119 0x23eb2435522e9a161f0f8dc12704002713990d9085019587c8502c021f330fa9b0c14c82166b89c4a245927126a2989c6668924912)
private def box65 : Box := ((71,⟨[37, 63487, 94207, 131071, 524287, 1048447, 3460217],[1],42535309832326519831847274126885223689,126,3460218⟩),PP77Packing.unpack 77 0x12f17a49c402f0f89b87c03e811f047d4a00d0914523e01469443d094bd087cd6640900856)
private def box66 : Box := ((72,⟨[37, 63487, 94207, 131071, 524287, 576703, 1048447],[1, 1],21267661062498855678634448530942211853,125,1048448⟩),PP77Packing.unpack 138 0x3717a3e8fa01609399661e3e2720090502f33094ae03e27285900a251883e49c4c46097a9225e4892f04e963e0481140a204003fd1f1387c8945308492144ac3026)
private def box67 : Box := ((73,⟨[37, 8191, 63487, 94207, 131071, 524287, 576703],[1, 1],166153760526691503589303768256237709,118,576704⟩),PP77Packing.unpack 103 0x49c7e41f8fcca0946060664900c03023e1f48042708b0002007fa3e64e05e2f3445514d512246620c82168f9a51094)
private def box68 : Box := ((74,⟨[37, 8191, 9011, 63487, 94207, 131071, 524287],[1, 1],2596157009944489865395561070008233,112,524288⟩),PP77Packing.unpack 110 0x4e1f209c3e92289994a54d08649ad302007fad2f49cc4e1843084264229530425e144c8492449c4e810080582ad6b0c15604)
private def box69 : Box := ((76,⟨[37, 8191, 9011, 63487, 94207],[1, 1],37779417020289822037929,76,94208⟩),PP77Packing.unpack 161 0x19787c3e84e97a4e1f00107c04002844470f94441f16b022a54bc84a094709c4e43e8140212800ff3346a8fa581311487c3e51248a4011f244610c3e1f0f82ca01610300f9a9a14559988248aa4)
private def box70 : Box := ((73,⟨[37, 94207, 108131, 131071, 253951, 262111],[1],2535311247126329008588563103629,102,262112⟩),PP77Packing.unpack 169 0x3271389d12806f8d502704eb24218081120520fa8e9f9829491f0224111f226e6060002748ac9d259910428c251999081b2484ec1f2132a45d115240f87d40f992290d02f4215d2a40f953850)
private def box71 : Box := ((76,⟨[31, 37, 8191, 94207, 108131],[1],73788403722007509939,67,108132⟩),PP77Packing.unpack 78 0x47c4ea6a4c0d1f47d60a07c8886408aa5488f807fac3e5512a6828342d61f294900c21115524)
private def box72 : Box := ((77,⟨[37, 8191, 9011, 45631],[1, 1],288235360631106711,59,45632⟩),PP77Packing.unpack 160 0x64e273350d470c883e190a11f302186524909154a21c4866612a04841787c9848b0f87d549466132a144ac89249c4c262ac84207c3553090a999924d6114810a003fc90958ae)
private def box73 : Box := ((77,⟨[23, 37, 8191, 9011, 63487],[1, 1],9223588390105468881,64,63488⟩),PP77Packing.unpack 159 0x49c03fc4e2704e719243101938829885284e2f2a490cca98191153350f9ec416a139807ccc92612209260187ca9807d6480bc581f428b0c05240444a507c129a9a145a9215240f852)
private def box74 : Box := ((77,⟨[31, 37, 8191, 9011, 35327],[1],2305868146183284099,62,35328⟩),PP77Packing.unpack 147 0x5709003fc07fccaa2507c3e8a905e2424905e370143ea687ca2a148a92a40c876c3e1f207c52482924c08490e3325549c4982223e649a86587cc922c22869167a044aa4)
private def box75 : Box := ((77,⟨[31, 37, 8191, 9011, 94207],[1, 1],18447271530061027977,65,94208⟩),PP77Packing.unpack 123 0x978bcc98292417924e33148927d383e8f931f47d484408207c92614a811841200ff47cca58543587ccd642a50604c085294a8faf4a8569524c8a)
private def box76 : Box := ((77,⟨[31, 8191, 9011, 40847],[1],72058655210621847,57,40848⟩),PP77Packing.unpack 98 0x1fac3081f241007f93240c3e1f44848494613a4eb30207c3e6510c0587c09410d68f90ad9a043d044d40916124)
private def box77 : Box := ((74,⟨[31, 751, 16381, 94207, 131071, 3636991],[1, 1],39614090295777857687289781611,96,3636992⟩),PP77Packing.unpack 160 0x1373023a99027849c92111f0f98120488347c9a043e274422541a3e420a1f4a8599088f9a4eb0f880c863623e04cbcc03e27300f808903e08c16a1284e912082544a91f44824e492109c8)
private def box78 : Box := ((74,⟨[31, 751, 14207, 16381, 94207, 4194271],[1, 1],4951761467870471464410070347,93,4194272⟩),PP77Packing.unpack 152 0x19398a11c3330fa92448880f90f810c3e939080042483f24241614420487d7842cc4e40d1f03e816601a210c4e1900087cc003e1f4a270864052b3521424b2116a0270a0)
private def box79 : Box := ((73,⟨[751, 16381, 94207, 253951, 524287, 909247],[1, 1],324518939064305717238044003540619,109,909248⟩),PP77Packing.unpack 103 0x63e3f512724c17519547cd5420445544e8c003e09270f80a4547c6e270d0c8f990282007c20a43456c24e5a583e124e44)
private def box80 : Box := ((74,⟨[751, 14207, 16381, 94207, 253951, 524287],[1, 1],5070613999591520593195128670539,103,524288⟩),PP77Packing.unpack 100 0x13a4e4861f514c447c3eb20a141f02488a17a3e046e84e1f0f80909d2001389d010047d0814cd6a8912492292007fa9a524)
private def box81 : Box := ((75,⟨[751, 14207, 16381, 94207, 253951],[1, 1],9671447126462263213078197,84,253952⟩),PP77Packing.unpack 125 0x1baf446612724e224921209d2f51c17a8a06450585200862f22914852284e1f151c8f9032a8587f49cb451e90d245521e4691582939007fa922)
private def box82 : Box := ((75,⟨[31, 751, 16381, 94207, 170483],[1],4722377187888486024411,73,170484⟩),PP77Packing.unpack 95 0x13a8e43e4340a48a90fd27328330a248b3c1248a4a2b30852ca321154a9241799916552076100a290)
private def box83 : Box := ((72,⟨[751, 16381, 131071, 524287, 681931, 730111],[1],324518718802267088811160493488557,109,730112⟩),PP77Packing.unpack 138 0x1932484998121a3e2759829829261b2a60290cd270f848122c3e40300fa5552a1242b5840fa922cc410af1f47c08275245ac851219aa810a02490924)
private def box84 : Box := ((74,⟨[23, 31, 751, 16381, 131071, 170483, 524287],[1],79228427530168183838234828883,97,524288⟩),PP77Packing.unpack 141 0x5e652ccca914c0a528f810cc24c3e62d16a94b0f86a4cf12124282601f00ffd934b0f998144a4aa42a9272441843533508554944995ac932226644424ae0e)
private def box85 : Box := ((72,⟨[23, 16381, 131071, 253951, 288383, 524287, 909247],[1],1329228933503182539962228031806931471,121,909248⟩),PP77Packing.unpack 67 0x272a1f5026484866507c3e51c756a460b35a3e23213a5151186aa492a444)
private def box86 : Box := ((73,⟨[23, 751, 14207, 131071, 253951, 393143, 524287],[1],1298077757440565900412155219430141,111,524288⟩),PP77Packing.unpack 140 0x23eb092aa6061f2430fa24e454891f352a60a8d68909347c4e00b30229089c90c842054924a54bd4c9cd5491380247d23e64994a4516606498a4482684a528)
private def box87 : Box := ((72,⟨[751, 14207, 16381, 131071, 507901, 524287, 565247],[1],2658460071913888310640886022353905333,122,565248⟩),PP77Packing.unpack 163 0x7cc53089389781f47cd404e4288541270f9a1405e4207cc8433330c042909693ad03714223e1f0016000426512ba491426a14a968fac21f5599204559902850fac2640910b59d5354c0)
private def box88 : Box := ((74,⟨[23, 14207, 16381, 131071, 253951, 288383],[1],39614228329497996294535975473,96,288384⟩),PP77Packing.unpack 162 0x12f303e8914903e6608ee2482f30589cc7d07c921894840e0fa3e8fa34484d4c09e11f31192424c82848200ff0faac0d66a94cc58ca86664a32aaa4362a1291f52543348e533381424924)
private def box89 : Box := ((75,⟨[31, 751, 14207, 16381, 131071, 141311],[1],77371565145789709409142777,87,141312⟩),PP77Packing.unpack 135 0x2f524ca928261f3205010f81240f9921952a48449c5ea93e3e6069107e8f9a0880f812290c81049c3e42624522e4661f3020b305220950fe3129524b58)
private def box90 : Box := ((75,⟨[23, 14207, 16381, 131071, 186247],[1, 1],302233192372767909289221,79,186248⟩),PP77Packing.unpack 125 0x1389d2748f989168c41f21229214247c4e9644e2703020bc3e450860b32226a0508f9a88c92963893251449201f30f89c0009242aa0a4a9810)
private def box91 : Box := ((75,⟨[23, 751, 14207, 16381, 131071, 253951],[1, 1],309487232001744158468389443,89,253952⟩),PP77Packing.unpack 106 0x49c03fc4e1f0fac9252992a44b4bf2703e3720001a1914800b08a1f08226601ff0587c0bfcd683e281e87f6008a219a9326a22613b2)
private def box92 : Box := ((76,⟨[31, 751, 14207, 16381, 94207],[1, 1],1180601221969317543957,71,94208⟩),PP77Packing.unpack 105 0x1f91c5e4a87c902148f80049207f2401fe03fe6a930405fe2f14c443222403ff13e8939993240326582d601f00980187d42488328)
private def box93 : Box := ((76,⟨[23, 31, 751, 14207, 16381, 131071],[1, 1],37779351890931986534883,76,131072⟩),PP77Packing.unpack 105 0x26e01fe9fac4e01553054b47d27d20604248298552f1f47d422711f0512849213a89001ff052017f81ffa3e4d610935409c4a4900a3e04)
private def box94 : Box := ((76,⟨[23, 751, 14207, 16381, 95231],[1],295150339180475689791,69,95232⟩),PP77Packing.unpack 72 0x6e68f8bc26530300fa928cc090351fc1f5995142a6995522282134492424894)
private def box95 : Box := ((76,⟨[23, 751, 14207, 16381, 63487],[1, 1],590297579051491429821,70,63488⟩),PP77Packing.unpack 50 0x27d13a3e604800693a50aac3e04384e07c002484c0984)
private def box96 : Box := ((77,⟨[31, 751, 8191, 14207, 35327],[1],73790775338766923949,67,35328⟩),PP77Packing.unpack 154 0x9c4e2749d627314c2602f178146b1393292028b413e4e1a84532446a7100505a3e8f9c488081483e6b51544c8f81f309091208aa54904e27314911ad549294a10141f05a61f4216)
private def box97 : Box := ((78,⟨[23, 37, 751, 8191, 11903],[1, 1],144124724253470949,58,11904⟩),PP77Packing.unpack 153 0x5e4e6492213a4e498f82c9093229090003e6370531f23e305989d002c04e4535618108a4c1560907c0311a561f25411959251d41917bc9c3e1086064e148221f522c208a)
private def box98 : Box := ((78,⟨[31, 37, 751, 8191, 8831],[1, 1],144120512681693181,58,8832⟩),PP77Packing.unpack 146 0x13752400ff17a4e2f0fa8aa49900328c3e1f00c02458b49d1283492522447c3e6040d5421229403fea2912d5566154523e2209d27317490a35ad6644729154911008274a2922)
private def box99 : Box := ((78,⟨[23, 31, 751, 8191, 14207],[1, 1],144126687756529503,58,14208⟩),PP77Packing.unpack 135 0x64eab9cbce082801fe2f24c924241190a3e8001ff02ff03ff49c3e89254819228273528f5124326484094404eb283e101399592224914922ad10804ad5a2a027fa5a90)
private def box100 : Box := ((78,⟨[23, 751, 8191, 13763],[1, 1],4503948765813117,53,13764⟩),PP77Packing.unpack 132 0xc4f9389c3e852504209c2007d1f285e84e008a3019849242417a99330d22490ac9092aa24e492ba1240faa24c98942c924305302447d01095584)
private def box101 : Box := ((79,⟨[23, 31, 37, 751, 6143],[1, 1],281505794655429,49,6144⟩),PP77Packing.unpack 168 0x27e2f401fe66b2128207ccc219214a6651c29107c914c9acaa2529ac2150c14179a9a24a0987cc5219949103e548492a60507c3ea1f5934113903ea01030842888f9249350524900a007fc0bfcc0a)
private def box102 : Box := ((79,⟨[23, 31, 37, 751, 8191],[1, 1, 1],1126069004080719,51,8192⟩),PP77Packing.unpack 166 0x4fc03fcae3f1449c9303160a4d8aa1c62f0300219885007fc0bfc0ffc13fd66b0fa854092a441f44a9295689202ffac948fe16a3ea554a0a50f8525c0dfe0ffe11feb3587c4e543e6b1c4929499a99212a42899a4890900c12)
private def box103 : Box := ((79,⟨[23, 31, 751, 7103],[1, 1],8797249602657,44,7104⟩),PP77Packing.unpack 148 0x2f00ff01ff02ff47d270f903e1990a006e6510179949430f92286544656459810843e1f49c09d8416b0f90a28d51321101f2a4c3f8e11380849260040cc9254d1092121212a4)
private def box104 : Box := ((79,⟨[23, 31, 37, 6007],[1, 1, 1],1099627958313,41,6008⟩),PP77Packing.unpack 121 0x4bc03fc3fb01ff0f89d5284280c3e4a24a3021f20104e8f81f20404e8f89c22d601218111f262703e07cd20081a098b21e1660431121534604805fe4a)
private def box105 : Box := ((79,⟨[31, 37, 751, 8831],[1, 1],17594983845891,45,8832⟩),PP77Packing.unpack 108 0x4e97987cc0c9212440bc3e07c3e424a3c84421aa87d42b0825a9843ebc48648424926907d4a53d2a82441f22009d412a4)
private def box106 : Box := ((80,⟨[23, 31, 37, 751],[1, 1, 1],137476377009,38,752⟩),PP77Packing.unpack 97 0x33f13807f80ff9989c3e1f3559810334242824d6109098292299249243587cc8a4a021242a4c05fe07fe09fe0bfe0dfe271492a114e)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private theorem facts :
  ((((((rowGood true box0 [] ∧ (rowGood true box1 [] ∧ rowGood true box2 [box1,box0])) ∧ (rowGood true box3 [] ∧ (rowGood true box4 [] ∧ rowGood true box5 []))) ∧ ((rowGood true box6 [] ∧ (rowGood true box7 [box3] ∧ rowGood true box8 [box7,box6,box5,box4])) ∧ ((rowGood true box9 [box8] ∧ rowGood true box10 [box9]) ∧ (rowGood true box11 [box2] ∧ rowGood true box12 [])))) ∧ (((rowGood true box13 [box12] ∧ (rowGood true box14 [] ∧ rowGood true box15 [box14])) ∧ (rowGood true box16 [box15] ∧ (rowGood true box17 [] ∧ rowGood true box18 []))) ∧ ((rowGood true box19 [box16,box17,box18] ∧ (rowGood true box20 [] ∧ rowGood true box21 [])) ∧ ((rowGood true box22 [box21] ∧ rowGood true box23 []) ∧ (rowGood true box24 [] ∧ rowGood true box25 [box24]))))) ∧ ((((rowGood true box26 [box23] ∧ (rowGood true box27 [box25] ∧ rowGood true box28 [])) ∧ (rowGood true box29 [] ∧ (rowGood true box30 [] ∧ rowGood true box31 []))) ∧ ((rowGood true box32 [] ∧ (rowGood true box33 [box32] ∧ rowGood true box34 [box29,box30,box31])) ∧ ((rowGood true box35 [box26,box27,box28] ∧ rowGood true box36 [box34,box33]) ∧ (rowGood true box37 [] ∧ rowGood true box38 [])))) ∧ (((rowGood true box39 [] ∧ (rowGood true box40 [] ∧ rowGood true box41 [])) ∧ ((rowGood true box42 [box38,box37] ∧ rowGood true box43 [box40,box39]) ∧ (rowGood true box44 [] ∧ rowGood true box45 [box41]))) ∧ ((rowGood true box46 [] ∧ (rowGood true box47 [] ∧ rowGood true box48 [])) ∧ ((rowGood true box49 [box47,box48] ∧ rowGood true box50 [box42,box44,box43,box45,box46]) ∧ (rowGood true box51 [] ∧ rowGood true box52 [])))))) ∧ (((((rowGood true box53 [] ∧ (rowGood true box54 [box53] ∧ rowGood true box55 [box52,box54])) ∧ (rowGood true box56 [box55] ∧ (rowGood true box57 [] ∧ rowGood true box58 []))) ∧ ((rowGood true box59 [] ∧ (rowGood true box60 [box58,box56,box57] ∧ rowGood true box61 [])) ∧ ((rowGood true box62 [] ∧ rowGood true box63 []) ∧ (rowGood true box64 [] ∧ rowGood true box65 [])))) ∧ (((rowGood true box66 [box65] ∧ (rowGood true box67 [box66] ∧ rowGood true box68 [box67])) ∧ ((rowGood true box69 [box68] ∧ rowGood true box70 []) ∧ (rowGood true box71 [box70] ∧ rowGood true box72 [box64]))) ∧ ((rowGood true box73 [box69] ∧ (rowGood true box74 [box61,box62] ∧ rowGood true box75 [box71])) ∧ ((rowGood true box76 [box63] ∧ rowGood true box77 []) ∧ (rowGood true box78 [] ∧ rowGood true box79 []))))) ∧ ((((rowGood true box80 [box79] ∧ (rowGood true box81 [box80] ∧ rowGood true box82 [])) ∧ (rowGood true box83 [] ∧ (rowGood true box84 [box83] ∧ rowGood true box85 []))) ∧ ((rowGood true box86 [] ∧ (rowGood true box87 [] ∧ rowGood true box88 [box85])) ∧ ((rowGood true box89 [] ∧ rowGood true box90 []) ∧ (rowGood true box91 [box88,box86,box87] ∧ rowGood true box92 [box77,box78,box82,box81])))) ∧ (((rowGood true box93 [box89,box84,box90,box91] ∧ (rowGood true box94 [] ∧ rowGood true box95 [])) ∧ ((rowGood true box96 [] ∧ rowGood true box97 []) ∧ (rowGood true box98 [box60,box59] ∧ rowGood true box99 [box95,box92,box94,box93,box96]))) ∧ ((rowGood true box100 [] ∧ (rowGood true box101 [box22,box35,box36] ∧ rowGood true box102 [box98,box74,box76,box72,box73,box75,box97,box100,box99])) ∧ ((rowGood true box103 [box50,box51,box49] ∧ rowGood true box104 [box20,box13,box19]) ∧ (rowGood true box105 [] ∧ rowGood true box106 [box11,box10,box104,box101,box103,box102,box105]))))))) :=
  ⟨⟨⟨⟨⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩,⟨⟨⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩,⟨⟨⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩,⟨⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩,⟨⟨(by decide +kernel),⟨(by decide +kernel),(by decide +kernel)⟩⟩,⟨⟨(by decide +kernel),(by decide +kernel)⟩,⟨(by decide +kernel),(by decide +kernel)⟩⟩⟩⟩⟩⟩⟩

private def ticket0 : Ticket true := giveRows box0 [] facts.1.1.1.1.1.1
private def ticket1 : Ticket true := giveRows box1 [] facts.1.1.1.1.1.2.1
private def ticket2 : Ticket true := giveRows box2 [ticket1,ticket0] facts.1.1.1.1.1.2.2
private def ticket3 : Ticket true := giveRows box3 [] facts.1.1.1.1.2.1
private def ticket4 : Ticket true := giveRows box4 [] facts.1.1.1.1.2.2.1
private def ticket5 : Ticket true := giveRows box5 [] facts.1.1.1.1.2.2.2
private def ticket6 : Ticket true := giveRows box6 [] facts.1.1.1.2.1.1
private def ticket7 : Ticket true := giveRows box7 [ticket3] facts.1.1.1.2.1.2.1
private def ticket8 : Ticket true := giveRows box8 [ticket7,ticket6,ticket5,ticket4] facts.1.1.1.2.1.2.2
private def ticket9 : Ticket true := giveRows box9 [ticket8] facts.1.1.1.2.2.1.1
private def ticket10 : Ticket true := giveRows box10 [ticket9] facts.1.1.1.2.2.1.2
private def ticket11 : Ticket true := giveRows box11 [ticket2] facts.1.1.1.2.2.2.1
private def ticket12 : Ticket true := giveRows box12 [] facts.1.1.1.2.2.2.2
private def ticket13 : Ticket true := giveRows box13 [ticket12] facts.1.1.2.1.1.1
private def ticket14 : Ticket true := giveRows box14 [] facts.1.1.2.1.1.2.1
private def ticket15 : Ticket true := giveRows box15 [ticket14] facts.1.1.2.1.1.2.2
private def ticket16 : Ticket true := giveRows box16 [ticket15] facts.1.1.2.1.2.1
private def ticket17 : Ticket true := giveRows box17 [] facts.1.1.2.1.2.2.1
private def ticket18 : Ticket true := giveRows box18 [] facts.1.1.2.1.2.2.2
private def ticket19 : Ticket true := giveRows box19 [ticket16,ticket17,ticket18] facts.1.1.2.2.1.1
private def ticket20 : Ticket true := giveRows box20 [] facts.1.1.2.2.1.2.1
private def ticket21 : Ticket true := giveRows box21 [] facts.1.1.2.2.1.2.2
private def ticket22 : Ticket true := giveRows box22 [ticket21] facts.1.1.2.2.2.1.1
private def ticket23 : Ticket true := giveRows box23 [] facts.1.1.2.2.2.1.2
private def ticket24 : Ticket true := giveRows box24 [] facts.1.1.2.2.2.2.1
private def ticket25 : Ticket true := giveRows box25 [ticket24] facts.1.1.2.2.2.2.2
private def ticket26 : Ticket true := giveRows box26 [ticket23] facts.1.2.1.1.1.1
private def ticket27 : Ticket true := giveRows box27 [ticket25] facts.1.2.1.1.1.2.1
private def ticket28 : Ticket true := giveRows box28 [] facts.1.2.1.1.1.2.2
private def ticket29 : Ticket true := giveRows box29 [] facts.1.2.1.1.2.1
private def ticket30 : Ticket true := giveRows box30 [] facts.1.2.1.1.2.2.1
private def ticket31 : Ticket true := giveRows box31 [] facts.1.2.1.1.2.2.2
private def ticket32 : Ticket true := giveRows box32 [] facts.1.2.1.2.1.1
private def ticket33 : Ticket true := giveRows box33 [ticket32] facts.1.2.1.2.1.2.1
private def ticket34 : Ticket true := giveRows box34 [ticket29,ticket30,ticket31] facts.1.2.1.2.1.2.2
private def ticket35 : Ticket true := giveRows box35 [ticket26,ticket27,ticket28] facts.1.2.1.2.2.1.1
private def ticket36 : Ticket true := giveRows box36 [ticket34,ticket33] facts.1.2.1.2.2.1.2
private def ticket37 : Ticket true := giveRows box37 [] facts.1.2.1.2.2.2.1
private def ticket38 : Ticket true := giveRows box38 [] facts.1.2.1.2.2.2.2
private def ticket39 : Ticket true := giveRows box39 [] facts.1.2.2.1.1.1
private def ticket40 : Ticket true := giveRows box40 [] facts.1.2.2.1.1.2.1
private def ticket41 : Ticket true := giveRows box41 [] facts.1.2.2.1.1.2.2
private def ticket42 : Ticket true := giveRows box42 [ticket38,ticket37] facts.1.2.2.1.2.1.1
private def ticket43 : Ticket true := giveRows box43 [ticket40,ticket39] facts.1.2.2.1.2.1.2
private def ticket44 : Ticket true := giveRows box44 [] facts.1.2.2.1.2.2.1
private def ticket45 : Ticket true := giveRows box45 [ticket41] facts.1.2.2.1.2.2.2
private def ticket46 : Ticket true := giveRows box46 [] facts.1.2.2.2.1.1
private def ticket47 : Ticket true := giveRows box47 [] facts.1.2.2.2.1.2.1
private def ticket48 : Ticket true := giveRows box48 [] facts.1.2.2.2.1.2.2
private def ticket49 : Ticket true := giveRows box49 [ticket47,ticket48] facts.1.2.2.2.2.1.1
private def ticket50 : Ticket true := giveRows box50 [ticket42,ticket44,ticket43,ticket45,ticket46] facts.1.2.2.2.2.1.2
private def ticket51 : Ticket true := giveRows box51 [] facts.1.2.2.2.2.2.1
private def ticket52 : Ticket true := giveRows box52 [] facts.1.2.2.2.2.2.2
private def ticket53 : Ticket true := giveRows box53 [] facts.2.1.1.1.1.1
private def ticket54 : Ticket true := giveRows box54 [ticket53] facts.2.1.1.1.1.2.1
private def ticket55 : Ticket true := giveRows box55 [ticket52,ticket54] facts.2.1.1.1.1.2.2
private def ticket56 : Ticket true := giveRows box56 [ticket55] facts.2.1.1.1.2.1
private def ticket57 : Ticket true := giveRows box57 [] facts.2.1.1.1.2.2.1
private def ticket58 : Ticket true := giveRows box58 [] facts.2.1.1.1.2.2.2
private def ticket59 : Ticket true := giveRows box59 [] facts.2.1.1.2.1.1
private def ticket60 : Ticket true := giveRows box60 [ticket58,ticket56,ticket57] facts.2.1.1.2.1.2.1
private def ticket61 : Ticket true := giveRows box61 [] facts.2.1.1.2.1.2.2
private def ticket62 : Ticket true := giveRows box62 [] facts.2.1.1.2.2.1.1
private def ticket63 : Ticket true := giveRows box63 [] facts.2.1.1.2.2.1.2
private def ticket64 : Ticket true := giveRows box64 [] facts.2.1.1.2.2.2.1
private def ticket65 : Ticket true := giveRows box65 [] facts.2.1.1.2.2.2.2
private def ticket66 : Ticket true := giveRows box66 [ticket65] facts.2.1.2.1.1.1
private def ticket67 : Ticket true := giveRows box67 [ticket66] facts.2.1.2.1.1.2.1
private def ticket68 : Ticket true := giveRows box68 [ticket67] facts.2.1.2.1.1.2.2
private def ticket69 : Ticket true := giveRows box69 [ticket68] facts.2.1.2.1.2.1.1
private def ticket70 : Ticket true := giveRows box70 [] facts.2.1.2.1.2.1.2
private def ticket71 : Ticket true := giveRows box71 [ticket70] facts.2.1.2.1.2.2.1
private def ticket72 : Ticket true := giveRows box72 [ticket64] facts.2.1.2.1.2.2.2
private def ticket73 : Ticket true := giveRows box73 [ticket69] facts.2.1.2.2.1.1
private def ticket74 : Ticket true := giveRows box74 [ticket61,ticket62] facts.2.1.2.2.1.2.1
private def ticket75 : Ticket true := giveRows box75 [ticket71] facts.2.1.2.2.1.2.2
private def ticket76 : Ticket true := giveRows box76 [ticket63] facts.2.1.2.2.2.1.1
private def ticket77 : Ticket true := giveRows box77 [] facts.2.1.2.2.2.1.2
private def ticket78 : Ticket true := giveRows box78 [] facts.2.1.2.2.2.2.1
private def ticket79 : Ticket true := giveRows box79 [] facts.2.1.2.2.2.2.2
private def ticket80 : Ticket true := giveRows box80 [ticket79] facts.2.2.1.1.1.1
private def ticket81 : Ticket true := giveRows box81 [ticket80] facts.2.2.1.1.1.2.1
private def ticket82 : Ticket true := giveRows box82 [] facts.2.2.1.1.1.2.2
private def ticket83 : Ticket true := giveRows box83 [] facts.2.2.1.1.2.1
private def ticket84 : Ticket true := giveRows box84 [ticket83] facts.2.2.1.1.2.2.1
private def ticket85 : Ticket true := giveRows box85 [] facts.2.2.1.1.2.2.2
private def ticket86 : Ticket true := giveRows box86 [] facts.2.2.1.2.1.1
private def ticket87 : Ticket true := giveRows box87 [] facts.2.2.1.2.1.2.1
private def ticket88 : Ticket true := giveRows box88 [ticket85] facts.2.2.1.2.1.2.2
private def ticket89 : Ticket true := giveRows box89 [] facts.2.2.1.2.2.1.1
private def ticket90 : Ticket true := giveRows box90 [] facts.2.2.1.2.2.1.2
private def ticket91 : Ticket true := giveRows box91 [ticket88,ticket86,ticket87] facts.2.2.1.2.2.2.1
private def ticket92 : Ticket true := giveRows box92 [ticket77,ticket78,ticket82,ticket81] facts.2.2.1.2.2.2.2
private def ticket93 : Ticket true := giveRows box93 [ticket89,ticket84,ticket90,ticket91] facts.2.2.2.1.1.1
private def ticket94 : Ticket true := giveRows box94 [] facts.2.2.2.1.1.2.1
private def ticket95 : Ticket true := giveRows box95 [] facts.2.2.2.1.1.2.2
private def ticket96 : Ticket true := giveRows box96 [] facts.2.2.2.1.2.1.1
private def ticket97 : Ticket true := giveRows box97 [] facts.2.2.2.1.2.1.2
private def ticket98 : Ticket true := giveRows box98 [ticket60,ticket59] facts.2.2.2.1.2.2.1
private def ticket99 : Ticket true := giveRows box99 [ticket95,ticket92,ticket94,ticket93,ticket96] facts.2.2.2.1.2.2.2
private def ticket100 : Ticket true := giveRows box100 [] facts.2.2.2.2.1.1
private def ticket101 : Ticket true := giveRows box101 [ticket22,ticket35,ticket36] facts.2.2.2.2.1.2.1
private def ticket102 : Ticket true := giveRows box102 [ticket98,ticket74,ticket76,ticket72,ticket73,ticket75,ticket97,ticket100,ticket99] facts.2.2.2.2.1.2.2
private def ticket103 : Ticket true := giveRows box103 [ticket50,ticket51,ticket49] facts.2.2.2.2.2.1.1
private def ticket104 : Ticket true := giveRows box104 [ticket20,ticket13,ticket19] facts.2.2.2.2.2.1.2
private def ticket105 : Ticket true := giveRows box105 [] facts.2.2.2.2.2.2.1
private def ticket106 : Ticket true := giveRows box106 [ticket11,ticket10,ticket104,ticket101,ticket103,ticket102,ticket105] facts.2.2.2.2.2.2.2

theorem checked751 : Closed true (80,(⟨[23, 31, 37, 751],[1, 1, 1],137476377009,38,752⟩ : Node)) := ticket106.property
end PP77After47

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H2_R1_H4_R1_H2_R1.H2 :=
  PP77After47.uniform751 PP77After47.checked751
