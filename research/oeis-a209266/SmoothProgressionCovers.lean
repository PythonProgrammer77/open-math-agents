import OMAStatements.S_oeis_a209266

/-!
# Signed congruence covers for three-prime progressions with 5-smooth differences

Partial results by PythonProgrammer77 for OEIS A209266/A211376. One covering certificate implies infinitely many counterexamples. Conversely no choice of sieving primes at most 113 can cover all smooth differences for a prime center above 5. The resulting smooth shift can be arbitrarily large relative to the center. The full conjecture is open.
-/

namespace SmoothPrimeAP
open OMA.S_oeis_a209266

/-- Positive 5-smooth numbers admit exactly the exponent search used in a certificate. -/
theorem smooth_factors {j : ℕ} (hj : 0<j) (hs : Smooth5 j) :
    ∃ a b c : ℕ, j=2^a*3^b*5^c := by
  let S : Finset ℕ := {2,3,5}
  have sub : j.primeFactors ⊆ S := by
    intro q hq
    have hp := Nat.prime_of_mem_primeFactors hq
    have bound := hs q hq
    interval_cases q <;> norm_num [S] at *
  have eq : (∏ q ∈ j.primeFactors, q^j.factorization q) =
      ∏ q ∈ S, q^j.factorization q := by
    apply Finset.prod_subset sub
    intro q _ hq
    have zero : j.factorization q=0 := Finsupp.notMem_support_iff.mp hq
    simp [zero]
  refine ⟨j.factorization 2,j.factorization 3,j.factorization 5,?_⟩
  calc
    j = _ := Nat.prod_primeFactors_pow_factorization hj.ne'
    _ = _ := eq
    _ = _ := by simp [S,mul_assoc]

def NoPair (x : ℕ) : Prop := ∀ a b c : ℕ, let j:=2^a*3^b*5^c
  2  ≤  j → j  ≤  x → 2 ∣ j → ¬ ((x-j).Prime ∧ (x+j).Prime)

theorem disproof_of_center {x : ℕ} (prime : x.Prime) (large : 5 ≤ x) (fail : NoPair x) :
    ¬ (∀ n, 3  ≤  n → 0 < a n) := by
  classical
  obtain ⟨i,hi⟩ := Nat.subset_range_nth (p:=Nat.Prime) prime
  have sz : 2 ≤ i := by
    by_contra! hn
    interval_cases i <;> simp [Nat.nth_prime_zero_eq_two,Nat.nth_prime_one_eq_three] at hi <;> omega
  have id : p (i+1)=x := by simpa [p] using hi
  intro claim
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (claim (i+1) (by omega))
  obtain ⟨mem,even,left,right,sm⟩ := Finset.mem_filter.mp hj
  rw [id] at mem left right
  obtain ⟨lo,up⟩ := Finset.mem_Icc.mp mem
  obtain ⟨a,b,c,rfl⟩ := smooth_factors (by omega) sm
  exact fail a b c lo up even ⟨left,right⟩

end SmoothPrimeAP

namespace SmoothPrimeAP
open OMA.S_oeis_a209266

/-- Every row in the exponent orthant is covered by a two-sided congruence.
The modulus, prime center, and shifts do not have to be enumerated together. -/
def SignedCover (a M K : ℕ) : Prop :=
  ∀ i j k : ℕ, let d := 2^i*3^j*5^k
    2 ∣ d → ∃ q, 2 ≤ q ∧ q ≤ K ∧ q ∣ M ∧ (a ≡ d [MOD q] ∨ q ∣ a+d)

/-- Refine a coprime progression so every x-q with 1 ≤ q ≤ K, when positive,
has a prime divisor larger than 5. This removes the possible exceptional
endpoint equal to a sieving prime. -/
theorem guard_endpoints (K a M : ℕ) (hM : M≠0) (ha : a.Coprime M) :
    ∃ b L : ℕ, L≠0 ∧ b.Coprime L ∧
    ∀ x, x ≡ b [MOD L] → x ≡ a [MOD M] ∧
      ∀ q, 1 ≤ q → q ≤ K → ∃ s, s.Prime ∧ 5<s ∧ x ≡ q [MOD s] := by
  induction K with
  | zero => exact ⟨a,M,hM,ha,fun x hx => ⟨hx,by intros;omega⟩⟩
  | succ K ih =>
    obtain ⟨b,L,hL,hb,old⟩ := ih
    obtain ⟨s,large,prime⟩ := Nat.exists_infinite_primes (L+K+7)
    have co : L.Coprime s := (prime.coprime_iff_not_dvd.mpr (by
      intro h
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hL) h
      omega)).symm
    have coK : (K+1).Coprime s := (prime.coprime_iff_not_dvd.mpr (by
      intro h
      have := Nat.le_of_dvd (Nat.succ_pos K) h
      omega)).symm
    let c := Nat.chineseRemainder co b (K+1)
    have h1 : c.val.Coprime L := by change Nat.gcd c.val L=1;rw [c.property.1.gcd_eq];exact hb
    have h2 : c.val.Coprime s := by change Nat.gcd c.val s=1;rw [c.property.2.gcd_eq];exact coK
    refine ⟨c.val,L*s,mul_ne_zero hL prime.ne_zero,h1.mul_right h2,?_⟩
    intro x hx
    have prev := old x ((hx.of_dvd (dvd_mul_right _ _)).trans c.property.1)
    refine ⟨prev.1,?_⟩
    intro q hq hq'
    rcases Nat.lt_or_eq_of_le hq' with lt|rfl
    · exact prev.2 q hq (by omega)
    · exact ⟨s,prime,by omega,(hx.of_dvd (dvd_mul_left _ _)).trans c.property.2⟩

theorem no_large_factor {s i j k : ℕ} (prime : s.Prime) (bound : 5<s) :
    ¬ s ∣ 2^i*3^j*5^k := by
  intro d
  rcases prime.dvd_mul.mp d with ab|c
  · rcases prime.dvd_mul.mp ab with a|b
    · have := Nat.le_of_dvd (by decide : 0<2) (prime.dvd_of_dvd_pow a)
      omega
    · have := Nat.le_of_dvd (by decide : 0<3) (prime.dvd_of_dvd_pow b)
      omega
  · have := Nat.le_of_dvd (by decide : 0<5) (prime.dvd_of_dvd_pow c)
    omega

theorem arbitrarily_large_failures {a M K : ℕ} (nz : M≠0) (unit : a.Coprime M)
    (cv : SignedCover a M K) (X : ℕ) :
    ∃ x, X < x ∧ x.Prime ∧ 5 ≤ x ∧ NoPair x := by
  obtain ⟨b,L,hL,hb,guard⟩ := guard_endpoints K a M nz unit
  obtain ⟨x,big,prime,hx⟩ := Nat.forall_exists_prime_gt_and_modEq (X+K+5) hL hb
  obtain ⟨classA,pad⟩ := guard x hx
  refine ⟨x,by omega,prime,by omega,?_⟩
  intro i j k
  dsimp only
  let d := 2^i*3^j*5^k
  intro lo up even pair
  change (x-d).Prime ∧ (x+d).Prime at pair
  obtain ⟨q,hq,hK,dvdM,hit⟩ := cv i j k even
  have classq := classA.of_dvd dvdM
  rcases hit with same|sum
  · have div : q ∣ x-d := (Nat.modEq_iff_dvd' up).mp (classq.trans same).symm
    rcases pair.1.eq_one_or_self_of_dvd q div with one|eq
    · omega
    obtain ⟨s,ps,hs,congr⟩ := pad q (by omega) hK
    have d2 : s ∣ x-q := (Nat.modEq_iff_dvd' (by omega)).mp congr.symm
    have replace : x-q=d := by omega
    rw [replace] at d2
    exact no_large_factor ps hs d2
  · have div : q ∣ x+d := ((classq.add_right d).dvd_iff (dvd_refl _)).mpr sum
    rcases pair.2.eq_one_or_self_of_dvd q div with lt|eq <;> omega

theorem disproof_of_periodic_cover {a M K : ℕ} (nz : M≠0) (unit : a.Coprime M)
    (cv : SignedCover a M K) : ¬ (∀ n, 3 ≤ n → 0 < OMA.S_oeis_a209266.a n) := by
  obtain ⟨x,_,prime,large,fail⟩ := arbitrarily_large_failures nz unit cv 0
  exact disproof_of_center prime large fail

end SmoothPrimeAP

namespace SmoothPrimeAP

abbrev Triple := ℕ × ℕ × ℕ

def monomial (v : Triple) : ℕ := 2^v.1*3^v.2.1*5^v.2.2

def joined (v w : Triple) : Triple :=
  (v.1+w.1,v.2.1+w.2.1,v.2.2+w.2.2)

theorem monomial_joined (v w : Triple) : monomial (joined v w)=monomial v*monomial w := by
  simp only [monomial,joined,pow_add]
  ring

def Escapes (qs : List ℕ) : Prop :=
  ∀ x : ℕ, ∃ v : Triple, ∀ q ∈ qs, ¬ (30*monomial v)^2 ≡ x^2 [MOD q]

theorem extend_escape {qs : List ℕ} {q : ℕ} (prime : q.Prime) (big : 5 < q)
    (w : Triple) (moves : ¬ monomial w^2 ≡ 1 [MOD q])
    (keeps : ∀ r ∈ qs, monomial w^2 ≡ 1 [MOD r]) (old : Escapes qs) :
    Escapes (q::qs) := by
  intro x
  obtain ⟨v,hv⟩ := old x
  let d := 30*monomial v
  by_cases same : d^2 ≡ x^2 [MOD q]
  · refine ⟨joined v w,?_⟩
    intro r hr
    have eqn : (30*monomial (joined v w))^2 = d^2*monomial w^2 := by
      rw [monomial_joined];dsimp [d];ring
    rw [eqn]
    rcases List.mem_cons.mp hr with eqr|other
    · subst r
      intro h
      have hp : q.Coprime d := prime.coprime_iff_not_dvd.mpr (by
        intro bad
        rcases prime.dvd_mul.mp bad with h30|hm
        · exact no_large_factor (i:=1) (j:=1) (k:=1) prime big (by simpa using h30)
        · exact no_large_factor prime big hm)
      apply moves
      apply Nat.ModEq.cancel_left_of_coprime (hp.pow_right 2)
      simpa using h.trans same.symm
    · intro h
      have keep := (keeps r other).mul_left (d^2)
      apply hv r other
      exact (show d^2*monomial w^2 ≡ d^2 [MOD r] by simpa using keep).symm.trans h
  · exact ⟨v, fun r hr => by rcases List.mem_cons.mp hr with rfl|h;exact same;exact hv r h⟩

def powResidue (a m e : ℕ) : ℕ :=
  if h : e=0 then 1%m else
    let t := powResidue a m (e/2)
    (t*t*(if e%2=0 then 1 else a))%m
termination_by e
decreasing_by omega

theorem powResidue_eq (a m e : ℕ) : powResidue a m e=a^e%m := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [powResidue]
    split
    · next eq => simp [eq]
    · next pos =>
      rw [ih (e/2) (by omega)]
      by_cases even : e%2=0
      · simp only [even,if_pos,mul_one,←Nat.mul_mod]
        congr 1
        rw [←pow_add]
        congr 1
        omega
      · simp only [even,if_false]
        have hm := Nat.mod_modEq (a^(e/2)) m
        calc
          _ = ((a^(e/2)*a^(e/2))*a)%m := (hm.mul hm).mul_right a
          _ = _ := by
            congr 1
            rw [←pow_add,←pow_succ]
            congr 1
            omega

def squareResidue (w : Triple) (r : ℕ) : ℕ :=
  ((powResidue 2 r w.1*powResidue 3 r w.2.1)%r*powResidue 5 r w.2.2%r)^2%r

theorem squareResidue_eq (w : Triple) (r : ℕ) : squareResidue w r=(monomial w)^2%r := by
  simp only [squareResidue,powResidue_eq,monomial]
  have h2 := Nat.mod_modEq (2^w.1) r
  have h3 := Nat.mod_modEq (3^w.2.1) r
  have h5 := Nat.mod_modEq (5^w.2.2) r
  have a := (Nat.mod_modEq _ r).trans (h2.mul h3)
  exact ((Nat.mod_modEq _ r).trans (a.mul h5)).pow 2

def checkChain : List (ℕ × Triple) → Bool
  | [] => true
  | (q,w)::xs => decide (q.Prime ∧ 5<q) && (squareResidue w q != 1) &&
    (xs.all fun r => squareResidue w r.1 == 1%r.1) && checkChain xs

theorem checkChain_sound (xs : List (ℕ × Triple)) (h : checkChain xs=true) :
    Escapes (xs.map Prod.fst) := by
  induction xs with
  | nil => exact fun x => ⟨(0,0,0),by simp⟩
  | cons e xs ih =>
    rcases e with ⟨q,w⟩
    simp only [checkChain,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,List.all_eq_true,beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨prime,big⟩,move⟩,keep⟩,rest⟩
    apply extend_escape prime big w _ _ (ih rest)
    · change (monomial w)^2%q ≠ 1%q
      rw [← squareResidue_eq,Nat.mod_eq_of_lt (by omega : 1<q)]
      exact move
    · intro r hr
      obtain ⟨⟨q',v⟩,mem,rfl⟩ := List.mem_map.mp hr
      have k := keep (q',v) mem
      rw [squareResidue_eq] at k
      exact k

end SmoothPrimeAP

namespace SmoothPrimeAP

def prefixChain : List (ℕ × Triple) := [
  (113, (89105988267450, 189063907041240, 152026639809660)),
  (107, (147487996378800, 32217333492960, 5070193460640)),
  (97, (4009586835870, 449914241700, 3063095093520)),
  (47, (1539158474700, 757614308220, 2289789297180)),
  (67, (74587586850, 66989250720, 27956203380)),
  (29, (108547839900, 47686184100, 33950961900)),
  (23, (44218259820, 107941754340, 72223758180)),
  (59, (42862684500, 87919386300, 83770130700)),
  (101, (122852970, 3536028180, 1201924800)),
  (17, (665657460, 587162160, 106097940)),
  (79, (57686310, 223793460, 10765260)),
  (89, (194510430, 327166020, 105597540)),
  (103, (18694800, 29274120, 33512760)),
  (73, (1767510, 1953240, 179580)),
  (83, (1431540, 93780, 1978740)),
  (109, (15030, 34380, 12960)),
  (37, (12480, 13500, 11190)),
  (41, (2100, 5670, 1680)),
  (43, (5670, 5670, 990)),
  (19, (4410, 6510, 630)),
  (61, (315, 0, 2715)),
  (7, (1700, 130, 2680)),
  (71, (715, 2720, 5)),
  (11, (24, 384, 0)),
  (31, (226, 2, 0)),
  (13, (26, 0, 0)),
  (53, (1, 0, 0)) ]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem prefixChecked : checkChain prefixChain=true := by decide +kernel

theorem simultaneous_escape_113 (x : ℕ) : ∃ v : Triple, ∀ q : ℕ,
    q.Prime → 5<q → q ≤ 113 → ¬ (30*monomial v)^2 ≡ x^2 [MOD q] := by
  have includes : ∀ q ∈ Finset.range 114, q.Prime → 5<q →
      q ∈ prefixChain.map Prod.fst := by decide +kernel
  obtain ⟨v,h⟩ := checkChain_sound prefixChain prefixChecked x
  exact ⟨v,fun q prime lo hi => h q (includes q (Finset.mem_range.mpr (by omega)) prime lo)⟩

end SmoothPrimeAP

#print axioms SmoothPrimeAP.disproof_of_center
#print axioms SmoothPrimeAP.arbitrarily_large_failures
#print axioms SmoothPrimeAP.disproof_of_periodic_cover
#print axioms SmoothPrimeAP.simultaneous_escape_113
