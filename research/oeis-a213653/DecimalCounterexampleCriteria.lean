import OMAStatements.S_oeis_a213653


/- The next lemmas are from intellicoins1, A213653 reduction R1, PR #141069. -/
namespace OMA.T66Decimal

private lemma digitSum_div_mod (n : ℕ) :
    (Nat.digits 10 n).sum = n % 10 + (Nat.digits 10 (n / 10)).sum := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero hn), List.sum_cons]

/-- Complementing below a leading digit followed by nines complements the digit sum. -/
lemma decimal_complement_sum {c : ℕ} (hc : 1 ≤ c) (hc' : c ≤ 10) (k : ℕ)
    {s : ℕ} (hs : s < c * 10^k) :
    (Nat.digits 10 (c * 10^k - 1 - s)).sum + (Nat.digits 10 s).sum =
      c - 1 + 9 * k := by
  induction k generalizing s with
  | zero =>
      simp only [pow_zero, mul_one] at hs
      simp only [pow_zero, mul_one, mul_zero, add_zero]
      have digit (n : ℕ) (hn : n < 10) : (Nat.digits 10 n).sum = n := by
        rw [digitSum_div_mod, Nat.mod_eq_of_lt hn, Nat.div_eq_of_lt hn]
        simp
      rw [digit _ (by omega), digit _ (by omega)]
      omega
  | succ k ih =>
      have hq : s / 10 < c * 10^k := by
        rw [pow_succ, ← mul_assoc] at hs
        omega
      have he : c * 10^(k+1) - 1 - s =
          (c * 10^k - 1 - s / 10) * 10 + (9 - s % 10) := by
        rw [pow_succ, ← mul_assoc]
        omega
      rw [digitSum_div_mod (c * 10^(k+1) - 1 - s), digitSum_div_mod s, he]
      have hr : (9 - s % 10) < 10 := by omega
      have hmod : ((c * 10^k - 1 - s / 10) * 10 + (9 - s % 10)) % 10 =
          9 - s % 10 := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
      have hdiv : ((c * 10^k - 1 - s / 10) * 10 + (9 - s % 10)) / 10 =
          c * 10^k - 1 - s / 10 := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hr,
          Nat.zero_add]
      rw [hmod, hdiv]
      have hh := ih hq
      omega

private lemma digitSum_pos {n : ℕ} (hn : n ≠ 0) : 0 < (Nat.digits 10 n).sum := by
  have hne : Nat.digits 10 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn
  exact Nat.pos_of_ne_zero (fun hsum =>
    Nat.getLast_digit_ne_zero 10 hn
      ((List.sum_eq_zero_iff.mp hsum) _ (List.getLast_mem hne)))

private lemma decimal_sum_at_most_one {n : ℕ} (h : (Nat.digits 10 n).sum ≤ 1) :
    n = 0 ∨ ∃ j : ℕ, n = 10^j := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases hn : n = 0
      · exact Or.inl hn
      rw [digitSum_div_mod] at h
      have hn' : n / 10 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
      rcases ih (n / 10) hn' (by omega) with hq | ⟨j, hq⟩
      · exact Or.inr ⟨0, by simp; omega⟩
      · have hp := digitSum_pos (n := n / 10) (by rw [hq]; positivity)
        have hz : n % 10 = 0 := by omega
        exact Or.inr ⟨j+1, by rw [pow_succ]; omega⟩

/-- A positive integer of decimal digit sum one is a power of ten. -/
lemma decimal_sum_one {n : ℕ} (h : (Nat.digits 10 n).sum = 1) :
    ∃ j : ℕ, n = 10^j := by
  rcases decimal_sum_at_most_one h.le with hz | hp
  · simp [hz] at h
  · exact hp

/-- The candidates up to the units-8 cutoff all have one unit of decimal deficit. -/
lemma below_units_eight {d h s : ℕ} (hd : 2 ≤ d) (hh : 1 ≤ h) (hh' : h ≤ 8)
    (hs : s ≤ (11-h) * 10^(d-1) - 2) (hsum : (Nat.digits 10 s).sum = 9*d-h) :
    s = (11-h) * 10^(d-1) - 2 ∨
      ∃ j : ℕ, 1 ≤ j ∧ j ≤ d-1 ∧ s = (11-h) * 10^(d-1) - 1 - 10^j := by
  let c := 11-h
  let k := d-1
  have hc : 1 ≤ c := by dsimp [c]; omega
  have hc' : c ≤ 10 := by dsimp [c]; omega
  have hc3 : 3 ≤ c := by dsimp [c]; omega
  have hp : 0 < 10^k := by positivity
  have hq : 3 ≤ c * 10^k := hc3.trans (Nat.le_mul_of_pos_right _ hp)
  change s ≤ c * 10^k - 2 at hs
  have hsum' := decimal_complement_sum hc hc' k (s := s) (by omega)
  have hcount : c - 1 + 9 * k = 9*d-h + 1 := by
    dsimp [c, k]
    omega
  have hcomp : (Nat.digits 10 (c * 10^k - 1 - s)).sum = 1 := by
    rw [hcount, hsum] at hsum'
    omega
  obtain ⟨j, he⟩ := decimal_sum_one hcomp
  by_cases hj : j = 0
  · left
    change s = c * 10^k - 2
    subst j
    simp only [pow_zero] at he
    omega
  · right
    have hb : 10^j < 10^(k+1) := by
      have hcap := Nat.mul_le_mul_right (10^k) hc'
      rw [pow_succ, mul_comm (10^k) 10]
      omega
    have hjk : j ≤ k := by
      by_contra! hle
      exact (not_le_of_gt hb) (Nat.pow_le_pow_right (by decide) hle)
    exact ⟨j, by omega, hjk, by change s = c * 10^k - 1 - 10^j; omega⟩

end OMA.T66Decimal
#print axioms OMA.T66Decimal.below_units_eight
namespace DecimalWitness
open ArithmeticFunction OMA.T66Decimal

/-- A prime at the first units-eight cutoff, together with a certificate for each smaller
candidate, disproves the original least-semiprime assertion. -/
theorem first_eight_disproof {c k : ℕ} (h3 : 3 ≤ c) (h10 : c ≤ 10) (hk : 5 ≤ k)
    (prime : ((c*10^k-2)/2).Prime)
    (previous : ∀ i, 1 ≤ i → i ≤ k → cardFactors (c*10^k-1-10^i) ≠ 2) :
    ¬ (type_of% @OMA.S_oeis_a213653.main) := by
  let n := c*10^k-2
  have lower : 10^5 ≤ 10^k := Nat.pow_le_pow_right (by decide) hk
  have pos : 10^5 ≤ c*10^k := lower.trans (Nat.le_mul_of_pos_left _ (by omega))
  norm_num at pos
  have cap : n < c*10^k := by dsimp [n]; omega
  have dvd : 10 ∣ c*10^k := dvd_mul_of_dvd_right (dvd_pow_self 10 (by omega : k ≠ 0)) c
  obtain ⟨u,hu⟩ := dvd
  have even : n=2*(n/2) := by dsimp [n]; omega
  have ends : n%10=8 := by dsimp [n]; omega
  have semi : cardFactors n=2 := by
    change (n/2).Prime at prime
    conv_lhs => rw [even]
    rw [cardFactors_mul (by decide) prime.ne_zero,cardFactors_apply_prime (by decide),cardFactors_apply_prime prime]
  have comp := decimal_complement_sum (by omega : 1 ≤ c) h10 k cap
  have one : c*10^k-1-n=1 := by dsimp [n]; omega
  rw [one] at comp
  have sum1 : (Nat.digits 10 1).sum=1 := by decide
  rw [sum1] at comp
  have least : IsLeast {s : ℕ | cardFactors s=2 ∧ (Nat.digits 10 s).sum=9*(k+1)-(11-c)} n := by
    refine ⟨⟨semi,by omega⟩,?_⟩
    intro s hs
    by_contra! lt
    have below := @below_units_eight (k+1) (11-c) s (by omega) (by omega) (by omega)
    have cc : 11-(11-c)=c := by omega
    simp only [cc,Nat.add_sub_cancel] at below
    rcases below (le_of_lt lt) hs.2 with e|⟨i,hi,hi',e⟩
    · exact (ne_of_lt lt) e
    · exact previous i hi hi' (e ▸ hs.1)
  intro claim
  have bad := claim _ _ least (by dsimp [n];omega) (by dsimp [n];omega)
  omega

#print axioms first_eight_disproof
end DecimalWitness
namespace DecimalWitness
open ArithmeticFunction OMA.T66Decimal

/-- To disprove the conjecture one may skip *all* earlier candidates with a non-nine units digit.
A covering of only the deficits ending in zero is sufficient, irrespective of decimal width. -/
theorem ending_nines_only {k c w : ℕ} (hk : 0 < k) (cp : 1 ≤ c) (c10 : c ≤ 10)
    (hw : w < c*10^k)
    (sem : cardFactors (c*10^k-1-w)=2) (ds : 45 < (Nat.digits 10 (c*10^k-1-w)).sum)
    (exclude : ∀ E, w ≤ E → E < c*10^k → E%10=0 → (Nat.digits 10 E).sum=(Nat.digits 10 w).sum →
      cardFactors (c*10^k-1-E)≠2) : ¬(type_of% @OMA.S_oeis_a213653.main) := by
  let t := c*10^k
  let X := t-1-w
  let P := fun n : ℕ => cardFactors n=2 ∧ (Nat.digits 10 n).sum=(Nat.digits 10 X).sum
  have ex : ∃ n, P n := ⟨X,sem,rfl⟩
  let m := Nat.find ex
  have pm : P m := Nat.find_spec ex
  have mx : m≤X := Nat.find_min' ex ⟨sem,rfl⟩
  have least : IsLeast {n : ℕ | cardFactors n=2 ∧ (Nat.digits 10 n).sum=(Nat.digits 10 X).sum} m :=
    ⟨pm,fun n hn => Nat.find_min' ex hn⟩
  have big : 10001 < m := by
    by_contra! h
    have u := decimal_complement_sum (by decide : 1≤1) (by decide : 1≤10) 5 (s:=m) (by norm_num; omega)
    have eq := pm.2
    change 45 < (Nat.digits 10 X).sum at ds
    norm_num at u
    omega
  intro claim
  have ends := claim _ _ least (by omega) (by omega)
  let E := t-1-m
  have wlt : w<t := hw
  have xlt : X<t := by dsimp [X]; omega
  have elt : E<t := by dsimp [E]; omega
  have we : w≤E := by dsimp [E,X] at *; omega
  have t10 : 10 ∣ t := dvd_mul_of_dvd_right (dvd_pow_self 10 (by omega : k≠0)) c
  have e0 : E%10=0 := by obtain ⟨v,hv⟩ := t10; dsimp [E]; omega
  have fromE : t-1-E=m := by dsimp [E]; omega
  have fromW : t-1-X=w := by dsimp [X]; omega
  have c1 := decimal_complement_sum cp c10 k (lt_of_le_of_lt mx xlt)
  have c2 := decimal_complement_sum cp c10 k xlt
  change (Nat.digits 10 E).sum + _ = _ at c1
  change (Nat.digits 10 (t-1-X)).sum + _ = _ at c2
  rw [fromW] at c2
  have md := pm.2
  have ed : (Nat.digits 10 E).sum=(Nat.digits 10 w).sum := by omega
  exact exclude E we elt e0 ed (by change cardFactors (t-1-E)=2; rw [fromE];exact pm.1)

#print axioms ending_nines_only
end DecimalWitness
