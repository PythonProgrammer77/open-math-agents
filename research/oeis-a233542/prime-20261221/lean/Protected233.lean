import Gap233
/-! Deterministic exclusion via two prime divisors of the successor.
The congruence hypotheses only involve p and r. -/
namespace Sun233.Large

theorem root_one {s e x : ℕ} (hs : s.Prime) (ho : Odd e)
    (hc : e.Coprime (s-1)) (hd : s ∣ x^e+1) : s ∣ x+1 := by
  have : Fact s.Prime := ⟨hs⟩
  let z := -(x : ZMod s)
  have hz : z^e = 1 := by
    have H := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at H
    rw [show z = -(x : ZMod s) by rfl, ho.neg_pow]
    linear_combination -H
  have hn : z ≠ 0 := by
    intro h
    rw [h,zero_pow (show e ≠ 0 by obtain ⟨j,h⟩ := ho; omega)] at hz
    exact zero_ne_one hz
  have ht := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hz)
    (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hn))
  rw [hc.gcd_eq_one] at ht
  have he := orderOf_eq_one_iff.mp (Nat.dvd_one.mp ht)
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  unfold z at he
  linear_combination -he

theorem root_bound {w x s e : ℕ} (hs : s.Prime) (ho : Odd e)
    (hc : e.Coprime (s-1)) (hd : s ∣ w+1) (hf : w = x^e) : s ≤ x+1 := by
  rw [hf] at hd
  exact Nat.le_of_dvd (by omega) (root_one hs ho hc hd)

theorem protected_exponent {p r k m x e : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hd : p ∣ k) (hd' : r ∣ p-1) (h4 : 4 ∣ p-1)
    (hc3 : (3 : ℕ).Coprime (p-1)) (hr3 : (3 : ℕ).Coprime (r-1))
    (hc5 : (5 : ℕ).Coprime (p-1)) (hc7 : (7 : ℕ).Coprime (p-1))
    (hcommon : ∀ q : ℕ, q.Prime → q ∣ p-1 → q ∣ r-1 → q = 2)
    (hk : 0 < k) (hm : 0 < m) (he : e.Prime)
    (hb3 : value k m < (p*r-1)^3) (hb5 : value k m < (p-1)^5)
    (hb11 : value k m < (r-1)^11) : value k m ≠ x^e := by
  intro hf
  have hpv := hd.trans (index_dvd hk hm)
  have hrv := hd'.trans (pred_dvd hp hk hm hd)
  have hrp : r < p := (Nat.le_of_dvd (by have := hp.two_le; omega) hd').trans_lt
    (by have := hp.two_le; omega)
  have hv : 0 < value k m := by
    have := Nat.le_of_dvd (Nat.succ_pos _) hpv
    have := hp.two_le
    omega
  have hx : 0 < x := by
    by_contra! h
    rw [hf,show x=0 by omega,zero_pow he.ne_zero] at hv
    omega
  by_cases h2 : e = 2
  · subst e
    exact no_even hp hk hm hd h4 x 1 hf
  have ho := he.odd_of_ne_two h2
  by_cases h3 : e = 3
  · subst e
    rw [hf] at hpv hrv hb3
    have hpr := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hr.pos hrp)
    have hu := Nat.le_of_dvd (Nat.succ_pos x) (hpr.mul_dvd_of_dvd_of_dvd
      (root_one hp ho hc3 hpv) (root_one hr ho hr3 hrv))
    exact hb3.not_ge (Nat.pow_le_pow_left (by omega) 3)
  by_cases hsmall : e < 11
  · have h57 : e=5 ∨ e=7 := by
      have ht := he.two_le
      interval_cases e <;> first | omega | exact False.elim (by revert he; decide)
    have hco : e.Coprime (p-1) := h57.elim (by rintro rfl; exact hc5) (by rintro rfl; exact hc7)
    have hh := root_bound hp ho hco hpv hf
    rw [hf] at hb5
    exact hb5.not_ge ((Nat.pow_le_pow_left (by omega : p-1 ≤ x) 5).trans
      (Nat.pow_le_pow_right hx (by omega)))
  have hu : r ≤ x+1 := by
    by_cases ha : e ∣ p-1
    · have ht : ¬e ∣ r-1 := fun h => h2 (hcommon e he ha h)
      exact root_bound hr ho (he.coprime_iff_not_dvd.mpr ht) hrv hf
    exact hrp.le.trans (root_bound hp ho (he.coprime_iff_not_dvd.mpr ha) hpv hf)
  rw [hf] at hb11
  exact hb11.not_ge ((Nat.pow_le_pow_left (by omega : r-1 ≤ x) 11).trans
    (Nat.pow_le_pow_right hx (by omega)))

theorem exclude_all {w : ℕ} (hp : ∀ x e : ℕ, e.Prime → w ≠ x^e)
    (x j : ℕ) (hj : 2 ≤ j) : w ≠ x^j := by
  obtain ⟨p,he,q,hq⟩ := Nat.exists_prime_and_dvd (by omega : j ≠ 1)
  rw [hq,mul_comm p,pow_mul]
  exact hp _ _ he

theorem quartic {p t r n : ℕ} (hp : p.Prime) (hr : r.Prime) (ht : 0 < t)
    (hlt : t < p) (hn : n = (p*t)^2+r) (hk : p*t < r) :
    value (p*t) r + 1 = t*t.totient*p*(p-1)*(n-t^2*p^2-1) ∧
    value (p*t) r + 1 = ((p*t)^2*r).totient := by
  constructor
  · rw [factor hp ht hlt hr.pos, phi_square, Nat.totient_prime hr, hn, mul_pow,
      mul_comm (t^2) (p^2), Nat.add_sub_cancel_left]
    ring
  · have hc := hr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.mul_pos hp.pos ht) hk)
    rw [successor (Nat.mul_pos hp.pos ht) hr.pos, Nat.totient_mul (hc.symm.pow_left 2)]

end Sun233.Large
#print axioms Sun233.Large.protected_exponent
#print axioms Sun233.Large.exclude_all
#print axioms Sun233.Large.quartic
