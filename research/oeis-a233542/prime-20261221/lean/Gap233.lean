import Powers233
import OMAReductions.R_oeis_a233542_R3

/-! Where the gap of two can occur and when the whole additive window
is free of composites. -/
namespace Sun233.Large

theorem totient_factor {p m : ℕ} (hp : p.Prime) (hm : 0 < m)
    (h : p ∣ m.totient) :
    p ∣ m ∨ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ (a*p+1).Prime ∧ m = b*(a*p+1) := by
  have hd := dvd_mul_of_dvd_left h (∏ q ∈ m.primeFactors, q)
  rw [Nat.totient_mul_prod_primeFactors] at hd
  rcases hp.dvd_mul.mp hd with h0|h0
  · exact Or.inl h0
  obtain ⟨q,hq,hdiv⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff (fun q : ℕ => q-1)).mp h0
  obtain ⟨hpq,hqm,_⟩ := Nat.mem_primeFactors.mp hq
  obtain ⟨b,hb⟩ := hqm
  obtain ⟨a,ha⟩ := hdiv
  have he : a*p+1=q := by rw [mul_comm,← ha,Nat.sub_add_cancel hpq.pos]
  refine Or.inr ⟨a,b,?_,?_,by rw [he]; exact hpq,by rw [he,mul_comm]; exact hb⟩
  · apply Nat.pos_of_ne_zero
    intro hz
    rw [hz,zero_mul,zero_add] at he
    exact hpq.ne_one he.symm
  · apply Nat.pos_of_ne_zero
    intro hz
    rw [hz,mul_zero] at hb
    omega

theorem gap_one_switch {p t n m u : ℕ} (hp : p.Prime) (ht : 0 < t) (hlt : t < p)
    (hn : n = (p*t)^2 + m) (hm : 0 < m) (hs : value (p*t) m + 1 = u^2) :
    p ∣ n ∨ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ (a*p+1).Prime ∧ m = b*(a*p+1) ∧
      (a*p+1) ∣ a^2*n - t^2 ∧ p ∣ n-b ∧ b ∣ n - (p*t)^2 := by
  have hv : p ∣ m.totient := by
    by_contra h
    exact valuation_obstruction hp ht hlt hm h u hs
  rcases totient_factor hp hm hv with h|⟨a,b,ha,hb,hq,he⟩
  · rw [hn,sq]
    exact Or.inl (dvd_add (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) h)
  refine Or.inr ⟨a,b,ha,hb,hq,he,?_,?_,?_⟩
  · have H : a^2*n = t^2+(a*p+1)*((a*p-1)*t^2+a^2*b) := by
      rw [hn,he]
      have hx : a*p = a*p-1+1 := by have := Nat.mul_pos ha hp.pos; omega
      have hh : (a*p)^2 = 1+(a*p+1)*(a*p-1) := by
        set z := a*p-1
        rw [hx]
        ring
      linear_combination t^2*hh
    rw [H,Nat.add_sub_cancel_left]
    exact dvd_mul_right _ _
  · have H : n=b+p*(p*t^2+a*b) := by rw [hn,he]; ring
    rw [H,Nat.add_sub_cancel_left]
    exact dvd_mul_right _ _
  · rw [hn,Nat.add_sub_cancel_left,he]
    exact dvd_mul_right _ _

theorem block_shift {w h d : ℕ} (hd : d ∣ w+1)
    (hr : ∀ z : ℕ, (z^2+1)%d ≠ h^2%d) (x : ℕ) : w+h^2 ≠ x^2 := by
  intro hsq
  apply hr x
  have he : x^2 + 1 = (w+1) + h^2 := by omega
  rw [he, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd,zero_add,Nat.mod_mod]

theorem gap_free {p t m j : ℕ} (hp : p.Prime) (ht : 0 < t) (hlt : t < p)
    (hm : 0 < m) (h4 : 4 ∣ p-1) (hne : ¬p ∣ m.totient)
    (block : ∀ h : ℕ, 3 ≤ h → h < j → h%2=1 →
      ∃ d : ℕ, d ∣ ((p*t)^2).totient ∧ ∀ z : ℕ, (z^2+1)%d ≠ h^2%d)
    (h : ℕ) (hh : h < j) (u : ℕ) : value (p*t) m+h^2 ≠ u^2 := by
  by_cases hodd : h%2=1
  · by_cases hone : h=1
    · subst h
      exact valuation_obstruction hp ht hlt hm hne u
    obtain ⟨d,hd,hz⟩ := block h (by omega) hh hodd
    apply block_shift _ hz u
    rw [successor (Nat.mul_pos hp.pos ht) hm]
    exact dvd_mul_of_dvd_left hd _
  · have hv := h4.trans (pred_dvd hp (Nat.mul_pos hp.pos ht) hm (dvd_mul_right p t))
    apply block_shift hv
    intro z
    have hx : h^2%4 = 0 := by
      rw [Nat.pow_mod]
      rcases (by omega : h%4=0 ∨ h%4=2) with ht|ht <;> rw [ht]
    rw [hx,Nat.add_mod, Nat.pow_mod]
    have hz := Nat.mod_lt z (by decide : 0 < 4)
    generalize z % 4 = a at *
    interval_cases a <;> decide

end Sun233.Large
#print axioms Sun233.Large.gap_one_switch
#print axioms Sun233.Large.gap_free
