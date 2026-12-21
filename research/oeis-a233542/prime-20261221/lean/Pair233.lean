import Protected233

/-! Ingredients of the prime-product family. -/
namespace Sun233.Large

theorem product_totient {a b r t : ℕ} (ha : a.Prime) (hb : b.Prime) (hr : r.Prime)
    (ht : 0 < t) (hta : t < a) (hab : a < b) (hk : t*a*b < r) :
    value (t*a*b) r + 1 = t*t.totient * (a*(a-1)) * (b*(b-1)) * (r-1) ∧
    value (t*a*b) r + 1 = ((t*a*b)^2*r).totient := by
  have hta' := ha.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ht hta)
  have htb := hb.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ht (hta.trans hab))
  have hab' := hb.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha.pos hab)
  have htab := (Nat.coprime_mul_iff_right.mpr ⟨htb,hab'⟩).symm
  have hp := Nat.mul_pos (Nat.mul_pos ht ha.pos) hb.pos
  have hc := hr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hp hk)
  rw [successor hp hr.pos]
  constructor
  · rw [phi_square, Nat.totient_mul htab, Nat.totient_mul hta'.symm,
      Nat.totient_prime ha,Nat.totient_prime hb,Nat.totient_prime hr]
    ring
  · rw [Nat.totient_mul (hc.symm.pow_left 2)]

theorem forced_pair {K : Type*} [Field K] {a b x y c : K}
    (hc : c * a * (a-1) * b * (b-1) = 1)
    (hd : c * x * (x-1) * y * (y-1) = 1)
    (hp : a*b = x*y) : (a=x ∧ b=y) ∨ (a=y ∧ b=x) := by
  have h0 : c*(a*b) ≠ 0 := by
    intro h
    have he : c*a*(a-1)*b*(b-1) = 0 := by
      linear_combination (a-1)*(b-1)*h
    exact zero_ne_one (he.symm.trans hc)
  have hs : a+b = x+y := by
    apply mul_left_cancel₀ h0
    linear_combination hd - hc + c*(a*b+x*y+1-x-y)*hp
  have h : (a-x)*(a-y) = 0 := by
    linear_combination a*hs - hp
  rcases mul_eq_zero.mp h with h|h
  · left
    exact ⟨sub_eq_zero.mp h, by linear_combination hs - h⟩
  · right
    exact ⟨sub_eq_zero.mp h, by linear_combination hs - h⟩

theorem clean_pair {v s : ℕ}
    (h : Squarefree (value v s)) :
    0 < ArithmeticFunction.vonMangoldt (value v s) ↔ (value v s).Prime := by
  rw [ArithmeticFunction.vonMangoldt_pos_iff]
  refine ⟨?_, Nat.Prime.isPrimePow⟩
  intro hc
  obtain ⟨x,r,hx,hr,he⟩ := (isPrimePow_nat_iff _).mp hc
  by_cases h1 : r=1
  · rwa [← he,h1,pow_one]
  have h2 : x*x ∣ value v s := by
    rw [← he,← sq]
    exact pow_dvd_pow x (by omega)
  exact ((Nat.prime_iff.mp hx).not_isUnit (h _ h2)).elim

end Sun233.Large
#print axioms Sun233.Large.product_totient
#print axioms Sun233.Large.forced_pair
#print axioms Sun233.Large.clean_pair
