import Arithmetic233

/-! Congruence obstructions and finite covering sets for proper powers.
All exceptional sets are allowed to depend on the size bound, with no input n. -/
namespace Sun233.Large

theorem factor {p t m : ℕ} (hp : p.Prime) (ht : 0 < t) (hlt : t < p) (hm : 0 < m) :
    value (p*t) m + 1 = p*(p-1) * (t^2).totient * m.totient := by
  have hc := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ht hlt)
  rw [successor (Nat.mul_pos hp.pos ht) hm, mul_pow, Nat.totient_mul ((hc.pow_left 2).pow_right 2),
    Nat.totient_prime_pow hp (by decide : 0 < 2), show 2-1 = (1:ℕ) by rfl, pow_one]

theorem pred_dvd {p k m : ℕ} (hp : p.Prime) (hk : 0 < k) (hm : 0 < m) (hd : p ∣ k) :
    p-1 ∣ value k m + 1 := by
  rw [successor hk hm, phi_square]
  have h := Nat.totient_dvd_of_dvd hd
  rw [Nat.totient_prime hp] at h
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h _) _

theorem index_dvd {k m : ℕ} (hk : 0 < k) (hm : 0 < m) : k ∣ value k m + 1 := by
  rw [successor hk hm, phi_square, mul_assoc]
  exact dvd_mul_right _ _

theorem no_even {p k m : ℕ} (hp : p.Prime) (hk : 0 < k) (hm : 0 < m)
    (hd : p ∣ k) (h4 : 4 ∣ p-1) (x r : ℕ) : value k m ≠ x^(2*r) := by
  have hf := minus_one_mod (by decide : 0 < 4) (h4.trans (pred_dvd hp hk hm hd))
  intro he
  rw [he, mul_comm 2 r, pow_mul, Nat.pow_mod] at hf
  have h := Nat.mod_lt (x^r) (by decide : 0 < 4)
  generalize x^r % 4 = a at *
  interval_cases a <;> contradiction

theorem cube_mod {p x : ℕ} (hp : p.Prime) (hr : p%3 = 2)
    (hc : p ∣ x^3 + 1) : p ∣ x+1 := by
  have : Fact p.Prime := ⟨hp⟩
  let z := -(x : ZMod p)
  have hz : z^3 = 1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr hc
    push_cast at h
    unfold z
    linear_combination -h
  have hp2 : (p/3+1)*3 = p+1 := by omega
  have h1 : z^(p+1) = 1 := by rw [← hp2, mul_comm, pow_mul, hz, one_pow]
  rw [pow_succ, ZMod.pow_card] at h1
  have he : z = 1 := by rw [pow_succ,sq,h1,one_mul] at hz; exact hz
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  unfold z at he
  linear_combination -he

theorem cube_envelope {k m p x : ℕ} (hp : p.Prime) (hr : p%3 = 2)
    (hk : 0 < k) (hm : 0 < m) (hd : p ∣ k) (hf : value k m = x^3) :
    ∃ a : ℕ, 0 < a ∧ x+1 = a*p ∧ p-1 ∣ (a-1)^3+1 ∧ k ∣ x^3+1 := by
  have h := index_dvd hk hm
  have h' := pred_dvd hp hk hm hd
  rw [hf] at h h'
  obtain ⟨a,ha⟩ := cube_mod hp hr (hd.trans h)
  have hpos : 0 < a := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at ha; omega)
  refine ⟨a,hpos,ha.trans (mul_comm _ _),?_,h⟩
  have he : x = (a-1) + (p-1)*a := by
    have hpp : 1 ≤ p := hp.pos
    rw [Nat.sub_mul,one_mul]
    have hab : a ≤ p*a := Nat.le_mul_of_pos_left _ hpp
    omega
  have hx : x ≡ a-1 [MOD p-1] := by
    rw [he]
    exact (Nat.ModEq.refl _).add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _))
      |>.trans (by rw [add_zero])
  exact (((hx.pow 3).add (Nat.ModEq.refl 1)).dvd_iff dvd_rfl).mp h'

theorem polynomial {a : ℕ} (ha : 0 < a) :
    (a-1)^3+1 = a*((a-1)*(a-2)+1) := by
  rcases a with _|_|b
  · omega
  · decide
  · simp only [Nat.add_sub_cancel]
    rw [show b+1+1-2=b by omega]
    ring

theorem valuation_obstruction {p t m : ℕ} (hp : p.Prime) (ht : 0 < t) (hlt : t < p)
    (hm : 0 < m) (hne : ¬p ∣ m.totient) (u : ℕ) :
    value (p*t) m + 1 ≠ u^2 := by
  have ht' : ¬ p ∣ t.totient :=
    Nat.not_dvd_of_pos_of_lt (Nat.totient_pos.mpr ht) ((Nat.totient_le t).trans_lt hlt)
  have ha : ¬p ∣ (p-1)*(t*t.totient)*m.totient := by
    have hp2 := hp.two_le
    simp only [hp.dvd_mul, hne, ht', Nat.not_dvd_of_pos_of_lt ht hlt,
      Nat.not_dvd_of_pos_of_lt (by omega : 0 < p-1) (by omega : p-1 < p), or_self]
    simp
  rw [factor hp ht hlt hm,phi_square, mul_assoc p, mul_assoc p]
  intro he
  have hd : p ∣ u^2 := ⟨_,he.symm⟩
  obtain ⟨v,rfl⟩ := hp.dvd_of_dvd_pow hd
  apply ha
  rw [show (p*v)^2 = p*(p*v^2) by ring] at he
  exact ⟨_, Nat.mul_left_cancel hp.pos he⟩

end Sun233.Large
#print axioms Sun233.Large.cube_envelope
#print axioms Sun233.Large.valuation_obstruction
