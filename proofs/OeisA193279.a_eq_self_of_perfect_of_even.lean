import FormalConjectures.OEIS.«193279»

open Finset Nat ArithmeticFunction

theorem OMA.solution : type_of% @OeisA193279.a_eq_self_of_perfect_of_even := by
  intro n hp he
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hp.2.ne'
  let p := 2 ^ (k + 1) - 1
  have hP : p + 1 = 2 ^ (k + 1) := Nat.sub_add_cancel Nat.one_le_two_pow
  have hs : sigma 1 (2 ^ k) = p := by
    rw [sigma_one_apply_prime_pow prime_two, Nat.geomSum_eq le_rfl]; omega
  have h := (perfect_iff_sum_divisors_eq_two_mul hp.2).1 hp
  rw [← sigma_one_apply, isMultiplicative_sigma.map_mul_of_coprime
    ((Nat.coprime_two_left.2 hm).pow_left k), hs] at h
  have h' : p * sigma 1 m = (p + 1) * m := by rw [h, hP]; ring
  obtain ⟨j, rfl⟩ : p ∣ m :=
    (show p.Coprime (p + 1) by simp).dvd_of_dvd_mul_left ⟨_, h'.symm⟩
  have hk : k ≠ 0 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hm) (by simpa using he)
  have hp1 : 1 < p := by
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show 2 ≤ k + 1 by omega)
    omega
  have hp0 : 0 < p := by omega
  have hj : ∑ d ∈ (p * j).properDivisors, d = j := by
    have := sum_divisors_eq_sum_properDivisors_add_self (n := p * j)
    rw [← sigma_one_apply] at this
    nlinarith
  have hj0 : 0 < j := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  have hcases := sum_properDivisors_dvd (by rw [hj]; exact dvd_mul_left j p)
  rw [hj] at hcases
  obtain rfl := hcases.resolve_right (by nlinarith)
  rw [mul_one] at hp ⊢
  unfold OeisA193279.a
  suffices (2 ^ k * p).properDivisors.powerset.image (fun s => ∑ i ∈ s, i) = range (2 ^ k * p + 1) by simp [this]

  ext x
  simp only [mem_image, mem_powerset, mem_range]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact Nat.lt_succ_of_le ((sum_le_sum_of_subset hs).trans_eq hp.1)
  · intro hx
    rcases (Nat.le_of_lt_succ hx).eq_or_lt with rfl | hx
    · exact ⟨_, Subset.rfl, hp.1⟩
    have hq : x / p < 2 ^ k := Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hx)
    have hr := Nat.mod_lt x hp0
    let A := (x % p).bitIndices.toFinset.image (2 ^ ·)
    let B := (x / p).bitIndices.toFinset.image (p * 2 ^ ·)
    refine ⟨A ∪ B, ?_, ?_⟩
    · intro a ha
      rw [mem_properDivisors]
      simp only [A, B, mem_union, mem_image, List.mem_toFinset] at ha
      rcases ha with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · have := two_pow_le_of_mem_bitIndices hi
        have hik : i ≤ k := Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 (by omega))
        exact ⟨(pow_dvd_pow 2 hik).mul_right p, by nlinarith [Nat.one_le_two_pow (n := k)]⟩
      · have := two_pow_le_of_mem_bitIndices hi
        have hik : i < k := (Nat.pow_lt_pow_iff_right (by simp)).1 (this.trans_lt hq)
        exact ⟨by rw [mul_comm p]; exact mul_dvd_mul_right (pow_dvd_pow 2 hik.le) p,
          by nlinarith [(two_pow_le_of_mem_bitIndices hi).trans_lt hq]⟩
    · have d : Disjoint A B := by
        simp only [A, B, disjoint_left, mem_image, List.mem_toFinset]
        rintro _ ⟨i, hi, rfl⟩ ⟨l, hl, h⟩
        have := two_pow_le_of_mem_bitIndices hi
        have := Nat.one_le_two_pow (n := l)
        nlinarith
      rw [sum_union d]
      dsimp [A, B]
      rw [sum_image (Nat.pow_right_injective le_rfl).injOn,
        sum_image (g := fun i => p * 2 ^ i) ((mul_right_injective₀ hp0.ne').comp (Nat.pow_right_injective le_rfl)).injOn, ← mul_sum,
        sum_toFinset_bitIndices_two_pow, sum_toFinset_bitIndices_two_pow, Nat.mod_add_div]
