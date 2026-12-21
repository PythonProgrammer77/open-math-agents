import Table233

/-! A finite family with a common prime of 5820 bits. -/
namespace Sun233

private theorem strip {a b d : ℕ} (h : a < b) :
    ∃ u : ℕ, Odd u ∧ 2^a + 2^b*d = 2^a*u := by
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (show a+1 ≤ b from h)
  refine ⟨2*(2^v*d)+1, ⟨2^v*d, rfl⟩, ?_⟩
  rw [hv, pow_add, pow_succ]
  ring

private theorem phi_pow_two (a : ℕ) : (2^a).totient = 2^(a-1) := by
  rcases a with _|a
  · simp
  rw [Nat.totient_prime_pow Nat.prime_two (by omega : 0 < a+1), show 2-1 = (1:ℕ) by rfl,
    mul_one]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
set_option exponentiation.threshold 8192 in
theorem many_examples :
    ∃ I : Finset ℕ, 2^617 < I.card ∧ ∀ n ∈ I, 2^5812 < n ∧
      ∃ k m : ℕ, 1 ≤ k ∧ k ≤ 16 ∧ 0 < m ∧ n = k^2 + m ∧
        (Nat.totient (k^2)*Nat.totient m - 1).Prime := by
  classical
  obtain ⟨ds, hcard, hds⟩ := choices selected tableGood
  have aux (d : ℕ) : ∃ s : ℕ, d ∈ ds → s ≤ 3065 ∧
      d.totient = 2^s * oddPart selected := by
    by_cases hd : d ∈ ds
    · obtain ⟨s,hs,he⟩ := (hds d hd).2
      exact ⟨s, fun _ => ⟨tableCap ▸ hs, he⟩⟩
    · exact ⟨0, fun h => (hd h).elim⟩
  choose s hs using aux
  let b (j d : ℕ) := 3081 - (2*j-1) - s d
  let f (x : ℕ × ℕ) := 2^(2*x.1) + 2^(b x.1 x.2)*x.2
  let P := (Finset.range 5) ×ˢ ds
  have bbig (j d : ℕ) (hj : j < 5) (hd : d ∈ ds) : 2*j < b j d := by
    have := (hs d hd).1
    dsimp [b]
    omega
  have hinj : Set.InjOn f (↑P : Set (ℕ × ℕ)) := by
    rintro ⟨j,d⟩ hx ⟨l,c⟩ hy he
    obtain ⟨hj,hd⟩ := Finset.mem_product.mp hx
    obtain ⟨hl,hc⟩ := Finset.mem_product.mp hy
    obtain ⟨u,hu,he1⟩ := strip (d:=d) (bbig j d (Finset.mem_range.mp hj) hd)
    obtain ⟨v,hv,he2⟩ := strip (d:=c) (bbig l c (Finset.mem_range.mp hl) hc)
    change 2^(2*j)+2^(b j d)*d = 2^(2*l)+2^(b l c)*c at he
    have he3 := (unique_odd_mul hu hv (he1.symm.trans (he.trans he2))).1
    have hjl : j = l := by omega
    subst l
    have hdc := (unique_odd_mul (hds d hd).1 (hds c hc).1 (Nat.add_left_cancel he)).2
    rw [hdc]
  refine ⟨P.image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_range, hcard]
    exact tableSize
  intro n hn
  obtain ⟨⟨j,d⟩,hx,rfl⟩ := Finset.mem_image.mp hn
  obtain ⟨hj,hd⟩ := Finset.mem_product.mp hx
  have hj' : j < 5 := Finset.mem_range.mp hj
  have hb := bbig j d hj' hd
  have hod : Odd d := (hds d hd).1
  have hdpos : 0 < d := Nat.pos_of_ne_zero (by intro he; rw [he] at hod; simp at hod)
  let m := 2^(b j d)*d
  have he : f (j,d) = (2^j)^2 + m := by dsimp [f,m]; rw [mul_comm 2 j, pow_mul]
  have hw : ((2^j)^2).totient * m.totient = 2^3080 * oddPart selected := by
    have hsu : 2*j-1+(b j d-1+s d) = 3080 := by
      dsimp [b] at hb ⊢
      omega
    unfold m
    rw [← pow_mul, mul_comm j 2, Nat.totient_mul ((Nat.coprime_two_left.mpr hod).pow_left _),
      phi_pow_two, phi_pow_two, (hs d hd).2, ← mul_assoc (2^(b j d-1)),
      ← pow_add, ← mul_assoc, ← pow_add, hsu]
  constructor
  · have hh : 2^5819 ≤ ((2^j)^2).totient * m.totient := by rw [hw]; decide +kernel
    have hm : 2^5812 ≤ m := by
      rw [← pow_mul, mul_comm j 2, phi_pow_two] at hh
      have hh' : 2^7 * 2^5812 ≤ 2^7 * m := by
        rw [← pow_add]
        exact hh.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega : 2*j-1 ≤ 7))
          (Nat.totient_le _))
      exact Nat.le_of_mul_le_mul_left hh' (by decide)
    rw [he]
    exact lt_of_le_of_lt hm (Nat.lt_add_of_pos_left (by positivity))
  · refine ⟨2^j,m, Nat.one_le_pow _ _ (by decide),
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : j ≤ 4),
      Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) hdpos, he, ?_⟩
    rw [hw, tableEq]
    exact certified_prime

end Sun233
#print axioms Sun233.many_examples
