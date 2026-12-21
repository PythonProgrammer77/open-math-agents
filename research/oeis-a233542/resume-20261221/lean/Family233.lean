import Arithmetic233

/-! An unbounded number of composite values one below a square, on
inputs that are themselves squares. This concerns a subcount of the
shifted squares, not an upper bound on the number of prime witnesses. -/
namespace Sun233

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d15c0e31c36277801bb3b2f81789095bf05a198d/proofs/Erdos821.erdos_821.variants.pillai.lean#L64-L69 (via LTS Wiki)
lemma totient_mul_of_dvd {D E : ℕ} (hE : E ≠ 0) (h : E ∣ D) :
    Nat.totient (D * E) = E * Nat.totient D := by
  have he := Nat.totient_gcd_mul_totient_mul D E
  rw [Nat.gcd_eq_right h] at he
  exact Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hE))
    (he.trans (by ring))

theorem scaled_pair {u v D : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hd : 3 ≤ D) (hdu : u ∣ D) (hdv : v ∣ D) :
    ∃ t : ℕ, 3 ≤ t ∧ value (D*u) ((D*v)^2) + 1 = t^2 ∧
      ¬ (value (D*u) ((D*v)^2)).Prime := by
  let t := D * (D.totient * u * v)
  have ht : 3 ≤ t := hd.trans
    (Nat.le_mul_of_pos_right D (Nat.mul_pos
      (Nat.mul_pos (Nat.totient_pos.mpr (by omega)) hu) hv))
  have he : value (D*u) ((D*v)^2) + 1 = t^2 := by
    rw [successor (by positivity) (by positivity), phi_square, phi_square,
        totient_mul_of_dvd hu.ne' hdu, totient_mul_of_dvd hv.ne' hdv]
    unfold t
    ring
  refine ⟨t, ht, he, ?_⟩
  have eq : value (D*u) ((D*v)^2) = (t+1)*(t-1) := by
    rw [← Nat.sq_sub_sq, one_pow]
    omega
  rw [eq]
  exact Nat.not_prime_mul (by omega) (by omega)

theorem many_legs (T : ℕ) :
    ∃ (R : ℕ) (legs : Finset ℕ), 0 < R ∧ T = legs.card ∧
      ∀ u ∈ legs, 0 < u ∧ ∃ v : ℕ, 0 < v ∧ u^2 + v^2 = R^2 := by
  let R := ((T+1)^2+1).factorial
  let I := Finset.Icc 2 (T+1)
  let b := fun j : ℕ => R / (j^2+1)
  let u := fun j : ℕ => b j * (2*j)
  have hr : 0 < R := Nat.factorial_pos _
  have hb : ∀ j ∈ I, b j * (j^2+1) = R := by
    intro j hj
    exact Nat.div_mul_cancel (Nat.dvd_factorial (by omega)
      (Nat.add_le_add_right (Nat.pow_le_pow_left (Finset.mem_Icc.mp hj).2 2) 1))
  have hid (j : ℕ) (hj : j ∈ I) : u j * (j^2+1) = R * (2*j) := by
    unfold u
    rw [mul_right_comm, hb j hj]
  have hinj : Set.InjOn u (↑I : Set ℕ) := by
    intro i hi j hj h
    have hij : (2*i)*(j^2+1) = (2*j)*(i^2+1) := by
      apply Nat.eq_of_mul_eq_mul_left hr
      rw [← mul_assoc, ← hid i hi, h, mul_right_comm, hid j hj, mul_assoc]
    have il := (Finset.mem_Icc.mp hi).1
    have jl := (Finset.mem_Icc.mp hj).1
    have hgt : 1 < i*j := lt_of_lt_of_le (by decide : 1 < 2*2) (Nat.mul_le_mul il jl)
    have hc : i*(i*j-1) = j*(i*j-1) := by
      rw [Nat.mul_sub, Nat.mul_sub, mul_one, mul_one]
      have hi' : i ≤ i*(i*j) := Nat.le_mul_of_pos_right _ (by omega)
      have hj' : j ≤ j*(i*j) := Nat.le_mul_of_pos_right _ (by omega)
      have he : i*(i*j)+j = j*(i*j)+i := by nlinarith only [hij]
      omega
    exact Nat.eq_of_mul_eq_mul_right (by omega) hc
  refine ⟨R, I.image u, hr, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
    omega
  intro a ha
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
  have j2 := (Finset.mem_Icc.mp hj).1
  have hbj := hb j hj
  have hpos : 0 < b j := Nat.pos_of_ne_zero fun h => by rw [h,zero_mul] at hbj; omega
  have hj2 : 1 < j^2 := by nlinarith
  refine ⟨by unfold u; positivity, b j*(j^2-1), by exact Nat.mul_pos hpos (by omega), ?_⟩
  have hpy : (2*j)^2+(j^2-1)^2 = (j^2+1)^2 := by
    set c := j^2-1
    have hh : j^2 = c+1 := by omega
    rw [mul_pow, hh]
    ring
  calc (u j)^2 + (b j*(j^2-1))^2 = b j^2*((2*j)^2+(j^2-1)^2) := by unfold u; ring
    _ = R^2 := by rw [hpy, ← mul_pow, hbj]

open scoped Classical in
theorem unbounded_defects (T : ℕ) :
    ∃ N : ℕ, 5 < N^2 ∧
    T ≤ ((Finset.Icc 1 (Nat.sqrt (N^2-1))).filter fun k =>
      ∃ t : ℕ, 3 ≤ t ∧ value k (N^2-k^2) + 1 = t^2 ∧
       ¬ (value k (N^2-k^2)).Prime).card := by
  obtain ⟨R, legs, hr, ht, hyp⟩ := many_legs T
  let D := 3 * R.factorial
  have hd : 3 ≤ D := Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
  have hN : 3 ≤ D*R := hd.trans (Nat.le_mul_of_pos_right _ hr)
  refine ⟨D*R, by nlinarith, ?_⟩
  rw [ht]
  apply Finset.card_le_card_of_injOn (fun u => D*u)
  · intro u hu
    obtain ⟨hu',v,hv,he⟩ := hyp u hu
    have hl : u ≤ R := by nlinarith
    have hvl : v ≤ R := by nlinarith
    have heq : (D*u)^2 + (D*v)^2 = (D*R)^2 := by
      rw [mul_pow D u, mul_pow D v, ← mul_add, he, mul_pow D R]
    have hpos : 0 < (D*v)^2 := by positivity
    have hsub : (D*R)^2 - (D*u)^2 = (D*v)^2 := by omega
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos (by omega) hu', Nat.le_sqrt.mpr ?_⟩, ?_⟩
    · change (D*u)*(D*u) ≤ (D*R)^2 - 1
      rw [← sq]
      omega
    · rw [hsub]
      exact scaled_pair hu' hv hd (dvd_mul_of_dvd_right (Nat.dvd_factorial hu' hl) 3)
        (dvd_mul_of_dvd_right (Nat.dvd_factorial hv hvl) 3)
  · intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < D) h

end Sun233
#print axioms Sun233.unbounded_defects
