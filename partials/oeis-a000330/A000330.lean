import OMAStatements.S_oeis_a000330

/-! Partial results on the three-summand pyramidal conjecture. -/

namespace PyramidalPartial

open OMA.S_oeis_a000330

-- Denominator-clearing lemma from the project's reduction oeis-a000330.R3.H2.R1.
private theorem six_mul_pyramidal (r : ℕ) (n : ℤ) :
    6 * generalizedPolygonalPyramidal r n =
      ((r : ℤ) - 2) * n ^ 3 + 3 * n ^ 2 + (5 - (r : ℤ)) * n := by
  have pair_even := Int.two_dvd_mul_add_one n
  have triple_even : (2 : ℤ) ∣ (n - 1) * n * (n + 1) := by
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right pair_even _
  have triple_three : (3 : ℤ) ∣ (n - 1) * n * (n + 1) := by
    have residues : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases residues with zero | one | two
    · have divides : (3 : ℤ) ∣ n := Int.dvd_of_emod_eq_zero zero
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right divides _) _
    · have divides : (3 : ℤ) ∣ n - 1 := Int.dvd_of_emod_eq_zero (by omega)
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left divides _) _
    · have divides : (3 : ℤ) ∣ n + 1 := Int.dvd_of_emod_eq_zero (by omega)
      exact dvd_mul_of_dvd_right divides _
  have triple_six : (6 : ℤ) ∣ (n - 1) * n * (n + 1) := by omega
  have pair_six : (6 : ℤ) ∣ 3 * (n * (n + 1)) := by omega
  have numerator_six : (6 : ℤ) ∣ n * (n + 1) * (((r : ℤ) - 2) * n - ((r : ℤ) - 5)) := by
    rw [show n * (n + 1) * (((r : ℤ) - 2) * n - ((r : ℤ) - 5)) =
      ((r : ℤ) - 2) * ((n - 1) * n * (n + 1)) + 3 * (n * (n + 1)) by ring]
    exact dvd_add (dvd_mul_of_dvd_right triple_six _) pair_six
  rw [generalizedPolygonalPyramidal, mul_comm 6, Int.ediv_mul_cancel numerator_six]
  ring

/-- The order-dependent cubic terms cancel on this Pell conic. -/
private theorem pell_sum (r : ℕ) (s v : ℤ) (h : 25 * s^2 - 6*v^2 = 1) :
    2 * (generalizedPolygonalPyramidal r (s+v) +
      generalizedPolygonalPyramidal r (s-v) + generalizedPolygonalPyramidal r (-3*s))
      = 11*s^2 + 2*v^2 - s := by
  have e : 6 * (generalizedPolygonalPyramidal r (s+v) +
      generalizedPolygonalPyramidal r (s-v) + generalizedPolygonalPyramidal r (-3*s))
      = 3*(11*s^2 + 2*v^2 - s) := by
    linear_combination six_mul_pyramidal r (s+v) + six_mul_pyramidal r (s-v) +
      six_mul_pyramidal r (-3*s) - ((r:ℤ)-2)*s*h
  omega

/-- Multiplication by (49 + 20√6)^9 on 5s + v√6 preserves both residues mod 17. -/
private theorem large_pell_points (N : ℕ) :
    ∃ s v : ℤ, (N : ℤ) < s ∧ 0 ≤ v ∧ 25*s^2-6*v^2=1 ∧ s % 17=12 ∧ v % 17=11 := by
  induction N with
  | zero => exact ⟨97, 198, by decide, by decide, by decide, by decide, by decide⟩
  | succ N ih =>
    obtain ⟨s,v,hs,hv,hpell,hsmod,hvmod⟩ := ih
    let a : ℤ := 416483346590304049
    let b : ℤ := 34005722850432036
    -- The unit is a + 5b√6.
    refine ⟨a*s + 6*b*v, 25*b*s + a*v, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [a,b]; omega
    · dsimp [a,b]; omega
    · dsimp [a,b]; linear_combination hpell
    · dsimp [a,b]; omega
    · dsimp [a,b]; omega

private theorem cancel_two_mod_seventeen (z : ℤ) (h : (2*z)%17 = 12) : z%17=6 := by omega

/-- Arbitrarily large targets 6 modulo 17 have a single triple that works for every order. -/
theorem unbounded_common_triples (N : ℕ) :
    ∃ z a b c : ℤ, (N : ℤ) < z ∧ z % 17 = 6 ∧
      ∀ r : ℕ, 3 ≤ r → z = generalizedPolygonalPyramidal r a +
        generalizedPolygonalPyramidal r b + generalizedPolygonalPyramidal r c := by
  obtain ⟨s,v,hs,hv,h,hsmod,hvmod⟩ := large_pell_points N
  let z := generalizedPolygonalPyramidal 4 (s+v) +
    generalizedPolygonalPyramidal 4 (s-v) + generalizedPolygonalPyramidal 4 (-3*s)
  have hz : 2*z=11*s^2+2*v^2-s := pell_sum 4 s v h
  refine ⟨z,s+v,s-v,-3*s, ?_, ?_, fun r _ => ?_⟩
  · have hs1 : 1 ≤ s := by omega
    nlinarith [mul_nonneg (show 0 ≤ s by omega) (sub_nonneg.mpr hs1), sq_nonneg v]
  · have he : 2*z ≡ 11*12^2+2*11^2-12 [ZMOD 17] := by
      rw [hz]
      have sm : s ≡ 12 [ZMOD 17] := hsmod
      have vm : v ≡ 11 [ZMOD 17] := hvmod
      exact (((Int.ModEq.refl 11).mul (sm.pow 2)).add ((Int.ModEq.refl 2).mul (vm.pow 2))).sub sm
    change (2*z)%17 = _ at he
    exact cancel_two_mod_seventeen z (by simpa using he)
  · have := pell_sum r s v h
    exact (mul_right_inj' (by decide : (2:ℤ) ≠ 0)).mp (hz.trans this.symm)

/-- Neither a square nor a square plus one can be 6 modulo 17. -/
theorem outside_square_families {z : ℤ} (hz : z % 17 = 6) (t : ℤ) :
    z ≠ t^2 ∧ z ≠ t^2+1 := by
  have h := ((Int.mod_modEq t 17).pow 2)
  change (t%17)^2%17 = t^2%17 at h
  have hr : 0 ≤ t%17 := Int.emod_nonneg _ (by decide)
  have hl : t%17 < 17 := Int.emod_lt_of_pos _ (by decide)
  interval_cases (t%17) <;> norm_num at h <;> omega

/-- Earlier work gives targets with 6z = 29d²−3d−2. They miss this entire residue class. -/
theorem outside_previous_conic {z : ℤ} (hz : z % 17 = 6) (d : ℤ) :
    6*z ≠ 29*d^2 - 3*d - 2 := by
  intro he
  have hm : d ≡ d%17 [ZMOD 17] := (Int.mod_modEq _ _).symm
  have target := ((Int.ModEq.refl 6).mul (show z ≡ 6 [ZMOD 17] from hz))
  rw [he] at target
  have right := ((((Int.ModEq.refl 29).mul (hm.pow 2)).sub ((Int.ModEq.refl 3).mul hm)).sub (Int.ModEq.refl 2)).symm.trans target
  change (29*(d%17)^2 - 3*(d%17) - 2)%17 = (6*6)%17 at right
  have hr := Int.emod_nonneg d (by decide : (17:ℤ) ≠ 0)
  have hl := Int.emod_lt_of_pos d (by decide : (0:ℤ) < 17)
  interval_cases (d%17) <;> norm_num at right

private def slope (t : ℤ) := generalizedPolygonalPyramidal 4 t - generalizedPolygonalPyramidal 3 t

private lemma slope_formula (t : ℤ) : 6*slope t = t^3 - t := by
  unfold slope
  linear_combination six_mul_pyramidal 4 t - six_mul_pyramidal 3 t

private lemma order_formula (r : ℕ) (t : ℤ) :
    2*generalizedPolygonalPyramidal r t = 2*((r:ℤ)-2)*slope t + t*(t+1) := by
  have : 3*(2*generalizedPolygonalPyramidal r t - (2*((r:ℤ)-2)*slope t + t*(t+1))) = 0 := by
    linear_combination six_mul_pyramidal r t - ((r:ℤ)-2)*slope_formula t
  omega

private lemma pair_nonnegative (t : ℤ) : 0 ≤ t*(t+1) := by
  by_cases h : 0 ≤ t
  · exact mul_nonneg h (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

private lemma small_values (t : ℤ) (h : t*(t+1) ≤ 12) :
    (t*(t+1) = 0 ∧ t^3-t = 0) ∨
    (t*(t+1) = 2 ∧ (t^3-t = 0 ∨ t^3-t = -6)) ∨
    (t*(t+1) = 6 ∧ (t^3-t = 6 ∨ t^3-t = -24)) ∨
    (t*(t+1) = 12 ∧ (t^3-t = 24 ∨ t^3-t = -60)) := by
  have hlo : -4 ≤ t := by
    by_contra! low
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (by omega : t-4 ≤ 0) (by omega : t+5 ≤ 0)]
  have hhi : t ≤ 3 := by
    by_contra! high
    nlinarith [mul_nonneg (by omega : 0 ≤ t-4) (by omega : 0 ≤ t+5)]
  interval_cases t <;> decide

/-- Above order z+2, a triple either works for all orders or has a large index. -/
theorem common_or_large (r : ℕ) (hr : 3 ≤ r) (z a b c B : ℤ)
    (hz : z < (r:ℤ)-2) (ha : |a| ≤ B) (hb : |b| ≤ B) (hc : |c| ≤ B)
    (h : z = generalizedPolygonalPyramidal r a + generalizedPolygonalPyramidal r b +
      generalizedPolygonalPyramidal r c) :
    (∀ j : ℕ, z = generalizedPolygonalPyramidal j a + generalizedPolygonalPyramidal j b +
      generalizedPolygonalPyramidal j c) ∨ 2*((r:ℤ)-2+z) ≤ 3*B*(B+1) := by
  let k := slope a + slope b + slope c
  let q := a*(a+1)+b*(b+1)+c*(c+1)
  have evaluate (j : ℕ) : 2 * (generalizedPolygonalPyramidal j a +
      generalizedPolygonalPyramidal j b + generalizedPolygonalPyramidal j c) =
      2*((j:ℤ)-2)*k+q := by
    dsimp [k,q]; linear_combination order_formula j a + order_formula j b + order_formula j c
  have eqn := evaluate r
  rw [← h] at eqn
  by_cases hk : k = 0
  · left; intro j; have ej := evaluate j
    rw [hk, mul_zero, zero_add] at eqn ej
    omega
  · right
    have hq : 0 ≤ q := add_nonneg (add_nonneg (pair_nonnegative a) (pair_nonnegative b)) (pair_nonnegative c)
    have hd : (0:ℤ) ≤ (r:ℤ)-2 := by
      have h3 : (3:ℤ) ≤ r := by exact_mod_cast hr
      omega
    have hneg : k ≤ -1 := by
      by_contra! hb
      nlinarith [mul_nonneg hd (by omega : 0 ≤ k-1)]
    have lower := mul_nonneg hd (show 0 ≤ -1-k by omega)
    have upper (t : ℤ) (ht : |t| ≤ B) : t*(t+1) ≤ B*(B+1) := by
      obtain ⟨hlo,hhi⟩ := abs_le.mp ht
      nlinarith [mul_nonneg (show 0 ≤ B-t by omega) (show 0 ≤ B+t+1 by omega)]
    dsimp [q] at eqn
    nlinarith only [eqn, lower, upper a ha, upper b hb, upper c hc]

/-- Already for the positive target 6 the maximum index must grow with the order. -/
theorem height_for_six (r : ℕ) (hr : 9 ≤ r) (a b c B : ℤ)
    (ha : |a| ≤ B) (hb : |b| ≤ B) (hc : |c| ≤ B)
    (h : (6 : ℤ) = generalizedPolygonalPyramidal r a +
      generalizedPolygonalPyramidal r b + generalizedPolygonalPyramidal r c) :
    2*(r:ℤ) + 8 ≤ 3*B*(B+1) := by
  have hz : (6:ℤ) < (r:ℤ)-2 := by omega
  rcases common_or_large r (by omega) 6 a b c B hz ha hb hc h with common | large
  · exfalso
    let k := slope a + slope b + slope c
    let q := a*(a+1)+b*(b+1)+c*(c+1)
    have eval (j : ℕ) : 12 = 2*((j:ℤ)-2)*k+q := by
      dsimp [k,q]
      linear_combination 2*common j + order_formula j a + order_formula j b + order_formula j c
    have e3 := eval 3
    have e4 := eval 4
    norm_num at e3 e4
    have hk : k = 0 := by omega
    have eqn : q = 12 := by omega
    dsimp [q] at eqn
    have ha' := small_values a (by linarith [pair_nonnegative b, pair_nonnegative c])
    have hb' := small_values b (by linarith [pair_nonnegative a, pair_nonnegative c])
    have hc' := small_values c (by linarith [pair_nonnegative a, pair_nonnegative b])
    have vanished : a^3-a + (b^3-b) + (c^3-c) = 0 := by
      dsimp [k] at hk
      linarith only [hk, slope_formula a, slope_formula b, slope_formula c]
    omega
  · linarith

/-- The same triple represents 90905 at every polygonal order. -/
theorem common_example (r : ℕ) :
    (90905 : ℤ) = generalizedPolygonalPyramidal r 295 +
      generalizedPolygonalPyramidal r (-101) + generalizedPolygonalPyramidal r (-291) := by
  have h := pell_sum r 97 198 (by decide)
  norm_num at h
  omega


/-- A fixed target z has witnesses (a,−a,−2) at every order a²+3−z ≥ 3. -/
theorem growing_orders_formula (r : ℕ) (a : ℤ) :
    generalizedPolygonalPyramidal r a + generalizedPolygonalPyramidal r (-a) +
      generalizedPolygonalPyramidal r (-2) = a^2 + 3 - (r:ℤ) := by
  have e : 6*(generalizedPolygonalPyramidal r a + generalizedPolygonalPyramidal r (-a) +
      generalizedPolygonalPyramidal r (-2) - (a^2 + 3 - (r:ℤ))) = 0 := by
    linear_combination six_mul_pyramidal r a + six_mul_pyramidal r (-a) + six_mul_pyramidal r (-2)
  omega

/-- For each fixed integer target the three-summand conclusion holds at arbitrarily large orders. -/
theorem unbounded_orders (z : ℤ) (R : ℕ) :
    ∃ r : ℕ, R < r ∧ 3 ≤ r ∧ ∃ a b c : ℤ, z = generalizedPolygonalPyramidal r a +
        generalizedPolygonalPyramidal r b + generalizedPolygonalPyramidal r c := by
  let a : ℤ := R + |z| + 3
  have ha : 1 ≤ a := by dsimp [a]; have := abs_nonneg z; omega
  have hsq : a ≤ a^2 := by nlinarith [mul_nonneg (show 0 ≤ a by omega) (show 0 ≤ a-1 by omega)]
  let r := (a^2 + 3 - z).toNat
  have hR : (R:ℤ) + 3 ≤ a^2 + 3 - z := by
    dsimp [a] at hsq ⊢
    linarith [le_abs_self z]
  have hr : (r:ℤ) = a^2 + 3 - z := Int.toNat_of_nonneg (by omega)
  refine ⟨r, by omega, by omega, a, -a, -2, ?_⟩
  rw [growing_orders_formula, hr]
  ring

/-- The second difference of the tetrahedral polynomial is linear. -/
theorem tetrahedral_four (z : ℤ) :
    z = generalizedPolygonalPyramidal 3 z + generalizedPolygonalPyramidal 3 (-z-1) +
      generalizedPolygonalPyramidal 3 (-z-1) + generalizedPolygonalPyramidal 3 (z-2) := by
  have s := six_mul_pyramidal 3 z
  have t := six_mul_pyramidal 3 (-z-1)
  have u := six_mul_pyramidal 3 (z-2)
  norm_num at s t u
  nlinarith only [s,t,u]

private lemma six_square (t : ℤ) : 6 * generalizedPolygonalPyramidal 4 t = t*(t+1)*(2*t+1) := by
  linear_combination six_mul_pyramidal 4 t

/-- Every integer is a sum of four generalized square pyramidal numbers. -/
theorem square_four (z : ℤ) : ∃ a b c d : ℤ,
    z = generalizedPolygonalPyramidal 4 a + generalizedPolygonalPyramidal 4 b +
        generalizedPolygonalPyramidal 4 c + generalizedPolygonalPyramidal 4 d := by
  by_cases ho : z % 2 = 1
  · let k := z / 2
    have hz : z = 2*k+1 := by dsimp [k]; omega
    refine ⟨k+1, -k-1, -k-1, k-1, hz.trans ?_⟩
    nlinarith only [six_square (k+1), six_square (-k-1), six_square (k-1)]
  let k := z / 4
  by_cases h : z % 4 = 0
  · have hz : z = 4*k := by dsimp [k]; omega
    refine ⟨k+1, -k-1, -k, k-2, hz.trans ?_⟩
    nlinarith only [six_square (k+1), six_square (-k-1), six_square (-k), six_square (k-2)]
  · have hz : z = 4*k+2 := by dsimp [k]; omega
    refine ⟨2*k+4,-(2*k+4),-k-4,k-1,hz.trans ?_⟩
    nlinarith only [six_square (2*k+4), six_square (-(2*k+4)), six_square (-k-4), six_square (k-1)]

/-- A polynomial family of representations with exactly three available summands. -/
theorem square_quadratic_family (h j k : ℤ) :
    let A := 2*h+1
    let w := 2*j+1
    let D := 192*A*k^3-3*w*k
    2 * generalizedPolygonalPyramidal 4 h + generalizedPolygonalPyramidal 4 j +
        A * (4 - 3*w^2) * k^2 =
      generalizedPolygonalPyramidal 4 (h+D) + generalizedPolygonalPyramidal 4 (h-D) +
        generalizedPolygonalPyramidal 4 (j-48*A*k^2) := by
  dsimp only
  nlinarith only [six_square h, six_square j, six_square (h+(192*(2*h+1)*k^3-3*(2*j+1)*k)),
    six_square (h-(192*(2*h+1)*k^3-3*(2*j+1)*k)), six_square (j-48*(2*h+1)*k^2)]

end PyramidalPartial
