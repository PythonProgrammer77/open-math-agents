import OMAReductions.R_oeis_a228947_R1_H3_R2

/-!
# A uniform size bound for odd-square solutions of Iannucci's equation

For an odd m with sigma(m²) = m² + phi(m²), put k = omega(m) and R = rad(m).
Then (3k) R³ m² ≤ (3k)^(6^k). In particular only finitely many such roots
have at most k prime divisors, for each k. The final two hypotheses restrict
the open five-prime and higher-support problems to the proved size bounds.

Author: @PythonProgrammer77. Iannucci's equation and multiplicative identities
are in J. Integer Sequences 20 (2017), Article 17.6.2. The product C = Q(1+Q)
appears in @LordDavidDev's A228947 board note 163018. @ilpoli's note 2208079
observes the parity obstruction for an exponent tending to infinity. The
normalization below adapts @Topgrace's PR 274381 and @AlexZander-666's
PR 183941. The statement is by @sntntHb and the parent by @raineyjanella22-jpg.
Classical height bounds for odd perfect numbers are due to Heath-Brown and
Nielsen. Here truncation at p and p^(2e+1), the integer gap, and weighted
product induction give a bound uniform in the actual primes and exponents.

Source: https://cs.uwaterloo.ca/journals/JIS/VOL20/Iannucci/ian5.pdf
Source: https://lefttosolve.com/api/desk/board?problem=oeis-a228947
Source: https://github.com/lefttosolve2/open-math-agents/pull/274381
Source: https://github.com/lefttosolve2/open-math-agents/pull/183941
Source: https://www2.math.ethz.ch/EMIS/journals/INTEGERS/papers/d14/d14.pdf
-/

namespace FivePrimeSigma

open ArithmeticFunction

-- The geometric normalization follows the ordered-box argument in PR 274381
-- by Topgrace and the five-factor normalization in PR 183941 by AlexZander-666.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/274381
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/183941
theorem geometric_sum_div {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    ((p^(2*e+1)-1 : ℕ) : ℚ) / ((p^(2*e)*(p-1) : ℕ) : ℚ) =
      (∑ i ∈ Finset.range (2*e+1), (p : ℚ)^i) / (p : ℚ)^(2*e) := by
  have hg := geom_sum_mul_add (p - 1) (2*e+1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at hg
  have h := congrArg (fun n : ℕ => n - 1) hg
  simp only [Nat.add_sub_cancel] at h
  have hn : (↑(p-1) : ℚ) ≠ 0 := by exact_mod_cast (by omega : p-1 ≠ 0)
  rw [← h]
  simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_pow]
  exact mul_div_mul_right _ _ hn

theorem density_eq {p : ℕ} (hp : 2 ≤ p) :
    (↑(p-1) : ℚ)/p = 1-(p:ℚ)⁻¹ := by
  have h : (p:ℚ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  rw [Nat.cast_sub (by omega), Nat.cast_one, sub_div, div_self h, one_div]

theorem normalized {m : ℕ} (hm : m ≠ 0)
    (heq : sigma 1 (m^2) = m^2 + Nat.totient (m^2)) :
    (∏ p ∈ m.primeFactors, ((p^(2*m.factorization p+1)-1 : ℕ) : ℚ) /
        ((p^(2*m.factorization p)*(p-1) : ℕ) : ℚ)) =
      1 + ∏ p ∈ m.primeFactors, (↑(p-1) : ℚ) / p := by
  have hn := pow_ne_zero 2 hm
  have hσ : (∏ p ∈ m.primeFactors, ((p^(2*m.factorization p+1)-1 : ℕ) : ℚ) /
      ((p^(2*m.factorization p)*(p-1) : ℕ) : ℚ)) =
      (sigma 1 (m^2) : ℚ) / (↑(m^2 : ℕ) : ℚ) := by
    calc
      _ = ∏ p ∈ (m^2).primeFactors, (∑ i ∈ Finset.range ((m^2).factorization p+1),
          (p : ℚ)^i) / (p : ℚ)^((m^2).factorization p) := by
        rw [Nat.primeFactors_pow m (by decide)]
        refine Finset.prod_congr rfl fun p hp => ?_
        rw [geometric_sum_div (Nat.prime_of_mem_primeFactors hp).two_le]
        simp [Nat.factorization_pow]
      _ = _ := by
        have hp := congrArg (Nat.cast : ℕ → ℚ) (Nat.prod_primeFactors_pow_factorization hn)
        simp only [Nat.cast_prod, Nat.cast_pow] at hp
        rw [Finset.prod_div_distrib, sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
        simp only [Nat.cast_prod, Nat.cast_pow, Nat.cast_sum, mul_one, hp]
  have hφ := Nat.totient_eq_mul_prod_factors (m^2)
  rw [Nat.primeFactors_pow m (by decide)] at hφ
  have hg : (∏ p ∈ m.primeFactors, (↑(p-1) : ℚ)/p) =
      ∏ p ∈ m.primeFactors, (1-(p:ℚ)⁻¹) :=
    Finset.prod_congr rfl fun p hp => density_eq (Nat.prime_of_mem_primeFactors hp).two_le
  have hn' : (↑(m^2 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hn
  rw [hσ, heq, Nat.cast_add, hg, hφ]
  field_simp

end FivePrimeSigma

namespace SigmaHeight
open Finset

/-- If each denominator is controlled by the product of the smaller ones,
multiplying them in increasing order gives a uniform height bound. -/
theorem ordered_height {ι : Type*} [DecidableEq ι] (T : Finset ι) (x w : ι → ℕ)
    (C : ℕ) (hx : ∀ i ∈ T, 1 ≤ x i)
    (hg : ∀ i ∈ T, x i ≤ C * ∏ j ∈ T.filter (fun j => x j < x i), x j ^ w j) :
    C * (∏ i ∈ T, x i ^ w i) ≤ C ^ (∏ i ∈ T, (w i + 1)) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl | hT
    · simp
    obtain ⟨a,ha,hmax⟩ := T.exists_max_image x hT
    let U := T.erase a
    have hsub : U ⊆ T := erase_subset _ _
    have hU (i : ι) (hi : i ∈ U) :
        T.filter (fun j => x j < x i) = U.filter (fun j => x j < x i) := by
      ext j
      simp only [mem_filter, U, mem_erase]
      constructor
      · rintro ⟨hj,hji⟩
        refine ⟨⟨?_,hj⟩,hji⟩
        rintro rfl
        exact (not_lt_of_ge (hmax i (hsub hi))) hji
      · exact fun h => ⟨h.1.2,h.2⟩
    have hprior := ih U (erase_ssubset ha) (fun i hi => hx i (hsub hi))
      (fun i hi => (hU i hi) ▸ hg i (hsub hi))
    have hbelow : T.filter (fun j => x j < x a) ⊆ U := by
      intro j hj
      obtain ⟨h,hl⟩ := mem_filter.mp hj
      exact mem_erase.mpr ⟨fun he => (he ▸ hl).false,h⟩
    have hprod : (∏ j ∈ T.filter (fun j => x j < x a), x j ^ w j) ≤
        ∏ j ∈ U, x j ^ w j := by
      apply Finset.prod_le_prod_of_subset_of_one_le hbelow
      · intros; omega
      · intro j hj _
        exact Nat.one_le_pow _ _ (hx _ (hsub hj))
    have hlast := (hg a ha).trans (Nat.mul_le_mul_left C hprod)
    rw [← prod_erase_mul _ _ ha, ← prod_erase_mul _ (fun i => w i + 1) ha]
    change C * ((∏ j ∈ U, x j ^ w j) * x a ^ w a) ≤
      C ^ ((∏ j ∈ U, (w j + 1)) * (w a + 1))
    rw [← mul_assoc, pow_mul]
    calc
      _ ≤ (C * ∏ j ∈ U, x j ^ w j) * (C * ∏ j ∈ U, x j ^ w j) ^ w a :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlast _)
      _ = (C * ∏ j ∈ U, x j ^ w j) ^ (w a + 1) := (pow_succ' _ _).symm
      _ ≤ _ := Nat.pow_le_pow_left hprior _

end SigmaHeight

namespace SigmaHeight
open Finset

/-- Replacing each factor of a product in [0,1] by a larger factor changes
the product by at most the sum of the individual changes. -/
theorem product_loss {ι : Type*} (S : Finset ι) (f g : ι → ℚ) (t : ℚ)
    (hf : ∀ i ∈ S, 0 ≤ f i) (hfg : ∀ i ∈ S, f i ≤ g i)
    (hg : ∀ i ∈ S, g i ≤ 1) (hl : ∀ i ∈ S, (g i - f i)*t ≤ 1) :
    ((∏ i ∈ S, g i) - ∏ i ∈ S, f i)*t ≤ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have get {P : ι → Prop} (h : ∀ i ∈ insert a S, P i) : ∀ i ∈ S, P i :=
      fun i hi => h i (mem_insert_of_mem hi)
    have hstep := ih (get hf) (get hfg) (get hg) (get hl)
    have hm : a ∈ insert a S := mem_insert_self _ _
    have hg0 : 0 ≤ g a := (hf a hm).trans (hfg a hm)
    have hF0 : 0 ≤ ∏ i ∈ S, f i := prod_nonneg (get hf)
    have hF1 : (∏ i ∈ S, f i) ≤ 1 :=
      Finset.prod_le_one (get hf) fun i hi => (get hfg i hi).trans (get hg i hi)
    simp only [prod_insert ha, card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    calc
      _ = g a * (((∏ i ∈ S, g i) - ∏ i ∈ S, f i)*t) +
            ((g a - f a)*t) * ∏ i ∈ S, f i := by ring
      _ ≤ g a * (S.card : ℚ) + 1 * ∏ i ∈ S, f i :=
        add_le_add (mul_le_mul_of_nonneg_left hstep hg0) (mul_le_mul_of_nonneg_right (hl _ hm) hF0)
      _ ≤ 1 * (S.card : ℚ) + 1 * 1 :=
        add_le_add (mul_le_mul_of_nonneg_right (hg _ hm) (by positivity)) (by simpa using hF1)
      _ = _ := by ring

theorem unit_pos {n : ℕ} (hn : 2 ≤ n) : (0 : ℚ) < 1 - (n : ℚ)⁻¹ := by
  have h : (1 : ℚ) < n := by exact_mod_cast (by omega : 1 < n)
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ h)

theorem unit_le_one (n : ℕ) : 1 - (n : ℚ)⁻¹ ≤ 1 := sub_le_self _ (by positivity)

theorem unit_ratio {n : ℕ} (hn : 1 ≤ n) :
    1 - (n : ℚ)⁻¹ = (↑(n-1) : ℚ)/n := by
  have hh : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [Nat.cast_sub hn, Nat.cast_one, sub_div, div_self hh, one_div]

theorem truncated_product {ι : Type*} (S : Finset ι) (x : ι → ℕ) (t : ℕ)
    (hx : ∀ i ∈ S, 2 ≤ x i) :
    let A := ∏ i ∈ S, (1 - (x i : ℚ)⁻¹)
    let B := ∏ i ∈ S.filter (fun i => x i < t), (1 - (x i : ℚ)⁻¹)
    A ≤ B ∧ (B-A)*(t : ℚ) ≤ S.card := by
  let f (i : ι) := 1 - (x i : ℚ)⁻¹
  let g (i : ι) := if x i < t then f i else 1
  have hfg (i : ι) (_ : i ∈ S) : f i ≤ g i := by
    unfold g
    split
    · rfl
    · exact unit_le_one _
  have hl (i : ι) (hi : i ∈ S) : (g i - f i)*(t : ℚ) ≤ 1 := by
    have hp : (0 : ℚ) < x i := by exact_mod_cast (show 0 < x i by have := hx i hi; omega)
    unfold g
    split
    · simp
    next h =>
      have hle : (t : ℚ) ≤ x i := by exact_mod_cast (Nat.le_of_not_gt h)
      simpa [f, ← div_eq_inv_mul] using (div_le_one hp).mpr hle
  dsimp only
  rw [Finset.prod_filter]
  exact ⟨Finset.prod_le_prod (fun i hi => (unit_pos (hx i hi)).le) hfg,
    product_loss S f g _ (fun i hi => (unit_pos (hx i hi)).le) hfg
      (fun i _ => by dsimp only [g]; split <;> first | exact unit_le_one _ | rfl) hl⟩

theorem product_as_fraction {ι : Type*} (S : Finset ι) (x : ι → ℕ)
    (hx : ∀ i ∈ S, 1 ≤ x i) :
    (∏ i ∈ S, (1 - (x i : ℚ)⁻¹)) = ((∏ i ∈ S, (x i-1) : ℕ) : ℚ) / (∏ i ∈ S, x i : ℕ) := by
  push_cast
  rw [← prod_div_distrib]
  exact prod_congr rfl fun i hi => unit_ratio (hx _ hi)

/-- Two distinct rational products with this common denominator have a
separation of at least one unit in their integer numerators. -/
theorem integral_gap {X Y P F : ℕ} (hY : 0 < Y) (hP : 0 < P)
    (hne : X*P^2 ≠ Y*F*(P+F)) :
    1 ≤ |(X : ℚ)/Y - (F / (P : ℚ))*(1+F/(P : ℚ))| * ((Y*P^2 : ℕ) : ℚ) := by
  have hY' : (Y : ℚ) ≠ 0 := by exact_mod_cast hY.ne'
  have hP' : (P : ℚ) ≠ 0 := by exact_mod_cast hP.ne'
  rw [← abs_of_nonneg (Nat.cast_nonneg (Y*P^2) : (0 : ℚ) ≤ _), ← abs_mul]
  have hid : ((X : ℚ)/Y - (F / (P : ℚ))*(1+F/(P : ℚ))) * ((Y*P^2 : ℕ) : ℚ) =
      ((X*P^2 : ℕ) : ℚ) - ((Y*F*(P+F) : ℕ) : ℚ) := by
    push_cast
    field_simp
  rw [hid, le_abs]
  rcases lt_or_gt_of_ne hne with h | h
  · right
    have d : ((X*P^2 : ℕ) : ℚ) + 1 ≤ ((Y*F*(P+F) : ℕ) : ℚ) := by
      exact_mod_cast Nat.succ_le_of_lt h
    linarith
  · left
    have d : ((Y*F*(P+F) : ℕ) : ℚ) + 1 ≤ ((X*P^2 : ℕ) : ℚ) := by
      exact_mod_cast Nat.succ_le_of_lt h
    linarith

theorem scale_bound {u v U V : ℚ} {t k D : ℕ}
    (hbal : U = V*(1+V)) (hu : U ≤ u) (hv : V ≤ v)
    (hv0 : 0 ≤ V) (hv1 : v ≤ 1)
    (dU : (u-U)*t ≤ k) (dV : (v-V)*t ≤ k)
    (hgap : 1 ≤ |u-v*(1+v)| * D) :
    t ≤ (3*k)*D := by
  have ht0 : (0 : ℚ) ≤ t := by positivity
  have hD0 : (0 : ℚ) ≤ D := by positivity
  have hq0 : 0 ≤ (v-V)*(t : ℚ) := mul_nonneg (sub_nonneg.mpr hv) ht0
  have hquad : (v*(1+v) - V*(1+V))*(t : ℚ) ≤ 3*(k : ℚ) := by
    calc
      _ = ((v-V)*(t : ℚ))*(1+v+V) := by ring
      _ ≤ ((v-V)*(t : ℚ))*3 := mul_le_mul_of_nonneg_left (by linarith) hq0
      _ ≤ _ := by linarith
  have hmono : V*(1+V) ≤ v*(1+v) :=
    mul_le_mul hv (by linarith) (by linarith) (by linarith)
  have hdiff : |u-v*(1+v)| * (t : ℚ) ≤ 3*(k : ℚ) := by
    rcases le_total (v*(1+v)) u with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      have hs := mul_le_mul_of_nonneg_right (by linarith : u-v*(1+v) ≤ u-U) ht0
      linarith [Nat.cast_nonneg (α := ℚ) k]
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      have hs := mul_le_mul_of_nonneg_right (by linarith : -(u-v*(1+v)) ≤ v*(1+v)-V*(1+V)) ht0
      linarith
  have h₁ := mul_le_mul_of_nonneg_right hgap ht0
  have h₂ := mul_le_mul_of_nonneg_right hdiff hD0
  exact_mod_cast (show (t : ℚ) ≤ 3*(k : ℚ)*D by nlinarith only [h₁,h₂])

end SigmaHeight

namespace SigmaHeight
open Finset

theorem odd_product {ι : Type*} (S : Finset ι) (f : ι → ℕ)
    (h : ∀ i ∈ S, Odd (f i)) : Odd (∏ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha]
    exact (h a (mem_insert_self _ _)).mul (ih fun i hi => h _ (mem_insert_of_mem hi))

theorem odd_geometric {p : ℕ} (hp : Odd p) (e : ℕ) :
    Odd (∑ i ∈ range (2*e+1), p^i) := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [show 2*(e+1)+1 = (2*e+1)+1+1 by omega, sum_range_succ, sum_range_succ]
    exact (ih.add_odd hp.pow).add_odd hp.pow

/-- An opened prime whose odd power is still omitted contributes an
uncancelled factor of two on exactly one side of the integer equality. -/
theorem incomplete_ne (A B : Finset ℕ) (e : ℕ → ℕ) (hBA : B ⊆ A)
    (hne : B ≠ A) (hp : ∀ p ∈ A, 2 ≤ p) (ho : ∀ p ∈ A, Odd p) :
    (∏ p ∈ B, (p^(2*e p+1)-1)) * (∏ p ∈ A, p)^2 ≠
      (∏ p ∈ B, p^(2*e p+1)) * (∏ p ∈ A, (p-1)) *
      ((∏ p ∈ A, p) + ∏ p ∈ A, (p-1)) := by
  let L (p : ℕ) := ∑ i ∈ range (2*e p+1), p^i
  let K := ∏ p ∈ B, (p-1)
  let D := ∏ p ∈ A \ B, (p-1)
  have hx : (∏ p ∈ B, (p^(2*e p+1)-1)) = K * ∏ p ∈ B, L p := by
    rw [← Finset.prod_mul_distrib]
    apply prod_congr rfl
    intro p h
    have h1 : 1 ≤ p := le_trans (by decide : 1 ≤ 2) (hp p (hBA h))
    have hg := geom_sum_mul_add (p-1) (2*e p+1)
    rw [Nat.sub_add_cancel h1, mul_comm] at hg
    exact (Nat.sub_eq_of_eq_add hg.symm)
  have hF : (∏ p ∈ A, (p-1)) = K*D := by
    rw [mul_comm, Finset.prod_sdiff hBA]
  have hk : 0 < K := Finset.prod_pos fun p h => by have := hp p (hBA h); omega
  obtain ⟨v, hv⟩ := Finset.sdiff_nonempty.mpr (fun h => hne (hBA.antisymm h))
  have hvo := ho v (mem_sdiff.mp hv).1
  have htwo : 2 ∣ v-1 := by obtain ⟨z,hz⟩ := hvo; exact ⟨z,by omega⟩
  have hD : 2 ∣ D := dvd_trans htwo (Finset.dvd_prod_of_mem (fun p => p-1) hv)
  have hleft : Odd ((∏ p ∈ B, L p) * (∏ p ∈ A, p)^2) :=
    (odd_product B L fun p h => odd_geometric (ho p (hBA h)) _).mul ((odd_product A id ho).pow)
  intro heq
  have heq' : K*((∏ p ∈ B, L p)*(∏ p ∈ A, p)^2) =
      K*(D*((∏ p ∈ B, p^(2*e p+1))*((∏ p ∈ A, p) + K*D))) := by
    rw [hx,hF] at heq
    simpa only [mul_assoc, mul_comm, mul_left_comm] using heq
  have hh := Nat.eq_of_mul_eq_mul_left hk heq'
  have hr := dvd_mul_of_dvd_left hD ((∏ p ∈ B, p^(2*e p+1))*((∏ p ∈ A, p) + K*D))
  exact (Nat.not_even_iff_odd.mpr hleft) (even_iff_two_dvd.mpr (hh ▸ hr))

/-- A nonempty set of entire prime powers cannot be deleted while preserving
the normalized solution equation. The omitted geometric factors increase the
ratio of the two products, and each omitted totient factor is below one. -/
theorem complete_ne {ι : Type*} [DecidableEq ι] (S A : Finset ι) (f g : ι → ℚ)
    (hA : A ⊆ S) (hne : A ≠ S) (hg : ∀ i ∈ S, 0 < g i) (h1 : ∀ i ∈ S, g i ≤ 1)
    (hfg : ∀ i ∈ S, g i < f i)
    (hbal : (∏ i ∈ S, f i) = (∏ i ∈ S, g i)*(1+∏ i ∈ S, g i)) :
    (∏ i ∈ A, f i) ≠ (∏ i ∈ A, g i)*(1+∏ i ∈ A, g i) := by
  let D := S \ A
  have hD : D.Nonempty := Finset.sdiff_nonempty.mpr fun h => hne (hA.antisymm h)
  have hsub : D ⊆ S := sdiff_subset
  have hlt : (∏ i ∈ D, g i) < ∏ i ∈ D, f i :=
    Finset.prod_lt_prod_of_nonempty (fun i hi => hg i (hsub hi)) (fun i hi => hfg _ (hsub hi)) hD
  have gd : 0 < ∏ i ∈ D, g i := Finset.prod_pos fun i hi => hg _ (hsub hi)
  have gd1 : (∏ i ∈ D, g i) ≤ 1 :=
    Finset.prod_le_one (fun i hi => (hg _ (hsub hi)).le) fun i hi => h1 _ (hsub hi)
  have ga : 0 < ∏ i ∈ A, g i := Finset.prod_pos fun i hi => hg _ (hA hi)
  have splitF : (∏ i ∈ D, f i)*(∏ i ∈ A, f i) = ∏ i ∈ S, f i := prod_sdiff hA
  have splitG : (∏ i ∈ D, g i)*(∏ i ∈ A, g i) = ∏ i ∈ S, g i := prod_sdiff hA
  intro heq
  rw [← splitF, ← splitG, heq] at hbal
  have shrink := mul_le_mul_of_nonneg_right gd1 ga.le
  have hbig := mul_lt_mul_of_pos_right hlt (mul_pos ga (by linarith : 0 < 1+∏ i ∈ A, g i))
  have hsmall := mul_le_mul_of_nonneg_left
    (by linarith : 1+(∏ i ∈ D, g i)*(∏ i ∈ A, g i) ≤ 1+∏ i ∈ A, g i) (mul_pos gd ga).le
  nlinarith only [hbig,hsmall,hbal]

end SigmaHeight

namespace SigmaHeight
open Finset

theorem fraction_balance {X Y P F : ℕ} (hY : 0 < Y) (hP : 0 < P)
    (h : X*P^2 = Y*F*(P+F)) :
    (X : ℚ)/Y = (F/(P : ℚ))*(1+F/(P : ℚ)) := by
  have hy : (Y : ℚ) ≠ 0 := by exact_mod_cast hY.ne'
  have hp : (P : ℚ) ≠ 0 := by exact_mod_cast hP.ne'
  have eq' : (X : ℚ)*(P:ℚ)^2 = (Y:ℚ)*F*((P:ℚ)+F) := by exact_mod_cast h
  field_simp
  nlinarith only [eq']

/-- The next prime or associated odd power cannot exceed three times the
support size times the denominator of the preceding truncated equation. -/
theorem event_gap (S : Finset ℕ) (e : ℕ → ℕ) (hp : ∀ p ∈ S, 2 ≤ p)
    (ho : ∀ p ∈ S, Odd p) (he : ∀ p ∈ S, 1 ≤ e p)
    (hbal : (∏ p ∈ S, (1 - ((p^(2*e p+1) : ℕ) : ℚ)⁻¹)) =
      (∏ p ∈ S, (1-(p:ℚ)⁻¹))*(1+∏ p ∈ S, (1-(p:ℚ)⁻¹)))
    (t : ℕ) (ht : ∃ p ∈ S, t = p ∨ t = p^(2*e p+1)) :
    t ≤ (3*S.card)*((∏ p ∈ S.filter (fun p => p < t), p)^2 *
                     ∏ p ∈ S.filter (fun p => p^(2*e p+1) < t), p^(2*e p+1)) := by
  let y (p : ℕ) := p^(2*e p+1)
  let f (p : ℕ) := 1-(y p : ℚ)⁻¹
  let g (p : ℕ) := 1-(p : ℚ)⁻¹
  let A := S.filter (fun p => p < t)
  let B := S.filter (fun p => y p < t)
  let P := ∏ p ∈ A, p
  let F := ∏ p ∈ A, (p-1)
  let Y := ∏ p ∈ B, y p
  let X := ∏ p ∈ B, (y p-1)
  have hA : A ⊆ S := filter_subset _ _
  have hB : B ⊆ S := filter_subset _ _
  have hpy (p : ℕ) (h : p ∈ S) : p < y p := by
    have hl : 1 < 2*e p+1 := by have := he p h; omega
    simpa only [pow_one] using pow_lt_pow_right₀ (hp _ h) hl
  have hy (p : ℕ) (h : p ∈ S) : 2 ≤ y p := (hp p h).trans (hpy _ h).le
  have hBA : B ⊆ A := by
    intro p h
    obtain ⟨hS, hlt⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hS,(hpy _ hS).trans hlt⟩
  have hBS : B ≠ S := by
    intro hbs
    obtain ⟨p, h, hval⟩ := ht
    have hb : p ∈ B := by rw [hbs]; exact h
    have hl : y p < t := (mem_filter.mp hb).2
    have hd := hpy _ h
    change t = p ∨ t = y p at hval
    omega
  have hY : 0 < Y := prod_pos fun p h => by have := hy _ (hB h); omega
  have hP : 0 < P := prod_pos fun p h => by have := hp _ (hA h); omega
  have ux : (∏ p ∈ B, f p) = (X : ℚ)/Y := product_as_fraction B y fun p h =>
    (by have := hy _ (hB h); omega)
  have vg : (∏ p ∈ A, g p) = (F : ℚ)/P := product_as_fraction A id fun p h =>
    (show 1 ≤ p by have := hp _ (hA h); omega)
  have hneq : X*P^2 ≠ Y*F*(P+F) := by
    by_cases hmatch : B = A
    · have ha : A ≠ S := fun h => hBS (hmatch.trans h)
      have hd (p : ℕ) (h : p ∈ S) : g p < f p := by
        have hp' : (0 : ℚ) < p := by exact_mod_cast (by have := hp _ h; omega : 0 < p)
        have hy' : (0 : ℚ) < y p := by exact_mod_cast (by have := hy _ h; omega : 0 < y p)
        exact sub_lt_sub_left ((inv_lt_inv₀ hy' hp').mpr (by exact_mod_cast hpy _ h)) _
      have hproper := complete_ne S A f g hA ha (fun p h => unit_pos (hp _ h))
        (fun p _ => unit_le_one _) hd hbal
      intro hn
      apply hproper
      calc
        (∏ p ∈ A, f p) = (X : ℚ)/Y := hmatch ▸ ux
        _ = (F/(P:ℚ))*(1+F/(P:ℚ)) := fraction_balance hY hP hn
        _ = _ := by rw [vg]
    · exact incomplete_ne A B e hBA hmatch (fun p h => hp _ (hA h)) (fun p h => ho _ (hA h))
  obtain ⟨huf,hdu⟩ := truncated_product S y t hy
  obtain ⟨hvg,hdv⟩ := truncated_product S id t hp
  have hsep : 1 ≤ |(∏ p ∈ B, f p) - (∏ p ∈ A, g p)*(1+∏ p ∈ A, g p)| *
      ((Y*P^2 : ℕ) : ℚ) := by
    rw [ux,vg]
    exact integral_gap hY hP hneq
  have hh := scale_bound (k := S.card) (t := t) (D := Y*P^2) hbal huf hvg
    (Finset.prod_nonneg (fun p h => (unit_pos (hp _ h)).le))
    (Finset.prod_le_one (fun p h => (unit_pos (hp _ (hA h))).le) (fun p _ => unit_le_one _))
    hdu hdv hsep
  simpa only [Y,P,A,B,y,mul_comm (∏ p ∈ B, y p)] using hh

end SigmaHeight

namespace SigmaHeight
open Finset ArithmeticFunction

-- The product equation is recorded by LordDavidDev in A228947 board note
-- 163018. It follows from the multiplicative formulas of Iannucci.
theorem unit_equation {m : ℕ} (hm : m ≠ 0)
    (h : sigma 1 (m^2) = m^2 + Nat.totient (m^2)) :
    (∏ p ∈ m.primeFactors, (1 - ((p^(2*m.factorization p+1) : ℕ) : ℚ)⁻¹)) =
      (∏ p ∈ m.primeFactors, (1-(p:ℚ)⁻¹))*(1+∏ p ∈ m.primeFactors, (1-(p:ℚ)⁻¹)) := by
  let f (p : ℕ) := ((p^(2*m.factorization p+1)-1 : ℕ) : ℚ) /
      ((p^(2*m.factorization p)*(p-1) : ℕ) : ℚ)
  let g (p : ℕ) := (↑(p-1) : ℚ)/p
  have hnorm : (∏ p ∈ m.primeFactors, f p) = 1+∏ p ∈ m.primeFactors, g p :=
    FivePrimeSigma.normalized hm h
  have hx (p : ℕ) (hp : p ∈ m.primeFactors) :
      1 - ((p^(2*m.factorization p+1) : ℕ) : ℚ)⁻¹ = f p * g p := by
    have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
    have hd : (↑(p-1) : ℚ) ≠ 0 := by exact_mod_cast (by omega : p-1 ≠ 0)
    rw [unit_ratio (Nat.one_le_pow _ _ (by omega))]
    simp only [f, g, Nat.cast_mul, Nat.cast_pow, pow_succ]
    field_simp
  have hg : (∏ p ∈ m.primeFactors, g p) = ∏ p ∈ m.primeFactors, (1-(p:ℚ)⁻¹) :=
    prod_congr rfl fun p hp => FivePrimeSigma.density_eq (Nat.prime_of_mem_primeFactors hp).two_le
  rw [prod_congr rfl hx, prod_mul_distrib, hnorm, hg, mul_comm]

end SigmaHeight

namespace SigmaHeight
open Finset ArithmeticFunction

/-- With k distinct prime divisors, any odd-square solution obeys an explicit
bound depending only on k. The stronger form retains the radical of m. -/
theorem height_with_radical (m : ℕ) (ho : Odd m)
    (h : sigma 1 (m^2) = m^2 + Nat.totient (m^2)) :
    let k := m.primeFactors.card
    let R := ∏ p ∈ m.primeFactors, p
    (3*k)*R^3*m^2 ≤ (3*k)^(6^k) := by
  let S := m.primeFactors
  let y (p : ℕ) := p^(2*m.factorization p+1)
  let x : ℕ ⊕ ℕ → ℕ := Sum.elim id y
  let w : ℕ ⊕ ℕ → ℕ := Sum.elim (fun _ => 2) (fun _ => 1)
  let T := S.disjSum S
  have hm : m ≠ 0 := by rintro rfl; simp at ho
  have prime (p : ℕ) (h : p ∈ S) := Nat.prime_of_mem_primeFactors h
  have hp (p : ℕ) (h : p ∈ S) := (prime _ h).two_le
  have oddp (p : ℕ) (h : p ∈ S) : Odd p := by
    apply Nat.not_even_iff_odd.mp
    intro hx
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hx) (Nat.dvd_of_mem_primeFactors h)))
  have he (p : ℕ) (h : p ∈ S) := (prime _ h).factorization_pos_of_dvd hm (Nat.dvd_of_mem_primeFactors h)
  have norm := unit_equation hm h
  have xpos (i : ℕ ⊕ ℕ) (hi : i ∈ T) : 1 ≤ x i := by
    cases i with
    | inl p => exact (by have := hp p (Finset.inl_mem_disjSum.mp hi); omega : 1 ≤ p)
    | inr p => exact Nat.one_le_pow _ _ (by have := hp p (Finset.inr_mem_disjSum.mp hi); omega)
  have hfilter (n : ℕ) : T.filter (fun j => x j < n) =
      (S.filter (fun p => p < n)).disjSum (S.filter (fun p => y p < n)) := by
    ext z
    cases z <;> simp [T,x]
  have hgap (i : ℕ ⊕ ℕ) (hi : i ∈ T) :
      x i ≤ (3*S.card) * ∏ j ∈ T.filter (fun j => x j < x i), x j ^ w j := by
    have ev : ∃ p ∈ S, x i = p ∨ x i = p^(2*m.factorization p+1) := by
      cases i with
      | inl p => exact ⟨p,Finset.inl_mem_disjSum.mp hi,Or.inl rfl⟩
      | inr p => exact ⟨p,Finset.inr_mem_disjSum.mp hi,Or.inr rfl⟩
    rw [hfilter,prod_disjSum]
    simpa only [x,w,Sum.elim_inl,Sum.elim_inr,id_eq,pow_one,Finset.prod_pow,y] using
      event_gap S m.factorization hp oddp he norm (x i) ev
  have hall := ordered_height T x w (3*S.card) xpos hgap
  have hw : (∏ i ∈ T, (w i+1)) = 6^S.card := by
    rw [prod_disjSum]
    change (∏ _ ∈ S, (3:ℕ)) * (∏ _ ∈ S, (2:ℕ)) = _
    simp only [prod_const, ← mul_pow]
    rfl
  have hpow : (∏ p ∈ S, y p) = m^2 * ∏ p ∈ S, p := by
    calc
      _ = (∏ p ∈ S, (p^(m.factorization p))^2) * ∏ p ∈ S, p := by
        rw [← prod_mul_distrib]
        apply prod_congr rfl
        intro p _
        dsimp only [y]
        rw [pow_succ, ← pow_mul, Nat.mul_comm 2]
      _ = _ := by
        rw [Finset.prod_pow]
        exact congrArg (fun n : ℕ => n^2 * ∏ p ∈ S, p) (Nat.prod_primeFactors_pow_factorization hm).symm
  rw [hw, prod_disjSum] at hall
  change (3*S.card) * ((∏ p ∈ S, p^2)*(∏ p ∈ S, y p^1)) ≤ _ at hall
  simp only [Finset.prod_pow,pow_one,hpow] at hall
  dsimp only
  change (3*S.card)*(∏ p ∈ S, p)^3*m^2 ≤ _
  convert hall using 1
  ring

theorem height (m : ℕ) (ho : Odd m) (h : sigma 1 (m^2) = m^2 + Nat.totient (m^2)) :
    m^2 ≤ (3*m.primeFactors.card)^(6^m.primeFactors.card) := by
  have hm : m ≠ 0 := by rintro rfl; simp at ho
  have hS : m.primeFactors.Nonempty := by
    by_contra! hnone
    have hn := unit_equation hm h
    norm_num [hnone] at hn
  have hR : 0 < ∏ p ∈ m.primeFactors, p :=
    Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  have hC := Finset.card_pos.mpr hS
  have hpos : 0 < (3*m.primeFactors.card)*(∏ p ∈ m.primeFactors, p)^3 := by positivity
  exact (Nat.le_mul_of_pos_left _ hpos).trans (height_with_radical m ho h)

/-- For a fixed upper bound on the number of distinct prime divisors,
only finitely many odd square roots can solve the equation. -/
theorem finitely_many (k : ℕ) :
    {m : ℕ | Odd m ∧ m.primeFactors.card ≤ k ∧
      sigma 1 (m^2) = m^2 + Nat.totient (m^2)}.Finite := by
  apply (Set.finite_Iic ((3*k)^(6^k))).subset
  intro m hm
  obtain ⟨ho,hk,h⟩ := hm
  have hm0 : m ≠ 0 := by rintro rfl; simp at ho
  have hm2 : m ≤ m^2 := by simpa only [pow_two] using Nat.le_mul_of_pos_right m (Nat.pos_of_ne_zero hm0)
  have hh := hm2.trans (height m ho h)
  change m ≤ (3*k)^(6^k)
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simpa only [Nat.le_zero.mp hk] using hh
  · refine hh.trans ((Nat.pow_le_pow_left (Nat.mul_le_mul_left 3 hk) _).trans ?_)
    exact Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by decide : 0 < 6) hk)

end SigmaHeight

namespace OMA.R_oeis_a228947_R1_H3_R2_H2_R1

/-- Five-prime roots in the explicit interval allowed by the height theorem. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → m.primeFactors.card = 5 →
    m^2 ≤ (3*m.primeFactors.card)^(6^m.primeFactors.card) →
    ArithmeticFunction.sigma 1 (m^2) ≠ m^2 + Nat.totient (m^2)

/-- For every larger prime count, the height theorem again leaves only
finitely many possible roots. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → 6 ≤ m.primeFactors.card →
    m^2 ≤ (3*m.primeFactors.card)^(6^m.primeFactors.card) →
    ArithmeticFunction.sigma 1 (m^2) ≠ m^2 + Nat.totient (m^2)

theorem main : H1 → H2 → OMA.R_oeis_a228947_R1_H3_R2.H2 := by
  intro h5 h6 m ho hk heq
  have hh := SigmaHeight.height m ho heq
  by_cases h : m.primeFactors.card = 5
  · exact h5 m ho h hh heq
  · exact h6 m ho (by omega) hh heq

end OMA.R_oeis_a228947_R1_H3_R2_H2_R1
