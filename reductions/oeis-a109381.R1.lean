import OMAStatements.S_oeis_a109381

-- Reduction oeis-a109381.R1
-- Credit: @PythonProgrammer77
/-!
For A109381, Deldor14 proved subpolynomial sparsity in initial intervals
(project note 62649). Note 2355258 concerns the typical maximum digit up to X.
Here a three-point Vandermonde identity bounds low-digit square candidates in
every translated interval, uniformly in its starting point. The endpoint
reduction uses blocks of width j! and low square residues modulo (3j)!.
The determinant method for small roots of polynomial congruences is classical.
-/

namespace FactorialWindows
open Finset

/-- The three-point Vandermonde product is divisible by every common modulus
of the differences of the squares. -/
theorem square_determinant {q a b c : ℤ} (hab : q ∣ b^2-a^2) (hac : q ∣ c^2-a^2) :
    q ∣ (b-a)*(c-a)*(c-b) := by
  have h := dvd_sub (dvd_mul_of_dvd_left hac (b-a)) (dvd_mul_of_dvd_left hab (c-a))
  rw [show (b-a)*(c-a)*(c-b) = (c^2-a^2)*(b-a) - (b^2-a^2)*(c-a) by ring]
  exact h

private theorem interval_difference {A H x y : ℕ}
    (hx : x ∈ Ico A (A+H)) (hy : y ∈ Ico A (A+H)) :
    |(x : ℤ)-y| < (H : ℤ) := by
  obtain ⟨hx₁,hx₂⟩ := mem_Ico.mp hx
  obtain ⟨hy₁,hy₂⟩ := mem_Ico.mp hy
  exact abs_lt.mpr ⟨by omega, by omega⟩

/-- At most two integers in a window of width H can have a prescribed square
residue modulo q when H cubed is at most q. The bound is uniform in A. -/
theorem square_fiber (A H q r : ℕ) (hq : H^3 ≤ q) :
    ((Ico A (A+H)).filter (fun n => n^2 % q = r)).card ≤ 2 := by
  by_contra! hmany
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := two_lt_card_iff.mp hmany
  obtain ⟨ha,ea⟩ := mem_filter.mp ha
  obtain ⟨hb,eb⟩ := mem_filter.mp hb
  obtain ⟨hc,ec⟩ := mem_filter.mp hc
  have hd (x y : ℕ) (ex : x^2 % q = r) (ey : y^2 % q = r) :
      (q : ℤ) ∣ (y : ℤ)^2-(x : ℤ)^2 := by
    have h : x^2 ≡ y^2 [MOD q] := ex.trans ey.symm
    simpa only [Nat.cast_pow] using h.dvd
  have hdiv := square_determinant (hd a b ea eb) (hd a c ea ec)
  have hn : ((b : ℤ)-a)*((c : ℤ)-a)*((c : ℤ)-b) ≠ 0 := by
    apply mul_ne_zero
    · apply mul_ne_zero <;> apply sub_ne_zero.mpr <;> omega
    · apply sub_ne_zero.mpr
      omega
  have hle := Int.le_of_dvd (abs_pos.mpr hn) ((dvd_abs _ _).mpr hdiv)
  rw [abs_mul,abs_mul] at hle
  have bound : |(b : ℤ)-a| * |(c : ℤ)-a| * |(c : ℤ)-b| < (H : ℤ)*H*H := by
    have hba := interval_difference hb ha
    have hca := interval_difference hc ha
    have hcb := interval_difference hc hb
    have hpos : (0 : ℤ) < H := lt_of_le_of_lt (abs_nonneg _) hba
    gcongr
  have hq' : (H : ℤ)^3 ≤ q := by exact_mod_cast hq
  nlinarith only [hle,bound,hq']

end FactorialWindows

namespace FactorialWindows
open Finset OMA.S_oeis_a109381

theorem digit_le {m D : ℕ} (h : maxDigit m ≤ D) (k : ℕ) :
    m / k.factorial % (k+1) ≤ D := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Nat.mod_one]
  by_cases hkm : k ≤ m
  · exact (Finset.le_sup (f := fun j : ℕ => m / j.factorial % (j+1))
      (mem_Icc.mpr ⟨hk,hkm⟩)).trans h
  · have hm : m < k.factorial := (lt_of_not_ge hkm).trans_le (Nat.self_le_factorial k)
    simp [Nat.div_eq_of_lt hm]

/-- All admissible square residues lie among at most (D+1)^k factorial
prefixes. The set works simultaneously for every value m. -/
theorem residues (D k : ℕ) :
    ∃ S : Finset ℕ, S.card ≤ (D+1)^k ∧ ∀ m : ℕ, (∀ j < k, m / j.factorial % (j+1) ≤ D) → m % k.factorial ∈ S := by
  induction k with
  | zero => exact ⟨{0},by simp,by simp [Nat.mod_one]⟩
  | succ k ih =>
    obtain ⟨S,hs,hcover⟩ := ih
    let f : ℕ × ℕ → ℕ := fun z => z.1 + k.factorial*z.2
    refine ⟨(S ×ˢ range (D+1)).image f, ?_, ?_⟩
    · calc
        _ ≤ (S ×ˢ range (D+1)).card := card_image_le
        _ = S.card*(D+1) := by simp
        _ ≤ (D+1)^(k+1) := by rw [pow_succ]; exact Nat.mul_le_mul_right _ hs
    · intro m hm
      rw [Nat.factorial_succ, Nat.mul_comm (k+1), Nat.mod_mul]
      exact mem_image.mpr ⟨(m % k.factorial, m / k.factorial % (k+1)),
        mem_product.mpr ⟨hcover m (fun j hj => hm j (Nat.lt_succ_of_lt hj)),
          mem_range.mpr (Nat.lt_succ_of_le (hm k (Nat.lt_succ_self k)))⟩,rfl⟩

end FactorialWindows

namespace FactorialWindows
open Finset OMA.S_oeis_a109381

/-- This sieve tests only the first k factorial-base digits. Higher digits and
the location of the window have no effect on its cardinality bound. -/
theorem prefix_window (A H D k : ℕ) (hq : H^3 ≤ k.factorial) :
    ((Ico A (A+H)).filter (fun n => ∀ j ∈ range k, n^2 / j.factorial % (j+1) ≤ D)).card
      ≤ 2*(D+1)^k := by
  classical
  let T := (Ico A (A+H)).filter (fun n => ∀ j ∈ range k, n^2 / j.factorial % (j+1) ≤ D)
  let f (n : ℕ) := n^2 % k.factorial
  obtain ⟨S,hs,hcover⟩ := residues D k
  have hf : ∀ n ∈ T, f n ∈ S := by
    intro n hn
    exact hcover _ (fun j hj => (mem_filter.mp hn).2 j (mem_range.mpr hj))
  have hcount : T.card ≤ S.card*2 := by
    by_contra! hmany
    obtain ⟨r,_,hr⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hf hmany
    have hsub : T.filter (fun n => f n = r) ⊆
        (Ico A (A+H)).filter (fun n => n^2 % k.factorial = r) := by
      intro n hn
      obtain ⟨hmem,hmod⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨(mem_filter.mp hmem).1,hmod⟩
    exact (not_lt_of_ge ((card_le_card hsub).trans (square_fiber A H _ r hq))) hr
  exact hcount.trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_right 2 hs)

/-- The same bound applies to roots all of whose square digits pass the test. -/
theorem window (A H D k : ℕ) (hq : H^3 ≤ k.factorial) :
    ((Ico A (A+H)).filter (fun n => maxDigit (n^2) ≤ D)).card ≤ 2*(D+1)^k := by
  apply le_trans (card_le_card ?_) (prefix_window A H D k hq)
  intro n hn
  obtain ⟨hi,hm⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hi,fun j _ => digit_le hm j⟩

/-- A uniform elementary threshold for any fixed exponential base. -/
theorem exp_below_factorial (b n : ℕ) (hb : 0 < b) (hn : 2*(b^2+1)+1 ≤ n) :
    b^(n+1) ≤ n.factorial := by
  let a := b^2+1
  have han : a ≤ n := by dsimp [a]; omega
  have hx : n+1 ≤ 2*(n-a) := by
    dsimp [a]
    omega
  calc
    b^(n+1) ≤ b^(2*(n-a)) := Nat.pow_le_pow_right hb hx
    _ = (b^2)^(n-a) := pow_mul _ _ _
    _ ≤ a^(n-a) := Nat.pow_le_pow_left (Nat.le_succ _) _
    _ ≤ a.factorial*a^(n-a) := Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
    _ ≤ n.factorial := Nat.factorial_mul_pow_sub_le_factorial han

/-- For any fixed digit cap D and integer exponent E, every sufficiently long
interval of width H contains at most H^(1/E) exceptional roots, independently
of the interval's starting point A. -/
theorem uniform_sparsity (D E : ℕ) :
    ∃ L : ℕ, ∀ H ≥ L, ∀ A : ℕ,
      ((Ico A (A+H)).filter (fun n => maxDigit (n^2) ≤ D)).card ^ E ≤ H := by
  let b := (2*(D+1))^(E*3)
  let K := 2*(b^2+1)+1
  refine ⟨(K+1).factorial+1, ?_⟩
  intro H hH A
  have hpos : 0 < H := by omega
  have hHcube : H ≤ H^3 := by
    calc
      H = H^1 := (pow_one _).symm
      _ ≤ H^3 := Nat.pow_le_pow_right hpos (by decide)
  have exists_k : ∃ k : ℕ, H^3 ≤ k.factorial := ⟨_,Nat.self_le_factorial _⟩
  let k := Nat.find exists_k
  have hq : H^3 ≤ k.factorial := Nat.find_spec exists_k
  have hk : K+1 < k := by
    by_contra! h
    have hfac : k.factorial ≤ (K+1).factorial := Nat.factorial_le h
    omega
  have hprev : (k-1).factorial < H^3 :=
    lt_of_not_ge (Nat.find_min exists_k (show k-1 < k by omega))
  have hb : 0 < b := by dsimp [b]; positivity
  have grow := exp_below_factorial b (k-1) hb (show K ≤ k-1 by omega)
  rw [show k-1+1=k by omega] at grow
  have htwo : 2 ≤ 2^k := by
    calc
      2 = (2:ℕ)^1 := by norm_num
      _ ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
  have hc := window A H D k hq
  have hsmall : 2*(D+1)^k ≤ (2*(D+1))^k := by
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ htwo
  apply (Nat.pow_le_pow_iff_left (by decide : (3 : ℕ) ≠ 0)).mp
  calc
    _ ≤ (((2*(D+1))^k)^E)^3 := Nat.pow_le_pow_left (Nat.pow_le_pow_left (hc.trans hsmall) _) _
    _ = b^k := by dsimp [b]; rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
    _ ≤ (k-1).factorial := grow
    _ ≤ H^3 := hprev.le

end FactorialWindows

namespace FactorialWindows
open Finset OMA.S_oeis_a109381

theorem factorial_cube (j : ℕ) : j.factorial^3 ≤ (3*j).factorial := by
  have h₂ := Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add j j)
  have h₃ := Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add (j+j) j)
  calc
    j.factorial^3 = (j.factorial*j.factorial)*j.factorial := by ring
    _ ≤ (j+j).factorial*j.factorial := Nat.mul_le_mul_right _ h₂
    _ ≤ (j+j+j).factorial := h₃
    _ = (3*j).factorial := by congr 1; omega

/-- Each scale used by the reduction admits a subpolynomial list of candidates
per block even before the upper square digits are examined. -/
theorem scale_sparsity (D E : ℕ) : ∃ J : ℕ, ∀ j ≥ J, ∀ A : ℕ,
    ((Ico A (A+j.factorial)).filter (fun n =>
      ∀ i ∈ range (3*j), n^2 / i.factorial % (i+1) ≤ D)).card ^ E ≤ j.factorial := by
  let b := (2*(D+1)^3)^E
  refine ⟨2*(b^2+1)+1,?_⟩
  intro j hj A
  have hb : 0 < b := by dsimp [b]; positivity
  have htwo : 2 ≤ 2^j := by
    calc
      2 = (2:ℕ)^1 := by norm_num
      _ ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
  have price : 2*(D+1)^(3*j) ≤ (2*(D+1)^3)^j := by
    rw [mul_pow, pow_mul]
    exact Nat.mul_le_mul_right _ htwo
  have hw := prefix_window A j.factorial D (3*j) (factorial_cube j)
  calc
    _ ≤ ((2*(D+1)^3)^j)^E := Nat.pow_le_pow_left (hw.trans price) E
    _ = b^j := by dsimp [b]; rw [← pow_mul, ← pow_mul, Nat.mul_comm j E]
    _ ≤ b^(j+1) := Nat.pow_le_pow_right hb (Nat.le_succ _)
    _ ≤ j.factorial := exp_below_factorial b j hb hj

/-- A root in an aligned block is either the first lift of its residue or is
the last lift and has a strictly smaller companion. -/
theorem endpoints (A H q n : ℕ) (hq : H^3 ≤ q) (hn : n ∈ Ico A (A+H)) :
    (∀ m ∈ Ico A (A+H), m^2 % q = n^2 % q → n ≤ m) ∨
    ((∃ m ∈ Ico A (A+H), m < n ∧ m^2 % q = n^2 % q) ∧
      ∀ m ∈ Ico A (A+H), m^2 % q = n^2 % q → m ≤ n) := by
  classical
  by_cases h : ∀ m ∈ Ico A (A+H), m^2 % q = n^2 % q → n ≤ m
  · exact Or.inl h
  push Not at h
  obtain ⟨a,ha,ea,han⟩ := h
  refine Or.inr ⟨⟨a,ha,han,ea⟩,?_⟩
  intro b hb eb
  by_contra! hnb
  let V := (Ico A (A+H)).filter (fun m => m^2 % q = n^2 % q)
  have hmany : 2 < V.card := two_lt_card_iff.mpr
    ⟨a,n,b,mem_filter.mpr ⟨ha,ea⟩,mem_filter.mpr ⟨hn,rfl⟩,mem_filter.mpr ⟨hb,eb⟩,
      by omega,by omega,by omega⟩
  exact (not_lt_of_ge (square_fiber A H q _ hq)) hmany

theorem scale (J n : ℕ) (hn : (3*J).factorial ≤ n) :
    ∃ j ≥ J, (3*j).factorial ≤ n ∧ n < (3*(j+1)).factorial := by
  have ex : ∃ i : ℕ, n < (3*i).factorial := ⟨n+1,lt_of_lt_of_le (by omega) (Nat.self_le_factorial _)⟩
  let i := Nat.find ex
  have hi : n < (3*i).factorial := Nat.find_spec ex
  have hJi : J < i := by
    by_contra! hl
    have hf : (3*i).factorial ≤ (3*J).factorial := Nat.factorial_le (by omega)
    omega
  have hprev : (3*(i-1)).factorial ≤ n := le_of_not_gt (Nat.find_min ex (show i-1 < i by omega))
  refine ⟨i-1,by omega,hprev,?_⟩
  simpa only [show i-1+1=i by omega] using hi

end FactorialWindows

namespace OMA.R_oeis_a109381_R1
open Finset Filter OMA.S_oeis_a109381

/-- Beyond some scale for each cap D, the first lift in a factorial-width
block of each admissible square residue has a larger digit in its upper part. -/
def H1 : Prop := ∀ D : ℕ, ∃ J : ℕ, ∀ j ≥ J, ∀ t n : ℕ,
  let H := j.factorial
  let q := (3*j).factorial
  let W := Ico (t*H) (t*H+H)
  q ≤ n → n < (3*(j+1)).factorial → n ∈ W →
    (∀ i < 3*j, n^2 / i.factorial % (i+1) ≤ D) →
    (∀ m ∈ W, m^2 % q = n^2 % q → n ≤ m) →
    ∃ i ≥ 3*j, D < n^2 / i.factorial % (i+1)

/-- The corresponding upper-digit question for a second lift, which is
the greatest lift of its square residue in the block. -/
def H2 : Prop := ∀ D : ℕ, ∃ J : ℕ, ∀ j ≥ J, ∀ t n : ℕ,
  let H := j.factorial
  let q := (3*j).factorial
  let W := Ico (t*H) (t*H+H)
  q ≤ n → n < (3*(j+1)).factorial → n ∈ W →
    (∀ i < 3*j, n^2 / i.factorial % (i+1) ≤ D) →
    (∃ m ∈ W, m < n ∧ m^2 % q = n^2 % q) →
    (∀ m ∈ W, m^2 % q = n^2 % q → m ≤ n) →
    ∃ i ≥ 3*j, D < n^2 / i.factorial % (i+1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a109381.main := by
  intro first second
  apply tendsto_atTop_atTop.mpr
  intro D
  obtain ⟨J₁,h₁⟩ := first D
  obtain ⟨J₂,h₂⟩ := second D
  refine ⟨(3*max J₁ J₂).factorial,?_⟩
  intro n hn
  by_contra! small
  have hsmall : maxDigit (n^2) ≤ D := Nat.le_of_lt small
  obtain ⟨j,hj,hlo,hhi⟩ := FactorialWindows.scale _ _ hn
  let H := j.factorial
  let t := n/H
  have hW : n ∈ Ico (t*H) (t*H+H) := by
    refine mem_Ico.mpr ⟨Nat.div_mul_le_self _ _,?_⟩
    have hm := Nat.mod_lt n (Nat.factorial_pos j)
    have he := Nat.mod_add_div n H
    rw [Nat.mul_comm H (n/H)] at he
    change n < n/H*H+H
    change n % H < H at hm
    omega
  have pref (i : ℕ) (_ : i < 3*j) := FactorialWindows.digit_le hsmall i
  obtain alt | ⟨earlier,last⟩ := FactorialWindows.endpoints _ _ _ _ (FactorialWindows.factorial_cube j) hW
  · obtain ⟨i,_,hit⟩ := h₁ j ((le_max_left ..).trans hj) t n hlo hhi hW pref alt
    exact (not_lt_of_ge (FactorialWindows.digit_le hsmall i)) hit
  · obtain ⟨i,_,hit⟩ := h₂ j ((le_max_right ..).trans hj) t n hlo hhi hW pref earlier last
    exact (not_lt_of_ge (FactorialWindows.digit_le hsmall i)) hit

end OMA.R_oeis_a109381_R1
