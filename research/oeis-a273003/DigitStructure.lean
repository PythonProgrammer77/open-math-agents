import Mathlib

/-!
# Arithmetic lemmas for decimal runs in Fibonacci numbers

Contributed by @PythonProgrammer77 with OpenAI Codex while seeking a shorter
proof of OEIS A273003. The Fibonacci five-power argument below adapts the
credited upstream lemma for OEIS A395522. All other declarations are given
with their proofs here. The decimal lifting theorem describes arbitrary
finite suffixes ending in 555. The ordering of the higher digits remains open
for this approach.

Released under Apache 2.0.
-/

/-! The four algebraic integers needed for a version of the digit estimate
that clears its fixed denominator are independent in the squareclass group. -/
namespace FibonacciIntegralClasses

abbrev K := QuadraticAlgebra ℚ 5 0
def u : K := ⟨2,1⟩
def ten : K := ⟨10,0⟩
def three : K := ⟨3,0⟩
def rad (q : ℚ) : K := ⟨0,q⟩

private lemma scalar_only (q : ℚ) (hs : ¬IsSquare q) (ht : ¬IsSquare (5*q))
    (z : K) (h : z*z = (⟨q,0⟩:K)) : False := by
  have hr := congrArg QuadraticAlgebra.re h
  have hi := congrArg QuadraticAlgebra.im h
  simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] at hr hi
  have hm : z.re*z.im = 0 := by linarith
  rcases mul_eq_zero.mp hm with ha|hb
  · rw [ha] at hr
    exact ht ⟨5*z.im, by nlinarith only [hr]⟩
  · rw [hb] at hr
    exact hs ⟨z.re, by nlinarith only [hr]⟩

private theorem exclude_norm (x q : ℚ) (hq : q ≠ 0) (h : x^2 = 5*q^2) : False := by
  apply (show ¬IsSquare (5:ℚ) by norm_num)
  refine ⟨x/q, ?_⟩
  field_simp
  linarith

theorem independent (q : ℚ) (hq : q ≠ 0) (a b c d : Bool) (z : K)
    (h : z*z = (if a then u else 1) * (if b then ten else 1) *
       (if c then three else 1) * (if d then rad q else 1)) :
    a=false ∧ b=false ∧ c=false ∧ d=false := by
  have hn := congrArg (QuadraticAlgebra.norm (R := ℚ) (a := 5) (b := 0)) h
  have hu : QuadraticAlgebra.norm u = -1 := by norm_num [QuadraticAlgebra.norm_def,u]
  have ht : QuadraticAlgebra.norm ten = 100 := by norm_num [QuadraticAlgebra.norm_def,ten]
  have hr : QuadraticAlgebra.norm three = 9 := by norm_num [QuadraticAlgebra.norm_def,three]
  have hs : QuadraticAlgebra.norm (rad q) = -5*q^2 := by
    simp [QuadraticAlgebra.norm_def,rad]; ring
  have prod : ten*three = (⟨30,0⟩:K) := by
    ext <;> norm_num [ten,three,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
  let x := QuadraticAlgebra.norm z
  have hx := mul_self_nonneg x
  have hq' := sq_pos_of_ne_zero hq
  simp only [map_mul] at hn
  change x*x = _ at hn
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp only [Bool.false_eq_true, Bool.true_eq, ↓reduceIte, one_mul, mul_one,prod,
      hu, ht, hr, hs, map_one, and_true, and_self, and_false] at h hn ⊢
  all_goals first
    | trivial
    | exact scalar_only 3 (by norm_num) (by norm_num) z h
    | exact scalar_only 10 (by norm_num) (by norm_num) z h
    | exact scalar_only 30 (by norm_num) (by norm_num) z h
    | nlinarith only [hx,hq',hn]
    | apply exclude_norm x q hq; nlinarith only [hn]
    | apply exclude_norm (x/3) q hq; nlinarith only [hn]
    | apply exclude_norm (x/10) q hq; nlinarith only [hn]
    | apply exclude_norm (x/30) q hq; nlinarith only [hn]

#print axioms independent
end FibonacciIntegralClasses

/-! A rational decimal-block shift does not give a norm-one Pell element in
the Fibonacci field unless its denominator 9 cancels. -/
namespace FibonacciPellCenter

private theorem inert_three (x a : ℤ) (h : (3:ℤ) ∣ x^2 - 5*a^2) :
    (3:ℤ) ∣ x ∧ (3:ℤ) ∣ a := by
  have hz : (x : ZMod 3)^2 = 5*(a : ZMod 3)^2 := by
    apply sub_eq_zero.mp
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h
  have check : ∀ u v : ZMod 3, u^2 = 5*v^2 → u=0 ∧ v=0 := by decide
  have h0 := check _ _ hz
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h0.1,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h0.2⟩

/-- Both signs of the Cassini equation force both numerators to be multiples
of nine when a putative Pell coordinate is presented with denominator nine. -/
theorem nine_divides_pell_center (x a t : ℤ)
    (h : x^2 - 5*a^2 = 81*t) : (9:ℤ) ∣ x ∧ (9:ℤ) ∣ a := by
  have h3 : (3:ℤ) ∣ x^2 - 5*a^2 := ⟨27*t, by linarith⟩
  obtain ⟨⟨u,rfl⟩,⟨v,rfl⟩⟩ := inert_three x a h3
  have ht : (3:ℤ) ∣ u^2 - 5*v^2 := ⟨3*t, by nlinarith only [h]⟩
  obtain ⟨⟨w,rfl⟩,⟨z,rfl⟩⟩ := inert_three u v ht
  exact ⟨⟨w, by ring⟩,⟨z, by ring⟩⟩

#print axioms nine_divides_pell_center
end FibonacciPellCenter

/-! For a fixed power of five, the indices in each complete interval of the
form 4a cover every possible Fibonacci residue. Thus the high five-adic
precision of a prescribed decimal run alone cannot rule it out. -/
namespace A273003Transfer

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a395522.R1.H2.lean#L28-L173 (via LTS Wiki)
private lemma fib_add_succ (a b : ℕ) :
    Nat.fib (a + b + 1) = Nat.fib a * Nat.fib b + Nat.fib (a + 1) * Nat.fib (b + 1) := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    match b with
    | 0 => simp
    | 1 =>
      simp only [Nat.fib_one, mul_one]
      rw [show a + 1 + 1 = a + 2 by omega, Nat.fib_add_two]
      ring
    | b + 2 =>
      have h0 := ih b (by omega) a
      have h1 := ih (b + 1) (by omega) a
      rw [show a + (b + 2) + 1 = (a + b + 1) + 2 by omega, Nat.fib_add_two]
      rw [show a + b + 1 + 1 = a + (b + 1) + 1 by omega, h1, h0]
      have hb1 : Nat.fib (b + 2) = Nat.fib b + Nat.fib (b + 1) := Nat.fib_add_two
      have hb2 : Nat.fib (b + 3) = Nat.fib (b + 1) + Nat.fib (b + 2) := Nat.fib_add_two
      rw [show b + 2 + 1 = b + 3 by omega, hb2, hb1]
      ring

private lemma fib_cassini (n : ℕ) :
    (Nat.fib (n + 1) : ℤ) ^ 2 - (Nat.fib (n + 2) : ℤ) * (Nat.fib n : ℤ) = (-1 : ℤ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : (Nat.fib (n + 2) : ℤ) = (Nat.fib n : ℤ) + (Nat.fib (n + 1) : ℤ) := by
      exact_mod_cast (Nat.fib_add_two (n := n))
    have h3 : (Nat.fib (n + 3) : ℤ) = (Nat.fib (n + 1) : ℤ) + (Nat.fib (n + 2) : ℤ) := by
      exact_mod_cast (Nat.fib_add_two (n := n + 1))
    rw [show n + 1 + 1 = n + 2 by omega, show n + 2 + 1 = n + 3 by omega, h3, h2, pow_succ]
    rw [h2] at ih
    linear_combination -ih

private lemma fib_two_mul_int (m : ℕ) :
    (Nat.fib (2 * m) : ℤ) = (Nat.fib m : ℤ) * (2 * (Nat.fib (m + 1) : ℤ) - (Nat.fib m : ℤ)) := by
  cases m with
  | zero => simp
  | succ m =>
    have h := fib_add_succ m (m + 1)
    rw [show m + (m + 1) + 1 = 2 * (m + 1) by omega, show m + 1 + 1 = m + 2 by omega] at h
    have h2 : (Nat.fib (m + 2) : ℤ) = (Nat.fib m : ℤ) + (Nat.fib (m + 1) : ℤ) := by
      exact_mod_cast (Nat.fib_add_two (n := m))
    have h' : (Nat.fib (2 * (m + 1)) : ℤ) =
        (Nat.fib m : ℤ) * (Nat.fib (m + 1) : ℤ) + (Nat.fib (m + 1) : ℤ) * (Nat.fib (m + 2) : ℤ) := by
      exact_mod_cast h
    rw [show m + 1 + 1 = m + 2 by omega]
    nlinarith [h', h2]

private lemma fib_two_mul_succ_int (m : ℕ) :
    (Nat.fib (2 * m + 1) : ℤ) = (Nat.fib m : ℤ) ^ 2 + (Nat.fib (m + 1) : ℤ) ^ 2 := by
  have h := fib_add_succ m m
  rw [show m + m + 1 = 2 * m + 1 by omega] at h
  have h' : (Nat.fib (2 * m + 1) : ℤ) =
      (Nat.fib m : ℤ) * (Nat.fib m : ℤ) + (Nat.fib (m + 1) : ℤ) * (Nat.fib (m + 1) : ℤ) := by
    exact_mod_cast h
  linarith [h']

private lemma fib_three_mul_int (m : ℕ) :
    (Nat.fib (3 * m) : ℤ) = (Nat.fib m : ℤ) * (5 * (Nat.fib m : ℤ) ^ 2 + 3 * (-1 : ℤ) ^ m) := by
  cases m with
  | zero => simp
  | succ m =>
    have h := fib_add_succ (2 * (m + 1) - 1) (m + 1)
    rw [show 2 * (m + 1) - 1 + (m + 1) + 1 = 3 * (m + 1) by omega,
        show 2 * (m + 1) - 1 + 1 = 2 * (m + 1) by omega] at h
    have h2m := fib_two_mul_int (m + 1)
    have h2m1 := fib_two_mul_succ_int (m + 1)
    have hprev : (Nat.fib (2 * (m + 1) - 1) : ℤ) = (Nat.fib (2 * (m + 1) + 1) : ℤ) - (Nat.fib (2 * (m + 1)) : ℤ) := by
      have : Nat.fib (2 * (m + 1) + 1) = Nat.fib (2 * (m + 1) - 1) + Nat.fib (2 * (m + 1)) := by
        rw [show 2 * (m + 1) + 1 = (2 * (m + 1) - 1) + 2 by omega, Nat.fib_add_two,
            show 2 * (m + 1) - 1 + 1 = 2 * (m + 1) by omega]
      omega
    have hcas := fib_cassini (m + 1)
    have h2 : (Nat.fib (m + 3) : ℤ) = (Nat.fib (m + 1) : ℤ) + (Nat.fib (m + 2) : ℤ) := by
      exact_mod_cast (Nat.fib_add_two (n := m + 1))
    have h' : (Nat.fib (3 * (m + 1)) : ℤ) =
        (Nat.fib (2 * (m + 1) - 1) : ℤ) * (Nat.fib (m + 1) : ℤ) +
        (Nat.fib (2 * (m + 1)) : ℤ) * (Nat.fib (m + 2) : ℤ) := by
      exact_mod_cast h
    have hsq : (Nat.fib (m + 2) : ℤ) ^ 2 - (Nat.fib (m + 2) : ℤ) * (Nat.fib (m + 1) : ℤ) -
        (Nat.fib (m + 1) : ℤ) ^ 2 = (-1 : ℤ) ^ (m + 1) := by
      rw [h2] at hcas; linarith
    calc (Nat.fib (3 * (m + 1)) : ℤ)
        = ((Nat.fib (m + 1) : ℤ) ^ 2 + (Nat.fib (m + 2) : ℤ) ^ 2 -
            (Nat.fib (m + 1) : ℤ) * (2 * (Nat.fib (m + 2) : ℤ) - (Nat.fib (m + 1) : ℤ))) *
            (Nat.fib (m + 1) : ℤ) +
          ((Nat.fib (m + 1) : ℤ) * (2 * (Nat.fib (m + 2) : ℤ) - (Nat.fib (m + 1) : ℤ))) *
            (Nat.fib (m + 2) : ℤ) := by rw [h', hprev, h2m1, h2m]
      _ = (Nat.fib (m + 1) : ℤ) * (5 * (Nat.fib (m + 1) : ℤ) ^ 2 +
            3 * ((Nat.fib (m + 2) : ℤ) ^ 2 - (Nat.fib (m + 2) : ℤ) * (Nat.fib (m + 1) : ℤ) -
              (Nat.fib (m + 1) : ℤ) ^ 2)) := by ring
      _ = (Nat.fib (m + 1) : ℤ) * (5 * (Nat.fib (m + 1) : ℤ) ^ 2 + 3 * (-1 : ℤ) ^ (m + 1)) := by
          rw [hsq]

private lemma fib_five_mul_int (m : ℕ) :
    (Nat.fib (5 * m) : ℤ) = (Nat.fib m : ℤ) *
      (25 * (Nat.fib m : ℤ) ^ 4 + 25 * (-1 : ℤ) ^ m * (Nat.fib m : ℤ) ^ 2 + 5) := by
  cases m with
  | zero => simp
  | succ m =>
    have h := fib_add_succ (3 * (m + 1) - 1) (2 * (m + 1))
    rw [show 3 * (m + 1) - 1 + 2 * (m + 1) + 1 = 5 * (m + 1) by omega,
        show 3 * (m + 1) - 1 + 1 = 3 * (m + 1) by omega] at h
    have h2m := fib_two_mul_int (m + 1)
    have h2m1 := fib_two_mul_succ_int (m + 1)
    have h3m := fib_three_mul_int (m + 1)
    have h3prev : (Nat.fib (3 * (m + 1) - 1) : ℤ) =
        (Nat.fib (2 * (m + 1) - 1) : ℤ) * (Nat.fib m : ℤ) +
        (Nat.fib (2 * (m + 1)) : ℤ) * (Nat.fib (m + 1) : ℤ) := by
      have ha := fib_add_succ (2 * (m + 1) - 1) m
      rw [show 2 * (m + 1) - 1 + m + 1 = 3 * (m + 1) - 1 by omega,
          show 2 * (m + 1) - 1 + 1 = 2 * (m + 1) by omega] at ha
      exact_mod_cast ha
    have h2prev : (Nat.fib (2 * (m + 1) - 1) : ℤ) =
        (Nat.fib (2 * (m + 1) + 1) : ℤ) - (Nat.fib (2 * (m + 1)) : ℤ) := by
      have : Nat.fib (2 * (m + 1) + 1) = Nat.fib (2 * (m + 1) - 1) + Nat.fib (2 * (m + 1)) := by
        rw [show 2 * (m + 1) + 1 = (2 * (m + 1) - 1) + 2 by omega, Nat.fib_add_two,
            show 2 * (m + 1) - 1 + 1 = 2 * (m + 1) by omega]
      omega
    have hm2 : (Nat.fib (m + 2) : ℤ) = (Nat.fib m : ℤ) + (Nat.fib (m + 1) : ℤ) := by
      exact_mod_cast (Nat.fib_add_two (n := m))
    have hcas := fib_cassini (m + 1)
    have h3 : (Nat.fib (m + 3) : ℤ) = (Nat.fib (m + 1) : ℤ) + (Nat.fib (m + 2) : ℤ) := by
      exact_mod_cast (Nat.fib_add_two (n := m + 1))
    have hsq : (Nat.fib (m + 2) : ℤ) ^ 2 - (Nat.fib (m + 2) : ℤ) * (Nat.fib (m + 1) : ℤ) -
        (Nat.fib (m + 1) : ℤ) ^ 2 = (-1 : ℤ) ^ (m + 1) := by
      rw [h3] at hcas; linarith
    have h' : (Nat.fib (5 * (m + 1)) : ℤ) =
        (Nat.fib (3 * (m + 1) - 1) : ℤ) * (Nat.fib (2 * (m + 1)) : ℤ) +
        (Nat.fib (3 * (m + 1)) : ℤ) * (Nat.fib (2 * (m + 1) + 1) : ℤ) := by
      exact_mod_cast h
    have hsign2 : ((-1 : ℤ) ^ (m + 1)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    set a : ℤ := (Nat.fib (m + 1) : ℤ)
    set b : ℤ := (Nat.fib (m + 2) : ℤ)
    set s : ℤ := (-1 : ℤ) ^ (m + 1)
    have hfm : (Nat.fib m : ℤ) = b - a := by linarith
    have hb2 : b ^ 2 = a * b + a ^ 2 + s := by linarith
    rw [h', h3prev, h2prev, h3m, h2m1, h2m, hfm]
    have hb4 : b ^ 4 = (a * b + a ^ 2 + s) ^ 2 := by rw [show b ^ 4 = (b ^ 2) ^ 2 by ring, hb2]
    have hb3 : b ^ 3 = b * (a * b + a ^ 2 + s) := by rw [show b ^ 3 = b * b ^ 2 by ring, hb2]
    ring_nf
    rw [hb4, hb3, hb2]
    ring_nf
    rw [hb2, hsign2]
    ring


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a395522.R1.H2.lean#L492-L522 (via LTS Wiki)
private lemma pow_five_exact_fib (a : ℕ) :
    5 ^ a ∣ Nat.fib (5 ^ a) ∧ ¬ (5 ^ (a + 1) ∣ Nat.fib (5 ^ a)) := by
  induction a with
  | zero => decide
  | succ a ih =>
    obtain ⟨hd, hnd⟩ := ih
    have h5m := fib_five_mul_int (5 ^ a)
    rw [show 5 * 5 ^ a = 5 ^ (a + 1) by ring] at h5m
    have hdivZ : (5 ^ a : ℤ) ∣ (Nat.fib (5 ^ a) : ℤ) := Int.ofNat_dvd.mpr hd
    have h5fac : (5 : ℤ) ∣ 25 * (Nat.fib (5 ^ a) : ℤ) ^ 4 + 25 * (-1 : ℤ) ^ (5 ^ a) * (Nat.fib (5 ^ a) : ℤ) ^ 2 + 5 := by
      refine ⟨5 * (Nat.fib (5 ^ a) : ℤ) ^ 4 + 5 * (-1 : ℤ) ^ (5 ^ a) * (Nat.fib (5 ^ a) : ℤ) ^ 2 + 1, by ring⟩
    refine ⟨?_, ?_⟩
    · have hmul : (5 ^ (a + 1) : ℤ) ∣ (Nat.fib (5 ^ (a + 1)) : ℤ) := by
        rw [h5m, show (5 ^ (a + 1) : ℤ) = (5 ^ a : ℤ) * 5 by ring]
        exact mul_dvd_mul hdivZ h5fac
      exact Int.ofNat_dvd.mp hmul
    · intro hbad
      have hbadZ : (5 ^ (a + 2) : ℤ) ∣ (Nat.fib (5 ^ (a + 1)) : ℤ) := Int.ofNat_dvd.mpr hbad
      rw [h5m] at hbadZ
      set M : ℤ := 5 * (Nat.fib (5 ^ a) : ℤ) ^ 4 + 5 * (-1 : ℤ) ^ (5 ^ a) * (Nat.fib (5 ^ a) : ℤ) ^ 2 + 1
      have hEq : 25 * (Nat.fib (5 ^ a) : ℤ) ^ 4 + 25 * (-1 : ℤ) ^ (5 ^ a) * (Nat.fib (5 ^ a) : ℤ) ^ 2 + 5 = 5 * M := by
        dsimp [M]; ring
      rw [hEq, show (5 ^ (a + 2) : ℤ) = 5 * 5 ^ (a + 1) by ring] at hbadZ
      have hdiv2 : (5 ^ (a + 1) : ℤ) ∣ (Nat.fib (5 ^ a) : ℤ) * M := by
        obtain ⟨q, hq⟩ := hbadZ
        exact ⟨q, by linarith⟩
      have hcop : IsCoprime (5 ^ (a + 1) : ℤ) M := by
        apply IsCoprime.pow_left
        refine ⟨-(Nat.fib (5 ^ a) : ℤ) ^ 4 - (-1 : ℤ) ^ (5 ^ a) * (Nat.fib (5 ^ a) : ℤ) ^ 2, 1, ?_⟩
        dsimp [M]; ring
      exact hnd (Int.ofNat_dvd.mp (hcop.dvd_of_dvd_mul_right hdiv2))


theorem five_pow_reflects (r n : ℕ) (h : 5^r ∣ Nat.fib n) : 5^r ∣ n := by
  have hg : 5^r ∣ Nat.fib (Nat.gcd n (5^r)) := by
    rw [Nat.fib_gcd]
    exact Nat.dvd_gcd h (pow_five_exact_fib r).1
  obtain ⟨k, hk, hval⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp
    (Nat.gcd_dvd_right n (5^r))
  by_cases hlt : k < r
  · rw [hval] at hg
    exact False.elim ((pow_five_exact_fib k).2 ((Nat.pow_dvd_pow 5 (by omega : k+1 ≤ r)).trans hg))
  · have hkr : k = r := by omega
    rw [← hkr, ← hval]
    exact Nat.gcd_dvd_left _ _

end A273003Transfer

namespace FibonacciFiveIsometry

private def L (s : ℕ) : ℤ := 2*(Nat.fib (s+1):ℤ) - Nat.fib s

private theorem five_not_dvd_L (s : ℕ) : ¬ (5:ℤ) ∣ L s := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hp (s : ℕ) : ((L s : ℤ) : ZMod 5) = 2 * 3^s := by
    induction s with
    | zero => norm_num [L]
    | succ s ih =>
      have h := @Nat.fib_add_two s
      have hh : ((L (s+1) : ℤ) : ZMod 5) = 3 * ((L s : ℤ) : ZMod 5) := by
        dsimp [L]
        rw [h]
        push_cast
        have h5 : (5:ZMod 5)=0 := by decide
        linear_combination ((Nat.fib s:ZMod 5)-(Nat.fib (s+1):ZMod 5)) * h5
      rw [hh,ih,pow_succ]; ring
  intro h
  have hr := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h
  rw [hp] at hr
  exact (mul_ne_zero (by decide : (2:ZMod 5) ≠ 0)
    (pow_ne_zero _ (by decide : (3:ZMod 5) ≠ 0))) hr

private theorem addition (s d : ℕ) :
    Int.fib ((s:ℤ)+2*d) - Int.fib ((s:ℤ)-2*d) = Nat.fib (2*d) * L s := by
  let v := 2*(d:ℤ)
  have he : Even v := ⟨d, by dsimp [v]; ring⟩
  have ho : ¬Even (v+1) := by rintro ⟨t,ht⟩; dsimp [v] at ht; omega
  have ha := Int.fib_add v (s:ℤ)
  have hb := Int.fib_add (-v) (s:ℤ)
  rw [show -v-1 = -(v+1) by ring, Int.fib_neg, if_neg ho, Int.fib_neg, if_pos he] at hb
  have hc := Int.fib_add_two (v-1)
  rw [show v-1+2 = v+1 by ring, show v-1+1=v by ring] at hc
  change Int.fib ((s:ℤ)+v) - Int.fib ((s:ℤ)-v) = _
  rw [show (s:ℤ)+v=v+s by ring,show (s:ℤ)-v=(-v)+s by ring,ha,hb]
  have hx : Int.fib v = (Nat.fib (2*d):ℤ) := by dsimp [v]; norm_cast
  have hs : Int.fib ((s:ℤ)+1) = (Nat.fib (s+1):ℤ) := by norm_cast
  dsimp [L]
  simp only [Int.fib_natCast,hs] at *
  linear_combination (norm := ring_nf) -(Nat.fib s:ℤ) * hc +
    (2*(Nat.fib (s+1):ℤ)-(Nat.fib s:ℤ))*hx

theorem reflect_difference (k a d : ℕ)
    (h : Nat.fib (4*a) ≡ Nat.fib (4*(a+d)) [MOD 5^k]) : 5^k ∣ d := by
  have hd := Nat.modEq_iff_dvd.mp h
  have e := addition (4*a+2*d) d
  rw [show ((4*a+2*d:ℕ):ℤ)+2*d = ((4*(a+d):ℕ):ℤ) by push_cast; ring,
      show ((4*a+2*d:ℕ):ℤ)-2*d = ((4*a:ℕ):ℤ) by push_cast; ring] at e
  simp only [Int.fib_natCast] at e
  rw [e] at hd
  have cp := (show Prime (5:ℤ) by norm_num).coprime_iff_not_dvd.mpr (five_not_dvd_L (4*a+2*d))
  have hf : ((5:ℤ)^k) ∣ (Nat.fib (2*d):ℤ) := cp.pow_left.dvd_of_dvd_mul_right (by exact_mod_cast hd)
  have hdiv := A273003Transfer.five_pow_reflects k (2*d) (by exact_mod_cast hf)
  exact (show Nat.Coprime (5^k) 2 from (by decide : Nat.Coprime 5 2).pow_left k).dvd_of_dvd_mul_left hdiv

/-- The class of an index divisible by 4 is determined by its Fibonacci
value modulo 5^k. In particular every value occurs. -/
theorem all_residues (k : ℕ) :
    ∀ r : Fin (5^k), ∃ a : Fin (5^k), (Nat.fib (4*a.val)) % (5^k) = r.val := by
  let f : Fin (5^k) → Fin (5^k) := fun a => ⟨(Nat.fib (4*a.val)) % (5^k),
    Nat.mod_lt _ (by positivity)⟩
  have hi : Function.Injective f := by
    intro a b hab
    have he := congrArg Fin.val hab
    change Nat.fib _ % _ = Nat.fib _ % _ at he
    have go (u v : Fin (5^k)) (huv : u.val ≤ v.val)
        (h : Nat.fib (4*u.val) ≡ Nat.fib (4*v.val) [MOD 5^k]) : u.val = v.val := by
      have hv : v.val = u.val + (v.val - u.val) := by omega
      conv at h => rhs; rw [hv]
      have hd := reflect_difference k u.val (v.val-u.val) h
      have hlt : v.val-u.val < 5^k := (Nat.sub_le ..).trans_lt v.isLt
      exact (Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_dvd_of_lt hd hlt)).antisymm' huv
    apply Fin.ext
    rcases le_total a.val b.val with h|h
    · exact go _ _ h he
    · exact (go _ _ h he.symm).symm
  intro r
  obtain ⟨a,h⟩ := Finite.injective_iff_surjective.mp hi r
  exact ⟨a,congrArg Fin.val h⟩

#print axioms all_residues
end FibonacciFiveIsometry

/-! An index progression for which every string of decimal digits can be
lifted from a three-digit Fibonacci suffix. -/
namespace FibonacciDecimalLift
abbrev G := QuadraticAlgebra ℤ 1 1
def X : G := ⟨0,1⟩
def slope : G := ⟨1,8⟩

private theorem mul_coordinates (x z : G) : (x*z).im = x.re*z.im + x.im*z.re + x.im*z.im := by
  simp [QuadraticAlgebra.im_mul]

private theorem seed_stride :
    ∃ z : G, X^1500 = 1+1000*(slope+10*z) := by
  let z : G := ⟨((X^1500).re-1001)/10000, ((X^1500).im-8000)/10000⟩
  exact ⟨z, by decide +kernel +revert⟩

private theorem expand {R : Type*} [CommRing R] (M z : R) :
    ∃ y : R, (1+1000*M*z)^10 = 1+10000*M*(z+10*y) := by
  let w := 1000*M*z
  refine ⟨10*M*z^2*(45+120*w+210*w^2+252*w^3+210*w^4+120*w^5+45*w^6+10*w^7+w^8), ?_⟩
  dsimp [w]; ring

theorem stride (j : ℕ) :
    ∃ z : G, X^(1500*10^j) = 1+1000*(10:G)^j*(slope+10*z) := by
  induction j with
  | zero => simpa using seed_stride
  | succ j ih =>
    obtain ⟨z,hz⟩ := ih
    obtain ⟨v,hv⟩ := expand ((10:G)^j) (slope+10*z)
    refine ⟨z+v, ?_⟩
    rw [pow_succ,←mul_assoc,pow_mul,hz,hv,pow_succ]
    ring

private theorem fpow (n : ℕ) : (X^n).im = (Nat.fib n:ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more n h1 h2 =>
    have hx : X^2=X+1 := by decide +kernel
    rw [pow_add,hx,mul_add,←pow_succ,mul_one,QuadraticAlgebra.im_add,h2,h1,Nat.fib_add_two]
    omega

theorem step (j n : ℕ) :
    (Nat.fib (n+1500*10^j) : ℤ) ≡ (Nat.fib n:ℤ)+
      1000*10^j * ((X^n)*slope).im [ZMOD 10000*10^j] := by
  obtain ⟨z,hz⟩ := stride j
  rw [←fpow,←fpow,pow_add,hz]
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-((X^n)*z).im, ?_⟩
  have h : X^n*(1+1000*10^j*(slope+10*z)) =
      X^n + (algebraMap ℤ G (1000*10^j))*(X^n*slope) +
      (algebraMap ℤ G (10000*10^j))*(X^n*z) := by simp only [map_mul,map_pow,map_ofNat]; ring
  have scalar_im (t : ℤ) (w : G) : ((algebraMap ℤ G t)*w).im = t*w.im := by
    rw [QuadraticAlgebra.im_mul,QuadraticAlgebra.algebraMap_im,QuadraticAlgebra.algebraMap_re]; ring
  rw [h,QuadraticAlgebra.im_add,QuadraticAlgebra.im_add,scalar_im,scalar_im]
  ring

private lemma slope_on_branch (t : ℕ) :
    ((X^(1240+1500*t))*slope).im ≡ 3 [ZMOD 10] := by
  obtain ⟨z,hz⟩ := seed_stride
  have h (u : ℕ) : ∃ y : G, (X^1500)^u = 1+10*y := by
    induction u with
    | zero => exact ⟨0, by simp⟩
    | succ u ih =>
      obtain ⟨v,hv⟩ := ih
      let a := 100*(slope+10*z)
      refine ⟨v+a+10*v*a, ?_⟩
      rw [pow_succ,hv,hz]; dsimp [a]; ring
  obtain ⟨y,hy⟩ := h t
  have hs : ((X^1240)*slope).im ≡ 3 [ZMOD 10] := by decide +kernel
  apply Int.ModEq.trans _ hs
  apply Int.modEq_iff_dvd.mpr
  refine ⟨-(X^1240*y*slope).im, ?_⟩
  have e : X^(1240+1500*t)*slope = X^1240*slope + (10:G)*(X^1240*y*slope) := by
    rw [pow_add,pow_mul,hy]; ring
  rw [e,QuadraticAlgebra.im_add]
  have ten_im (w : G) : ((10:G)*w).im=10*w.im := by
    change ((⟨10,0⟩:G)*w).im=10*w.im
    rw [QuadraticAlgebra.im_mul]; simp
  rw [ten_im]; ring

private theorem branch_step (j t : ℕ) :
    (Nat.fib (1240+1500*(t+10^j)) : ℤ) ≡ (Nat.fib (1240+1500*t):ℤ)+
      3*(1000*10^j) [ZMOD 10*(1000*10^j)] := by
  have h := step j (1240+1500*t)
  rw [show 1240+1500*(t+10^j) = (1240+1500*t)+1500*10^j by ring]
  rw [show (10*(1000*10^j):ℤ) = 10000*10^j by ring]
  refine h.trans (Int.modEq_iff_dvd.mpr ?_)
  obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp (slope_on_branch t)
  refine ⟨k, ?_⟩
  linear_combination (1000*(10:ℤ)^j)*hk

private theorem branch_steps (j t a : ℕ) :
    (Nat.fib (1240+1500*(t+10^j*a)) : ℤ) ≡ (Nat.fib (1240+1500*t):ℤ)+
      3*(1000*10^j)*a [ZMOD 10*(1000*10^j)] := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h := branch_step j (t+10^j*a)
    rw [show t+10^j*(a+1) = t+10^j*a+10^j by ring]
    apply h.trans
    convert (ih.add_right (3*(1000*(10:ℤ)^j))) using 1
    push_cast
    ring

/-- Every decimal residue reducing to 555 modulo 1000 occurs at a Fibonacci
index in the progression 1240 + 1500t. -/
theorem all_extensions (r : ℤ) (hr : r ≡ 555 [ZMOD 1000]) (j : ℕ) :
    ∃ t : ℕ, (Nat.fib (1240+1500*t):ℤ) ≡ r [ZMOD 1000*10^j] := by
  induction j with
  | zero =>
    refine ⟨0,?_⟩
    have hs : (Nat.fib 1240:ℤ) ≡ 555 [ZMOD 1000] := by decide +kernel
    simpa only [Nat.mul_zero, Nat.add_zero, pow_zero, mul_one] using hs.trans hr.symm
  | succ j ih =>
    obtain ⟨t,ht⟩ := ih
    obtain ⟨k,hk⟩ := Int.modEq_iff_dvd.mp ht
    let a := (7*k%10).toNat
    have ha : (a:ℤ)=7*k%10 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
    refine ⟨t+10^j*a,?_⟩
    rw [pow_succ,show (1000*(10^j*10):ℤ) = 10*(1000*10^j) by ring]
    apply (branch_steps j t a).trans
    apply Int.modEq_iff_dvd.mpr
    obtain ⟨l,hl⟩ : (10:ℤ) ∣ k-3*a := by
      rw [ha]; exact ⟨3*(7*k/10)-2*k, by omega⟩
    refine ⟨l, ?_⟩
    linear_combination hk + (1000*(10:ℤ)^j)*hl

/-- Such a residue continues to occur beyond every prescribed index. -/
theorem arbitrarily_late (r : ℤ) (hr : r ≡ 555 [ZMOD 1000]) (j bound : ℕ) :
    ∃ n ≥ bound, (Nat.fib n:ℤ) ≡ r [ZMOD 1000*10^j] := by
  obtain ⟨t,ht⟩ := all_extensions r hr j
  let a := bound
  refine ⟨1240+1500*(t+10^j*a), ?_, ?_⟩
  · have he := Nat.one_le_pow j 10 (by decide)
    dsimp [a]; nlinarith
  · let Q : ℤ := 1000*10^j
    have h := branch_steps j t a
    change _ ≡ _ [ZMOD 10*Q] at h
    have hp := Int.modEq_iff_dvd.mp h
    obtain ⟨b,hb⟩ := hp
    apply Int.ModEq.trans _ ht
    apply Int.modEq_iff_dvd.mpr
    refine ⟨10*b-3*a, ?_⟩
    dsimp [Q] at hb
    linarith only [hb]

#print axioms arbitrarily_late
#print axioms all_extensions
#print axioms stride
#print axioms step
end FibonacciDecimalLift

/-! Square classes used by the Fibonacci digit problem. The positive embedding
of this quadratic algebra sends `phi` to the golden ratio and `rad q` to
`q * sqrt 5`. -/
namespace FibonacciSquareclasses

abbrev K := QuadraticAlgebra ℚ 5 0

def phi : K := ⟨1/2, 1/2⟩
def rad (q : ℚ) : K := ⟨0,q⟩
def ten : K := ⟨10,0⟩

private theorem ten_not_square (z : K) (h : z * z = ten) : False := by
  have hr := congrArg QuadraticAlgebra.re h
  have hi := congrArg QuadraticAlgebra.im h
  simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, ten] at hr hi
  have hab : z.re * z.im = 0 := by linarith
  rcases mul_eq_zero.mp hab with ha | hb
  · have bad : ¬IsSquare (2:ℚ) := by norm_num
    apply bad
    refine ⟨z.im, ?_⟩
    rw [ha] at hr
    nlinarith
  · have bad : ¬IsSquare (10:ℚ) := by norm_num
    apply bad
    refine ⟨z.re, ?_⟩
    rw [hb] at hr
    nlinarith

private theorem norm_excludes_both (q x : ℚ) (hq : q ≠ 0) (h : x^2 = 5*q^2) : False := by
  have bad : ¬IsSquare (5:ℚ) := by norm_num
  apply bad
  refine ⟨x/q, ?_⟩
  field_simp
  linarith

/-- No nonempty product of the three bases is a square even after allowing its
square root to have arbitrary rational coefficients in the quadratic field. -/
theorem squareclass_independent (q : ℚ) (hq : q ≠ 0) (a b c : Bool) (z : K)
    (h : z*z = (if a then phi else 1) * (if b then ten else 1) *
        (if c then rad q else 1)) : a = false ∧ b = false ∧ c = false := by
  have hn := congrArg (QuadraticAlgebra.norm (R := ℚ) (a := 5) (b := 0)) h
  have hp : QuadraticAlgebra.norm phi = -1 := by norm_num [QuadraticAlgebra.norm_def, phi]
  have ht : QuadraticAlgebra.norm ten = 100 := by norm_num [QuadraticAlgebra.norm_def, ten]
  have hs : QuadraticAlgebra.norm (rad q) = -5*q^2 := by
    simp [QuadraticAlgebra.norm_def, rad]
    ring
  let x := QuadraticAlgebra.norm z
  have xx : 0 ≤ x*x := mul_self_nonneg _
  have qq : 0 < q^2 := sq_pos_of_ne_zero hq
  simp only [map_mul] at hn
  change x*x = _ at hn
  cases a <;> cases b <;> cases c <;>
    simp only [Bool.false_eq_true, Bool.true_eq, ↓reduceIte, one_mul, mul_one,
      hp, ht, hs, map_one, and_true, and_self, and_false] at h hn ⊢
  all_goals first
    | trivial
    | exact ten_not_square z h
    | nlinarith only [xx,qq,hn]
    | apply norm_excludes_both q x hq; nlinarith only [hn]
    | apply norm_excludes_both q (x/10) hq; nlinarith only [hn]

#print axioms squareclass_independent
end FibonacciSquareclasses
