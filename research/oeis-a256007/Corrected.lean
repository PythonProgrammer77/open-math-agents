import OMAStatements.S_oeis_a256007

/-!
# The bounded orbits of Kimberling’s golden-ratio map

For the map on natural numbers that multiplies odd inputs by the golden
ratio and divides even inputs by it, rounding down in both cases, Theorems
`Kimberling.intended` and `Kimberling.bounded_iff_term` classify every
bounded orbit. The final power-series calculation verifies Barker’s stated
generating function using the previously proved recurrence.

The five enumeration lemmas and the recurrence in `A256007Prior` reproduce
the upstream proof at commit 6ea5db71ea043eabe7283ea852d2f6b0f584c407,
proofs/oeis-a256007.lean. The original definitions are due to Haruzame0.
-/

namespace A256007Prior
open OMA.S_oeis_a256007 Nat

def g (n : ℕ) : ℕ := if n < 4 then n else 2 * fib ((n - 4) / 3 + 4) - 2 + (n - 4) % 3

lemma D (n) : ∃ k, (n - 4) / 3 = k ∧ 3 * k + 6 + g n = 2 * fib (k + 4) + n :=
  ⟨_, rfl, by have := @fib_pos ((n - 4) / 3 + 4); rw [g]; split; interval_cases n <;> rfl; omega⟩

lemma M : StrictMono g := strictMono_nat_of_lt_succ fun n => by
  obtain ⟨k, _⟩ := D n
  obtain ⟨l, _⟩ := D (n + 1)
  have := @fib_pos (k + 1)
  obtain rfl | rfl : l = k ∨ l = k + 1 := by omega
  all_goals simp only [fib_add_two] at *; omega

lemma I (m) : good m ↔ ∃ n, g n = m := ⟨fun ⟨_, ⟨i, _, rfl⟩, _⟩ => by
    have := @fib_pos i
    by_cases i < 4
    · have : fib i ≤ 2 := fib_mono (by omega : i ≤ 3)
      exact ⟨m, by have : m ≤ 4 := by omega
                   interval_cases m <;> decide⟩
    · obtain ⟨k, _, h⟩ := D (m + 3 * i - 6 - 2 * fib i)
      obtain rfl : i = k + 4 := by omega
      exact ⟨_, Nat.add_left_cancel (h.trans (by omega))⟩,
  by
    rintro ⟨n, rfl⟩
    by_cases n < 4
    · exact ⟨_, ⟨n ⊔ 1, by omega, rfl⟩, by interval_cases n <;> decide⟩
    · obtain ⟨k, _⟩ := D n
      exact ⟨_, ⟨k + 4, by omega, rfl⟩, by omega⟩⟩

lemma E (j) : nth good j = g j := by
  rw [← nth_comp_of_strictMono M (fun _ => (I _).1) fun h =>
    absurd h ((Set.infinite_range_of_injective M.injective).mono fun x => (I x).2)]
  simp [I]

theorem recurrence : type_of% @OMA.S_oeis_a256007.main := fun n _ => by
  obtain ⟨a, _⟩ := D n
  obtain ⟨b, _⟩ := D (n - 3)
  obtain ⟨c, _⟩ := D (n - 9)
  obtain ⟨rfl, rfl⟩ : a = c + 3 ∧ b = c + 2 := by omega
  simp only [term, E, fib_add_two] at *
  omega
end A256007Prior

namespace Kimberling
open scoped goldenRatio
open Real
noncomputable def rise (n : ℕ) := ⌊(n:ℝ)*φ⌋₊
noncomputable def fall (n : ℕ) := ⌊(n:ℝ)/φ⌋₊
noncomputable def step (n : ℕ) := if n%2=1 then rise n else fall n
def bounded (n : ℕ) : Prop := ∃ b : ℕ, ∀ i : ℕ, (step^[i]) n ≤ b

theorem phi_range : (8:ℝ)/5 < φ ∧ φ < (13:ℝ)/8 := by
  have A := Real.goldenRatio_sq
  have B := Real.one_lt_goldenRatio
  constructor
  · by_contra! h; nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ φ+3/5 by linarith)]
  · by_contra! h; nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ φ+5/8 by linarith)]

theorem rise_bounds {n : ℕ} (hn : 0<n) :
    (rise n:ℝ)<n*φ ∧ (n:ℝ)*φ<rise n+1 := by
  refine ⟨lt_of_le_of_ne (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) goldenRatio_pos.le)) ?_,Nat.lt_floor_add_one _⟩
  exact ((goldenRatio_irrational.natCast_mul (Nat.ne_of_gt hn)).ne_nat (rise n)).symm

theorem fall_rise {n : ℕ} (hn : 0<n) : fall (rise n) = n-1 := by
  apply (Nat.floor_eq_iff (by positivity : 0 ≤ (rise n:ℝ)/φ)).mpr
  rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one,le_div_iff₀ goldenRatio_pos,div_lt_iff₀ goldenRatio_pos]
  obtain ⟨lo,hi⟩ := rise_bounds hn
  constructor <;> nlinarith [one_lt_goldenRatio]

theorem rise_rise {n : ℕ} (hn : 0<n) : rise (rise n) = n+rise n-1 := by
  apply (Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg _) goldenRatio_pos.le)).mpr
  rw [Nat.cast_sub (by omega : 1 ≤ n+rise n),Nat.cast_add,Nat.cast_one]
  obtain ⟨lo,hi⟩ := rise_bounds hn
  have h₁ := mul_pos (sub_pos.mpr one_lt_goldenRatio) (sub_pos.mpr lo)
  have h₂ := mul_lt_mul_of_pos_left (show (n:ℝ)*φ-rise n < 1 by linarith) (sub_pos.mpr one_lt_goldenRatio)
  have E : (φ-1)*((n:ℝ)*φ-rise n) = n+rise n-(rise n:ℝ)*φ := by
    linear_combination (n:ℝ)*goldenRatio_sq
  constructor <;> linarith [goldenRatio_lt_two]

theorem rise_growth {n : ℕ} (hn : 2 ≤ n) : n<rise n := by
  apply Nat.le_floor
  push_cast
  have H : (2:ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [mul_nonneg (sub_nonneg.mpr H) (sub_nonneg.mpr (le_of_lt phi_range.1)),phi_range.1]

theorem fall_lt {n : ℕ} (hn : 0<n) : fall n<n := by
  apply (Nat.floor_lt (by positivity : 0 ≤ (n:ℝ)/φ)).mpr
  rw [div_lt_iff₀ goldenRatio_pos]
  nlinarith [mul_pos (by exact_mod_cast hn : (0:ℝ)<n) (sub_pos.mpr one_lt_goldenRatio)]

theorem bounded_step (n : ℕ) : bounded (step n) ↔ bounded n := by
  constructor
  · rintro ⟨b,h⟩
    refine ⟨max b n,?_⟩
    intro i
    cases i with
    | zero => exact le_max_right _ _
    | succ i => exact (h i).trans (le_max_left _ _)
  · rintro ⟨b,h⟩
    exact ⟨b, fun i => h (i+1)⟩

def escape (n : ℕ) : Prop := 2 ≤ n ∧ n%2=1 ∧ rise n%2=1

theorem escape_step {n : ℕ} (h : escape n) : escape (step n) ∧ n<step n := by
  obtain ⟨hn,ho,hr⟩ := h
  rw [step,if_pos ho]
  have hg := rise_growth hn
  refine ⟨⟨by omega,hr,?_⟩,hg⟩
  rw [rise_rise (by omega)]
  omega

theorem escape_unbounded {n : ℕ} (h : escape n) : ¬bounded n := by
  have inc : ∀ i : ℕ, escape ((step^[i]) n) ∧ n+i ≤ (step^[i]) n := by
    intro i
    induction i with
    | zero => exact ⟨h,le_rfl⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      have A := escape_step ih.1
      exact ⟨A.1,by omega⟩
  rintro ⟨b,hb⟩
  have := (inc (b+1)).2
  have := hb (b+1)
  omega
end Kimberling

namespace Kimberling
open scoped goldenRatio
open Real
open OMA.S_oeis_a256007

def nearFib (n f : ℕ) : Prop := 2*f ≤ n+2 ∧ n ≤ 2*f

theorem good_iff_near (n : ℕ) : good n ↔ ∃ i : ℕ, 0 < i ∧ nearFib n (Nat.fib i) := by
  constructor
  · rintro ⟨_,⟨i,hi,rfl⟩,h⟩
    exact ⟨i,hi,by unfold nearFib; omega⟩
  · rintro ⟨i,hi,h⟩
    have hf : 0 < Nat.fib i := Nat.fib_pos.mpr hi
    refine ⟨_,⟨i,hi,rfl⟩,?_⟩
    unfold nearFib at h
    omega

theorem fib_error {i : ℕ} (hi : 4 ≤ i) :
    |(Nat.fib (i+1):ℝ)-φ*Nat.fib i| < 1/6 := by
  rw [fib_succ_sub_goldenRatio_mul_fib,abs_pow]
  have b : |ψ| ≤ 5/8 := by
    rw [abs_of_neg goldenConj_neg]; linarith [goldenRatio_add_goldenConj,phi_range.2]
  calc
    |ψ|^i ≤ |ψ|^4 := pow_le_pow_of_le_one (abs_nonneg _) (by linarith) hi
    _ ≤ ((5:ℝ)/8)^4 := pow_le_pow_left₀ (abs_nonneg _) b _
    _ < _ := by norm_num

theorem fall_bounds (n : ℕ) :
    φ*(fall n:ℝ) ≤ n ∧ (n:ℝ) < φ*((fall n:ℝ)+1) := by
  have L : (fall n:ℝ) ≤ (n:ℝ)/φ := Nat.floor_le (by positivity)
  have R : (n:ℝ)/φ < (fall n:ℝ)+1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ goldenRatio_pos] at L
  rw [div_lt_iff₀ goldenRatio_pos] at R
  constructor <;> linarith

theorem even_window (k i : ℕ) (hi : 4 ≤ i) :
    nearFib (fall (2*k)) (Nat.fib i) ↔ nearFib (2*k) (Nat.fib (i+1)) := by
  let f := Nat.fib i
  let s := Nat.fib (i+1)
  let a := fall (2*k)
  have herr : |(s:ℝ)-φ*f|<1/6 := fib_error hi
  obtain ⟨e1,e2⟩ := abs_lt.mp herr
  obtain ⟨lo,high⟩ := fall_bounds (2*k)
  change φ*(a:ℝ) ≤ ((2*k : ℕ):ℝ) at lo
  change ((2*k:ℕ):ℝ)<φ*((a:ℝ)+1) at high
  push_cast at lo high
  change (2*f ≤ a+2 ∧ a ≤ 2*f) ↔ (2*s ≤ 2*k+2 ∧ 2*k ≤ 2*s)
  obtain ⟨pl,ph⟩ := phi_range
  constructor
  · rintro ⟨h₁,h₂⟩
    have t₁ : 2*(f:ℝ) ≤ a+2 := by exact_mod_cast h₁
    have t₂ : (a:ℝ) ≤ 2*f := by exact_mod_cast h₂
    constructor
    · by_contra! h
      have g : (k:ℝ)+2 ≤ s := by exact_mod_cast (show k+2 ≤ s by omega)
      nlinarith [mul_nonneg goldenRatio_pos.le (sub_nonneg.mpr t₁)]
    · by_contra! h
      have g : (s:ℝ)+1 ≤ k := by exact_mod_cast (show s+1 ≤ k by omega)
      nlinarith [mul_nonneg goldenRatio_pos.le (sub_nonneg.mpr t₂)]
  · rintro ⟨h₁,h₂⟩
    have t₁ : (s:ℝ) ≤ k+1 := by exact_mod_cast (show s ≤ k+1 by omega)
    have t₂ : (k:ℝ) ≤ s := by exact_mod_cast (show k ≤ s by omega)
    constructor
    · by_contra! h
      have g : (a:ℝ)+3 ≤ 2*f := by exact_mod_cast (show a+3 ≤ 2*f by omega)
      nlinarith [mul_nonneg goldenRatio_pos.le (sub_nonneg.mpr g)]
    · by_contra! h
      have g : 2*(f:ℝ)+1 ≤ a := by exact_mod_cast (show 2*f+1 ≤ a by omega)
      nlinarith [mul_nonneg goldenRatio_pos.le (sub_nonneg.mpr g)]

theorem rise_before_fib (i : ℕ) (hi : 4 ≤ i) :
    rise (2*Nat.fib i-1)=2*Nat.fib (i+1)-2 := by
  have hf := Nat.fib_pos.mpr (by omega : 0 < i)
  have hs := Nat.fib_pos.mpr (by omega : 0 < i+1)
  apply (Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg _) goldenRatio_pos.le)).mpr
  rw [Nat.cast_sub (by omega : 1 ≤ 2*Nat.fib i),Nat.cast_sub (by omega : 2 ≤ 2*Nat.fib (i+1))]
  push_cast
  obtain ⟨e1,e2⟩ := abs_lt.mp (fib_error hi)
  constructor <;> nlinarith [phi_range.1,phi_range.2]

theorem rise_after_fib (i : ℕ) (hi : 4 ≤ i) :
    rise (2*Nat.fib i+1)=2*Nat.fib (i+1)+1 := by
  apply (Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg _) goldenRatio_pos.le)).mpr
  push_cast
  obtain ⟨e1,e2⟩ := abs_lt.mp (fib_error hi)
  constructor <;> nlinarith [phi_range.1,phi_range.2]
end Kimberling

namespace Kimberling
open OMA.S_oeis_a256007

theorem even_membership {n : ℕ} (hn : 10 ≤ n) (he : n%2=0) : good (fall n) ↔ good n := by
  obtain ⟨k,rfl⟩ : ∃ k, n=2*k := ⟨n/2,by omega⟩
  rw [good_iff_near,good_iff_near]
  have H : 5 ≤ fall (2*k) := by
    apply Nat.le_floor
    rw [le_div_iff₀ Real.goldenRatio_pos]
    have h10 : (10:ℝ) ≤ (2*k:ℕ) := by exact_mod_cast hn
    push_cast at h10
    norm_num
    linarith [phi_range.2]
  constructor
  · rintro ⟨i,_,h⟩
    have hi : 4 ≤ i := by
      by_contra! hi
      have L := Nat.fib_mono (show i ≤ 3 by omega)
      change Nat.fib i ≤ 2 at L
      unfold nearFib at h
      omega
    exact ⟨i+1,by omega,(even_window k i hi).mp h⟩
  · rintro ⟨t,ht,h⟩
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ht)
    change nearFib (2*k) (Nat.fib (i+1)) at h
    have hi : 4 ≤ i := by
      by_contra! hi
      have L := Nat.fib_mono (show i+1 ≤ 4 by omega)
      change Nat.fib (i+1) ≤ 3 at L
      unfold nearFib at h
      omega
    exact ⟨i,by omega,(even_window k i hi).mpr h⟩

theorem odd_membership {n : ℕ} (hn : 10 ≤ n) (ho : n%2=1) :
    good n ↔ good (n-1) ∧ rise n%2=0 := by
  rw [good_iff_near,good_iff_near]
  constructor
  · rintro ⟨i,hi,h⟩
    unfold nearFib at h
    have H : 4 ≤ i := by
      by_contra! hl
      have L := Nat.fib_mono (show i ≤ 3 by omega)
      change Nat.fib i ≤ 2 at L
      omega
    have en : n=2*Nat.fib i-1 := by omega
    refine ⟨⟨i,hi,by unfold nearFib; omega⟩,?_⟩
    rw [en,rise_before_fib i H]
    omega
  · rintro ⟨⟨i,hi,h⟩,hpar⟩
    unfold nearFib at h
    have H : 4 ≤ i := by
      by_contra! hl
      have L := Nat.fib_mono (show i ≤ 3 by omega)
      change Nat.fib i ≤ 2 at L
      omega
    by_cases en : n=2*Nat.fib i+1
    · rw [en,rise_after_fib i H] at hpar
      omega
    · exact ⟨i,hi,by unfold nearFib; omega⟩

theorem small_good {n : ℕ} (hn : n < 10) : good n ↔ n≠7 := by
  rw [good_iff_near]
  constructor
  · rintro ⟨i,_,h⟩ rfl
    unfold nearFib at h
    by_cases t : i ≤ 4
    · have F := Nat.fib_mono t
      change Nat.fib i ≤ 3 at F
      omega
    · have F := Nat.fib_mono (show 5 ≤ i by omega)
      change 5 ≤ Nat.fib i at F
      omega
  · intro h
    by_cases a : n ≤ 2
    · exact ⟨2,by decide,by change 2 ≤ n+2 ∧ n ≤ 2; omega⟩
    by_cases b : n ≤ 4
    · exact ⟨3,by decide,by change 4 ≤ n+2 ∧ n ≤ 4; omega⟩
    by_cases c : n ≤ 6
    · exact ⟨4,by decide,by change 6 ≤ n+2 ∧ n ≤ 6; omega⟩
    exact ⟨5,by decide,by change 10 ≤ n+2 ∧ n ≤ 10; omega⟩

theorem bounded_fixed {n : ℕ} (h : step n=n) : bounded n := by
  refine ⟨n,fun i => le_of_eq ?_⟩
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply',ih,h]

theorem small_bounded {n : ℕ} (hn : n<10) : bounded n ↔ n≠7 := by
  have s0 : step 0=0 := by
    change fall 0=0
    simp [fall]
  have s1 : step 1=1 := by
    change rise 1=1
    apply (Nat.floor_eq_iff (by positivity : 0 ≤ (((1:ℕ):ℝ)*Real.goldenRatio))).mpr
    push_cast
    constructor <;> nlinarith [phi_range.1,phi_range.2]
  have s2 : step 2=1 := by
    change fall 2=1
    apply (Nat.floor_eq_iff (by positivity : 0 ≤ (((2:ℕ):ℝ)/Real.goldenRatio))).mpr
    rw [le_div_iff₀ Real.goldenRatio_pos,div_lt_iff₀ Real.goldenRatio_pos]
    push_cast
    constructor <;> nlinarith [phi_range.1,phi_range.2]
  have s3 : step 3=4 := by
    change rise 3=4
    apply (Nat.floor_eq_iff (by positivity : 0 ≤ (((3:ℕ):ℝ)*Real.goldenRatio))).mpr
    push_cast
    constructor <;> nlinarith [phi_range.1,phi_range.2]
  have s4 : step 4=2 := by
    change fall 4=2
    apply (Nat.floor_eq_iff (by positivity : 0 ≤ (((4:ℕ):ℝ)/Real.goldenRatio))).mpr
    rw [le_div_iff₀ Real.goldenRatio_pos,div_lt_iff₀ Real.goldenRatio_pos]
    push_cast
    constructor <;> nlinarith [phi_range.1,phi_range.2]
  have s5 : step 5=8 := by
    change rise 5=8
    apply (Nat.floor_eq_iff (by positivity : 0 ≤ (((5:ℕ):ℝ)*Real.goldenRatio))).mpr
    push_cast
    constructor <;> nlinarith [phi_range.1,phi_range.2]
  have s6 : step 6=3 := by
    change fall 6=3
    apply (Nat.floor_eq_iff (by positivity : 0 ≤ (((6:ℕ):ℝ)/Real.goldenRatio))).mpr
    rw [le_div_iff₀ Real.goldenRatio_pos,div_lt_iff₀ Real.goldenRatio_pos]
    push_cast
    constructor <;> nlinarith [phi_range.1,phi_range.2]
  have s7 : step 7=11 := by
    change rise 7=11
    apply (Nat.floor_eq_iff (by positivity : 0 ≤ (((7:ℕ):ℝ)*Real.goldenRatio))).mpr
    push_cast
    constructor <;> nlinarith [phi_range.1,phi_range.2]
  have s8 : step 8=4 := by
    change fall 8=4
    apply (Nat.floor_eq_iff (by positivity : 0 ≤ (((8:ℕ):ℝ)/Real.goldenRatio))).mpr
    rw [le_div_iff₀ Real.goldenRatio_pos,div_lt_iff₀ Real.goldenRatio_pos]
    push_cast
    constructor <;> nlinarith [phi_range.1,phi_range.2]
  have s9 : step 9=14 := by
    change rise 9=14
    apply (Nat.floor_eq_iff (by positivity : 0 ≤ (((9:ℕ):ℝ)*Real.goldenRatio))).mpr
    push_cast
    constructor <;> nlinarith [phi_range.1,phi_range.2]
  have s14 : step 14=8 := by
    change fall 14=8
    apply (Nat.floor_eq_iff (by positivity : 0 ≤ (((14:ℕ):ℝ)/Real.goldenRatio))).mpr
    rw [le_div_iff₀ Real.goldenRatio_pos,div_lt_iff₀ Real.goldenRatio_pos]
    push_cast
    constructor <;> nlinarith [phi_range.1,phi_range.2]
  have b0 := bounded_fixed s0
  have b1 := bounded_fixed s1
  have b2 : bounded 2 := (bounded_step 2).mp (s2 ▸ b1)
  have b4 : bounded 4 := (bounded_step 4).mp (s4 ▸ b2)
  have b3 : bounded 3 := (bounded_step 3).mp (s3 ▸ b4)
  have b6 : bounded 6 := (bounded_step 6).mp (s6 ▸ b3)
  have b8 : bounded 8 := (bounded_step 8).mp (s8 ▸ b4)
  have b5 : bounded 5 := (bounded_step 5).mp (s5 ▸ b8)
  have b14 : bounded 14 := (bounded_step 14).mp (s14 ▸ b8)
  have b9 : bounded 9 := (bounded_step 9).mp (s9 ▸ b14)
  have bad : ¬bounded 7 := escape_unbounded (n:=7) ⟨by decide,by decide,by change rise 7=11 at s7; rw [s7]⟩
  interval_cases n <;> simp_all

/-- Kimberling's original bounded-orbit conjecture, with the membership
predicate from the project's offset-zero enumeration. -/
theorem bounded_iff_good (n : ℕ) : bounded n ↔ good n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n<10
    · exact (small_bounded hs).trans (small_good hs).symm
    have hn : 10 ≤ n := by omega
    by_cases ho : n%2=1
    · by_cases hp : rise n%2=0
      · have eno : step n=rise n := by simp [step,ho]
        have es : step (step n)=n-1 := by
          rw [eno]
          simp [step,show ¬rise n%2=1 by omega,fall_rise (by omega : 0<n)]
        have hb := (bounded_step (step n)).trans (bounded_step n)
        rw [es] at hb
        rw [←hb,ih (n-1) (by omega),odd_membership hn ho,and_iff_left hp]
      · have hb := escape_unbounded (n:=n) ⟨by omega,ho,by omega⟩
        have hg : ¬good n := fun h => hp ((odd_membership hn ho).mp h).2
        simp [hb,hg]
    · have es : step n=fall n := by simp [step,ho]
      have hb := bounded_step n
      rw [es] at hb
      exact hb.symm.trans ((ih (fall n) (fall_lt (by omega))).trans (even_membership hn (by omega)))
end Kimberling

namespace Kimberling
open OMA.S_oeis_a256007
open PowerSeries A256007Prior
noncomputable def series : ℤ⟦X⟧ := PowerSeries.mk (fun n => (term n:ℤ))

/-- The cross-multiplied form of Barker's generating function.
The denominator has constant coefficient one. -/
theorem barker_series :
    series*((X-1)*(X^2+X+1)*(X^6+X^3-1)) =
    -X*(X^11+X^10+X^9+2*X^8+X^7-X^4-2*X^3-3*X^2-2*X-1) := by
  calc
    _ = series+series*X^9-(series*X^3+series*X^3) := by ring
    _ = X+X^2+X^2+X^3+X^3+X^3+X^4+X^4+X^5-X^8-X^9-X^9-X^10-X^11-X^12 := by
      apply PowerSeries.ext
      intro n
      simp only [map_add,map_sub,coeff_mul_X_pow',coeff_X_pow,coeff_X,series,coeff_mk]
      by_cases H : 12<n
      · have h := A256007Prior.recurrence n H
        simp only [if_pos (show 9 ≤ n by omega),if_pos (show 3 ≤ n by omega),
          if_neg (show n≠1 by omega),if_neg (show n≠2 by omega),if_neg (show n≠3 by omega),
          if_neg (show n≠4 by omega),if_neg (show n≠5 by omega),if_neg (show n≠8 by omega),
          if_neg (show n≠9 by omega),if_neg (show n≠10 by omega),if_neg (show n≠11 by omega),
          if_neg (show n≠12 by omega)]
        omega
      · have hn : n ≤ 12 := by omega
        interval_cases n <;> norm_num [term,E,g,Nat.fib]
    _ = _ := by ring
end Kimberling

namespace Kimberling
open OMA.S_oeis_a256007 A256007Prior

/-- The set of all iterates starting at the original index. -/
def orbit (n : ℕ) : Set ℕ := Set.range (fun k : ℕ => (step^[k]) n)

theorem orbit_bounded (n : ℕ) : BddAbove (orbit n) ↔ bounded n := by
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨b,fun k => hb ⟨k,rfl⟩⟩
  · rintro ⟨b,hb⟩
    exact ⟨b,fun _ ⟨k,hk⟩ => hk ▸ hb k⟩

/-- An orbit is bounded precisely when its start occurs in the offset-zero sequence. -/
theorem bounded_iff_term (n : ℕ) :
    BddAbove (orbit n) ↔ ∃ j : ℕ, term j=n := by
  rw [orbit_bounded,bounded_iff_good,I]
  simp only [term,E]

/-- The original conjecture, directly in terms of the absolute-value test in the OEIS title. -/
theorem intended (n : ℕ) : BddAbove (orbit n) ↔
    ∃ i : ℕ, 0 < i ∧ |(n:ℤ)+1-2*(Nat.fib i:ℤ)| ≤ 1 := by
  rw [orbit_bounded,bounded_iff_good,good_iff_near]
  constructor
  · rintro ⟨i,hi,h⟩
    exact ⟨i,hi,abs_le.mpr (by unfold nearFib at h; omega)⟩
  · rintro ⟨i,hi,h⟩
    have A := abs_le.mp h
    exact ⟨i,hi,by unfold nearFib; omega⟩
end Kimberling

theorem OMA.solution : type_of% @OMA.S_oeis_a256007.main := A256007Prior.recurrence
