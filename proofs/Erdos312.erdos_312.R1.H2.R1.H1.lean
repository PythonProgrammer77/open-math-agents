import OMAReductions.R_Erdos312_erdos_312_R1_H2_R1
import Mathlib

-- Credit: @PythonProgrammer77

/-! For a stable multiset of non-squarefree denominators up to X the reciprocal
mass is at most 128 times the Xth harmonic number. The proof charges each
denominator to a squared prime divisor. Within a prime block, multiplying
the rough quotients by small integers packs them into the harmonic sum.
A greedy packing argument then gives exponential approximation to one. -/
namespace Composite312

open Finset

theorem harmonic_sum (X : ℕ) :
    (harmonic X : ℝ) = ∑ n ∈ Icc 1 X, (n : ℝ)⁻¹ := by
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

theorem packing (T : Finset ℕ) (X D B : ℕ) (hD : 0 < D) (small : B ≤ D)
    (bounds : ∀ n ∈ T, 0 < n ∧ n ≤ X ∧ D ∣ n)
    (rough : ∀ a ∈ Icc 1 B, ∀ n ∈ T, a.Coprime n) :
    (D:ℝ)*(harmonic B:ℝ)*(∑ n ∈ T, (n:ℝ)⁻¹) ≤ (harmonic X:ℝ) := by
  let A := Icc 1 B
  let f := fun z : ℕ × ℕ => z.1*(z.2/D)
  have form (n : ℕ) (hn : n ∈ T) : n/D*D = n := Nat.div_mul_cancel (bounds n hn).2.2
  have maps : ∀ z ∈ A ×ˢ T, f z ∈ Icc 1 X := by
    rintro ⟨a,n⟩ h
    obtain ⟨ha,hn⟩ := mem_product.mp h
    obtain ⟨apos,ab⟩ := mem_Icc.mp ha
    have ndpos := Nat.div_pos (Nat.le_of_dvd (bounds n hn).1 (bounds n hn).2.2) hD
    refine mem_Icc.mpr ⟨Nat.mul_pos apos ndpos,?_⟩
    calc
      a * (n/D) ≤ D * (n/D) := Nat.mul_le_mul_right _ (ab.trans small)
      _ = n := (Nat.mul_comm ..).trans (form n hn)
      _ ≤ X := (bounds n hn).2.1
  have inj : Set.InjOn f (A ×ˢ T : Finset (ℕ × ℕ)) := by
    rintro ⟨a,n⟩ hx ⟨b,m⟩ hy eq
    obtain ⟨ha,hn⟩ := mem_product.mp hx
    obtain ⟨hb,hm⟩ := mem_product.mp hy
    change a*(n/D) = b*(m/D) at eq
    have ab : a ∣ b := by
      apply (Nat.Coprime.of_dvd_right (Nat.div_dvd_of_dvd (bounds m hm).2.2) (rough a ha m hm)).dvd_of_dvd_mul_right
      rw [←eq]
      exact dvd_mul_right _ _
    have ba : b ∣ a := by
      apply (Nat.Coprime.of_dvd_right (Nat.div_dvd_of_dvd (bounds n hn).2.2) (rough b hb n hn)).dvd_of_dvd_mul_right
      rw [eq]
      exact dvd_mul_right _ _
    obtain rfl := Nat.dvd_antisymm ab ba
    have e := Nat.eq_of_mul_eq_mul_left (show 0 < a from (mem_Icc.mp ha).1) eq
    exact Prod.ext rfl (by simpa [form n hn,form m hm] using congrArg (fun u : ℕ => u*D) e)
  have sub : (A ×ˢ T).image f ⊆ Icc 1 X := image_subset_iff.mpr maps
  have point (a n : ℕ) (ha : a ∈ A) (hn : n ∈ T) :
      ((f (a,n) : ℕ) : ℝ)⁻¹ = (D:ℝ)*(a:ℝ)⁻¹*(n:ℝ)⁻¹ := by
    have ar : (0:ℝ)<a := by exact_mod_cast (show 0 < a from (mem_Icc.mp ha).1)
    have nr : (0:ℝ)<n := by exact_mod_cast (bounds n hn).1
    have dr : (0:ℝ)<D := by exact_mod_cast hD
    have ud := Nat.div_pos (Nat.le_of_dvd (bounds n hn).1 (bounds n hn).2.2) hD
    have ur : (0:ℝ)<(n/D:ℕ) := by exact_mod_cast ud
    have e : ((n/D:ℕ):ℝ)*D=n := by exact_mod_cast form n hn
    dsimp only [f]
    push_cast
    field_simp
    nlinarith only [e]
  calc
    (D:ℝ)*(harmonic B:ℝ)*(∑ n ∈ T, (n:ℝ)⁻¹)
        = ∑ a ∈ A, ∑ n ∈ T, (D:ℝ)*(a:ℝ)⁻¹*(n:ℝ)⁻¹ := by
      have first : (D:ℝ)*(harmonic B:ℝ) = ∑ a ∈ A, (D:ℝ)*(a:ℝ)⁻¹ := by
        rw [harmonic_sum]
        exact mul_sum ..
      rw [first, sum_mul]
      exact sum_congr rfl (fun _ _ => mul_sum ..)
    _ = ∑ z ∈ A ×ˢ T, ((f z:ℕ):ℝ)⁻¹ := by
      rw [sum_product]
      exact sum_congr rfl (fun a ha => sum_congr rfl (fun n hn => (point a n ha hn).symm))
    _ = ∑ t ∈ (A ×ˢ T).image f, (t:ℝ)⁻¹ := (sum_image (f := fun t : ℕ => (t:ℝ)⁻¹) inj).symm
    _ ≤ (harmonic X:ℝ) := by
      rw [harmonic_sum]
      exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)

theorem harmonic_upper (B : ℕ) : (harmonic B:ℝ) ≤ B := by
  rw [harmonic_sum]
  calc
    (∑ n ∈ Icc 1 B, (n:ℝ)⁻¹) ≤ ∑ _n ∈ Icc 1 B, (1:ℝ) := by
      apply sum_le_sum
      intro n hn
      have h : (1:ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
      simpa using inv_anti₀ zero_lt_one h
    _ = B := by simp

theorem weighted_sum_le (S : Finset ℕ) (w : ℕ → ℕ) (b : ℕ)
    (bound : ∀ n ∈ S, w n ≤ b) :
    (∑ n ∈ S, (w n:ℝ)*(n:ℝ)⁻¹) ≤ b*(∑ n ∈ S, (n:ℝ)⁻¹) := by
  rw [mul_sum]
  apply sum_le_sum
  intro n hn
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (bound n hn)) (by positivity)

/-- A fixed square divisor costs at most twice the harmonic sum divided by p H_B. -/
theorem square_fiber (T : Finset ℕ) (w : ℕ → ℕ) (X p B : ℕ) (hp : p.Prime)
    (hB : 0 < B) (hBp : B*B ≤ p)
    (bounds : ∀ n ∈ T, 0 < n ∧ n ≤ X ∧ p*p ∣ n)
    (stable : ∀ n ∈ T, ∀ q, q.Prime → q ∣ n → w n < q) :
    (p:ℝ)*(harmonic B:ℝ)*(∑ n ∈ T, (w n:ℝ)*(n:ℝ)⁻¹) ≤ 2*(harmonic X:ℝ) := by
  let lo := T.filter (fun n => w n ≤ B)
  let hi := T.filter (fun n => ¬ w n ≤ B)
  have pd : 0 < p*p := Nat.mul_pos hp.pos hp.pos
  have Bp : B ≤ p*p := by
    have h1 : B ≤ B*B := by simpa using Nat.mul_le_mul_left B hB
    have h2 : p ≤ p*p := by simpa using Nat.mul_le_mul_left p hp.pos
    exact (h1.trans hBp).trans h2
  have hr : 0 ≤ (harmonic B:ℝ) := by
    rw [harmonic_sum]; exact sum_nonneg (fun _ _ => by positivity)
  have low_pack := packing lo X (p*p) 1 pd pd
    (fun n hn => bounds n (mem_filter.mp hn).1) (fun a ha _ _ => by
      have e : a=1 := by simpa using ha
      simp [e])
  have lone : (harmonic 1:ℝ) = 1 := by simp
  rw [lone,mul_one] at low_pack
  push_cast at low_pack
  have lp := weighted_sum_le lo w B (fun _ hn => (mem_filter.mp hn).2)
  have bnd : (harmonic B:ℝ)*B ≤ p := by
    exact (mul_le_mul_of_nonneg_right (harmonic_upper B) (Nat.cast_nonneg B)).trans
      (by exact_mod_cast hBp)
  have factor : (p:ℝ)*(harmonic B:ℝ)*B ≤ p*p := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left bnd (Nat.cast_nonneg p)
  have low : (p:ℝ)*(harmonic B:ℝ)*(∑ n ∈ lo, (w n:ℝ)*(n:ℝ)⁻¹) ≤ (harmonic X:ℝ) := by
    calc
      _ ≤ (p:ℝ)*(harmonic B:ℝ)*(B*(∑ n ∈ lo, (n:ℝ)⁻¹)) :=
        mul_le_mul_of_nonneg_left lp (mul_nonneg (Nat.cast_nonneg p) hr)
      _ ≤ (p:ℝ)*p*(∑ n ∈ lo, (n:ℝ)⁻¹) := by
        rw [←mul_assoc]
        exact mul_le_mul_of_nonneg_right factor (sum_nonneg (fun _ _ => by positivity))
      _ ≤ _ := low_pack
  have high_pack := packing hi X (p*p) B pd Bp
    (fun n hn => bounds n (mem_filter.mp hn).1) (fun a ha n hn => by
      by_contra bad
      obtain ⟨q,hq,hqa,hqn⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
      obtain ⟨apos,ab⟩ := mem_Icc.mp ha
      obtain ⟨nt,heavy⟩ := mem_filter.mp hn
      have qsmall := Nat.le_of_dvd apos hqa
      have wsmall := stable n nt q hq hqn
      omega)
  push_cast at high_pack
  have whigh := weighted_sum_le hi w p (fun n hn => by
    have nt := (mem_filter.mp hn).1
    exact (stable n nt p hp ((dvd_mul_right p p).trans (bounds n nt).2.2)).le)
  have high : (p:ℝ)*(harmonic B:ℝ)*(∑ n ∈ hi, (w n:ℝ)*(n:ℝ)⁻¹) ≤ (harmonic X:ℝ) := by
    calc
      _ ≤ (p:ℝ)*(harmonic B:ℝ)*(p*(∑ n ∈ hi, (n:ℝ)⁻¹)) :=
        mul_le_mul_of_nonneg_left whigh (mul_nonneg (Nat.cast_nonneg p) hr)
      _ = (p:ℝ)*p*(harmonic B:ℝ)*(∑ n ∈ hi, (n:ℝ)⁻¹) := by ring
      _ ≤ _ := high_pack
  have split := sum_filter_add_sum_filter_not T (fun n => w n ≤ B) (fun n => (w n:ℝ)*(n:ℝ)⁻¹)
  change (∑ n ∈ lo, (w n:ℝ)*(n:ℝ)⁻¹)+(∑ n ∈ hi, (w n:ℝ)*(n:ℝ)⁻¹)=_ at split
  rw [←split,mul_add]
  linarith


def primeBlock (j : ℕ) : Finset ℕ :=
  (Nat.primesLE (4^(j+1))).filter (fun p => 4^j < p)

theorem block_size (j : ℕ) :
    (primeBlock j).card*(j+1) ≤ 8*(4^j) := by
  let T := primeBlock j
  have lpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have lfour : Real.log 4 = 2*Real.log 2 := by
    convert Real.log_pow 2 2 using 1 <;> norm_num
  have small (p : ℕ) (hp : p ∈ T) : ((j:ℝ)+1)*Real.log 2 ≤ Real.log p := by
    obtain ⟨mem,gt⟩ := mem_filter.mp hp
    by_cases h : j=0
    · subst j
      simpa using Real.log_le_log (by norm_num) (Nat.cast_le.mpr (Nat.two_le_of_mem_primesLE mem))
    · have gtR : (4:ℝ)^j ≤ p := by exact_mod_cast gt.le
      have le := Real.log_le_log (by positivity : (0:ℝ)<4^j) gtR
      rw [Real.log_pow,lfour] at le
      have jbound : (1:ℝ) ≤ j := by exact_mod_cast (show 1≤j by omega)
      nlinarith only [le,mul_le_mul_of_nonneg_right jbound lpos.le]
  have total : ((T.card*(j+1) : ℕ):ℝ)*Real.log 2 ≤ (8*(4^j : ℕ):ℝ)*Real.log 2 := by
    calc
      _ = ∑ _p ∈ T, (((j:ℝ)+1)*Real.log 2) := by simp; ring
      _ ≤ ∑ p ∈ T, Real.log p := sum_le_sum small
      _ ≤ Chebyshev.theta (4^(j+1) : ℕ) := by
        rw [Chebyshev.theta_eq_sum_primesLE_log]
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => Real.log_natCast_nonneg p)
      _ ≤ Real.log 4*((4^(j+1) : ℕ):ℝ) := Chebyshev.theta_le_log4_mul_x (by positivity)
      _ = _ := by rw [lfour]; push_cast; rw [pow_succ]; ring
  exact_mod_cast (le_of_mul_le_mul_right total lpos)

theorem harmonic_block_lower (j : ℕ) : (j:ℝ)+1 ≤ 4*(harmonic (2^j):ℝ) := by
  have cmp : (2:ℝ)^j ≤ ((2^j+1:ℕ):ℝ) := by push_cast; linarith
  have L := Real.log_le_log (by positivity : (0:ℝ)<2^j) cmp
  rw [Real.log_pow] at L
  have h := log_add_one_le_harmonic (2^j)
  have logtwo : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have powerpos : 0 < (2:ℕ)^j := by positivity
  have first : (1:ℝ) ≤ (harmonic (2^j):ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    have incl : 1 ∈ Icc 1 (2^j) := mem_Icc.mpr ⟨le_rfl,powerpos⟩
    simpa using (single_le_sum (f := fun n : ℕ => (((n:ℚ)⁻¹ : ℚ):ℝ))
      (fun _ _ => by positivity) incl)
  nlinarith only [first,h,L,mul_le_mul_of_nonneg_left logtwo (Nat.cast_nonneg j)]


theorem block_mass (F : ℕ → ℝ) (H : ℝ) (hH : 0 ≤ H) (hF : ∀ p, 0 ≤ F p)
    (cost : ∀ j p, p ∈ primeBlock j → (p:ℝ)*(harmonic (2^j):ℝ)*F p ≤ 2*H)
    (j : ℕ) : ((j:ℝ)+1)^2 * (∑ p ∈ primeBlock j, F p) ≤ 64*H := by
  let T := primeBlock j
  let b := ((4^j:ℕ):ℝ)
  let J := (j:ℝ)+1
  have bpos : 0 < b := by dsimp [b]; positivity
  have jp : 0 ≤ J := by dsimp [J]; positivity
  have sizes : (T.card:ℝ)*J ≤ 8*b := by dsimp only [T,J,b]; exact_mod_cast block_size j
  have per (p : ℕ) (hp : p ∈ T) : b*J*F p ≤ 8*H := by
    have order : b ≤ (p:ℝ) := by dsimp only [b]; exact_mod_cast (mem_filter.mp hp).2.le
    have prod : b*J ≤ (p:ℝ)*(4*(harmonic (2^j):ℝ)) :=
      mul_le_mul order (harmonic_block_lower j) jp (Nat.cast_nonneg p)
    calc
      b*J*F p ≤ (p:ℝ)*(4*(harmonic (2^j):ℝ))*F p := mul_le_mul_of_nonneg_right prod (hF p)
      _ = 4*((p:ℝ)*(harmonic (2^j):ℝ)*F p) := by ring
      _ ≤ 8*H := by linarith [cost j p hp]
  have avg : b*J*(∑ p ∈ T, F p) ≤ (T.card:ℝ)*(8*H) := by
    rw [mul_sum]
    simpa using sum_le_sum per
  change J^2*(∑ p ∈ T, F p) ≤ 64*H
  apply le_of_mul_le_mul_left (a := b) _ bpos
  calc
    b*(J^2*(∑ p ∈ T, F p)) = (b*J*(∑ p ∈ T, F p))*J := by ring
    _ ≤ ((T.card:ℝ)*(8*H))*J := mul_le_mul_of_nonneg_right avg jp
    _ = ((T.card:ℝ)*J)*(8*H) := by ring
    _ ≤ (8*b)*(8*H) := mul_le_mul_of_nonneg_right sizes (by positivity)
    _ = b*(64*H) := by ring

theorem prime_prefix (F : ℕ → ℝ) (H : ℝ) (hH : 0 ≤ H) (hF : ∀ p, 0 ≤ F p)
    (cost : ∀ j p, p ∈ primeBlock j → (p:ℝ)*(harmonic (2^j):ℝ)*F p ≤ 2*H)
    (j : ℕ) : (∑ p ∈ Nat.primesLE (4^j), F p) ≤ 128*H*(1-1/((j:ℝ)+1)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    let J := (j:ℝ)+1
    have jp : 0 < J := by dsimp [J]; positivity
    have one : 1 ≤ J := by dsimp [J]; linarith [Nat.cast_nonneg (α := ℝ) j]
    have next : 0 < J+1 := by positivity
    have cut : (Nat.primesLE (4^(j+1))).filter (fun p => ¬4^j < p) = Nat.primesLE (4^j) := by
      ext p
      simp only [mem_filter, Nat.mem_primesLE, not_lt]
      have order : (4:ℕ)^j ≤ 4^(j+1) := Nat.pow_le_pow_right (by decide) (by omega)
      constructor
      · rintro ⟨⟨_,h⟩,le⟩
        exact ⟨le,h⟩
      · rintro ⟨le,h⟩
        exact ⟨⟨le.trans order,h⟩,le⟩
    have split := sum_filter_add_sum_filter_not (Nat.primesLE (4^(j+1))) (fun p => 4^j < p) F
    rw [cut] at split
    change (∑ p ∈ primeBlock j, F p)+(∑ p ∈ Nat.primesLE (4^j), F p)=_ at split
    have block := block_mass F H hH hF cost j
    change J^2*(∑ p ∈ primeBlock j, F p) ≤ 64*H at block
    have Spos : 0 ≤ ∑ p ∈ primeBlock j, F p := sum_nonneg (fun p _ => hF p)
    have smaller : (∑ p ∈ primeBlock j, F p)*(J*(J+1)) ≤ 128*H := by
      have coeff : J*(J+1) ≤ 2*J^2 := by nlinarith only [mul_nonneg jp.le (sub_nonneg.mpr one)]
      nlinarith only [mul_le_mul_of_nonneg_left coeff Spos,block]
    have gain : (∑ p ∈ primeBlock j, F p) ≤ 128*H*(1/J-1/(J+1)) := by
      have e : 128*H*(1/J-1/(J+1)) = (128*H)/(J*(J+1)) := by field_simp; ring
      rw [e]
      exact (le_div_iff₀ (mul_pos jp next)).mpr smaller
    rw [←split]
    push_cast
    change _ ≤ 128*H*(1-1/(J+1))
    change _ ≤ 128*H*(1-1/J) at ih
    linarith

/-- Stable multiplicities on non-squarefree denominators have at most logarithmic
total reciprocal mass up to X. An index may be charged to several squared primes. -/
theorem cutoff_mass (A : Multiset ℕ) (X : ℕ)
    (support : ∀ n ∈ A, 0 < n ∧ n ≤ X ∧ ¬ Squarefree n)
    (stable : ∀ n ∈ A, ∀ q : ℕ, q.Prime → q ∣ n → A.count n < q) :
    (A.map (fun n : ℕ => (n:ℝ)⁻¹)).sum ≤ 128*(harmonic X:ℝ) := by
  classical
  let V := A.toFinset
  let W := fun n : ℕ => (A.count n:ℝ)*(n:ℝ)⁻¹
  let F := fun p : ℕ => ∑ n ∈ V.filter (fun n => p*p ∣ n), W n
  have nn (n : ℕ) : 0 ≤ W n := by dsimp [W]; positivity
  have nonneg (p : ℕ) : 0 ≤ F p := sum_nonneg (fun n _ => nn n)
  have cost (j p : ℕ) (hp : p ∈ primeBlock j) :
      (p:ℝ)*(harmonic (2^j):ℝ)*F p ≤ 2*(harmonic X:ℝ) := by
    have prime := Nat.prime_of_mem_primesLE (mem_filter.mp hp).1
    have eqpow : (2:ℕ)^j * 2^j = 4^j := by rw [←mul_pow]; norm_num
    have bound : (2:ℕ)^j*2^j ≤ p := by rw [eqpow]; exact (mem_filter.mp hp).2.le
    apply square_fiber _ A.count X p (2^j) prime (by positivity) bound
    · intro n hn
      have h := support n (Multiset.mem_toFinset.mp (mem_filter.mp hn).1)
      exact ⟨h.1,h.2.1,(mem_filter.mp hn).2⟩
    · intro n hn
      exact stable n (Multiset.mem_toFinset.mp (mem_filter.mp hn).1)
  have covered : (∑ n ∈ V, W n) ≤ ∑ p ∈ Nat.primesLE X, F p := by
    simp only [F, sum_filter]
    rw [sum_comm (s := Nat.primesLE X) (t := V)]
    apply sum_le_sum
    intro n hn
    obtain ⟨npos,leX,nsq⟩ := support n (Multiset.mem_toFinset.mp hn)
    obtain ⟨p,hp,dvd⟩ : ∃ p, p.Prime ∧ p*p ∣ n := by
      by_contra! bad
      exact nsq (Nat.squarefree_iff_prime_squarefree.mpr bad)
    have mem : p ∈ Nat.primesLE X := Nat.mem_primesLE.mpr
      ⟨(Nat.le_of_dvd npos ((dvd_mul_right p p).trans dvd)).trans leX,hp⟩
    calc
      W n = (if p*p ∣ n then W n else 0) := by simp [dvd]
      _ ≤ ∑ p ∈ Nat.primesLE X, if p*p ∣ n then W n else 0 :=
        single_le_sum (f := fun q : ℕ => if q*q ∣ n then W n else 0)
          (fun q _ => by split <;> simp [nn]) mem
  have upper : X ≤ (4:ℕ)^X := X.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) X)
  have hH : 0 ≤ (harmonic X:ℝ) := by
    rw [harmonic_sum]; exact sum_nonneg (fun _ _ => by positivity)
  calc
    (A.map (fun n : ℕ => (n:ℝ)⁻¹)).sum = ∑ n ∈ V, W n := by
      rw [sum_multiset_map_count]
      simp only [W,V,nsmul_eq_mul]
    _ ≤ ∑ p ∈ Nat.primesLE X, F p := covered
    _ ≤ ∑ p ∈ Nat.primesLE (4^X), F p :=
      sum_le_sum_of_subset_of_nonneg (Nat.primesLE_mono upper) (fun p _ _ => nonneg p)
    _ ≤ 128*(harmonic X:ℝ)*(1-1/((X:ℝ)+1)) := prime_prefix F _ hH nonneg cost X
    _ ≤ 128*(harmonic X:ℝ) := by
      have h : 0 ≤ 1/((X:ℝ)+1) := by positivity
      exact mul_le_of_le_one_right (by positivity) (by linarith)


open OMA.R_Erdos312_erdos_312_R1_H2_R1
open OMA.R_Erdos312_erdos_312_R1

/-- The logarithmic mass estimate on small denominators leaves a unit of
mass on coins of size at most exp(-K/1024) once K exceeds 256. -/
theorem approximation : OMA.R_Erdos312_erdos_312_R1_H2_R1.H1 := by
  classical
  intro K hK A support stable mass
  let c : ℝ := 1/1024
  have cpos : 0 < c := by norm_num [c]
  have Kpos : 0 ≤ K := by linarith
  by_cases small : K ≤ 256
  · have coin (n : ℕ) (hn : n ∈ A) : (n:ℝ)⁻¹ ≤ 1/2 := by
      simpa only [one_div] using inv_anti₀ (by norm_num : (0:ℝ) < 2)
        (Nat.cast_le.mpr (support n hn).1)
    obtain ⟨S,hS,lo,hi⟩ := greedy A (1/2) (by norm_num) coin 1 zero_le_one (hK.trans mass).le
    refine ⟨S,hS,?_,hi⟩
    linarith [Real.add_one_le_exp (-((1/1024 : ℝ)*K))]
  · let X := Real.exp (c*K)
    let B := A.filter (fun n : ℕ => (n:ℝ) ≤ X)
    let T := A.filter (fun n : ℕ => ¬ (n:ℝ) ≤ X)
    have subB : B ≤ A := Multiset.filter_le _ _
    have subT : T ≤ A := Multiset.filter_le _ _
    have split : B+T = A := Multiset.filter_add_not _ _
    have Xpos : 0 < X := Real.exp_pos _
    have Xone : 1 ≤ X := Real.one_le_exp_iff.mpr (mul_nonneg cpos.le Kpos)
    have truncated := cutoff_mass B ⌊X⌋₊ (fun n hn => by
      have h := support n (Multiset.mem_of_le subB hn)
      exact ⟨by omega, Nat.le_floor (Multiset.mem_filter.mp hn).2, h.2⟩)
      (stable_submultiset subB stable)
    have massB := truncated.trans (mul_le_mul_of_nonneg_left
      (harmonic_floor_le_one_add_log X Xone) (by norm_num : (0:ℝ) ≤ 128))
    have logX : Real.log X = c*K := Real.log_exp _
    have eqmass : (B.map (fun n : ℕ => (n:ℝ)⁻¹)).sum +
        (T.map (fun n : ℕ => (n:ℝ)⁻¹)).sum = (A.map (fun n : ℕ => (n:ℝ)⁻¹)).sum := by
      rw [←mass_add,split]
    have massT : 1 ≤ (T.map (fun n : ℕ => (n:ℝ)⁻¹)).sum := by
      rw [logX] at massB
      dsimp only [c] at massB
      linarith
    have coin (n : ℕ) (hn : n ∈ T) : (n:ℝ)⁻¹ ≤ Real.exp (-(c*K)) := by
      have lower : X < (n:ℝ) := lt_of_not_ge (Multiset.mem_filter.mp hn).2
      exact (inv_anti₀ Xpos lower.le).trans_eq (Real.exp_neg _).symm
    obtain ⟨S,hS,lo,hi⟩ := greedy T (Real.exp (-(c*K))) (Real.exp_pos _) coin 1 zero_le_one massT
    exact ⟨S,hS.trans subT,lo,hi⟩

end Composite312

theorem OMA.solution : OMA.R_Erdos312_erdos_312_R1_H2_R1.H1 :=
  Composite312.approximation
