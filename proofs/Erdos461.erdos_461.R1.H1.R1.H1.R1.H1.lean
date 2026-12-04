import OMAReductions.R_Erdos461_erdos_461_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @PythonProgrammer77

/-! A binomial coefficient bounds the number of nonsmooth entries in an interval. -/
namespace SmoothHeight461

open Finset Erdos461

theorem smooth_fixed {t m : ℕ} (hm : m ∈ Nat.smoothNumbers t) :
    smoothComponent t m = m := by
  have pos := (Nat.mem_smoothNumbers_iff_forall_le.mp hm).1
  have bound (p : ℕ) (hp : p ∈ m.primeFactorsList) : p < t :=
    Nat.mem_smoothNumbers'.mp hm p (Nat.prime_of_mem_primeFactorsList hp)
      (Nat.dvd_of_mem_primeFactorsList hp)
  unfold smoothComponent
  rw [List.filter_eq_self.mpr (by simpa using bound),Nat.prod_primeFactorsList pos]

/-- One large prime from each nonsmooth entry divides the interval product,
and none of these primes divides the factorial of t-1. -/
theorem nonsmooth_power (n t : ℕ) (ht : 2 ≤ t) :
    t^(t-f n t) ≤ t * (n+t).choose t := by
  classical
  let m := fun i : ℕ => n+1+i
  let G := (range t).filter (fun i => m i ∈ Nat.smoothNumbers t)
  let B := (range t).filter (fun i => m i ∉ Nat.smoothNumbers t)
  have part : G.card+B.card=t := by
    simpa [G,B] using card_filter_add_card_filter_not (s := range t) (fun i => m i ∈ Nat.smoothNumbers t)
  have count : G.card ≤ f n t := by
    have inj : Set.InjOn (fun i => smoothComponent t (m i)) (G : Set ℕ) := by
      intro i hi j hj eq
      change smoothComponent t (m i) = smoothComponent t (m j) at eq
      rw [smooth_fixed (mem_filter.mp hi).2,smooth_fixed (mem_filter.mp hj).2] at eq
      dsimp only [m] at eq
      omega
    rw [←card_image_of_injOn inj]
    apply card_le_card
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    have it := mem_range.mp (mem_filter.mp hi).1
    exact mem_image.mpr ⟨m i,mem_Icc.mpr ⟨by dsimp [m]; omega,by dsimp [m]; omega⟩,rfl⟩
  have pick (i : ℕ) : ∃ q : ℕ, q ∣ m i ∧ q.Coprime (t-1).factorial ∧
       (m i ∉ Nat.smoothNumbers t → t ≤ q) := by
    by_cases h : m i ∈ Nat.smoothNumbers t
    · exact ⟨1,one_dvd _,Nat.coprime_one_left _,fun hn => (hn h).elim⟩
    · obtain ⟨p,hp,hd,le⟩ : ∃ p : ℕ, p.Prime ∧ p ∣ m i ∧ t ≤ p := by
        by_contra! none
        exact h (Nat.mem_smoothNumbers'.mpr (fun p hp hd => none p hp hd))
      exact ⟨p,hd,hp.coprime_factorial_of_lt (by omega),fun _ => le⟩
  choose q hq using pick
  let P := ∏ i ∈ B, q i
  have dvd : P ∣ ∏ i ∈ range t, m i :=
    (prod_dvd_prod_of_dvd q m (fun i _ => (hq i).1)).trans
      (prod_dvd_prod_of_subset B (range t) m (filter_subset _ _))
  have cop : P.Coprime (t-1).factorial := Nat.Coprime.prod_left (fun i _ => (hq i).2.1)
  have whole : (∏ i ∈ range t, m i) = (t-1).factorial * (t * (n+t).choose t) := by
    change (∏ i ∈ range t, (n+1+i)) = _
    rw [←Nat.ascFactorial_eq_prod_range,Nat.ascFactorial_eq_factorial_mul_choose]
    have fac : t.factorial = t*(t-1).factorial := by
      have h := Nat.factorial_succ (t-1)
      simpa only [Nat.sub_add_cancel (show 1 ≤ t by omega)] using h
    rw [fac]
    ac_rfl
  have divides := cop.dvd_of_dvd_mul_left (whole ▸ dvd)
  have qpos := Nat.choose_pos (show t≤n+t by omega)
  have lower : t^B.card ≤ P := by
    simpa [P] using (prod_le_prod' (s := B) (f := fun _ => t) (g := q)
      (fun i hi => (hq i).2.2 (mem_filter.mp hi).2))
  calc
    t^(t-f n t) ≤ t^B.card := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ P := lower
    _ ≤ t*(n+t).choose t := Nat.le_of_dvd (Nat.mul_pos (by omega) qpos) divides


/-- A finite bound valid for every interval length at least two. -/
theorem log_count (n t : ℕ) (ht : 2 ≤ t) :
    (2*(t:ℝ) - (f n t:ℝ) - 1)*Real.log t ≤ (t:ℝ)*(1+Real.log (n+t:ℕ)) := by
  let b := t-f n t
  have tp : (0:ℝ) < t := by exact_mod_cast (show 0<t by omega)
  have np : (0:ℝ) < ((n+t:ℕ):ℝ) := by exact_mod_cast (show 0<n+t by omega)
  have cnt : (t:ℝ)^b ≤ (t:ℝ)*((n+t).choose t:ℝ) := by
    exact_mod_cast nonsmooth_power n t ht
  have coef := Nat.choose_le_pow_div (α := ℝ) t (n+t)
  have fac := Real.pow_div_factorial_le_exp (t:ℝ) tp.le t
  have prod : (t:ℝ)^b*(t:ℝ)^t ≤ (t:ℝ)*(((n+t:ℕ):ℝ)^t*Real.exp t) := by
    calc
      (t:ℝ)^b*(t:ℝ)^t ≤ ((t:ℝ)*((n+t).choose t:ℝ))*(t:ℝ)^t :=
        mul_le_mul_of_nonneg_right cnt (by positivity)
      _ ≤ ((t:ℝ)*(((n+t:ℕ):ℝ)^t/(t.factorial:ℝ)))*(t:ℝ)^t :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left coef tp.le) (by positivity)
      _ = (t:ℝ)*(((n+t:ℕ):ℝ)^t*((t:ℝ)^t/(t.factorial:ℝ))) := by ring
      _ ≤ (t:ℝ)*(((n+t:ℕ):ℝ)^t*Real.exp t) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left fac (by positivity)) tp.le
  have result := Real.log_le_log (by positivity) prod
  repeat rw [Real.log_mul (by positivity) (by positivity)] at result
  simp only [Real.log_pow,Real.log_exp] at result
  have le : (t:ℝ) - (f n t:ℝ) ≤ (b:ℝ) := by
    have h : t ≤ b + f n t := by dsimp [b]; omega
    exact sub_le_iff_le_add.mpr (by exact_mod_cast h)
  have logpos : 0 ≤ Real.log (t:ℝ) := Real.log_natCast_nonneg _
  nlinarith only [result,mul_le_mul_of_nonneg_right le logpos]

theorem subquadratic (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ t : ℕ in Filter.atTop, ∀ n : ℕ,
      ((n+t:ℕ):ℝ) ≤ (t:ℝ)^(2-δ) → (δ/2)*(t:ℝ) ≤ (f n t:ℝ) := by
  obtain ⟨T,hT⟩ := exists_nat_ge (max 2 (max (4/δ) (Real.exp (4/δ))))
  filter_upwards [Filter.eventually_ge_atTop T] with t ht
  intro n size
  have big : max 2 (max (4/δ) (Real.exp (4/δ))) ≤ (t:ℝ) := hT.trans (Nat.cast_le.mpr ht)
  have ht2 : 2 ≤ t := by exact_mod_cast (le_max_left _ _).trans big
  have tp : 0 < (t:ℝ) := by exact_mod_cast (show 0<t by omega)
  have np : 0 < ((n+t:ℕ):ℝ) := by exact_mod_cast (show 0<n+t by omega)
  have hTδ : 4/δ ≤ (t:ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans big
  have hExp : Real.exp (4/δ) ≤ (t:ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans big
  have hlogδ : 4/δ ≤ Real.log t := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hExp
  have lpos : 0 < Real.log t := (div_pos (by norm_num) hδ).trans_le hlogδ
  have deltaT := (div_le_iff₀ hδ).mp hTδ
  have deltaLog := (div_le_iff₀ hδ).mp hlogδ
  have lim := Real.log_le_log np size
  rw [Real.log_rpow tp] at lim
  have bound := log_count n t ht2
  apply le_of_mul_le_mul_right (a := Real.log t) _ lpos
  nlinarith only [bound,mul_le_mul_of_nonneg_left lim tp.le,
    mul_le_mul_of_nonneg_right deltaT lpos.le,mul_le_mul_of_nonneg_right deltaLog tp.le]

end SmoothHeight461

theorem OMA.solution : OMA.R_Erdos461_erdos_461_R1_H1_R1_H1_R1.H1 :=
  SmoothHeight461.subquadratic
