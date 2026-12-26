import Mathlib

/-!
# A Gauss congruence criterion for the integral recurrence in Lam–Litt

Contributed by @PythonProgrammer77.

For a rational formal series f with constant term 1, let b = X f'/f.
Then f has integral coefficients iff its linear term is integral and
b[pn] - b[n] lies in p^(k+1) ℤ whenever p is prime and p^k divides n > 0.
The forward argument uses the Frobenius lift and the Euler derivative.
The converse compares f to its integral truncation one coefficient at a time.

For fᵢ' = fᵢ ∑ⱼ Aᵢⱼ fⱼ with integer A and fᵢ(0) = 1, this gives
an exact criterion involving only the rows of A and shifted coefficients.
It applies to singular matrices as well. Away from the determinant, each
coordinate of an integral solution satisfies the congruences separately.
-/

/- Euler derivatives and expansion at a prime -/
namespace LogCongruences
open PowerSeries

noncomputable def E (f : PowerSeries ℤ) := X * derivative ℤ f

lemma coeff_E (f : PowerSeries ℤ) (n : ℕ) :
    coeff n (E f) = (n : ℤ) * coeff n f := by
  cases n with
  | zero => simp [E]
  | succ n =>
    unfold E
    rw [← pow_one (X : PowerSeries ℤ), coeff_X_pow_mul,coeff_derivative,Nat.cast_add,Nat.cast_one,mul_comm]

lemma E_mul (f g : PowerSeries ℤ) : E (f*g) = E f*g + f*E g := by
  unfold E;rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]; ring

lemma E_pow (f : PowerSeries ℤ) (n : ℕ) :
    E (f^(n+1)) = (n+1 : PowerSeries ℤ) * f^n * E f := by
  unfold E
  rw [derivative_pow,Nat.succ_sub_one,Nat.cast_succ];ring

lemma E_exp (f : PowerSeries ℤ) {p : ℕ} (hp : p ≠ 0) :
    E (expand p hp f) = p * expand p hp (E f) := by
  ext n
  rw [coeff_E,← map_natCast C,coeff_C_mul]
  by_cases h : p ∣ n
  · obtain ⟨m,rfl⟩ := h
    rw [coeff_expand_mul,coeff_expand_mul,coeff_E,Nat.cast_mul,mul_assoc]
  · rw [coeff_expand_of_not_dvd _ _ _ h,coeff_expand_of_not_dvd _ _ _ h,mul_zero,mul_zero]

lemma lift_frob (f : PowerSeries ℤ) (hf : constantCoeff f = 1)
    {p : ℕ} (hp : p.Prime) :
    ∃ g : PowerSeries ℤ, f^p = (1 + p*g)*expand p hp.ne_zero f := by
  have : Fact p.Prime := ⟨hp⟩
  let ψ := Int.castRingHom (ZMod p)
  let F := expand p hp.ne_zero f
  have e : map ψ (f^p-F) = 0 := by
    rw [map_sub,map_pow,sub_eq_zero]
    unfold F
    rw [map_expand]
    have h := MvPowerSeries.map_frobenius_expand p hp.ne_zero (f := map ψ f)
    have eq := ZMod.frobenius_zmod p
    rw [eq,MvPowerSeries.map_id] at h
    exact h.symm
  have div (n : ℕ) : (p : ℤ) ∣ coeff n (f^p-F) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have eq := congrArg (coeff n) e
    rw [coeff_map,map_zero] at eq
    exact eq
  choose w hw using div
  let W := mk w
  have hW : f^p-F = p*W := by
    ext n
    rw [← map_natCast C,coeff_C_mul,hw];simp [W]
  have hF : IsUnit F := isUnit_iff_constantCoeff.mpr (by simp [F,hf])
  obtain ⟨H,hH⟩ := hF.exists_left_inv
  refine ⟨W*H,?_⟩
  linear_combination hW - p*W*hH
end LogCongruences

/- Prime-power divisibility for the logarithmic derivative -/
namespace LogCongruences
open PowerSeries
variable {p : ℕ}

lemma replace_factor (hp : p.Prime) (k j : ℕ) (x : ℤ)
    (h : (p : ℤ)^k ∣ (j+1 : ℤ) * x) :
    (p : ℤ)^k ∣ (p : ℤ)^j * x := by
  have e : p^k ∣ (j+1) * x.natAbs := by
    rw [← Int.natAbs_dvd_natAbs] at h
    simpa only [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_natCast,← Nat.cast_succ] using h
  have hg := Nat.gcd_dvd_left (p^k) (j+1)
  obtain ⟨m,_,hm⟩ := (Nat.dvd_prime_pow hp).mp hg
  have hmj : m ≤ j := by
    rw [← Nat.pow_le_pow_iff_right hp.one_lt,← hm]
    calc
      _ ≤ j+1 := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)
      _ ≤ 2^j := Nat.lt_two_pow_self
      _ ≤ p^j := Nat.pow_le_pow_left hp.two_le _
  have eg := Nat.dvd_gcd_mul_iff_dvd_mul.mpr e
  rw [hm] at eg
  rw [← Int.natAbs_dvd_natAbs]
  simp only [Int.natAbs_pow,Int.natAbs_mul,Int.natAbs_natCast]
  exact dvd_trans eg (mul_dvd_mul_right (pow_dvd_pow p hmj) _)

lemma div_step (hp : p.Prime) (g b : PowerSeries ℤ)
    (h : E g = (1+p*g)*b) (k n : ℕ) (hn : p^k ∣ n) :
    (p : ℤ)^k ∣ coeff n b := by
  have hbase (j : ℕ) : (p : ℤ)^k ∣ (p : ℤ)^j * coeff n (g^j*E g) := by
    apply replace_factor hp
    have hcoef := congrArg (coeff n) (E_pow g j)
    rw [coeff_E,mul_assoc,← Nat.cast_succ,← map_natCast C,coeff_C_mul,Nat.cast_succ] at hcoef
    rw [← hcoef]
    apply dvd_mul_of_dvd_left
    exact_mod_cast hn
  have aux (l j : ℕ) (hjk : k ≤ l+j) :
      (p : ℤ)^k ∣ (p : ℤ)^j * coeff n (g^j*b) := by
    induction l generalizing j with
    | zero => exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
    | succ l ih =>
      have e := hbase j
      have hid : g^j*E g = g^j*b + (p : PowerSeries ℤ)*(g^(j+1)*b) := by
        rw [h];ring
      rw [hid,map_add,← map_natCast C,coeff_C_mul,mul_add,← mul_assoc,← pow_succ] at e
      exact (dvd_add_left (ih (j+1) (by omega))).mp e
  simpa using aux k 0 (by omega)

lemma difference (f b : PowerSeries ℤ) (hf : constantCoeff f = 1)
    (h : E f = f*b) (hp : p.Prime) :
    ∃ g : PowerSeries ℤ, E g = (1+p*g)*(b-expand p hp.ne_zero b) := by
  obtain ⟨g,he⟩ := lift_frob f hf hp
  let F := expand p hp.ne_zero f
  have hF : IsUnit F := isUnit_iff_constantCoeff.mpr (by simp [F,hf])
  have ed : E (f^p) = (p : PowerSeries ℤ)* f^p*b := by
    cases p with
    | zero => simp [E]
    | succ n =>
      rw [E_pow,h,Nat.cast_succ,pow_succ]; ring
  have h1 : E (1+p*g) = p * E g := by
    unfold E
    rw [map_add, Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    simp;ring
  have hf' : E F = p*(F*expand p hp.ne_zero b) := by rw [E_exp,h,map_mul]
  change f^p = _ * F at he
  rw [he,E_mul,h1,hf'] at ed
  refine ⟨g,?_⟩
  apply mul_left_cancel₀ (show (p : PowerSeries ℤ) ≠ 0 by
    intro hzero
    have hn := congrArg constantCoeff hzero
    rw [map_natCast,map_zero] at hn
    exact hp.ne_zero (by exact_mod_cast hn))
  apply hF.mul_right_cancel
  linear_combination ed

theorem log_congruence (f b : PowerSeries ℤ) (hf : constantCoeff f = 1)
    (h : E f = f*b) (hp : p.Prime) (k n : ℕ) (hn : p^k ∣ n) :
    (p : ℤ)^(k+1) ∣ coeff (p*n) b - coeff n b := by
  obtain ⟨g,hg⟩ := difference f b hf h hp
  have e := div_step hp g _ hg (k+1) (p*n) (by rw [pow_succ']; exact mul_dvd_mul_left _ hn)
  rwa [map_sub,coeff_expand_mul] at e
end LogCongruences

/- Gauss congruences for the integral matrix recurrence -/
namespace LogCongruences
open PowerSeries
variable {ι : Type} [Fintype ι] (A : Matrix ι ι ℤ) (a : ι → ℕ → ℤ)
  (h0 : ∀ i, a i 0 = 1)
  (he : ∀ i (n : ℕ), ((n : ℤ) + 1) * a i (n + 1) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, a i p.1 * ∑ j, A i j * a j p.2)
include h0 he

theorem row_congruence {p : ℕ} (hp : p.Prime) (k n : ℕ) (hn : p^k ∣ n) (hn0 : 0 < n)
    (i : ι) :
    (p : ℤ)^(k+1) ∣ ∑ j, A i j * (a j (p*n-1) - a j (n-1)) := by
  let f : PowerSeries ℤ := mk (a i)
  let r : PowerSeries ℤ := mk (fun m => ∑ j, A i j * a j m)
  have df : derivative ℤ f = f*r := by
    ext m
    rw [coeff_derivative,coeff_mul,mul_comm]
    simp only [f,r,coeff_mk]
    exact he i m
  have de : E f = f*(X*r) := by unfold E;rw [df,mul_left_comm]
  have h := log_congruence f _ (by simp [f,h0]) de hp k n hn
  have e (m : ℕ) (hm : 0 < m) : coeff m (X*r) = ∑ j, A i j * a j (m-1) := by
    obtain _|m := m
    · omega
    rw [← pow_one (X : PowerSeries ℤ),coeff_X_pow_mul,Nat.succ_sub_one]
    exact coeff_mk _ _
  rw [e _ (Nat.mul_pos hp.pos hn0),e _ hn0,← Finset.sum_sub_distrib] at h
  simp only [mul_sub]; exact h

variable [DecidableEq ι]

theorem det_congruence {p : ℕ} (hp : p.Prime) (k n : ℕ) (hn : p^k ∣ n) (hn0 : 0 < n)
    (i : ι) : (p : ℤ)^(k+1) ∣ A.det * (a i (p*n-1) - a i (n-1)) := by
  let v := fun j => a j (p*n-1) - a j (n-1)
  have h : (p : ℤ)^(k+1) ∣ (A.adjugate.mulVec (A.mulVec v)) i := by
    apply Finset.dvd_sum
    exact fun j _ => dvd_mul_of_dvd_right (row_congruence A a h0 he hp k n hn hn0 j) _
  rw [Matrix.mulVec_mulVec,Matrix.adjugate_mul,Matrix.smul_mulVec,Matrix.one_mulVec,
    Pi.smul_apply,smul_eq_mul] at h
  exact h

theorem coordinate_congruence {p : ℕ} (hp : p.Prime) (hu : IsCoprime (p : ℤ) A.det)
    (k n : ℕ) (hn : p^k ∣ n) (hn0 : 0 < n) (i : ι) :
    (p : ℤ)^(k+1) ∣ a i (p*n-1) - a i (n-1) :=
  hu.pow_left.dvd_of_dvd_mul_left (det_congruence A a h0 he hp k n hn hn0 i)

end LogCongruences

/- Recovering an integer coefficient from prime power divisibility -/
namespace LogCongruences
open PowerSeries

lemma all_prime_powers {n : ℕ} (hn : 1 < n) (x : ℚ)
    (h : ∀ p k : ℕ, p.Prime → p^(k+1) ∣ n →
      ∃ z : ℤ, (n : ℚ) * x = (p : ℚ)^(k+1) * z) :
    ∃ z : ℤ, x = z := by
  obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd hn.ne'
  obtain ⟨t,ht⟩ := h p 0 hp (by simpa using hpn)
  let u : ℤ := (p : ℤ)^(0+1) * t
  have hu : (n : ℚ) * x = (u : ℚ) := by unfold u;push_cast;simpa using ht
  have hd : (n : ℤ) ∣ u := by
    rw [Int.natCast_dvd,Nat.dvd_iff_prime_pow_dvd_dvd]
    intro q k hq hqn
    cases k with
    | zero => simp
    | succ k =>
      obtain ⟨w,hw⟩ := h q k hq hqn
      rw [← Int.natCast_dvd]
      exact ⟨w, by exact_mod_cast hu.symm.trans hw⟩
  obtain ⟨z,hz⟩ := hd
  refine ⟨z,mul_left_cancel₀ (by positivity : (n : ℚ) ≠ 0) ?_⟩
  rw [hu,hz,Int.cast_mul,Int.cast_natCast]

lemma coeff_lead (u v : PowerSeries ℚ) (n : ℕ) (h : ∀ i < n, coeff i u = 0) :
    coeff n (u*v) = coeff n u * constantCoeff v := by
  rw [coeff_mul,Finset.sum_eq_single_of_mem (n,0) (by simp)]
  · simp
  intro p hp hn
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have hl : p.1 < n := by
    by_contra! hge
    exact hn (Prod.ext (by simp;omega) (by simp;omega))
  rw [h _ hl,zero_mul]

lemma compare_log (f b F B : PowerSeries ℚ) (N : ℕ)
    (hf : X * derivative ℚ f = f*b) (hF : X * derivative ℚ F = F*B)
    (hf0 : constantCoeff f = 1) (hb0 : constantCoeff B = 0)
    (hl : ∀ i < N, coeff i f = coeff i F) :
    ∀ i ≤ N, coeff i b - coeff i B = (i : ℚ) * (coeff i f - coeff i F) := by
  have ec (s : PowerSeries ℚ) (n : ℕ) :
      coeff n (X * derivative ℚ s) = n * coeff n s := by
    cases n with
    | zero => simp
    | succ n =>
      rw [← pow_one (X : PowerSeries ℚ),coeff_X_pow_mul,coeff_derivative,Nat.cast_succ,mul_comm]
  have e : (b-B)*f+(f-F)*B = X*derivative ℚ f-X*derivative ℚ F := by rw [hf,hF];ring
  intro i
  induction i using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have h1 (k : ℕ) (hk : k < n) : coeff k (b-B) = 0 := by
      rw [map_sub,ih k hk (by omega),hl k (by omega),sub_self,mul_zero]
    have h2 (k : ℕ) (hk : k < n) : coeff k (f-F) = 0 := by
      rw [map_sub,hl k (by omega),sub_self]
    have he := congrArg (coeff n) e
    rw [map_add,coeff_lead _ _ _ h1,coeff_lead _ _ _ h2,hf0,hb0,mul_one,mul_zero,
      add_zero,map_sub,map_sub,ec,ec,← mul_sub] at he
    exact he

lemma map_E (f : PowerSeries ℤ) :
    let ψ := Int.castRingHom ℚ
    map ψ (E f) = X * derivative ℚ (map ψ f) := by
  intro ψ
  rw [E,map_mul,map_X]
  congr 1
  ext k
  rw [coeff_map,coeff_derivative,coeff_derivative,coeff_map,map_mul,map_add,map_one,map_natCast]

end LogCongruences

/- A Gauss congruence criterion for integrality -/
namespace LogCongruences
open PowerSeries

lemma int_log (F : PowerSeries ℤ) (h0 : constantCoeff F = 1) :
    ∃ B : PowerSeries ℤ, E F = F * B ∧ constantCoeff B = 0 := by
  obtain ⟨v,hv⟩ := (isUnit_iff_constantCoeff.mpr (by rw [h0];simp : IsUnit (constantCoeff F))).exists_right_inv
  exact ⟨v*E F,by rw [← mul_assoc,hv,one_mul],by simp [E]⟩

lemma compare_lift {f b : PowerSeries ℚ} (h0 : constantCoeff f = 1)
    (hf : X * derivative ℚ f = f*b) (n : ℕ) (hn : 0 < n)
    (hi : ∀ i < n, ∃ z : ℤ, coeff i f = z) :
    ∃ F B : PowerSeries ℤ, constantCoeff F = 1 ∧ E F = F*B ∧
      (∀ i < n, coeff i b = ((coeff i B : ℤ) : ℚ)) ∧
      coeff n b - ((coeff n B : ℤ) : ℚ) = n * coeff n f := by
  let F : PowerSeries ℤ := mk fun j => if h : j < n then (hi j h).choose else 0
  have he (i : ℕ) (h : i < n) : coeff i f = ((coeff i F : ℤ) : ℚ) := by
    dsimp only [F];rw [coeff_mk,dif_pos h];exact (hi i h).choose_spec
  have hc : constantCoeff F = 1 := by
    have h := he 0 hn
    rw [coeff_zero_eq_constantCoeff,coeff_zero_eq_constantCoeff,h0] at h
    exact_mod_cast h.symm
  obtain ⟨B,hB,hb⟩ := int_log F hc
  let ψ := Int.castRingHom ℚ
  have h' : X * derivative ℚ (map ψ F) = map ψ F * map ψ B := by
    rw [← map_E,hB,map_mul]
  have hb' : constantCoeff (map ψ B) = 0 := by
    rw [← coeff_zero_eq_constantCoeff,coeff_map,coeff_zero_eq_constantCoeff,hb,map_zero]
  have hc' := compare_log _ _ _ _ n hf h' h0 hb' (fun i h => by rw [coeff_map];exact he i h)
  refine ⟨F,B,hc,hB,?_,?_⟩
  · intro i hi
    have e := hc' i hi.le
    rw [coeff_map,coeff_map,he i hi] at e
    simpa only [ψ,Int.coe_castRingHom,sub_self,mul_zero,sub_eq_zero] using e
  · have e := hc' n le_rfl
    rw [coeff_map,coeff_map,show coeff n F = 0 by simp [F],map_zero,sub_zero] at e
    exact e

theorem gauss_criterion (f b : PowerSeries ℚ)
    (h0 : constantCoeff f = 1) (hf : X * derivative ℚ f = f*b) :
    (∀ i, ∃ z : ℤ, coeff i f = z) ↔
    (∃ z : ℤ, coeff 1 f = z) ∧
    ∀ p : ℕ, p.Prime → ∀ k n : ℕ, p^k ∣ n → 0 < n →
      ∃ z : ℤ, coeff (p*n) b - coeff n b = (p : ℚ)^(k+1) * z := by
  constructor
  · intro hi
    refine ⟨hi 1,?_⟩
    intro p hp k n hn hn'
    obtain ⟨F,B,hc,hB,he,_⟩ := compare_lift h0 hf (p*n+n+1) (by omega) (fun i _ => hi i)
    obtain ⟨z,hz⟩ := log_congruence F B hc hB hp k n hn
    refine ⟨z,?_⟩
    rw [he _ (by omega),he _ (by omega)]
    exact_mod_cast hz
  · rintro ⟨h1,h⟩ n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n ≤ 1
      · interval_cases n
        · exact ⟨1,by simp [h0]⟩
        · exact h1
      obtain ⟨F,B,hc,hB,he,hend⟩ := compare_lift h0 hf n (by omega) ih
      apply all_prime_powers (by omega : 1 < n)
      intro p k hp hd
      rw [pow_succ'] at hd
      obtain ⟨m,hm⟩ := dvd_trans (dvd_mul_right p (p^k)) hd
      have hm0 : 0 < m := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hm;omega)
      have hl : m < n := by
        rw [hm];simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hm0
      have hh : p^k ∣ m := by
        rw [hm] at hd
        exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hd
      obtain ⟨z,hz⟩ := h p hp k m hh hm0
      obtain ⟨w,hw⟩ := log_congruence F B hc hB hp k m hh
      have hw' : ((coeff (p*m) B : ℤ) : ℚ) - (coeff m B : ℤ) = (p : ℚ)^(k+1)*w := by exact_mod_cast hw
      rw [he m hl] at hz
      refine ⟨z-w,?_⟩
      rw [← hend,hm,Int.cast_sub]
      linear_combination hz - hw'
end LogCongruences

/- An exact criterion for every integer matrix -/
namespace LogCongruences
open PowerSeries

theorem matrix_criterion {ι : Type} [Fintype ι] (A : ι → ι → ℤ) (a : ι → ℕ → ℚ)
    (h0 : ∀ i, a i 0 = 1)
    (he : ∀ i (n : ℕ), ((n : ℚ) + 1) * a i (n + 1) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, a i p.1 * ∑ j, (A i j : ℚ) * a j p.2) :
    (∀ i n, ∃ z : ℤ, a i n = z) ↔
    ∀ i (p : ℕ), p.Prime → ∀ k n : ℕ, p^k ∣ n → 0 < n →
      ∃ z : ℤ, ∑ j, (A i j : ℚ) * (a j (p*n-1) - a j (n-1)) = (p : ℚ)^(k+1)*z := by
  apply forall_congr'
  intro i
  let f : PowerSeries ℚ := mk (a i)
  let r : PowerSeries ℚ := mk (fun m => ∑ j, (A i j : ℚ) * a j m)
  have df : derivative ℚ f = f*r := by
    ext m
    rw [coeff_derivative,coeff_mul,mul_comm]
    simp only [f,r,coeff_mk]
    exact he i m
  have de : X * derivative ℚ f = f*(X*r) := by rw [df,mul_left_comm]
  have e (m : ℕ) (hm : 0 < m) : coeff m (X*r) = ∑ j, (A i j : ℚ) * a j (m-1) := by
    obtain _|m := m
    · omega
    rw [← pow_one (X : PowerSeries ℚ),coeff_X_pow_mul,Nat.succ_sub_one]
    exact coeff_mk _ _
  have h1 : ∃ z : ℤ, coeff 1 f = z := by
    refine ⟨∑ j, A i j,?_⟩
    simpa [f,h0] using he i 0
  have h := gauss_criterion f _ (by simp [f,h0]) de
  rw [and_iff_right h1] at h
  simp only [f,coeff_mk] at h
  rw [h]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  apply forall_congr'
  intro k
  apply forall_congr'
  intro n
  apply forall_congr'
  intro hk
  apply forall_congr'
  intro hn
  rw [e _ (Nat.mul_pos hp.pos hn),e _ hn,← Finset.sum_sub_distrib]
  simp only [mul_sub]
end LogCongruences
