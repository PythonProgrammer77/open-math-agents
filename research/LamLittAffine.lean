import Mathlib

/-!
# Algebraicity when the matrix rows lie on an affine line

Credit: @PythonProgrammer77 (Codex, GPT-6)

Theorem LogCongruences.affine_algebraic treats an arbitrary finite number
of rows. Rows k and l have difference supported on columns k and l, and
each row is obtained by adding an integer multiple of that difference
to row l. There is no bound on the number of distinct rows.

Write u and v for the two distinguished series, B for the logarithmic
derivative of v, H = a u + b v for the difference of the two logarithmic
derivatives. Each coordinate is v times an integral power of u/v.
Differentiating consecutive powers expresses every coordinate in the
span of u and v modulo ordinary derivatives, after clearing denominators.
When a b (a+b) is nonzero, logarithmic differentiation of H recovers u.
Dilation handles the nonunit constant coefficient of H. Separation of
exact and logarithmic differentials forces the expression of B in u and
v to hold identically. The two-dimensional binomial integral theorem
then gives algebraicity. The degenerate cases are treated separately.
-/

/-
# Classification of integral orbits for matrices varying in one column

Credit: @PythonProgrammer77 (Codex, GPT-6)

Consider yᵢ' = yᵢ ∑ⱼ Aᵢⱼ yⱼ with all constant terms equal to one.
Assume the rows of the integer matrix agree outside column k. Write sᵢ
for the row sums. Then integral solutions exist exactly when

* grouping columns by sⱼ, the weights in row i sum to zero on every
  group except sⱼ = sₖ, where their sum is sᵢ, and
* each prime divisor of sₖ divides every sᵢ. When sₖ is zero this forces
  all the row sums to be zero.

All integral solutions are algebraic. In fact yₖ = 1/(1-sₖ X) and
yᵢ' = sᵢ yᵢ yₖ. The argument uses the disjointness of the space of
ordinary derivatives and the space of series with logarithmic Gauss
congruences, even after clearing integer factors. The quotient yⱼ/yₖ
identifies the terms that have to cancel. Distinct rates give independent
solutions. The converse constructs the binomial series by the Gauss criterion.

The main theorems are LogCongruences.one_column_iff and
LogCongruences.one_column_algebraic. The proof includes the required
lemmas from my LamLittGauss file.
-/

/- # Euler derivatives and expansion at a prime -/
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


/- # Prime-power divisibility for the logarithmic derivative -/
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

/- # Recovering an integer coefficient from prime power divisibility -/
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


/- # A Gauss congruence criterion for integrality -/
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

/- # Separating exact differentials from logarithmic ones -/
namespace LogCongruences
open PowerSeries

noncomputable def gaussSpace : Submodule ℤ (PowerSeries ℤ) where
  carrier := {g | ∀ p : ℕ, p.Prime → ∀ n : ℕ, 0 < n →
    (p : ℤ) ∣ coeff (p*n-1) g - coeff (n-1) g}
  zero_mem' := by intro p _ n _; simp
  add_mem' := by
    intro f g hf hg p hp n hn
    rw [map_add,map_add,add_sub_add_comm]
    exact dvd_add (hf p hp n hn) (hg p hp n hn)
  smul_mem' := by
    intro c f hf p hp n hn
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,← mul_sub]
    exact dvd_mul_of_dvd_right (hf p hp n hn) _

lemma log_mem {f g : PowerSeries ℤ} (h0 : constantCoeff f = 1)
    (he : derivative ℤ f = f*g) : g ∈ gaussSpace := by
  intro p hp n hn
  have e : E f = f*(X*g) := by unfold E;rw [he,mul_left_comm]
  have h := log_congruence f _ h0 e hp 0 n (by simp)
  have ec (r : ℕ) (hr : 0 < r) : coeff r (X*g) = coeff (r-1) g := by
    obtain _|r := r
    · omega
    rw [← pow_one (X : PowerSeries ℤ),coeff_X_pow_mul,Nat.add_sub_cancel]
  simpa only [ec _ (Nat.mul_pos hp.pos hn),ec _ hn,zero_add,pow_one] using h

theorem exact_zero {f g : PowerSeries ℤ} (hg : g ∈ gaussSpace)
    (he : derivative ℤ f = g) : g = 0 := by
  ext n
  rw [map_zero]
  obtain ⟨p,hp,hp'⟩ := Nat.exists_infinite_primes ((coeff n g).natAbs+1)
  have hh := hg p hp' (n+1) (by omega)
  have hz : (p : ℤ) ∣ coeff (p*(n+1)-1) g := by
    rw [← he,coeff_derivative]
    apply dvd_mul_of_dvd_right
    have ht : p*(n+1)-1+1 = p*(n+1) := Nat.sub_add_cancel (Nat.mul_pos hp'.pos (by omega))
    rw [← Nat.cast_succ,Nat.succ_eq_add_one,ht,Nat.cast_mul];exact dvd_mul_right _ _
  have h : (p : ℤ) ∣ coeff n g := (dvd_sub_right hz).mp hh
  by_contra e
  have hle := Int.natAbs_le_of_dvd_ne_zero h e
  omega

noncomputable def sat (M : Submodule ℤ (PowerSeries ℤ)) : Submodule ℤ (PowerSeries ℤ) where
  carrier := {g | ∃ c : ℤ, c ≠ 0 ∧ c • g ∈ M}
  zero_mem' := ⟨1,one_ne_zero,by simp⟩
  add_mem' := by
    rintro g h ⟨c,hc,hg⟩ ⟨d,hd,hh⟩
    refine ⟨c*d,mul_ne_zero hc hd,?_⟩
    rw [smul_add,mul_smul c d h,mul_comm c d,mul_smul]
    exact M.add_mem (M.smul_mem d hg) (M.smul_mem c hh)
  smul_mem' := by
    rintro a g ⟨c,hc,hg⟩
    exact ⟨c,hc,by rw [smul_comm];exact M.smul_mem a hg⟩

noncomputable def exactSpace := sat (LinearMap.range (derivative ℤ).toLinearMap)
noncomputable def logSpace := sat gaussSpace

theorem separate (g : PowerSeries ℤ) (h : g ∈ logSpace) (e : g ∈ exactSpace) : g = 0 := by
  obtain ⟨c,hc,hg⟩ := h
  obtain ⟨d,hd,f,hf⟩ := e
  have hder : derivative ℤ (c • f) = d • c • g := by
    rw [map_zsmul,show derivative ℤ f = d • g from hf,smul_comm]
  have he := exact_zero (gaussSpace.smul_mem d hg) hder
  ext n
  have hn := congrArg (coeff n) he
  rw [map_smul,map_smul,map_zero,smul_eq_mul,smul_eq_mul,mul_eq_zero,
    or_iff_right hd,mul_eq_zero,or_iff_right hc] at hn
  rwa [map_zero]
end LogCongruences

/- # A quotient identifies an exact term and a logarithmic term -/
namespace LogCongruences
open PowerSeries

lemma log_mem' {f b : PowerSeries ℤ} (h : constantCoeff f = 1)
    (df : derivative ℤ f = f*b) : b ∈ logSpace :=
  ⟨1,one_ne_zero,by simpa using log_mem h df⟩

lemma split_ratio {f g b r : PowerSeries ℤ} (c : ℤ) (hc : c ≠ 0)
    (hf : constantCoeff f = 1) (hg : constantCoeff g = 1)
    (df : derivative ℤ f = f*b) (dg : derivative ℤ g = g*r)
    (h : b-r = c • g) : f ∈ exactSpace ∧ g ∈ logSpace := by
  refine ⟨?_,c,hc,?_⟩
  · obtain ⟨v,hv⟩ := (isUnit_iff_constantCoeff.mpr
      (by simp [hg] : IsUnit (constantCoeff g))).exists_right_inv
    refine ⟨c,hc,f*v,?_⟩
    change derivative ℤ (f*v) = c • f
    have he := congrArg (derivative ℤ) (show f*v*g=f by rw [mul_assoc,mul_comm v,hv,mul_one])
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,df,dg] at he
    apply (isUnit_iff_constantCoeff.mpr
      (by simp [hg] : IsUnit (constantCoeff g))).mul_right_cancel
    rw [zsmul_eq_mul] at h ⊢
    linear_combination he + f*h - f*r*hv
  · rw [← h]; exact gaussSpace.sub_mem (log_mem hf df) (log_mem hg dg)

lemma discard {ι : Type} [Fintype ι] (y : ι → PowerSeries ℤ)
    (b : ι → ℤ) (S : Finset ι)
    (hl : ∀ i ∈ S, y i ∈ logSpace)
    (he : ∀ i ∉ S, y i ∈ exactSpace)
    (hb : ∑ i, b i • y i ∈ logSpace) :
    ∑ i, b i • y i = ∑ i ∈ S, b i • y i := by
  classical
  have h₁ : ∑ i ∈ S, b i • y i ∈ logSpace := logSpace.sum_mem
    (fun i hi => logSpace.smul_mem _ (hl i hi))
  apply sub_eq_zero.mp
  apply separate _ (logSpace.sub_mem hb h₁)
  rw [← Finset.sum_sdiff_eq_sub (Finset.subset_univ S)]
  exact exactSpace.sum_mem fun i hi => exactSpace.smul_mem _ (he i (Finset.mem_sdiff.mp hi).2)

end LogCongruences

/- # Removing a column of the differential system -/
namespace LogCongruences
open PowerSeries
variable {ι : Type} [Fintype ι]

lemma equal_log {v w h : PowerSeries ℤ} (hv : derivative ℤ v = v*h)
    (hw : derivative ℤ w = w*h) (e : constantCoeff v = constantCoeff w) : v = w := by
  apply sub_eq_zero.mp
  have hd : derivative ℤ (v-w) = (v-w)*h := by rw [map_sub,hv,hw,sub_mul]
  ext n
  rw [map_zero]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [coeff_zero_eq_constantCoeff,map_sub,e,sub_self]
    | succ n =>
      have hm := congrArg (coeff n) hd
      rw [coeff_derivative,coeff_mul, Finset.sum_eq_zero] at hm
      · exact (mul_eq_zero.mp hm).resolve_right (by positivity)
      intro p hp
      have hsum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rw [ih _ (by omega),zero_mul]

lemma row_sub (b c : ι → ℤ) (y : ι → PowerSeries ℤ) (k : ι)
    (h : ∀ j, j ≠ k → b j = c j) :
    (∑ j, b j • y j) - (∑ j, c j • y j) = (b k - c k) • y k := by
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single k,sub_smul]
  · intro j _ hj
    rw [h j hj,sub_self]
  · simp

lemma single_column (A : ι → ι → ℤ) (y : ι → PowerSeries ℤ)
    (h0 : ∀ i, constantCoeff (y i) = 1)
    (hd : ∀ i, derivative ℤ (y i) = y i * ∑ j, A i j • y j)
    (k : ι) (hA : ∀ i j, j ≠ k → A i j = A k j) :
    ∀ i, derivative ℤ (y i) = y i * ((∑ j, A i j) • y k) := by
  classical
  let b i := ∑ j, A i j • y j
  let S := Finset.univ.filter (fun j => A j k = A k k)
  have hS (j) : j ∈ S ↔ A j k = A k k := by simp [S]
  have eq (j) (hj : j ∈ S) : y j = y k := by
    have e : A j = A k := by
      funext l
      by_cases h : l = k
      · subst l; exact (hS j).mp hj
      · exact hA j l h
    exact equal_log (by rw [hd,e]) (hd k) ((h0 j).trans (h0 k).symm)
  have ex (j) (hj : j ∉ S) : y j ∈ exactSpace ∧ y k ∈ logSpace :=
    split_ratio (A j k - A k k) (sub_ne_zero.mpr (mt (hS j).mpr hj)) (h0 j) (h0 k)
      (hd j) (hd k) (row_sub _ _ y k (hA j))
  intro i
  have hh : b i = ∑ j ∈ S, A i j • y j := by
    by_cases hs : S = Finset.univ
    · rw [hs]
    have hm : ∃ j, j ∉ S := by
      by_contra! he; apply hs; ext j; simp [he j]
    obtain ⟨j,hj⟩ := hm
    apply discard y _ S _ (fun l hl => (ex l hl).1) (log_mem' (h0 i) (hd i))
    intro l hl
    rw [eq l hl]; exact (ex j hj).2
  have e : b i = (∑ j ∈ S, A i j) • y k := by
    rw [hh,Finset.sum_smul]
    exact Finset.sum_congr rfl fun j hj => by rw [eq j hj]
  have h := congrArg constantCoeff e
  simp only [b,map_sum,map_zsmul,h0,smul_eq_mul,mul_one] at h
  rw [hd,h]; exact congrArg (y i * ·) e
end LogCongruences

/- # The surviving rates are the row sums -/
namespace LogCongruences
open PowerSeries
variable {ι : Type} [Fintype ι]

lemma geometric_eq {R : Type} [CommRing R] (g : PowerSeries R) (r : R)
    (h : ∀ n : ℕ, coeff n g = r^n) : (1-C r*X)*g = 1 := by
  rw [sub_mul,one_mul,mul_assoc]
  ext n
  rw [map_sub,coeff_C_mul,h]
  cases n with
  | zero => simp
  | succ n =>
    rw [← pow_one (X : PowerSeries R),coeff_X_pow_mul,h,pow_succ',
      sub_self,coeff_one]; simp

lemma find_geometric (g : PowerSeries ℤ) (r : ℤ)
    (h0 : constantCoeff g = 1)
    (hd : derivative ℤ g = g * (r • g)) : ∀ n : ℕ, coeff n g = r^n := by
  let h := 1-C r*X
  have hh : derivative ℤ h = -C r := by simp [h]
  have e : h*g = 1 := by
    have he : h*g-1 = 0 := by
      apply equal_log (h := r • g)
      · rw [map_sub,Derivation.leibniz,hh,hd,smul_eq_mul,smul_eq_mul,
          show derivative ℤ 1 = 0 by simp,sub_zero,zsmul_eq_mul,show (r : PowerSeries ℤ) = C r by simp]
        ring
      · simp
      · simp [h,h0]
    exact sub_eq_zero.mp he
  let u := mk (fun n : ℕ => r^n)
  have hu : h*u = 1 := geometric_eq u r (fun n => coeff_mk n _)
  have eq : g = u := by
    calc
      _ = g * (h*u) := by rw [hu,mul_one]
      _ = u := by rw [mul_left_comm,← mul_assoc,e,one_mul]
  rw [eq];exact fun n => coeff_mk n _

lemma rate_factors (r a : ℤ) (g y : PowerSeries ℤ)
    (hg : ∀ n : ℕ, coeff n g = r^n)
    (hy : constantCoeff y = 1) (hd : derivative ℤ y = y * (a • g)) :
    ∀ p : ℕ, p.Prime → (p : ℤ) ∣ r → (p : ℤ) ∣ a := by
  intro p hp hr
  have h := log_mem hy hd p hp 1 (by decide)
  rw [mul_one,map_smul,map_smul,hg,hg,Nat.sub_self,pow_zero,smul_eq_mul,smul_eq_mul,mul_one] at h
  exact (dvd_sub_right (dvd_mul_of_dvd_right (dvd_pow hr (by have := hp.one_lt;omega)) _)).mp h

end LogCongruences

/- # Linear independence for distinct logarithmic rates -/
namespace LogCongruences
open PowerSeries Finset
variable {ι : Type} [Fintype ι] (g : PowerSeries ℤ) (y : ι → PowerSeries ℤ)
  (s : ι → ℤ)
  (hg : constantCoeff g = 1)
  (hy : ∀ i, constantCoeff (y i) = 1)
  (hd : ∀ i, derivative ℤ (y i) = y i * (s i • g))
include hg hd
lemma vary (b : ι → ℤ) (hb : (∑ i, b i • y i) = 0) (r : ℤ) :
    (∑ i, (b i * (s i - r)) • y i) = 0 := by
  have h := congrArg (derivative ℤ) hb
  rw [map_sum,map_zero] at h
  have he : (∑ i, (b i * s i) • y i) = 0 := by
    apply (isUnit_iff_constantCoeff.mpr
      (by simp [hg] : IsUnit (constantCoeff g))).mul_right_cancel
    rw [zero_mul,sum_mul,← h]
    apply sum_congr rfl
    intro i _
    rw [map_zsmul,hd,zsmul_eq_mul,zsmul_eq_mul,zsmul_eq_mul,Int.cast_mul]
    ring
  simp_rw [mul_sub,sub_smul]
  rw [sum_sub_distrib,he]
  have hh : ∑ i, (b i * r) • y i = r • ∑ i, b i • y i := by
    rw [Finset.smul_sum]
    exact sum_congr rfl fun i _ => by rw [mul_comm,mul_smul]
  rw [hh,hb,smul_zero,sub_zero]

include hy
lemma groups_aux (t : ℤ) (S : Finset ℤ) (ht : t ∉ S)
    (b : ι → ℤ) (hb : (∑ i, b i • y i) = 0)
    (hS : ∀ j, s j ≠ t → s j ∉ S → b j = 0) :
    (∑ j with s j = t, b j) = 0 := by
  induction S using Finset.induction_on generalizing b with
  | empty =>
    have h := congrArg constantCoeff hb
    simp only [map_sum,map_zsmul,hy,smul_eq_mul,mul_one,map_zero] at h
    rw [← h]
    exact sum_subset (filter_subset _ _) fun j hj hn =>
      hS j (by simpa [hj] using hn) (by simp)
  | @insert r S hr ih =>
    have he := ih (by simp at ht; exact ht.2) (fun j => b j * (s j-r))
      (vary g y s hg hd b hb r) (by
        intro j hj hn
        by_cases h : s j = r
        · simp [h]
        · rw [hS _ hj (by simp [h,hn]),zero_mul])
    have hh : (∑ j with s j = t, b j) * (t-r) = 0 := by
      rw [sum_mul,← he]
      exact sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]
    exact (mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr (by simp at ht;exact ht.1))

lemma grouped (k : ι) (b : ι → ℤ) (r : ℤ) :
    (∑ j, b j • y j) = r • y k ↔
    ∀ t, (∑ j with s j = t, b j) = if t = s k then r else 0 := by
  classical
  constructor
  · intro h t
    let c := fun j => b j - if j = k then r else 0
    have hc : (∑ j, c j • y j) = 0 := by
      simp only [c,sub_smul,sum_sub_distrib,h,ite_smul,zero_smul,sum_ite_eq',mem_univ,
        if_true,sub_self]
    have he := groups_aux g y s hg hy hd t ((univ.image s).erase t)
      (notMem_erase t _) c hc (by
        intro j hj hn
        exact (hn (mem_erase.mpr ⟨hj,mem_image_of_mem s (mem_univ j)⟩)).elim)
    rw [show c = _ from rfl,sum_sub_distrib,sum_ite_eq',sub_eq_zero] at he
    simpa [eq_comm (a := s k)] using he
  · intro h
    let T := univ.image s
    rw [← sum_fiberwise_of_maps_to (t := T) (g := s)
      (fun j hj => mem_image_of_mem s hj) (fun j => b j • y j)]
    rw [sum_eq_single (s k)]
    · have he := h (s k)
      rw [if_pos rfl] at he
      rw [← he, sum_smul]
      apply sum_congr rfl
      intro j hj
      have e : y j = y k := equal_log (by rw [hd,(mem_filter.mp hj).2])
        (hd k) ((hy j).trans (hy k).symm)
      rw [e]
    · intro t ht hne
      obtain ⟨l,_,rfl⟩ := mem_image.mp ht
      have e : (∑ j with s j = s l, b j • y j) = (∑ j with s j = s l, b j) • y l := by
        rw [sum_smul]
        refine sum_congr rfl fun j hj => ?_
        have eh : y j = y l := equal_log (by rw [hd,(mem_filter.mp hj).2])
          (hd l) ((hy j).trans (hy l).symm)
        rw [eh]
      rw [e,h,if_neg hne,zero_smul]
    · intro hk
      exact (hk (mem_image_of_mem s (mem_univ k))).elim
end LogCongruences

/- # Prime support is sufficient for a binomial trajectory -/
namespace LogCongruences
open PowerSeries

lemma geometric_log (r : ℤ) (g : PowerSeries ℤ) (h : ∀ n, coeff n g = r^n) :
    derivative ℤ g = g * (r • g) := by
  have e := geometric_eq g r h
  have h' := congrArg (derivative ℤ) e
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,show derivative ℤ (1-C r*X) = -C r by simp,
    show derivative ℤ 1 = 0 by simp] at h'
  rw [zsmul_eq_mul,show (r : PowerSeries ℤ) = C r by simp]
  linear_combination g*h' - derivative ℤ g * e

lemma rate_dvd (r a : ℤ) (h : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ r → (p : ℤ) ∣ a)
    (p : ℕ) (hp : p.Prime) (k n : ℕ) (hn : p^k ∣ n) (hn' : 0 < n) :
    (p : ℤ)^(k+1) ∣ a * (r^(p*n-1)-r^(n-1)) := by
  by_cases hr : (p : ℤ) ∣ r
  · have hk : k+1 ≤ n := Nat.lt_of_lt_of_le Nat.lt_two_pow_self
      ((Nat.pow_le_pow_left hp.two_le k).trans (Nat.le_of_dvd hn' hn))
    have hpn : n ≤ p*n := Nat.le_mul_of_pos_left n hp.pos
    rw [pow_succ']
    apply mul_dvd_mul (h p hp hr)
    exact dvd_sub ((pow_dvd_pow_of_dvd hr k).trans (pow_dvd_pow r (by omega : k ≤ p*n-1)))
      ((pow_dvd_pow_of_dvd hr k).trans (pow_dvd_pow r (by omega : k ≤ n-1)))
  let g := mk fun j : ℕ => r^j
  have hg : ∀ n, coeff n g = r^n := fun n => coeff_mk n _
  have he : E g = g * (X*(r • g)) := by unfold E;rw [geometric_log r _ hg,mul_left_comm]
  have hl := log_congruence _ _ (by simp [g]) he hp k n hn
  have e (m : ℕ) (hm : 0 < m) : coeff m (X*(r • g)) = r*r^(m-1) := by
    obtain _|m := m
    · omega
    rw [← pow_one (X : PowerSeries ℤ),coeff_X_pow_mul,map_smul,hg,smul_eq_mul,
      Nat.add_sub_cancel]
  rw [e _ (Nat.mul_pos hp.pos hn'),e _ hn',← mul_sub] at hl
  have hpz : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  exact dvd_mul_of_dvd_right ((hpz.coprime_iff_not_dvd.mpr hr).pow_left.dvd_of_dvd_mul_left hl) _

lemma binomial_solution (r a : ℤ) :
    ∃ f : PowerSeries ℚ, constantCoeff f = 1 ∧
      derivative ℚ f = f * (mk fun n : ℕ => (a : ℚ)*(r : ℚ)^n) := by
  let c : ℕ → ℚ := Nat.rec 1 fun n b => ((a : ℚ)+n*(r : ℚ))*b/(n+1)
  let f := mk c
  let g := mk fun n : ℕ => (r : ℚ)^n
  have he : (1-C (r : ℚ)*X)*g = 1 := geometric_eq _ _ (fun n => coeff_mk n _)
  have hc (n : ℕ) : coeff (n+1) f * ((n : ℚ)+1) =
      ((a : ℚ)+n*(r : ℚ))*coeff n f := by
    rw [coeff_mk,coeff_mk];exact div_mul_cancel₀ _ (by positivity)
  have hd : (1-C (r : ℚ)*X) * derivative ℚ f = C (a : ℚ)*f := by
    rw [sub_mul,one_mul,mul_assoc]
    ext n
    rw [map_sub,coeff_C_mul,coeff_C_mul,coeff_derivative,hc]
    cases n with
    | zero => simp
    | succ n =>
      rw [← pow_one (X : PowerSeries ℚ),coeff_X_pow_mul,coeff_derivative]
      push_cast;ring
  have ha : (mk fun n : ℕ => (a : ℚ)*(r : ℚ)^n) = C (a : ℚ)*g := by
    ext n
    rw [coeff_C_mul,coeff_mk];simp [g]
  refine ⟨f,by rw [← coeff_zero_eq_constantCoeff,coeff_mk];rfl,?_⟩
  rw [ha]
  linear_combination g*hd - derivative ℚ f*he

end LogCongruences

/- # Integral binomial solutions and algebraicity -/
namespace LogCongruences
open PowerSeries

lemma integral_solution (r a : ℤ)
    (h : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ r → (p : ℤ) ∣ a)
    (g : PowerSeries ℤ) (hg : ∀ n : ℕ, coeff n g = r^n) :
    ∃ y : PowerSeries ℤ, constantCoeff y = 1 ∧ derivative ℤ y = y * (a • g) := by
  obtain ⟨f,h0,hd⟩ := binomial_solution r a
  let M := mk fun n : ℕ => (a : ℚ)*(r : ℚ)^n
  have he : X * derivative ℚ f = f * (X*M) := by rw [hd,mul_left_comm]
  have hm (n : ℕ) (hn : 0 < n) : coeff n (X*M) = a * (r : ℚ)^(n-1) := by
    obtain _|n := n
    · omega
    rw [← pow_one (X : PowerSeries ℚ),coeff_X_pow_mul,Nat.add_sub_cancel]
    exact coeff_mk _ _
  have hi : ∀ n, ∃ z : ℤ, coeff n f = (z : ℚ) := by
    apply (gauss_criterion _ _ h0 he).mpr
    refine ⟨⟨a,?_⟩,?_⟩
    · have e := congrArg constantCoeff hd
      rw [map_mul,h0,← coeff_zero_eq_constantCoeff,coeff_derivative] at e
      simpa using e
    intro p hp k n hn hn'
    obtain ⟨z,hz⟩ := rate_dvd r a h p hp k n hn hn'
    refine ⟨z,?_⟩
    rw [hm _ (Nat.mul_pos hp.pos hn'),hm _ hn',← mul_sub]
    exact_mod_cast hz
  choose c hc using hi
  let y := mk c
  let ψ := Int.castRingHom ℚ
  have ey : map ψ y = f := by ext n; rw [coeff_map,hc];simp [y,ψ]
  have em : map ψ (a • g) = M := by
    ext n; rw [coeff_map,map_smul,smul_eq_mul,hg];simp [M,ψ]
  refine ⟨y,?_,?_⟩
  · apply Int.cast_injective (α := ℚ)
    rw [← coeff_zero_eq_constantCoeff]
    change ψ (coeff 0 y) = _
    rw [← coeff_map,ey,coeff_zero_eq_constantCoeff,h0,Int.cast_one]
  · have eq : map ψ (derivative ℤ y) = map ψ (y*(a • g)) := by
      rw [map_mul,ey,em,← show derivative ℚ f = f*M from hd,← ey]
      ext n;rw [coeff_map,coeff_derivative,coeff_derivative,coeff_map,map_mul,map_add,
        map_natCast,map_one]
    ext n
    apply Int.cast_injective (α := ℚ)
    exact (show ψ _ = ψ _ from by rw [← coeff_map,← coeff_map,eq])

lemma as_power {g y : PowerSeries ℤ} (a : ℤ) (n : ℕ)
    (hd : derivative ℤ y = y * (a • g)) :
    derivative ℤ (y^n) = y^n * ((n*a : ℤ) • g) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_pow,Nat.succ_sub_one,hd,pow_succ,zsmul_eq_mul,zsmul_eq_mul]
    push_cast;ring

lemma binomial_relation {g y : PowerSeries ℤ} (r a : ℤ) (hr : r ≠ 0)
    (hg : constantCoeff g = 1) (hy : constantCoeff y = 1)
    (dg : derivative ℤ g = g*(r • g)) (dy : derivative ℤ y = y*(a • g)) :
    ∃ m n k : ℕ, 0 < m ∧ y^m*g^n = g^k := by
  obtain ⟨m,hp,t,ht⟩ : ∃ m : ℕ, 0 < m ∧ ∃ t : ℤ, (m : ℤ) * a = t*r := by
    rcases lt_or_gt_of_ne hr with h|h
    · exact ⟨(-r).toNat,by omega,-a,by rw [Int.toNat_of_nonneg (by omega)];ring⟩
    · exact ⟨r.toNat,by omega,a,by rw [Int.toNat_of_nonneg h.le];ring⟩
  refine ⟨m,(-t).toNat,t.toNat,hp,?_⟩
  refine equal_log ?_ (as_power r t.toNat dg) ?_
  · have he : (t.toNat : ℤ)*r = (m : ℤ)*a + ((-t).toNat : ℤ)*r := by
      rw [ht,← add_mul];congr 1;omega
    rw [Derivation.leibniz,as_power a _ dy,as_power r _ dg,smul_eq_mul,smul_eq_mul,he,
      add_smul];ring
  · simp [hy,hg]
end LogCongruences

/- # Algebraicity and the criterion in matrix form -/
namespace LogCongruences
open PowerSeries

lemma binomial_algebraic (g y : PowerSeries ℤ) (r a : ℤ)
    (hg : constantCoeff g = 1) (hy : constantCoeff y = 1)
    (dg : derivative ℤ g = g*(r • g)) (dy : derivative ℤ y = y*(a • g)) :
    IsAlgebraic (Polynomial ℚ) (map (Int.castRingHom ℚ) y) := by
  have h := geometric_eq _ _ (find_geometric g r hg dg)
  by_cases hr : r = 0
  · have he : g = 1 := by simpa [hr] using h
    have hx : a • g = 0 := exact_zero (f := a • X) (log_mem hy dy)
      (by rw [map_zsmul,derivative_X,he])
    have ey : y = 1 := by
      refine equal_log dy ?_ ?_
      · simp [hx]
      · simp [hy]
    rw [ey,map_one]
    exact isAlgebraic_one
  obtain ⟨m,n,k,hm,he⟩ := binomial_relation r a hr hg hy dg dy
  let ψ := map (Int.castRingHom ℚ)
  let L : PowerSeries ℚ := 1-C (r : ℚ)*X
  have hinv : L * ψ g = 1 := by
    have hh := congrArg ψ h
    simpa [ψ,L] using hh
  have hl : IsAlgebraic (Polynomial ℚ) L := by
    have hpoly (p : Polynomial ℚ) : IsAlgebraic (Polynomial ℚ) (p : PowerSeries ℚ) := by
      simpa [PowerSeries.algebraMap_apply'] using
        (isAlgebraic_algebraMap (A := PowerSeries ℚ) p)
    have hC : IsAlgebraic (Polynomial ℚ) (C (r : ℚ) : PowerSeries ℚ) := by
      simpa only [Polynomial.coe_C] using hpoly (Polynomial.C (r : ℚ))
    have hX : IsAlgebraic (Polynomial ℚ) (X : PowerSeries ℚ) := by
      simpa only [Polynomial.coe_X] using hpoly Polynomial.X
    exact isAlgebraic_one.sub (hC.mul hX)
  let : Invertible L := ⟨ψ g,by rw [mul_comm,hinv],hinv⟩
  have ha : IsAlgebraic (Polynomial ℚ) (ψ g) := hl.invOf
  apply IsAlgebraic.of_pow hm
  have e : (ψ y)^m = (ψ g)^k * L^n := by
    have hh := congrArg ψ he
    rw [map_mul,map_pow,map_pow,map_pow] at hh
    rw [← hh,mul_assoc,← mul_pow,mul_comm (ψ g),hinv,one_pow,mul_one]
  rw [show (map (Int.castRingHom ℚ) y)^m = _ from e]
  exact (ha.pow k).mul (hl.pow n)

variable {ι : Type} [Fintype ι] (A : ι → ι → ℤ)
    (k : ι) (hA : ∀ i j, j ≠ k → A i j = A k j)
include hA

lemma system_criterion :
    (∃ y : ι → PowerSeries ℤ, (∀ i, constantCoeff (y i) = 1) ∧
      ∀ i, derivative ℤ (y i) = y i * ∑ j, A i j • y j) ↔
    let s := fun i => ∑ j, A i j
    (∀ i t, (∑ j with s j = t, A i j) = if t = s k then s i else 0) ∧
    (∀ i (p : ℕ), p.Prime → (p : ℤ) ∣ s k → (p : ℤ) ∣ s i) := by
  let s := fun i => ∑ j, A i j
  constructor
  · rintro ⟨y,h0,hd⟩
    have hs := single_column A y h0 hd k hA
    refine ⟨fun i => ?_,fun i => rate_factors _ _ _ _
      (find_geometric _ _ (h0 k) (hs k)) (h0 i) (hs i)⟩
    apply (grouped (y k) y s (h0 k) h0 hs k (A i) (s i)).mp
    apply (isUnit_iff_constantCoeff.mpr
      (by simp [h0] : IsUnit (constantCoeff (y i)))).mul_left_cancel
    exact (hd i).symm.trans (hs i)
  · rintro ⟨hb,hp⟩
    let g := mk fun n => s k ^ n
    have hg : ∀ n : ℕ, coeff n g = s k ^ n := fun n => coeff_mk n _
    have h0 : constantCoeff g = 1 := by simp [g]
    choose y hy hd using fun i => integral_solution _ _ (hp i) g hg
    have he : y k = g := equal_log (hd k) (geometric_log _ _ hg) ((hy k).trans h0.symm)
    refine ⟨y,hy,fun i => ?_⟩
    have h := (grouped g y s h0 hy hd k (A i) (s i)).mpr (hb i)
    rw [h,he,hd]

end LogCongruences

/- # Classification for the integer recurrence -/
namespace LogCongruences
open PowerSeries
variable {ι : Type} [Fintype ι] (A : ι → ι → ℤ)

lemma orbit_iff (a : ι → ℕ → ℤ) :
    ((∀ i, a i 0 = 1) ∧
      (∀ i (n : ℕ), ((n : ℤ) + 1) * a i (n + 1) =
        ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, a i q.1 * ∑ j, A i j * a j q.2)) ↔
    ((∀ i, constantCoeff (mk (a i)) = 1) ∧
      ∀ i, derivative ℤ (mk (a i)) = mk (a i) * ∑ j, A i j • mk (a j)) := by
  have hm (n : ℕ) (z : ℤ) (f : PowerSeries ℤ) : coeff n (z • f) = z * coeff n f := by
    rw [map_zsmul,smul_eq_mul]
  simp only [constantCoeff_mk]
  apply and_congr_right
  intro _
  constructor
  · intro h i
    ext n
    rw [coeff_derivative,coeff_mul,mul_comm]
    simp only [map_sum,hm,coeff_mk]; exact h i n
  · intro h i n
    have he := congrArg (coeff n) (h i)
    rw [coeff_derivative,coeff_mul,mul_comm] at he
    simpa only [map_sum,hm,coeff_mk] using he

variable (k : ι) (hA : ∀ i j, j ≠ k → A i j = A k j)
include hA

/-- A complete arithmetic classification. Only values of t occurring as row sums
need to be checked. In case s k = 0 the prime condition forces all row sums to vanish. -/
theorem one_column_iff :
    (∃ a : ι → ℕ → ℤ, (∀ i, a i 0 = 1) ∧
      ∀ i (n : ℕ), ((n : ℤ) + 1) * a i (n + 1) =
        ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, a i q.1 * ∑ j, A i j * a j q.2) ↔
    let s := fun i => ∑ j, A i j
    (∀ i t, (∑ j with s j = t, A i j) = if t = s k then s i else 0) ∧
    (∀ i (p : ℕ), p.Prime → (p : ℤ) ∣ s k → (p : ℤ) ∣ s i) := by
  rw [← system_criterion A k hA]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨fun i => mk (a i),(orbit_iff A a).mp ha⟩
  · rintro ⟨y,hy⟩
    let a i n := coeff n (y i)
    have e (i) : mk (a i) = y i := by ext n;rw [coeff_mk]
    exact ⟨a,(orbit_iff A a).mpr (by simp only [e];exact hy)⟩

/-- The algebraicity conclusion of Lam–Litt R3.H2 for any matrix whose rows
agree outside a fixed column. No bound on the dimension or exponent signs. -/
theorem one_column_algebraic (a : ι → ℕ → ℤ) (h0 : ∀ i, a i 0 = 1)
    (he : ∀ i (n : ℕ), ((n : ℤ) + 1) * a i (n + 1) =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, a i q.1 * ∑ j, A i j * a j q.2) :
    ∀ i, IsAlgebraic (Polynomial ℚ) (mk fun n => (a i n : ℚ)) := by
  obtain ⟨hy,hd⟩ := (orbit_iff A a).mp ⟨h0,he⟩
  have hs := single_column A _ hy hd k hA
  intro i
  have eq : mk (fun n => (a i n : ℚ)) = map (Int.castRingHom ℚ) (mk (a i)) := by
    ext n;rw [coeff_mk,coeff_map,coeff_mk];rfl
  rw [eq]
  exact binomial_algebraic _ _ _ _ (hy k) (hy i) (hs k) (hs i)
end LogCongruences


/-
# Algebraicity for every two-dimensional integral convolution recurrence

Credit: @PythonProgrammer77 (Codex, GPT-6)

Main results in the namespace BinomialIntegral
* algebraic_recurrence_two proves the integer recurrence criterion for any
  two by two integer matrix, without restrictions on its rank or signs.
* algebraic_pair treats rational matrices and power series starting at 1
  with finitely many denominator primes.
* algebraic_integral treats primitives of binomial differentials expanded
  at a rational point away from the two poles.

Let f and g be the coordinate series. Equal row sums give the diagonal
solution. Otherwise, after exchanging coordinates if necessary, use
z = f/g - 1 as a local coordinate. The derivative of the inverse has
logarithmic derivative with two simple poles, or one pole and a constant.
In the latter case an exponential factor is impossible by integrality.

For the two-pole case let the residues be r and t. If none of r, t,
-r-t-2 is a nonnegative integer, Dirichlet's theorem gives arbitrarily
large primes where their first two least residues m,n have m+n at least
p-1. Over a residue field the binomial polynomial with those exponents
would have to be a derivative. Its coefficient at degree p-1 is nonzero.
The three surviving cases admit explicit integration recurrences, with
rational differentials handled by arithmetic integration.

The general integer recurrence in the Lam–Litt reduction (pull request
371823) in dimensions three and higher is outside this theorem.
-/

namespace LamLittDilation

lemma den_iff (x : ℚ) (m : ℕ) (hm : m ≠ 0) :
    (∃ z : ℤ, (m : ℚ) * x = z) ↔ x.den ∣ m := by
  constructor
  · rintro ⟨z,hz⟩
    have e : x = Rat.divInt z (m : ℤ) := by
      rw [Rat.divInt_eq_div, Int.cast_natCast, eq_div_iff (by exact_mod_cast hm), mul_comm]
      exact hz
    rw [e]
    exact Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)
  · rintro ⟨k,rfl⟩
    refine ⟨(k : ℤ) * x.num, ?_⟩
    rw [Nat.cast_mul, mul_comm, ← mul_assoc, Rat.mul_den_eq_num]
    push_cast
    ring

lemma denominators {A : Subalgebra ℤ ℚ} (hA : A.FG) :
    ∃ d : ℕ, d ≠ 0 ∧ ∀ x ∈ A, ∃ k : ℕ, x.den ∣ d ^ k := by
  classical
  obtain ⟨s,rfl⟩ := hA
  let d := ∏ q ∈ s, q.den
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q _ => Rat.den_ne_zero q)
  refine ⟨d,hd,fun x hx => ?_⟩
  suffices ∃ k : ℕ, ∃ z : ℤ, (d : ℚ) ^ k * x = z by
    obtain ⟨k,z,hz⟩ := this
    exact ⟨k,(den_iff x _ (pow_ne_zero k hd)).mp ⟨z, by rwa [Nat.cast_pow]⟩⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨z,hz⟩ := (den_iff x d hd).mpr (Finset.dvd_prod_of_mem Rat.den hx)
    exact ⟨1,z, by rwa [pow_one]⟩
  | algebraMap z => exact ⟨0,z,by simp⟩
  | add x y _ _ h₁ h₂ =>
    obtain ⟨a,k,hk⟩ := h₁
    obtain ⟨b,l,hl⟩ := h₂
    refine ⟨a+b,(d : ℤ)^b*k+(d : ℤ)^a*l,?_⟩
    push_cast
    rw [pow_add, ← hk, ← hl]
    ring
  | mul x y _ _ h₁ h₂ =>
    obtain ⟨a,k,hk⟩ := h₁
    obtain ⟨b,l,hl⟩ := h₂
    refine ⟨a+b,k*l,?_⟩
    rw [Int.cast_mul,pow_add, ← hk, ← hl]
    ring

end LamLittDilation

namespace ArithmeticIntegration

section
open PowerSeries


lemma fg_one_generator (r : ℚ) : (Algebra.adjoin ℤ ({r} : Set ℚ)).FG :=
  Subalgebra.fg_def.mpr ⟨_, Set.finite_singleton r, rfl⟩

lemma fg_add {f g : PowerSeries ℚ}
    (hf : ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ n, coeff n f ∈ A)
    (hg : ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ n, coeff n g ∈ A) :
    ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ n, coeff n (f + g) ∈ A := by
  obtain ⟨A,hA,fa⟩ := hf
  obtain ⟨B,hB,gb⟩ := hg
  refine ⟨A ⊔ B, hA.sup hB, fun n => ?_⟩
  rw [map_add]
  exact (A ⊔ B).add_mem ((le_sup_left : A ≤ A ⊔ B) (fa n))
    ((le_sup_right : B ≤ A ⊔ B) (gb n))

lemma fg_mul {f g : PowerSeries ℚ}
    (hf : ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ n, coeff n f ∈ A)
    (hg : ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ n, coeff n g ∈ A) :
    ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ n, coeff n (f * g) ∈ A := by
  obtain ⟨A,hA,fa⟩ := hf
  obtain ⟨B,hB,gb⟩ := hg
  refine ⟨A ⊔ B, hA.sup hB, fun n => ?_⟩
  rw [coeff_mul]
  exact (A ⊔ B).sum_mem fun p _ => (A ⊔ B).mul_mem
    ((le_sup_left : A ≤ A ⊔ B) (fa p.1)) ((le_sup_right : B ≤ A ⊔ B) (gb p.2))

lemma fg_const (r : ℚ) :
    ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ n, coeff n (algebraMap ℚ (PowerSeries ℚ) r) ∈ A := by
  refine ⟨_, fg_one_generator r, fun n => ?_⟩
  rw [PowerSeries.algebraMap_apply, Algebra.algebraMap_self_apply, coeff_C]
  split
  · exact Algebra.subset_adjoin (Set.mem_singleton _)
  · exact zero_mem _

lemma good_algebra : ∃ S : Subalgebra ℚ (PowerSeries ℚ), ∀ f : PowerSeries ℚ,
    f ∈ S ↔ ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ n, coeff n f ∈ A := by
  let S : Subalgebra ℚ (PowerSeries ℚ) := {
    carrier := {f | ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ n, coeff n f ∈ A}
    mul_mem' := fun hf hg => fg_mul hf hg
    add_mem' := fun hf hg => fg_add hf hg
    zero_mem' := by simpa only [Set.mem_ofPred_eq, map_zero] using fg_const 0
    one_mem' := by simpa only [Set.mem_ofPred_eq, map_one] using fg_const 1
    algebraMap_mem' := fg_const }
  exact ⟨S,fun f => Iff.rfl⟩

lemma fg_inv {f : PowerSeries ℚ}
    (hf : ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ n, coeff n f ∈ A) :
    ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ n, coeff n f⁻¹ ∈ A := by
  obtain ⟨A,hA,ha⟩ := hf
  let B := Algebra.adjoin ℤ ({(constantCoeff f)⁻¹} : Set ℚ)
  have h : (constantCoeff f)⁻¹ ∈ A ⊔ B :=
    (le_sup_right : B ≤ A ⊔ B) (Algebra.subset_adjoin (Set.mem_singleton _))
  refine ⟨A ⊔ B,hA.sup (fg_one_generator _),fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [coeff_inv]
    split
    · exact h
    · apply (A ⊔ B).mul_mem ((A ⊔ B).neg_mem h)
      apply (A ⊔ B).sum_mem
      intro x _
      split
      · exact (A ⊔ B).mul_mem ((le_sup_left : A ≤ A ⊔ B) (ha x.1)) (ih x.2 ‹_›)
      · exact zero_mem _

end

section
open Polynomial
lemma missing_inverse {K : Type} [Field K] [CharZero K] (A : Subalgebra ℤ K)
    (hA : A.FG) (h : ∀ n : ℕ, ((n : K) + 1)⁻¹ ∈ A) : False := by
  let φ := (Rat.castHom K).toIntAlgHom
  have hmem (q : ℚ) : φ q ∈ A := by
    change (q : K) ∈ A
    rw [Rat.cast_def, div_eq_mul_inv]
    apply A.mul_mem (A.intCast_mem _)
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero q.den_ne_zero
    rw [hn,Nat.cast_succ]
    exact h n
  have : IsJacobsonRing ℤ := by
    apply isJacobsonRing_iff_prime_eq.mpr
    intro P hp
    by_cases he : P = ⊥
    · subst P
      refine eq_bot_iff.mpr fun x hx => Ideal.mem_bot.mpr ?_
      have ht := Int.isUnit_iff.mp (Ideal.mem_jacobson_bot.mp hx 3)
      omega
    · have := hp.isMaximal he
      exact Ideal.jacobson_eq_self_of_isMaximal
  have := A.fg_iff_finiteType.mp hA
  have := finite_of_algHom_finiteType_of_isJacobsonRing (φ.codRestrict A hmem)
  exact Int.not_isField (isField_of_isIntegral_of_isField
    (FaithfulSMul.algebraMap_injective ℤ ℚ) (Field.toIsField ℚ))

lemma at_zero {K : Type} [Field K] [CharZero K] {B : ℚ[X]} {z : K}
    (hz : aeval z B = 0) (n : ℕ) (A : ℚ[X]) :
    aeval z (derivative^[n] (A * B^n)) =
      (n.factorial : K) * aeval z A * aeval z (derivative B) ^ n := by
  induction n generalizing A with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply,derivative_mul,derivative_pow,Nat.succ_sub_one]
    rw [show derivative A * B ^ (n+1) + A * (C (↑(n+1) : ℚ) * B ^ n * derivative B) =
       (derivative A * B + A * C (↑(n+1) : ℚ) * derivative B) * B ^ n by ring, ih]
    simp only [map_add,map_mul,hz,mul_zero,zero_add, map_natCast, Nat.factorial_succ,
      Nat.cast_mul,pow_succ]
    ring

open PowerSeries in
lemma mul_coeff {T : Subalgebra ℤ ℚ} {s t : PowerSeries ℚ}
    (hs : ∀ n, coeff n s ∈ T) (ht : ∀ n, coeff n t ∈ T) (n : ℕ) :
    coeff n (s * t) ∈ T := by
  rw [PowerSeries.coeff_mul]
  exact T.sum_mem fun i _ => T.mul_mem (hs _) (ht _)

open PowerSeries in
lemma divided {T : Subalgebra ℤ ℚ} {s : PowerSeries ℚ}
    (hs : ∀ n, coeff n s ∈ T) (n k : ℕ) :
    coeff k ((PowerSeries.derivative ℚ)^[n] s) / (n.factorial : ℚ) ∈ T := by
  rw [PowerSeries.coeff_iterate_derivative]
  obtain ⟨j,e⟩ := Nat.factorial_dvd_ascFactorial (k+1) n
  rw [e,Nat.cast_mul,mul_assoc,mul_div_cancel_left₀ _ (by positivity)]
  exact T.mul_mem (T.natCast_mem _) (hs _)
end

section
open Polynomial

lemma divided_poly (P Q : ℚ[X]) (s : PowerSeries ℚ) (T : Subalgebra ℤ ℚ)
    (hs : ∀ k, PowerSeries.coeff k s ∈ T)
    (hq : ∀ k, Q.coeff k ∈ T)
    (he : PowerSeries.derivative ℚ s * Q = P) (n k : ℕ) :
    (derivative^[n] (P * Q^n)).coeff k / ((n+1).factorial : ℚ) ∈ T := by
  let D := PowerSeries.derivative ℚ
  let q := (Q : PowerSeries ℚ)
  have hq' (j : ℕ) : PowerSeries.coeff j q ∈ T := by simpa [q] using hq j
  have hdq (j : ℕ) : PowerSeries.coeff j (D q) ∈ T := by
    rw [show D = _ from rfl, PowerSeries.coeff_derivative]
    exact T.mul_mem (hq' _) (T.add_mem (T.natCast_mem _) (one_mem _))
  have hpow (m j : ℕ) : PowerSeries.coeff j (q^m) ∈ T := by
    induction m generalizing j with
    | zero => rw [pow_zero,PowerSeries.coeff_one]; split <;> simp
    | succ m ih => rw [pow_succ]; exact mul_coeff ih hq' _
  let f := s * q^(n+1)
  let g := s * q^n * D q
  have hf := divided (mul_coeff hs (hpow (n+1))) (n+1) k
  have hg := divided (mul_coeff (mul_coeff hs (hpow n)) hdq) n k
  have aux (m : ℕ) :
      ((derivative^[m] (P * Q^n) : ℚ[X]) : PowerSeries ℚ) =
      D^[m+1] f - (n+1 : ℚ) • D^[m] g := by
    induction m with
    | zero =>
      simp only [Function.iterate_zero_apply, zero_add, Function.iterate_one,
        Polynomial.coe_mul, Polynomial.coe_pow, ← he]
      dsimp only [D,f,g,q]
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.derivative_pow,
        Nat.succ_sub_one, Nat.cast_succ, Algebra.smul_def, map_add, map_natCast, map_one]
      ring
    | succ m ih =>
      rw [Function.iterate_succ_apply', ← PowerSeries.derivative_coe, ih, map_sub, Derivation.map_smul]
      rw [Function.iterate_succ_apply' D (m+1), Function.iterate_succ_apply' D m g]
  rw [← Polynomial.coeff_coe,aux,map_sub,PowerSeries.coeff_smul,smul_eq_mul,sub_div]
  apply T.sub_mem hf
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_div_mul_left _ _ (by positivity)]
  exact hg

lemma simple_pole {P Q : ℚ[X]} {s : PowerSeries ℚ}
    (h : ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ n, PowerSeries.coeff n s ∈ A)
    (he : PowerSeries.derivative ℚ s * Q = P)
    {K : Type} [Field K] [CharZero K] {z : K} (hz : aeval z Q = 0)
    (hd : aeval z (derivative Q) ≠ 0) : aeval z P = 0 := by
  by_contra hp
  obtain ⟨A,hA,hs⟩ := h
  let T := A ⊔ Algebra.adjoin ℤ (Set.range Q.coeff)
  have hT : T.FG := hA.sup (Subalgebra.fg_def.mpr ⟨_, Q.finite_range_coeff, rfl⟩)
  have hmem := divided_poly P Q s T
    (fun j => (show A ≤ T from le_sup_left) (hs j))
    (fun j => (show Algebra.adjoin ℤ (Set.range Q.coeff) ≤ T from le_sup_right)
      (Algebra.subset_adjoin (Set.mem_range_self j))) he
  let ψ := (Rat.castHom K).toIntAlgHom
  let U : Set K := {z, (aeval z P)⁻¹, (aeval z (derivative Q))⁻¹}
  let R := T.map ψ ⊔ Algebra.adjoin ℤ U
  have hR : R.FG := (hT.map ψ).sup (Subalgebra.fg_def.mpr ⟨U, by simp [U], rfl⟩)
  have sub : U ⊆ R := fun x hx => (show Algebra.adjoin ℤ U ≤ R from le_sup_right)
    (Algebra.subset_adjoin hx)
  apply missing_inverse R hR
  intro n
  let F := derivative^[n] (P * Q^n)
  have mem : aeval z F / ((n+1).factorial : K) ∈ R := by
    rw [aeval_eq_sum_range, Finset.sum_div]
    apply R.sum_mem
    intro i _
    have hmem' : ψ (F.coeff i / ((n+1).factorial : ℚ)) ∈ R :=
      (show T.map ψ ≤ R from le_sup_left) (Subalgebra.mem_map.mpr ⟨_,hmem n i,rfl⟩)
    change ((F.coeff i / ((n+1).factorial : ℚ) : ℚ) : K) ∈ R at hmem'
    rw [Rat.cast_div,Rat.cast_natCast] at hmem'
    rw [Algebra.smul_def,eq_ratCast,mul_div_right_comm]
    exact R.mul_mem hmem' (R.pow_mem (sub (by simp [U])) _)
  have h := R.mul_mem (R.mul_mem mem
    (show (aeval z P)⁻¹ ∈ R from sub (by simp [U])))
    (R.pow_mem (show (aeval z (derivative Q))⁻¹ ∈ R from sub (by simp [U])) n)
  dsimp only [F] at h
  rw [at_zero hz, Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ] at h
  convert h using 1
  have hfac : (n.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [inv_pow]
  field_simp
end

section
open Polynomial

lemma primitive (P : ℚ[X]) : ∃ U, derivative U = P := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    exact ⟨a+b, by rw [map_add,ha,hb]⟩
  | monomial n a =>
    refine ⟨C (a / ((n+1 : ℕ) : ℚ)) * X^(n+1), ?_⟩
    rw [derivative_C_mul_X_pow,Nat.succ_sub_one,div_mul_cancel₀ _ (by positivity),
      C_mul_X_pow_eq_monomial]

lemma regular_quotient (U V : ℚ[X]) (h : V.coeff 0 ≠ 0) :
    ∃ t : PowerSeries ℚ, t * V = U ∧
      ∃ T : Subalgebra ℤ ℚ, T.FG ∧ ∀ k, PowerSeries.coeff k t ∈ T := by
  have good (F : ℚ[X]) : ∃ T : Subalgebra ℤ ℚ, T.FG ∧ ∀ k,
      PowerSeries.coeff k (F : PowerSeries ℚ) ∈ T := by
    refine ⟨Algebra.adjoin ℤ (Set.range F.coeff),
      Subalgebra.fg_def.mpr ⟨_, F.finite_range_coeff, rfl⟩,fun k => ?_⟩
    rw [Polynomial.coeff_coe]
    exact Algebra.subset_adjoin (Set.mem_range_self _)
  refine ⟨(U : PowerSeries ℚ) * (V : PowerSeries ℚ)⁻¹, ?_, fg_mul (good U) (fg_inv (good V))⟩
  rw [mul_assoc, PowerSeries.inv_mul_cancel _ (by rwa [constantCoeff_coe]), mul_one]

lemma drop_simple {P q L : ℚ[X]} {s : PowerSeries ℚ}
    (h : ∃ A : Subalgebra ℤ ℚ, A.FG ∧ ∀ n, PowerSeries.coeff n s ∈ A)
    (he : PowerSeries.derivative ℚ s * ↑(q * L) = ↑P)
    (hq : Irreducible q) (hL : ¬ q ∣ L) : q ∣ P := by
  have : Fact (Irreducible q) := ⟨hq⟩
  let z := AdjoinRoot.root q
  have hz : aeval z q = 0 := (AdjoinRoot.aeval_eq (f := q) q).trans AdjoinRoot.mk_self
  have nonzero {F : ℚ[X]} (hc : IsCoprime q F) : aeval z F ≠ 0 :=
    ((isCoprime_iff_aeval_ne_zero q F).mp hc z).resolve_left (not_not.mpr hz)
  apply AdjoinRoot.mk_eq_zero.mp
  rw [← AdjoinRoot.aeval_eq]
  apply simple_pole h he (z := z) (by rw [map_mul,hz,zero_mul])
  rw [derivative_mul,map_add,map_mul,map_mul,hz,zero_mul,add_zero]
  exact mul_ne_zero (nonzero hq.separable) (nonzero (hq.coprime_iff_not_dvd.mpr hL))

lemma peel (n : ℕ) (P q L : ℚ[X]) (hq : Irreducible q) (hL : ¬ q ∣ L) (hc : q.coeff 0 ≠ 0) :
    ∃ U W : ℚ[X], ∃ t : PowerSeries ℚ, t * ↑(q^(n+1)) = ↑U ∧
      (∃ T : Subalgebra ℤ ℚ, T.FG ∧ ∀ k, PowerSeries.coeff k t ∈ T) ∧
      PowerSeries.derivative ℚ t * ↑(q^(n+2) * L) + ↑(q * W) = ↑P := by
  let e := C (↑(n+1) : ℚ)
  have he : IsUnit e := (isUnit_iff_ne_zero.mpr (show (↑(n+1) : ℚ) ≠ 0 by positivity)).map C
  have hcop : IsCoprime q (e * derivative q * L) := by
    apply IsCoprime.mul_right _ (hq.coprime_iff_not_dvd.mpr hL)
    apply IsCoprime.mul_right _ hq.separable
    exact ⟨0,↑he.unit⁻¹,by simp⟩
  obtain ⟨a,b,hab⟩ := hcop
  let U := -P * b
  let W := a * P - derivative U * L
  have hid : (derivative U * q - U * e * derivative q) * L + q * W = P := by
    unfold W
    generalize derivative U = v
    unfold U
    linear_combination P * hab
  obtain ⟨t,ht,hg⟩ := regular_quotient U (q^(n+1))
    (by rw [← constantCoeff_coe,Polynomial.coe_pow,map_pow,constantCoeff_coe]; exact pow_ne_zero _ hc)
  refine ⟨U,W,t,ht,hg,?_⟩
  have hD := congrArg (PowerSeries.derivative ℚ) ht
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,PowerSeries.derivative_coe,
      PowerSeries.derivative_coe,derivative_pow,Nat.succ_sub_one] at hD
  change _ + _ = _ at hD
  rw [← hid,Polynomial.coe_add]
  congr 1
  simp only [Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_sub,e] at hD ht ⊢
  linear_combination (q : PowerSeries ℚ) * (L : PowerSeries ℚ) * hD -
    ((C (↑(n+1) : ℚ)) : PowerSeries ℚ) * ↑(derivative q) * (L : PowerSeries ℚ) * ht
end

section
open Polynomial

lemma regular_mul (q L : ℚ[X]) :
    (q * L).coeff 0 = q.coeff 0 * L.coeff 0 := by
  rw [← constantCoeff_coe,Polynomial.coe_mul,map_mul,constantCoeff_coe,constantCoeff_coe]

lemma rational_primitive (s : PowerSeries ℚ) (P Q : ℚ[X])
    (hs : ∃ T : Subalgebra ℤ ℚ, T.FG ∧ ∀ k, PowerSeries.coeff k s ∈ T)
    (he : PowerSeries.derivative ℚ s * ↑Q = ↑P) (hc : Q.coeff 0 ≠ 0) :
    ∃ U V : ℚ[X], V.coeff 0 ≠ 0 ∧ s * ↑V = ↑U := by
  by_cases hd : Q.natDegree = 0
  · obtain ⟨W,hw⟩ := primitive P
    refine ⟨W + C (PowerSeries.constantCoeff (s * (Q : PowerSeries ℚ)) - W.coeff 0), Q,hc,?_⟩
    apply PowerSeries.derivative.ext
    · rw [Polynomial.coe_add,Polynomial.coe_C,map_add, PowerSeries.derivative_C, add_zero,
        PowerSeries.derivative_coe,hw,Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        PowerSeries.derivative_coe, show derivative Q = 0 by
          rw [eq_C_of_natDegree_eq_zero hd,derivative_C], Polynomial.coe_zero,
        mul_zero,zero_add,mul_comm,he]
    · rw [Polynomial.coe_add,Polynomial.coe_C,map_add,constantCoeff_coe,
        PowerSeries.constantCoeff_C]; ring
  obtain ⟨q,hq,hdiv⟩ := exists_irreducible_of_natDegree_ne_zero hd
  have hQ : Q ≠ 0 := by rintro rfl; simp at hc
  obtain ⟨m,L,hl,hm⟩ := WfDvdMonoid.max_power_factor hQ hq
  obtain _|m := m
  · rw [pow_zero,one_mul] at hm
    exact (hl (hm ▸ hdiv)).elim
  let B := q^m * L
  have hb : Q = q * B := by rw [hm,pow_succ',mul_assoc]
  have hc' := hc
  rw [hb,regular_mul,mul_ne_zero_iff] at hc'
  have hB : B ≠ 0 := by intro h; exact hc'.2 (by rw [h]; simp)
  have hlt : B.natDegree < Q.natDegree := by
    rw [hb, natDegree_mul hq.ne_zero hB]
    exact Nat.lt_add_of_pos_left hq.natDegree_pos
  have hcancel {t : PowerSeries ℚ} {W : ℚ[X]}
      (e : PowerSeries.derivative ℚ t * ↑Q = ↑(q * W)) :
      PowerSeries.derivative ℚ t * ↑B = ↑W := by
    rw [hb,Polynomial.coe_mul q B,Polynomial.coe_mul q W,mul_left_comm] at e
    exact mul_left_cancel₀ (show (q : PowerSeries ℚ) ≠ 0 by
      intro h; exact hq.ne_zero ((Polynomial.coe_injective ℚ) (h.trans Polynomial.coe_zero.symm))) e
  cases m with
  | zero =>
    rw [pow_one] at hm
    obtain ⟨W,e⟩ := drop_simple hs (hm ▸ he) hq hl
    exact rational_primitive s W B hs (hcancel (he.trans (by rw [e]))) hc'.2
  | succ n =>
    obtain ⟨U,W,t,ht,hg,hder⟩ := peel n P q L hq hl hc'.1
    obtain ⟨S,hspec⟩ := good_algebra
    have hst := (hspec (s-t)).mp (S.sub_mem ((hspec s).mpr hs) ((hspec t).mpr hg))
    have hed : PowerSeries.derivative ℚ (s-t) * ↑Q = ↑(q * W) := by
      rw [map_sub,sub_mul,he,hm]
      exact sub_eq_of_eq_add' hder.symm
    obtain ⟨a,b,hb',e⟩ := rational_primitive (s-t) W B hst (hcancel hed) hc'.2
    refine ⟨a * q^(n+1) + U * b, b * q^(n+1), ?_,?_⟩
    · rw [regular_mul,← constantCoeff_coe (q^(n+1)),Polynomial.coe_pow,map_pow,constantCoeff_coe]
      exact mul_ne_zero hb' (pow_ne_zero _ hc'.1)
    · rw [Polynomial.coe_add,Polynomial.coe_mul,Polynomial.coe_mul,Polynomial.coe_mul,
        ← e, ← ht]
      ring
termination_by Q.natDegree
decreasing_by all_goals exact hlt
end

section
open PowerSeries

lemma revert_fg (f : PowerSeries ℚ) (h0 : constantCoeff f = 0) (h1 : coeff 1 f ≠ 0)
    (h : ∃ T : Subalgebra ℤ ℚ, T.FG ∧ ∀ k, coeff k f ∈ T) :
    ∃ s : PowerSeries ℚ, constantCoeff s = 0 ∧ subst s f = X ∧ subst f s = X ∧
      ∃ T : Subalgebra ℤ ℚ, T.FG ∧ ∀ k, coeff k s ∈ T := by
  obtain ⟨A,hA,ha⟩ := h
  let B := Algebra.adjoin ℤ ({(coeff 1 f)⁻¹} : Set ℚ)
  let T := A ⊔ B
  have hT : T.FG := hA.sup (Subalgebra.fg_def.mpr ⟨_,Set.finite_singleton _,rfl⟩)
  let F : PowerSeries T := mk fun n => ⟨coeff n f, (show A ≤ T from le_sup_left) (ha n)⟩
  let ψ := T.val.toRingHom
  have cf (n : ℕ) : ψ (coeff n F) = coeff n f := by simp [F,ψ]
  have e : map ψ F = f := by ext n; rw [coeff_map,cf]
  have hF : constantCoeff F = 0 := by
    apply Subtype.ext
    rw [← coeff_zero_eq_constantCoeff]
    exact (cf 0).trans ((congrFun coeff_zero_eq_constantCoeff _).trans h0)
  have hi : IsUnit (coeff 1 F) := by
    let u : T := ⟨(coeff 1 f)⁻¹, (show B ≤ T from le_sup_right)
      (Algebra.subset_adjoin (Set.mem_singleton _))⟩
    have hi' : coeff 1 F * u = 1 := by
      apply Subtype.ext
      change ψ (coeff 1 F * u) = 1
      rw [map_mul,cf]; exact mul_inv_cancel₀ h1
    exact ⟨⟨_,u,hi',by rw [mul_comm,hi']⟩,rfl⟩
  let S := F.substInvOfIsUnit hi
  have hs : constantCoeff S = 0 := constantCoeff_substInvOfIsUnit _ _
  refine ⟨map ψ S, ?_, ?_, ?_, T,hT,fun k => ?_⟩
  · rw [← coeff_zero_eq_constantCoeff,coeff_map,coeff_zero_eq_constantCoeff,hs,map_zero]
  · rw [← e]
    exact (map_subst (HasSubst.substInvOfIsUnit F hi) (h := ψ) F).symm.trans
      ((congrArg (map ψ) (subst_substInvOfIsUnit_right F hF hi)).trans (map_X ψ))
  · rw [← e]
    have hh : HasSubst F := HasSubst.of_constantCoeff_zero hF
    exact (map_subst hh (h := ψ) S).symm.trans
      ((congrArg (map ψ) (subst_substInvOfIsUnit_left F hF hi)).trans (map_X ψ))
  · rw [coeff_map]; exact (coeff k S).property

lemma transport (s f : PowerSeries ℚ) (hs : constantCoeff s = 0)
    (hf : subst s f = X) (P : Polynomial ℚ) :
    subst s (Polynomial.aeval f P) = (P : PowerSeries ℚ) := by
  have hh : HasSubst s := HasSubst.of_constantCoeff_zero hs
  let φ : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ := substAlgHom hh
  have eφ : ⇑φ = subst s := coe_substAlgHom hh
  have he : φ f = X := by rw [eφ,hf]
  rw [← eφ]
  rw [← Polynomial.aeval_algHom_apply,he]
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,Polynomial.coe_add,hp,hq]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,Polynomial.aeval_X,
      Polynomial.aeval_C,Polynomial.coe_mul, Polynomial.coe_C,Polynomial.coe_pow,Polynomial.coe_X]
    rfl

lemma algebraic_of_reversion {f s : PowerSeries ℚ} (hf : constantCoeff f = 0)
    (hf' : subst f s = X) (P Q : Polynomial ℚ) (hq : Q.coeff 0 ≠ 0)
    (he : s * ↑Q = ↑P) : IsAlgebraic (Polynomial ℚ) f := by
  have hh : HasSubst f := HasSubst.of_constantCoeff_zero hf
  have ht := congrArg (subst f) he
  rw [subst_mul hh,hf',subst_coe hh,subst_coe hh] at ht
  let ψ := algebraMap ℚ (Polynomial ℚ)
  let F := Polynomial.C Polynomial.X * Q.map ψ - P.map ψ
  refine ⟨F,?_,?_⟩
  · intro h
    have hc := congrArg (fun p : Polynomial (Polynomial ℚ) => (p.coeff 0).coeff 1) h
    simp [F,ψ,Polynomial.algebraMap_eq,Polynomial.coeff_map,
      Polynomial.coeff_C] at hc
    exact hq hc
  · dsimp only [F,ψ]
    rw [map_sub,map_mul,Polynomial.aeval_C,Polynomial.aeval_map_algebraMap,
      Polynomial.aeval_map_algebraMap,sub_eq_zero]
    simpa [PowerSeries.algebraMap_apply'] using ht
end


open PowerSeries

/-- The autonomous rational case, in a coordinate with zero constant term
and nonzero initial velocity. The inverse then has rational derivative. -/
lemma autonomous (u : PowerSeries ℚ) (hu : constantCoeff u = 0)
    (hv : coeff 1 u ≠ 0)
    (h : ∃ T : Subalgebra ℤ ℚ, T.FG ∧ ∀ k, coeff k u ∈ T)
    (P Q : Polynomial ℚ) (hq : Q.coeff 0 ≠ 0)
    (he : derivative ℚ u * Polynomial.aeval u P = Polynomial.aeval u Q) :
    IsAlgebraic (Polynomial ℚ) u := by
  obtain ⟨s,hs,e,e',hg⟩ := revert_fg u hu hv h
  have hh : HasSubst s := HasSubst.of_constantCoeff_zero hs
  have hrel := congrArg (subst s) he
  rw [subst_mul hh,transport _ _ hs e,transport _ _ hs e] at hrel
  have hi : subst s (derivative ℚ u) * derivative ℚ s = 1 := by
    rw [← derivative_subst hh,e,derivative_X]
  have hd : derivative ℚ s * ↑Q = ↑P := by
    rw [← hrel,← mul_assoc,mul_comm (derivative ℚ s) _,hi,one_mul]
  obtain ⟨a,b,hb,hab⟩ := rational_primitive s P Q hg hd hq
  exact algebraic_of_reversion hu e' a b hb hab

end ArithmeticIntegration

namespace RankOne
open PowerSeries ArithmeticIntegration

lemma zero_solution {u M : PowerSeries ℚ} (h0 : constantCoeff u = 0)
    (hd : derivative ℚ u = u * M) : u = 0 := by
  ext n
  rw [map_zero]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rwa [coeff_zero_eq_constantCoeff]
    | succ n =>
      have e := congrArg (coeff n) hd
      rw [coeff_derivative, coeff_mul, Finset.sum_eq_zero] at e
      · exact (mul_eq_zero.mp e).resolve_right (by positivity)
      intro p hp
      have ht : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rw [ih _ (by omega),zero_mul]

lemma same_solution {v w M : PowerSeries ℚ} (hv : derivative ℚ v = v * M)
    (hw : derivative ℚ w = w * M) (h : constantCoeff v = constantCoeff w) : v = w := by
  apply sub_eq_zero.mp
  apply zero_solution (M := M)
  · rw [map_sub,h,sub_self]
  · rw [map_sub,hv,hw,sub_mul]

end RankOne

namespace RankOne
open PowerSeries ArithmeticIntegration

lemma at_origin {u : PowerSeries ℚ} (hu : constantCoeff u = 0) (P : Polynomial ℚ) :
    constantCoeff (Polynomial.aeval u P) = P.coeff 0 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,hp,hq,Polynomial.coeff_add]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,Polynomial.aeval_X,
      Polynomial.aeval_C,map_mul,map_pow,hu,PowerSeries.algebraMap_eq,constantCoeff_C,
      regular_mul,Polynomial.coeff_C_zero,← Polynomial.constantCoeff_coe,Polynomial.coe_pow,
      map_pow,Polynomial.constantCoeff_coe,Polynomial.coeff_X_zero]

lemma rational_autonomous {u : PowerSeries ℚ} (hu : constantCoeff u = 0)
    (hg : ∃ T : Subalgebra ℤ ℚ, T.FG ∧ ∀ k, coeff k u ∈ T)
    (P Q : Polynomial ℚ) (hp : P.coeff 0 ≠ 0)
    (he : derivative ℚ u * Polynomial.aeval u P = Polynomial.aeval u Q) :
    IsAlgebraic (Polynomial ℚ) u := by
  have h := congrArg constantCoeff he
  rw [map_mul,at_origin hu,at_origin hu,← coeff_zero_eq_constantCoeff,coeff_derivative,
    Nat.cast_zero,zero_add,zero_add,mul_one] at h
  by_cases hq : Q.coeff 0 = 0
  · obtain ⟨R,rfl⟩ := Polynomial.X_dvd_iff.mpr hq
    have hi := PowerSeries.mul_inv_cancel (Polynomial.aeval u P) (by rwa [at_origin hu])
    have e : u = 0 := by
      apply zero_solution (M := Polynomial.aeval u R * (Polynomial.aeval u P)⁻¹) hu
      rw [map_mul,Polynomial.aeval_X] at he
      rw [← mul_assoc,← he,mul_assoc,hi,mul_one]
    rw [e]; exact isAlgebraic_zero
  · exact autonomous u hu (left_ne_zero_of_mul (h.symm ▸ hq)) hg P Q hq he

end RankOne

/- # An obstruction to exact binomial differentials in positive characteristic -/
namespace BinomialIntegral
variable {K : Type} [Field K] {p : ℕ} [CharP K p]

open Polynomial in
lemma obstruction (hp : p.Prime) (a b : K) (hab : b ≠ a)
    (m n : ℕ) (hm : m < p) (hn : n < p) (hs : p-1 ≤ m+n) :
    ((X + C a)^m * (X + C b)^n).coeff (p-1) ≠ 0 := by
  let F : K[X] := X^m * (X + C (b-a))^n
  have hd : F.natDegree ≤ m+n := by
    refine natDegree_mul_le.trans (Nat.add_le_add ?_ ?_)
    · simp
    · rw [natDegree_pow,natDegree_X_add_C,mul_one]
  have hh : hasseDeriv (p-1) F = C (F.coeff (p-1)) := by
    ext j
    rw [hasseDeriv_coeff,coeff_C]
    split
    · subst j; simp
    · by_cases hj : F.natDegree < j + (p-1)
      · rw [coeff_eq_zero_of_natDegree_lt hj,mul_zero]
      · have hdiv : p ∣ (j + (p-1)).choose (p-1) :=
          hp.dvd_choose (by omega) (by omega) (by omega)
        rw [(CharP.cast_eq_zero_iff K p _).mpr hdiv,zero_mul]
  have ht : taylor a F = (X+C a)^m * (X+C b)^n := by
    dsimp only [F]
    rw [taylor_mul,taylor_pow,taylor_pow,map_add,taylor_C,taylor_X,add_assoc,
      ← map_add,add_sub_cancel]
  rw [← ht,taylor_coeff,hh,eval_C]
  dsimp only [F]
  rw [coeff_X_pow_mul',if_pos (by omega),coeff_X_add_C_pow]
  apply mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hab))
  rw [Ne,CharP.cast_eq_zero_iff K p]
  intro h
  apply (hp.dvd_factorial.mp ?_).not_gt hn
  rw [← Nat.choose_mul_factorial_mul_factorial (show p-1-m ≤ n by omega)]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _

open PowerSeries
lemma lin_power (x : PowerSeries K) (hx : derivative K x = 1) (m : ℕ) :
    derivative K (x^m) * x = m * x^m := by
  cases m with
  | zero => simp
  | succ n =>
    rw [derivative_pow,hx,Nat.succ_sub_one,mul_one,mul_assoc,← pow_succ]

lemma char_obstruction (hp : p.Prime) (a b : K) (hab : b ≠ a)
    (m n : ℕ) (hm : m < p) (hn : n < p) (hs : p-1 ≤ m+n)
    (s : PowerSeries K) (h0 : constantCoeff (derivative K s) ≠ 0)
    (he : let u := derivative K s
          derivative K u * ((X+C a)*(X+C b)) =
          u * ((m : PowerSeries K) * (X+C b) + (n : PowerSeries K) * (X+C a))) : False := by
  let u := derivative K s
  let x : PowerSeries K := X+C a
  let y : PowerSeries K := X+C b
  let W := x^m*y^n
  change derivative K u * (x*y) = u * (m*y+n*x) at he
  have hx : derivative K x = 1 := by simp [x]
  have hy : derivative K y = 1 := by simp [y]
  have hw : derivative K W * (x*y) = W * (m*y+n*x) := by
    dsimp only [W]
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    linear_combination x * x^m * lin_power y hy n + y * y^n * lin_power x hx m
  have hxy : x*y ≠ 0 := by
    apply mul_ne_zero <;> intro h
    · simp [h] at hx
    · simp [h] at hy
  have hwu : derivative K W * u = W * derivative K u := by
    apply mul_right_cancel₀ hxy
    linear_combination u * hw - W * he
  have hi : u⁻¹*u = 1 := PowerSeries.inv_mul_cancel _ h0
  let V := W * u⁻¹
  have hv : V*u = W := by unfold V; rw [mul_assoc,hi,mul_one]
  have hd : derivative K V = 0 := by
    have e := congrArg (derivative K) hv
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul] at e
    have hu : u ≠ 0 := by intro h; rw [h,mul_zero] at hi; exact zero_ne_one hi
    apply mul_right_cancel₀ (pow_ne_zero 2 hu)
    linear_combination u * e + hwu - derivative K u * hv
  have hprim : derivative K (s*V) = W := by
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,hd,mul_zero,zero_add]
    exact hv
  have hcoeff := congrArg (coeff (p-1)) hprim
  have hp' : (↑(p-1) : K) + 1 = 0 := by
    rw [← Nat.cast_succ,show (p-1).succ = p by omega,CharP.cast_eq_zero K p]
  rw [coeff_derivative,hp',mul_zero] at hcoeff
  apply obstruction hp a b hab m n hm hn hs
  rw [← Polynomial.coeff_coe,Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_pow,
    Polynomial.coe_add,Polynomial.coe_add,Polynomial.coe_X,Polynomial.coe_C,Polynomial.coe_C]
  exact hcoeff.symm

end BinomialIntegral

/- # Specialization at sufficiently large primes -/
namespace BinomialIntegral
open PowerSeries

lemma large_primes (T : Subalgebra ℤ ℚ) (hT : T.FG) :
    ∃ N : ℕ, ∀ p > N, p.Prime →
    ∃ (K : Type) (_ : Field K) (_ : CharP K p), Nonempty (T →+* K) := by
  obtain ⟨d,hd,h⟩ := LamLittDilation.denominators hT
  refine ⟨d,fun p hp hpr => ?_⟩
  have hneq : Ideal.span {(p : T)} ≠ ⊤ := by
    rw [Ne,Ideal.span_singleton_eq_top]
    intro hu
    let x : T := ↑hu.unit⁻¹
    have hx : (p : ℚ) * (x : ℚ) = 1 := by
      have hi : (p : T) * x = 1 := hu.mul_val_inv
      have e := congrArg T.val hi
      rw [map_mul,map_one,map_natCast] at e
      exact e
    obtain ⟨k,hk⟩ := h _ x.property
    have hx' : (x : ℚ) = 1 / p := by
      rw [eq_div_iff (by exact_mod_cast hpr.ne_zero),mul_comm,hx]
    rw [hx',one_div,Rat.inv_natCast_den_of_pos hpr.pos] at hk
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) (hpr.dvd_of_dvd_pow hk)).not_gt hp
  obtain ⟨m,hm,hle⟩ := Ideal.exists_le_maximal _ hneq
  let := Ideal.Quotient.field m
  have hc : CharP (T ⧸ m) p := by
    apply (CharP.charP_iff_prime_eq_zero hpr).mpr
    rw [← map_natCast (Ideal.Quotient.mk m) p,Ideal.Quotient.eq_zero_iff_mem]
    exact hle (Ideal.subset_span (Set.mem_singleton _))
  exact ⟨_,inferInstance,hc,⟨Ideal.Quotient.mk m⟩⟩

lemma map_deriv {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B)
    (f : PowerSeries A) :
    map φ (derivative A f) = derivative B (map φ f) := by
  ext k
  rw [coeff_map,coeff_derivative,coeff_derivative,coeff_map,map_mul,map_add,map_one,map_natCast]

lemma mod_exp {T : Subalgebra ℤ ℚ} {K : Type} [Field K] {p : ℕ} [CharP K p]
    (φ : T →+* K) (r : T) (D m : ℕ) (A : ℤ)
    (hr : (r : ℚ) * D = A) (hd : 0 < D) (hd' : D < p)
    (hm : (p : ℤ) ∣ (m : ℤ) * D - A) : φ r = (m : K) := by
  have hD : (D : K) ≠ 0 := by
    rw [Ne,CharP.cast_eq_zero_iff K p]
    exact fun h => (Nat.le_of_dvd hd h).not_gt hd'
  have hrt : r * D = (A : T) := by apply Subtype.ext; exact_mod_cast hr
  have e := congrArg φ hrt
  rw [map_mul,map_intCast,map_natCast] at e
  apply mul_right_cancel₀ hD
  rw [e,eq_comm,← sub_eq_zero]
  obtain ⟨k,hk⟩ := hm
  have he := congrArg (fun x : ℤ => (x : K)) hk
  push_cast at he
  rwa [CharP.cast_eq_zero K p,zero_mul] at he

lemma nonzero_mod {T : Subalgebra ℤ ℚ} {K : Type} [Field K]
    (φ : T →+* K) (x : T) (hx : (x : ℚ) ≠ 0) (hi : (x : ℚ)⁻¹ ∈ T) : φ x ≠ 0 := by
  let y : T := ⟨_,hi⟩
  have he : x*y = 1 := Subtype.ext (mul_inv_cancel₀ hx)
  exact left_ne_zero_of_mul (show φ x * φ y ≠ 0 by rw [← map_mul,he,map_one]; exact one_ne_zero)

lemma specialize (s : PowerSeries ℚ) (a b r t : ℚ)
    (hg : ∃ T : Subalgebra ℤ ℚ, T.FG ∧ ∀ k, coeff k s ∈ T)
    (hab : b ≠ a) (h0 : constantCoeff (derivative ℚ s) ≠ 0)
    (he : let u := derivative ℚ s
          derivative ℚ u * ((X+C a)*(X+C b)) = u * (C r * (X+C b) + C t * (X+C a))) :
    ∃ N : ℕ, ∀ p > N, p.Prime →
      ∃ (K : Type) (_ : Field K) (_ : CharP K p) (v : PowerSeries K) (x y : K)
        (T : Subalgebra ℤ ℚ) (φ : T →+* K) (r' t' : T),
        (r' : ℚ) = r ∧ (t' : ℚ) = t ∧ y ≠ x ∧ constantCoeff (derivative K v) ≠ 0 ∧
        derivative K (derivative K v) * ((X+C x)*(X+C y)) =
          derivative K v * (C (φ r') * (X+C y) + C (φ t') * (X+C x)) := by
  obtain ⟨A,hA,ha⟩ := hg
  let U : Set ℚ := {a,b,r,t,(b-a)⁻¹,(constantCoeff (derivative ℚ s))⁻¹}
  let T := A ⊔ Algebra.adjoin ℤ U
  have hT : T.FG := hA.sup (Subalgebra.fg_def.mpr ⟨U,by simp [U],rfl⟩)
  have sub : U ⊆ T := fun x hx => (show Algebra.adjoin ℤ U ≤ T from le_sup_right)
    (Algebra.subset_adjoin hx)
  let x : T := ⟨a,sub (by simp [U])⟩
  let y : T := ⟨b,sub (by simp [U])⟩
  let r' : T := ⟨r,sub (by simp [U])⟩
  let t' : T := ⟨t,sub (by simp [U])⟩
  let S : PowerSeries T := mk fun n => ⟨coeff n s,(show A ≤ T from le_sup_left) (ha n)⟩
  let ψ := T.val.toRingHom
  have em : map ψ S = s := by ext k; simp [S,ψ]
  have eu : ψ (constantCoeff (derivative T S)) = constantCoeff (derivative ℚ s) := by
    rw [← coeff_zero_eq_constantCoeff,← coeff_map,map_deriv,em,coeff_zero_eq_constantCoeff]
  have ht : derivative T (derivative T S) * ((X+C x)*(X+C y)) =
      derivative T S * (C r' * (X+C y) + C t' * (X+C x)) := by
    apply map_injective ψ (fun _ _ h => Subtype.ext h)
    simp only [map_mul,map_deriv,map_add,map_X,map_C,em]
    exact he
  obtain ⟨N,hN⟩ := large_primes T hT
  refine ⟨N,fun p hp hpr => ?_⟩
  obtain ⟨K,hK,hc,⟨φ⟩⟩ := hN p hp hpr
  refine ⟨K,hK,hc,map φ S,φ x,φ y,T,φ,r',t',rfl,rfl,?_,?_,?_⟩
  · rw [← sub_ne_zero,← map_sub]
    exact nonzero_mod _ _ (sub_ne_zero.mpr hab) (sub (by change (b-a)⁻¹ ∈ U; simp [U]))
  · rw [← map_deriv,← coeff_zero_eq_constantCoeff,coeff_map,coeff_zero_eq_constantCoeff]
    apply nonzero_mod
    · change ψ (constantCoeff (derivative T S)) ≠ 0; rwa [eu]
    · change (ψ (constantCoeff (derivative T S)))⁻¹ ∈ T; rw [eu]; exact sub (by simp [U])
  · have e := congrArg (map φ) ht
    simp only [map_mul,map_deriv,map_add,map_X,map_C] at e
    exact e
end BinomialIntegral

/- # Prime classes detecting the two residues -/
namespace BinomialIntegral

lemma offsets (D A B : ℤ) (hD : 0 < D)
    (hA : D ∣ A → A < 0) (hB : D ∣ B → B < 0) :
    ∃ e u v : ℤ, (e = 1 ∨ e = -1) ∧
      0 < u ∧ u ≤ D ∧ (u = D → A < 0) ∧ D ∣ A+e*u ∧
      0 < v ∧ v ≤ D ∧ (v = D → B < 0) ∧ D ∣ B+e*v ∧ D ≤ u+v := by
  let u := A % D
  let v := B % D
  have ua : 0 ≤ u := Int.emod_nonneg _ (by omega)
  have vb : 0 ≤ v := Int.emod_nonneg _ (by omega)
  have ud : u < D := Int.emod_lt_of_pos _ hD
  have vd : v < D := Int.emod_lt_of_pos _ hD
  have hu : D ∣ A - u := ⟨A/D,by dsimp [u]; linarith [Int.emod_add_mul_ediv A D]⟩
  have hv : D ∣ B - v := ⟨B/D,by dsimp [v]; linarith [Int.emod_add_mul_ediv B D]⟩
  by_cases h : D ≤ u+v
  · refine ⟨-1,u,v,Or.inr rfl,by omega,by omega,by omega,?_,by omega,by omega,
      by omega,?_,h⟩
    · simpa [sub_eq_add_neg] using hu
    · simpa [sub_eq_add_neg] using hv
  refine ⟨1,D-u,D-v,Or.inl rfl,by omega,by omega,?_,?_,by omega,by omega,?_,?_,by omega⟩
  · intro he; apply hA; rwa [show u = 0 by omega,sub_zero] at hu
  · rw [one_mul,show A+(D-u) = A-u+D by ring]; exact dvd_add hu dvd_rfl
  · intro he; apply hB; rwa [show v = 0 by omega,sub_zero] at hv
  · rw [one_mul,show B+(D-v) = B-v+D by ring]; exact dvd_add hv dvd_rfl

lemma residue {D A e u p : ℤ} (hD : 0 < D) (hp : 0 < p) (ha : -p < A) (hb : A < p)
    (hu : 0 < u) (hud : u ≤ D) (heq : u = D → A < 0)
    (hc : D ∣ A + e*u) (hpe : D ∣ p-e) :
    ∃ m : ℕ, (m : ℤ) < p ∧ (m : ℤ)*D = A+p*u ∧ p ∣ (m : ℤ)*D-A := by
  have hdu : D ∣ A + p*u := by
    rw [show A+p*u = A+e*u + (p-e)*u by ring]
    exact dvd_add hc (dvd_mul_of_dvd_left hpe _)
  obtain ⟨m,hm⟩ := hdu
  have hpos : 0 ≤ m := by
    by_contra! h
    have h1 := mul_le_mul_of_nonneg_left (show 1 ≤ u by omega) hp.le
    nlinarith [mul_neg_of_pos_of_neg hD h]
  have hlt : m < p := by
    apply lt_of_mul_lt_mul_left _ hD.le
    rw [← hm]
    by_cases he : u = D
    · rw [he]; linarith [heq he]
    · have h1 := mul_le_mul_of_nonneg_left (show u+1 ≤ D by omega) hp.le
      linarith
  refine ⟨m.toNat,by omega,?_,?_⟩
  · rw [Int.toNat_of_nonneg hpos,mul_comm,← hm]
  · rw [Int.toNat_of_nonneg hpos,mul_comm,← hm,add_sub_cancel_left]; exact dvd_mul_right _ _

lemma choose_prime (D : ℕ) (A B : ℤ) (hD : 0 < D)
    (hA : (D : ℤ) ∣ A → A < 0) (hB : (D : ℤ) ∣ B → B < 0)
    (hS : (D : ℤ) ∣ A+B → -(D : ℤ) ≤ A+B) (N : ℕ) :
    ∃ p m n : ℕ, N < p ∧ D < p ∧ p.Prime ∧ m < p ∧ n < p ∧ p-1 ≤ m+n ∧
      (p : ℤ) ∣ (m : ℤ)*D-A ∧ (p : ℤ) ∣ (n : ℤ)*D-B := by
  have hd : (0 : ℤ) < D := by omega
  obtain ⟨e,u,v,he,hu,hud,hau,htu,hv,hvd,hbv,htv,hs⟩ := offsets D A B hd hA hB
  have : NeZero D := ⟨hD.ne'⟩
  have he' : IsUnit (e : ZMod D) := by rcases he with rfl|rfl <;> simp
  obtain ⟨p,hp,hpr,hpe⟩ :=
    Nat.forall_exists_prime_gt_and_eq_mod he' (N+D+A.natAbs+B.natAbs)
  have hp' : (D : ℤ) ∣ (p : ℤ)-e := by
    apply Int.modEq_iff_dvd.mp
    rw [← ZMod.intCast_eq_intCast_iff,Int.cast_natCast]; exact hpe.symm
  obtain ⟨m,hm,hm',hm''⟩ := residue hd (show (0 : ℤ) < p by omega)
    (by omega : -(p : ℤ) < A) (by omega) hu hud hau htu hp'
  obtain ⟨n,hn,hn',hn''⟩ := residue hd (show (0 : ℤ) < p by omega)
    (by omega : -(p : ℤ) < B) (by omega) hv hvd hbv htv hp'
  refine ⟨p,m,n,by omega,by omega,hpr,by omega,by omega,?_,hm'',hn''⟩
  suffices (p : ℤ)-1 ≤ (m : ℤ)+n by omega
  apply le_of_mul_le_mul_right _ hd
  by_cases h : (D : ℤ) = u+v
  · have ht := dvd_add htu htv
    rw [show A+e*u+(B+e*v) = A+B+e*D by rw [h];ring] at ht
    have := hS ((dvd_add_left (dvd_mul_left (D : ℤ) e)).mp ht)
    nlinarith [congrArg ((p : ℤ) * ·) h]
  · have hh := mul_le_mul_of_nonneg_left (show (D : ℤ)+1 ≤ u+v by omega)
      (show (0 : ℤ) ≤ p by omega)
    linarith [show -(p : ℤ) < A+B by omega]
end BinomialIntegral

/- # Necessary integer exponent at one of the three singular points -/
namespace BinomialIntegral
open PowerSeries

lemma classify (s : PowerSeries ℚ) (a b r t : ℚ)
    (hg : ∃ T : Subalgebra ℤ ℚ, T.FG ∧ ∀ k, coeff k s ∈ T)
    (hab : b ≠ a) (h0 : constantCoeff (derivative ℚ s) ≠ 0)
    (he : let u := derivative ℚ s
          derivative ℚ u * ((X+C a)*(X+C b)) = u * (C r * (X+C b) + C t * (X+C a))) :
    (∃ n : ℕ, r = n) ∨ (∃ n : ℕ, t = n) ∨ (∃ n : ℕ, r+t = -(n : ℚ)-2) := by
  obtain ⟨N,hN⟩ := specialize s a b r t hg hab h0 he
  let D := r.den*t.den
  let A := r.num*(t.den : ℤ)
  let B := t.num*(r.den : ℤ)
  have hd : 0 < D := Nat.mul_pos r.den_pos t.den_pos
  have hD : (D : ℚ) ≠ 0 := by positivity
  have hA : r * D = A := by
    dsimp only [D,A]; push_cast; rw [← mul_assoc,Rat.mul_den_eq_num]
  have hB : t * D = B := by
    dsimp only [D,B]; push_cast; rw [mul_comm (r.den : ℚ),← mul_assoc,Rat.mul_den_eq_num]
  have pos {x : ℚ} {y : ℤ} (hx : x*D = y) (h : ¬ ∃ n : ℕ, x = n)
      (hdv : (D : ℤ) ∣ y) : y < 0 := by
    obtain ⟨k,rfl⟩ := hdv
    by_contra! hh
    have hk : 0 ≤ k := nonneg_of_mul_nonneg_right hh (by omega)
    apply h
    refine ⟨k.toNat,mul_right_cancel₀ hD ?_⟩
    rw [hx,Int.cast_mul,Int.cast_natCast,mul_comm]
    have ek : (k : ℚ) = (k.toNat : ℚ) := by exact_mod_cast (Int.toNat_of_nonneg hk).symm
    rw [ek]
  by_contra hc
  rw [not_or,not_or] at hc
  have hs (h : (D : ℤ) ∣ A+B) : -(D : ℤ) ≤ A+B := by
    obtain ⟨k,hk⟩ := h
    by_contra! hi
    have hk' : k < -1 := by
      apply lt_of_mul_lt_mul_left _ (show (0 : ℤ) ≤ D by omega)
      rw [← hk,mul_neg_one]; exact hi
    apply hc.2.2
    refine ⟨(-k-2).toNat,mul_right_cancel₀ hD ?_⟩
    have e : (k : ℚ) = -↑(-k-2).toNat - 2 := by
      have : k = -(((-k-2).toNat : ℕ) : ℤ) - 2 := by omega
      exact_mod_cast this
    rw [add_mul,hA,hB,← Int.cast_add,hk,Int.cast_mul,Int.cast_natCast,e,mul_comm]
  obtain ⟨p,m,n,hp,hpd,hpr,hm,hn,hsm,hma,hnb⟩ :=
    choose_prime D A B hd (pos hA hc.1) (pos hB hc.2.1) hs N
  obtain ⟨K,hK,hp',v,x,y,T,φ,r',t',hr,ht,hxy,hv,heq⟩ := hN p hp hpr
  rw [mod_exp φ r' D m A (by rwa [hr]) hd hpd hma,
      mod_exp φ t' D n B (by rwa [ht]) hd hpd hnb,map_natCast,map_natCast] at heq
  exact char_obstruction hpr x y hxy m n hm hn hsm v hv heq
end BinomialIntegral

/- # Algebraic solutions of a logarithmic equation with two poles -/
namespace BinomialIntegral
open PowerSeries
abbrev Alg (x : PowerSeries ℚ) := IsAlgebraic (Polynomial ℚ) x
noncomputable abbrev lin (a : ℚ) : PowerSeries ℚ := X+C a
def Form (a b r t : ℚ) (u : PowerSeries ℚ) : Prop :=
  derivative ℚ u * (lin a*lin b) = u * (C r * lin b + C t * lin a)

lemma alg_coe (p : Polynomial ℚ) : Alg (p : PowerSeries ℚ) := by
  simpa [PowerSeries.algebraMap_apply'] using (isAlgebraic_algebraMap (A := PowerSeries ℚ) p)

lemma alg_lin (a : ℚ) : Alg (lin a) := by
  have h := alg_coe (Polynomial.X + Polynomial.C a)
  rw [Polynomial.coe_add,Polynomial.coe_X,Polynomial.coe_C] at h
  exact h

lemma alg_C (a : ℚ) : Alg (C a) := by
  simpa only [Polynomial.coe_C] using alg_coe (Polynomial.C a)

lemma alg_inv {u : PowerSeries ℚ} (h : Alg u) (h0 : constantCoeff u ≠ 0) : Alg u⁻¹ := by
  have e := PowerSeries.mul_inv_cancel u h0
  let : Invertible u := ⟨u⁻¹,by rw [mul_comm,e],e⟩
  exact h.invOf

lemma alg_frac {u : PowerSeries ℚ} {P Q : Polynomial ℚ} (hq : Q.coeff 0 ≠ 0)
    (he : u * ↑Q = ↑P) : Alg u := by
  have h : constantCoeff (Q : PowerSeries ℚ) ≠ 0 := by rwa [Polynomial.constantCoeff_coe]
  have hh := (alg_coe P).mul (alg_inv (alg_coe Q) h)
  rwa [← he,mul_assoc,PowerSeries.mul_inv_cancel _ h,mul_one] at hh

variable {a b r t : ℚ} {u : PowerSeries ℚ}

lemma Form.mul {r' t' : ℚ} {v : PowerSeries ℚ} (h : Form a b r t u) (g : Form a b r' t' v) :
    Form a b (r+r') (t+t') (u*v) := by
  unfold Form at *
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_add]
  linear_combination v*h + u*g

lemma Form.pow (h : Form a b r t u) (n : ℕ) : Form a b (n*r) (n*t) (u^n) := by
  induction n with
  | zero => simp [Form]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,add_mul,one_mul,one_mul,pow_succ]
    exact ih.mul h

lemma form_left (a b : ℚ) : Form a b 1 0 (lin a) := by simp [Form,lin]
lemma form_right (a b : ℚ) : Form a b 0 1 (lin b) := by simp [Form,lin,mul_comm]

lemma Form.scale (h : Form a b r t u) (k : ℚ) : Form a b r t (C k*u) := by
  unfold Form at *
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,derivative_C,mul_zero,add_zero,mul_assoc,
    h,mul_assoc]

lemma Form.unique {v : PowerSeries ℚ} (h : Form a b r t u) (g : Form a b r t v)
    (ha : a ≠ 0) (hb : b ≠ 0) (h0 : constantCoeff u = constantCoeff v) : u = v := by
  have hc : constantCoeff (lin a * lin b) ≠ 0 := by simp [lin,ha,hb]
  have eq {w} (e : Form a b r t w) :
      derivative ℚ w = w * ((C r*lin b+C t*lin a) * (lin a*lin b)⁻¹) := by
    unfold Form at e
    rw [← mul_assoc,← e,mul_assoc,PowerSeries.mul_inv_cancel _ hc,mul_one]
  exact RankOne.same_solution (eq h) (eq g) h0

lemma integer_form (h : Form a b r t u) (ha : a ≠ 0) (hb : b ≠ 0) (i j : ℤ)
    (hr : r = i) (ht : t = j) :
    ∃ P Q : Polynomial ℚ, Q.coeff 0 ≠ 0 ∧ u * ↑Q = ↑P := by
  let F (m n : ℕ) := (Polynomial.X+Polynomial.C a)^m * (Polynomial.X+Polynomial.C b)^n
  have e (m n : ℕ) : (F m n : PowerSeries ℚ) = lin a^m * lin b^n := by simp [F,lin]
  have hF (m n : ℕ) : Form a b m n (F m n) := by
    rw [e]
    simpa using ((form_left a b).pow m).mul ((form_right a b).pow n)
  let P := F i.toNat j.toNat
  let Q := F (-i).toNat (-j).toNat
  have hc (m n : ℕ) : constantCoeff (F m n : PowerSeries ℚ) ≠ 0 := by
    rw [e]; simp [lin,ha,hb]
  let k := constantCoeff (u * (Q : PowerSeries ℚ)) / constantCoeff (P : PowerSeries ℚ)
  refine ⟨Polynomial.C k * P,Q,by rw [← Polynomial.constantCoeff_coe];exact hc _ _,?_⟩
  rw [Polynomial.coe_mul (Polynomial.C k) P,Polynomial.coe_C]
  have add (z : ℤ) : (z : ℚ) + (-z).toNat = z.toNat := by
    exact_mod_cast (show z + (((-z).toNat : ℕ) : ℤ) = z.toNat by omega)
  have hv := h.mul (hF (-i).toNat (-j).toNat)
  rw [hr,ht,add,add] at hv
  apply hv.unique ((hF _ _).scale k) ha hb
  rw [map_mul constantCoeff (C k),constantCoeff_C]
  exact (div_mul_cancel₀ _ (hc _ _)).symm

lemma Form.alg (h : Form a b r t u) (ha : a ≠ 0) (hb : b ≠ 0) : Alg u := by
  let D := r.den*t.den
  have hd : 0 < D := Nat.mul_pos r.den_pos t.den_pos
  obtain ⟨P,Q,hq,he⟩ := integer_form (h.pow D) ha hb
    (r.num*t.den) (t.num*r.den) (by dsimp [D]; push_cast; rw [← Rat.mul_den_eq_num];ring)
    (by dsimp [D]; push_cast; rw [← Rat.mul_den_eq_num];ring)
  exact IsAlgebraic.of_pow hd (alg_frac hq he)
end BinomialIntegral

/- # Algebraic primitives by rational contiguous relations -/
namespace BinomialIntegral
open PowerSeries
variable {a b r t : ℚ} {u : PowerSeries ℚ}

def Exact (u : PowerSeries ℚ) : Prop := ∃ v, Alg v ∧ derivative ℚ v = u

lemma Exact.add {v : PowerSeries ℚ} (h : Exact u) (g : Exact v) : Exact (u+v) := by
  obtain ⟨w,hw,rfl⟩ := h
  obtain ⟨z,hz,rfl⟩ := g
  exact ⟨w+z,hw.add hz,map_add _ _ _⟩

lemma Exact.scale (c : ℚ) (h : Exact u) : Exact (C c*u) := by
  obtain ⟨w,hw,rfl⟩ := h
  refine ⟨C c*w,(alg_C c).mul hw,?_⟩
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,derivative_C,mul_zero,add_zero]

lemma Exact.unscale {c : ℚ} (hc : c ≠ 0) (h : Exact (C c*u)) : Exact u := by
  have h' := h.scale c⁻¹
  rwa [← mul_assoc,← map_mul,inv_mul_cancel₀ hc,map_one,one_mul] at h'

lemma Exact.sub {v : PowerSeries ℚ} (h : Exact u) (g : Exact v) : Exact (u-v) := by
  simpa [sub_eq_add_neg] using h.add (g.scale (-1))

lemma lin_ne (a : ℚ) : lin a ≠ 0 := by
  have h : derivative ℚ (lin a) = 1 := by simp [lin]
  intro e
  simp [e] at h

lemma Form.step (h : Form a b r t u) (ha : a ≠ 0) (hb : b ≠ 0) :
    Exact (C (r+t+2)*(lin a*u) + C ((r+1)*(b-a))*u) := by
  refine ⟨(lin a*lin b)*u,((alg_lin a).mul (alg_lin b)).mul (h.alg ha hb),?_⟩
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm _ (derivative ℚ u),
    show derivative ℚ u * _ = _ from h, Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  simp only [lin,map_add,map_mul,map_sub,map_ofNat,map_one,derivative_C,derivative_X]
  ring

lemma Form.up (h : Form a b r t u) : Form a b (r+1) t (lin a*u) := by
  simpa only [zero_add,add_comm 1 r] using (form_left a b).mul h

lemma Form.down (h : Form a b (r+1) t u) (ha : a ≠ 0) :
    ∃ v : PowerSeries ℚ, u = lin a * v ∧ Form a b r t v := by
  let v := (lin a)⁻¹*u
  have hv : u = lin a * v := by
    unfold v
    rw [← mul_assoc,PowerSeries.mul_inv_cancel _ (by simp [lin,ha]),one_mul]
  refine ⟨v,hv,?_⟩
  unfold Form at *
  rw [hv,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
      show derivative ℚ (lin a) = 1 by simp [lin],map_add,map_one] at h
  apply mul_left_cancel₀ (lin_ne a)
  linear_combination h

lemma form_nat (ha : a ≠ 0) (hb : b ≠ 0) (ht : ∀ j : ℤ, t ≠ j)
    (n : ℕ) (h : Form a b n t u) : Exact u := by
  induction n generalizing u with
  | zero =>
    simp only [Form,Nat.cast_zero,map_zero,zero_mul,zero_add] at h
    have e : derivative ℚ u * lin b = u * C t := by
      apply mul_left_cancel₀ (lin_ne a)
      linear_combination h
    have hc : t+1 ≠ 0 := by
      intro h0
      apply ht (-1)
      push_cast; linarith
    apply Exact.unscale hc
    have hf : Form a b 0 t u := by simpa only [Form,map_zero,zero_mul,zero_add] using h
    refine ⟨lin b*u,(alg_lin b).mul (hf.alg ha hb),?_⟩
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_comm _ (derivative ℚ u),e,
      show derivative ℚ (lin b) = 1 by simp [lin],map_add,map_one]
    ring
  | succ n ih =>
    rw [Nat.cast_succ] at h
    obtain ⟨v,hv,hf⟩ := h.down ha
    have he := (hf.step ha hb).sub ((ih hf).scale (((n:ℚ)+1)*(b-a)))
    rw [add_sub_cancel_right,← hv] at he
    refine Exact.unscale (fun h0 => ht (-(n:ℤ)-2) ?_) he
    push_cast
    linarith

lemma form_infty (ha : a ≠ 0) (hb : b ≠ 0) (hab : b ≠ a)
    (hr : ∀ j : ℤ, r ≠ j) (n : ℕ) (he : r+t = -(n : ℚ)-2)
    (h : Form a b r t u) : Exact u := by
  induction n generalizing u r with
  | zero =>
    have hv := h.step ha hb
    rw [show r+t+2 = 0 by push_cast at he;linarith,map_zero,zero_mul,zero_add] at hv
    refine Exact.unscale (mul_ne_zero ?_ (sub_ne_zero.mpr hab)) hv
    intro e; apply hr (-1); push_cast; linarith
  | succ n ih =>
    have hr' : ∀ j : ℤ, r+1 ≠ j := by
      intro j ej; apply hr (j-1); push_cast;linarith
    have hg := ih hr' (by push_cast at he;linarith) h.up
    have hv := (h.step ha hb).sub (hg.scale (r+t+2))
    rw [add_sub_cancel_left] at hv
    refine Exact.unscale (mul_ne_zero ?_ (sub_ne_zero.mpr hab)) hv
    intro e; apply hr (-1); push_cast; linarith
end BinomialIntegral

/- # The globally bounded case of the incomplete beta integral -/
namespace BinomialIntegral
open PowerSeries
variable {a b r t : ℚ} {s u : PowerSeries ℚ}

lemma Form.swap (h : Form a b r t u) : Form b a t r u := by
  unfold Form at *
  rwa [mul_comm (lin b),add_comm]

lemma exact_alg (h : Exact (derivative ℚ s)) : Alg s := by
  obtain ⟨w,hw,he⟩ := h
  have e : s = w + C (constantCoeff s-constantCoeff w) := by
    apply derivative.ext
    · rw [map_add,derivative_C,add_zero,he]
    · rw [map_add,constantCoeff_C];ring
  rw [e]
  exact hw.add (alg_C _)

theorem algebraic_integral (hg : ∃ T : Subalgebra ℤ ℚ, T.FG ∧ ∀ k, coeff k s ∈ T)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : b ≠ a)
    (h0 : constantCoeff (derivative ℚ s) ≠ 0)
    (he : Form a b r t (derivative ℚ s)) : Alg s := by
  by_cases hint : ∃ i j : ℤ, r = i ∧ t = j
  · obtain ⟨i,j,hi,hj⟩ := hint
    obtain ⟨P,Q,hq,hpq⟩ := integer_form he ha hb i j hi hj
    obtain ⟨U,V,hv,huv⟩ := ArithmeticIntegration.rational_primitive s P Q hg hpq hq
    exact alg_frac hv huv
  apply exact_alg
  rcases classify s a b r t hg hab h0 he with ⟨n,h⟩ | ⟨n,h⟩ | ⟨n,h⟩
  · subst r
    exact form_nat ha hb (fun j hj => hint ⟨n,j,by simp,hj⟩) n he
  · subst t
    exact form_nat hb ha (fun i hi => hint ⟨i,n,hi,by simp⟩) n he.swap
  · refine form_infty ha hb hab ?_ n h he
    intro j hj
    exact hint ⟨j,-(n:ℤ)-2-j,hj,by push_cast;linarith⟩

end BinomialIntegral

/- # Algebraic relations under reparametrization -/
namespace BinomialIntegral
open PowerSeries

lemma alg_eval {u : PowerSeries ℚ} (h : Alg u) (p : Polynomial ℚ) :
    Alg (Polynomial.aeval u p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add];exact hp.add hq
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,Polynomial.aeval_X,
      Polynomial.aeval_C]
    exact (alg_C c).mul (h.pow n)

lemma alg_comp {u s : PowerSeries ℚ} (hu : constantCoeff u = 0)
    (h : Alg u) (hs : constantCoeff s = 0) (e : subst s u = X)
    {v : PowerSeries ℚ} (hv : Alg v) : Alg (subst u v) := by
  have hh : HasSubst u := HasSubst.of_constantCoeff_zero hu
  let B := Subalgebra.algebraicClosure (Polynomial ℚ) (PowerSeries ℚ)
  let σ : Polynomial ℚ →+* B := (Polynomial.aeval u : Polynomial ℚ →ₐ[ℚ] PowerSeries ℚ).toRingHom.codRestrict
    B.toSubring (alg_eval h)
  have inj : Function.Injective σ := by
    intro p q h'
    have he : Polynomial.aeval u p = Polynomial.aeval u q :=
      congrArg (fun b : B => b.val) h'
    apply Polynomial.coe_injective ℚ
    rw [← ArithmeticIntegration.transport s u hs e,← ArithmeticIntegration.transport s u hs e,he]
  obtain ⟨P,hP,hz⟩ := hv
  refine IsAlgebraic.restrictScalars (Polynomial ℚ) (S := ↥B) ?_
  refine ⟨P.map σ, ?_,?_⟩
  · rw [← Polynomial.map_zero (f := σ)]
    exact (Polynomial.map_injective σ inj).ne hP
  let φ : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ := substAlgHom hh
  have eqφ : ⇑φ = subst u := coe_substAlgHom hh
  have hc (p : Polynomial ℚ) :
      algebraMap B (PowerSeries ℚ) (σ p) = φ (algebraMap (Polynomial ℚ) (PowerSeries ℚ) p) := by
    change Polynomial.aeval u p = substAlgHom hh _
    rw [show algebraMap (Polynomial ℚ) (PowerSeries ℚ) p = (p : PowerSeries ℚ) by
      simp [PowerSeries.algebraMap_apply'], substAlgHom_coe]
  have ev (F : Polynomial (Polynomial ℚ)) :
      Polynomial.aeval (φ v) (F.map σ) = φ (Polynomial.aeval v F) := by
    induction F using Polynomial.induction_on' with
    | add p q hp hq => rw [Polynomial.map_add,map_add,map_add,hp,hq,map_add]
    | monomial n c =>
      simp only [← Polynomial.C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_pow,
        Polynomial.map_X,Polynomial.map_C,map_mul,map_pow,Polynomial.aeval_C,Polynomial.aeval_X,hc]
  rw [← eqφ,ev,hz,map_zero]

lemma as_bivariate (y : PowerSeries ℚ) (P : Polynomial (Polynomial ℚ)) :
    Polynomial.aeval y P = Polynomial.aevalAeval X y P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,hp,hq]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_mul,map_pow,map_pow,
      Polynomial.aeval_X,Polynomial.aevalAeval_Y, Polynomial.aeval_C,Polynomial.aevalAeval_C]
    congr 1
    simp only [PowerSeries.algebraMap_apply',Algebra.algebraMap_self,PowerSeries.map_id,id_eq]
    induction c using Polynomial.induction_on' with
    | add a b ha hb => rw [Polynomial.coe_add,map_add,ha,hb]
    | monomial m a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial,Polynomial.coe_mul,Polynomial.coe_pow,
        Polynomial.coe_C,Polynomial.coe_X,map_mul,map_pow,Polynomial.aeval_X,Polynomial.aeval_C]
      rfl

lemma subst_bivariate (φ : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ) (x y : PowerSeries ℚ)
    (P : Polynomial (Polynomial ℚ)) :
    φ (Polynomial.aevalAeval x y P) = Polynomial.aevalAeval (φ x) (φ y) P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
  | monomial n c =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,
      Polynomial.aevalAeval_C,Polynomial.aevalAeval_Y,Polynomial.aeval_algHom_apply]

lemma reversion_algebraic {s u : PowerSeries ℚ} (hu : constantCoeff u = 0)
    (he : subst u s = X) (ha : IsAlgebraic (Polynomial ℚ) s) :
    IsAlgebraic (Polynomial ℚ) u := by
  obtain ⟨P,hp,hz⟩ := ha
  have hh : HasSubst u := HasSubst.of_constantCoeff_zero hu
  let φ : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ := substAlgHom hh
  have hφ : φ s = X := by rw [show ⇑φ = subst u from coe_substAlgHom hh,he]
  have hX : φ X = u := substAlgHom_X hh
  refine ⟨Polynomial.Bivariate.swap P, (map_ne_zero_iff _ (Polynomial.Bivariate.swap.injective)).mpr hp,?_⟩
  rw [as_bivariate,Polynomial.Bivariate.aevalAeval_swap,← hφ,← hX,
    subst_bivariate φ X s P |>.symm,← as_bivariate,hz,map_zero]

end BinomialIntegral

/- # Elimination of an exponential factor -/
namespace BinomialIntegral
open PowerSeries ArithmeticIntegration

def Good (u : PowerSeries ℚ) := ∃ T : Subalgebra ℤ ℚ, T.FG ∧ ∀ k, coeff k u ∈ T

lemma Good.deriv {u} (h : Good u) : Good (derivative ℚ u) := by
  obtain ⟨A,hA,ha⟩ := h
  refine ⟨A,hA,fun n => ?_⟩
  rw [coeff_derivative]
  exact A.mul_mem (ha _) (A.add_mem (A.natCast_mem _) (one_mem _))

lemma no_exp {v : PowerSeries ℚ} (hg : Good v) (h0 : constantCoeff v ≠ 0)
    (c : ℚ) (he : derivative ℚ v = C c*v) : c = 0 := by
  by_contra hc
  obtain ⟨A,hA,ha⟩ := hg
  let S : Set ℚ := {c⁻¹,(constantCoeff v)⁻¹}
  let T := A ⊔ Algebra.adjoin ℤ S
  have sub : S ⊆ T := fun x hx => (show Algebra.adjoin ℤ S ≤ T from le_sup_right)
    (Algebra.subset_adjoin hx)
  have eq (n : ℕ) : (n.factorial : ℚ) * coeff n v = c^n * constantCoeff v := by
    induction n with
    | zero => simp
    | succ n ih =>
      have e := congrArg (coeff n) he
      rw [coeff_derivative,coeff_C_mul] at e
      rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
      linear_combination (n.factorial : ℚ)*e+c*ih
  apply missing_inverse T (hA.sup (Subalgebra.fg_def.mpr ⟨S,by simp [S],rfl⟩))
  intro n
  have hfac : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have h := T.mul_mem (T.mul_mem (T.natCast_mem n.factorial)
    ((show A ≤ T from le_sup_left) (ha (n+1))))
    (T.mul_mem (T.pow_mem (show c⁻¹ ∈ T from sub (by simp [S])) (n+1))
      (show (constantCoeff v)⁻¹ ∈ T from sub (by simp [S])))
  convert h using 1
  have e := eq (n+1)
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ] at e
  rw [inv_pow]
  field_simp
  linear_combination -e

lemma no_extra {u : PowerSeries ℚ} (hg : Good u) (h0 : constantCoeff u ≠ 0)
    (r c : ℚ) (he : derivative ℚ u * lin 1 = u * (C r + C c * lin 1)) :
    c = 0 := by
  let x := lin 1
  have hx : constantCoeff x = 1 := by simp [x,lin]
  have dx : derivative ℚ x = 1 := by simp [x,lin]
  have hh := PowerSeries.mul_inv_cancel x (by simp [hx])
  let L := x⁻¹
  have hd : derivative ℚ u = u * (C r * L + C c) := by
    change derivative ℚ u * x = u * (C r + C c * x) at he
    rw [← mul_one (derivative ℚ u),← hh,← mul_assoc,he,mul_assoc,add_mul,
      mul_assoc (C c),hh,mul_one]
  have hl : derivative ℚ L = L * (-L) := by
    dsimp only [L]
    rw [Derivation.leibniz_of_mul_eq_one _ (PowerSeries.inv_mul_cancel x (by simp [hx])),
      smul_eq_mul,dx]
    ring
  have aux (v w : PowerSeries ℚ) (hv : derivative ℚ v = v*w) (n : ℕ) :
      derivative ℚ (v^n) = v^n * (n*w) := by
    cases n with
    | zero => simp
    | succ n =>
      rw [derivative_pow,Nat.succ_sub_one,hv,pow_succ]; ring
  let m := r.num.toNat
  let n := (-r.num).toNat
  let v := u^r.den * x^n * L^m
  have hv : Good v := by
    obtain ⟨S,hS⟩ := good_algebra
    have gx : Good x := by
      refine ⟨⊥,Subalgebra.fg_bot,fun k => ?_⟩
      simp only [x, lin,map_add,coeff_C,coeff_X]; apply Subalgebra.add_mem <;> split <;> simp
    exact (hS v).mp (S.mul_mem (S.mul_mem (S.pow_mem ((hS u).mpr hg) _)
      (S.pow_mem ((hS x).mpr gx) _)) (S.pow_mem ((hS L).mpr (fg_inv gx)) _))
  have hv0 : constantCoeff v ≠ 0 := by
    simp [v,L,hx,constantCoeff_inv,h0]
  have hx' : derivative ℚ x = x * L := dx.trans hh.symm
  have e : derivative ℚ v = C (r.den*c) * v := by
    have hr : (r.den : PowerSeries ℚ) * C r = (m : PowerSeries ℚ)-n := by
      rw [← map_natCast C,← map_mul,mul_comm,Rat.mul_den_eq_num,map_intCast]
      rw [← Int.cast_natCast,← Int.cast_natCast (R := PowerSeries ℚ) n,← Int.cast_sub,Int.toNat_sub_toNat_neg]
    dsimp only [v]
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
      aux u _ hd,aux x _ hx',aux L _ hl,map_mul,map_natCast]
    linear_combination u^r.den*x^n*L^m*L*hr
  exact (mul_eq_zero.mp (no_exp hv hv0 _ e)).resolve_left (by exact_mod_cast r.den_ne_zero)
end BinomialIntegral

/- # Differential of the inverse ratio -/
namespace BinomialIntegral
open PowerSeries

lemma inv_eq (s V : PowerSeries ℚ) (α β c d : ℚ)
    (hi : derivative ℚ s * (lin 1 * (C α * lin 1 + C β)) * V = 1)
    (hd : derivative ℚ V = V^2 * (C c * lin 1 + C d) * derivative ℚ s) :
    let u := derivative ℚ s
    derivative ℚ u * (lin 1 * (C α * lin 1 + C β)) =
      u * (-(C α * lin 1 + C β + C α * lin 1 + (C c * lin 1 + C d))) := by
  let u := derivative ℚ s
  let H := C α * lin 1 + C β
  let J := C c * lin 1 + C d
  have hx : derivative ℚ (lin 1) = 1 := by simp [lin]
  have dh : derivative ℚ H = C α := by
    unfold H
    rw [map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,hx,derivative_C,derivative_C]
    ring
  change u * (lin 1 * H) * V = 1 at hi
  change derivative ℚ V = V^2 * J * u at hd
  have he := congrArg (derivative ℚ) hi
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
    Derivation.leibniz,smul_eq_mul,smul_eq_mul,hx,dh,hd,
    show derivative ℚ 1 = 0 by simp] at he
  have hn : V ≠ 0 := by intro h;rw [h,mul_zero] at hi; exact zero_ne_one hi
  apply mul_right_cancel₀ hn
  change derivative ℚ u * (lin 1 * H) * V = u * (-(H+C α*lin 1+J)) * V
  linear_combination he - u*V*J*hi

lemma split_eq (s : PowerSeries ℚ) (α β c d : ℚ) (hb : β ≠ 0) (ha : α+β ≠ 0)
    (hg : Good s) (h0 : constantCoeff (derivative ℚ s) ≠ 0)
    (he : let u := derivative ℚ s
          derivative ℚ u * (lin 1 * (C α * lin 1 + C β)) =
          u * (-(C α * lin 1 + C β + C α * lin 1 + (C c * lin 1 + C d)))) :
    Alg s ∧ Alg (derivative ℚ s) := by
  let u := derivative ℚ s
  change derivative ℚ u * _ = u * _ at he
  by_cases hα : α = 0
  · subst α
    let r := -1-d/β
    let t := -c/β
    have er : β*r = -(β+d) := by unfold r;field_simp;ring
    have et : β*t = -c := by unfold t;field_simp
    have eq : derivative ℚ u * lin 1 = u * (C r + C t * lin 1) := by
      apply mul_left_cancel₀ (show C β ≠ (0 : PowerSeries ℚ) by simpa using hb)
      have er' := congrArg (C (R := ℚ)) er
      have et' := congrArg (C (R := ℚ)) et
      simp only [map_mul,map_neg,map_add] at er' et'
      rw [map_zero] at he
      linear_combination he - u * er' - u * lin 1 * et'
    have ez := no_extra hg.deriv h0 r t eq
    rw [ez,map_zero,zero_mul,add_zero] at eq
    have hf : Form 1 2 r 0 u := by
      unfold Form
      rw [map_zero,zero_mul,add_zero]
      linear_combination lin 2 * eq
    exact ⟨algebraic_integral hg one_ne_zero (by norm_num) (by norm_num) h0 hf,
      hf.alg one_ne_zero (by norm_num)⟩
  let b := 1 + β/α
  let r := -1-d/β
  let t := -1-c/α+d/β
  have hbn : b ≠ 0 := by
    unfold b; rw [← div_self hα,← add_div]; exact div_ne_zero ha hα
  have hba : b ≠ 1 := by
    unfold b; exact ne_of_apply_ne (fun x : ℚ => x-1) (by simpa using div_ne_zero hb hα)
  have hlin : C α * lin b = C α * lin 1 + C β := by
    have hq : α*b = α+β := by unfold b;field_simp
    simp only [lin,mul_add,← map_mul,hq,map_add,mul_one]
    ring
  have he1 : α*(r+t) = -(α+α+c) := by unfold r t;field_simp;ring
  have he2 : β*r = -(β+d) := by unfold r;field_simp;ring
  have hq : C α * (C r * lin b + C t * lin 1) =
      -(C α * lin 1 + C β + C α * lin 1 + (C c * lin 1 + C d)) := by
    have er := congrArg (C (R := ℚ)) he1
    have et := congrArg (C (R := ℚ)) he2
    simp only [map_mul,map_neg,map_add] at er et
    linear_combination C r * hlin + lin 1 * er + et
  have hf : Form 1 b r t u := by
    unfold Form
    apply mul_left_cancel₀ (show C α ≠ (0 : PowerSeries ℚ) by simpa using hα)
    linear_combination he + derivative ℚ u * lin 1 * hlin - u * hq
  exact ⟨algebraic_integral hg one_ne_zero hbn hba h0 hf,hf.alg one_ne_zero hbn⟩
end BinomialIntegral

/- # Inverting the ratio in two dimensions -/
namespace BinomialIntegral
open PowerSeries ArithmeticIntegration

lemma ratio (z g : PowerSeries ℚ) (α β c d : ℚ)
    (hz : constantCoeff z = 0) (hg : constantCoeff g = 1)
    (hα : α + β ≠ 0) (hβ : β ≠ 0) (h : Good z)
    (dz : derivative ℚ z = (z+1) * (C α * (z+1) + C β) * g)
    (dg : derivative ℚ g = g^2 * (C c * (z+1) + C d)) : Alg z ∧ Alg g := by
  have hv : coeff 1 z ≠ 0 := by
    have e := congrArg constantCoeff dz
    simp only [map_mul,map_add,hg,hz,map_one,constantCoeff_C,zero_add,mul_one,one_mul] at e
    rw [← coeff_zero_eq_constantCoeff,coeff_derivative] at e
    simpa using e.trans_ne hα
  obtain ⟨s,hs,he,he',hgs⟩ := revert_fg z hz hv h
  have hh : HasSubst s := HasSubst.of_constantCoeff_zero hs
  have hh' : HasSubst z := HasSubst.of_constantCoeff_zero hz
  let φ : PowerSeries ℚ →ₐ[ℚ] PowerSeries ℚ := substAlgHom hh
  have ep : ⇑φ = subst s := coe_substAlgHom hh
  have hφ : φ (z+1) = lin 1 := by rw [map_add,map_one,ep,he]; simp [lin]
  have cc (r : ℚ) : φ (C r) = C r := φ.commutes r
  let V := φ g
  have hi : derivative ℚ s * (lin 1 * (C α * lin 1 + C β)) * V = 1 := by
    have e : φ (derivative ℚ z) * derivative ℚ s = 1 := by
      rw [ep,← derivative_subst hh,he,derivative_X]
    rw [dz,map_mul,map_mul,hφ,map_add,map_mul,cc,hφ,cc] at e
    unfold V;linear_combination e
  have hd : derivative ℚ V = V^2 * (C c * lin 1 + C d) * derivative ℚ s := by
    have e : derivative ℚ V = φ (derivative ℚ g) * derivative ℚ s := by
      unfold V; rw [ep,derivative_subst hh]
    rw [e,dg,map_mul,map_pow,map_add,map_mul,cc,hφ,cc]
  have h0 : constantCoeff (derivative ℚ s) ≠ 0 := by
    have e := congrArg constantCoeff hi
    rw [map_mul,map_mul,map_one] at e
    exact left_ne_zero_of_mul (left_ne_zero_of_mul (e.trans_ne one_ne_zero))
  obtain ⟨as',ad⟩ := split_eq s α β c d hβ hα hgs h0 (inv_eq s V α β c d hi hd)
  have az := reversion_algebraic hz he' as'
  have aw := alg_comp hz az hs he ad
  let W := subst z (derivative ℚ s) * ((z+1) * (C α * (z+1) + C β))
  have ai : Alg W :=
    aw.mul ((az.add isAlgebraic_one).mul (((alg_C α).mul (az.add isAlgebraic_one)).add (alg_C β)))
  have ew : W * g = 1 := by
    unfold W
    rw [mul_assoc,← dz,← derivative_subst hh',he',derivative_X]
  let : Invertible W := ⟨g,by rw [mul_comm,ew],ew⟩
  exact ⟨az, IsAlgebraic.invOf ai⟩

lemma distinct (f g : PowerSeries ℚ) (a b c d : ℚ) (hf : constantCoeff f = 1)
    (hg : constantCoeff g = 1) (gf : Good f) (gg : Good g)
    (df : derivative ℚ f = f * (C a * f + C b * g))
    (dg : derivative ℚ g = g * (C c * f + C d * g))
    (hne : a+b ≠ c+d) (hbd : b ≠ d) : Alg f ∧ Alg g := by
  let z := f*g⁻¹-1
  have hz : constantCoeff z = 0 := by simp [z,hf,hg,constantCoeff_inv]
  have eq : f = (z+1)*g := by
    unfold z
    rw [sub_add_cancel,mul_assoc,PowerSeries.inv_mul_cancel g (by simp [hg]),mul_one]
  have gz : Good z := by
    obtain ⟨S,hS⟩ := good_algebra
    exact (hS z).mp (S.sub_mem ((hS _).mpr (fg_mul gf (fg_inv gg))) (one_mem S))
  have dg' : derivative ℚ g = g^2 * (C c * (z+1) + C d) := by rw [dg,eq];ring
  have dz : derivative ℚ z = (z+1) * (C (a-c) * (z+1) + C (b-d)) * g := by
    have e := congrArg (derivative ℚ) eq
    rw [df,eq,Derivation.leibniz,smul_eq_mul,smul_eq_mul,dg',map_add,
      show derivative ℚ 1 = 0 by simp,add_zero] at e
    apply mul_right_cancel₀ (show g ≠ 0 from fun h => by simp [h] at hg)
    rw [map_sub C a c,map_sub C b d]
    linear_combination -e
  obtain ⟨az,ag⟩ := ratio z g (a-c) (b-d) c d hz hg (by intro h;apply hne;linarith)
    (sub_ne_zero.mpr hbd) gz dz dg'
  rw [eq]
  exact ⟨(az.add isAlgebraic_one).mul ag,ag⟩
end BinomialIntegral

/- # The two dimensional system -/
namespace BinomialIntegral
open PowerSeries ArithmeticIntegration

theorem algebraic_pair (f g : PowerSeries ℚ) (a b c d : ℚ) (hf : constantCoeff f = 1)
    (hg : constantCoeff g = 1) (gf : Good f) (gg : Good g)
    (df : derivative ℚ f = f * (C a * f + C b * g))
    (dg : derivative ℚ g = g * (C c * f + C d * g)) : Alg f ∧ Alg g := by
  by_cases h : a+b = c+d
  · have e : f = g := by
      apply sub_eq_zero.mp
      apply RankOne.zero_solution (M := C a * f + C d * g) (by rw [map_sub,hf,hg,sub_self])
      have hc := congrArg (C (R := ℚ)) h
      rw [map_add,map_add] at hc
      rw [map_sub,df,dg]
      linear_combination f*g*hc
    subst g
    have hu : Good (f-1) := by
      obtain ⟨S,hS⟩ := good_algebra
      exact (hS _).mp (S.sub_mem ((hS _).mpr gf) (one_mem S))
    have ha : Alg (f-1) := by
      apply RankOne.rational_autonomous (by rw [map_sub,hf,map_one,sub_self]) hu 1
        (Polynomial.C (a+b) * (Polynomial.X+1)^2) (by simp)
      rw [map_sub,show derivative ℚ 1 = 0 by simp,sub_zero,df,map_one,mul_one,
        map_mul,Polynomial.aeval_C, PowerSeries.algebraMap_eq,map_pow,map_add,map_add,
        Polynomial.aeval_X,map_one,sub_add_cancel]
      ring
    have h' : Alg f := by simpa using ha.add isAlgebraic_one
    exact ⟨h',h'⟩
  by_cases hb : b ≠ d
  · exact distinct f g a b c d hf hg gf gg df dg h hb
  have hca : c ≠ a := by intro he;apply h;rw [he,not_ne_iff.mp hb]
  exact (distinct g f d c b a hg hf gg gf
    (by rw [dg,add_comm]) (by rw [df,add_comm]) (by intro e;apply h;linarith) hca).symm

/-- Every integral solution of the integer convolution recurrence in
dimension two has algebraic coordinate generating functions. -/
theorem algebraic_recurrence_two (A : Fin 2 → Fin 2 → ℤ) (a : Fin 2 → ℕ → ℤ)
    (h0 : ∀ i, a i 0 = 1)
    (he : ∀ i (n : ℕ), ((n : ℤ) + 1) * a i (n + 1) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, a i p.1 * ∑ j, A i j * a j p.2) :
    ∀ i, IsAlgebraic (Polynomial ℚ) (PowerSeries.mk fun n => (a i n : ℚ)) := by
  let y (i : Fin 2) : PowerSeries ℚ := PowerSeries.mk fun n => (a i n : ℚ)
  have hc (i : Fin 2) : constantCoeff (y i) = 1 := by simp [y,h0]
  have hg (i : Fin 2) : Good (y i) := by
    refine ⟨⊥,Subalgebra.fg_bot,fun n => ?_⟩
    dsimp only [y]
    rw [coeff_mk]; exact (⊥ : Subalgebra ℤ ℚ).intCast_mem _
  have hd (i : Fin 2) :
      derivative ℚ (y i) = y i * (C (A i 0 : ℚ) * y 0 + C (A i 1 : ℚ) * y 1) := by
    ext n
    rw [coeff_derivative,coeff_mul,mul_comm]
    simp only [y,coeff_mk,map_add,coeff_C_mul]
    have e := he i n
    simp only [Fin.sum_univ_two] at e
    exact_mod_cast e
  obtain ⟨h,g⟩ := algebraic_pair (y 0) (y 1) _ _ _ _ (hc 0) (hc 1) (hg 0) (hg 1) (hd 0) (hd 1)
  intro i
  fin_cases i
  · exact h
  · exact g

end BinomialIntegral


/- # Separation with nonunit constant coefficient -/
namespace LogCongruences
open PowerSeries
variable {M : Submodule ℤ (PowerSeries ℤ)} {f g : PowerSeries ℤ}

lemma mem_sat (h : f ∈ M) : f ∈ sat M := ⟨1,one_ne_zero,by simpa using h⟩
lemma sat_cancel (c : ℤ) (hc : c ≠ 0) (h : c • f ∈ sat M) : f ∈ sat M := by
  obtain ⟨b,hb,hb'⟩ := h
  exact ⟨b*c,mul_ne_zero hb hc,by rwa [mul_smul]⟩

lemma scale_der (f : PowerSeries ℤ) (r : ℤ) :
    derivative ℤ (rescale r f) = r • rescale r (derivative ℤ f) := by
  ext n
  rw [coeff_derivative,coeff_rescale,map_zsmul,coeff_rescale,coeff_derivative,
    smul_eq_mul,pow_succ]
  ring

lemma scale_exact (r : ℤ) (hr : r ≠ 0) (h : f ∈ exactSpace) : rescale r f ∈ exactSpace := by
  obtain ⟨b,hb,g,hg⟩ := h
  refine ⟨r*b,mul_ne_zero hr hb,rescale r g,?_⟩
  change derivative ℤ _ = _
  rw [scale_der,show derivative ℤ g = _ from hg,map_zsmul,mul_smul]

lemma scale_log (r : ℤ) (hr : r ≠ 0) (hf : constantCoeff f = r)
    (hd : derivative ℤ f = f*g) : rescale r g ∈ logSpace := by
  let u := mk fun n => if n = 0 then 1 else r^(n-1) * coeff n f
  have h0 : constantCoeff u = 1 := by simp [u]
  have e : r • u = rescale r f := by
    ext n
    rw [map_zsmul,coeff_rescale,smul_eq_mul,show u = _ from rfl,coeff_mk]
    cases n with
    | zero => simp [hf]
    | succ n => simp [pow_succ',mul_assoc]
  have du : derivative ℤ u = u * (r • rescale r g) := by
    have h := scale_der f r
    rw [hd,map_mul,← e,map_zsmul] at h
    have eq : r • derivative ℤ u = r • (u * (r • rescale r g)) := by
      rw [h,zsmul_eq_mul,zsmul_eq_mul,zsmul_eq_mul,zsmul_eq_mul]
      ring
    ext n
    have he := congrArg (coeff n) eq
    rw [map_zsmul,map_zsmul,smul_eq_mul,smul_eq_mul] at he
    exact mul_left_cancel₀ hr he
  exact ⟨r,hr,log_mem h0 du⟩

lemma scale_unit_log (r : ℤ) (hr : r ≠ 0) (hf : constantCoeff f = 1)
    (hd : derivative ℤ f = f*g) : rescale r g ∈ logSpace := by
  apply scale_log (f := r • f) _ hr
  · rw [map_zsmul,hf,smul_eq_mul,mul_one]
  · rw [map_zsmul,hd,zsmul_eq_mul,zsmul_eq_mul,mul_assoc]

lemma scale_zero (r : ℤ) (hr : r ≠ 0) (h : f ∈ exactSpace)
    (hl : rescale r f ∈ logSpace) : f = 0 := by
  have e := separate _ hl (scale_exact r hr h)
  ext n
  have he := congrArg (coeff n) e
  rw [coeff_rescale,map_zero] at he
  rw [map_zero]
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hr)
end LogCongruences

/- # Consecutive integral exponents differ by an exact form -/
namespace LogCongruences
open PowerSeries

lemma logs_affine (f g B H : PowerSeries ℤ) (a b : ℤ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hr : a+b ≠ 0)
    (hf : constantCoeff f = 1) (hg : constantCoeff g = 1)
    (df : derivative ℤ f = f*(B+H)) (dg : derivative ℤ g = g*B)
    (hH : H = a • f + b • g) :
    rescale (a+b) B ∈ logSpace ∧ rescale (a+b) f ∈ logSpace ∧
      rescale (a+b) g ∈ logSpace := by
  have e : derivative ℤ H = H*(B+a • f) := by
    rw [hH,map_add,map_zsmul,map_zsmul,df,dg,hH]
    simp only [zsmul_eq_mul];ring
  have he : constantCoeff H = a+b := by
    rw [hH,map_add,map_zsmul,map_zsmul,hf,hg,smul_eq_mul,smul_eq_mul,mul_one,mul_one]
  have lB := scale_unit_log _ hr hg dg
  have lbf := scale_log _ hr he e
  have lbg := scale_unit_log _ hr hf df
  rw [map_add,map_zsmul] at lbf
  rw [hH,← add_assoc,map_add,map_add,map_zsmul,map_zsmul] at lbg
  exact ⟨lB,sat_cancel a ha ((logSpace.add_mem_iff_right lB).mp lbf),
    sat_cancel b hb ((logSpace.add_mem_iff_right lbf).mp lbg)⟩

lemma step_down (u v y B H : PowerSeries ℤ) (n : ℕ) (hn : n ≠ 0)
    (hu : constantCoeff u = 1) (hv : constantCoeff v = 1)
    (hy : constantCoeff y = 1) (du : derivative ℤ u = u*(B+H)) (dv : derivative ℤ v = v*B)
    (dy : derivative ℤ y = y * (B+((n : ℤ)+1) • H))
    (a b : ℤ) (hH : H = a • u + b • v) :
    ∃ z : PowerSeries ℤ, constantCoeff z = 1 ∧ derivative ℤ z = z * (B+(n : ℤ) • H) ∧
      (a • y+b • z) ∈ exactSpace := by
  have un := isUnit_iff_constantCoeff.mpr (by simp [hu] : IsUnit (constantCoeff u))
  obtain ⟨w,hw⟩ := un.exists_right_inv
  let q := y*w
  have eq : u*q = y := by dsimp [q];rw [mul_left_comm,hw,mul_one]
  have hq : constantCoeff q = 1 := by
    have e := congrArg constantCoeff eq
    rwa [map_mul,hu,one_mul,hy] at e
  have dq : derivative ℤ q = q * ((n : ℤ) • H) := by
    have e := congrArg (derivative ℤ) eq
    rw [Derivation.leibniz,du,dy,← eq,smul_eq_mul,smul_eq_mul,add_smul,one_smul] at e
    apply un.mul_left_cancel
    linear_combination e
  refine ⟨v*q,by rw [map_mul,hv,hq,one_mul],?_,(n : ℤ),by exact_mod_cast hn,q,?_⟩
  · rw [Derivation.leibniz,dv,dq,smul_eq_mul,smul_eq_mul]
    ring
  · change derivative ℤ q = _
    rw [dq,hH,← eq]
    simp only [zsmul_eq_mul];ring

end LogCongruences

/- # Eliminate the Laurent terms modulo exact differentials -/
namespace LogCongruences
open PowerSeries

lemma nonnegative (M : Submodule ℤ (PowerSeries ℤ))
    (u v B H : PowerSeries ℤ) (a b : ℤ) (ha : a ≠ 0)
    (hu : constantCoeff u = 1) (hv : constantCoeff v = 1)
    (du : derivative ℤ u = u*(B+H)) (dv : derivative ℤ v = v*B)
    (hH : H = a • u + b • v)
    (mu : u ∈ M) (mv : v ∈ M) (me : exactSpace ≤ M)
    (n : ℕ) (y : PowerSeries ℤ)
    (hy : constantCoeff y = 1) (dy : derivative ℤ y = y * (B+(n : ℤ) • H)) :
    y ∈ sat M := by
  induction n generalizing y with
  | zero =>
    have e := equal_log (by simpa using dy : derivative ℤ y = y*B) dv (hy.trans hv.symm)
    rw [e];exact mem_sat mv
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      have e := equal_log (by simpa using dy : derivative ℤ y = y*(B+H)) du (hy.trans hu.symm)
      rw [e];exact mem_sat mu
    rw [Nat.cast_succ] at dy
    obtain ⟨z,hz,dz,he⟩ := step_down u v y B H n hn hu hv hy du dv dy a b hH
    have h := (sat M).smul_mem b (ih z hz dz)
    exact sat_cancel a ha (((sat M).add_mem_iff_left h).mp (mem_sat (me he)))

lemma affine_mem (M : Submodule ℤ (PowerSeries ℤ))
    (u v B H : PowerSeries ℤ) (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hu : constantCoeff u = 1) (hv : constantCoeff v = 1)
    (du : derivative ℤ u = u*(B+H)) (dv : derivative ℤ v = v*B)
    (hH : H = a • u + b • v)
    (mu : u ∈ M) (mv : v ∈ M) (me : exactSpace ≤ M)
    (t : ℤ) (y : PowerSeries ℤ)
    (hy : constantCoeff y = 1) (dy : derivative ℤ y = y * (B+t • H)) :
    y ∈ sat M := by
  by_cases ht : 0 ≤ t
  · apply nonnegative M u v B H a b ha hu hv du dv hH mu mv me t.toNat y hy
    rwa [Int.toNat_of_nonneg ht]
  apply nonnegative M v u (B+H) (-H) (-b) (-a) (neg_ne_zero.mpr hb)
    hv hu (by simpa using dv) du _ mv mu me (1-t).toNat y hy
  · rw [Int.toNat_of_nonneg (by omega),smul_neg,sub_smul,one_smul,dy]
    ring
  · rw [hH,neg_smul,neg_smul,neg_add_rev]

lemma resolve (u v B : PowerSeries ℤ) (r : ℤ) (hr : r ≠ 0)
    (hB : rescale r B ∈ logSpace) (hu : rescale r u ∈ logSpace)
    (hv : rescale r v ∈ logSpace)
    (hm : B ∈ sat (Submodule.span ℤ {u,v} ⊔ exactSpace)) :
    ∃ c d e : ℤ, c ≠ 0 ∧ c • B = d • u+e • v := by
  obtain ⟨c,hc,h⟩ := hm
  obtain ⟨w,hw,z,hz,he⟩ := Submodule.mem_sup.mp h
  obtain ⟨d,e,rfl⟩ := Submodule.mem_span_pair.mp hw
  refine ⟨c,d,e,hc,?_⟩
  apply sub_eq_zero.mp
  apply scale_zero r hr
  · rw [← he,add_sub_cancel_left]; exact hz
  · rw [map_sub,map_add,map_zsmul,map_zsmul,map_zsmul]
    exact logSpace.sub_mem (logSpace.smul_mem _ hB)
      (logSpace.add_mem (logSpace.smul_mem _ hu) (logSpace.smul_mem _ hv))

end LogCongruences

/- # Reconstruct all coordinates algebraically from the pair -/
namespace LogCongruences
open PowerSeries BinomialIntegral

lemma log_power (u M : PowerSeries ℤ) (du : derivative ℤ u = u * M) (n : ℕ) :
    derivative ℤ (u^n) = u^n * ((n : ℤ) • M) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_pow,Nat.succ_sub_one,du,pow_succ,zsmul_eq_mul]
    push_cast; ring

lemma affine_powers (u v B H y : PowerSeries ℤ)
    (hu : constantCoeff u = 1) (hv : constantCoeff v = 1)
    (du : derivative ℤ u = u*(B+H)) (dv : derivative ℤ v = v*B)
    (t : ℤ) (hy : constantCoeff y = 1) (dy : derivative ℤ y = y * (B+t • H)) :
    y * (u^(-t).toNat * v^t.toNat) = v * (u^t.toNat * v^(-t).toNat) := by
  let m := (-t).toNat
  let n := t.toNat
  have ht : t = (n : ℤ) - (m : ℤ) := by dsimp [m,n];omega
  refine equal_log (h := B + (n : ℤ) • (B+H) + (m : ℤ) • B) ?_ ?_ (by simp [hu,hv,hy])
  · change derivative ℤ (y * (u^m*v^n)) = y * (u^m*v^n) * _
    rw [Derivation.leibniz,Derivation.leibniz,dy,log_power u _ du,
      log_power v _ dv,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul]
    rw [ht,sub_smul]
    simp only [zsmul_eq_mul];ring
  · change derivative ℤ (v * (u^n*v^m)) = v * (u^n*v^m) * _
    rw [Derivation.leibniz,Derivation.leibniz,dv,log_power u _ du,
      log_power v _ dv,smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul]
    simp only [zsmul_eq_mul];ring

lemma map_const (u : PowerSeries ℤ) (h : constantCoeff u = 1) :
    constantCoeff (map (Int.castRingHom ℚ) u) = 1 := by
  rw [← coeff_zero_eq_constantCoeff,coeff_map,coeff_zero_eq_constantCoeff,h,map_one]

lemma map_good (u : PowerSeries ℤ) : Good (map (Int.castRingHom ℚ) u) := by
  refine ⟨⊥,Subalgebra.fg_bot,fun n => ?_⟩
  rw [coeff_map]
  exact (⊥ : Subalgebra ℤ ℚ).intCast_mem _

lemma map_der (u : PowerSeries ℤ) :
    derivative ℚ (map (Int.castRingHom ℚ) u) =
      map (Int.castRingHom ℚ) (derivative ℤ u) := by
  ext n
  rw [coeff_derivative,coeff_map,coeff_map,coeff_derivative,map_mul,map_add,map_natCast,map_one]

lemma affine_transfer (u v B H y : PowerSeries ℤ)
    (hu : constantCoeff u = 1) (hv : constantCoeff v = 1)
    (du : derivative ℤ u = u*(B+H)) (dv : derivative ℤ v = v*B)
    (t : ℤ) (hy : constantCoeff y = 1) (dy : derivative ℤ y = y * (B+t • H))
    (au : Alg (map (Int.castRingHom ℚ) u)) (av : Alg (map (Int.castRingHom ℚ) v)) :
    Alg (map (Int.castRingHom ℚ) y) := by
  let ψ := map (Int.castRingHom ℚ)
  have e := congrArg ψ (affine_powers u v B H y hu hv du dv t hy dy)
  simp only [map_mul,map_pow] at e
  have hu' : constantCoeff (ψ u) = 1 := map_const u hu
  have hv' : constantCoeff (ψ v) = 1 := map_const v hv
  let W := ψ u^(-t).toNat * ψ v^t.toNat
  have hw : Alg W := (au.pow _).mul (av.pow _)
  have h0 : constantCoeff W ≠ 0 := by simp [W,hu',hv']
  have hh := (av.mul ((au.pow t.toNat).mul (av.pow (-t).toNat))).mul (alg_inv hw h0)
  change Alg (ψ v * (ψ u^t.toNat * ψ v^(-t).toNat) * W⁻¹) at hh
  rw [← e,mul_assoc,PowerSeries.mul_inv_cancel W h0,mul_one] at hh
  exact hh

end LogCongruences

/- # Two-coordinate projection -/
namespace LogCongruences
open PowerSeries BinomialIntegral Submodule

lemma combo (B u v : PowerSeries ℤ) (c d e : ℤ) (hc : c ≠ 0) (h : c • B = d • u+e • v) :
    let ψ := map (Int.castRingHom ℚ)
    ψ B = C ((d : ℚ)/c) * ψ u + C ((e : ℚ)/c) * ψ v := by
  intro ψ
  have he := congrArg ψ h
  rw [map_zsmul,map_add,map_zsmul,map_zsmul,zsmul_eq_mul,zsmul_eq_mul,zsmul_eq_mul] at he
  have hC : C (c : ℚ) ≠ 0 := by
    intro h0
    have ht := congrArg constantCoeff h0
    rw [constantCoeff_C,map_zero] at ht
    exact hc (by exact_mod_cast ht)
  apply mul_left_cancel₀ hC
  have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc
  rw [mul_add,← mul_assoc,← mul_assoc,← map_mul,← map_mul,
    mul_div_cancel₀ _ hc',mul_div_cancel₀ _ hc']
  simpa using he

theorem affine_system {ι : Type} [Fintype ι] (y : ι → PowerSeries ℤ)
    (u v B H : PowerSeries ℤ) (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (hr : a+b ≠ 0)
    (hu : constantCoeff u = 1) (hv : constantCoeff v = 1)
    (du : derivative ℤ u = u*(B+H)) (dv : derivative ℤ v = v*B)
    (hH : H = a • u + b • v)
    (w t : ι → ℤ) (hB : B = ∑ j, w j • y j)
    (hy : ∀ i, constantCoeff (y i) = 1)
    (dy : ∀ i, derivative ℤ (y i) = y i * (B+t i • H)) :
    ∀ i, IsAlgebraic (Polynomial ℚ) (map (Int.castRingHom ℚ) (y i)) := by
  let M := span ℤ {u,v} ⊔ exactSpace
  have mu : u ∈ M := (le_sup_left : span ℤ {u,v} ≤ M) (subset_span (by simp))
  have mv : v ∈ M := (le_sup_left : span ℤ {u,v} ≤ M) (subset_span (by simp))
  have mem : B ∈ sat M := by
    rw [hB]
    exact (sat M).sum_mem fun j _ => (sat M).smul_mem _
      (affine_mem M u v B H a b ha hb hu hv du dv hH mu mv le_sup_right (t j) _ (hy j) (dy j))
  obtain ⟨lB,lu,lv⟩ := logs_affine u v B H a b ha hb hr hu hv du dv hH
  obtain ⟨c,d,e,hc,he⟩ := resolve u v B _ hr lB lu lv mem
  have he' : c • (B+H) = (d+c*a) • u + (e+c*b) • v := by
    rw [smul_add,he,hH,smul_add,add_smul,add_smul,mul_smul,mul_smul]
    abel
  obtain ⟨au,av⟩ := algebraic_pair _ _ _ _ _ _ (map_const u hu) (map_const v hv)
    (map_good u) (map_good v)
    (by rw [map_der,du,map_mul,combo _ _ _ _ _ _ hc he'])
    (by rw [map_der,dv,map_mul,combo _ _ _ _ _ _ hc he])
  exact fun i => affine_transfer u v B H _ hu hv du dv (t i) (hy i) (dy i) au av
end LogCongruences

/- # An affine line of rows parallel to a coordinate plane -/
namespace LogCongruences
open PowerSeries
variable {ι : Type} [Fintype ι]

/-- A matrix may have arbitrarily many distinct rows. Two distinguished
rows have difference supported on their two indices, and the remaining
rows are integral affine combinations of those two. -/
theorem affine_algebraic (A : ι → ι → ℤ) (z : ι → ℕ → ℤ)
    (h0 : ∀ i, z i 0 = 1)
    (he : ∀ i (n : ℕ), ((n : ℤ) + 1) * z i (n + 1) =
      ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, z i q.1 * ∑ j, A i j * z j q.2)
    (k l : ι) (hkl : k ≠ l)
    (hs : ∀ j, j ≠ k → j ≠ l → A k j = A l j)
    (t : ι → ℤ) (ht : ∀ i j, A i j = A l j + t i * (A k j - A l j)) :
    ∀ i, IsAlgebraic (Polynomial ℚ) (mk fun n => (z i n : ℚ)) := by
  classical
  let a := A k k - A l k
  let b := A k l - A l l
  by_cases ha : a = 0
  · apply one_column_algebraic A l _ z h0 he
    intro i j hj
    have e : A k j = A l j := by
      by_cases h : j = k
      · subst j; exact sub_eq_zero.mp ha
      · exact hs j h hj
    rw [ht,e,sub_self,mul_zero,add_zero]
  by_cases hb : b = 0
  · apply one_column_algebraic A k _ z h0 he
    intro i j hj
    have e : A k j = A l j := by
      by_cases h : j = l
      · subst j; exact sub_eq_zero.mp hb
      · exact hs j hj h
    rw [ht,e,sub_self,mul_zero,add_zero]
  let y i := mk (z i)
  let B := ∑ j, A l j • y j
  let H := a • y k + b • y l
  have e : ∑ j, (A k j - A l j) • y j = H := by
    rw [← Finset.sum_subset (Finset.subset_univ {k,l})]
    · rw [Finset.sum_pair hkl]
    intro j _ hj
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hj
    rw [hs j hj.1 hj.2,sub_self,zero_smul]
  obtain ⟨hy,hd⟩ := (orbit_iff A z).mp ⟨h0,he⟩
  have dy (i) : derivative ℤ (y i) = y i * (B + t i • H) := by
    have h : ∑ j, A i j • y j = B + t i • H := by
      rw [← e,Finset.smul_sum]
      unfold B
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [ht i j,add_smul,mul_smul]
    exact (hd i).trans (congrArg (y i * ·) h)
  have du : derivative ℤ (y k) = y k * (B+H) := by
    rw [← e];simp only [sub_smul,Finset.sum_sub_distrib,B,add_sub_cancel]
    exact hd k
  have dv : derivative ℤ (y l) = y l * B := hd l
  have hu : constantCoeff (y k) = 1 := hy k
  have hv : constantCoeff (y l) = 1 := hy l
  intro i
  have eq : mk (fun n => (z i n : ℚ)) = map (Int.castRingHom ℚ) (y i) := by
    ext n;rw [coeff_mk,coeff_map];simp [y]
  rw [eq]
  by_cases hr : a+b = 0
  · have hb' : b = -a := by omega
    have he' : H = a • (y k - y l) := by
      unfold H
      rw [hb',neg_smul,smul_sub,sub_eq_add_neg]
    have eu : y k = y l := by
      apply sub_eq_zero.mp
      refine equal_log (h := B + a • y k) ?_ (by simp) (by rw [map_sub,hu,hv,sub_self,map_zero])
      rw [map_sub,du,dv,he',zsmul_eq_mul,zsmul_eq_mul]
      ring
    have hz : H = 0 := by rw [he',eu,sub_self,smul_zero]
    have ey (j) : y j = y l := equal_log (by simpa [hz] using dy j) dv ((hy j).trans hv.symm)
    have hB : B = (∑ j, A l j) • y l := by
      unfold B;rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun j _ => by rw [ey j]
    rw [hB] at dv
    rw [ey i]
    exact binomial_algebraic _ _ _ _ hv hv dv dv
  exact affine_system y _ _ _ _ a b ha hb hr hu hv du dv rfl (A l) t rfl hy dy i
end LogCongruences
