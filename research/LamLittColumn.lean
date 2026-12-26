import Mathlib

/-!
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
