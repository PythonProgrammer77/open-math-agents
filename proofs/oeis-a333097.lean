import OMAStatements.S_oeis_a333097
import Mathlib

/-!
# Cubic supercongruences for the Catalan partial sums A333097

Credit: @PythonProgrammer77. Source: https://oeis.org/A333097.
The change of variable for the Catalan generating function also appears in
https://github.com/rbajaj5/a183068-supercongruence/blob/main/related-results/TaylorTruncationCoefficientReduction.md .

Earlier positive-slope proofs appear in project PR #121280 and the merged
A333095 proof. The parameterized binomial congruence below extends to every
signed slope using integer binomial polynomials and a common factorial.

The period-three kernel Q=(1-X²)/(1+X+X²) gives the Catalan binomial sum.
For p≥5 put E=((1+X)^p-1-X^p)/p. The denominator of Q divides E.
The polynomial Q E^h is antisymmetric under coefficient reversal about
ph/2. Pairing indices pi and p(h-i) produces an alternating product of
falling factorials divisible by the cube of the base index. Legendre's
factorial valuation estimate supplies the other three powers of p.
-/

namespace OMA.CatalanArithmetic

open Finset OMA.S_oeis_a333097

def weight (j : ℕ) : ℤ :=
  if j=0 then 1 else if 3 ∣ j then 2 else -1

def framed (b M : ℕ) : ℤ :=
  ∑ i ∈ range (M+1), weight (M-i) * (((b*M+M)).choose i : ℤ)

/-- An integral coefficient in the h=i+j binomial block. -/
private def block (b M i j : ℕ) : ℕ :=
  if i ≤ M ∧ j ≤ b*M then
    ((b*M+M)).choose (i+j) * ((b*M+M)-(i+j)).choose (M-i)
  else 0

private theorem factorial_block (b M i j : ℕ) :
    (i+j).factorial * block b M i j =
    ((b*M+M)).choose M * M.descFactorial i * (b*M).descFactorial j := by
  by_cases h : i ≤ M ∧ j ≤ b*M
  · obtain ⟨hi,hj⟩ := h
    rw [block, if_pos ⟨hi,hj⟩]
    have hs : i+j ≤ (b*M+M) := by omega
    have hmi : M-i ≤ (b*M+M)-(i+j) := by omega
    have e₁ := Nat.choose_mul_factorial_mul_factorial hs
    have e₂ := Nat.choose_mul_factorial_mul_factorial hmi
    rw [show (b*M+M)-(i+j)-(M-i)=b*M-j by omega] at e₂
    have e₃ := Nat.choose_mul_factorial_mul_factorial (show M ≤ (b*M+M) by omega)
    rw [show (b*M+M)-M=b*M by omega] at e₃
    have e₄ := Nat.factorial_mul_descFactorial hi
    have e₅ := Nat.factorial_mul_descFactorial hj
    apply Nat.eq_of_mul_eq_mul_right (show 0 < (M-i).factorial*(b*M-j).factorial by positivity)
    calc
      _ = (((b*M+M)).choose (i+j) * (i+j).factorial) *
          (((b*M+M)-(i+j)).choose (M-i) * (M-i).factorial * (b*M-j).factorial) := by ring
      _ = ((b*M+M)).factorial := by rw [e₂,e₁]
      _ = (((b*M+M)).choose M) * ((M-i).factorial*M.descFactorial i) *
          ((b*M-j).factorial*(b*M).descFactorial j) := by rw [e₄,e₅,e₃]
      _ = _ := by ring
  · rw [block, if_neg h]
    push Not at h
    by_cases hi : i ≤ M
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (h hi)]; simp
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : M < i)]; simp

/-- Linear coefficient of (X)_(t+1). -/
private def lin : ℕ → ℤ
  | 0 => 1
  | t+1 => -(t+1 : ℕ) * lin t

private theorem fall_linear (x : ℤ) (t : ℕ) : ∃ z : ℤ,
    (descPochhammer ℤ (t+1)).eval x = x * (lin t + x*z) := by
  induction t with
  | zero => exact ⟨0,by simp [lin]⟩
  | succ t ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨lin t+z*x-z*(t+1),?_⟩
    rw [descPochhammer_succ_eval,hz]
    simp only [lin, Nat.cast_add, Nat.cast_one]
    ring

theorem alternating_cube (x b : ℤ) (i j : ℕ) (hi : 0 < i) (hj : 0 < j) :
    x^3 ∣ (descPochhammer ℤ i).eval x * (descPochhammer ℤ j).eval (b*x) -
      (descPochhammer ℤ j).eval x * (descPochhammer ℤ i).eval (b*x) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  obtain ⟨u,hu⟩ := fall_linear x i
  obtain ⟨v,hv⟩ := fall_linear x j
  obtain ⟨s,hs⟩ := fall_linear (b*x) i
  obtain ⟨t,ht⟩ := fall_linear (b*x) j
  rw [hu,hv,hs,ht]
  refine ⟨b*(u*lin j-v*lin i)+b^2*(lin i*t-lin j*s)+b^2*x*(u*t-v*s),?_⟩
  ring

private theorem block_cube (b M i j : ℕ) (hi : 0 < i) (hj : 0 < j) :
    (M:ℤ)^3 ∣ ((i+j).factorial:ℤ) * ((block b M i j:ℤ)-block b M j i) := by
  have e₁ := congrArg (fun n : ℕ => (n:ℤ)) (factorial_block b M i j)
  have e₂ := congrArg (fun n : ℕ => (n:ℤ)) (factorial_block b M j i)
  push_cast at e₁ e₂
  rw [Nat.add_comm j i] at e₂
  have hc := alternating_cube (M:ℤ) (b:ℤ) i j hi hj
  rw [show (b:ℤ)*M = ((b*M:ℕ):ℤ) by push_cast; rfl] at hc
  simp only [descPochhammer_eval_eq_descFactorial] at hc
  rw [mul_sub,e₁,e₂]
  simpa only [mul_sub,mul_assoc] using (dvd_mul_of_dvd_right hc ((((b*M+M)).choose M : ℕ):ℤ))

theorem factorial_cost (p h : ℕ) [Fact p.Prime] (hp : 5 ≤ p) (hh : 3 ≤ h) :
    padicValNat p h.factorial + 3 ≤ h := by
  have h₁ := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (show h ≠ 0 by omega)
  have h₂ := Nat.mul_le_mul_right (padicValNat p h.factorial) (show 4 ≤ p-1 by omega)
  omega

private theorem remove_factorial {p h q : ℕ} [hp : Fact p.Prime] (h5 : 5 ≤ p)
    (hh : 3 ≤ h) (B : ℤ) (hc : (p:ℤ)^(3*q) ∣ (h.factorial:ℤ)*B) :
    (p:ℤ)^(3*(q+1)) ∣ (p:ℤ)^h*B := by
  by_cases hb : B=0
  · simp [hb]
  have hn : B.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hb
  have hf : h.factorial ≠ 0 := Nat.factorial_ne_zero h
  have hpn : p ≠ 0 := hp.out.ne_zero
  have da : p^(3*q) ∣ h.factorial*B.natAbs := by
    have t := Int.natAbs_dvd_natAbs.mpr hc
    simpa [Int.natAbs_mul, Int.natAbs_pow] using t
  have va := (padicValNat_dvd_iff_le (p:=p) (mul_ne_zero hf hn)).mp da
  rw [padicValNat.mul hf hn] at va
  have cost := factorial_cost p h h5 hh
  apply Int.natAbs_dvd_natAbs.mp
  simp only [Int.natAbs_mul, Int.natAbs_pow]
  change p^(3*(q+1)) ∣ p^h * B.natAbs
  apply (padicValNat_dvd_iff_le (p:=p) (mul_ne_zero (pow_ne_zero _ hpn) hn)).mpr
  rw [padicValNat.mul (pow_ne_zero _ hpn) hn,padicValNat.prime_pow]
  omega

/-- Lagrange change of variables y=C(x)-1 in the Catalan partial sum. -/
def CatalanIdentity : Prop := ∀ N : ℕ, 0 < N → a N = (framed 6 N : ℚ)

/-- Coefficient expansion with opposite locations paired. For h=i+j, the
integer multiplier is [y^(pi)]Q(y)(((1+y)^p-1-y^p)/p)^h. -/
def BinomialExpansion (b : ℕ) : Prop := ∀ p M : ℕ, p.Prime → 5 ≤ p → 0 < M → ∃ c : ℕ × ℕ → ℤ,
  framed b (p*M) - framed b M =
    ∑ h ∈ range ((b*M+M)+1), ∑ i ∈ (range (h+1)).filter (fun i => 0 < i ∧ i < h-i),
      c (h,i) * ((p:ℤ)^h * ((block b M i (h-i):ℤ)-block b M (h-i) i))

theorem raw_cubic (b : ℕ) (expansion : BinomialExpansion b) (p n q : ℕ)
    (hp : p.Prime) (h5 : 5 ≤ p) (hn : 0 < n) :
    (p:ℤ)^(3*(q+1)) ∣ framed b (p*(n*p^q)) - framed b (n*p^q) := by
  let M := n*p^q
  have hm : 0 < M := Nat.mul_pos hn (pow_pos hp.pos _)
  obtain ⟨c,hs⟩ := expansion p M hp h5 hm
  haveI : Fact p.Prime := ⟨hp⟩
  rw [hs]
  apply Finset.dvd_sum
  intro h _
  apply Finset.dvd_sum
  intro i hi
  obtain ⟨_,hi',hij⟩ := Finset.mem_filter.mp hi
  have hj : 0 < h-i := by omega
  have he : i+(h-i)=h := by omega
  apply dvd_mul_of_dvd_right
  apply remove_factorial h5 (by omega) _
  have hc := block_cube b M i (h-i) hi' hj
  rw [he] at hc
  apply Dvd.dvd.trans _ hc
  refine ⟨(n:ℤ)^3,?_⟩
  dsimp [M]
  push_cast
  ring

theorem cubic_of_identities : CatalanIdentity → BinomialExpansion 6 → type_of% @OMA.S_oeis_a333097.main := by
  intro transform expansion p n k hp h5 hn hk
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let M := n*p^q
  have hm : 0 < M := Nat.mul_pos hn (pow_pos hp.pos _)
  have e : n*p^(q+1)=p*M := by dsimp [M]; ring
  rw [e,show q.succ-1=q by omega,transform _ (Nat.mul_pos hp.pos hm),transform M hm]
  obtain ⟨t,ht⟩ := raw_cubic 6 expansion p n q hp h5 hn
  exact ⟨t,by exact_mod_cast ht⟩

end OMA.CatalanArithmetic

namespace OMA.CatalanCoefficients
open Finset PowerSeries OMA.S_oeis_a333097

private def w (j : ℕ) : ℤ := if j=0 then 1 else if 3 ∣ j then 2 else -1

private def Q : PowerSeries ℤ := PowerSeries.mk w

private theorem coeff_bin (n k : ℕ) :
    coeff k ((1+X : PowerSeries ℤ)^n) = (n.choose k : ℤ) := by
  have h : (1+X : PowerSeries ℤ)^n =
      (((1:Polynomial ℤ)+Polynomial.X)^n).toPowerSeries := by simp
  rw [h,Polynomial.coeff_coe,Polynomial.coeff_one_add_X_pow]

private theorem kernel_identity :
    Q * ((1+X)^2-X) = 1-X^2 := by
  rw [show Q*((1+X)^2-X) = Q+Q*X^1+Q*X^2 by ring]
  ext n
  simp only [map_add,map_sub,coeff_mul_X_pow',coeff_one,coeff_X_pow,Q,coeff_mk]
  rcases n with _|_ | n
  · norm_num [w]
  · norm_num [w]
  · rcases n with _|n
    · norm_num [w]
    · have hv : n%3 = 0 ∨ n%3 = 1 ∨ n%3 = 2 := by omega
      rcases hv with h|h|h <;>
        simp [w, Nat.succ_eq_add_one, Nat.dvd_iff_mod_eq_zero,
          show n+1+1+1-1 = n+2 by omega, show n+1+1+1-2 = n+1 by omega,
          Nat.add_mod, h] <;> omega

private theorem coefficients (r n : ℕ) :
    coeff n ((1+X : PowerSeries ℤ)^r * Q) =
      ∑ i ∈ range (n+1), w (n-i) * (r.choose i : ℤ) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_bin,Q,coeff_mk,mul_comm]

private theorem ballot (r n : ℕ) (hr : 0<r) :
    catalanPow r (n+1) =
    (((r+2*n+1).choose (n+1) : ℚ)-((r+2*n+1).choose n:ℚ)) := by
  have h := Nat.choose_succ_right_eq (r+2*n+1) n
  rw [show r+2*n+1-n=r+n+1 by omega] at h
  have hq := congrArg (fun x : ℕ => (x:ℚ)) h
  push_cast at hq
  unfold catalanPow
  rw [show r+2*(n+1)-1=r+2*n+1 by omega]
  apply (div_eq_iff (by positivity)).mpr
  push_cast
  nlinarith only [hq]

private theorem shift_coeff (P : PowerSeries ℤ) (n : ℕ) :
    coeff (n+1) (P*X) = coeff n P := by simpa using coeff_mul_X_pow P 1 n

private theorem partial_sum (r n : ℕ) (hr : 0<r) :
    ∑ j ∈ range (n+1), catalanPow r j =
    ((coeff n ((1+X : PowerSeries ℤ)^(r+2*n) * Q) : ℤ):ℚ) := by
  induction n with
  | zero =>
    simp [catalanPow,coefficients,w,show (r:ℚ) ≠ 0 by exact_mod_cast hr.ne']
  | succ n ih =>
    let d := r+2*n
    have ident : (1+X : PowerSeries ℤ)^(d+2)*Q =
        ((1+X)^d*Q)*X + (1+X)^(d+1) - (1+X)^(d+1)*X := by
      rw [pow_add _ d 2,pow_succ]
      linear_combination (1+X)^d * kernel_identity
    have hc := congrArg (coeff (n+1)) ident
    simp only [map_add,map_sub,shift_coeff,coeff_bin] at hc
    have hcq := congrArg (fun x : ℤ => (x:ℚ)) hc
    rw [sum_range_succ, ih, ballot _ _ hr, show r+2*(n+1)=d+2 by dsimp [d]; omega]
    dsimp [d] at hcq ⊢
    push_cast at hcq ⊢
    linarith

theorem transform : OMA.CatalanArithmetic.CatalanIdentity := by
  intro N hN
  rw [a,if_neg hN.ne',partial_sum (5*N) N (by omega),coefficients]
  change ((∑ i ∈ range (N+1), w (N-i)*((5*N+2*N).choose i:ℤ) : ℤ):ℚ) =
    ((∑ i ∈ range (N+1), w (N-i)*((6*N+N).choose i:ℤ) : ℤ):ℚ)
  rw [show 5*N+2*N=6*N+N by omega]

end OMA.CatalanCoefficients


namespace OMA.CatalanFrobenius
open Polynomial Finset

private noncomputable abbrev D : Polynomial ℤ := X^2+(X+1)
private noncomputable abbrev N : Polynomial ℤ := 1-X^2
private noncomputable def delta (p : ℕ) : Polynomial ℤ := (1+X)^p-(1+X^p)

private theorem Dmonic : D.Monic := by
  apply Polynomial.monic_X_pow_add
  compute_degree <;> norm_num

private theorem third_factor (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) : D ∣ delta p := by
  let I : Ideal (Polynomial ℤ) := Ideal.span {D}
  let f := Ideal.Quotient.mk I
  let x := f X
  have hx : x^2+(x+1)=0 := by
    have h : f D=0 := (Ideal.Quotient.eq_zero_iff_dvd D D).mpr dvd_rfl
    simpa [x,D] using h
  have hx3 : x^3=1 := by linear_combination (x-1)*hx
  have hA3 : (1+x)^3=-1 := by linear_combination (x+2)*hx
  have hx6 : x^6=1 := by rw [show (6:ℕ)=3*2 by decide,pow_mul,hx3,one_pow]
  have hA6 : (1+x)^6=1 := by rw [show (6:ℕ)=3*2 by decide,pow_mul,hA3]; norm_num
  have hx5 : x^5=x^2 := by rw [show (5:ℕ)=3+2 by decide,pow_add,hx3,one_mul]
  have hA5 : (1+x)^5=1+x^2 := by linear_combination (x^3+4*x^2+5*x)*hx
  have modpow (u : (Polynomial ℤ) ⧸ I) (h : u^6=1) : u^p=u^(p%6) := by
    calc
      u^p = u^(p%6+6*(p/6)) := by rw [Nat.mod_add_div]
      _ = u^(p%6) := by rw [pow_add,pow_mul,h,one_pow,mul_one]
  have h2 : ¬ 2 ∣ p := by intro h; obtain e|e := (Nat.dvd_prime hp).mp h <;> omega
  have h3 : ¬ 3 ∣ p := by intro h; obtain e|e := (Nat.dvd_prime hp).mp h <;> omega
  have hr : p%6=1 ∨ p%6=5 := by omega
  apply (Ideal.Quotient.eq_zero_iff_dvd D _).mp
  change f (delta p) = 0
  simp only [delta,map_sub,map_pow,map_add,map_one,sub_eq_zero]
  change (1+x)^p = 1+x^p
  rw [modpow _ hA6,modpow _ hx6]
  rcases hr with e|e <;> simp [e,hA5,hx5]

private theorem delta_coeff (p i : ℕ) : (delta p).coeff i =
    (p.choose i : ℤ) - ((if i=0 then 1 else 0)+(if i=p then 1 else 0)) := by
  simp [delta,coeff_sub,coeff_add,coeff_X_pow,coeff_one,coeff_one_add_X_pow,eq_comm]

private theorem p_factor (p : ℕ) (hp : p.Prime) : C (p:ℤ) ∣ delta p := by
  apply (C_dvd_iff_dvd_coeff _ _).mpr
  intro i
  rw [delta_coeff]
  by_cases h₀ : i=0
  · subst i; simp [hp.ne_zero,Ne.symm hp.ne_zero]
  by_cases hh : i=p
  · subst i; simp [hp.ne_zero]
  simp only [h₀,hh,if_false,add_zero,sub_zero]
  by_cases hk : i<p
  · exact_mod_cast hp.dvd_choose_self h₀ hk
  · simp [Nat.choose_eq_zero_of_lt (show p < i by omega)]

private theorem coeff_data (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∃ E U : Polynomial ℤ, delta p = C (p:ℤ)*E ∧ E=D*U ∧
      E.natDegree ≤ p ∧ U.natDegree ≤ p-2 ∧ E.coeff 0=0 ∧
      reflect p E=E ∧ reflect (p-2) U=U := by
  obtain ⟨E,he⟩ := p_factor p hp
  have pn : (p:ℤ)≠0 := by exact_mod_cast hp.ne_zero
  have cne : C (p:ℤ) ≠ 0 := by exact_mod_cast (C_ne_zero.mpr pn)
  have hdiv : D ∣ E := by
    have hd := (Polynomial.modByMonic_eq_zero_iff_dvd Dmonic).mpr (third_factor p hp h5)
    rw [he,← Polynomial.smul_eq_C_mul,Polynomial.smul_modByMonic,Polynomial.smul_eq_C_mul] at hd
    exact (Polynomial.modByMonic_eq_zero_iff_dvd Dmonic).mp ((mul_eq_zero.mp hd).resolve_left cne)
  obtain ⟨U,hu⟩ := hdiv
  have ec (i : ℕ) : (p:ℤ)*E.coeff i =
      (p.choose i : ℤ) - ((if i=0 then 1 else 0)+(if i=p then 1 else 0)) := by
    rw [← delta_coeff,he,coeff_C_mul]
  have eDeg : E.natDegree ≤ p := by
    apply (natDegree_le_iff_coeff_eq_zero).mpr
    intro i hi
    have h := ec i
    have e0 : i≠0 := by omega
    simp [Nat.choose_eq_zero_of_lt hi,hi.ne',e0] at h
    exact h.resolve_left hp.ne_zero
  have uDeg : U.natDegree ≤ p-2 := by
    by_cases hU : U=0
    · simp [hU]
    have dd : D.natDegree=2 := by unfold D; compute_degree! <;> norm_num [coeff_X,coeff_one]
    rw [hu,natDegree_mul Dmonic.ne_zero hU,dd] at eDeg
    omega
  have coeff0 : E.coeff 0=0 := by
    have h := ec 0
    simp [Ne.symm hp.ne_zero] at h
    exact h.resolve_left hp.ne_zero
  have symE : reflect p E=E := by
    ext i
    rw [coeff_reflect]
    by_cases hi : i ≤ p
    · rw [revAt_le hi]
      apply mul_left_cancel₀ pn
      rw [ec,ec,Nat.choose_symm hi]
      by_cases h0 : i=0
      · subst i; simp [hp.ne_zero,Ne.symm hp.ne_zero]
      by_cases hi' : i=p
      · subst i; simp [hp.ne_zero,Ne.symm hp.ne_zero]
      have e0 : p-i≠0 := by omega
      have ep : p-i≠p := by omega
      simp [h0,hi',e0,ep]
    · change E.coeff (if i ≤ p then p-i else i) = E.coeff i
      simp [hi]
  have symD : reflect 2 D=D := by
    have h1 : revAt 2 1 = 1 := rfl
    have h2 : revAt 2 2 = 0 := rfl
    have hx := reflect_monomial 2 1 (R:=ℤ)
    rw [h1] at hx
    simp only [pow_one] at hx
    simp only [D,reflect_add,hx,reflect_monomial,reflect_one,h2,pow_zero]
    ring
  have symU : reflect (p-2) U=U := by
    apply mul_left_cancel₀ Dmonic.ne_zero
    calc
      D*reflect (p-2) U = reflect (2+(p-2)) (D*U) := by
        rw [reflect_mul D U (by unfold D; compute_degree <;> norm_num) uDeg,symD]
      _ = D*U := by rw [show 2+(p-2)=p by omega,← hu,symE]
  exact ⟨E,U,he,hu,eDeg,uDeg,coeff0,symE,symU⟩


theorem poly_family (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∃ E U : Polynomial ℤ,
    (1+X)^p=C (p:ℤ)*E+(1+X^p) ∧ E=(X^2+(X+1))*U ∧ E.coeff 0=0 ∧
    ∀ s : ℕ, let R := (1-X^2)*U*E^s
      R.natDegree ≤ p*(s+1) ∧ reflect (p*(s+1)) R = -R := by
  obtain ⟨E,U,deltaE,hU,de,du,e0,se,su⟩ := coeff_data p hp h5
  refine ⟨E,U,(sub_eq_iff_eq_add.mp deltaE),hU,e0,?_⟩
  have dn : N.natDegree ≤ 2 := by unfold N; compute_degree <;> norm_num
  have sn : reflect 2 N = -N := by
    have hh : revAt 2 2 = 0 := rfl
    simp only [N,reflect_sub,reflect_one,reflect_monomial,hh,pow_zero]
    ring
  intro s
  induction s with
  | zero =>
    simp only [pow_zero,mul_one,Nat.zero_add]
    have dd := (natDegree_mul_le (R:=ℤ) (p:=N) (q:=U)).trans (Nat.add_le_add dn du)
    have sum : 2+(p-2)=p := by omega
    rw [sum] at dd
    refine ⟨dd,?_⟩
    rw [← sum,reflect_mul N U dn du,sn,su,neg_mul]
  | succ s ih =>
    obtain ⟨ds,ss⟩ := ih
    change (N*U*E^(s+1)).natDegree ≤ p*(s+1+1) ∧ reflect (p*(s+1+1)) (N*U*E^(s+1)) = _
    rw [pow_succ,← mul_assoc, Nat.mul_add, Nat.mul_one]
    exact ⟨(natDegree_mul_le ..).trans (Nat.add_le_add ds de),by rw [reflect_mul _ _ ds de,ss,se,neg_mul]⟩

end OMA.CatalanFrobenius


namespace OMA.CatalanCoefficients
open Finset PowerSeries

private theorem resize (n m : ℕ) (f g : ℕ → ℤ)
    (h : ∀ i, (if i < n then f i else 0) = (if i < m then g i else 0)) :
    ∑ i ∈ range n, f i = ∑ i ∈ range m, g i := by
  have pad (k L : ℕ) (hk : k ≤ L) (F : ℕ → ℤ) :
      ∑ i ∈ range k, F i = ∑ i ∈ range L, if i < k then F i else 0 := by
    rw [← sum_filter]
    congr 1
    ext i
    simp only [mem_filter,mem_range]
    omega
  rw [pad n (max n m) (le_max_left ..) f,pad m (max n m) (le_max_right ..) g]
  exact sum_congr rfl fun i _ => h i

private theorem extract (S : PowerSeries ℤ) (p M n : ℕ) (hp : 0 < p) :
    coeff (p*M) (S*(1+(X : PowerSeries ℤ)^p)^n) =
    ∑ i ∈ range (M+1), coeff (p*i) S * (n.choose (M-i):ℤ) := by
  have term (k : ℕ) :
      coeff (p*M) (S*((X^p)^k*1^(n-k)*(n.choose k : PowerSeries ℤ))) =
      if k ≤ M then coeff (p*(M-k)) S * (n.choose k:ℤ) else 0 := by
    have ez : (n.choose k : PowerSeries ℤ)=C ((n.choose k:ℕ):ℤ) := by simp
    simp only [one_pow,mul_one,← pow_mul,ez]
    rw [show S*(X^(p*k)*C ((n.choose k:ℕ):ℤ))=C ((n.choose k:ℕ):ℤ)*(S*X^(p*k)) by ring,
      coeff_C_mul,coeff_mul_X_pow']
    by_cases h : k ≤ M
    · simp [h, Nat.mul_le_mul_left p h,Nat.mul_sub,mul_comm]
    · have hh : ¬ p*k ≤ p*M := by nlinarith
      simp [h,hh]
  rw [add_comm (1 : PowerSeries ℤ) _,add_pow,Finset.mul_sum,map_sum]
  simp only [term]
  calc
    _ = ∑ i ∈ range (M+1), coeff (p*(M-i)) S * (n.choose i:ℤ) := by
      apply resize
      intro i
      by_cases hi : i ≤ n <;> by_cases hm : i ≤ M
      all_goals simp_all [Nat.lt_succ_iff,Nat.choose_eq_zero_of_lt]
    _ = _ := by
      have h := sum_range_reflect (fun i => coeff (p*i) S * (n.choose (M-i):ℤ)) (M+1)
      rw [← h]
      apply sum_congr rfl
      intro i hi
      simp only [Nat.add_sub_cancel]
      rw [show M-(M-i)=i by have := mem_range.mp hi; omega]

private theorem pair_sum (h : ℕ) (F G : ℕ → ℤ) (z : F 0=0)
    (sym : ∀ i ≤ h, F (h-i) = -F i) :
    ∑ i ∈ range (h+1), F i * G i =
    ∑ i ∈ (range (h+1)).filter (fun i => 0 < i ∧ i < h-i),
      F i * (G i-G (h-i)) := by
  let T (i : ℕ) := 0 < i ∧ i < h-i
  let A (i : ℕ) := if T i then F i*G i else 0
  let B (i : ℕ) := if T i then F i*G (h-i) else 0
  have ab (i : ℕ) (hi : i ≤ h) : F i * G i = A i-B (h-i) := by
    have rev : h-(h-i)=i := by omega
    have s := sym i hi
    by_cases i0 : i=0
    · subst i; simp [A,B,T,z]
    by_cases j0 : h-i=0
    · have zz : F i=0 := by rw [j0,z] at s; omega
      simp [A,B,T,j0,z,zz]
    rcases lt_trichotomy i (h-i) with lt|eq|gt
    · have t : T i := ⟨by omega,lt⟩
      have u : ¬T (h-i) := by unfold T; omega
      simp [A,B,t,u]
    · have zz : F i = 0 := by rw [← eq] at s; omega
      have t : ¬T i := by unfold T; omega
      simp [A,B,← eq,t,zz]
    · have t : ¬T i := by unfold T; omega
      have u : T (h-i) := by unfold T; omega
      simp [A,B,t,u,s,rev]
  calc
    _ = ∑ i ∈ range (h+1), (A i-B (h-i)) := by
      exact sum_congr rfl fun i hi => ab i (by have := mem_range.mp hi; omega)
    _ = (∑ i ∈ range (h+1), A i) - ∑ i ∈ range (h+1), B i := by
      rw [sum_sub_distrib]
      have s := sum_range_reflect B (h+1)
      simpa using congrArg (fun t => (∑ i ∈ range (h+1), A i)-t) s
    _ = _ := by
      rw [← sum_sub_distrib,sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases t : 0 < i ∧ i < h-i <;> simp [A,B,T,t,mul_sub]


private def frame (b m : ℕ) : ℤ := ∑ i ∈ range (m+1), w (m-i)*(((b*m+m)).choose i:ℤ)
private def B (b m i j : ℕ) := if i ≤ m ∧ j ≤ b*m then
  ((b*m+m)).choose (i+j) * ((b*m+m)-(i+j)).choose (m-i) else 0

private theorem w_scale (p i : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) : w (p*i)=w i := by
  have h3 : ¬3 ∣ p := by intro h; obtain e|e := (Nat.dvd_prime hp).mp h <;> omega
  have hdiv : 3 ∣ p*i ↔ 3 ∣ i := by rw [Nat.prime_three.dvd_mul]; simp [h3]
  simp [w,hp.ne_zero,hdiv]

theorem expansion (b : ℕ) : OMA.CatalanArithmetic.BinomialExpansion b := by
  intro p M hp h5 hM
  obtain ⟨E,U,hE,eu,e0,fam⟩ := OMA.CatalanFrobenius.poly_family p hp h5
  let V : PowerSeries ℤ := E.toPowerSeries
  let A := (b*M+M)
  let K (h i : ℕ) := coeff (p*i) (Q*V^h)
  have qD : Q*((X:PowerSeries ℤ)^2+(X+1))=1-X^2 := by
    convert kernel_identity using 1 <;> ring
  have base : Q*V = (((1-Polynomial.X^2)*U : Polynomial ℤ).toPowerSeries) := by
    dsimp [V]
    rw [eu]
    push_cast
    rw [← mul_assoc,qD]
  have qr (s : ℕ) : Q*V^(s+1)=(((1-Polynomial.X^2)*U*E^s : Polynomial ℤ).toPowerSeries) := by
    rw [pow_succ',← mul_assoc,base]
    simp [V]
  have vanish (h i : ℕ) (hh : 0 < h) (hi : h < i) : K h i=0 := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
    unfold K
    rw [qr,Polynomial.coeff_coe]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    exact (fam s).1.trans_lt (Nat.mul_lt_mul_of_pos_left hi hp.pos)
  have anti (h : ℕ) (hh : 0 < h) (i : ℕ) (hi : i ≤ h) : K h (h-i) = -K h i := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
    have t := congrArg (fun r : Polynomial ℤ => r.coeff (p*i)) (fam s).2
    simp only [Polynomial.coeff_reflect,Polynomial.coeff_neg,
      Polynomial.revAt_le (Nat.mul_le_mul_left p hi),← Nat.mul_sub] at t
    simpa only [K,qr,Polynomial.coeff_coe] using t
  have endpoint (h : ℕ) (hh : 0<h) : K h 0=0 := by
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
    have v0 : constantCoeff V = 0 := by
      rw [← coeff_zero_eq_constantCoeff]
      change coeff 0 E.toPowerSeries = 0
      rw [Polynomial.coeff_coe,e0]
    unfold K
    rw [Nat.mul_zero,coeff_zero_eq_constantCoeff,map_mul,map_pow,v0,zero_pow hh.ne',mul_zero]
  have eSeries : (1+X : PowerSeries ℤ)^p=(p:PowerSeries ℤ)*V+(1+X^p) := by
    let f : Polynomial ℤ →+* PowerSeries ℤ := Polynomial.coeToPowerSeries.ringHom
    have fx : f Polynomial.X=X := Polynomial.coe_X
    have fc : f (Polynomial.C (p:ℤ))=(p:PowerSeries ℤ) := by
      change (Polynomial.C (p:ℤ)).toPowerSeries = _
      rw [Polynomial.coe_C]
      exact map_natCast _ _
    have fv : f E = V := rfl
    simpa only [map_pow,map_add,map_one,map_mul,fx,fc,fv] using congrArg f hE
  let T (h : ℕ) : ℤ := (p:ℤ)^h * (A.choose h:ℤ) *
    ∑ i ∈ range (M+1), K h i * ((A-h).choose (M-i):ℤ)
  have total : frame b (p*M)=∑ h ∈ range (A+1), T h := by
    change (∑ i ∈ range (p*M+1), w (p*M-i) * (((b*(p*M)+p*M)).choose i:ℤ)) = _
    rw [← coefficients,mul_comm _ Q,show (b*(p*M)+p*M)=p*A by dsimp [A]; ring,pow_mul,eSeries,
        add_pow,Finset.mul_sum,map_sum]
    apply sum_congr rfl
    intro h _
    have scalar : C ((p:ℤ)^h*(A.choose h:ℤ)) = (p:PowerSeries ℤ)^h*(A.choose h:PowerSeries ℤ) := by simp
    rw [show Q*((↑p*V)^h*(1+X^p)^(A-h)*(A.choose h:PowerSeries ℤ)) =
        C ((p:ℤ)^h*(A.choose h:ℤ))*((Q*V^h)*(1+X^p)^(A-h)) by rw [scalar,mul_pow]; ring,
        coeff_C_mul,extract _ _ _ _ hp.pos]
  have t0 : T 0=frame b M := by
    unfold T frame
    simp only [pow_zero,Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.sub_zero,K,mul_one,
      Q,coeff_mk,w_scale p _ hp h5]
    have t := sum_range_reflect (fun i => w i * (A.choose (M-i):ℤ)) (M+1)
    rw [← t]
    apply sum_congr rfl
    intro i hi
    have h := mem_range.mp hi
    simp only [Nat.add_sub_cancel]
    rw [show M-(M-i)=i by omega]
  let G (h : ℕ) := ∑ i ∈ (range (h+1)).filter (fun i => 0 < i ∧ i < h-i),
    K h i * ((p:ℤ)^h * ((B b M i (h-i):ℤ)-B b M (h-i) i))
  refine ⟨fun z => K z.1 z.2,?_⟩
  change frame b (p*M)-frame b M=∑ h ∈ range (A+1), G h
  have g0 : G 0=0 := by simp [G]
  rw [total,Finset.sum_range_succ' T,t0,add_sub_cancel_right,Finset.sum_range_succ' G,g0,add_zero]
  apply sum_congr rfl
  intro s hs
  let h := s+1
  have hh : 0 < h := by omega
  have hA : h ≤ A := mem_range.mp hs
  have bcoef (i : ℕ) (hi : i ≤ h) : (B b M i (h-i):ℤ) =
      if i ≤ M then (A.choose h:ℤ)*((A-h).choose (M-i):ℤ) else 0 := by
    have sum : i+(h-i)=h := by omega
    by_cases hm : i ≤ M
    · by_cases hn : h-i ≤ b*M
      · simp [B,hm,hn,sum,A]
      · have hz : A-h < M-i := by dsimp [A] at *; omega
        simp [B,hm,hn,Nat.choose_eq_zero_of_lt hz]
    · simp [B,hm]
  change T h=G h
  calc
    T h = ∑ i ∈ range (h+1), K h i * ((p:ℤ)^h * (B b M i (h-i):ℤ)) := by
      unfold T
      rw [Finset.mul_sum]
      apply resize
      intro i
      by_cases hi : i ≤ h <;> by_cases hm : i ≤ M
      · simp [Nat.lt_succ_iff,hi,hm,bcoef i hi]; ring
      · simp [Nat.lt_succ_iff,hi,hm,bcoef i hi]
      · simp [Nat.lt_succ_iff,hi,hm,vanish h i hh (by omega)]
      · simp [Nat.lt_succ_iff,hi,hm]
    _ = G h := by
      rw [pair_sum h _ _ (endpoint h hh) (anti h hh)]
      apply sum_congr rfl
      intro i hi
      have hi' := mem_range.mp (mem_filter.mp hi).1
      rw [show h-(h-i)=i by omega]
      ring

end OMA.CatalanCoefficients


namespace OMA.CatalanArithmetic

open Finset

/-- Coefficient of Q(Y)(1+Y)^(aN) for any signed exponent slope.
For Catalan multiplier m (including negative m), the slope is a=m+2. -/
noncomputable def signedFrame (a : ℤ) (N : ℕ) : ℤ :=
  ∑ i ∈ range (N+1), weight (N-i)*Ring.choose (a*(N:ℤ)) i

private theorem choose_congruence (i : ℕ) (x y L : ℤ)
    (h : (i.factorial:ℤ)*L ∣ x-y) : L ∣ Ring.choose x i-Ring.choose y i := by
  obtain ⟨t,ht⟩ := h.trans (Polynomial.sub_dvd_eval_sub x y (descPochhammer ℤ i))
  simp only [Polynomial.eval_eq_smeval,Ring.descPochhammer_eq_factorial_smul_choose,
    nsmul_eq_mul] at ht
  refine ⟨t,?_⟩
  apply mul_left_cancel₀ (show (i.factorial:ℤ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero i)
  linear_combination ht

private theorem frame_congruence (a : ℤ) (b N L : ℕ)
    (hab : (N.factorial:ℤ)*(L:ℤ) ∣ a-((b:ℤ)+1)) :
    (L:ℤ) ∣ signedFrame a N - framed b N := by
  unfold signedFrame framed
  rw [← sum_sub_distrib]
  apply Finset.dvd_sum
  intro i hi
  rw [← mul_sub,← Ring.choose_natCast]
  apply dvd_mul_of_dvd_right
  apply choose_congruence
  have hfac : (i.factorial:ℤ) ∣ (N.factorial:ℤ) := by
    exact_mod_cast Nat.factorial_dvd_factorial (by have := mem_range.mp hi; omega : i ≤ N)
  have h := (mul_dvd_mul_right hfac (L:ℤ)).trans hab
  rw [show a*(N:ℤ)-((b*N+N:ℕ):ℤ)=(a-((b:ℤ)+1))*N by push_cast; ring]
  exact dvd_mul_of_dvd_left h _

/-- The cubic congruence for all integral slopes, obtained by matching a
positive slope modulo the common factorial times the desired prime power. -/
theorem signed_cubic (a : ℤ) (p n k : ℕ) (hp : p.Prime) (h5 : 5 ≤ p)
    (hn : 0 < n) (hk : 0 < k) :
    (p:ℤ)^(3*k) ∣ signedFrame a (n*p^k) - signedFrame a (n*p^(k-1)) := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let M := n*p^q
  let D := p^(3*(q+1))
  let L := (p*M).factorial*D
  have hl : 0 < (L:ℤ) := by dsimp [L,D]; positivity
  let b := ((a-1) % (L:ℤ)).toNat
  have co : (L:ℤ) ∣ a-((b:ℤ)+1) := by
    have hb : (b:ℤ)=(a-1)%(L:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hl.ne')
    refine ⟨(a-1)/(L:ℤ),?_⟩
    rw [hb]
    linarith only [Int.emod_add_mul_ediv (a-1) (L:ℤ)]
  have big : (((p*M).factorial:ℤ)*(D:ℤ)) ∣ a-((b:ℤ)+1) := by
    simpa only [L,Nat.cast_mul] using co
  have hM : M ≤ p*M := by have hp1 := hp.one_lt; nlinarith
  have hfac : (M.factorial:ℤ) ∣ ((p*M).factorial:ℤ) := by exact_mod_cast Nat.factorial_dvd_factorial hM
  have right := frame_congruence a b M D ((mul_dvd_mul_right hfac (D:ℤ)).trans big)
  have left := frame_congruence a b (p*M) D big
  have middle : (D:ℤ) ∣ framed b (p*M) - framed b M := by
    simpa only [D,Nat.cast_pow] using raw_cubic b (OMA.CatalanCoefficients.expansion b) p n q hp h5 hn
  rw [show n*p^q.succ=p*M by dsimp [M]; ring,show q.succ-1=q by omega]
  change (p:ℤ)^(3*(q+1)) ∣ signedFrame a (p*M)-signedFrame a M
  rw [show signedFrame a (p*M)-signedFrame a M =
      (signedFrame a (p*M)-framed b (p*M))+(framed b (p*M)-framed b M)-(signedFrame a M-framed b M) by ring]
  simpa only [D,Nat.cast_pow] using dvd_sub (dvd_add left middle) right

end OMA.CatalanArithmetic

theorem OMA.solution : type_of% @OMA.S_oeis_a333097.main :=
  OMA.CatalanArithmetic.cubic_of_identities
    OMA.CatalanCoefficients.transform (OMA.CatalanCoefficients.expansion 6)
