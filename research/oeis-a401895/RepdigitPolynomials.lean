import Mathlib
import OMAStatements.S_oeis_a401895


namespace Repdigit
open OMA.S_oeis_a401895
noncomputable def digitPoly (ds : List ℕ) : Polynomial ℤ := Nat.ofDigits Polynomial.X ds

theorem eval_digits (ds : List ℕ) (t : ℤ) : (digitPoly ds).eval t = Nat.ofDigits t ds := by
  induction ds with
  | nil => simp [digitPoly,Nat.ofDigits]
  | cons a ds ih =>
    change (Polynomial.eval t ((a : Polynomial ℤ) + Polynomial.X * digitPoly ds)) =
      a + t * Nat.ofDigits t ds
    simp [ih]

theorem transported_pair (t : ℤ) (j : ℕ) :
    (t-10)*(10*t-1) ∣ 10^j*(t^(2*j)+1) - t^j*((10:ℤ)^(2*j)+1) := by
  have a := sub_dvd_pow_sub_pow t (10:ℤ) j
  have b : 10*t-1 ∣ (10*t)^j-1 := by simpa using sub_dvd_pow_sub_pow (10*t) (1:ℤ) j
  rw [show (10:ℤ)^j*(t^(2*j)+1) - t^j*(10^(2*j)+1) =
      (t^j-10^j)*((10*t)^j-1) by rw [show 2*j=j+j by omega];simp only [pow_add,mul_pow];ring]
  exact mul_dvd_mul a b

theorem transported_coefficient (t : ℤ) (k j : ℕ) (hj : j ≤ k) :
    (t-10)*(10*t-1) ∣
      (10:ℤ)^k*(t^(k+j)+t^(k-j)) - t^k*((10:ℤ)^(k+j)+10^(k-j)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hj
  have h := dvd_mul_of_dvd_right (transported_pair t j) ((10*t)^m)
  rw [show (10:ℤ)^(j+m)*(t^(j+m+j)+t^(j+m-j)) - t^(j+m)*(10^(j+m+j)+10^(j+m-j)) =
      (10*t)^m*(10^j*(t^(2*j)+1)-t^j*(10^(2*j)+1)) by
        simp only [Nat.add_sub_cancel_left, show 2*j=j+j by omega, pow_add,mul_pow];ring]
  exact h

/-- Evaluate a reciprocal integer coefficient array relative to its center. -/
def pal (k : ℕ) (a : ℕ → ℤ) (t : ℤ) : ℤ :=
  a 0*t^k + ∑ j ∈ Finset.Icc 1 k, a j*(t^(k+j)+t^(k-j))

theorem transport (k : ℕ) (a : ℕ → ℤ) (t : ℤ) :
    (t-10)*(10*t-1) ∣ (10:ℤ)^k*pal k a t - t^k*pal k a 10 := by
  unfold pal
  simp only [mul_add,Finset.mul_sum]
  rw [show (10:ℤ)^k*(a 0*t^k) = t^k*(a 0*10^k) by ring]
  rw [add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro j hj
  convert dvd_mul_of_dvd_right (transported_coefficient t k j (Finset.mem_Icc.mp hj).2) (a j) using 1 <;> ring

#print axioms transported_pair
#print axioms transport
end Repdigit

namespace Repdigit
open Polynomial
noncomputable section
def kernel : ℤ[X] := C (-10) + C 101 * X + C (-10) * X^2
theorem kernel_eq : kernel = (C 10 - X)*(C 10*X-1) := by
  unfold kernel;push_cast;norm_num;ring

theorem kernel_primitive : kernel.IsPrimitive := by
  intro z hz
  have h := (C_dvd_iff_dvd_coeff _ _).mp hz
  have a : z ∣ (-10 : ℤ) := by simpa [kernel] using h 0
  have b : z ∣ (101 : ℤ) := by simpa [kernel] using h 1
  apply isUnit_of_dvd_one
  convert dvd_add (dvd_mul_of_dvd_right a (10:ℤ)) b using 1 <;> norm_num

theorem quotient_coeff (p : ℤ[X]) (n : ℕ) :
    (kernel*p).coeff (n+1) = -10*p.coeff (n+1)+101*p.coeff n-
      10*(if n=0 then 0 else p.coeff (n-1)) := by
  have h : kernel*p = C (-10)*p + C 101*(p*X) + C (-10)*((p*X)*X) := by unfold kernel;ring
  rw [h]
  cases n <;> simp [coeff_mul_X] <;> ring

theorem quotient_nonnegative (p : ℤ[X]) (h : ∀ n, -80 ≤ (kernel*p).coeff n) :
    ∀ i, 0 ≤ p.coeff i := by
  classical
  let s : Finset ℤ := insert 0 (p.support.image p.coeff)
  have hs : s.Nonempty := ⟨0,by simp [s]⟩
  let m := s.min' hs
  have m0 : m ≤ 0 := Finset.min'_le _ _ (by simp [s])
  have mi (i : ℕ) : m ≤ p.coeff i := by
    by_cases hi : p.coeff i = 0
    · simpa [hi] using m0
    · apply Finset.min'_le; simp only [s, Finset.mem_insert, Finset.mem_image]
      exact Or.inr ⟨i,mem_support_iff.mpr hi,rfl⟩
  intro i
  by_contra! hneg
  have neg : m<0 := lt_of_le_of_lt (mi i) hneg
  have hm : m ∈ s := Finset.min'_mem _ _
  rcases Finset.mem_insert.mp hm with eq|hm
  · omega
  obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp hm
  have hb := h (j+1)
  rw [quotient_coeff,eq] at hb
  have h1 := mi (j+1)
  have h2 := mi (j-1)
  split at hb <;> omega

#print axioms quotient_nonnegative
end
end Repdigit

namespace Repdigit
open Polynomial
open Finset
noncomputable section
def evenSum (m : ℕ) : ℤ[X] := ∑ j ∈ range m, X^(2*j)
def remainder (ds : List ℕ) :=
  digitPoly ds * digitPoly ds.reverse - C 66 * evenSum ds.length
def rat (p : ℤ[X]) : ℚ[X] := p.map (Int.castRingHom ℚ)

theorem rat_digits (ds : List ℕ) (t : ℚ) : (rat (digitPoly ds)).eval t = Nat.ofDigits t ds := by
  induction ds with
  | nil => simp [rat,digitPoly,Nat.ofDigits]
  | cons a ds ih =>
    change ((C (a:ℤ) + X * digitPoly ds).map (Int.castRingHom ℚ)).eval t = _
    simp [rat,Nat.ofDigits] at ih ⊢
    exact Or.inl ih

theorem append_digit (ds : List ℕ) (a : ℕ) (t : ℚ) :
    Nat.ofDigits t (ds++[a]) = Nat.ofDigits t ds + t^ds.length * a := by
  induction ds with
  | nil => simp [Nat.ofDigits]
  | cons b ds ih =>
    simp only [List.cons_append,Nat.ofDigits,List.length_cons,pow_succ,ih]
    ring

theorem reciprocal_digits (ds : List ℕ) (t : ℚ) (ht : t ≠ 0) :
    t^ds.length * Nat.ofDigits t⁻¹ ds = t * Nat.ofDigits t ds.reverse := by
  induction ds with
  | nil => simp [Nat.ofDigits]
  | cons a ds ih =>
    rw [List.length_cons,pow_succ,List.reverse_cons,append_digit,List.length_reverse]
    change t^ds.length*t*((a:ℚ)+t⁻¹*Nat.ofDigits t⁻¹ ds) = _
    calc
      _ = t^ds.length * t * a + t^ds.length * Nat.ofDigits t⁻¹ ds := by field_simp <;> ring
      _ = _ := by rw [ih];ring

theorem eval_remainder (ds : List ℕ) (t : ℚ) :
    (rat (remainder ds)).eval t * (t^2-1) =
    (Nat.ofDigits t ds * Nat.ofDigits t ds.reverse)*(t^2-1)-66*(t^(2*ds.length)-1) := by
  have eg : ((rat (evenSum ds.length)).eval t)*(t^2-1)=t^(2*ds.length)-1 := by
    simp only [rat,evenSum,Polynomial.map_sum,Polynomial.map_pow,Polynomial.map_X,eval_finsetSum,eval_pow,eval_X]
    simpa [pow_mul] using geom_sum_mul (t^2) ds.length
  have e : rat (remainder ds) = rat (digitPoly ds) * rat (digitPoly ds.reverse) - C 66 * rat (evenSum ds.length) := by
    simp [rat,remainder, Polynomial.C_ofNat]
  rw [e,eval_sub,eval_mul,eval_mul,eval_C,rat_digits,rat_digits]
  linear_combination -66*eg

theorem both_roots (ds : List ℕ)
    (h : 99*(Nat.ofDigits (10:ℚ) ds*Nat.ofDigits 10 ds.reverse) =
       66*((10:ℚ)^(2*ds.length)-1)) :
    (rat (remainder ds)).IsRoot 10 ∧ (rat (remainder ds)).IsRoot (1/10) := by
  set m := ds.length
  have p : (10:ℚ)^(2*m) ≠ 0 := by positivity
  have a := reciprocal_digits ds 10 (by norm_num)
  have b := reciprocal_digits ds.reverse 10 (by norm_num)
  simp only [List.length_reverse,List.reverse_reverse] at b
  have both : (10:ℚ)^(2*m)*(Nat.ofDigits (1/10:ℚ) ds*Nat.ofDigits (1/10:ℚ) ds.reverse) =
      100*(Nat.ofDigits (10:ℚ) ds*Nat.ofDigits 10 ds.reverse) := by
    rw [show 2*m=m+m by omega,pow_add]
    change (10:ℚ)^ds.length*10^ds.length*_ = _
    simp only [one_div]
    linear_combination (10^ds.length*Nat.ofDigits (10:ℚ)⁻¹ ds.reverse)*a +
      (10*Nat.ofDigits (10:ℚ) ds.reverse)*b
  constructor
  · change (rat (remainder ds)).eval 10 = 0
    have e := eval_remainder ds 10
    norm_num at e
    linarith
  · change (rat (remainder ds)).eval (1/10) = 0
    have e := eval_remainder ds (1/10)
    simp only [one_div_pow] at e
    change 99*(Nat.ofDigits (10:ℚ) ds*Nat.ofDigits 10 ds.reverse)=66*(10^(2*m)-1) at h
    change _ * _ = _ - 66*((1:ℚ)/10^(2*m)-1) at e
    field_simp [p] at e
    apply (mul_eq_zero.mp (show (rat (remainder ds)).eval (1/10)*10^(2*m)=0 by nlinarith [both])).resolve_right p

theorem kernel_factor (f : ℤ[X]) (h : (rat f).IsRoot 10 ∧ (rat f).IsRoot (1/10)) :
    kernel ∣ f := by
  apply (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ kernel_primitive).mpr
  change rat kernel ∣ rat f
  have a := dvd_iff_isRoot.mpr h.1
  have b := dvd_iff_isRoot.mpr h.2
  have cop : IsCoprime (X-C (10:ℚ)) (X-C (1/10:ℚ)) :=
    isCoprime_X_sub_C_of_isUnit_sub (by norm_num)
  obtain ⟨p,eq⟩ := cop.mul_dvd a b
  refine ⟨C (-1/10) * p,?_⟩
  rw [eq,kernel_eq]
  have cc : (C (10:ℚ) : ℚ[X]) * C (1/10:ℚ) = 1 := by rw [← C_mul];norm_num
  have cm : (C (-1/10:ℚ) : ℚ[X]) = - C (1/10:ℚ) := by rw [← C_neg];norm_num
  simp only [rat,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_C,Polynomial.map_X,Polynomial.map_one,Int.cast_ofNat]
  rw [cm]
  linear_combination (-X*(X-C 10)*p) * cc

#print axioms both_roots
#print axioms kernel_factor
end
end Repdigit


namespace Repdigit
open Polynomial Finset OMA.S_oeis_a401895
noncomputable section
theorem decimal_cast (ds : List ℕ) : Nat.ofDigits (10:ℚ) ds = (↑(Nat.ofDigits (10:ℕ) ds) : ℚ) := by
  induction ds with
  | nil => simp [Nat.ofDigits]
  | cons x xs ih => simp [Nat.ofDigits,ih]

theorem six_value (k : ℕ) :
    3*Nat.ofDigits 10 (List.replicate k 6)+2 = 2*10^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [List.replicate_succ,Nat.ofDigits_cons,pow_succ];omega

theorem roots_actual {n : ℕ} (h : Nat.digits 10 (n*R n) =
    List.replicate (2*(Nat.digits 10 n).length) 6) :
    (rat (remainder (Nat.digits 10 n))).IsRoot 10 ∧
    (rat (remainder (Nat.digits 10 n))).IsRoot (1/10) := by
  apply both_roots
  simp only [decimal_cast,Nat.ofDigits_digits]
  change 99*((n:ℚ)*(R n:ℚ)) = 66*((10:ℚ)^(2*(Nat.digits 10 n).length)-1)
  have e := six_value (2*(Nat.digits 10 n).length)
  rw [←h,Nat.ofDigits_digits] at e
  have e' : (3:ℚ)*(n*(R n:ℚ))+2=2*10^(2*(Nat.digits 10 n).length) := by exact_mod_cast e
  linarith

theorem digit_nonnegative (ds : List ℕ) (i : ℕ) : 0 ≤ (digitPoly ds).coeff i := by
  induction ds generalizing i with
  | nil => simp [digitPoly,Nat.ofDigits]
  | cons a ds ih =>
    change 0 ≤ ((a : ℤ[X])+X*digitPoly ds).coeff i
    cases i <;> simp [coeff_X_mul,ih]

theorem even_bound (m i : ℕ) : (evenSum m).coeff i ≤ 1 := by
  classical
  simp only [evenSum,finsetSum_coeff,coeff_X_pow]
  by_cases hm : i/2 ∈ range m
  · rw [Finset.sum_eq_single_of_mem (i/2) hm]
    · split <;> norm_num
    · intro b _ hb
      rw [if_neg (by omega)]
  · rw [Finset.sum_eq_zero (fun b hb => if_neg (by
        intro e
        have : b = i/2 := by omega
        exact hm (this ▸ hb)))]
    norm_num

theorem actual_nonnegative_factor {n : ℕ} (h : Nat.digits 10 (n*R n) =
    List.replicate (2*(Nat.digits 10 n).length) 6) :
    ∃ p : ℤ[X], remainder (Nat.digits 10 n) = kernel*p ∧ ∀ i, 0 ≤ p.coeff i := by
  obtain ⟨p,hp⟩ := kernel_factor _ (roots_actual h)
  refine ⟨p,hp,quotient_nonnegative p ?_⟩
  intro i
  rw [←hp,remainder,coeff_sub,coeff_C_mul,coeff_mul]
  have z : 0 ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i,
      (digitPoly (Nat.digits 10 n)).coeff x.1 * (digitPoly (Nat.digits 10 n).reverse).coeff x.2 :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (digit_nonnegative _ _) (digit_nonnegative _ _)
  have := even_bound (Nat.digits 10 n).length i
  linarith

theorem query_base {n : ℕ} (h : Nat.digits 10 (n*R n) =
    List.replicate (2*(Nat.digits 10 n).length) 6) (t : ℤ) (ht : 0 ≤ t) :
    ∃ z : ℤ, 0 ≤ z ∧ Nat.ofDigits t (Nat.digits 10 n)*Nat.ofDigits t (Nat.digits 10 n).reverse -
    66*∑ i ∈ Finset.range (Nat.digits 10 n).length, t^(2*i) = (10-t)*(10*t-1)*z := by
  obtain ⟨p,hp,hn⟩ := actual_nonnegative_factor h
  refine ⟨p.eval t,?_,?_⟩
  · rw [eval_eq_sum_range]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hn j) (pow_nonneg ht _)
  · have e := congrArg (Polynomial.eval t) hp
    simpa [remainder,kernel_eq,evenSum,eval_finsetSum,eval_digits] using e

#print axioms actual_nonnegative_factor
#print axioms query_base
end
end Repdigit

namespace Repdigit
open OMA.S_oeis_a401895
theorem minus_order (k : ℕ) (hk : 0<k) : orderOf (10:ZMod (10^k+1)) = 2*k := by
  let q := 10^k+1
  let z : ZMod q := 10
  have zk : z^k = -1 := by
    have h := ZMod.natCast_self q
    change (((10:ℕ)^k+1:ℕ):ZMod q)=0 at h
    push_cast at h
    change (10:ZMod q)^k = -1
    linear_combination h
  have poweq : z^(2*k)=1 := by rw [show 2*k=k+k by omega,pow_add,zk];ring
  have hd := orderOf_dvd_of_pow_eq_one poweq
  have pos := Nat.pos_of_dvd_of_pos hd (by omega)
  have eq : orderOf z = 2*k := by
    by_contra ne
    obtain ⟨w,hw⟩ := hd
    have hw2 : 2≤w := by by_contra! t;interval_cases w <;> simp_all
    have small : orderOf z ≤ k := by nlinarith
    have ltq : 10^orderOf z < q := by
      have := Nat.pow_le_pow_right (by decide : 0<10) small
      dsimp [q];omega
    have lq : 1<q := Nat.succ_lt_succ (pow_pos (by decide) k)
    have modEq : 10^orderOf z ≡ 1 [MOD q] := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      push_cast;exact pow_orderOf_eq_one z
    have equal : 10^orderOf z = 1 := by
      simpa [Nat.ModEq,Nat.mod_eq_of_lt ltq,Nat.mod_eq_of_lt lq] using modEq
    have big := Nat.one_lt_pow (by omega : orderOf z ≠ 0) (by decide : 1<10)
    omega
  exact eq

theorem first_order_binomial (u : ℤ) (r : ℕ) :
    ∃ z : ℤ, (1+u)^r = 1+r*u+u^2*z := by
  induction r with
  | zero => exact ⟨0,by simp⟩
  | succ r ih =>
    obtain ⟨z,h⟩ := ih
    refine ⟨z+(r:ℤ)+u*z,?_⟩
    rw [pow_succ,h];push_cast;ring

theorem block_modulus {m k x y : ℕ} (hk : 0<k) (h : 3*(x*y)+2=2*10^(2*m))
    (hx : 10^k+1 ∣ x) (hy : 10^k+1 ∣ y) : k*(10^k+1) ∣ m := by
  let q := 10^k+1
  have odd : Odd q := by
    obtain ⟨a,ha⟩ : Even (10^k) := (by decide : Even 10).pow_of_ne_zero hk.ne'
    exact ⟨a,by dsimp [q];omega⟩
  have cp : q.Coprime 2 := odd.coprime_two_right
  have pd : 0 < 10^(2*m) := by positivity
  have hxy : 3*(x*y) = 2*(10^(2*m)-1) := by omega
  have d : q ∣ 10^(2*m)-1 := by
    apply cp.dvd_of_dvd_mul_left
    rw [←hxy]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hx y) 3
  have hm : (10:ZMod q)^(2*m)=1 := by
    have mm : 10^(2*m) ≡ 1 [MOD q] := ((Nat.modEq_iff_dvd' (by omega)).mpr d).symm
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr mm
  have div := orderOf_dvd_of_pow_eq_one hm
  change orderOf (10 : ZMod (10^k+1)) ∣ 2*m at div
  rw [minus_order k hk] at div
  have km : k ∣ m := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) div
  obtain ⟨t,rfl⟩ := km
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  have hz : (3:ℤ)*((q:ℤ)*a*((q:ℤ)*b))+2=2*(10:ℤ)^(2*(k*t)) := by
    exact_mod_cast (show 3*((q*a)*(q*b))+2=2*10^(2*(k*t)) by simpa [ha,hb,q] using h)
  have expansion := first_order_binomial (-(q:ℤ)) (2*t)
  obtain ⟨w,hw⟩ := expansion
  have base : (1-(q:ℤ)) = -(10:ℤ)^k := by dsimp [q];push_cast;ring
  rw [← sub_eq_add_neg,base,show 2*t=t*2 by omega,pow_mul,neg_pow] at hw
  have pe : (10:ℤ)^(2*(k*t))=((10:ℤ)^k)^(t*2) := by rw [←pow_mul];congr 1;ring
  rw [pe,show t*2=t+t by omega,pow_add] at hz
  have qpos : (0:ℤ)<q := by dsimp [q];positivity
  have relation : (q:ℤ)*(2*w - 3*(a:ℤ)*b) = 4*t := by
    push_cast at hw
    rw [mul_pow, ← pow_mul (-1:ℤ), show t*2=2*t by omega, pow_mul (-1:ℤ)] at hw
    norm_num at hw
    apply mul_left_cancel₀ qpos.ne'
    nlinarith [hw,hz]
  have di : (q:ℤ) ∣ 4*(t:ℤ) := ⟨_,relation.symm⟩
  have dn : q ∣ 4*t := by exact_mod_cast di
  exact Nat.mul_dvd_mul_left k ((show q.Coprime 4 from by simpa using cp.pow_right 2).dvd_of_dvd_mul_left dn)
#print axioms minus_order
#print axioms block_modulus
end Repdigit

namespace Repdigit
open Polynomial OMA.S_oeis_a401895
noncomputable section
theorem append_at {K : Type*} [CommRing K] (ds : List ℕ) (a : ℕ) (t : K) :
    Nat.ofDigits t (ds++[a]) = Nat.ofDigits t ds + t^ds.length * a := by
  induction ds with
  | nil => simp [Nat.ofDigits]
  | cons b ds ih =>
    simp only [List.cons_append,Nat.ofDigits,List.length_cons,pow_succ,ih];ring

theorem swap_at {K : Type*} [CommRing K] (ds : List ℕ) {b c : K} (h : b*c=1) :
    b^ds.length * Nat.ofDigits c ds = b * Nat.ofDigits b ds.reverse := by
  induction ds with
  | nil => simp [Nat.ofDigits]
  | cons a ds ih =>
    rw [List.length_cons,pow_succ,List.reverse_cons,append_at,List.length_reverse]
    change b^ds.length*b*((a:K)+c*Nat.ofDigits c ds) = _
    linear_combination ih + (b^ds.length*Nat.ofDigits c ds)*h

theorem mapped_digits {K : Type*} [CommRing K] (ds : List ℕ) (t : K) :
    ((digitPoly ds).map (Int.castRingHom K)).eval t = Nat.ofDigits t ds := by
  induction ds with
  | nil => simp [digitPoly,Nat.ofDigits]
  | cons a ds ih =>
    change ((C (a:ℤ)+X*digitPoly ds).map (Int.castRingHom K)).eval t = _
    simp [Nat.ofDigits,ih]

theorem cast_digits {K : Type*} [CommRing K] (ds : List ℕ) :
    Nat.ofDigits (10:K) ds = (↑(Nat.ofDigits (10:ℕ) ds):K) := by
  induction ds with
  | nil => simp [Nat.ofDigits]
  | cons a ds ih => simp [Nat.ofDigits,ih]

theorem symmetric_divisor (ds : List ℕ) {k : ℕ} (hk : 0 < k) (h : X^k+1 ∣ digitPoly ds) :
    10^k+1 ∣ Nat.ofDigits 10 ds ∧ 10^k+1 ∣ Nat.ofDigits 10 ds.reverse := by
  let q := 10^k+1
  let z : ZMod q := 10
  let w := z^(2*k-1)
  have zk : z^k = -1 := by
    have a := ZMod.natCast_self q
    change (((10:ℕ)^k+1:ℕ):ZMod q)=0 at a;push_cast at a
    change (10:ZMod q)^k = -1;linear_combination a
  have zw : z*w=1 := by
    change z*z^(2*k-1) = 1
    rw [←pow_succ',show 2*k-1+1=k+k by omega,pow_add,zk];ring
  have wk : w^k = -1 := by
    have e := congrArg (fun x : ZMod q => x^k) zw
    simp only [mul_pow,zk,neg_one_mul,one_pow] at e
    linear_combination -e
  have eval0 (t : ZMod q) (et:t^k = -1) : Nat.ofDigits t ds = 0 := by
    obtain ⟨f,hf⟩ := h
    rw [← mapped_digits, hf];simp [et]
  have lo := eval0 z zk
  have hi := swap_at ds zw
  rw [eval0 w wk,mul_zero] at hi
  have rev : Nat.ofDigits z ds.reverse=0 := by
    linear_combination -(Nat.ofDigits z ds.reverse)*zw + w*hi.symm
  change Nat.ofDigits (10:ZMod q) ds = 0 at lo
  change Nat.ofDigits (10:ZMod q) ds.reverse = 0 at rev
  rw [cast_digits] at lo rev
  exact ⟨(ZMod.natCast_eq_zero_iff _ _).mp lo,(ZMod.natCast_eq_zero_iff _ _).mp rev⟩

theorem balanced_length {n k : ℕ} (hk : 0 < k)
    (h : Nat.digits 10 (n*R n) = List.replicate (2*(Nat.digits 10 n).length) 6)
    (balance : X^k+1 ∣ digitPoly (Nat.digits 10 n)) :
    k*(10^k+1) ∣ (Nat.digits 10 n).length := by
  have e := six_value (2*(Nat.digits 10 n).length)
  rw [←h,Nat.ofDigits_digits] at e
  obtain ⟨a,b⟩ := symmetric_divisor _ hk balance
  rw [Nat.ofDigits_digits] at a
  exact block_modulus hk e a b
#print axioms balanced_length
end
end Repdigit

