import OMAReductions.R_mo_85863_R1

/-!
# The terminating Gaussian-binomial transformation

Wadim Zudilin identifies this base transformation in his 2012 MathOverflow
question, https://mathoverflow.net/questions/85863. We use the Gaussian
Pascal recurrence to prove the finite transformation and take coefficients
of a formal power series. The project definitions are due to Sudharsan
Rajendiran and the reduction to masmt555.

With `A = n+k-j` fixed, introduce a generating variable for the remaining
index `j`. Its Gaussian denominator of height `A+a` can be raised to the
common height `2*A`. The two resulting finite polynomials satisfy the same
recurrence by q-Pascal. Extracting a coefficient gives the inner-sum
identity, before summing over the outer index.
-/

namespace ZudilinBase

open Finset Polynomial OMA.S_mo_85863 OMA.R_mo_85863_R1
open scoped BigOperators
noncomputable section

private abbrev R := Polynomial ℤ
private abbrev S := PowerSeries R
private abbrev q : S := PowerSeries.C (Polynomial.X : R)
private abbrev B (n a : ℕ) : S := PowerSeries.C (qbinom n a)

private lemma pascal_sum (n : ℕ) (f : ℕ → S) :
    ∑ a ∈ range (n+2), B (n+1) a * f a =
      ∑ a ∈ range (n+1), B n a * (f (a+1) + q^a * f a) := by
  let g (a : ℕ) := B n a * (q^a * f a)
  have shift : (∑ a ∈ range (n+1), g (a+1)) + f 0 =
      ∑ a ∈ range (n+1), g a := by
    have h₀ : g 0 = f 0 := by simp [g, B, qbinom]
    have h₁ : g (n+1) = 0 := by simp [g, B, qzero (Nat.lt_succ_self n)]
    have h := sum_range_succ' g (n+1)
    rw [sum_range_succ g, h₀, h₁, add_zero] at h
    exact h.symm
  rw [sum_range_succ']
  have step (a : ℕ) : B (n+1) (a+1) * f (a+1) =
      B n a * f (a+1) + g (a+1) := by
    simp only [B, qbinom, map_add, map_mul, map_pow, g, add_mul, q]
    ring
  simp_rw [step]
  rw [sum_add_distrib]
  simp only [B, qbinom, map_one, one_mul]
  rw [add_assoc, shift]
  simp [g, mul_add, sum_add_distrib]

-- The two sides of the finite transformation, before multiplication by
-- the common Gaussian generating series.
private def tail (n : ℕ) (w : S) : S := ∏ i ∈ range n, (1-w*q^i)

private lemma tail_succ (n : ℕ) (w : S) :
    tail (n+1) w = (1-w) * tail n (q*w) := by
  unfold tail
  rw [prod_range_succ']
  simp only [pow_zero, mul_one]
  rw [mul_comm (1-w)]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [pow_succ]
  ring

private def leftWeight (n a : ℕ) (z s t : S) : S :=
  q^(a^2) * (s*z)^a * tail (n-a) (z*t*q^(a+1))

private def rightWeight (a : ℕ) (z s t : S) : S :=
  ∏ i ∈ range a, (q^(i+1)*z*(q^i*s-t))

private lemma left_step {a n : ℕ} (ha : a ≤ n) (z s t : S) :
    leftWeight (n+1) (a+1) z s t + q^a * leftWeight (n+1) a z s t =
    leftWeight n a (q*z) s t + q*z*(s-t)*leftWeight n a (q*z) (q*s) t := by
  unfold leftWeight
  rw [Nat.succ_sub_succ_eq_sub, show n+1-a=n-a+1 by omega, tail_succ]
  have harg : z*t*q^(a+1+1) = q*z*t*q^(a+1) := by rw [pow_succ q (a+1)]; ring
  have harg' : q*(z*t*q^(a+1)) = q*z*t*q^(a+1) := by ring
  rw [harg, harg', show (a+1)^2 = a^2+a+a+1 by ring, pow_add, pow_add, pow_add]
  simp only [pow_succ (s*z) a, mul_pow, pow_succ q a, pow_one]
  ring

set_option maxHeartbeats 500000 in
private lemma right_step (a : ℕ) (z s t : S) :
    rightWeight (a+1) z s t + q^a * rightWeight a z s t =
    rightWeight a (q*z) s t + q*z*(s-t)*rightWeight a (q*z) (q*s) t := by
  have shifted : rightWeight (a+1) z s t = q*z*(s-t)*rightWeight a (q*z) (q*s) t := by
    unfold rightWeight
    rw [prod_range_succ']
    simp only [zero_add, pow_one, pow_zero, one_mul]
    rw [mul_comm (q*z*(s-t)) (∏ i ∈ range a, _)]
    apply congrArg (fun v : S => v * (q*z*(s-t)))
    apply prod_congr rfl
    intro i _
    simp only [pow_succ]
    ring
  have scaled : rightWeight a (q*z) s t = q^a * rightWeight a z s t := by
    unfold rightWeight
    calc
      _ = ∏ i ∈ range a, q * (q^(i+1)*z*(q^i*s-t)) := by
        apply prod_congr rfl
        intro i _
        ring
      _ = _ := by rw [prod_mul_distrib]; simp
  rw [shifted, scaled, add_comm]

-- Both row sums obey F(n+1,z,s,t) = F(n,qz,s,t) + qz(s-t) F(n,qz,qs,t).
private lemma finite_transform (n : ℕ) (z s t : S) :
    ∑ a ∈ range (n+1), B n a * leftWeight n a z s t =
    ∑ a ∈ range (n+1), B n a * rightWeight a z s t := by
  induction n generalizing z s t with
  | zero => simp [B, qbinom, leftWeight, rightWeight, tail]
  | succ n ih =>
    rw [pascal_sum, pascal_sum]
    calc
      _ = ∑ a ∈ range (n+1), B n a *
          (leftWeight n a (q*z) s t + q*z*(s-t)*leftWeight n a (q*z) (q*s) t) := by
            apply sum_congr rfl
            intro a ha
            rw [left_step (Nat.le_of_lt_succ (mem_range.mp ha))]
      _ = ∑ a ∈ range (n+1), B n a *
          (rightWeight a (q*z) s t + q*z*(s-t)*rightWeight a (q*z) (q*s) t) := by
            have ho (v w c : S) : v*(c*w) = c*(v*w) := by ring
            simp only [mul_add, ho (B n _) _ (q*z*(s-t)), sum_add_distrib, ← mul_sum, ih]
      _ = _ := by
            apply sum_congr rfl
            intro a _
            rw [right_step]

private abbrev Y : S := PowerSeries.X
private def gaussianSeries (h : ℕ) : S := PowerSeries.mk fun j => qbinom (h+j) j

private lemma other_pascal (d a : ℕ) :
    qbinom (d+1) (a+1) = qbinom d (a+1) + Polynomial.X^(d-a)*qbinom d a := by
  rw [qbinom]
  linear_combination -(lower_ratio d a)

private lemma series_step (h : ℕ) :
    gaussianSeries h = (1-Y*q^(h+1))*gaussianSeries (h+1) := by
  have expr (d : ℕ) (g : S) :
      (1-Y*q^d)*g = g - PowerSeries.C ((Polynomial.X : R)^d)*(Y*g) := by
    rw [map_pow]
    ring
  rw [expr]
  apply PowerSeries.ext
  intro j
  rw [map_sub, PowerSeries.coeff_C_mul, ← pow_one Y, PowerSeries.coeff_X_pow_mul']
  simp only [gaussianSeries, PowerSeries.coeff_mk]
  cases j with
  | zero => simp [qbinom]
  | succ j =>
    simp only [Nat.succ_sub_one, Nat.succ_le_succ_iff, Nat.zero_le, if_true]
    have H := other_pascal (h+j+1) j
    rw [show h+j+1-j=h+1 by omega] at H
    rw [show h+(j+1) = h+j+1 by omega,
      show (h+1)+(j+1) = (h+j+1)+1 by omega, show h+1+j = h+j+1 by omega]
    exact eq_sub_iff_add_eq.mpr H.symm

private lemma raise_series (h d : ℕ) :
    gaussianSeries h = tail d (Y*q^(h+1))*gaussianSeries (h+d) := by
  induction d with
  | zero => simp [tail]
  | succ d ih =>
    calc
      gaussianSeries h = tail d (Y*q^(h+1)) *
          ((1-Y*q^(h+d+1))*gaussianSeries (h+d+1)) := by
            exact ih.trans (congrArg (fun s => tail d (Y*q^(h+1))*s) (series_step (h+d)))
      _ = _ := by
            simp only [tail, prod_range_succ]
            rw [show h+d+1 = (h+1)+d by omega, pow_add]
            ring

private lemma specialize_left {a A : ℕ} (ha : a ≤ A) (k : ℕ) :
    B A a * leftWeight A a Y (q^k) (q^A) * gaussianSeries (2*A) =
    PowerSeries.C (qbinom A a * (Polynomial.X:R)^(a^2+k*a)) *
      (Y^a*gaussianSeries (A+a)) := by
  have H := raise_series (A+a) (A-a)
  rw [show A+a+(A-a)=2*A by omega] at H
  rw [H]
  unfold leftWeight
  rw [show A+a+1 = A+(a+1) by omega, pow_add q A]
  rw [show Y*(q^A*q^(a+1)) = Y*q^A*q^(a+1) by ring]
  simp only [map_mul, map_pow, mul_pow, ← pow_mul, pow_add]
  unfold B q
  ring

private lemma specialize_right (a A k : ℕ) (hk : k ≤ A) :
    rightWeight a Y (q^k) (q^A) =
    (q^(a^2+k*a)*Y^a) * PowerSeries.C (qbinom (A-k) a * qPoch a) := by
  rw [q_cancel]
  by_cases h : a ≤ A-k
  · unfold rightWeight
    have hfactor (i : ℕ) (hi : i ∈ range a) :
        q^(i+1)*Y*(q^i*q^k-q^A) =
        (q^(2*i+1+k)*Y)*PowerSeries.C (1-(Polynomial.X:R)^(A-k-i)) := by
      have hid : i+k+(A-k-i) = A := by have := mem_range.mp hi; omega
      rw [map_sub, map_one, map_pow]
      change _ = (q^(2*i+1+k)*Y)*(1-q^(A-k-i))
      nth_rw 1 [← hid]
      rw [pow_add q (i+k), pow_add q i k, show 2*i+1+k=(i+1)+i+k by omega,
          pow_add q (i+1+i), pow_add q (i+1)]
      ring
    rw [prod_congr rfl hfactor, prod_mul_distrib, ← map_prod]
    congr 1
    rw [prod_mul_distrib, prod_const, card_range]
    congr 1
    rw [Finset.prod_pow_eq_pow_sum]
    congr 1
    clear hfactor h
    induction a with
    | zero => simp
    | succ a ih =>
      rw [sum_range_succ]
      rw [ih]
      ring
  · have hi : A-k ∈ range a := mem_range.mpr (by omega)
    have hp : (∏ i ∈ range a, (1-(Polynomial.X:R)^(A-k-i))) = 0 := by
      apply prod_eq_zero hi
      simp
    rw [hp, map_zero, mul_zero]
    unfold rightWeight
    apply prod_eq_zero hi
    rw [← pow_add, Nat.sub_add_cancel hk, sub_self, mul_zero]

private lemma series_transform (A k : ℕ) (hk : k ≤ A) :
    (∑ a ∈ range (A+1), PowerSeries.C (qbinom A a * (Polynomial.X:R)^(a^2+k*a)) *
        (Y^a*gaussianSeries (A+a))) =
    ∑ a ∈ range (A+1), PowerSeries.C (qbinom A a *
        ((Polynomial.X:R)^(a^2+k*a) * (qbinom (A-k) a * qPoch a))) *
        (Y^a*gaussianSeries (2*A)) := by
  have H := congrArg (fun w : S => w * gaussianSeries (2*A))
    (finite_transform A Y (q^k) (q^A))
  simp only [sum_mul] at H
  calc
    _ = ∑ a ∈ range (A+1), B A a * leftWeight A a Y (q^k) (q^A) *
          gaussianSeries (2*A) := by
        apply sum_congr rfl
        intro a ha
        exact (specialize_left (Nat.le_of_lt_succ (mem_range.mp ha)) k).symm
    _ = _ := H
    _ = _ := by
        apply sum_congr rfl
        intro a _
        rw [specialize_right a A k hk]
        simp only [B, q, map_mul, map_pow]
        ring

private lemma series_coeff (A j : ℕ) (weight : ℕ → R) (height : ℕ → ℕ) :
    PowerSeries.coeff j (∑ a ∈ range (A+1), PowerSeries.C (qbinom A a * weight a) *
        (Y^a*gaussianSeries (height a))) =
    ∑ a ∈ range (j+1), qbinom A a * weight a * qbinom (height a+(j-a)) (j-a) := by
  let f (a : ℕ) := qbinom A a * weight a * qbinom (height a+(j-a)) (j-a)
  calc
    _ = ∑ a ∈ range (A+1), if a ≤ j then f a else 0 := by
      rw [map_sum]
      apply sum_congr rfl
      intro a _
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
      by_cases h : a ≤ j <;> simp [h, f, gaussianSeries]
    _ = ∑ a ∈ range (j+1), f a := by
      by_cases h : A ≤ j
      · calc
          _ = ∑ a ∈ range (A+1), f a := by
            apply sum_congr rfl
            intro a ha
            exact if_pos (by have := mem_range.mp ha; omega)
          _ = _ := by
            apply sum_subset (range_mono (by omega))
            intro a _ ha
            have hlt : A < a := by simpa using ha
            simp [f, qzero hlt]
      · calc
          _ = ∑ a ∈ range (j+1), if a ≤ j then f a else 0 := by
            symm
            apply sum_subset (range_mono (by omega))
            intro a _ ha
            exact if_neg (by simpa using ha)
          _ = _ := by
            apply sum_congr rfl
            intro a ha
            exact if_pos (by have := mem_range.mp ha; omega)

private lemma inner_identity (A k j : ℕ) (hk : k ≤ A) :
    (∑ a ∈ range (j+1), (Polynomial.X:R)^(a^2+k*a) * qbinom A a * qbinom (A+j) (j-a)) =
    ∑ a ∈ range (j+1), (Polynomial.X:R)^(a^2+k*a) * qbinom (2*A+(j-a)) (j-a) *
      qbinom A a * qbinom (A-k) a * qPoch a := by
  have H := congrArg (PowerSeries.coeff j) (series_transform A k hk)
  rw [series_coeff A j (fun a => (Polynomial.X:R)^(a^2+k*a)) (fun a => A+a),
      series_coeff A j (fun a => (Polynomial.X:R)^(a^2+k*a)*(qbinom (A-k) a*qPoch a))
        (fun _ => 2*A)] at H
  calc
    _ = ∑ a ∈ range (j+1), qbinom A a * (Polynomial.X:R)^(a^2+k*a) *
        qbinom (A+a+(j-a)) (j-a) := by
      apply sum_congr rfl
      intro a ha
      rw [show A+a+(j-a)=A+j by have := mem_range.mp ha; omega]
      ring
    _ = _ := H
    _ = _ := by
      apply sum_congr rfl
      intro a _
      ring

end
end ZudilinBase

open Finset Polynomial OMA.S_mo_85863 in
theorem OMA.solution : OMA.R_mo_85863_R1.H1 := by
  intro n k
  unfold U
  simp only [Nat.add_zero]
  apply sum_congr rfl
  intro j hj
  have hjn : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
  apply congrArg (fun w : ℤ[X] => (X^(j^2+k*j)*qbinom (n+k-j) k)*w)
  have H := (ZudilinBase.inner_identity (n+k-j) k j (by omega)).symm
  rw [show n+k-j+j=n+k by omega, show n+k-j-k=n-j by omega] at H
  refine Eq.trans ?_ H
  apply sum_congr rfl
  intro a ha
  rw [show 2*n+2*k-j-a=2*(n+k-j)+(j-a) by have := mem_range.mp ha; omega]
