import OMAStatements.S_oeis_a078615


namespace TwoPrimeExtension
open OMA.S_oeis_a078615 ArithmeticFunction

/-- Modulo the square of its base, a nonconstant geometric sum starts with 1+p. -/
lemma geom_mod_square (p a : ℕ) : (∑ i ∈ Finset.range (a+2), p^i) ≡ 1+p [MOD p^2] := by
  induction a with
  | zero => simp [Finset.sum_range_succ, Nat.ModEq]
  | succ a ih =>
    rw [show a+1+2 = (a+2)+1 by omega, Finset.sum_range_succ]
    have h : p^(a+2) ≡ 0 [MOD p^2] := Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow p (by omega))
    simpa using ih.add h

/-- The prime q directly determines its squared residue, independently of its magnitude. -/
lemma square_one {K q : ℕ} (hq : 0 < q) (h : K ∣ q+1) : q^2 ≡ 1 [MOD K] := by
  symm
  apply (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hq)).mpr
  calc K ∣ (q+1)*(q-1) := dvd_mul_of_dvd_left h _
       _ = q^2-1 := by cases q with
                      | zero => omega
                      | succ q => simp only [Nat.succ_sub_one]
                                  have eq : (q+1+1)*q+1=(q+1)^2 := by ring
                                  omega

/-- The remaining prefactor has a rigid residue modulo p²; in particular c=A is impossible. -/
theorem cofactor_residue {A c p q a : ℕ} (hq : 0 < q) (h : p^2 ∣ q+1)
    (balance : A * (∑ i ∈ Finset.range (a+2), p^i) = c*q^2) :
    A*(1+p) ≡ c [MOD p^2] := by
  calc A*(1+p) ≡ A*(∑ i ∈ Finset.range (a+2), p^i) [MOD p^2] := (geom_mod_square p a).symm.mul_left _
       _ = c*q^2 := balance
       _ ≡ c [MOD p^2] := by simpa using (square_one hq h).mul_left c

#print axioms geom_mod_square
#print axioms cofactor_residue
end TwoPrimeExtension

namespace TwoPrimeExtension
open OMA.S_oeis_a078615 ArithmeticFunction

lemma geom_coprime (p a : ℕ) (hp : p.Prime) : p.Coprime (∑ i ∈ Finset.range (a+2), p^i) := by
  have pp : p ∣ p^2 := dvd_pow_self _ (by decide)
  have hm := (geom_mod_square p a).of_dvd pp
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have h' : p ∣ 1+p := (hm.dvd_iff (dvd_refl p)).mp hd
  exact hp.not_dvd_one ((Nat.dvd_add_iff_left (dvd_refl p)).mpr h')

lemma coefficient {A B p q a : ℕ} (hp : p.Prime) (hq : 0 < q) (hA : ¬ p ∣ A)
    (balance : A*(∑ i ∈ Finset.range (a+2), p^i)*(q+1) = B*p^2*q^2) :
    ∃ c, c ∣ B ∧ A*(1+p) ≡ c [MOD p^2] := by
  let S := ∑ i ∈ Finset.range (a+2), p^i
  change A*S*(q+1)=B*p^2*q^2 at balance
  have pc : (p^2).Coprime (A*S) := Nat.Coprime.pow_left 2 ((hp.coprime_iff_not_dvd.mpr hA).mul_right (geom_coprime p a hp))
  have pd : p^2 ∣ q+1 := pc.dvd_of_dvd_mul_left (balance ▸ dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have qc : (q^2).Coprime (q+1) := Nat.Coprime.pow_left 2 (Nat.coprime_self_add_right.mpr (by simp))
  have qd : q^2 ∣ A*S := qc.dvd_of_dvd_mul_right (balance ▸ dvd_mul_left _ _)
  obtain ⟨c,hc⟩ := qd
  obtain ⟨d,hd⟩ := pd
  have eq : (c*d)*(p^2*q^2) = B*(p^2*q^2) := by
    calc (c*d)*(p^2*q^2) = (q^2*c)*(p^2*d) := by ring
         _ = (A*S)*(q+1) := by rw [hc,hd]
         _ = B*(p^2*q^2) := by rw [balance]; ring
  have eq' := Nat.mul_right_cancel (by have := hp.pos; positivity : 0<p^2*q^2) eq
  exact ⟨c,⟨d,eq'.symm⟩,cofactor_residue hq ⟨d,hd⟩ (by simpa [S,mul_comm] using hc)⟩

/-- For each fixed core, the size of the remaining prime has an explicit bound,
independent of its exponent and of the size of the singly occurring prime. -/
theorem prime_bound {A B p q a : ℕ} (hp : p.Prime) (hq : 0 < q) (hA : 0 < A) (hB : 0 < B)
    (balance : A*(∑ i ∈ Finset.range (a+2),p^i)*(q+1) = B*p^2*q^2) : p ≤ max A B := by
  by_contra! ht
  have Ap : A<p := by omega
  have Bp : B<p := by omega
  have ndiv : ¬ p ∣ A := fun hd => (not_le_of_gt Ap) (Nat.le_of_dvd hA hd)
  obtain ⟨c,cd,hm⟩ := coefficient hp hq ndiv balance
  have cp : c<p := lt_of_le_of_lt (Nat.le_of_dvd hB cd) Bp
  have pp : p ∣ p^2 := dvd_pow_self _ (by decide)
  have first : 1+p ≡ 1 [MOD p] := by simp [Nat.ModEq]
  have reduced : A ≡ c [MOD p] := by simpa using (first.mul_left A).symm.trans (hm.of_dvd pp)
  have cA : A=c := by simpa [Nat.ModEq,Nat.mod_eq_of_lt Ap,Nat.mod_eq_of_lt cp] using reduced
  rw [←cA] at hm
  have cop : (p^2).Coprime A := Nat.Coprime.pow_left 2 (hp.coprime_iff_not_dvd.mpr ndiv)
  have bad : 1+p ≡ 1 [MOD p^2] := Nat.ModEq.cancel_left_of_coprime cop (by simpa using hm)
  have div : p^2 ∣ p := by simpa using (Nat.modEq_iff_dvd' (by omega : 1≤1+p)).mp bad.symm
  have low := Nat.le_of_dvd hp.pos div
  have := hp.two_le
  nlinarith

lemma rad_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hc : m.Coprime n) : rad (m*n)=rad m*rad n := by
  unfold rad
  rw [Nat.primeFactors_mul hm hn,Finset.prod_union hc.disjoint_primeFactors]

/-- The algebraic bound applies directly to a solution in the registered definitions. -/
theorem solution_prime_bound {m p q k : ℕ} (hm : 0 < m) (hp : p.Prime) (hq : q.Prime)
    (mp : m.Coprime p) (mq : m.Coprime q) (pq : p.Coprime q)
    (sol : OMA.S_oeis_a078615.a (m*p^(k+1)*q) = sigma 1 (m*p^(k+1)*q)) :
    p ≤ max (sigma 1 m) (rad m ^ 2) := by
  have mp' := mp.pow_right (k+1)
  have mq' := mq.mul_left (pq.pow_left (k+1))
  have rp : rad (p^(k+1))=p := by simp [rad,Nat.primeFactors_pow _ (by omega : k+1≠0),hp.primeFactors]
  have rq : rad q=q := by simp [rad,hq.primeFactors]
  have sq : sigma 1 q= q+1 := by simpa [Finset.sum_range_succ,add_comm] using @sigma_one_apply_prime_pow q 1 hq
  rw [OMA.S_oeis_a078615.a,rad_mul (Nat.mul_ne_zero hm.ne' (pow_ne_zero _ hp.ne_zero)) hq.ne_zero mq',
      rad_mul hm.ne' (pow_ne_zero _ hp.ne_zero) mp',rp,rq,isMultiplicative_sigma.map_mul_of_coprime mq',
      isMultiplicative_sigma.map_mul_of_coprime mp',sigma_one_apply_prime_pow hp,sq] at sol
  have rb : 0 < rad m := by unfold rad; apply Finset.prod_pos; intro i hi; exact (Nat.prime_of_mem_primeFactors hi).pos
  apply prime_bound hp hq.pos (sigma_pos 1 m hm.ne') (by positivity)
  calc _ = (rad m * p * q)^2 := sol.symm
       _ = _ := by ring

#print axioms prime_bound
#print axioms solution_prime_bound
end TwoPrimeExtension

namespace TwoPrimeExtension
open ArithmeticFunction OMA.S_oeis_a078615

/-- If the two removed prime powers are both squares, an Archimedean estimate bounds the smaller prime. -/
theorem two_squares {A B p q : ℕ} (hA : 0 < A) (p2 : 2 ≤ p) (pq : p ≤ q)
    (balance : A*(p^2+p+1)*(q^2+q+1) = B*p^2*q^2) : p ≤ 5*A := by
  have ppos : 0 < p := by omega
  have qpos : 0 < q := by omega
  have Bgt : A < B := by
    have h : A*(p^2*q^2) < B*(p^2*q^2) := by
      calc A*(p^2*q^2) < A*((p^2+p+1)*(q^2+q+1)) := Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega : p^2 < p^2+p+1) (by positivity : 0 < q^2)) (Nat.mul_le_mul_left _ (by omega : q^2 ≤ q^2+q+1))) hA
           _ = _ := by simpa only [Nat.mul_assoc] using balance
    exact Nat.lt_of_mul_lt_mul_right h
  have dom : (q^2+q+1)*p^2 ≤ (p^2+p+1)*q^2 := by
    have h1 := Nat.mul_le_mul_left (p*q) pq
    have h2 := Nat.pow_le_pow_left pq 2
    nlinarith only [h1,h2]
  have cap : B*(p^4) ≤ A*(p^2+p+1)^2 := by
    apply fun h => Nat.le_of_mul_le_mul_right h (by positivity : 0 < q^2)
    calc B*p^4*q^2 = (B*p^2*q^2)*p^2 := by ring
         _ = A*(p^2+p+1)*((q^2+q+1)*p^2) := by rw [←balance]; ring
         _ ≤ A*(p^2+p+1)*((p^2+p+1)*q^2) := Nat.mul_le_mul_left _ dom
         _ = A*(p^2+p+1)^2*q^2 := by ring
  have poly : (p^2+p+1)^2 ≤ p^4+5*p^3 := by
    obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le p2
    rw [hz]; ring_nf; omega
  have lo := Nat.mul_le_mul_right (p^4) Bgt
  have hi := Nat.mul_le_mul_left A poly
  have red : p*p^3 ≤ (5*A)*p^3 := by nlinarith only [cap,lo,hi]
  exact Nat.le_of_mul_le_mul_right red (by positivity : 0 < p^3)

#print axioms two_squares
end TwoPrimeExtension

namespace TwoPrimeExtension
open ArithmeticFunction OMA.S_oeis_a078615

private abbrev S (p k : ℕ) := sigma 1 (p^k)

private lemma low (p k : ℕ) (hp : p.Prime) : p^k ≤ S p k := by
  rw [S,sigma_one_apply_prime_pow hp]
  exact Finset.single_le_sum_of_canonicallyOrdered (f:=fun i => p^i) (Finset.mem_range.mpr (by omega))

private lemma S1 {p : ℕ} (h : p.Prime) : S p 1=p+1 := by
  rw [S,sigma_one_apply_prime_pow h]; simp [Finset.sum_range_succ,add_comm]
private lemma S2 {p : ℕ} (h : p.Prime) : S p 2=p^2+p+1 := by simp [S,sigma_one_apply_prime_pow h,Finset.sum_range_succ,add_assoc,add_comm,add_left_comm]

private lemma one_bounds {A B p q a : ℕ} (hp : p.Prime) (hq : q.Prime) (Apos : 0 < A) (Bpos : 0 < B)
    (h : A*S p (a+1)*S q 1=B*p^2*q^2) : p ≤ max A B ∧ q ≤ B*p^2 := by
  rw [S1 hq] at h
  have co : (q+1).Coprime (q^2) := Nat.Coprime.pow_right 2 (Nat.coprime_self_add_left.mpr (by simp))
  have d : q+1 ∣ B*p^2 := co.dvd_of_dvd_mul_right (h ▸ dvd_mul_left _ _)
  have qle := Nat.le_of_dvd (by have := hp.pos; positivity : 0 < B*p^2) d
  exact ⟨prime_bound hp hq.pos Apos Bpos (by simpa [S,sigma_one_apply_prime_pow hp] using h),by omega⟩

private lemma partner {A B p q i j : ℕ} (hp : p.Prime) (hq : q.Prime) (Apos : 0 < A)
    (h : A*S p (i+2)*S q (j+2)=B*p^2*q^2) : q ≤ B*p^2 := by
  have co : q.Coprime (S q (j+2)) := by simpa [S,sigma_one_apply_prime_pow hq] using geom_coprime q (j+1) hq
  have d : q^2 ∣ A*S p (i+2) := (co.pow_left 2).dvd_of_dvd_mul_right (h ▸ dvd_mul_left _ _)
  have hpos : 0 < S p (i+2) := sigma_pos _ _ (pow_ne_zero _ hp.ne_zero)
  have le := Nat.le_of_dvd (Nat.mul_pos Apos hpos) d
  have sqle : q^2 ≤ S q (j+2) := (Nat.pow_le_pow_right hq.pos (by omega)).trans (low q _ hq)
  have upper : A*S p (i+2) ≤ B*p^2 := Nat.le_of_mul_le_mul_right (calc
    A*S p (i+2)*q^2 ≤ A*S p (i+2)*S q (j+2) := Nat.mul_le_mul_left _ sqle
    _ = _ := h) (by have := hq.pos; positivity)
  exact (Nat.le_self_pow (by decide) q).trans (le.trans upper)

private lemma cube_bound {A B p q i j : ℕ} (hp : p.Prime) (hq : q.Prime) (Apos : 0 < A)
    (h : A*S p (i+3)*S q (j+2)=B*p^2*q^2) : p ≤ B := by
  have x : p^3 ≤ S p (i+3) := (Nat.pow_le_pow_right hp.pos (by omega)).trans (low p _ hp)
  have y : q^2 ≤ S q (j+2) := (Nat.pow_le_pow_right hq.pos (by omega)).trans (low q _ hq)
  apply fun e => Nat.le_of_mul_le_mul_right e (by have := hp.pos; have := hq.pos; positivity : 0 < p^2*q^2)
  calc p*(p^2*q^2) = p^3*q^2 := by ring
       _ ≤ S p (i+3)*S q (j+2) := Nat.mul_le_mul x y
       _ ≤ A*(S p (i+3)*S q (j+2)) := Nat.le_mul_of_pos_left _ Apos
       _ = B*(p^2*q^2) := by simpa [Nat.mul_assoc] using h

private lemma either_small {A B p q i j : ℕ} (hp : p.Prime) (hq : q.Prime) (Apos : 0 < A)
    (h : A*S p (i+2)*S q (j+2)=B*p^2*q^2) : p ≤ max (5*A) B ∨ q ≤ max (5*A) B := by
  have sw : A*S q (j+2)*S p (i+2)=B*q^2*p^2 := by simpa only [mul_assoc,mul_comm,mul_left_comm] using h
  cases i with
  | succ a => exact Or.inl ((cube_bound hp hq Apos h).trans (le_max_right _ _))
  | zero => cases j with
    | succ b => exact Or.inr ((cube_bound hq hp Apos sw).trans (le_max_right _ _))
    | zero =>
      rcases le_total p q with l|l
      · exact Or.inl ((two_squares Apos hp.two_le l (by simpa [S2 hp,S2 hq] using h)).trans (le_max_left _ _))
      · exact Or.inr ((two_squares Apos hq.two_le l (by simpa [S2 hp,S2 hq] using sw)).trans (le_max_left _ _))

/-- Both additional primes have a bound depending only on A and B. Neither exponent is restricted. -/
theorem two_prime_bound {A B p q i j : ℕ} (hp : p.Prime) (hq : q.Prime) (Apos : 0 < A) (Bpos : 0 < B)
    (h : A*sigma 1 (p^(i+1))*sigma 1 (q^(j+1))=B*p^2*q^2) :
    let H := max (5*A) B
    p ≤ B*H^2 ∧ q ≤ B*H^2 := by
  let H := max (5*A) B
  have Hpos : 0 < H := lt_of_lt_of_le Bpos (le_max_right _ _)
  have relax : max A B ≤ H := max_le_max (by omega) le_rfl
  have bound {x y : ℕ} (xH : x≤H) (yl : y≤B*x^2) : x≤B*H^2 ∧ y≤B*H^2 := by
    exact ⟨xH.trans ((Nat.le_self_pow (by decide) H).trans (Nat.le_mul_of_pos_left _ Bpos)),yl.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left xH 2))⟩
  have sw : A*S q (j+1)*S p (i+1)=B*q^2*p^2 := by simpa only [S,mul_assoc,mul_comm,mul_left_comm] using h
  cases j with
  | zero => obtain ⟨l,r⟩ := one_bounds hp hq Apos Bpos h; exact bound (l.trans relax) r
  | succ j => cases i with
    | zero => obtain ⟨l,r⟩ := one_bounds hq hp Apos Bpos sw; exact (bound (l.trans relax) r).symm
    | succ i =>
      rcases either_small hp hq Apos h with l|l
      · exact bound l (partner hp hq Apos h)
      · exact (bound l (partner hq hp Apos sw)).symm

#print axioms two_prime_bound
end TwoPrimeExtension

namespace TwoPrimeExtension
open ArithmeticFunction OMA.S_oeis_a078615

/-- Every De Koninck solution obtained by adding two prime powers to a fixed positive core
has this explicit bound. The primes and their positive exponents are arbitrary. -/
theorem solution_bound {m p q i j : ℕ} (hm : 0 < m) (hp : p.Prime) (hq : q.Prime)
    (mp : m.Coprime p) (mq : m.Coprime q) (pq : p.Coprime q)
    (sol : a (m*p^(i+1)*q^(j+1)) = sigma 1 (m*p^(i+1)*q^(j+1))) :
    let B := rad m ^ 2
    let H := max (5 * sigma 1 m) B
    m*p^(i+1)*q^(j+1) ≤ B*(B*H^2)^4 := by
  let B := rad m ^ 2
  let H := max (5 * sigma 1 m) B
  let n := m*p^(i+1)*q^(j+1)
  have mpos : 0 < n := by dsimp [n]; have := hp.pos; have := hq.pos; positivity
  have rb : 0 < rad m := by unfold rad; apply Finset.prod_pos; intro k hk; exact (Nat.prime_of_mem_primeFactors hk).pos
  have mp' := mp.pow_right (i+1)
  have mq' := (mq.mul_left (pq.pow_left (i+1))).pow_right (j+1)
  have prime_rad (r k : ℕ) (pr : r.Prime) : rad (r^(k+1))=r := by simp [rad,Nat.primeFactors_pow _ (by omega : k+1 ≠ 0),pr.primeFactors]
  have rn : a n = B*p^2*q^2 := by
    dsimp [n,a,B]
    rw [rad_mul (Nat.mul_ne_zero hm.ne' (pow_ne_zero _ hp.ne_zero)) (pow_ne_zero _ hq.ne_zero) mq',
        rad_mul hm.ne' (pow_ne_zero _ hp.ne_zero) mp',prime_rad _ _ hp,prime_rad _ _ hq]
    ring
  have sn : sigma 1 n = sigma 1 m*sigma 1 (p^(i+1))*sigma 1 (q^(j+1)) := by
    dsimp [n]; rw [isMultiplicative_sigma.map_mul_of_coprime mq',isMultiplicative_sigma.map_mul_of_coprime mp']
  obtain ⟨l,r⟩ := two_prime_bound hp hq (sigma_pos 1 m hm.ne') (by dsimp [B]; positivity : 0 < B) (sn.symm.trans (sol.symm.trans rn))
  change p ≤ B*H^2 at l
  change q ≤ B*H^2 at r
  have ns : n ≤ sigma 1 n := by
    rw [sigma_one_apply]
    exact Finset.single_le_sum_of_canonicallyOrdered (f:=id) (Nat.mem_divisors_self n mpos.ne')
  change n ≤ B*(B*H^2)^4
  calc n ≤ sigma 1 n := ns
       _ = B*(p^2*q^2) := by rw [←sol,rn,Nat.mul_assoc]
       _ ≤ B*((B*H^2)^2*(B*H^2)^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left l 2) (Nat.pow_le_pow_left r 2))
       _ = B*(B*H^2)^4 := by ring

#print axioms solution_bound
end TwoPrimeExtension
