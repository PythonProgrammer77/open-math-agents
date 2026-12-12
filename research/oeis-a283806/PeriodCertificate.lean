import OMAStatements.S_oeis_a283806

namespace RieselTransfer
open OMA.S_oeis_a283806

def covers (n : ℕ) (S : Finset ℕ) := ∀ k ≥ 1, ∃ q ∈ S, n * 2^k ≡ 1 [MOD q]

theorem lift_cover {u v : ℕ} {S : Finset ℕ} (h : covers u S)
    (hv : ∀ q ∈ S, v ≡ u [MOD q]) : covers v S := by
  intro k hk
  obtain ⟨q,hq,good⟩ := h k hk
  exact ⟨q,hq,((hv q hq).mul_right _).trans good⟩

theorem riesel_of_cover {n : ℕ} {S : Finset ℕ} (h : covers n S) (odd : Odd n)
    (hs : ∀ q ∈ S, q.Prime) (big : ∀ q ∈ S, q < n) : InA101036 n := by
  have convert (k : ℕ) (hk : k ≥ 1) : ∃ q ∈ S, q ∣ n*2^k-1 ∧ q < n*2^k-1 := by
    obtain ⟨q,hq,hm⟩ := h k hk
    have qq := (hs q hq).two_le
    have b := big q hq
    have t : 2 ≤ 2^k := by have := Nat.pow_le_pow_right (by decide : 0 < 2) hk; simpa using this
    have large : q < n*2^k-1 := by have := Nat.mul_le_mul_left n t; omega
    exact ⟨q,hq,(Nat.modEq_iff_dvd' (by omega : 1 ≤ n*2^k)).mp hm.symm,large⟩
  refine ⟨odd,?_,S,hs,?_⟩
  · intro k hk pr
    obtain ⟨q,hq,hd,lt⟩ := convert k hk
    have eq := (Nat.prime_dvd_prime_iff_eq (hs q hq) pr).mp hd
    omega
  · intro k hk
    obtain ⟨q,hq,hd,_⟩ := convert k hk
    exact ⟨q,hq,hd⟩

/-- A positive exceptional prime at a sufficiently large power of two is necessarily unique:
all smaller differences exceed every proper covering prime. -/
theorem one_difference {p J : ℕ} {S : Finset ℕ} (hp : p.Prime) (hodd : Odd (2^(J+1)+p))
    (bound : ∀ q ∈ S, q < 2^J) (pbound : p < 2^(J+1))
    (hdiv : ∀ i, 2^i < 2^(J+1)+p → ∃ q ∈ S, q.Prime ∧ q ∣ 2^(J+1)+p-2^i) :
    InA283806 (2^(J+1)+p) := by
  refine ⟨hodd,J+1,⟨by have := hp.pos; omega,by simpa using hp⟩,?_⟩
  rintro i ⟨hi,pr⟩
  rcases lt_trichotomy i (J+1) with low|eq|up
  · obtain ⟨q,hq,qp,hd⟩ := hdiv i hi
    have same := (Nat.prime_dvd_prime_iff_eq qp pr).mp hd
    have lim := bound q hq
    have a : 2^i ≤ 2^J := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at same
    have := hp.pos
    omega
  · exact eq
  · have e : 2^(J+1+1) ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_succ] at e
    omega

#print axioms lift_cover
#print axioms riesel_of_cover
#print axioms one_difference
end RieselTransfer
namespace RieselTransfer

/-- If one member of an exponent class has a covering divisor, the two h-th
powers agree whenever the step has order dividing h. -/
theorem class_obstruction {R : Type*} [CommRing R] (A P U : R) (s h : ℕ)
    (period : U^h=1) (hit : A*U^s+P=1) : A^h=(1-P)^h := by
  have e : A*U^s=1-P := by rw [← hit]; ring
  have powE := congrArg (fun t : R => t^h) e
  rw [mul_pow, ← pow_mul, Nat.mul_comm s h, pow_mul, period, one_pow, mul_one] at powE
  exact powE

/-- For the small-period part, the residue of every member of the class is the same. -/
theorem small_class {R : Type*} [CommMonoid R] (x : R) (j b s : ℕ) (h : x^b=1) :
    x^(j+b*s)=x^j := by rw [pow_add,pow_mul,h,one_pow,mul_one]

#print axioms class_obstruction
#print axioms small_class
end RieselTransfer
namespace RieselTransfer
open OMA.S_oeis_a283806

/-- Translate a covering of positive exponents to divisibility of every positive difference. -/
theorem difference_cover {n L : ℕ} {S : Finset ℕ} (hL : 0 < L) (h : covers n S)
    (hs : ∀ q ∈ S, q.Prime) (period : ∀ q ∈ S, 2^L ≡ 1 [MOD q]) :
    ∀ i, 2^i < n → ∃ q ∈ S, q.Prime ∧ q ∣ n-2^i := by
  intro i hi
  let k := L*(i+1)-i
  have li : i+1 ≤ L*(i+1) := Nat.le_mul_of_pos_left _ hL
  have hk : 1 ≤ k := by dsimp [k]; omega
  have ki : k+i = L*(i+1) := by dsimp [k]; omega
  obtain ⟨q,hq,good⟩ := h k hk
  have ord : 2^(k+i) ≡ 1 [MOD q] := by
    rw [ki,pow_mul]; simpa using (period q hq).pow (i+1)
  have m1 : n*2^(k+i) ≡ 2^i [MOD q] := by
    rw [pow_add,← Nat.mul_assoc]; simpa using good.mul_right (2^i)
  have m2 : n*2^(k+i) ≡ n [MOD q] := by simpa using ord.mul_left n
  exact ⟨q,hq,hs q hq,(Nat.modEq_iff_dvd' hi.le).mp (m1.symm.trans m2)⟩

/-- A single covered coefficient with any prime difference gives genuine counterexamples
with arbitrarily large coefficients, even when the original difference was not unique. -/
theorem amplify {p j L : ℕ} {S : Finset ℕ} (hp : p.Prime) (podd : Odd p)
    (hL : 0 < L) (hs : ∀ q ∈ S, q.Prime) (period : ∀ q ∈ S, 2^L ≡ 1 [MOD q])
    (old : covers (2^j+p) S) (B : ℕ) :
    ∃ n ≥ B, InA283806 n ∧ InA101036 n := by
  let C := (∑ q ∈ S, q) + p + B + 2
  let J := j + L*(C+2)
  have Jlarge : C+2 ≤ J := by
    have := Nat.le_mul_of_pos_left (C+2) hL
    dsimp [J]; omega
  let x := J-1
  have ident : x+1 = J := by dsimp [x]; omega
  have bC : C < 2^x := by have := (Nat.lt_two_pow_self (n:=x)); dsimp [x] at *; omega
  have great (q : ℕ) (hq : q ∈ S) : q < 2^x := by
    have hq' : q ≤ ∑ q ∈ S,q := Finset.single_le_sum_of_canonicallyOrdered (f:=fun t : ℕ => t) hq
    dsimp [C] at bC; omega
  have bbig : p < 2^(x+1) := by rw [pow_succ]; dsimp [C] at bC; omega
  have lifted : covers (2^(x+1)+p) S := by
    apply lift_cover old
    intro q hq
    have one : 2^(L*(C+2)) ≡ 1 [MOD q] := by
      rw [pow_mul]; simpa using (period q hq).pow (C+2)
    rw [ident]; dsimp [J]; rw [pow_add]
    apply Nat.ModEq.add_right
    simpa using one.mul_left (2^j)
  have odd : Odd (2^(x+1)+p) := by
    obtain ⟨v,w⟩ := podd
    exact ⟨2^x+v,by rw [pow_succ,w]; ring⟩
  refine ⟨2^(x+1)+p,?_,one_difference hp odd great bbig (difference_cover hL lifted hs period),?_⟩
  · rw [pow_succ]; dsimp [C] at bC; omega
  · apply riesel_of_cover lifted odd hs
    intro q hq
    have := great q hq
    rw [pow_succ]
    omega

#print axioms difference_cover
#print axioms amplify
end RieselTransfer
namespace RieselTransfer
open OMA.S_oeis_a283806

theorem finite_cover {n L : ℕ} {S : Finset ℕ} (hL : 0 < L)
    (hper : ∀ q ∈ S, 2^L ≡ 1 [MOD q])
    (small : ∀ t < L, ∃ q ∈ S, n * 2^t ≡ 1 [MOD q]) : covers n S := by
  intro k _
  obtain ⟨q,hq,hit⟩ := small (k%L) (Nat.mod_lt _ hL)
  refine ⟨q,hq,?_⟩
  have ord : 2^(L*(k/L)) ≡ 1 [MOD q] := by rw [pow_mul]; simpa using (hper q hq).pow (k/L)
  have rewriteK : 2^k = 2^(k%L)*2^(L*(k/L)) := by rw [←pow_add,Nat.mod_add_div]
  rw [rewriteK,← Nat.mul_assoc]
  simpa using hit.mul ord

/-- Once every residue has a gcd obstruction in a single period, the original
positive-difference and covering requirements follow, with no further search. -/
theorem certificate_disproof {p j L : ℕ} (hp : p.Prime) (po : Odd p) (hL : 0 < L)
    (check : ∀ t ∈ Finset.range L, Nat.gcd ((2^j+p)*2^t-1) (2^L-1) ≠ 1) :
    ¬ (type_of% @OMA.S_oeis_a283806.main) := by
  let M := 2^L-1
  have aux : 2 ≤ 2^L := by have := Nat.pow_le_pow_right (by decide : 0 < 2) hL; simpa using this
  have pos : M ≠ 0 := by dsimp [M]; omega
  have hper (q : ℕ) (hq : q ∈ M.primeFactors) : 2^L ≡ 1 [MOD q] :=
    ((Nat.modEq_iff_dvd' (by omega : 1 ≤ 2^L)).mpr (Nat.dvd_of_mem_primeFactors hq)).symm
  have old : covers (2^j+p) M.primeFactors := by
    apply finite_cover hL hper
    intro t ht
    obtain ⟨q,qp,d⟩ := Nat.exists_prime_and_dvd (check t (Finset.mem_range.mpr ht))
    have dm : q ∣ M := d.trans (Nat.gcd_dvd_right _ _)
    have dv : q ∣ (2^j+p)*2^t-1 := d.trans (Nat.gcd_dvd_left _ _)
    have z : 0 < (2^j+p)*2^t := by positivity
    exact ⟨q,Nat.mem_primeFactors.mpr ⟨qp,dm,pos⟩,((Nat.modEq_iff_dvd' z).mpr dv).symm⟩
  obtain ⟨n,_,left,right⟩ := amplify hp po hL (fun _ h => Nat.prime_of_mem_primeFactors h) hper old 1
  exact fun claim => claim n left right

#print axioms certificate_disproof
end RieselTransfer
