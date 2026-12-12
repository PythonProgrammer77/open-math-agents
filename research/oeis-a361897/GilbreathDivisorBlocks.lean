import OMAStatements.S_oeis_a361897

/-!
# Block bounds for the Gilbreath transform of the divisor-count sequence

Partial results for OEIS A361897 by PythonProgrammer77, motivated by Theorem 1.6 of Chase, Hunter and Tao (arXiv:2607.08712). The characteristic-two difference identity and odd-divisor characterization are classical. The quantitative square-marker arguments below concern the divisor sequence. The deep-row odd-amplitude condition of the inverse theorem remains open.
-/


namespace DivisorGilbreath
open OMA.S_oeis_a361897

theorem step_parity (t i : ℕ) : G (t+1) i % 2 = (G t i + G t (i+1)) % 2 := by
  simp only [G]
  omega

theorem dyadic_parity (k t i : ℕ) :
    G (t+2^k) i % 2 = (G t i + G t (i+2^k)) % 2 := by
  induction k generalizing t i with
  | zero => simpa using step_parity t i
  | succ k ih =>
    rw [pow_succ, Nat.mul_two,← Nat.add_assoc, ih]
    have l := ih t i
    have r := ih t (i+2^k)
    rw [Nat.add_assoc] at r
    omega

/-- After an even block, both endpoints at the dyadic time must agree in parity. -/
theorem even_block_endpoints (k s t i len : ℕ) (h : s ≤ 2^k)
    (hlen : 2^k-s < len)
    (hb : ∀ j : ℕ, j<len → G (t+s) (i+j) % 2 = 0) :
    G t i % 2 = G t (i+2^k) % 2 := by
  have propagate (r : ℕ) (hr : r<len) :
      ∀ j : ℕ, j+r<len → G (t+s+r) (i+j) % 2 = 0 := by
    induction r with
    | zero => simpa using hb
    | succ r ih =>
      intro j hj
      rw [← Nat.add_assoc, step_parity]
      have a := ih (by omega) j (by omega)
      have b := ih (by omega) (j+1) (by omega)
      rw [← Nat.add_assoc] at b
      omega
  have a := propagate (2^k-s) hlen 0 (by omega)
  rw [show t+s+(2^k-s) = t+2^k by omega, Nat.add_zero, dyadic_parity] at a
  omega

end DivisorGilbreath

namespace DivisorGilbreath
open OMA.S_oeis_a361897

/-- At rows whose depth is a multiple of h=2^k, an isolated nonzero residue class
of initial values preserves its parity. -/
theorem isolated_stride (k s i : ℕ)
    (h : ∀ j, 1 ≤ j → j ≤ s → G 0 (i+j*2^k) % 2 = 0) :
    G (s*2^k) i % 2 = G 0 i % 2 := by
  induction s generalizing i with
  | zero => simp
  | succ s ih =>
    rw [Nat.succ_mul,dyadic_parity]
    have hl := ih i (fun j hj hs => h j hj (by omega))
    have hr := ih (i+2^k) (fun j hj hs => by
      simpa [Nat.succ_mul,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
        using h (j+1) (by omega) (by omega))
    have hrow := h 1 (by decide) (by omega)
    simp only [one_mul] at hrow
    omega

end DivisorGilbreath

namespace DivisorGilbreath
open OMA.S_oeis_a361897

theorem odd_divisor_iff {n : ℕ} (hn : 0<n) : n.divisors.card%2=1 ↔ IsSquare n := by
  constructor
  · intro h
    rw [Nat.card_divisors hn.ne'] at h
    conv => arg 1; rw [Nat.prod_primeFactors_pow_factorization hn.ne']
    apply Finset.isSquare_prod
    intro p hp
    have he : Even (n.factorization p) := by
      by_contra ho
      have odd := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp ho)
      have hd : 2 ∣ n.factorization p + 1 := by omega
      have hs := hd.trans (Finset.dvd_prod_of_mem (fun p => n.factorization p + 1) hp)
      omega
    obtain ⟨d,hd⟩ := he
    exact ⟨p^d, by rw [hd,pow_add]⟩
  · rintro ⟨x,rfl⟩
    have hx : x≠0 := by rintro rfl; simp at hn
    rw [Nat.card_divisors hn.ne',Nat.factorization_mul hx hx]
    have prod_odd (s : Finset ℕ) : Odd (∏ q ∈ s, ((x.factorization + x.factorization) q + 1)) := by
      induction s using Finset.induction_on with
      | empty => simp
      | insert q s h ih =>
        rw [Finset.prod_insert h]
        apply Odd.mul _ ih
        simp only [Finsupp.add_apply]
        exact ⟨x.factorization q, by omega⟩
    exact Nat.odd_iff.mp (prod_odd _)

theorem distinct_odd_squares {r u v : ℕ} (hu : Odd u) (hv : Odd v)
    (h : u < v) (hbound : v < 2^r) : ¬ 2^(r+2) ∣ v^2-u^2 := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,hb⟩ := hv
  have hab : a < b := by omega
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_lt hab
  have gap : v^2-u^2 = 4*((d+1)*(2*a+d+2)) := by
    have e : v^2=u^2+4*((d+1)*(2*a+d+2)) := by rw [ha,hb,hd];ring
    omega
  intro bad
  rw [show (2:ℕ)^(r+2)=4*2^r by ring,gap] at bad
  have bad' := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<4) bad
  by_cases hh : Odd (d+1)
  · have co := (Nat.coprime_two_left.mpr hh).pow_left r
    have le := Nat.le_of_dvd (by omega : 0<2*a+d+2) (co.dvd_of_dvd_mul_left bad')
    omega
  · have hh' : Odd (2*a+d+2) := by rw [Nat.odd_iff] at *; omega
    have co := (Nat.coprime_two_left.mpr hh').pow_left r
    have le := Nat.le_of_dvd (by omega : 0<d+1) (co.dvd_of_dvd_mul_right bad')
    omega

end DivisorGilbreath

namespace DivisorGilbreath
open OMA.S_oeis_a361897

set_option maxHeartbeats 450000 in
/-- Every sufficiently long subinterval in every row contains an odd entry. Here
2^r is any upper bound for the square roots of all initial indices in its cone. -/
theorem odd_in_every_block (r t i : ℕ)
    (bound : i+t+(8*2^r+8) < (2^r)^2) :
    ∃ j < 8*2^r+8, G t (i+j)%2 = 1 := by
  let B : ℕ := 2^r
  let h : ℕ := 2^(r+2)
  have hb : 0 < B := Nat.two_pow_pos _
  have hh : h=4*B := by dsimp [h,B];ring
  have hhpos : 0<h := by omega
  change i+t+(8*B+8)<B^2 at bound
  let a := Nat.sqrt (i+1)
  have hlo : a*a ≤ i+1 := Nat.sqrt_le _
  have hhi : i+1 < (a+1)*(a+1) := Nat.lt_succ_sqrt _
  have haB : a<B := by nlinarith
  let y := if a%2=0 then a+1 else a+2
  have hyodd : Odd y := by rw [Nat.odd_iff];dsimp [y];split <;> omega
  have hya : a+1 ≤ y := by dsimp [y];split <;> omega
  have hay : y ≤ a+2 := by dsimp [y];split <;> omega
  have hsq : i+1 ≤ y^2 := by nlinarith [Nat.mul_self_le_mul_self hya]
  let j := y^2-(i+1)
  have hj : i+j+1 = y^2 := by dsimp [j];omega
  have hjlen : j ≤ 4*B+4 := by nlinarith [Nat.mul_self_le_mul_self hay]
  let s := t/h+1
  have hs : t<s*h ∧ s*h≤t+h := by
    have hm := Nat.div_add_mod t h
    have hr := Nat.mod_lt t hhpos
    dsimp [s];rw [Nat.add_mul,one_mul,Nat.mul_comm (t/h)];omega
  have base : G 0 (i+j)%2 = 1 := by
    change (i+j+1).divisors.card%2=1
    apply (odd_divisor_iff (by omega)).mpr
    exact ⟨y,by simpa [sq] using hj⟩
  have sep : ∀ v : ℕ, 1 ≤ v → v ≤ s → G 0 (i+j+v*h)%2 = 0 := by
    intro v hv hvs
    change (i+j+v*h+1).divisors.card%2=0
    by_contra! hpar
    have par : (i+j+v*h+1).divisors.card%2=1 := by omega
    obtain ⟨z,hz⟩ := (odd_divisor_iff (by omega)).mp par
    have hzsq : z^2=y^2+v*h := by rw [sq,←hz,←hj];omega
    have hvh : v*h ≤ s*h := Nat.mul_le_mul_right h hvs
    have hzsmall : z^2<B^2 := by rw [hzsq,←hj];omega
    have hzB : z<B := by
      by_contra! hge
      exact (not_le_of_gt hzsmall) (Nat.pow_le_pow_left hge 2)
    have vpos : 0<v*h := Nat.mul_pos (by omega) hhpos
    have hyz : y<z := by
      by_contra! hge
      have he := Nat.pow_le_pow_left hge 2
      omega
    have hparh : h%2=0 := by omega
    have hzpar : z^2%2=1 := by
      rw [hzsq,Nat.add_mod,Nat.mul_mod v h,Nat.pow_mod]
      simp [hparh,Nat.odd_iff.mp hyodd]
    have hzodd : Odd z := by
      rw [Nat.odd_iff]
      by_contra! he
      have he' : z%2=0 := by omega
      rw [Nat.pow_mod] at hzpar
      simp [he'] at hzpar
    have divisible : h ∣ z^2-y^2 := by
      rw [hzsq,Nat.add_sub_cancel_left]
      exact dvd_mul_left _ _
    exact distinct_odd_squares hyodd hzodd hyz hzB divisible
  have dy := isolated_stride (r+2) s (i+j) sep
  rw [base] at dy
  by_contra! none
  have propagate (q : ℕ) (hq : q<8*B+8) :
      ∀ k, k+q<8*B+8 → G (t+q) (i+k)%2=0 := by
    induction q with
    | zero =>
      intro k hk
      have hk' := none k (by simpa [B] using hk)
      simp only [Nat.add_zero];omega
    | succ q ih =>
      intro k hk
      rw [← Nat.add_assoc,step_parity]
      have hl := ih (by omega) k (by omega)
      have hr := ih (by omega) (k+1) (by omega)
      rw [←Nat.add_assoc] at hr
      omega
  have contradiction := propagate (s*h-t) (by omega) j (by omega)
  rw [show t+(s*h-t)=s*h by omega] at contradiction
  change G (s*h) (i+j)%2=1 at dy
  omega

end DivisorGilbreath

namespace DivisorGilbreath
open OMA.S_oeis_a361897

theorem exact_cube_divisors {q m : ℕ} (hq : q.Prime) (h : m ≡ q^3 [MOD q^4]) :
    4 ∣ m.divisors.card := by
  have h3 : q^3 ∣ m := (h.dvd_iff (pow_dvd_pow q (by decide : 3 ≤ 4))).mpr dvd_rfl
  have h4 : ¬ q^4 ∣ m := by
    intro d
    have de := (h.dvd_iff (dvd_refl _)).mp d
    have ll := Nat.le_of_dvd (pow_pos hq.pos _) de
    have lt := Nat.pow_lt_pow_right hq.one_lt (by decide : 3 < 4)
    omega
  obtain ⟨w,rfl⟩ := h3
  have co : q.Coprime w := hq.coprime_iff_not_dvd.mpr (by
    rintro ⟨a,rfl⟩
    apply h4
    exact ⟨a,by ring⟩)
  rw [(co.pow_left 3).card_divisors_mul,Nat.divisors_prime_pow hq]
  simp

/-- A coprime progression on which t successive shifted divisor counts are all
multiples of four. A different auxiliary prime prescribes an exact cube divisor
at each offset. -/
theorem progression (t : ℕ) : ∃ a M : ℕ, M≠0 ∧ a.Coprime M ∧
    ∀ n : ℕ, n ≡ a [MOD M] → ∀ j, 1 ≤ j → j ≤ t → 4 ∣ (n+j).divisors.card := by
  induction t with
  | zero => exact ⟨1,1,by decide,by decide,by intros;omega⟩
  | succ t ih =>
    obtain ⟨a,M,hM,ha,old⟩ := ih
    obtain ⟨q,hqbig,hq⟩ := Nat.exists_infinite_primes (M+t+3)
    have co : M.Coprime (q^4) := (hq.coprime_iff_not_dvd.mpr (by
      intro d
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hM) d
      omega)).symm.pow_right 4
    let r := q^3-(t+1)
    have q3 : q ≤ q^3 := by simpa using Nat.pow_le_pow_right hq.pos (by decide : 1 ≤ 3)
    have he : r+(t+1)=q^3 := by dsimp [r];omega
    have cop : r.Coprime (q^4) := by
      apply Nat.Coprime.pow_right
      apply Nat.Coprime.symm
      apply hq.coprime_iff_not_dvd.mpr
      intro dr
      have dp : q ∣ r+(t+1) := by rw [he]; exact dvd_pow_self _ (by decide)
      have dt := (Nat.dvd_add_iff_right dr).mpr dp
      have := Nat.le_of_dvd (by omega : 0 < t+1) dt
      omega
    let b := Nat.chineseRemainder co a r
    have hb₁ : b.val.Coprime M := by change Nat.gcd b.val M = 1; rw [b.property.1.gcd_eq];exact ha
    have hb₂ : b.val.Coprime (q^4) := by change Nat.gcd b.val (q^4) = 1; rw [b.property.2.gcd_eq];exact cop
    refine ⟨b.val,M*q^4,mul_ne_zero hM (pow_ne_zero _ hq.ne_zero),hb₁.mul_right hb₂,?_⟩
    intro n hn j hj hj'
    rcases Nat.lt_or_eq_of_le hj' with lt|rfl
    · exact old n ((hn.of_dvd (dvd_mul_right _ _)).trans b.property.1) j hj (by omega)
    · apply exact_cube_divisors hq
      have hr := ((hn.of_dvd (dvd_mul_left _ _)).trans b.property.2).add_right (t+1)
      rwa [he] at hr

theorem all_four (t i : ℕ) (h : ∀ j ≤ t, G 0 (i+j)%4=0) : G t i%4=0 := by
  induction t generalizing i with
  | zero => simpa using h 0 le_rfl
  | succ t ih =>
    have l := ih i (fun j hj => h j (by omega))
    have r := ih (i+1) (fun j hj => by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h (j+1) (by omega))
    simp only [G]
    omega

theorem mark_two (t i : ℕ) (hc : G 0 i%4=2)
    (h : ∀ j, 1 ≤ j → j ≤ t → G 0 (i+j)%4=0) : G t i%4=2 := by
  induction t generalizing i with
  | zero => exact hc
  | succ t ih =>
    have l := ih i hc (fun j hj hs => h j hj (by omega))
    have r := all_four t (i+1) (fun j hj => by
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h (j+1) (by omega) (by omega))
    simp only [G]
    omega

/-- Each fixed row has arbitrarily far positive even entries. Such an entry breaks
every block with values in {0,d} for odd d. -/
theorem far_even_nonzero (t X : ℕ) : ∃ i>X, G t i%4=2 := by
  obtain ⟨a,M,hM,ha,good⟩ := progression t
  obtain ⟨p,hp,prime,hclass⟩ := Nat.forall_exists_prime_gt_and_modEq (X+1) hM ha
  refine ⟨p-1,by omega,mark_two t (p-1) ?_ ?_⟩
  · change (p-1+1).divisors.card%4=2
    rw [show p-1+1=p by omega, prime.divisors]
    simp [Ne.symm prime.ne_one]
  · intro j hj ht
    change (p-1+j+1).divisors.card%4=0
    rw [show p-1+j+1=p+j by omega]
    exact Nat.mod_eq_zero_of_dvd (good p hclass j hj ht)


/-- For a fixed row the positive even markers include a complete quadratic
progression. Consecutive marker locations therefore have a gap bounded by a
row-dependent constant times the square root of their location. -/
theorem quadratic_even_markers (t : ℕ) :
    ∃ c H : ℕ, c.Prime ∧ 0 < H ∧ ∀ k : ℕ,
      G t (c*(k*H+1)^2-1)%4=2 := by
  obtain ⟨a,M,hM,ha,good⟩ := progression t
  obtain ⟨c,_,hc,hclass⟩ := Nat.forall_exists_prime_gt_and_modEq 1 hM ha
  refine ⟨c,M*c,hc,Nat.mul_pos (by omega) hc.pos,?_⟩
  intro k
  let x := k*(M*c)+1
  have hx : 0<x := by dsimp [x];omega
  have hn : 0<c*x^2 := Nat.mul_pos hc.pos (pow_pos hx _)
  have hx1 : x ≡ 1 [MOD M] := by
    unfold x
    rw [show k*(M*c)=M*(k*c) by ring]
    simp [Nat.ModEq,Nat.add_mod]
  have co : c.Coprime x := by
    unfold x
    rw [← Nat.mul_assoc,Nat.coprime_mul_right_add_right]
    simp
  have hcenter : (c*x^2).divisors.card%4=2 := by
    rw [(co.pow_right 2).card_divisors_mul,hc.divisors]
    have odd := (odd_divisor_iff (pow_pos hx 2)).mpr (show IsSquare (x^2) from ⟨x,by ring⟩)
    simp [Ne.symm hc.ne_one]
    omega
  have hparam : c*x^2 ≡ a [MOD M] := by
    simpa using hclass.mul (hx1.pow 2)
  apply mark_two t (c*x^2-1)
  · change (c*x^2-1+1).divisors.card%4=2
    rwa [show c*x^2-1+1=c*x^2 by omega]
  · intro j hj hle
    change (c*x^2-1+j+1).divisors.card%4=0
    rw [show c*x^2-1+j+1=c*x^2+j by omega]
    exact Nat.mod_eq_zero_of_dvd (good _ hparam j hj hle)


end DivisorGilbreath

namespace DivisorGilbreath
open OMA.S_oeis_a361897

/-- At any fixed depth, every interval past position i of length O_t(sqrt(i)+1)
contains a positive even value, simultaneously for every odd candidate amplitude. -/
theorem bounded_even_gap (t : ℕ) : ∃ C : ℕ, ∀ i : ℕ, ∃ j ≤ C*(i.sqrt+1),
    G t (i+j)%4=2 := by
  obtain ⟨c,H,hc,hH,marks⟩ := quadratic_even_markers t
  let f (k : ℕ) := c*(k*H+1)^2
  let C := c*(H+2)^2
  refine ⟨C,?_⟩
  intro i
  have grow : ∃ k, i+1 ≤ f k := by
    refine ⟨i+1,?_⟩
    have hk : i+1 ≤ (i+1)*H := Nat.le_mul_of_pos_right _ hH
    have h1 : 1≤c := hc.pos
    have h2 : 1≤(i+1)*H+1 := by omega
    have hs := Nat.le_mul_of_pos_left (((i+1)*H+1)^2) hc.pos
    dsimp [f];nlinarith only [hk,h2,hs,Nat.le_mul_of_pos_right ((i+1)*H+1) h2]
  let k := Nat.find grow
  have hi : i+1 ≤ f k := Nat.find_spec grow
  have hit := marks k
  change G t (f k-1)%4=2 at hit
  refine ⟨f k-1-i,?_,by rwa [show i+(f k-1-i)=f k-1 by omega]⟩
  cases eq : k with
  | zero =>
    rw [←eq]
    have hf : f k=c := by simp [eq,f]
    have hC : c ≤ C := by
      dsimp [C];exact Nat.le_mul_of_pos_right _ (by positivity)
    have hbig := Nat.le_mul_of_pos_right C (Nat.succ_pos i.sqrt)
    exact le_trans (le_trans (Nat.sub_le _ _) (le_trans (Nat.sub_le _ _) hf.le)) (le_trans hC hbig)
  | succ n =>
    rw [←eq]
    have hn : n<k := by omega
    have before : f n ≤ i := by
      have := Nat.find_min grow (show n<Nat.find grow from hn)
      omega
    let x := n*H+1
    have xbound : x ≤ i.sqrt := Nat.le_sqrt.mpr (by
      have hle := Nat.le_mul_of_pos_left (x^2) hc.pos
      change c*x^2 ≤ i at before
      nlinarith only [hle,before])
    have hd : f k=f n+c*H*(2*x+H) := by rw [eq];dsimp [f,x];ring
    have small : H*(2*x+H) ≤ (H+2)^2*(i.sqrt+1) := by
      have step : H*(2*x+H) ≤ H*(2*i.sqrt+H) :=
        Nat.mul_le_mul_left _ (by omega)
      nlinarith only [step, Nat.zero_le (H^2*i.sqrt),Nat.zero_le (H*i.sqrt),Nat.zero_le i.sqrt,Nat.zero_le H]
    have bb := Nat.mul_le_mul_left c small
    change f k-1-i ≤ (c*(H+2)^2)*(i.sqrt+1)
    rw [Nat.mul_assoc] at hd ⊢
    exact le_trans (show f k-1-i ≤ c*(H*(2*x+H)) by omega) bb

end DivisorGilbreath

namespace DivisorGilbreath
open OMA.S_oeis_a361897

def dif (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0,i => f i
  | t+1,i => ((dif f t (i+1):ℤ)-dif f t i).natAbs

theorem four_jump (f : ℕ → ℕ) (t i : ℕ) :
    dif f (t+4) i%2=(dif f t i + dif f t (i+4))%2 := by
  have step (t i : ℕ) : dif f (t+1) i%2=(dif f t i+dif f t (i+1))%2 := by
    simp only [dif]
    omega
  have jump (k t i : ℕ) : dif f (t+2^k) i%2=(dif f t i+dif f t (i+2^k))%2 := by
    induction k generalizing t i with
    | zero => simpa using step t i
    | succ k ih =>
      rw [pow_succ, Nat.mul_two, ←Nat.add_assoc, ih]
      have l := ih t i
      have r := ih t (i+2^k)
      rw [Nat.add_assoc] at r
      omega
  exact jump 2 t i

theorem four_isolate (f : ℕ → ℕ) (s i : ℕ) (zero : ∀ j, 1 ≤ j → j ≤ s → f (i+j*4)%2=0) :
    dif f (s*4) i%2=f i%2 := by
  induction s generalizing i with
  | zero => rfl
  | succ s ih =>
    rw [Nat.succ_mul,four_jump]
    have l := ih i (fun j hj hs => zero j hj (by omega))
    have r := ih (i+4) (fun j hj hs => by
      rw [show i+4+j*4=i+(j+1)*4 by omega]
      exact zero _ (by omega) (by omega))
    have e := zero 1 (by decide) (by omega)
    simp only [one_mul] at e
    omega

theorem even_cone (t i : ℕ) (ev : ∀ j ≤ t, G 0 (i+j)%2=0) :
    G t i=2*dif (fun n => G 0 n/2) t i := by
  induction t generalizing i with
  | zero => have h := ev 0 (by decide);simp only [dif,Nat.add_zero] at *;omega
  | succ t ih =>
    have l := ih i (fun j hj => ev j (by omega))
    have r := ih (i+1) (fun j hj => by rw [Nat.add_assoc];exact ev (1+j) (by omega))
    simp only [G,dif,l,r,Nat.cast_mul,Nat.cast_ofNat]
    omega

theorem twice_odd_square_marker (u s : ℕ) (hu : Odd u)
    (short : 4*s ≤ u)
    (clean : ∀ i ≤ 4*s, ¬ IsSquare (2*u^2+i)) :
    G (4*s) (2*u^2-1)%4=2 := by
  have up : 0<u := Nat.pos_of_ne_zero (by rintro rfl;simp at hu)
  have uc : 0<2*u^2 := by positivity
  let f (i:ℕ) := G 0 i/2
  have ev (j : ℕ) (hj : j ≤ s*4) : G 0 (2*u^2-1+j)%2=0 := by
    change (2*u^2-1+j+1).divisors.card%2=0
    rw [show 2*u^2-1+j+1=2*u^2+j by omega]
    have hn := mt (odd_divisor_iff (show 0<2*u^2+j by omega)).mp (clean j (by omega))
    omega
  have ee := even_cone (s*4) (2*u^2-1) ev
  have unit (j:ℕ) : f (2*u^2-1+j*4) = (u^2+2*j).divisors.card := by
    have odd : Odd (u^2+2*j) := Odd.add_even hu.pow ⟨j,by omega⟩
    have co := Nat.coprime_two_left.mpr odd
    dsimp [f,G]
    rw [show 2*u^2-1+j*4+1=2*(u^2+2*j) by omega,co.card_divisors_mul]
    rw [show (2:ℕ).divisors.card=2 by decide]
    omega
  have sep (j : ℕ) (hj : 1 ≤ j) (hs : j ≤ s) : f (2*u^2-1+j*4)%2=0 := by
    rw [unit]
    by_contra! hn
    have par : (u^2+2*j).divisors.card%2=1 := by omega
    obtain ⟨z,hz⟩ := (odd_divisor_iff (by omega)).mp par
    have lt : u<z := by
      by_contra! le
      have := Nat.mul_self_le_mul_self le
      nlinarith
    nlinarith [Nat.mul_self_le_mul_self (show u+1≤z by omega)]
  have marked := four_isolate f s (2*u^2-1) sep
  have f0 := unit 0
  simp at f0
  have odd := (odd_divisor_iff (pow_pos up 2)).mpr (show IsSquare (u^2) from ⟨u,by ring⟩)
  rw [f0] at marked
  change G (s*4) (2*u^2-1)=2*dif f (s*4) (2*u^2-1) at ee
  rw [Nat.mul_comm 4 s,ee]
  omega

end DivisorGilbreath

namespace DivisorGilbreath

theorem one_interval_without_square (u s : ℕ) (hu : 8≤u) (hs : 16*s≤u) :
    (∀ j ≤ 4*s, ¬IsSquare (2*u^2+j)) ∨
    (∀ j ≤ 4*s, ¬IsSquare (2*(u+2)^2+j)) := by
  by_contra! bad
  obtain ⟨⟨j,hj,a,ha⟩,⟨k,hk,b,hb⟩⟩ := bad
  have lower : 7*u ≤ 5*a := by
    by_contra! opp
    have h := Nat.mul_self_lt_mul_self opp
    nlinarith only [h,ha,Nat.zero_le j,Nat.zero_le (u^2)]
  have upper : 2*a ≤ 3*u := by
    by_contra! opp
    have h := Nat.mul_self_lt_mul_self opp
    have us := Nat.le_mul_of_pos_right u (show 0<u by omega)
    nlinarith only [h,ha,hj,hs,us]
  by_cases le : b ≤ a+2
  · have h := Nat.mul_self_le_mul_self le
    nlinarith only [h,ha,hb,upper,hj,hs,hu,Nat.zero_le k]
  · have h := Nat.mul_self_le_mul_self (show a+3≤b by omega)
    nlinarith only [h,ha,hb,lower,hk,hs,hu,Nat.zero_le j]
end DivisorGilbreath

namespace DivisorGilbreath
open OMA.S_oeis_a361897

/-- The same two centers work at every aligned depth through one quarter of u. -/
theorem paired_marker (u s : ℕ) (odd : Odd u) (hu : 8≤u) (short : 16*s≤u) :
    G (4*s) (2*u^2-1)%4=2 ∨ G (4*s) (2*(u+2)^2-1)%4=2 := by
  rcases one_interval_without_square u s hu short with l|r
  · exact Or.inl (twice_odd_square_marker u s odd (by omega) l)
  · exact Or.inr (twice_odd_square_marker (u+2) s (odd.add_even (by decide)) (by omega) r)

theorem two_value_forward (d t i h : ℕ)
    (vals : ∀ j ≤ h, G t (i+j)=0 ∨ G t (i+j)=d) :
    G (t+h) i=0 ∨ G (t+h) i=d := by
  induction h generalizing i with
  | zero => simpa using vals 0 le_rfl
  | succ h ih =>
    have l := ih i (fun j hj => vals j (by omega))
    have r := ih (i+1) (fun j hj => by rw [Nat.add_assoc];exact vals (1+j) (by omega))
    rw [←Nat.add_assoc]
    simp only [G]
    rcases l with l|l <;> rcases r with r|r <;> simp [l,r]

/-- Uniform exclusion of long odd-amplitude binary blocks at all shallow
depths. We align a row forward by at most three differences. -/
theorem shallow_odd_block (u t d : ℕ) (odd : Odd u) (hu : 8≤u)
    (short : 4*(t+3)≤u) (hd : Odd d) :
    ∃ j ≤ 8*u+11, G t (2*u^2-1+j)≠0 ∧ G t (2*u^2-1+j)≠d := by
  let s := (t+3)/4
  have halign : t ≤ 4*s ∧ 4*s ≤ t+3 := by dsimp [s];omega
  have m := paired_marker u s odd hu (by omega)
  by_contra! bad
  have vals (j:ℕ) (hj:j≤8*u+11) : G t (2*u^2-1+j)=0 ∨ G t (2*u^2-1+j)=d := by
    by_cases h : G t (2*u^2-1+j)=0
    · exact Or.inl h
    · exact Or.inr (bad j hj h)
  let h := 4*s-t
  have h1 : t+h=4*s := by dsimp [h];omega
  have h2 : h≤3 := by dsimp [h];omega
  have pos : 0<2*u^2 := by positivity
  have idx : 2*(u+2)^2-1=2*u^2-1+(8*u+8) := by
    have e : 2*(u+2)^2=2*u^2+(8*u+8) := by ring
    omega
  have l := two_value_forward d t (2*u^2-1) h (fun j hj => vals j (by omega))
  have r := two_value_forward d t (2*(u+2)^2-1) h (fun j hj => by
    rw [idx,Nat.add_assoc]
    exact vals _ (by omega))
  rw [h1] at l r
  obtain ⟨z,hz⟩ := hd
  rcases m with x|x <;> omega

end DivisorGilbreath

namespace DivisorGilbreath
open OMA.S_oeis_a361897

/-- A row-independent square-root gap bound for odd-amplitude blocks in the
region where the row depth is at most a constant times the square root of
the starting position. -/
theorem uniform_shallow_gap (i t d : ℕ) (short : 32*(t+3)^2  ≤  i) (hd : Odd d) :
    ∃ j  ≤  36*(i.sqrt+1), G t (i+j)≠0 ∧ G t (i+j)≠d := by
  let s := (i/2).sqrt
  have lo : s*s  ≤  i/2 := Nat.sqrt_le _
  have hi : i/2 < (s+1)*(s+1) := Nat.lt_succ_sqrt _
  obtain ⟨u,hu,above,below⟩ : ∃ u:ℕ, Odd u ∧ s+1 ≤ u ∧ u ≤ s+2 := by
    rcases Nat.even_or_odd (s+1) with ev|od
    · exact ⟨s+2,(by obtain ⟨v,hv⟩ := ev;exact ⟨v,by omega⟩),by omega,le_rfl⟩
    · exact ⟨s+1,od,le_rfl,by omega⟩
  have sq : 4*(t+3)  ≤  u := by
    by_contra! opp
    have raw := Nat.mul_self_lt_mul_self opp
    have low := Nat.mul_self_le_mul_self above
    have small : i  ≤  2*(i/2)+1 := by omega
    nlinarith only [short,raw,low,hi,small]
  obtain ⟨j,hj,left,right⟩ := shallow_odd_block u t d hu (by omega) sq hd
  have ip : i < 2*u^2 := by
    have a := Nat.mul_self_le_mul_self above
    have b : i ≤ 2*(i/2)+1 := by omega
    nlinarith only [hi,a,b]
  have sb : s ≤ i.sqrt := Nat.sqrt_le_sqrt (Nat.div_le_self _ _)
  have bound : 2*u^2+j  ≤  i+36*(i.sqrt+1) := by
    have e := Nat.mul_self_le_mul_self below
    have b : 2*(i/2) ≤ i := by omega
    nlinarith only [lo,e,b,hj,below,sb,Nat.zero_le i.sqrt]
  refine ⟨2*u^2-1+j-i, by omega,?_⟩
  rw [show i+(2*u^2-1+j-i)=2*u^2-1+j by omega]
  exact ⟨left,right⟩

end DivisorGilbreath

#print axioms DivisorGilbreath.odd_in_every_block
#print axioms DivisorGilbreath.quadratic_even_markers
#print axioms DivisorGilbreath.bounded_even_gap
#print axioms DivisorGilbreath.shallow_odd_block
#print axioms DivisorGilbreath.uniform_shallow_gap
