import OMAReductions.R_oeis_a350742_R1
namespace SquareSisyphus

def inc (k : ℕ) := (2*k)^2+(2*k+1)^2
def advance (k u : ℕ) := ordCompl[2] (u+inc k)

lemma exponent_unique {c a b y : ℕ} (ha : c < 2^a*y) (ha' : 2^a*y < 2*c)
    (hb : c < 2^b*y) (hb' : 2^b*y < 2*c) : a=b := by
  have sep (i j : ℕ) (h : i<j) : 2*(2^i*y) ≤ 2^j*y := by
    calc _ = 2^(i+1)*y := by rw [pow_succ]; ring
         _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h)
  rcases lt_trichotomy a b with h | h | h
  · have := sep a b h; omega
  · exact h
  · have := sep b a h; omega

/-- Each endpoint has at most one predecessor in the moving interval. -/
lemma band_injective {c u v : ℕ} (hu : 0<u) (hv : 0<v) (hu' : u<c) (hv' : v<c)
    (h : ordCompl[2] (u+c)=ordCompl[2] (v+c)) : u=v := by
  let y := ordCompl[2] (u+c)
  have U : 2^((u+c).factorization 2)*y=u+c :=
    Nat.ordProj_mul_ordCompl_eq_self (u+c) 2
  have V : 2^((v+c).factorization 2)*y=v+c := by
    change 2^((v+c).factorization 2)*ordCompl[2] (u+c)=v+c
    rw [h];exact Nat.ordProj_mul_ordCompl_eq_self (v+c) 2
  have e := exponent_unique (c:=c) (a:=(u+c).factorization 2) (b:=(v+c).factorization 2)
    (y:=y) (by omega) (by omega) (by omega) (by omega)
  rw [e,V] at U;omega

lemma hit_of_predecessor {c y a : ℕ} (hy : Odd y) (low : c<2^a*y) (high : 2^a*y<2*c) :
    0<2^a*y-c ∧ 2^a*y-c<c ∧ ordCompl[2] ((2^a*y-c)+c)=y := by
  refine ⟨by omega,by omega,?_⟩
  rw [Nat.sub_add_cancel low.le]
  exact Nat.ordCompl_pow_mul_of_not_dvd a Nat.prime_two (by obtain ⟨i,hi⟩:=hy;omega)

lemma inc_odd (k : ℕ) : Odd (inc k) := by
  refine ⟨4*k^2+2*k,?_⟩;unfold inc;ring

lemma advance_band {k u : ℕ} (ho : Odd u) (hu : u < inc k) :
    0<advance k u ∧ Odd (advance k u) ∧ advance k u < inc k := by
  have ci := inc_odd k
  have nu : u+inc k≠0 := by obtain ⟨j,hj⟩:=ci;omega
  have dv : 2 ∣ u+inc k := by obtain ⟨j,hj⟩:=ho;obtain ⟨i,hi⟩:=ci;omega
  have val := Nat.prime_two.factorization_pos_of_dvd nu dv
  have two : 2^1 ≤ 2^((u+inc k).factorization 2) := Nat.pow_le_pow_right (by decide) val
  have defn := Nat.ordProj_mul_ordCompl_eq_self (u+inc k) 2
  change 2^((u+inc k).factorization 2)*advance k u = u+inc k at defn
  have bound := Nat.mul_le_mul_right (advance k u) two
  have no := Nat.not_dvd_ordCompl Nat.prime_two nu
  refine ⟨Nat.ordCompl_pos 2 nu,?_,by norm_num at bound;omega⟩
  rw [Nat.odd_iff];unfold advance;omega

#print axioms band_injective
#print axioms hit_of_predecessor
#print axioms advance_band
end SquareSisyphus
