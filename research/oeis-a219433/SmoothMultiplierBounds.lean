import OMAStatements.S_oeis_a219433

namespace SmoothFailures
open OMA.S_oeis_a219433

def NoWitness (p : ℕ) : Prop :=
  ∀ i j : ℕ, 2^i * 3^j < p → ¬ (p*(2^i*3^j)+1).Prime

def Claim : Prop := ∀ n : ℕ, 1 ≤ n → n ≠ 522720 →
    ∃ i j : ℕ, 2^i * 3^j < prime n ∧ (prime n*(2^i*3^j)+1).Prime

theorem two_failures {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hd : p ≠ q)
    (bp : NoWitness p) (bq : NoWitness q) : ¬ Claim := by
  obtain ⟨i,hi⟩ := Nat.subset_range_nth (p:=Nat.Prime) hp
  obtain ⟨j,hj⟩ := Nat.subset_range_nth (p:=Nat.Prime) hq
  have hi' : prime (i+1)=p := by simpa [prime] using hi
  have hj' : prime (j+1)=q := by simpa [prime] using hj
  intro claim
  by_cases hx : i+1=522720
  · have hy : j+1≠522720 := by
      intro he
      have eq : i=j := by omega
      subst j
      exact hd (hi.symm.trans hj)
    obtain ⟨u,v,hl,hr⟩ := claim (j+1) (by omega) hy
    rw [hj'] at hl hr
    exact bq u v hl hr
  · obtain ⟨u,v,hl,hr⟩ := claim (i+1) (by omega) hx
    rw [hi'] at hl hr
    exact bp u v hl hr

def checkTable (p I J : ℕ) (ds : Array ℕ) : Bool :=
  (List.range I).all fun i => (List.range J).all fun j =>
    let m := 2^i*3^j
    let d := ds[i*J+j]?.getD 0
    decide (p ≤ m ∨ (1 < d ∧ d < p*m+1 ∧ (p*m+1)%d=0))

theorem table_sound {p I J : ℕ} {ds : Array ℕ} (hi : p ≤ 2^I) (hj : p ≤ 3^J)
    (hc : checkTable p I J ds = true) : NoWitness p := by
  intro i j hm hp
  have hi' : i<I := by
    by_contra! he
    have hpow : (2:ℕ)^I ≤ 2^i := Nat.pow_le_pow_right (by decide) he
    have hpos : 0 < 3^j := pow_pos (by decide) _
    nlinarith
  have hj' : j<J := by
    by_contra! he
    have hpow : (3:ℕ)^J ≤ 3^j := Nat.pow_le_pow_right (by decide) he
    have hpos : 0 < 2^i := pow_pos (by decide) _
    nlinarith
  simp only [checkTable,List.all_eq_true,List.mem_range,decide_eq_true_eq] at hc
  obtain ha | ⟨hd, hlt, hmod⟩ := hc i hi' j hj'
  · omega
  · rcases hp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega


end SmoothFailures


namespace SmoothFailures

/-- OEIS supplies the exceptional prime. The table certifies it directly. -/
def controlTable : Array ℕ := #[
2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,
11,3079,5,13187,331,11,5,71399,7,379,5,233,107,19,0,
3,23,17,5,5749,28961,7,5,13043,12619,29,5,7,1181,0,
5,11,73,26293,5,23,11,43,5,131,7,11,5,0,0,
3,5,7,13,29,5,13,701,7,5,19,31,0,0,0,
7,101,5,19,1571,20681,5,11,17,239,5,47,0,0,0,
3,37,311,5,7,51829,23,5,41,59,7,0,0,0,0,
5,20533,7,11,5,3947,41183,19,5,29,23,0,0,0,0,
3,5,13,23,1019,5,7,197,13,5,0,0,0,0,0,
17,137,5,29,7,151,5,23,111973,0,0,0,0,0,0,
3,109,7,5,19,37,17509,5,7,0,0,0,0,0,0,
5,43,41,1607,5,11,7,67,0,0,0,0,0,0,0,
3,5,73,547,7,5,17,0,0,0,0,0,0,0,0,
1151,11,5,18503,506911,31,5,0,0,0,0,0,0,0,0,
3,350089,29,5,43,23,0,0,0,0,0,0,0,0,0,
5,696107,11,19463,5,0,0,0,0,0,0,0,0,0,0,
3,5,7,13,41,0,0,0,0,0,0,0,0,0,0,
7,1150861,5,11,0,0,0,0,0,0,0,0,0,0,0,
3,1861,17,5,0,0,0,0,0,0,0,0,0,0,0,
5,29,7,0,0,0,0,0,0,0,0,0,0,0,0,
3,5,0,0,0,0,0,0,0,0,0,0,0,0,0,
11,653,0,0,0,0,0,0,0,0,0,0,0,0,0,
3,0,0,0,0,0,0,0,0,0,0,0,0,0,0
]
theorem controlFails : NoWitness 7728803 := table_sound (I:=23) (J:=15) (ds:=controlTable) (by decide) (by decide) (by decide +kernel)

theorem disproof_of_extra {q : ℕ} (hq : q.Prime) (hd : q ≠ 7728803) (bad : NoWitness q) : ¬ Claim :=
  two_failures hq (by norm_num1) hd bad controlFails


end SmoothFailures



namespace SmoothFailures

/-- A common factor of p-r and r*m+1 obstructs the corresponding prime witness. -/
theorem transfer {p r m d : ℕ} (hd : 1 < d)
    (hlt : d < p*m+1) (h : p ≡ r [MOD d]) (ha : d ∣ r*m+1) :
    ¬ (p*m+1).Prime := by
  intro prime
  have hh : p*m+1 ≡ r*m+1 [MOD d] := (h.mul_right m).add_right 1
  have hdiv := Nat.modEq_zero_iff_dvd.mp (hh.trans (Nat.modEq_zero_iff_dvd.mpr ha))
  rcases prime.eq_one_or_self_of_dvd d hdiv with hl | hl <;> omega

/-- No finite menu of multipliers can work for all the prime inputs. For each cutoff
there are arbitrarily large eligible inputs excluding even nonsmooth multipliers up
to that cutoff. -/
theorem arbitrarily_large_least_multiplier (B T : ℕ) :
    ∃ p : ℕ, p.Prime ∧ T < p ∧ p ≠ OMA.S_oeis_a219433.prime 522720 ∧
      ∀ m : ℕ, 0 < m → m ≤ B → ¬ (p*m+1).Prime := by
  let k := (B+1).factorial
  obtain ⟨p,hp,ht,hcon⟩ := Nat.exists_prime_gt_modEq_one
    (max T (OMA.S_oeis_a219433.prime 522720)) (k:=k) (Nat.factorial_ne_zero _)
  refine ⟨p,hp,by omega,by omega,?_⟩
  intro m hm hb
  have hd : m+1 ∣ k := Nat.dvd_factorial (by omega) (by omega)
  have h2 := hp.two_le
  apply transfer (r:=1) (d:=m+1) (by omega) (by nlinarith)
    (hcon.of_dvd hd)
  simp


end SmoothFailures

#print axioms SmoothFailures.disproof_of_extra
#print axioms SmoothFailures.arbitrarily_large_least_multiplier
