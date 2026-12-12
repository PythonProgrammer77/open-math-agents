import Template
namespace SquareSisyphus

private lemma inc_cast (k : ℕ) : (inc k : ℤ)=incZ (k:ℤ) := by
  unfold inc incZ;push_cast;ring

/-- No fixed-length suffix, even with the uniform sharp envelope at every
predecessor, rules out landing at 1 arbitrarily late. The initial state of
this constructed suffix is free. -/
theorem arbitrarily_late_suffix (d bound : ℕ) :
    ∃ k≥bound, d≤k ∧ ∃ u : ℕ → ℕ,
      (∀ r≤d, 0<u r ∧ Odd (u r) ∧ u r+28*(k-r)<8*(k-r)^2+41) ∧
      advance k (u 0)=1 ∧ (∀ r<d, advance (k-(r+1)) (u (r+1))=u r) := by
  obtain ⟨K,hK⟩ := fixed_windows d
  let m := max K (max bound d)
  let t := 2^m
  have mt : m≤t := (show m < 2^m from Nat.lt_two_pow_self).le
  have big : K≤t := (le_max_left ..).trans mt
  have bd : bound≤t := (le_max_left bound d).trans ((le_max_right K _).trans mt)
  have len : d≤t := (le_max_right bound d).trans ((le_max_right K _).trans mt)
  let k := 5*t
  let u (r : ℕ) := (pathValue r t).toNat
  have kc : (k:ℤ)=5*(t:ℤ) := by simp [k]
  have H (r : ℕ) (hr : r≤d) := hK t big r hr
  have uc (r : ℕ) (hr : r≤d) : (u r:ℤ)=pathValue r t := Int.toNat_of_nonneg (H r hr).1.le
  have sub (r : ℕ) (hr : r≤d) : ((k-r : ℕ):ℤ)=5*(t:ℤ)-r := by
    rw [Nat.cast_sub (by dsimp [k];omega),kc]
  have normal (r : ℕ) (hr : r≤d) : 0<u r ∧ Odd (u r) ∧ u r+28*(k-r)<8*(k-r)^2+41 := by
    have a := H r hr
    have w : Odd ((u r):ℤ) := (uc r hr).symm ▸ a.2.1
    have natural : Odd (u r) := by exact_mod_cast w
    refine ⟨by dsimp [u];omega,natural,?_⟩
    exact_mod_cast (show (u r : ℤ) + 28*((k-r:ℕ):ℤ) < 8*((k-r:ℕ):ℤ)^2+41 by
      rw [uc r hr,sub r hr]; exact a.2.2)
  refine ⟨k,by dsimp [k];omega,by dsimp [k];omega,u,normal,?_,?_⟩
  · have start : u 0+inc k=256*t^2 := by
      exact_mod_cast (show (u 0:ℤ)+(inc k:ℤ)=256*(t:ℤ)^2 by
        rw [uc 0 (by omega),inc_cast,kc];exact path_start t)
    have power : (256:ℕ)*t^2=2^(m*2+8) := by dsimp [t];rw [pow_add,pow_mul];ring
    unfold advance;rw [start,power,Nat.ordCompl_self_pow Nat.prime_two]
  · intro r hr
    have e : u (r+1)+inc (k-(r+1))=2^(shifts r)*u r := by
      exact_mod_cast (show (u (r+1):ℤ)+(inc (k-(r+1)):ℤ)=2^(shifts r)*(u r:ℤ) by
        rw [uc (r+1) (by omega),uc r (by omega),inc_cast,sub (r+1) (by omega)]
        simpa using path_step r t)
    unfold advance
    rw [e]
    apply Nat.ordCompl_pow_mul_of_not_dvd _ Nat.prime_two
    obtain ⟨j,hj⟩ := (normal r (by omega)).2.1
    omega
#print axioms arbitrarily_late_suffix
end SquareSisyphus
