import Factors

namespace FourPrime
open scoped Function
open Nat

private theorem translate_finite {ι : Type} [Fintype ι] (m : ι → ℕ)
    (pair : Pairwise (Nat.Coprime on m)) (positive : ∀ i, 0 < m i)
    (offset residue : ι → ℕ) (N : ℕ) :
    ∃ w ≥ N, ∀ i, w+offset i ≡ residue i [MOD m i] := by
  classical
  let a (i : ι) := (m i-1)*offset i+residue i
  let r := Nat.chineseRemainderOfFinset a m Finset.univ (fun i _ => (positive i).ne')
    (fun i _ j _ h => pair h)
  let product := ∏ i, m i
  let w := r.val + (N+1)*product
  have pos : 0 < product := Finset.prod_pos fun i _ => positive i
  have hw : N ≤ w := by have := Nat.mul_le_mul_left (N+1) pos; dsimp [w]; omega
  refine ⟨w,hw,fun i => ?_⟩
  have factor : m i ∣ (N+1)*product :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem m (Finset.mem_univ i)) _
  have res : w ≡ a i [MOD m i] := by simpa [w] using
    (r.property i (Finset.mem_univ i)).add factor.modEq_zero_nat
  have e : a i+offset i=m i*offset i+residue i := by
    have t : m i-1+1=m i := Nat.sub_add_cancel (positive i)
    dsimp [a]; nlinarith only [congrArg (fun k : ℕ => k*offset i) t]
  apply (res.add_right (offset i)).trans
  rw [e]; simp [Nat.ModEq]

private theorem lower_residue {n d : ℕ} (ho : d%2=1) (r : n ≡ d/2 [MOD d]) :
    d ∣ 2*n+1 := by
  have t := (r.mul_left 2).add_right 1
  rw [show 2*(d/2)+1=d by omega] at t
  exact Nat.modEq_zero_iff_dvd.mp (t.trans (dvd_refl d).modEq_zero_nat)

private theorem upper_residue {n d : ℕ} (hn : 0<n) (ho : d%2=1) (r : n ≡ (d+1)/2 [MOD d]) :
    d ∣ 2*n-1 := by
  have t := r.mul_left 2
  rw [show 2*((d+1)/2)=d+1 by omega] at t
  have hh : 2*n-1+1 ≡ d+1 [MOD d] := by simpa [show 2*n-1+1=2*n by omega] using t
  exact Nat.modEq_zero_iff_dvd.mp ((Nat.ModEq.add_right_cancel' 1 hh).trans (dvd_refl d).modEq_zero_nat)

private def rowClass (i : Fin 3) (d : ℕ) := if i=0 then 0 else if i=1 then d/2 else (d+1)/2
private def colClass (i : Fin 3) (d : ℕ) := if i=0 then (d+1)/2 else if i=1 then d/2 else 0

/-- Arbitrarily far out there are square blocks of arbitrary side length in
the (n,k) plane with proper divisors for all four candidates at every site. -/
theorem composite_blocks (L H : ℕ) :
    ∃ K ≥ H, ∃ N ≥ K+L+3, ∀ i j : Fin L, ∀ s t : ℤ,
    (s=1 ∨ s= -1) → (t=1 ∨ t= -1) → ∀ p : ℕ,
    (p:ℤ)=4^(N+i.val)+s*4^(K+j.val)+t → ¬ p.Prime := by
  classical
  let I := Fin L × Fin L × Fin 3
  let e := Fintype.equivFin I
  let m (z : I) := Nat.fermatNumber (e z).val
  have pos (z : I) : 0 < m z := lt_trans (by decide : 0<2) (Nat.two_lt_fermatNumber _)
  have odd (z : I) : m z%2=1 := Nat.odd_iff.mp (Nat.odd_fermatNumber _)
  have pair : Pairwise (Nat.Coprime on m) := fun i j h =>
    Nat.coprime_fermatNumber_fermatNumber (fun eq => h (e.injective (Fin.ext eq)))
  obtain ⟨K,kbound,ck⟩ := translate_finite m pair pos (fun z => z.2.1.val)
    (fun z => colClass z.2.2 (m z)) (H+1)
  let bound := Finset.univ.sup m
  obtain ⟨N,nbound,cn⟩ := translate_finite m pair pos (fun z => z.1.val)
    (fun z => rowClass z.2.2 (m z)) (bound+K+L+3)
  refine ⟨K,by omega,N,by omega,?_⟩
  intro i j s t hs ht p eq prime
  let n := N+i.val
  let k := K+j.val
  have big : 3≤n := by dsimp [n]; omega
  have small : k<n := by have fj := j.isLt; dsimp [n,k]; omega
  have kp : 0<k := by dsimp [k]; omega
  have le (z : I) : m z ≤ n := by
    have := Finset.le_sup (f:=m) (Finset.mem_univ z)
    dsimp [n,bound] at *; omega
  have q (z : I) : 2 ≤ m z := (Nat.two_lt_fermatNumber _).le
  change (p:ℤ) = 4^n+s*4^k+t at eq
  rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;> norm_num at eq
  · have c4 (u : ℕ) : (4:ℕ)^u ≡ 1 [MOD 3] := by
      simpa using (Nat.ModEq.pow u (by decide : 4 ≡ 1 [MOD 3]))
    have sum := ((c4 n).add (c4 k)).add_right 1
    have pe : p=4^n+4^k+1 := by exact_mod_cast eq
    have dv : 3 ∣ p := Nat.modEq_zero_iff_dvd.mp (pe ▸ sum.trans (by decide))
    obtain h|h := (Nat.dvd_prime prime).1 dv
    · omega
    · have hn : (4:ℤ)≤4^n := by simpa using pow_le_pow_right₀ (by decide : (1:ℤ)≤4) (show 1≤n by omega)
      have hk0 : (0:ℤ)≤4^k := by positivity
      omega
  · let z : I := (i,j,1)
    have rn : n ≡ m z/2 [MOD m z] := cn z
    have rk : k ≡ m z/2 [MOD m z] := ck z
    have dv := plus_minus n k (m z) (pos z) (lower_residue (odd z) rn) (lower_residue (odd z) rk)
    simp only [sub_eq_add_neg] at dv
    rw [← eq] at dv
    apply true_not_prime n k (m z) p big small (q z) (le z) prime _ dv
    have : (0:ℤ)≤4^k := by positivity
    omega
  · let z : I := (i,j,0)
    have rn : n ≡ 0 [MOD m z] := cn z
    have rk : k ≡ (m z+1)/2 [MOD m z] := ck z
    have dv := minus_plus n k (m z) kp (Nat.modEq_zero_iff_dvd.mp rn) (upper_residue kp (odd z) rk)
    simp only [sub_eq_add_neg] at dv
    rw [← eq] at dv
    exact true_not_prime n k (m z) p big small (q z) (le z) prime (by omega) dv
  · let z : I := (i,j,2)
    have rn : n ≡ (m z+1)/2 [MOD m z] := cn z
    have rk : k ≡ 0 [MOD m z] := ck z
    have dv := minus_minus n k (m z) (by omega) (upper_residue (by omega) (odd z) rn) (Nat.modEq_zero_iff_dvd.mp rk)
    simp only [sub_eq_add_neg] at dv
    rw [← eq] at dv
    exact true_not_prime n k (m z) p big small (q z) (le z) prime (by omega) dv

#print axioms composite_blocks
end FourPrime
