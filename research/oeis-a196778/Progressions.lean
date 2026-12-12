import Certificates

namespace FourPrime

/-- Any three pairwise coprime odd sieve moduli can be imposed on the three signs together. -/
theorem simultaneous (A B C N : ℕ) (ab : A.Coprime B) (ac : A.Coprime C)
    (bc : B.Coprime C) (a0 : 0<A) (bodd : B%2=1) (codd : C%2=1) :
    ∃ n ≥ N, A ∣ n ∧ B ∣ 2*n+1 ∧ C ∣ 2*n-1 := by
  let r := Nat.chineseRemainder ab 0 (B/2)
  let q := Nat.chineseRemainder (ac.mul_left bc) r.val ((C+1)/2)
  have qa : q.val ≡ 0 [MOD A] := ((q.property.1).of_dvd (dvd_mul_right A B)).trans r.property.1
  have qb : q.val ≡ B/2 [MOD B] := ((q.property.1).of_dvd (dvd_mul_left B A)).trans r.property.2
  let M := A*B*C
  let n := q.val+(N+1)*M
  have ma : A ∣ (N+1)*M := dvd_mul_of_dvd_right ((dvd_mul_right A B).trans (dvd_mul_right (A*B) C)) _
  have mb : B ∣ (N+1)*M := dvd_mul_of_dvd_right ((dvd_mul_left B A).trans (dvd_mul_right (A*B) C)) _
  have mc : C ∣ (N+1)*M := dvd_mul_of_dvd_right (dvd_mul_left C (A*B)) _
  have ha : n ≡ 0 [MOD A] := by simpa [n] using qa.add ma.modEq_zero_nat
  have hb : n ≡ B/2 [MOD B] := by simpa [n] using qb.add mb.modEq_zero_nat
  have hc : n ≡ (C+1)/2 [MOD C] := by simpa [n] using q.property.2.add mc.modEq_zero_nat
  have product_pos : 0<M := Nat.mul_pos (Nat.mul_pos a0 (by omega)) (by omega)
  have hn : N+1 ≤ n := by
    have := Nat.mul_le_mul_left (N+1) product_pos
    dsimp [n]; omega
  have hw : 2*n+1 ≡ 2*(B/2)+1 [MOD B] := (hb.mul_left 2).add_right 1
  have he : 2*n ≡ 2*((C+1)/2) [MOD C] := hc.mul_left 2
  rw [show 2*(B/2)+1=B by omega] at hw
  rw [show 2*((C+1)/2)=C+1 by omega] at he
  have div : C ∣ 2*n-1 := by
    have hg : 2*n-1+1 ≡ C+1 [MOD C] := by simpa [show 2*n-1+1=2*n by omega] using he
    exact Nat.modEq_zero_iff_dvd.mp ((Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) hg).trans (dvd_refl C).modEq_zero_nat)
  exact ⟨n,by omega,Nat.modEq_zero_iff_dvd.mp ha,Nat.modEq_zero_iff_dvd.mp (hw.trans (dvd_refl B).modEq_zero_nat),div⟩

#print axioms simultaneous
end FourPrime
