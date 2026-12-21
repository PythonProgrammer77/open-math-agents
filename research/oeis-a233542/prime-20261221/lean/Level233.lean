import Gap233
/-! The restricted R3 test and an exact comparison of levels. -/
namespace Sun233.Large
open OMA.R_oeis_a233542_R3

theorem prime_at_level {p t m j : ℕ} (hp : p.Prime) (ht : 0 < t) (hlt : t < p)
    (hm : 0 < m) (h4 : 4 ∣ p-1) (hne : ¬p ∣ m.totient)
    (block : ∀ h : ℕ, 3 ≤ h → h < j → h%2=1 →
      ∃ d : ℕ, d ∣ ((p*t)^2).totient ∧ ∀ z : ℕ, (z^2+1)%d ≠ h^2%d)
    (h2 : 2 ≤ value (p*t) m)
    (hs : value (p*t) m < (value (p*t) m).minFac*((value (p*t) m).minFac+2*j)) :
    (value (p*t) m).Prime := by
  by_contra hc
  have ho : value (p*t) m % 2 = 1 := by
    have h := minus_one_mod (by decide : 0 < 4)
      (h4.trans (pred_dvd hp (Nat.mul_pos hp.pos ht) hm (dvd_mul_right p t)))
    omega
  obtain ⟨h,u,hh,_,hu⟩ := square_defect ho h2 hs hc
  exact gap_free hp ht hlt hm h4 hne block h hh u hu

def survivors (I : Finset ℕ) (F : ℕ → ℕ) (j : ℕ) : Finset ℕ :=
  I.filter fun k => 2 ≤ F k ∧ F k < (F k).minFac*((F k).minFac+2*j)

noncomputable def shifts (I : Finset ℕ) (F : ℕ → ℕ) (a j : ℕ) : Finset ℕ := by
  classical
  exact I.filter fun k => ∃ h u : ℕ, a ≤ h ∧ h < j ∧ h+2 ≤ u ∧ F k + h^2 = u^2

theorem new_survivors (I : Finset ℕ) (F : ℕ → ℕ) (a j : ℕ)
    (ho : ∀ k ∈ I, F k % 2 = 1) :
    survivors I F j ⊆ survivors I F a ∪ shifts I F a j := by
  classical
  intro k hk
  obtain ⟨hi,h2,hj⟩ := Finset.mem_filter.mp hk
  by_cases ha : F k < (F k).minFac*((F k).minFac+2*a)
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,h2,ha⟩)
  have hc : ¬ (F k).Prime := by
    intro hp
    apply ha
    rw [hp.minFac_eq]
    nlinarith
  let p := (F k).minFac
  let q := F k / p
  have hp : 2 ≤ p := (Nat.minFac_prime (show F k ≠ 1 by omega)).two_le
  have he : p*q = F k := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have hlo : p+2*a ≤ q := le_of_not_gt fun h => ha
    (he.symm.trans_lt (Nat.mul_lt_mul_of_pos_left h (by omega)))
  have hhi : q < p+2*j := Nat.lt_of_mul_lt_mul_left (he.trans_lt hj)
  have hodd := ho k hi
  have heo : p%2 * (q%2) %2 = 1 := by rw [← Nat.mul_mod,he,hodd]
  have hp1 : p%2=1 := by
    by_contra hh
    rw [show p%2=0 by omega, zero_mul] at heo
    contradiction
  rw [hp1,one_mul,Nat.mod_mod] at heo
  let h := (q-p)/2
  have hq : q = p+2*h := by unfold h; omega
  apply Finset.mem_union_right
  unfold shifts
  refine Finset.mem_filter.mpr ⟨hi,h,p+h,by omega,by omega,by omega,?_⟩
  rw [← he,hq]
  ring

theorem compare_levels (I : Finset ℕ) (F : ℕ → ℕ) (a j b c : ℕ)
    (ho : ∀ k ∈ I, F k % 2 = 1) (hd : b+(shifts I F a j).card ≤ c)
    (hs : c < (survivors I F j).card) : b < (survivors I F a).card := by
  have h := (Finset.card_le_card (new_survivors I F a j ho)).trans
    (Finset.card_union_le _ _)
  omega

end Sun233.Large
#print axioms Sun233.Large.prime_at_level
#print axioms Sun233.Large.compare_levels
