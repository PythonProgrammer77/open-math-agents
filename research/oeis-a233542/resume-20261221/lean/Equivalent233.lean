import OMAReductions.R_oeis_a233542_R2
import OMAReductions.R_oeis_a233542_R3
import Verified

/-! Exact coupled tests for the original conjecture, with the finite range discharged.
The two published reductions supply the forward factorizations. -/
namespace Sun233.Coupled

def I (n : ℕ) := Finset.Icc 1 (Nat.sqrt (n-1))
def f (n k : ℕ) := (k^2).totient * (n-k^2).totient - 1
def good (n : ℕ) := (I n).filter fun k => (f n k).Prime
def survivors (n : ℕ) := (I n).filter fun k => 2 ≤ f n k ∧ f n k < 2*(f n k).minFac^2
noncomputable def pairs (n : ℕ) : Finset ℕ := by
  classical
  exact (I n).filter fun k => ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ q < 2*p ∧ f n k = p*q
def narrow (n j : ℕ) := (I n).filter fun k =>
  2 ≤ f n k ∧ f n k < (f n k).minFac * ((f n k).minFac + 2*j)
noncomputable def squares (n j : ℕ) : Finset ℕ := by
  classical
  exact (I n).filter fun k => ∃ h t : ℕ, h < j ∧ h+2 ≤ t ∧ f n k + h^2 = t^2

theorem ratio_count (n : ℕ) :
    (good n).card + (pairs n).card = (survivors n).card := by
  classical
  have sub : pairs n ⊆ survivors n := by
    intro k hk
    obtain ⟨hi,p,q,hp,hq,hle,hlt,he⟩ := Finset.mem_filter.mp hk
    have hp2 := hp.two_le
    have h2 : 2 ≤ f n k := by rw [he]; nlinarith
    have hr : (f n k).minFac.Prime := Nat.minFac_prime (by omega)
    have hd : (f n k).minFac ∣ p*q := (Nat.minFac_dvd _).trans (dvd_of_eq he)

    have hmin : p ≤ (f n k).minFac := by
      rcases hr.dvd_mul.mp hd with hl|hh
      · exact ((Nat.prime_dvd_prime_iff_eq hr hp).mp hl).symm.le
      · exact hle.trans ((Nat.prime_dvd_prime_iff_eq hr hq).mp hh).symm.le
    refine Finset.mem_filter.mpr ⟨hi,h2,?_⟩
    calc
      f n k = p*q := he
      _ < p*(2*p) := Nat.mul_lt_mul_of_pos_left hlt hp.pos
      _ = 2*p^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmin _)
  have heq : good n = survivors n \ pairs n := by
    ext k
    rw [Finset.mem_sdiff]
    constructor
    · intro hk
      obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hk
      refine ⟨Finset.mem_filter.mpr ⟨hi,hp.two_le,?_⟩,?_⟩
      · rw [hp.minFac_eq]
        nlinarith [hp.two_le]
      · intro hh
        obtain ⟨_,p,q,hp',hq',_,_,h⟩ := Finset.mem_filter.mp hh
        rw [h] at hp
        exact Nat.not_prime_mul hp'.ne_one hq'.ne_one hp
    · rintro ⟨hk,hnot⟩
      obtain ⟨hi,h2,hs⟩ := Finset.mem_filter.mp hk
      refine Finset.mem_filter.mpr ⟨hi,?_⟩
      by_contra hc
      exact hnot (Finset.mem_filter.mpr ⟨hi, OMA.R_oeis_a233542_R2.split_survivor h2 hs hc⟩)
  rw [heq,Finset.card_sdiff_of_subset sub,Nat.sub_add_cancel (Finset.card_le_card sub)]

theorem narrow_count (n j : ℕ) (hn : 5 < n) :
    (good n).card + (narrow n j ∩ squares n j).card = (narrow n j).card := by
  classical
  have heq : good n = narrow n j \ squares n j := by
    ext k
    rw [Finset.mem_sdiff]
    constructor
    · intro hk
      obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hk
      refine ⟨Finset.mem_filter.mpr ⟨hi,hp.two_le,?_⟩,?_⟩
      · rw [hp.minFac_eq]
        nlinarith [hp.two_le]
      · intro hh
        obtain ⟨_,h,t,_,hlt,he⟩ := Finset.mem_filter.mp hh
        have hf : f n k = (t-h)*(t+h) := by
          have ht : t = t-h+h := by omega
          nlinarith [congrArg (fun z : ℕ => z^2) ht, congrArg (fun z : ℕ => (t-h)*z) ht]
        rw [hf] at hp
        exact Nat.not_prime_mul (by omega) (by omega) hp
    · rintro ⟨hk,hnot⟩
      obtain ⟨hi,h2,hs⟩ := Finset.mem_filter.mp hk
      refine Finset.mem_filter.mpr ⟨hi,?_⟩
      obtain ⟨hk1,hk2⟩ := Finset.mem_Icc.mp hi
      have hsq := Nat.le_sqrt.mp hk2
      rw [← sq] at hsq
      have ho : f n k % 2 = 1 :=
        OMA.R_oeis_a233542_R3.odd_value hk1 (by omega : 1 ≤ n-k^2) (by omega)
      by_contra hc
      exact hnot (Finset.mem_filter.mpr ⟨hi, OMA.R_oeis_a233542_R3.square_defect ho h2 hs hc⟩)
  rw [heq, Finset.card_sdiff_add_card_inter]

theorem tail : (type_of% @OMA.S_oeis_a233542.main) ↔
    ∀ n : ℕ, 100000 < n → 0 < (good n).card := by
  constructor
  · intro hall n hn
    obtain ⟨k,m,hk,hm,he,hp⟩ := hall n (by omega)
    refine Finset.card_pos.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk,?_⟩,?_⟩⟩
    · apply Nat.le_sqrt.mpr
      rw [← sq]
      omega
    · unfold f
      rw [show n-k^2 = m by omega]
      exact hp
  · intro h n hn
    by_cases he : n ≤ 100000
    · exact Sun.verified n hn he
    obtain ⟨k,hk⟩ := Finset.card_pos.mp (h n (by omega))
    obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hk
    obtain ⟨hk1,hk2⟩ := Finset.mem_Icc.mp hi
    have hsq := Nat.le_sqrt.mp hk2
    rw [← sq] at hsq
    exact ⟨k,n-k^2,hk1,by omega,by omega,hp⟩

theorem exact_R2 : (type_of% @OMA.S_oeis_a233542.main) ↔
    ∀ n : ℕ, 100000 < n → (pairs n).card < (survivors n).card := by
  rw [tail]
  exact forall_congr' fun n => imp_congr_right fun _ => by have := ratio_count n; omega

theorem exact_R3 (j : ℕ → ℕ) : (type_of% @OMA.S_oeis_a233542.main) ↔
    ∀ n : ℕ, 100000 < n → (narrow n (j n) ∩ squares n (j n)).card < (narrow n (j n)).card := by
  rw [tail]
  exact forall_congr' fun n => imp_congr_right fun hn => by
    have := narrow_count n (j n) (by omega)
    omega
end Sun233.Coupled
#print axioms Sun233.Coupled.exact_R2
#print axioms Sun233.Coupled.exact_R3
