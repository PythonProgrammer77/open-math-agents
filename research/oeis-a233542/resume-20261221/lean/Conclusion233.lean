import OMAReductions.R_oeis_a233542_R3
import Verified

/-! The first certificate from the previous investigation supplies
the preliminary case in the new reduction. -/
namespace Sun233

theorem zero_level {n : ℕ} (hn : 5 < n) (hc : n ≤ 100000) :
    let M := Nat.sqrt (n-1)
    let F := fun k : ℕ => (k ^ 2).totient * (n - k ^ 2).totient - 1
    0 < ((Finset.Icc 1 M).filter fun k =>
      2 ≤ F k ∧ F k < (F k).minFac * ((F k).minFac + 2*0)).card := by
  obtain ⟨k, m, hk, hm, he, hp⟩ := Sun.verified n hn hc
  apply Finset.card_pos.mpr
  refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk, Nat.le_sqrt.mpr ?_⟩, ?_⟩⟩
  · rw [← sq]
    omega
  · have hh : n - k ^ 2 = m := by omega
    dsimp only
    rw [hh, hp.minFac_eq, mul_zero, Nat.add_zero]
    exact ⟨hp.two_le, by have := hp.two_le; nlinarith⟩

theorem from_tail
    (low : ∀ n : ℕ, 8192 < n →
      let M := Nat.sqrt (n - 1)
      let L := Nat.log 2 n
      let G := Nat.log 2 L
      let F := fun k : ℕ => Nat.totient (k ^ 2) * Nat.totient (n - k ^ 2) - 1
      ∃ j : ℕ, (3 ≤ j ∧ j ≤ G) ∧ M * j / (L * G) < ((Finset.Icc 1 M).filter fun k =>
        2 ≤ F k ∧ F k < (F k).minFac * ((F k).minFac + 2*j)).card)
    (upper : OMA.R_oeis_a233542_R3.H2) :
    type_of% @OMA.S_oeis_a233542.main := by
  apply OMA.R_oeis_a233542_R3.main _ upper
  intro n hn
  by_cases hb : n ≤ 8192
  · refine ⟨0, by rw [if_pos hb], ?_⟩
    rw [mul_zero, Nat.zero_div]
    exact zero_level hn (by omega)
  · obtain ⟨j,hj,hc⟩ := low n (by omega)
    exact ⟨j, by rw [if_neg hb]; exact hj, hc⟩
end Sun233

#print axioms Sun233.zero_level
#print axioms Sun233.from_tail
