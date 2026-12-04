import FormalConjectures.ErdosProblems.«864»

/-! Reduction of Erdős 864 to a finite weighted difference estimate and the case in
which more than two fifths of the set has a partner across the exceptional sum.
The reflection observation was recorded by dsquirrel in the team notes for 864. -/

open Finset Filter Erdos864

namespace OMA.R_Erdos864_erdos_864_R3

/-- Give weight seven to marks having a reflection partner and ten to all others. -/
def H1 : Prop :=
  ∀ (N : ℕ) (A : Finset ℕ), A ⊆ Icc 1 N → ∀ s : ℕ,
    (∀ n, 1 < (sumRepresentations A n).card → n = s) →
    let P := A.filter (fun a => a ≤ s ∧ s-a ∈ A)
    (10*A.card - 3*P.card)^2 ≤ 101*(N+100*A.card)

/-- The remaining case has a positive proportion of marks paired at the same sum. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ A : Finset ℕ, A ⊆ Icc 1 N → ∀ s : ℕ,
    (∀ n, 1 < (sumRepresentations A n).card → n = s) →
    2*A.card < 5*(A.filter (fun a => a ≤ s ∧ s-a ∈ A)).card →
    (A.card : ℝ) ≤ (1+ε)*(2/Real.sqrt 3)*Real.sqrt (N : ℝ)

private lemma sparse_sq {k p N : ℕ} (hN : 27000000 ≤ N)
    (hs : 5*p ≤ 2*k) (hb : (10*k - 3*p)^2 ≤ 101*(N+100*k)) : 3*k^2 ≤ 4*N := by
  have hl : 44*k ≤ 5*(10*k-3*p) := by omega
  have hq := Nat.pow_le_pow_left hl 2
  by_cases hk : k ≤ 6000
  · have hk2 := Nat.pow_le_pow_left hk 2
    nlinarith only [hk2, hN]
  · have hlarge : 6000*k ≤ k*k := Nat.mul_le_mul_right k (by omega)
    by_contra! hbad
    nlinarith only [hq, hb, hbad, hlarge]

private lemma real_bound {k N : ℕ} (h : 3*k^2 ≤ 4*N) {ε : ℝ} (he : 0 < ε) :
    (k : ℝ) ≤ (1+ε)*(2/Real.sqrt 3)*Real.sqrt (N : ℝ) := by
  have h3 : (0 : ℝ) < Real.sqrt 3 := by positivity
  have hs : (k : ℝ)*Real.sqrt 3 ≤ 2*Real.sqrt (N : ℝ) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
      Real.sq_sqrt (Nat.cast_nonneg N)]
    have h' : 3*(k:ℝ)^2 ≤ 4*(N:ℝ) := by exact_mod_cast h
    linarith
  calc
    (k : ℝ) ≤ (2/Real.sqrt 3)*Real.sqrt (N : ℝ) := by
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ h3).mpr hs
    _ = 1*(2/Real.sqrt 3)*Real.sqrt (N : ℝ) := by ring
    _ ≤ _ := by gcongr; linarith

theorem main : H1 → H2 → type_of% @Erdos864.erdos_864 := by
  intro hpack hdense ε he
  filter_upwards [eventually_ge_atTop (27000000 : ℕ), hdense ε he] with N hN hD
  intro A hA h
  obtain ⟨s, hs⟩ : ∃ s : ℕ, ∀ n, 1 < (sumRepresentations A n).card → n = s := by
    by_cases ex : ∃ n, 1 < (sumRepresentations A n).card
    · obtain ⟨s, hs⟩ := ex
      exact ⟨s, fun n hn => h n s hn hs⟩
    · exact ⟨0, fun n hn => (ex ⟨n,hn⟩).elim⟩
  by_cases hd : 2*A.card < 5*(A.filter (fun a => a ≤ s ∧ s-a ∈ A)).card
  · exact hD A hA s hs hd
  · exact real_bound (sparse_sq hN (Nat.le_of_not_gt hd) (hpack N A hA s hs)) he

end OMA.R_Erdos864_erdos_864_R3
