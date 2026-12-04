import OMAReductions.R_Erdos864_erdos_864_R1

/-! Erdős–Freud's sharp constant for a set covered by two intervals of
combined length at most two thirds of the ambient interval. The
difference multiplicity observation was previously recorded by dsquirrel
(team note 124656). The two-interval class includes the classical lower
bound construction of Erdős and Freud. -/

open Finset

namespace OMA.R_Erdos864_erdos_864_R1_H2_R1

/-- Second-moment packing in any support for the translates of the marks. -/
def H1 : Prop :=
  ∀ (A S : Finset ℕ) (t : ℕ), (∃ s : ℕ, ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    a ≤ b → c ≤ d → a+b = c+d → (a,b) ≠ (c,d) → a+b = s) →
    (∀ i ∈ range t, ∀ a ∈ A, a+i ∈ S) →
    (t*A.card)^2 ≤ S.card*(t*(A.card+2*t))

/-- It remains to handle sets that escape every two-interval cover of this size. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ A : Finset ℕ,
    A ⊆ Icc 1 N → (∃ s : ℕ, ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    a ≤ b → c ≤ d → a+b = c+d → (a,b) ≠ (c,d) → a+b = s) → ¬ (∃ a l b r : ℕ, 3*(l+r) ≤ 2*N ∧ A ⊆ Ico a (a+l) ∪ Ico b (b+r)) →
    3*m^2*A.card^2 ≤ 4*(m+1)^2*N

private lemma shift_support (A : Finset ℕ) (a l b r t : ℕ)
    (h : A ⊆ Ico a (a+l) ∪ Ico b (b+r)) :
    let S := Ico a (a+l+t) ∪ Ico b (b+r+t)
    S.card ≤ l+r+2*t ∧ ∀ i ∈ range t, ∀ x ∈ A, x+i ∈ S := by
  dsimp only
  constructor
  · have h' := Finset.card_union_le (Ico a (a+l+t)) (Ico b (b+r+t))
    simp only [Nat.card_Ico] at h'
    omega
  · intro i hi x hx
    have hi := mem_range.mp hi
    rcases mem_union.mp (h hx) with hy | hy
    · apply mem_union_left
      obtain ⟨h0,h1⟩ := mem_Ico.mp hy
      exact mem_Ico.mpr ⟨by omega,by omega⟩
    · apply mem_union_right
      obtain ⟨h0,h1⟩ := mem_Ico.mp hy
      exact mem_Ico.mpr ⟨by omega,by omega⟩
private theorem gap_arithmetic {m N L k : ℕ} (hm : 1 ≤ m) (hN : (12*(m+1)^2)^2 ≤ N)
    (hlen : 3*L ≤ 2*N)
    (pack : ∀ u : ℕ, 0<u → u*k^2 ≤ (L+2*u*k)*(1+2*u)) :
    3*m^2*k^2 ≤ 4*(m+1)^2*N := by
  by_cases hk : k ≤ 12*(m+1)^2
  · have hn := (Nat.pow_le_pow_left hk 2).trans hN
    have hcoef : 3*m^2 ≤ 4*(m+1)^2 := by nlinarith
    exact Nat.mul_le_mul hcoef hn
  have hstep := pack 1 (by decide)
  have hk12 : 12 ≤ k := by nlinarith
  have hk12' := Nat.mul_le_mul_right k hk12
  have hkn : k^2 ≤ 4*N := by nlinarith only [hstep, hlen, hk12']
  have hk4 : 4*(2*m^2+m) ≤ k := by nlinarith
  have hk4' := Nat.mul_le_mul_right k hk4
  have cost : (2*m^2+m)*k ≤ N := by nlinarith only [hk4',hkn]
  have bound := Nat.mul_le_mul_left (3*m) (pack m hm)
  have length := Nat.mul_le_mul_left (m*(1+2*m)) hlen
  have err := Nat.mul_le_mul_left (6*m) cost
  nlinarith only [bound,length,err]

theorem main : H1 → H2 → OMA.R_Erdos864_erdos_864_R1.H2 := by
  intro pack residual m hm
  obtain ⟨M, hM⟩ := residual m hm
  refine ⟨max M ((12*(m+1)^2)^2), ?_⟩
  intro N hN A hA hE
  by_cases h : (∃ a l b r : ℕ, 3*(l+r) ≤ 2*N ∧ A ⊆ Ico a (a+l) ∪ Ico b (b+r))
  · obtain ⟨a,l,b,r,hlen,cover⟩ := h
    apply gap_arithmetic hm ((le_max_right _ _).trans hN) hlen
    intro u hu
    by_cases hk : A.card = 0
    · simp [hk]
    let t := u*A.card
    let S := Ico a (a+l+t) ∪ Ico b (b+r+t)
    have ⟨hcard,hs⟩ := shift_support A a l b r t cover
    have raw := (pack A S t hE hs).trans (Nat.mul_le_mul_right _ hcard)
    have cpos : 0 < u*A.card^2 := by positivity
    refine Nat.le_of_mul_le_mul_left ?_ cpos
    dsimp only [t] at raw
    calc
      u*A.card^2 * (u*A.card^2) = (u*A.card*A.card)^2 := by ring
      _ ≤ (l+r+2*(u*A.card))*(u*A.card*(A.card+2*(u*A.card))) := raw
      _ = u*A.card^2 * ((l+r+2*u*A.card)*(1+2*u)) := by ring
  · exact hM N ((le_max_left _ _).trans hN) A hA hE h

end OMA.R_Erdos864_erdos_864_R1_H2_R1
