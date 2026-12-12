import Symmetry

namespace RectMatch
open OMA.S_oeis_a402170
open Finset

theorem pos {S : ℕ → ℕ → ℕ} (h : IsSumArray S) (a b : ℕ) : 1≤S a b := by
  by_cases ha : a=0
  · simp [ha,h.2.1]
  by_cases hb : b=0
  · simp [hb,h.1]
  exact (h.2.2 _ _ (by omega) (by omega)).1.1

theorem interior {S : ℕ → ℕ → ℕ} (h : IsSumArray S) {a b : ℕ} (ha : 0<a) (hb : 0<b) :
    2≤S a b := by
  have dif : S a b ≠ S a 0 := fun eq => hb.ne' (row_unique h ha eq)
  rw [h.1] at dif
  have := pos h a b
  omega

/-- Unmatched vertices in a square for the smallest positive value of the
unshifted array. In the project's one-based entries this value is 2. -/
def hole (S : ℕ → ℕ → ℕ) (K n : ℕ) := 0<n ∧ n≤K ∧ ∀ j≤K, S n j≠2

/-- A pair of unmatched vertices forces a northwestern entry strictly
larger than both wings; both row and column indices are positive. -/
theorem pair_witness {S : ℕ → ℕ → ℕ} (h : IsSumArray S) {K n k : ℕ}
    (hn : hole S K n) (hk : hole S K k) :
    ∃ i<n, ∃ j<k, 0 < i ∧ 0<j ∧ 2<S n j ∧ 2<S k i ∧
      2+S i j=S n j+S k i := by
  rcases hn with ⟨pn,bn,missn⟩
  rcases hk with ⟨pk,bk,missk⟩
  have high : 2<S n k := by have := interior h pn pk; exact lt_of_le_of_ne this (Ne.symm (missn k bk))
  have min := (h.2.2 n k pn pk)
  obtain ⟨i,ilt,j,jlt,eq⟩ : ∃ i<n, ∃ j<k, 2+S i j=S i k+S n j := by
    by_contra! none
    exact high.not_ge (min.2 ⟨by decide,none⟩)
  have eq' : 2+S i j=S n j+S k i := by rw [symmetric h k i]; omega
  have hi : 0 < i := by
    by_contra! z; have iz : i=0 := by omega
    rw [iz,h.2.1,h.2.1] at eq
    have := missn j (by omega); omega
  have hj : 0<j := by
    by_contra! z; have jz : j=0 := by omega
    rw [jz,h.1,h.1] at eq'
    have := missk i (by omega); omega
  exact ⟨i,ilt,j,jlt,hi,hj,lt_of_le_of_ne (interior h pn hj) (Ne.symm (missn j (by omega))),
    lt_of_le_of_ne (interior h pk hi) (Ne.symm (missk i (by omega))),eq'⟩

/-- The same earlier entry can obstruct only finitely many pairs of vertices,
even across squares of all sizes. Lower cutoffs on either wing tighten the count. -/
theorem capacity {S : ℕ → ℕ → ℕ} (h : IsSumArray S) {i j v L R : ℕ}
    (hi : 0 < i) (hj : 0<j) (E : Finset (ℕ×ℕ))
    (go : ∀ z ∈ E, L≤S z.1 j ∧ R≤S z.2 i ∧ v+S i j=S z.1 j+S z.2 i) :
    E.card ≤ (v+S i j+1)-(L+R) := by
  classical
  let f : ℕ×ℕ → ℕ := fun z => S z.1 j-L
  apply le_trans (Finset.card_le_card_of_injOn f (t:=Finset.range ((v+S i j+1)-(L+R))) ?_ ?_)
    (le_of_eq (Finset.card_range _))
  · intro z hz
    obtain ⟨zl,zr,total⟩ := go z hz
    apply Finset.mem_range.mpr
    dsimp [f]; omega
  · intro u hu z hz same
    obtain ⟨ul,ur,ue⟩ := go u hu
    obtain ⟨zl,zr,ze⟩ := go z hz
    dsimp [f] at same
    have a : S j u.1=S j z.1 := by rw [symmetric h j u.1,symmetric h j z.1]; omega
    have b : S i u.2=S i z.2 := by rw [symmetric h i u.2,symmetric h i z.2]; omega
    exact Prod.ext (row_unique h hj a) (row_unique h hi b)

#print axioms pair_witness
#print axioms capacity
end RectMatch
