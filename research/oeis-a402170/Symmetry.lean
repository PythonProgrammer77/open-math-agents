import Mathlib
import OMAStatements.S_oeis_a402170

namespace RectMatch
open OMA.S_oeis_a402170

theorem symmetric {S : ℕ → ℕ → ℕ} (h : IsSumArray S) (n k : ℕ) : S n k=S k n := by
  suffices all : ∀ w a b, a+b=w → S a b=S b a by exact all _ n k rfl
  intro w
  induction w using Nat.strong_induction_on with
  | h w ih =>
    intro a b wdef
    by_cases ha : a=0
    · subst a; rw [h.2.1,h.1]
    by_cases hb : b=0
    · subst b; rw [h.1,h.2.1]
    have lower (c d : ℕ) (hc : 0<c) (hd : 0<d) (sz : c+d=w) : S c d ≤ S d c := by
      apply (h.2.2 c d hc hd).2
      refine ⟨(h.2.2 d c hd hc).1.1,?_⟩
      intro i hi j hj eq
      have t := (h.2.2 d c hd hc).1.2 j hj i hi
      have s1 := ih (i+j) (by omega) i j rfl
      have s2 := ih (i+d) (by omega) i d rfl
      have s3 := ih (c+j) (by omega) c j rfl
      omega
    exact Nat.le_antisymm (lower a b (by omega) (by omega) wdef) (lower b a (by omega) (by omega) (by omega))

theorem row_unique {S : ℕ → ℕ → ℕ} (h : IsSumArray S) {n : ℕ} (hn : 0<n) :
    Function.Injective (S n) := by
  have diff {j k : ℕ} (lt : j<k) : S n j ≠ S n k := by
    have e := (h.2.2 n k hn (by omega)).1.2 0 hn j lt
    rw [h.2.1,h.2.1] at e
    omega
  intro i j e
  rcases lt_trichotomy i j with l|l|l
  · exact (diff l e).elim
  · exact l
  · exact (diff l e.symm).elim

/-- A value at a positive vertex pairs that vertex with a unique partner.
Transposition supplies the reverse edge, including on the diagonal. -/
theorem partner_iff {S : ℕ → ℕ → ℕ} (h : IsSumArray S) {x p v k : ℕ} (hp : 0<p)
    (e : S x p=v) : S p k=v ↔ k=x := by
  have rev : S p x=v := (symmetric h p x).trans e
  exact ⟨fun eq => row_unique h hp (eq.trans rev.symm),fun eq => eq ▸ rev⟩

/-- Distinct columns have distinct differences for any pair of distinct rows. -/
theorem diff_inj {S : ℕ → ℕ → ℕ} (h : IsSumArray S) {i n : ℕ} (hi : i<n) :
    Function.Injective (fun j => (S i j:ℤ)-S n j) := by
  have diff {j k : ℕ} (lt : j<k) :
      (S i j:ℤ)-S n j ≠ (S i k:ℤ)-S n k := by
    have e := (h.2.2 n k (by omega) (by omega)).1.2 i hi j lt
    omega
  intro j k e
  rcases lt_trichotomy j k with l|l|l
  · exact (diff l e).elim
  · exact l
  · exact (diff l e.symm).elim

def Blocks (S : ℕ → ℕ → ℕ) (n v i j k : ℕ) : Prop :=
  j<k ∧ v<S n j ∧ v+S i j=S i k+S n j

/-- Each blocker color is an ordered partial matching, with a strictly decreasing
row value along its edges. -/
theorem match_edges {S : ℕ → ℕ → ℕ} (h : IsSumArray S) {n v i j k : ℕ} (hp : 0 < i)
    (hi : i<n) (e : Blocks S n v i j k) :
    S k i < S j i ∧ (∀ u, Blocks S n v i j u → u=k) ∧
    (∀ u, Blocks S n v i u k → u=j) := by
  rcases e with ⟨_,less,eq⟩
  constructor
  · rw [symmetric h k i,symmetric h j i]; omega
  constructor
  · intro u e'; obtain ⟨_,_,eq'⟩ := e'; apply row_unique h hp; omega
  · intro u e'; obtain ⟨_,_,eq'⟩ := e'; apply diff_inj h hi; dsimp; omega

#print axioms symmetric
#print axioms match_edges
end RectMatch
