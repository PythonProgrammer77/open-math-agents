import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Metric

namespace PentagonPorts
open SimpleGraph

private def residue (p : Bool) (x : Fin 5) : Fin 10 :=
  if x.val % 2 = p.toNat then ⟨x.val, by omega⟩ else ⟨x.val + 5, by omega⟩

private def height (s : Fin 10) (p : Bool) (x : Fin 5) : ℕ := (residue p x - s).val

private theorem residue_correct : ∀ (s : Fin 10) (p : Bool) (x : Fin 5),
    (height s p x + s.val) % 5 = x.val ∧
    (height s p x + s.val) % 2 = p.toNat := by decide

/-- Three residues on the ten-cycle have a complementary gap of length at least four. -/
private theorem zeroWindow : ∀ b c : Fin 10, ∃ s : Fin 10,
    (0 - s).val ≤ 6 ∧ (b-s).val ≤ 6 ∧ (c-s).val ≤ 6 := by decide

private theorem threeWindow (a b c : Fin 10) : ∃ s : Fin 10,
    (a-s).val ≤ 6 ∧ (b-s).val ≤ 6 ∧ (c-s).val ≤ 6 := by
  obtain ⟨s, h₀, h₁, h₂⟩ := zeroWindow (b-a) (c-a)
  exact ⟨s+a, by simpa only [sub_add_eq_sub_sub_swap, sub_self] using h₀,
    by simpa only [sub_add_eq_sub_sub_swap] using h₁,
    by simpa only [sub_add_eq_sub_sub_swap] using h₂⟩

private theorem dist_parity {V : Type*} {G : SimpleGraph V} (connected : G.Connected)
    (b : G.Coloring Bool) (u v : V) : (G.dist u v + (b u).toNat) % 2 = (b v).toNat := by
  obtain ⟨walk, hw⟩ := connected.exists_walk_length_eq_dist u v
  have h := b.even_length_iff_congr walk
  rw [hw, Nat.even_iff] at h
  cases h₀ : b u <;> cases h₁ : b v <;> simp [h₀, h₁] at h ⊢ <;> omega

private def toC (s : Fin 10) (h : ℕ) : Fin 5 := ⟨(h+s.val)%5, Nat.mod_lt _ (by decide)⟩

private theorem oneStep (s : Fin 10) (m n : ℕ) (h : m+1=n ∨ n+1=m) :
    (cycleGraph 5).Adj (toC s m) (toC s n) := by
  have basic : ∀ i : Fin 5, (cycleGraph 5).Adj i (i + 1) := by decide
  have suc (v : ℕ) : toC s (v+1) = toC s v + 1 := by
    apply Fin.ext
    simp only [toC, Fin.val_add, Fin.val_one]
    omega
  rcases h with h|h
  · rw [← h, suc]; exact basic _
  · rw [← h, suc]; exact (basic _).symm

/-- Every assignment of three terminal colours extends in a connected bipartite graph
when the terminal distances are at least five. -/
theorem extendThree {V : Type*} {G : SimpleGraph V} (connected : G.Connected)
    (b : G.Coloring Bool) (v : Fin 3 → V) (wanted : Fin 3 → Fin 5)
    (apart : ∀ i j, i ≠ j → 5 ≤ G.dist (v i) (v j)) :
    ∃ f : G →g cycleGraph 5, ∀ i, f (v i) = wanted i := by
  let r (i : Fin 3) := residue (b (v i)) (wanted i)
  obtain ⟨s,h₀,h₁,h₂⟩ := threeWindow (r 0) (r 1) (r 2)
  let h (i : Fin 3) := height s (b (v i)) (wanted i)
  have bounded (i : Fin 3) : h i ≤ 6 := by fin_cases i <;> first | exact h₀ | exact h₁ | exact h₂
  have correct (i : Fin 3) := residue_correct s (b (v i)) (wanted i)
  have colourPar (i : Fin 3) : (h i + s.val) % 2 = (b (v i)).toNat := (correct i).2
  let cone (i : Fin 3) (x : V) := h i + G.dist (v i) x
  let H (x : V) := min (cone 0 x) (min (cone 1 x) (cone 2 x))
  have leCone (x : V) (i : Fin 3) : H x ≤ cone i x := by
    fin_cases i
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have attained (x : V) : ∃ i, H x = cone i x := by
    by_cases h0 : H x = cone 0 x
    · exact ⟨0,h0⟩
    by_cases h1 : H x = cone 1 x
    · exact ⟨1,h1⟩
    · refine ⟨2, ?_⟩; dsimp only [H] at *; omega
  have par (x : V) : (H x + s.val) % 2 = (b x).toNat := by
    obtain ⟨i,hi⟩ := attained x
    have hp := dist_parity connected b (v i) x
    have hq := colourPar i
    rw [hi]; dsimp only [cone]; omega
  have lipschitz {x y : V} (hxy : G.Adj x y) : H x ≤ H y + 1 := by
    obtain ⟨i,hi⟩ := attained y
    have hu := leCone x i
    have ht := connected.dist_triangle (u := v i) (v := y) (w := x)
    rw [dist_eq_one_iff_adj.mpr hxy.symm] at ht
    dsimp only [cone] at hi hu; omega
  have pins (i : Fin 3) : H (v i) = h i := by
    have hi := leCone (v i) i
    simp only [cone, dist_self, Nat.add_zero] at hi
    obtain ⟨j,hj⟩ := attained (v i)
    by_cases he : j=i
    · simpa only [he,cone,dist_self,Nat.add_zero] using hj
    have hd := apart j i he
    have hp := par (v i)
    have hq := colourPar i
    have hb := bounded i
    dsimp only [cone] at hj; omega
  let f : G →g cycleGraph 5 := ⟨fun x => toC s (H x), by
    intro x y hxy
    apply oneStep
    have hab := lipschitz hxy
    have hba := lipschitz hxy.symm
    have hx := par x
    have hy := par y
    have hne := b.valid hxy
    have hd : (b x).toNat ≠ (b y).toNat := by
      cases hx' : b x <;> cases hy' : b y <;> simp_all
    omega⟩
  refine ⟨f, fun i => ?_⟩
  change toC s (H (v i)) = wanted i
  rw [pins]
  exact Fin.ext (correct i).1

#print axioms extendThree
end PentagonPorts
