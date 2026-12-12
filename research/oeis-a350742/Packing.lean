import Words
namespace SquareSisyphus
open Finset

def hits (B N : ℕ) : Finset ℕ := (Icc 1 N).filter (fun i => valley i ≤ B)

lemma mem_hits {B N i : ℕ} : i ∈ hits B N ↔ 0 < i ∧ i≤N ∧ valley i≤B := by
  simp [hits,and_assoc]; omega

lemma block_gap {k l D : ℕ} (hd : 0<D) (e : k/D=l/D) : l < k+D := by
  have := Nat.mod_lt l hd
  have a := Nat.mod_add_div l D
  have b := Nat.mod_add_div k D
  rw [e] at b;omega

/-- In each block of D starts the last bounded valley is counted once. All
other starts can be indexed by their two endpoint values and a halving word. -/
theorem packing {N D L B : ℕ} (hD : 0<D) (hN : N≤2^L) :
    (hits B N).card ≤ (N/D+1)+(D+1)*((B+1)*((B+1)*(2*L+6)^D)) := by
  classical
  let T := hits B N
  let later := fun k : ℕ => ∃ l∈T, k<l ∧ k/D=l/D
  let U := T.filter later
  let V := T.filter (fun k => ¬later k)
  have cv : V.card ≤ N/D+1 := by
    rw [←card_range (N/D+1)]
    apply card_le_card_of_injOn (fun k => k/D)
    · intro k hk
      obtain ⟨hk,_⟩ := mem_filter.mp hk
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_hits.mp hk).2.1))
    · intro k hk l hl e
      obtain ⟨hk,nk⟩ := mem_filter.mp hk
      obtain ⟨hl,nl⟩ := mem_filter.mp hl
      rcases lt_trichotomy k l with h|h|h
      · exact False.elim (nk ⟨l,hl,h,e⟩)
      · exact h
      · exact False.elim (nl ⟨k,hk,h,e.symm⟩)
  let endp (u : U) := Classical.choose (mem_filter.mp u.property).2
  have H (u : U) : endp u∈T ∧ (u:ℕ)<endp u ∧ (u:ℕ)/D=endp u/D :=
    Classical.choose_spec (mem_filter.mp u.property).2
  have S (u : U) := mem_hits.mp (mem_filter.mp u.property).1
  have E (u : U) := mem_hits.mp (H u).1
  let gap (u : U) := endp u-(u:ℕ)
  have G (u : U) : 0<gap u ∧ gap u<D ∧ (u:ℕ)+gap u=endp u := by
    have z := H u;have b := block_gap hD z.2.2;dsimp [gap];omega
  let W := 2*L+6
  let label (u : U) (i : Fin D) : Fin W :=
    if h : (i:ℕ)<gap u then ⟨depth (u+i),depth_bound (by have := S u;omega)
      (by have := G u; have := E u;omega)⟩ else ⟨0,by dsimp [W];omega⟩
  let code (u : U) : Fin (D+1) × Fin (B+1) × Fin (B+1) × (Fin D → Fin W) :=
    (⟨gap u,by have :=G u;omega⟩,⟨valley u,by have := S u;omega⟩,
      ⟨valley (endp u),by have := E u;omega⟩,label u)
  have inj : Function.Injective code := by
    intro u v eq
    have hd : gap u=gap v := congrArg (fun p => p.1.val) eq
    have hs : valley u=valley v := congrArg (fun p => p.2.1.val) eq
    have ht : valley (endp u)=valley (endp v) := congrArg (fun p => p.2.2.1.val) eq
    apply Subtype.ext
    apply word_identifies_start (S u).1 (S v).1 (G u).1 hs
    · convert ht using 1 <;> congr 1
      · exact (G u).2.2
      · rw [hd];exact (G v).2.2
    · intro i hi
      let j : Fin D := ⟨i,by have :=G u;omega⟩
      have h := congrArg (fun p => (p.2.2.2 j).val) eq
      change (label u j).val=(label v j).val at h
      simpa [label,j,hi,hd ▸ hi] using h
  have cu := Fintype.card_le_of_injective code inj
  simp [W,Fintype.card_fin] at cu
  have total : U.card+V.card=T.card := card_filter_add_card_filter_not ..
  change T.card ≤ _
  omega
#print axioms packing
end SquareSisyphus
