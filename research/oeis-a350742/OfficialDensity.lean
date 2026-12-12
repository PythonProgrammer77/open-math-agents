import Physical
namespace SquareSisyphus
open Finset OMA.S_oeis_a350742

def smallTerms (B N : ℕ) := (Icc 1 N).filter (fun n => a n ≤ B)

theorem physical_count (B N : ℕ) :
    (smallTerms B N).card ≤ 2+(hits B N).card*(B+2) := by
  classical
  let T := smallTerms B N
  let S := T.filter (fun n => 3≤n)
  let early := T.filter (fun n => ¬3≤n)
  have he : early.card≤2 := by
    have sub : early⊆Icc 1 2 := by
      intro n hn
      obtain ⟨h,low⟩:= mem_filter.mp hn
      obtain ⟨r,_⟩:= mem_filter.mp h
      have := (mem_Icc.mp r).1
      exact mem_Icc.mpr ⟨this,by omega⟩
    simpa using card_le_card sub
  have near (n : S) : ∃ k∈hits B N, time k≤(n:ℕ)-1+B ∧ (n:ℕ)-1≤time k+1 := by
    obtain ⟨h,large⟩ := mem_filter.mp n.property
    obtain ⟨r,small⟩ := mem_filter.mp h
    have hv : value ((n:ℕ)-1)≤B := small
    obtain ⟨k,hk,kn,v,lo,hi⟩ := near_marker (by omega : 2≤(n:ℕ)-1) hv
    exact ⟨k,mem_hits.mpr ⟨hk,by have := (mem_Icc.mp r).2;omega,v⟩,lo,hi⟩
  let center (n : S) := Classical.choose (near n)
  have H (n : S) : center n∈hits B N ∧ time (center n)≤(n:ℕ)-1+B ∧ (n:ℕ)-1≤time (center n)+1 :=
    Classical.choose_spec (near n)
  let code (n : S) : (hits B N) × Fin (B+2) :=
    (⟨center n,(H n).1⟩,⟨(n:ℕ)-1+B-time (center n),by have :=H n;omega⟩)
  have inj : Function.Injective code := by
    intro n m e
    have c : center n=center m := congrArg (fun v => (v.1:ℕ)) e
    have z : (n:ℕ)-1+B-time (center n)=(m:ℕ)-1+B-time (center m) := congrArg (fun v => v.2.val) e
    have x := (H n).2.1
    have y := (H m).2.1
    have a := (mem_filter.mp n.property).2
    have b := (mem_filter.mp m.property).2
    rw [c] at z x
    apply Subtype.ext;omega
  have hs := Fintype.card_le_of_injective code inj
  simp at hs
  have total : S.card+early.card=T.card := card_filter_add_card_filter_not ..
  change T.card≤_;omega

/-- For every fixed B, the indices where the actual A350742 sequence is at
most B have natural density zero, quantitatively in every long prefix. -/
theorem official_density_zero (B q : ℕ) :
    ∃ N₀ : ℕ, ∀ N≥N₀, q*(smallTerms B N).card ≤ N := by
  obtain ⟨K,hK⟩ := valley_density_zero B (2*q*(B+2))
  refine ⟨max K (4*q), fun n hn => ?_⟩
  have val := hK n (by omega)
  have early : 4*q≤n := (le_max_right ..).trans hn
  have count := Nat.mul_le_mul_left (2*q) (physical_count B n)
  nlinarith only [val,early,count]
#print axioms official_density_zero
end SquareSisyphus
