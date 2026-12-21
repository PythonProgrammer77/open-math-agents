import Mathlib

/-! Exterior pencils supply the exact-cover condition tested on Steiner systems. -/
open Configuration Finset
open scoped Classical
namespace SignedTwelve.Arcs

variable {P L : Type} [Membership P L]

def exteriorClass (S : Set P) (x : P) : Set L :=
  {l | x∈l ∧ ∃ p ∈ S, p∈l}

theorem partitions_support [HasLines P L] (S : Set P) (x : P) (hx : x∉S) :
    ∀ p ∈ S, ∃! l : L, l ∈ exteriorClass S x ∧ p∈l := by
  intro p hp
  obtain ⟨l,hl,only⟩ := HasLines.existsUnique_line P L x p (fun eq => hx (eq ▸ hp))
  exact ⟨l, ⟨⟨hl.1,p,hp,hl.2⟩,hl.2⟩, fun j hj => only j ⟨hj.1.1,hj.2⟩⟩

theorem covers_disjoint_pair [HasPoints P L] (S : Set P) (l m : L) (ne : l≠m)
    (left : ∃ p ∈ S, p∈l) (right : ∃ p ∈ S, p∈m)
    (disjoint : ∀ p ∈ S, p∈l → p∉m) :
    ∃! x : {p // p∉S}, l ∈ exteriorClass S x.val ∧ m ∈ exteriorClass S x.val := by
  obtain ⟨x,h,only⟩ := HasPoints.existsUnique_point P L l m ne
  have out : x∉S := fun hx => disjoint x hx h.1 h.2
  refine ⟨⟨x,out⟩,⟨⟨h.1,left⟩,⟨h.2,right⟩⟩,?_⟩
  intro y hy
  exact Subtype.ext (only y.val ⟨hy.1.1,hy.2.1⟩)

noncomputable def marks (S : Finset P) (l : L) : ℕ := ∑ p ∈ S, if p∈l then 1 else 0

theorem nine_blocks [Fintype L] [HasLines P L] (S : Finset P) (size : S.card=27)
    (ar : ∀ l : L, marks S l=0 ∨ marks S l=3) (x : P) (out : x∉S) :
    (Finset.univ.filter (fun l : L => x∈l ∧ marks S l=3)).card = 9 := by
  classical
  have single (p : P) (hp : p ∈ S) : (∑ l : L, if x∈l ∧ p∈l then 1 else 0 : ℕ)=1 := by
    obtain ⟨l,hl,unique⟩ := HasLines.existsUnique_line P L x p (fun e => out (e ▸ hp))
    have iff (j : L) : (x∈j ∧ p∈j) ↔ j=l := ⟨unique j,fun e => e ▸ hl⟩
    simp [iff]
  have at_line (l : L) : (∑ p ∈ S, if x∈l ∧ p∈l then 1 else 0 : ℕ) =
      3*(if x∈l ∧ marks S l=3 then 1 else 0) := by
    by_cases h : x∈l
    · simp only [h,true_and]
      change marks S l = _
      rcases ar l with e|e <;> simp [e]
    · simp [h]
  have count : ∑ l : L, (∑ p ∈ S, if x∈l ∧ p∈l then 1 else 0 : ℕ) = 27 := by
    rw [Finset.sum_comm]
    simpa [size] using (Finset.sum_congr rfl single)
  simp_rw [at_line] at count
  rw [← Finset.mul_sum,Finset.sum_boole] at count
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3) (show 3 * _ = 3 * 9 from count)

#print axioms partitions_support
#print axioms covers_disjoint_pair
#print axioms nine_blocks
end SignedTwelve.Arcs
