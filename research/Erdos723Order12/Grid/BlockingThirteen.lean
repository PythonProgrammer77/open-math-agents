import Mathlib.Combinatorics.Configuration
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

namespace OrderTwelvePencil
open Configuration

variable {P L : Type} [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]

theorem blockingThirteen (order : ProjectivePlane.order P L = 12) (S : Finset P)
    (size : S.card = 13) (hits : ∀ l : L, ∃ p ∈ S, p ∈ l) :
    ∃ l : L, ∀ p : P, p ∈ l ↔ p ∈ S := by
  classical
  have count : Fintype.card S = 13 := by simpa using size
  obtain ⟨a,b,diff⟩ := Fintype.one_lt_card_iff.mp (show 1 < Fintype.card S by omega)
  have ab : a.val ≠ b.val := fun h => diff (Subtype.ext h)
  let m := HasLines.mkLine (L := L) ab
  have on := HasLines.mkLine_ax (L := L) ab
  have contained : ∀ p : P, p ∈ m → p ∈ S := by
    intro p pm
    by_contra missing
    have apart (x : S) : p ≠ x.val := fun e => missing (e ▸ x.prop)
    let join (x : S) : {l : L // p ∈ l} :=
      ⟨HasLines.mkLine (L := L) (apart x), (HasLines.mkLine_ax (L := L) (apart x)).1⟩
    have join_eq (x : S) (l : L) (pl : p ∈ l) (xl : x.val ∈ l) : join x = ⟨l,pl⟩ :=
      Subtype.ext ((HasLines.existsUnique_line P L p x.val (apart x)).unique
        (HasLines.mkLine_ax (L := L) (apart x)) ⟨pl,xl⟩)
    have surj : Function.Surjective join := by
      rintro ⟨l,pl⟩
      obtain ⟨x,xS,xl⟩ := hits l
      exact ⟨⟨x,xS⟩,join_eq ⟨x,xS⟩ l pl xl⟩
    have sz : Fintype.card S = Fintype.card {l : L // p ∈ l} := by
      rw [count,← Nat.card_eq_fintype_card]
      change 13 = lineCount L p
      rw [ProjectivePlane.lineCount_eq L p,order]
    have inj := ((Fintype.bijective_iff_surjective_and_card join).2 ⟨surj,sz⟩).1
    exact diff (inj ((join_eq a m pm on.1).trans (join_eq b m pm on.2).symm))
  let inc : {p : P // p ∈ m} → S := fun p => ⟨p.val,contained _ p.prop⟩
  have same : Fintype.card {p : P // p ∈ m} = Fintype.card S := by
    rw [count,← Nat.card_eq_fintype_card]
    change pointCount P m = 13
    rw [ProjectivePlane.pointCount_eq P m,order]
  have onto := ((Fintype.bijective_iff_injective_and_card inc).2
    ⟨fun _ _ h => Subtype.ext (congrArg (fun z : S => (z : P)) h),same⟩).2
  refine ⟨m,fun p => ⟨contained p,?_⟩⟩
  intro hp
  obtain ⟨q,hq⟩ := onto ⟨p,hp⟩
  have eq : q.val = p := congrArg (fun z : S => (z : P)) hq
  rw [← eq]
  exact q.prop

#print axioms blockingThirteen
end OrderTwelvePencil
