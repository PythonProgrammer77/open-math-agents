import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace OrderTwelveTriangle
open Finset
open scoped BigOperators

private theorem sumMissing (a : ZMod 11) (f : Fin 10 → ZMod 11)
    (inj : Function.Injective f) (miss : ∀ i, f i ≠ a) :
    (∑ i, f i) + a = 0 := by
  classical
  let U := Finset.univ.image f
  have subset : U ⊆ Finset.univ.erase a := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_erase.mpr ⟨miss i, Finset.mem_univ _⟩
  have card : U.card = 10 := by
    simpa [U] using Finset.card_image_of_injective Finset.univ inj
  have eq : U = Finset.univ.erase a := Finset.eq_of_subset_of_card_le subset (by simp [card])
  have sum : (∑ x ∈ U, x) = ∑ i, f i := by
    exact Finset.sum_image (fun _ _ _ _ h => inj h)
  rw [← sum,eq,Finset.sum_erase_add _ _ (Finset.mem_univ a)]
  decide

theorem cyclicNearTransversal (a b c : ZMod 11) (x y : Fin 10 → ZMod 11)
    (ix : Function.Injective x) (iy : Function.Injective y)
    (iz : Function.Injective (fun i => x i + y i))
    (mx : ∀ i, x i ≠ a) (my : ∀ i, y i ≠ b) (mz : ∀ i, x i + y i ≠ c) :
    c = a + b := by
  have hx := sumMissing a x ix mx
  have hy := sumMissing b y iy my
  have hz := sumMissing c (fun i => x i + y i) iz mz
  rw [Finset.sum_add_distrib] at hz
  linear_combination hz - hx - hy

#print axioms cyclicNearTransversal
end OrderTwelveTriangle
