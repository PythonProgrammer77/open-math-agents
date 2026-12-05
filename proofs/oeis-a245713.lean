import OMAStatements.S_oeis_a245713
import Mathlib

/-! Enumerate the representations in increasing order of their powers, using the base
to resolve ties. The proposed statement and its indexing conventions are due to
@gabriellignelli (upstream PR 187828). -/

namespace A245713Proof

open OMA.S_oeis_a245713

private def value (r : PowerPair) : ℕ := r.val.1 ^ r.val.2

private def key (r : PowerPair) : ℕ := value r ^ 2 + r.val.1

private theorem key_lt {r s : PowerPair} (h : value r < value s) : key r < key s := by
  have hp := r.property.2
  have hb : r.val.1 ≤ value r := Nat.le_self_pow (by omega) _
  have hs : (value r + 1)^2 ≤ (value s)^2 := Nat.pow_le_pow_left (by omega) 2
  unfold key
  nlinarith

private theorem value_le {r s : PowerPair} (h : key r ≤ key s) : value r ≤ value s := by
  by_contra! e
  exact (not_lt_of_ge h) (key_lt e)

private theorem key_injective : Function.Injective key := by
  intro r s h
  have hv := le_antisymm (value_le h.le) (value_le h.ge)
  have hb : r.val.1 = s.val.1 := by simpa only [key,hv,Nat.add_right_inj] using h
  have he : r.val.2 = s.val.2 := by
    apply Nat.pow_right_injective r.property.1
    simpa only [value,← hb] using hv
  exact Subtype.ext (Prod.ext hb he)

private def tailOffset : LaterIndex ≃ ℕ where
  toFun n := n.val - 2
  invFun n := ⟨n+2,by omega⟩
  left_inv n := by apply Subtype.ext; have := n.property; change n.val-2+2=n.val; omega
  right_inv n := by change n+2-2=n; omega

theorem exists_sequence : ∃ a : PositiveIndex → ℕ, IsA245713Sequence a := by
  classical
  let _ : Infinite PowerPair := Infinite.of_injective
    (fun n : ℕ => (⟨(n+2,3),by omega,le_rfl⟩ : PowerPair))
    (by intro i j e; have := congrArg (fun p : PowerPair => p.val.1) e
        change i+2=j+2 at this; omega)
  let _ : Infinite (Set.range key) := (Set.infinite_range_of_injective key_injective).to_subtype
  let sorted := Nat.Subtype.orderIsoOfNat (Set.range key)
  let enc := Equiv.ofInjective key key_injective
  let w : LaterIndex ≃ PowerPair := (tailOffset.trans sorted.toEquiv).trans enc.symm
  have hk (n : LaterIndex) : key (w n) = (sorted (n.val-2)).val := by
    have e := congrArg Subtype.val (enc.apply_symm_apply (sorted (n.val-2)))
    exact e
  let a (n : PositiveIndex) := if h : 2 ≤ n.val then value (w ⟨n.val,h⟩) else 1
  refine ⟨a, ?_, w, ?_, ?_⟩
  · exact dif_neg (by decide : ¬ 2 ≤ (1 : ℕ))
  · intro n
    simp [a,n.property,value]
  · intro i j hij
    have ij : i.val ≤ j.val := hij
    by_cases hi : 2 ≤ i.val
    · have hj : 2 ≤ j.val := hi.trans ij
      simp only [a,dif_pos hi,dif_pos hj]
      apply value_le
      rw [hk,hk]
      exact sorted.monotone (Nat.sub_le_sub_right ij 2)
    · simp only [a,dif_neg hi]
      split
      · exact Nat.pow_pos (Nat.zero_lt_of_lt (w _).property.1)
      · rfl

end A245713Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a245713.main :=
  A245713Proof.exists_sequence
