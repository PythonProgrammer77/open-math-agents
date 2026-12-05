import OMAStatements.S_oeis_a245713
import Mathlib

/-!
# A245713, sorted enumeration of every base–exponent representation

Credit: @PythonProgrammer77. The code v²+e orders each pair b,e first by
its value v=b^e, and then by its exponent. At fixed v and e the positive
base is unique. The image is an infinite subset of the naturals, so its
increasing enumeration visits every representation exactly once.
-/

namespace OMA.A245713Proof
open OMA.S_oeis_a245713

private def value (p : PowerPair) : ℕ := p.1.1^p.1.2
private def key (p : PowerPair) : ℕ := (value p)^2+p.1.2

private theorem exp_small (p : PowerPair) : p.1.2 < value p :=
  Nat.lt_pow_self p.2.1

private theorem key_lt {p q : PowerPair} (h : value p < value q) : key p < key q := by
  have hs := Nat.pow_le_pow_left (show value p+1 ≤ value q by omega) 2
  unfold key
  nlinarith only [hs,exp_small p]

private theorem key_injective : Function.Injective key := by
  intro p q h
  have hv : value p = value q := by
    rcases lt_trichotomy (value p) (value q) with hl|he|hg
    · exact False.elim ((key_lt hl).ne h)
    · exact he
    · exact False.elim ((key_lt hg).ne h.symm)
  have he : p.1.2 = q.1.2 := by
    unfold key at h
    rw [hv] at h
    omega
  apply Subtype.ext
  apply Prod.ext
  · apply Nat.pow_left_injective (n := p.1.2) (by have h := p.2.2; omega)
    simpa only [value,he] using hv
  · exact he

private def shift : LaterIndex ≃ ℕ where
  toFun n := n.1-2
  invFun k := ⟨k+2, by omega⟩
  left_inv n := by apply Subtype.ext; dsimp; omega
  right_inv k := by dsimp; omega

theorem enumeration : type_of% @OMA.S_oeis_a245713.main := by
  classical
  let e : PowerPair ≃ Set.range key := Equiv.ofInjective key key_injective
  let f (n : ℕ) : PowerPair := ⟨(n+2,3),by simp⟩
  have hf : Function.Injective f := by
    intro i j h
    have he := congrArg (fun p : PowerPair => p.1.1) h
    simpa [f] using he
  letI : Infinite (Set.range key) := Infinite.of_injective (fun n => e (f n)) (e.injective.comp hf)
  let ord := Nat.Subtype.orderIsoOfNat (Set.range key)
  let d : ℕ ≃ PowerPair := ord.toEquiv.trans e.symm
  have index (n : ℕ) : key (d n) = (ord n).1 :=
    congrArg Subtype.val (e.apply_symm_apply (ord n))
  have hmono : Monotone (fun n => value (d n)) := by
    intro i j hij
    by_contra! h
    have hk := key_lt h
    rw [index,index] at hk
    exact (not_lt_of_ge (show (ord i).1 ≤ (ord j).1 from ord.monotone hij)) hk
  let seq (n : PositiveIndex) : ℕ := if n.1 = 1 then 1 else value (d (n.1-2))
  refine ⟨seq, by change (if (1:ℕ)=1 then 1 else _) = 1; rw [if_pos rfl], shift.trans d, ?_, ?_⟩
  · intro n
    have hn : n.1 ≠ 1 := by have := n.2; omega
    simp [seq, hn, shift, value]
  · intro i j hij
    change i.1 ≤ j.1 at hij
    by_cases hi : i.1=1
    · simp only [seq,hi,if_true]
      split
      · rfl
      · have h := exp_small (d (j.1-2))
        omega
    · have hj : j.1 ≠ 1 := by have := i.2; omega
      simp only [seq,hi,hj,if_false]
      exact hmono (Nat.sub_le_sub_right hij 2)

end OMA.A245713Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a245713.main :=
  OMA.A245713Proof.enumeration
