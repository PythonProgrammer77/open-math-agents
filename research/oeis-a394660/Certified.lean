import Removal

namespace SmoothGap
inductive Tree where
  | leaf (m t e : ℕ)
  | branch (f : ℕ) (children : Fin f → Tree)

def check (bound M c s : ℕ) (tr : Tree) (g r : ℕ) : Bool :=
  match tr with
  | .leaf m t e => decide (1 < m ∧ m ≤ bound ∧ m ∣ M ∧
      (2^t ≡ 1 [MOD m]) ∧ (c ≡ 2^e*s [MOD m]) ∧ g%t=0 ∧ r%t=e)
  | .branch f child => decide (0 < f) && decide (∀ i : Fin f, check bound M c s
      (child i) (g*f) (g*i+r)=true)

theorem check_sound {bound M c s : ℕ} (tr : Tree) {g r : ℕ}
    (cert : check bound M c s tr g r=true) (x : ℕ) :
    ∃ m, 1 < m ∧ m ≤ bound ∧ m ∣ M ∧ c ≡ 2^(g*x+r)*s [MOD m] := by
  induction tr generalizing g r x with
  | leaf m t e =>
    simp only [check,decide_eq_true_eq] at cert
    obtain ⟨one,lim,d,per,eq,sg,sr⟩ := cert
    have rr : (g*x+r)%t=e := by rw [Nat.add_mod,Nat.mul_mod,sg]; simpa using sr
    have low := reducePow per (g*x+r)
    rw [rr] at low
    exact ⟨m,one,lim,d,eq.trans (low.symm.mul_right s)⟩
  | branch f child ih =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq] at cert
    let i : Fin f := ⟨x%f,Nat.mod_lt _ cert.1⟩
    have res := ih i (cert.2 i) (x/f)
    have decomp : (g*f)*(x/f)+(g*i.val+r) = g*x+r := by
      dsimp [i]
      calc _ = g*(x%f+f*(x/f))+r := by ring
           _ = _ := by rw [Nat.mod_add_div]
    rw [decomp] at res
    exact res

#print axioms check_sound
end SmoothGap
