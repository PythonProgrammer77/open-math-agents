import Mathlib

/-! MO 461340. Safe elimination of the processed region for paths, and a
coefficient theorem for transfers on binary rows of any width. -/
open Relation Finset Polynomial
namespace Grid
section Paths
variable {V : Type*} (E H : V → V → Prop) (S : V → Prop)

/-- Keep the old reachability relation at the interface, together with new edges. -/
def reduced (x y : V) : Prop := (S x ∧ S y ∧ ReflTransGen E x y) ∨ H x y

/-- No monotonicity of paths is assumed. They may reenter the old region arbitrarily often. -/
theorem compress (hh : ∀ u v, H u v → S u ∧ S v) {x y : V} (hx : S x) (hy : S y) :
    ReflTransGen (fun a b => E a b ∨ H a b) x y ↔ ReflTransGen (reduced E H S) x y := by
  constructor
  · intro h
    have decomp : ∀ z, ReflTransGen (fun a b => E a b ∨ H a b) x z →
        ∃ w, S w ∧ ReflTransGen (reduced E H S) x w ∧ ReflTransGen E w z := by
      intro z hz
      induction hz with
      | refl => exact ⟨x,hx,.refl,.refl⟩
      | @tail u v _ huv ih =>
        obtain ⟨w,hw,hl,hr⟩ := ih
        rcases huv with e|e
        · exact ⟨w,hw,hl,hr.tail e⟩
        · obtain ⟨hu,hv⟩ := hh _ _ e
          exact ⟨v,hv,(hl.tail (.inl ⟨hw,hu,hr⟩)).tail (.inr e),.refl⟩
    obtain ⟨w,hw,hl,hr⟩ := decomp y h
    exact hl.tail (.inl ⟨hw,hy,hr⟩)
  · intro h
    clear hy
    induction h with
    | refl => exact .refl
    | tail _ e ih =>
      rcases e with ⟨_,_,he⟩ | he
      · exact ih.trans (ReflTransGen.mono (fun _ _ r => Or.inl r) _ _ he)
      · exact ih.tail (.inr he)
end Paths

noncomputable section
variable {w : ℕ} {σ : Type*}
abbrev Row (w : ℕ) := Finset (Fin w)
variable (next : σ → Row w → σ) (accept : σ → Bool)

def transfer : ℕ → σ → ℕ[X]
  | 0, s => if accept s then 1 else 0
  | n+1, s => ∑ r : Row w, X^r.card * transfer n (next s r)

def accepted {h : ℕ} (s : σ) (b : Fin h → Row w) :=
  accept ((List.ofFn b).foldl next s)

def total {h : ℕ} (b : Fin h → Row w) := ∑ i, (b i).card

theorem expand (h : ℕ) (s : σ) :
    transfer next accept h s = ∑ b : Fin h → Row w,
      if accepted next accept s b then X^(total b) else 0 := by
  induction h generalizing s with
  | zero =>
    rw [Fintype.sum_subsingleton _ (fun _ => ∅)]
    simp [transfer,accepted,total]
  | succ h ih =>
    rw [transfer, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (h+1) => Row w)),
      Fintype.sum_prod_type]
    refine sum_congr rfl (fun r _ => ?_)
    rw [ih,Finset.mul_sum]
    refine sum_congr rfl (fun b _ => ?_)
    let B := (Fin.consEquiv (fun _ : Fin (h+1) => Row w)) (r,b)
    have ht : total B = r.card + total b := by
      simp [total,Fin.sum_univ_succ,B]
    have he : accepted next accept s B = accepted next accept (next s r) b := by
      simp [accepted,B,List.ofFn_succ]
    change _ = if accepted next accept s B then X^(total B) else 0
    rw [ht,he,pow_add]
    split <;> simp

theorem exact_count (h k : ℕ) (s : σ) :
    (transfer next accept h s).coeff k =
      (univ.filter (fun b : Fin h → Row w => accepted next accept s b ∧ total b = k)).card := by
  rw [expand, Polynomial.finsetSum_coeff, Finset.card_filter]
  refine sum_congr rfl (fun b _ => ?_)
  by_cases hb : accepted next accept s b
  · simp [hb,Polynomial.coeff_X_pow,eq_comm]
  · simp [hb]

end
end Grid
