import Mathlib

/-!
# The two transposed Catalan recursions in MO 453695

An explicit sum over positive compositions. In the second case we also
count column records with a binary interleaving at every interface.
-/
noncomputable section
namespace AnimalRows
open Finset

def Rule (d : ℕ) (L : ℕ → ℕ → ℕ) : Prop :=
  (∀ j, L j j = 1) ∧
  ∀ n j, L (n+j+1) j = ∑ p ∈ range (n+1), (j+p+d).choose (p+1) * L n p

def chain (d r : ℕ) : List ℕ → ℕ
  | [] => 1
  | s :: l => (r+s-2+d).choose s * chain d s l

def weight (d : ℕ) : List ℕ → ℕ
  | [] => 1
  | r :: l => chain d r l

def addFirst (n : ℕ) (t : Σ j : Fin (n+1), Composition (n-j.val)) : Composition (n+1) where
  blocks := (t.1.val+1) :: t.2.blocks
  blocks_pos := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hm
    · exact Nat.succ_pos _
    · exact t.2.blocks_pos hm
  blocks_sum := by rw [List.sum_cons,t.2.blocks_sum]; omega

lemma addFirst_bij (n : ℕ) : Function.Bijective (addFirst n) := by
  constructor
  · rintro ⟨j,a⟩ ⟨k,b⟩ he
    have hh := congrArg Composition.blocks he
    change (j.val+1) :: a.blocks = (k.val+1) :: b.blocks at hh
    obtain ⟨h1,h2⟩ := List.cons.inj hh
    have ejk : j = k := Fin.ext (Nat.succ.inj h1)
    subst k
    rw [Composition.ext h2]
  · rintro ⟨l,hpos,hs⟩
    cases l with
    | nil => simp at hs
    | cons r l =>
      have hr : 0 < r := hpos (by simp)
      rw [List.sum_cons] at hs
      let j : Fin (n+1) := ⟨r-1,by omega⟩
      let a : Composition (n-j.val) :=
        ⟨l, fun {_} hi => hpos (List.mem_cons_of_mem _ hi), by dsimp [j];omega⟩
      refine ⟨⟨j,a⟩,Composition.ext ?_⟩
      change (r-1+1) :: l = r :: l
      rw [Nat.sub_add_cancel hr]

lemma split (n : ℕ) (f : List ℕ → ℕ) :
    (∑ c : Composition (n+1), f c.blocks) =
    ∑ j : Fin (n+1), ∑ c : Composition (n-j.val), f ((j.val+1)::c.blocks) := by
  rw [← Equiv.sum_comp (Equiv.ofBijective (addFirst n) (addFirst_bij n)), Fintype.sum_sigma]
  rfl

variable {L : ℕ → ℕ → ℕ} {d : ℕ}

theorem entries (h : Rule d L) (m j : ℕ) :
    L (m+j) j = ∑ c : Composition m, chain d (j+1) c.blocks := by
  induction m using Nat.strong_induction_on generalizing j with
  | h m ih =>
    cases m with
    | zero =>
      let o : Composition 0 := ⟨[], by simp,rfl⟩
      have u : (univ : Finset (Composition 0)) = {o} := by
        ext c
        rw [mem_singleton]
        have he : c = o := Composition.ext (c.blocks_eq_nil.mpr rfl)
        simp [he]
      rw [u,sum_singleton,zero_add,h.1];rfl
    | succ n =>
      rw [Nat.succ_add,h.2,split,sum_range]
      refine sum_congr rfl fun p _ => ?_
      have he := ih (n-p.val) (by omega) p.val
      rw [Nat.sub_add_cancel (by omega : p.val ≤ n)] at he
      rw [he,mul_sum]
      refine sum_congr rfl fun c _ => ?_
      rw [chain,show (j+1)+(p.val+1)-2+d = j+p.val+d by omega]

theorem closed_sum (h : Rule d L) (n : ℕ) :
    (∑ j ∈ range (n+1), L n j) =
      ∑ c : Composition (n+1), weight d c.blocks := by
  rw [split,sum_range]
  refine sum_congr rfl fun j _ => ?_
  have e := entries h (n-j.val) j.val
  rw [Nat.sub_add_cancel (by omega : j.val ≤ n)] at e
  exact e

/-- A shuffle records which slots are occupied by the second column. -/
abbrev Shuffle (r s : ℕ) := {A : Finset (Fin (r+s)) // A.card = s}
def Links (r : ℕ) : List ℕ → Type
  | [] => Unit
  | s :: tail => Shuffle r s × Links s tail

def Record : List ℕ → Type
  | [] => Unit
  | r :: tail => Links r tail

instance linksFinite (r : ℕ) (l : List ℕ) : Finite (Links r l) := by
  induction l generalizing r with
  | nil => rw [Links]; infer_instance
  | cons s l ih =>
    have := ih s
    rw [Links]
    infer_instance

instance recordFinite (l : List ℕ) : Finite (Record l) := by
  cases l <;> rw [Record] <;> infer_instance

abbrev HeapRecord (N : ℕ) := Σ c : Composition N, Record c.blocks

lemma links_count (r : ℕ) (l : List ℕ) (hr : 0 < r)
    (hl : ∀ i ∈ l, 0 < i) : Nat.card (Links r l) = chain 2 r l := by
  induction l generalizing r with
  | nil => simp [Links,chain]
  | cons s l ih =>
    have hs := hl s (by simp)
    rw [Links,chain,Nat.card_prod,ih s hs (fun i hi => hl i (by simp [hi]))]
    rw [Nat.card_eq_fintype_card,Fintype.card_finset_len,Fintype.card_fin]
    rw [Nat.sub_add_cancel (by omega : 2 ≤ r+s)]

theorem heap_count (N : ℕ) :
    Nat.card (HeapRecord N) = ∑ c : Composition N, weight 2 c.blocks := by
  rw [Nat.card_sigma]
  refine sum_congr rfl fun c _ => ?_
  have hp : ∀ i ∈ c.blocks, 0 < i := fun _ hi => c.blocks_pos hi
  generalize c.blocks = l at hp ⊢
  cases l with
  | nil => simp [Record,weight]
  | cons r l =>
    rw [Record,weight]
    exact links_count _ _ (hp r (by simp)) (fun i hi => hp i (by simp [hi]))

theorem second_triangle (h : Rule 2 L) (n : ℕ) :
    (∑ j ∈ range (n+1), L n j) = Nat.card (HeapRecord (n+1)) :=
  (closed_sum h n).trans (heap_count (n+1)).symm

end AnimalRows
