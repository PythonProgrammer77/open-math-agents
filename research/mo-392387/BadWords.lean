import Mathlib

/-! Words of multisets modulo relabeling. Indexing begins at zero.
The size restriction on each multiplicity is n + 1 + i. -/
namespace MultisetWords
abbrev Vec (n : ℕ) := Fin n → ℕ
def Good {n : ℕ} (s l : ℕ) (x : ℕ → Vec n) :=
  (∀ i < l, ∀ a, x i a ≤ s + i) ∧ (∀ i j, i < j → j < l → ¬ x i ≤ x j)

variable {n s l r : ℕ}

def headUp (v : Vec (n+1)) : Vec (n+1) := fun a => if a = 0 then v a + 1 else v a
def pad (v : Vec n) : Vec (n+1) := Fin.cons 0 v

/-- Raise the first coordinate of one block, append a block with first coordinate zero. -/
theorem join {x : ℕ → Vec (n+1)} {y : ℕ → Vec n}
    (hx : Good s l x) (hy : Good (s+1+l) r y) :
    Good (s+1) (l+r) (fun i => if i < l then headUp (x i) else pad (y (i-l))) := by
  constructor
  · intro i hi a
    dsimp only
    split
    next h =>
      have b := hx.1 i h a
      unfold headUp
      split <;> omega
    next h =>
      cases a using Fin.cases with
      | zero => simp [pad]
      | succ a =>
        simp only [pad, Fin.cons_succ]
        have b := hy.1 (i-l) (by omega) a
        omega
  · intro i j ij hj le
    dsimp only at le
    by_cases b : j < l
    · rw [if_pos (show i < l by omega), if_pos b] at le
      apply hx.2 i j ij b
      intro a
      have h := le a
      by_cases e : a = 0 <;> simpa [headUp, e] using h
    rw [if_neg b] at le
    by_cases a : i < l
    · rw [if_pos a] at le
      have h := le 0
      simp [headUp, pad] at h
    rw [if_neg a] at le
    apply hy.2 (i-l) (j-l) (by omega) (by omega)
    intro c
    simpa [pad] using le c.succ

theorem relax {x : ℕ → Vec n} (hx : Good s l x) (hs : s ≤ r) : Good r l x :=
  ⟨fun i hi a => (hx.1 i hi a).trans (Nat.add_le_add_right hs i), hx.2⟩

theorem long (n m : ℕ) :
    ∃ l, ack (n+1) m ≤ l ∧ ∃ x : ℕ → Vec (n+1), Good (m+1) l x := by
  induction n generalizing m with
  | zero =>
    refine ⟨m+2, (ack_one m).le, fun i _ => m+1-i, ?_, ?_⟩
    · intro i hi a
      dsimp
      omega
    · intro i j ij hj le
      have h := le 0
      dsimp at h
      omega
  | succ n ih =>
    induction m with
    | zero =>
      obtain ⟨k, hk, y, hy⟩ := ih 1
      have hx : Good 0 1 (fun _ => (0 : Vec (n+1+1))) := by
        constructor
        · simp
        · intro i j hij hj
          omega
      exact ⟨1+k, by rw [ack_succ_zero]; omega, _, join hx hy⟩
    | succ m prev =>
      obtain ⟨k, hk, x, hx⟩ := prev
      obtain ⟨t, ht, y, hy⟩ := ih (ack (n+1+1) m)
      refine ⟨k+t, ?_, _, join hx (relax hy ?_)⟩
      · rw [ack_succ_succ]
        omega
      · omega

abbrev Stream (n s : ℕ) := (i : ℕ) → Fin n → Fin (s+i+1)

def clip (s : ℕ) (x : ℕ → Vec n) : Stream n s :=
  fun i a => ⟨min (x i a) (s+i), by omega⟩

/-- A finite subcover version of the controlled Dickson lemma. -/
theorem length_bound (n s : ℕ) : ∃ B, ∀ l (x : ℕ → Vec n), Good s l x → l ≤ B := by
  let U : ℕ × ℕ → Set (Stream n s) := fun p =>
    {x | p.1 < p.2 ∧ ∀ a, (x p.1 a).val ≤ (x p.2 a).val}
  have op : ∀ p, IsOpen (U p) := by
    intro p
    let V : Set ((Fin n → Fin (s+p.1+1)) × (Fin n → Fin (s+p.2+1))) :=
      {y | p.1 < p.2 ∧ ∀ a, (y.1 a).val ≤ (y.2 a).val}
    have h : Continuous (fun x : Stream n s => (x p.1, x p.2)) := by fun_prop
    exact h.isOpen_preimage V (isOpen_discrete V)
  have cover : Set.univ ⊆ ⋃ p, U p := by
    intro x _
    obtain ⟨i,j,hij,h⟩ := wellQuasiOrdered_le (fun i a => (x i a).val)
    exact Set.mem_iUnion.mpr ⟨(i,j), hij, h⟩
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover U op cover
  refine ⟨t.sup Prod.snd, fun l x hx => ?_⟩
  obtain ⟨⟨i,j⟩,hp⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ (clip s x)))
  obtain ⟨mem, hij, h⟩ := Set.mem_iUnion.mp hp
  change i < j at hij
  have bj : j ≤ t.sup Prod.snd := Finset.le_sup (f := Prod.snd) mem
  by_contra! small
  apply hx.2 i j hij (by omega)
  intro a
  have ha : min (x i a) (s+i) ≤ min (x j a) (s+j) := h a
  rw [min_eq_left (hx.1 i (by omega) a), min_eq_left (hx.1 j (by omega) a)] at ha
  exact ha


@[ext] structure Word (n : ℕ) where
  len : ℕ
  data : ℕ → Vec n
  ok : Good (n+1) len data
  tail : ∀ i, len ≤ i → data i = 0

instance wordsFinite (n : ℕ) : Finite (Word n) := by
  obtain ⟨B,hB⟩ := length_bound n (n+1)
  let code : Word n → Fin (B+1) × ((i : Fin B) → Fin n → Fin (n+1+i.val+1)) :=
    fun w => (⟨w.len,Nat.lt_succ_iff.mpr (hB _ _ w.ok)⟩, fun i => clip (n+1) w.data i.val)
  apply Finite.of_injective code
  intro u v h
  have len : u.len = v.len := congrArg (fun p => p.1.val) h
  apply Word.ext len
  funext i
  by_cases hi : i < u.len
  · have hB' : i < B := lt_of_lt_of_le hi (hB _ _ u.ok)
    funext a
    have h' := congrArg (fun p => (p.2 ⟨i,hB'⟩ a).val) h
    change min (u.data i a) (n+1+i) = min (v.data i a) (n+1+i) at h'
    rwa [min_eq_left (u.ok.1 i hi a), min_eq_left (v.ok.1 i (by omega) a)] at h'
  · rw [u.tail _ (by omega), v.tail _ (by omega)]

def relabel (n : ℕ) : Setoid (Word n) where
  r u v := u.len = v.len ∧ ∃ σ : Equiv.Perm (Fin n), ∀ i a, u.data i a = v.data i (σ a)
  iseqv := by
    constructor
    · intro u
      exact ⟨rfl,Equiv.refl _,fun _ _ => rfl⟩
    · rintro u v ⟨e,σ,h⟩
      exact ⟨e.symm,σ.symm, fun i a => by simpa using (h i (σ.symm a)).symm⟩
    · rintro u v w ⟨e,σ,h⟩ ⟨f,τ,g⟩
      exact ⟨e.trans f, σ.trans τ, fun i a => (h i a).trans (g i (σ a))⟩

abbrev Shapes (n : ℕ) := Quotient (relabel n)

def cut {x : ℕ → Vec n} (h : Good (n+1) l x) (k : ℕ) (hk : k ≤ l) : Word n where
  len := k
  data i := if i < k then x i else 0
  ok := by
    constructor
    · intro i hi a
      simpa only [if_pos hi] using h.1 i (by omega) a
    · intro i j ij hj
      simpa only [if_pos hj, if_pos (lt_trans ij hj)] using h.2 i j ij (by omega)
  tail i hi := if_neg (not_lt.mpr hi)

theorem count_lower (n : ℕ) : ack n n + 1 ≤ Nat.card (Shapes n) := by
  have ex : ∃ l, ack n n ≤ l ∧ ∃ x : ℕ → Vec n, Good (n+1) l x := by
    cases n with
    | zero =>
      refine ⟨1, by simp, fun _ => 0, ?_, ?_⟩
      · simp
      · intro i j ij hj
        omega
    | succ n => exact long n (n+1)
  obtain ⟨l,hl,x,hx⟩ := ex
  let f : Fin (ack n n + 1) → Shapes n :=
    fun k => Quotient.mk (relabel n) (cut hx k.val (by omega))
  have inj : Function.Injective f := by
    intro a b eq
    exact Fin.ext (Quotient.exact eq).1
  simpa using Nat.card_le_card_of_injective f inj

theorem result (n : ℕ) : Finite (Shapes n) ∧ ack n n < Nat.card (Shapes n) :=
  ⟨inferInstance, count_lower n⟩

theorem dominates {f : ℕ → ℕ} (hf : Nat.Primrec f) :
    ∃ N, ∀ n ≥ N, f n < Nat.card (Shapes n) := by
  obtain ⟨m,hm⟩ := exists_lt_ack_of_nat_primrec hf
  exact ⟨m, fun n hn => ((hm n).trans_le (ack_mono_left n hn)).trans (result n).2⟩


open CategoryTheory

structure Obj where
  size : ℕ
  word : Word size

def Arrow (u v : Obj) := {σ : Fin u.size ≃ Fin v.size //
    u.word.len = v.word.len ∧ ∀ i a, u.word.data i a = v.word.data i (σ a)}

instance wordGroupoid : Groupoid Obj where
  Hom := Arrow
  id u := ⟨Equiv.refl _, rfl, fun _ _ => rfl⟩
  comp f g := ⟨f.val.trans g.val, f.property.1.trans g.property.1,
    fun i a => (f.property.2 i a).trans (g.property.2 i (f.val a))⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  inv f := ⟨f.val.symm, f.property.1.symm, fun i a => by
    simpa using (f.property.2 i (f.val.symm a)).symm⟩
  inv_comp f := Subtype.ext (Equiv.ext fun a => f.val.apply_symm_apply a)
  comp_inv f := Subtype.ext (Equiv.ext fun a => f.val.symm_apply_apply a)

def carrier : Obj ⥤ FintypeCat where
  obj u := FintypeCat.of (Fin u.size)
  map f := FintypeCat.homMk f.val
  map_id _ := rfl
  map_comp _ _ := rfl

theorem faithful : carrier.Faithful := by
  constructor
  intro X Y f g h
  apply Subtype.ext
  apply Equiv.ext
  intro a
  exact congrArg (fun F : carrier.obj X ⟶ carrier.obj Y => F a) h

theorem size_correct (u : Obj) : Nat.card (carrier.obj u) = u.size := by
  change Nat.card (Fin u.size) = _
  simp

theorem iso_iff (x y : Word n) :
    Nonempty ((⟨n,x⟩ : Obj) ≅ (⟨n,y⟩ : Obj)) ↔
    Quotient.mk (relabel n) x = Quotient.mk (relabel n) y := by
  constructor
  · rintro ⟨f⟩
    exact Quotient.sound ⟨f.hom.property.1, f.hom.val, f.hom.property.2⟩
  intro eq
  obtain ⟨len, σ, h⟩ := Quotient.exact eq
  let f : (⟨n,x⟩ : Obj) ⟶ (⟨n,y⟩ : Obj) := ⟨σ,len,h⟩
  exact ⟨asIso f⟩

end MultisetWords
