import Mathlib.Combinatorics.Configuration
import Mathlib.Tactic

/-! Projective completion of an order-twelve affine net with its named directions. -/
namespace OrderTwelveGrid
open Configuration

abbrev Cell := Fin 12 × Fin 12
abbrev Direction := Fin 13
abbrev Symbol := Fin 12
abbrev Point := Cell ⊕ Direction
abbrev Line := Option (Direction × Symbol)
abbrev Reading := Direction → Cell → Symbol

def incident (f : Reading) : Line → Point → Prop
  | none, .inl _ => False
  | none, .inr _ => True
  | some (d,s), .inl x => f d x = s
  | some (d,_), .inr e => e = d

def AffineJoin (f : Reading) : Prop :=
  ∀ x y, x ≠ y → ∃! d, f d x = f d y
def Orthogonal (f : Reading) : Prop :=
  ∀ d e, d ≠ e → ∀ s t, ∃! x, f d x = s ∧ f e x = t

theorem uniqueDirection (f : Reading) (orth : Orthogonal f) {x y : Cell} (ne : x ≠ y)
    {d e : Direction} (hd : f d x = f d y) (he : f e x = f e y) : d = e := by
  by_contra diff
  exact ne ((orth d e diff (f d y) (f e y)).unique ⟨hd,he⟩ ⟨rfl,rfl⟩)

noncomputable def fiberEquiv (f : Reading) (orth : Orthogonal f) (d : Direction) (s : Symbol) :
    {x : Cell // f d x = s} ≃ Symbol := by
  classical
  let e := Classical.choose (exists_ne d)
  have ne : e ≠ d := Classical.choose_spec (exists_ne d)
  apply Equiv.ofBijective (fun x => f e x.val)
  constructor
  · intro x y eq
    apply Subtype.ext
    exact (orth d e ne.symm s (f e y.val)).unique ⟨x.prop,eq⟩ ⟨y.prop,rfl⟩
  · intro t
    obtain ⟨x,⟨hd,he⟩,_⟩ := orth d e ne.symm s t
    exact ⟨⟨x,hd⟩,he⟩

theorem joinOfOrthogonal (f : Reading) (orth : Orthogonal f) : AffineJoin f := by
  classical
  intro x y ne
  let F (d : Direction) := Finset.univ.filter (fun z : Cell => f d z = f d x)
  let T (d : Direction) := (F d).erase x
  have mem (d : Direction) (z : Cell) : z ∈ T d ↔ z ≠ x ∧ f d z = f d x := by simp [T,F]
  have sizes (d : Direction) : (T d).card = 11 := by
    have n : (F d).card = 12 := by
      change (Finset.univ.filter _).card = _
      rw [← Fintype.card_subtype]
      exact (Fintype.card_congr (fiberEquiv f orth d (f d x))).trans (Fintype.card_fin _)
    rw [show T d = (F d).erase x from rfl, Finset.card_erase_of_mem (by simp [F]),n]
  have dis : (↑(Finset.univ : Finset Direction) : Set Direction).PairwiseDisjoint T := by
    intro d _ e _ diff
    rw [Function.onFun,Finset.disjoint_left]
    intro z hz he
    have a := (mem d z).1 hz
    exact diff (uniqueDirection f orth a.1 a.2 ((mem e z).1 he).2)
  have size : (Finset.univ.biUnion T).card = 143 := by
    rw [Finset.card_biUnion dis]
    simp [sizes,Direction]
  have sub : Finset.univ.biUnion T ⊆ Finset.univ.erase x := by
    intro z hz
    obtain ⟨d,_,hd⟩ := Finset.mem_biUnion.1 hz
    exact Finset.mem_erase.2 ⟨((mem d z).1 hd).1,Finset.mem_univ _⟩
  have total : (Finset.univ.erase x).card = 143 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x)]
    simp [Cell]
  have same := Finset.eq_of_subset_of_card_le sub (le_of_eq (total.trans size.symm))
  have hy : y ∈ Finset.univ.biUnion T := by rw [same]; exact Finset.mem_erase.2 ⟨ne.symm,Finset.mem_univ _⟩
  obtain ⟨d,_,hd⟩ := Finset.mem_biUnion.1 hy
  have hit := ((mem d y).1 hd).2.symm
  exact ⟨d,hit,fun e he => uniqueDirection f orth ne he hit⟩

theorem joinPoints (f : Reading) (join : AffineJoin f) (p q : Point) (h : p ≠ q) :
    ∃! l : Line, incident f l p ∧ incident f l q := by
  cases p with
  | inl x =>
    cases q with
    | inl y =>
      obtain ⟨d, hd, unique⟩ := join x y (fun e => h (congrArg Sum.inl e))
      refine ⟨some (d,f d x), ⟨rfl,hd.symm⟩, ?_⟩
      rintro (_ | ⟨e,s⟩) hit
      · exact hit.1.elim
      · obtain ⟨hx,hy⟩ := hit
        change f e x = s at hx
        change f e y = s at hy
        obtain rfl := unique e (hx.trans hy.symm)
        subst s
        rfl
    | inr d =>
      refine ⟨some (d,f d x), ⟨rfl,rfl⟩, ?_⟩
      rintro (_ | ⟨e,s⟩) hit
      · exact hit.1.elim
      · obtain ⟨hx,hd⟩ := hit
        change d = e at hd
        subst e
        change f d x = s at hx
        subst s
        rfl
  | inr d =>
    cases q with
    | inl x =>
      refine ⟨some (d,f d x), ⟨rfl,rfl⟩, ?_⟩
      rintro (_ | ⟨e,s⟩) hit
      · exact hit.2.elim
      · obtain ⟨hd,hx⟩ := hit
        change d = e at hd
        subst e
        change f d x = s at hx
        subst s
        rfl
    | inr e =>
      refine ⟨none, ⟨trivial,trivial⟩, ?_⟩
      rintro (_ | ⟨k,s⟩) hit
      · rfl
      · exact (h (congrArg Sum.inr (hit.1.trans hit.2.symm))).elim

theorem meetLines (f : Reading) (orth : Orthogonal f) (l m : Line) (ne : l ≠ m) :
    ∃ p, incident f l p ∧ incident f m p := by
  cases l with
  | none =>
    cases m with
    | none => exact (ne rfl).elim
    | some a => exact ⟨.inr a.1,trivial,rfl⟩
  | some a =>
    rcases a with ⟨d,s⟩
    cases m with
    | none => exact ⟨.inr d,rfl,trivial⟩
    | some b =>
      rcases b with ⟨e,t⟩
      by_cases same : d=e
      · exact ⟨.inr d,rfl,same⟩
      · obtain ⟨x,hx,_⟩ := orth d e same s t
        exact ⟨.inl x,hx⟩

@[instance_reducible] noncomputable def asPlane (f : Reading) (join : AffineJoin f) (orth : Orthogonal f) :
    letI : Membership Point Line := ⟨incident f⟩
    ProjectivePlane Point Line := by
  letI : Membership Point Line := ⟨incident f⟩
  classical
  refine {
    exists_point := ?_
    exists_line := ?_
    eq_or_eq := ?_
    mkPoint := fun {l m} h => (meetLines f orth l m h).choose
    mkPoint_ax := fun {l m} h => (meetLines f orth l m h).choose_spec
    mkLine := fun {p q} h => (joinPoints f join p q h).exists.choose
    mkLine_ax := fun {p q} h => (joinPoints f join p q h).exists.choose_spec
    exists_config := ?_ }
  · rintro (_ | ⟨d,s⟩)
    · exact ⟨.inl (0,0),fun h => h⟩
    · obtain ⟨e,ne⟩ := exists_ne d
      exact ⟨.inr e,ne⟩
  · rintro (x | d)
    · exact ⟨none,fun h => h⟩
    · obtain ⟨e,ne⟩ := exists_ne d
      exact ⟨some (e,0),ne.symm⟩
  · intro p q l m pl ql pm qm
    by_cases h : p=q
    · exact Or.inl h
    · exact Or.inr ((joinPoints f join p q h).unique ⟨pl,ql⟩ ⟨pm,qm⟩)
  · let x : Cell := (0,0)
    obtain ⟨s,hs⟩ := exists_ne (f 2 x)
    exact ⟨.inr 0, .inl x, .inr 1, some (2,s), some (1,f 1 x), some (2,f 2 x),
      (by decide : (0 : Direction) ≠ 1), (by decide : (0 : Direction) ≠ 2),
      hs.symm, rfl, rfl, (by decide : (1 : Direction) ≠ 2), rfl, (by decide : (1 : Direction) ≠ 2)⟩

def infinityPencil (f : Reading) (d : Direction) :
    {l : Line // incident f l (.inr d)} ≃ Option Symbol where
  toFun l := l.val.map Prod.snd
  invFun
    | none => ⟨none,trivial⟩
    | some s => ⟨some (d,s),rfl⟩
  left_inv := by
    rintro ⟨(_ | ⟨e,s⟩),h⟩
    · rfl
    · change d=e at h
      subst e
      rfl
  right_inv := by rintro (_ | s) <;> rfl

theorem exactPlaneOfNet (f : Reading) (join : AffineJoin f) (orth : Orthogonal f) :
    ∃ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L)
      (plane : ProjectivePlane P L), plane.order = 12 := by
  let _ : Membership Point Line := ⟨incident f⟩
  let _ : ProjectivePlane Point Line := asPlane f join orth
  refine ⟨Point, Line, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  have h := ProjectivePlane.lineCount_eq Line (.inr (0 : Direction) : Point)
  classical
  change Nat.card {l : Line // incident f l (.inr 0)} = _ at h
  rw [Nat.card_congr (infinityPencil f 0), Nat.card_eq_fintype_card] at h
  change 13 = ProjectivePlane.order Point Line + 1 at h
  omega

#print axioms exactPlaneOfNet

theorem exactPlaneOfOrthogonalArray (f : Reading) (orth : Orthogonal f) :
    ∃ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L)
      (plane : ProjectivePlane P L), plane.order = 12 :=
  exactPlaneOfNet f (joinOfOrthogonal f orth) orth

#print axioms exactPlaneOfOrthogonalArray
end OrderTwelveGrid
