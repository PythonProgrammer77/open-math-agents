import AffineCompletion

namespace OrderTwelveGrid
open Configuration

variable {P L : Type} [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]

private abbrev AtInfinity (P : Type) {L : Type} [Membership P L] (l : L) := {p : P // p ∈ l}
private abbrev AffinePoint (P : Type) {L : Type} [Membership P L] (l : L) := {p : P // p ∉ l}
private abbrev FinitePencil (l : L) (d : AtInfinity P l) :=
  {m : {m : L // d.val ∈ m} // m ≠ ⟨l,d.prop⟩}

omit [Fintype P] [Fintype L] [ProjectivePlane P L] in
private theorem distinctAffine (l : L) (d : AtInfinity P l) (x : AffinePoint P l) :
    d.val ≠ x.val := fun he => x.prop (he ▸ d.prop)

omit [Fintype P] [Fintype L] in
private noncomputable def affineLine (l : L) (d : AtInfinity P l) (x : AffinePoint P l) :
    FinitePencil l d := by
  let h := distinctAffine l d x
  let m := HasLines.mkLine (L := L) h
  have hit := HasLines.mkLine_ax (L := L) h
  refine ⟨⟨m,hit.1⟩,?_⟩
  intro hml
  have eq : m = l := congrArg Subtype.val hml
  have inc : x.val ∈ m := hit.2
  exact x.prop (Eq.mp (congrArg (fun n : L => x.val ∈ n) eq) inc)

omit [Fintype P] [Fintype L] in
private theorem affineLine_iff (l : L) (d : AtInfinity P l) (x : AffinePoint P l) (s : FinitePencil l d) :
    affineLine l d x = s ↔ x.val ∈ s.val.val := by
  have hx := HasLines.mkLine_ax (L := L) (distinctAffine l d x)
  constructor
  · rintro rfl
    exact hx.2
  · intro hs
    apply Subtype.ext
    apply Subtype.ext
    exact (HasLines.existsUnique_line P L d.val x.val (distinctAffine l d x)).unique hx ⟨s.val.prop,hs⟩

omit [Fintype P] [Fintype L] in
private theorem pencilOrth (l : L) (d e : AtInfinity P l) (ne : d ≠ e)
    (s : FinitePencil l d) (t : FinitePencil l e) :
    ∃! x : AffinePoint P l, affineLine l d x = s ∧ affineLine l e x = t := by
  have dne : d.val ≠ e.val := fun h => ne (Subtype.ext h)
  have sl : s.val.val ≠ l := fun h => s.prop (Subtype.ext h)
  have tl : t.val.val ≠ l := fun h => t.prop (Subtype.ext h)
  have st : s.val.val ≠ t.val.val := by
    intro eq
    exact sl ((Nondegenerate.eq_or_eq s.val.prop (eq ▸ t.val.prop) d.prop e.prop).resolve_left dne)
  obtain ⟨p,⟨ps,pt⟩,only⟩ := HasPoints.existsUnique_point P L s.val.val t.val.val st
  have off : p ∉ l := by
    intro pl
    have pd := (Nondegenerate.eq_or_eq ps s.val.prop pl d.prop).resolve_right sl
    have pe := (Nondegenerate.eq_or_eq pt t.val.prop pl e.prop).resolve_right tl
    exact dne (pd.symm.trans pe)
  refine ⟨⟨p,off⟩,⟨(affineLine_iff ..).2 ps,(affineLine_iff ..).2 pt⟩,?_⟩
  rintro x ⟨xs,xt⟩
  exact Subtype.ext (only x.val ⟨(affineLine_iff ..).1 xs,(affineLine_iff ..).1 xt⟩)

private noncomputable def directionsEquiv (h : ProjectivePlane.order P L = 12) (l : L) :
    AtInfinity P l ≃ Direction := by
  classical
  apply Fintype.equivFinOfCardEq
  rw [← Nat.card_eq_fintype_card]
  change pointCount P l = 13
  rw [ProjectivePlane.pointCount_eq P l,h]

private noncomputable def pencilEquiv (h : ProjectivePlane.order P L = 12) (l : L) (d : AtInfinity P l) :
    FinitePencil l d ≃ Symbol := by
  classical
  have cnt : Fintype.card {m : L // d.val ∈ m} = 13 := by
    rw [← Nat.card_eq_fintype_card]
    change lineCount L d.val = 13
    rw [ProjectivePlane.lineCount_eq L d.val,h]
  apply Fintype.equivFinOfCardEq
  change Fintype.card {m : {m : L // d.val ∈ m} // ¬m = ⟨l,d.prop⟩} = 12
  rw [Fintype.card_subtype_compl,cnt]
  simp

private theorem readOrth (h : ProjectivePlane.order P L = 12) (l : L) :
    ∃ read : Direction → AffinePoint P l → Symbol,
      ∀ d e, d ≠ e → ∀ s t, ∃! x, read d x = s ∧ read e x = t := by
  let f := directionsEquiv h l
  let e := fun d => pencilEquiv h l (f.symm d)
  refine ⟨fun d x => e d (affineLine l (f.symm d) x),?_⟩
  intro a b hab s t
  have ne : f.symm a ≠ f.symm b := fun he => hab (f.symm.injective he)
  have eq (d x v) : e d (affineLine l (f.symm d) x) = v ↔ affineLine l (f.symm d) x = (e d).symm v :=
    (e d).eq_symm_apply.symm
  simp only [eq]
  exact pencilOrth l _ _ ne ((e a).symm s) ((e b).symm t)

theorem orthogonalArrayOfPlane (h : ProjectivePlane.order P L = 12) :
    ∃ f : Reading, Orthogonal f := by
  classical
  obtain ⟨_,_,_,l,_,_,_⟩ := @ProjectivePlane.exists_config P L _ _
  obtain ⟨r,ort⟩ := readOrth h l
  let g (x : AffinePoint P l) : Cell := (r 0 x,r 1 x)
  have ne : (0 : Direction) ≠ 1 := by decide
  have bij : Function.Bijective g := by
    constructor
    · intro x y he
      exact (ort 0 1 ne (r 0 y) (r 1 y)).unique ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩ ⟨rfl,rfl⟩
    · rintro ⟨a,b⟩
      obtain ⟨x,⟨ha,hb⟩,_⟩ := ort 0 1 ne a b
      exact ⟨x,Prod.ext ha hb⟩
  let chart := Equiv.ofBijective g bij
  refine ⟨fun d x => r d (chart.symm x),?_⟩
  intro a b diff s t
  obtain ⟨x,hx,unique⟩ := ort a b diff s t
  refine ⟨chart x,by simpa using hx,?_⟩
  intro y hy
  exact chart.symm.injective (by simpa using unique (chart.symm y) hy)

theorem exactTargetIffArray :
    (∃ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L)
      (plane : ProjectivePlane P L), plane.order = 12) ↔ ∃ f : Reading, Orthogonal f := by
  constructor
  · rintro ⟨P,L,m,fp,fl,plane,h⟩
    exact @orthogonalArrayOfPlane P L m fp fl plane h
  · rintro ⟨f,h⟩
    exact exactPlaneOfOrthogonalArray f h

#print axioms exactTargetIffArray
end OrderTwelveGrid
