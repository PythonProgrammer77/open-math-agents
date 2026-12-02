import Mathlib
/-! Retractions at a separating point, as in Knaster–Kuratowski and Erdős (1944). -/
open Set Topology
open scoped Classical

namespace Dispersion910

private theorem side_connected {T : Type*} [TopologicalSpace T] [ConnectedSpace T]
    (p : T) (U V : Set T) (hU : IsOpen U) (hV : IsOpen V)
    (hdis : Disjoint U V) (hcover : U ∪ V = {p}ᶜ) : IsConnected (insert p U) := by
  classical
  let f : T → T := fun x => if x ∈ U then x else p
  have hfront {x : T} (hx : x ∈ frontier U) : x = p := by
    have hnU : x ∉ U := by
      have := hx.2
      rwa [hU.interior_eq] at this
    by_contra h
    have hm : x ∈ U ∪ V := hcover.symm ▸ (show x ∈ ({p}ᶜ : Set T) from h)
    have hv := hm.resolve_left hnU
    obtain ⟨y, hyV, hyU⟩ := mem_closure_iff.mp hx.1 V hV hv
    exact Set.disjoint_left.mp hdis hyU hyV
  have hf : Continuous f := Continuous.if (fun x hx => hfront hx) continuous_id continuous_const
  have hp : p ∉ U := by
    intro h
    have hm : p ∈ U ∪ V := Or.inl h
    simpa [hcover] using hm
  have hr : Set.range f = insert p U := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      by_cases hy : y ∈ U <;> simp [f,hy]
    · rintro (he | hx)
      · exact ⟨p,by simpa [f,hp] using he.symm⟩
      · exact ⟨x,by simp [f,hx]⟩
  rw [← hr]
  exact isConnected_range hf


private theorem open_split {T : Type*} [TopologicalSpace T] {S : Set T}
    (ho : IsOpen S) (hd : ¬ IsPreconnected S) :
    ∃ U V : Set T, IsOpen U ∧ IsOpen V ∧ U.Nonempty ∧ V.Nonempty ∧
      Disjoint U V ∧ U ∪ V = S := by
  classical
  unfold IsPreconnected at hd
  push Not at hd
  obtain ⟨u,v,hu,hv,hcover,h1,h2,hno⟩ := hd
  refine ⟨S ∩ u,S ∩ v,ho.inter hu,ho.inter hv,h1,h2,?_,?_⟩
  · exact Set.disjoint_left.mpr fun _ hA hB => (Set.not_nonempty_iff_eq_empty.mpr hno) ⟨_,hA.1,hA.2,hB.2⟩
  · ext a
    simp only [Set.mem_union,Set.mem_inter_iff]
    exact ⟨fun h => h.elim And.left And.left,fun h => (hcover h).elim (fun hu => Or.inl ⟨h,hu⟩)
      (fun hv => Or.inr ⟨h,hv⟩)⟩

private theorem other_noncut {T : Type*} [TopologicalSpace T] [T1Space T] [ConnectedSpace T]
    {p q : T} (h : IsTotallyDisconnected ({p}ᶜ : Set T)) (hne : q ≠ p) :
    IsPreconnected ({q}ᶜ : Set T) := by
  by_contra hd
  obtain ⟨U,V,hU,hV,hnU,hnV,hd,hcover⟩ := open_split isOpen_compl_singleton hd
  have rule (A B : Set T) (ha : IsOpen A) (hb : IsOpen B) (hn : A.Nonempty)
      (dd : Disjoint A B) (hc : A ∪ B = {q}ᶜ) (hp : p ∈ B) : False := by
    have conn := side_connected q A B ha hb dd hc
    have sub : insert q A ⊆ ({p}ᶜ : Set T) := by
      rintro z (hz | hz)
      · exact hz ▸ hne
      · intro he
        exact Set.disjoint_left.mp dd (show p ∈ A from (Set.mem_singleton_iff.mp he) ▸ hz) hp
    obtain ⟨a,ha'⟩ := hn
    have eq := h _ sub conn.isPreconnected (Set.mem_insert_of_mem q ha') (Set.mem_insert q A)
    have hm : a ∈ A ∪ B := Or.inl ha'
    rw [hc] at hm
    exact hm eq
  have pm : p ∈ U ∪ V := hcover.symm ▸ (show p ∈ ({q}ᶜ : Set T) from hne.symm)
  exact pm.elim (rule V U hV hU hnV hd.symm (by rwa [union_comm]) )
    (rule U V hU hV hnU hd hcover)


open Cardinal TopologicalSpace
open scoped Cardinal

private theorem many_intermediate {T : Type} [TopologicalSpace T] [T2Space T]
    [SeparableSpace T] [Nonempty T] (hT : #T ≤ 𝔠) {A D : Set T}
    (ha : IsConnected A) (ha2 : A.Nontrivial) (hd : D ⊆ closure A)
    (hdis : Disjoint A D) (hbig : 𝔠 ≤ #D) :
    ∃ Y : Set T, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ T) := by
  classical
  by_contra! h
  let family (S : Set D) : Set T := A ∪ Subtype.val '' S
  have left (S : Set D) : A ⊆ family S := Set.subset_union_left
  have hclosure (S : Set D) : family S ⊆ closure A := by
    intro x hx
    rcases hx with hx | ⟨d,_,rfl⟩
    · exact subset_closure hx
    · exact hd d.property
  have distinct : Function.Injective family := by
    intro S U he
    ext x
    have iff' (V : Set D) : x.val ∈ family V ↔ x ∈ V := by
      change x.val ∈ A ∪ Subtype.val '' V ↔ _
      simp [show x.val ∉ A from fun hx => Set.disjoint_left.mp hdis hx x.property]
    simpa only [← iff' S, ← iff' U, he]
  let e (S : Set D) : family S ≃ₜ T :=
    Classical.choice (h (family S) (ha.subset_closure (left S) (hclosure S)) (ha2.mono (left S)))
  let g (S : Set D) : C(T,T) := ⟨fun x => ((e S).symm x).val,continuous_subtype_val.comp (e S).symm.continuous⟩
  have hg (S : Set D) : Set.range (g S) = family S := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact ((e S).symm y).property
    · intro hx
      exact ⟨e S ⟨x,hx⟩, by simp [g]⟩
  let code (S : Set D) (i : ℕ) := g S (denseSeq T i)
  have inj : Function.Injective code := by
    intro S U he
    have eq : (g S : T → T) = (g U : T → T) :=
      (denseRange_denseSeq T).equalizer (g S).continuous (g U).continuous he
    exact distinct (by rw [← hg S, ← hg U,eq])
  have le := Cardinal.mk_le_of_injective inj
  have bound : #(ℕ → T) ≤ 𝔠 := by
    simpa [Cardinal.mk_arrow, Cardinal.continuum_power_aleph0] using
      Cardinal.power_le_power_right (c := ℵ₀) hT
  exact (not_lt_of_ge (le.trans bound)) (by
    rw [Cardinal.mk_set]
    exact hbig.trans_lt (Cardinal.cantor _))


/-- The topological boundary on the omitted side supplies the independent choices. -/
private theorem large_boundary {T : Type} [TopologicalSpace T] [T2Space T]
    [SeparableSpace T] [ConnectedSpace T] (p : T) (hT : #T ≤ 𝔠) (K : Set T)
    (hp : p ∉ K) (hsize : Kᶜ.Nontrivial)
    (hsides : ∀ y ∉ K, y ≠ p → ∃ U V : Set T, IsOpen U ∧ IsOpen V ∧
      Disjoint U V ∧ U ∪ V = {p}ᶜ ∧ y ∈ U ∧ Disjoint U K)
    (hbig : 𝔠 ≤ #(K ∩ closure Kᶜ : Set T)) :
    ∃ Y : Set T, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ T) := by
  have pre : IsPreconnected Kᶜ := by
    apply isPreconnected_of_forall p
    intro y hy
    by_cases he : y = p
    · subst y
      exact ⟨{p},Set.singleton_subset_iff.mpr hp,rfl,rfl,isPreconnected_singleton⟩
    · obtain ⟨U,V,hU,hV,hd,hcover,hyU,hUK⟩ := hsides y hy he
      exact ⟨insert p U,Set.insert_subset hp (fun _ hu => Set.disjoint_left.mp hUK hu),
        Set.mem_insert ..,Set.mem_insert_of_mem p hyU,(side_connected p U V hU hV hd hcover).2⟩
  exact many_intermediate hT ⟨⟨p,hp⟩,pre⟩ hsize Set.inter_subset_right
    (Set.disjoint_left.mpr fun _ hx hy => hx hy.1) hbig


/-- A compact subset missing the dispersion point cannot contain a relative open set. -/
private theorem compact_interior_empty {T : Type} [TopologicalSpace T] [T2Space T]
    [ConnectedSpace T] {p : T} (ht : IsTotallyDisconnected ({p}ᶜ : Set T))
    {K : Set T} (hK : IsCompact K) (hp : p ∉ K) : interior K = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  let z : K := ⟨x,interior_subset hx⟩
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : TotallyDisconnectedSpace K := totallyDisconnectedSpace_subtype_iff.mpr
    (fun s hs => ht s (hs.trans (fun y hy h => hp ((Set.mem_singleton_iff.mp h) ▸ hy))))
  let W : Set K := ((↑) : K → T) ⁻¹' interior K
  have hopen : IsOpen W := isOpen_interior.preimage continuous_subtype_val
  obtain ⟨V,hV,hz,hsub⟩ := compact_exists_isClopen_in_isOpen hopen (show z ∈ W from hx)
  obtain ⟨O,hO,he⟩ := isOpen_induced_iff.mp hV.isOpen
  have hi : (Subtype.val '' V : Set T) = O ∩ interior K := by
    ext a
    constructor
    · rintro ⟨b,hb,rfl⟩
      exact ⟨show b ∈ Subtype.val ⁻¹' O from he.symm ▸ hb,hsub hb⟩
    · rintro ⟨ha,hint⟩
      exact ⟨⟨a,interior_subset hint⟩,he ▸ ha,rfl⟩
  have hc : IsClopen (Subtype.val '' V : Set T) :=
    ⟨hV.isClosed.isCompact.image continuous_subtype_val |>.isClosed, hi ▸ hO.inter isOpen_interior⟩
  have hfull := hc.eq_univ ⟨z.val,z,hz,rfl⟩
  have hpin : p ∈ Subtype.val '' V := hfull.symm ▸ Set.mem_univ p
  obtain ⟨b,_,rfl⟩ := hpin
  exact hp b.property

#print axioms side_connected
#print axioms other_noncut
#print axioms many_intermediate
#print axioms large_boundary
#print axioms compact_interior_empty
end Dispersion910
