import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H2_R1_H1_R1
import Mathlib.Combinatorics.SimpleGraph.Trails
import Mathlib.Tactic

/-! A finite edge set with exactly two odd vertices contains a path joining them.
Deleting that path leaves an even subset. -/
open SimpleGraph Finset
open scoped Classical
namespace PP77Forest
variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem reach (a b : V) (S : Finset (Sym2 V)) (hab : a ≠ b)
    (hS : S ⊆ G.edgeFinset)
    (odd : ∀ v : V, Odd (S.filter (fun e => v ∈ e)).card ↔ v = a ∨ v = b) :
    ∃ w : G.Walk a b, ∀ e ∈ w.edges, e ∈ S := by
  classical
  have ha := (odd a).mpr (Or.inl rfl)
  have pos : 0 < (S.filter (fun e => a ∈ e)).card := ha.pos
  obtain ⟨e, he⟩ := Finset.card_pos.mp pos
  obtain ⟨hm, hinc⟩ := Finset.mem_filter.mp he
  obtain ⟨c, rfl⟩ := Sym2.mem_iff_exists.mp hinc
  have edge : G.Adj a c := G.mem_edgeFinset.mp (hS hm)
  by_cases hcb : c = b
  · subst c
    exact ⟨.cons edge .nil, by simpa using hm⟩
  have next (v : V) :
      Odd ((S.erase s(a,c)).filter (fun e => v ∈ e)).card ↔ v = c ∨ v = b := by
    rw [Finset.filter_erase]
    have h := odd v
    by_cases hi : v ∈ s(a,c)
    · have hmem : s(a,c) ∈ S.filter (fun e => v ∈ e) := Finset.mem_filter.mpr ⟨hm, hi⟩
      have hlen := Finset.card_erase_add_one hmem
      rw [← hlen, Nat.odd_add_one] at h
      have hv := Sym2.mem_iff.mp hi
      have hac := edge.ne
      rcases hv with rfl | rfl <;> simp_all
      exact Nat.not_even_iff_odd.mp (fun hv => hac (h.mp hv).symm)
    · have out : s(a,c) ∉ S.filter (fun e => v ∈ e) := fun h => hi (Finset.mem_filter.mp h).2
      rw [Finset.erase_eq_of_notMem out, h]
      simp only [Sym2.mem_iff, not_or] at hi
      simp [hi.1,hi.2]
  obtain ⟨p, hp⟩ := reach c b (S.erase s(a,c)) hcb
    (fun _ he => hS (Finset.mem_of_mem_erase he)) next
  refine ⟨.cons edge p, ?_⟩
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · exact hm
  · exact Finset.mem_of_mem_erase (hp e he)
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem hm

private theorem incidences {G : SimpleGraph V} {a b : V} (p : G.Walk a b) (x : V) :
    2 * p.support.count x = (p.edges.countP (fun e => x ∈ e)) +
      (if x = a then 1 else 0) + (if x = b then 1 else 0) := by
  classical
  induction p with
  | @nil u => by_cases h : x = u <;> simp_all [eq_comm]
  | @cons a c b hac p ih =>
    have hn := hac.ne
    by_cases ha : x = a <;> by_cases hc : x = c <;>
      simp_all [Walk.support_cons, Walk.edges_cons, List.count_cons, List.countP_cons, Sym2.mem_iff, eq_comm (a := a) (b := x)] <;> omega


private noncomputable def inc (S : Finset (Sym2 V)) (x : V) := S.filter (fun e => x ∈ e)
private def EvenEdges (S : Finset (Sym2 V)) := ∀ x, Even (inc S x).card
private noncomputable def family (S : Finset (Sym2 V)) := S.powerset.filter EvenEdges
private def Bounded (S : Finset (Sym2 V)) := ∀ x, (inc S x).card ≤ 2

private theorem incMono {C S : Finset (Sym2 V)} (h : C ⊆ S) (v : V) : inc C v ⊆ inc S v :=
  Finset.filter_subset_filter _ h

private theorem splitDegree {C S : Finset (Sym2 V)} (h : C ⊆ S) (v : V) :
    (inc (S \ C) v).card = (inc S v).card - (inc C v).card := by
  classical
  have hx : inc (S \ C) v = inc S v \ inc C v := by ext e; simp [inc]; tauto
  rw [hx, Finset.card_sdiff_of_subset (incMono h v)]

private theorem evenDiff {C S : Finset (Sym2 V)} (h : C ⊆ S) (hC : EvenEdges C) (hS : EvenEdges S) :
    EvenEdges (S \ C) := by
  intro x
  rw [splitDegree h, Nat.even_sub' (Finset.card_le_card (incMono h x))]
  have h₁ := hC x
  have h₂ := hS x
  exact ⟨fun h => (Nat.not_odd_iff_even.mpr h₂ h).elim, fun h => (Nat.not_odd_iff_even.mpr h₁ h).elim⟩

private theorem evenInter {T C S : Finset (Sym2 V)} (hT : T ⊆ S) (hC : C ⊆ S)
    (et : EvenEdges T) (ec : EvenEdges C) (bound : Bounded S) : EvenEdges (T ∩ C) := by
  classical
  intro x
  by_cases hn : (inc C x).Nonempty
  · have pos := Finset.card_pos.mpr hn
    obtain ⟨k,hk⟩ := ec x
    have limit := bound x
    have heq : inc C x = inc S x := Finset.eq_of_subset_of_card_le (incMono hC x) (by omega)
    have he : inc (T ∩ C) x = inc T x := by
      ext e
      simp only [inc, Finset.mem_filter, Finset.mem_inter]
      constructor
      · tauto
      · rintro ⟨he,hx⟩
        have hc : e ∈ inc C x := heq ▸ Finset.mem_filter.mpr ⟨hT he, hx⟩
        exact ⟨⟨he, (Finset.mem_filter.mp hc).1⟩, hx⟩
    rw [he]
    exact et x
  · have hh : inc (T ∩ C) x = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun e he =>
        hn ⟨e,incMono Finset.inter_subset_right x he⟩)
    simp [hh]

private theorem pathEmpty {a b : V} (p : G.Walk a b) (hp : p.IsPath) (T : Finset (Sym2 V))
    (ht : T ⊆ p.edges.toFinset) (et : EvenEdges T) : T = ∅ := by
  classical
  induction p with
  | nil => simpa using ht
  | @cons a c b edge p ih =>
    have cnt := incidences (Walk.cons edge p) a
    have mul := List.nodup_iff_count_le_one.mp hp.support_nodup a
    have same := hp.isTrail.edges_nodup.card_eq_countP (P := fun e => a ∈ e)
    have le := Finset.card_le_card (incMono ht a)
    change (inc T a).card ≤ _ at le
    change (inc T a).card ≤ ((Walk.cons edge p).edges.toFinset.filter (fun e => a ∈ e)).card at le
    rw [same] at le
    have heven := et a
    obtain ⟨k,hk⟩ := heven
    have zero : (inc T a).card = 0 := by simp only [if_true, eq_self] at cnt; omega
    have missing : s(a,c) ∉ T := by
      intro h
      have hpos : (inc T a).Nonempty := ⟨_, Finset.mem_filter.mpr ⟨h, Sym2.mem_mk_left a c⟩⟩
      have := Finset.card_pos.mpr hpos
      omega
    apply ih hp.of_cons
    intro e he
    have hm := ht he
    simp only [Walk.edges_cons, List.toFinset_cons, Finset.mem_insert] at hm
    exact hm.resolve_left (fun h => missing (h ▸ he))

private theorem memFamily {T S : Finset (Sym2 V)} : T ∈ family S ↔ T ⊆ S ∧ EvenEdges T := by
  classical
  simp [family]
private theorem evenEmpty : EvenEdges (∅ : Finset (Sym2 V)) := by intro v; simp [inc]

private theorem cycleSubset {C : Finset (Sym2 V)} (ne : C.Nonempty) (hG : C ⊆ G.edgeFinset)
    (ec : EvenEdges C) : ∃ (a : V) (p : G.Walk a a), p.IsCycle ∧ p.edges.toFinset ⊆ C := by
  classical
  obtain ⟨e,he⟩ := ne
  induction e using Sym2.inductionOn with
  | _ a b =>
    have edge : G.Adj a b := G.mem_edgeFinset.mp (hG he)
    have odd (v : V) : Odd (((C.erase s(a,b)).filter (fun e => v ∈ e)).card) ↔ v = a ∨ v = b := by
      rw [Finset.filter_erase]
      have h0 := ec v
      change Even ((C.filter (fun e => v ∈ e)).card) at h0
      by_cases h : v ∈ s(a,b)
      · have hv : s(a,b) ∈ C.filter (fun e => v ∈ e) := Finset.mem_filter.mpr ⟨he,h⟩
        have eq := Finset.card_erase_add_one hv
        rw [← eq, Nat.even_add_one] at h0
        exact iff_of_true (Nat.not_even_iff_odd.mp h0) (Sym2.mem_iff.mp h)
      · have hex : s(a,b) ∉ C.filter (fun e => v ∈ e) := fun he => h (Finset.mem_filter.mp he).2
        rw [Finset.erase_eq_of_notMem hex]
        exact iff_of_false (Nat.not_odd_iff_even.mpr h0) (fun hv => h (Sym2.mem_iff.mpr hv))
    obtain ⟨w,hw⟩ := reach b a (C.erase s(a,b)) edge.ne.symm (fun _ h => hG (Finset.mem_of_mem_erase h))
      (fun v => (odd v).trans or_comm)
    let p := w.bypass
    have sub (e) (h : e ∈ p.edges) := hw e (w.edges_bypass_subset_edges h)
    have fresh : s(a,b) ∉ p.edges := fun h => Finset.notMem_erase _ _ (sub _ h)
    refine ⟨a,.cons edge p,(p.cons_isCycle_iff edge).mpr ⟨w.bypass_isPath, fresh⟩,?_⟩
    intro e h
    simp only [Walk.edges_cons, List.toFinset_cons, Finset.mem_insert] at h
    rcases h with rfl | h
    · exact he
    · exact Finset.mem_of_mem_erase (sub _ (List.mem_toFinset.mp h))

private theorem cycleEven {a : V} (p : G.Walk a a) (hp : p.IsCycle) : EvenEdges p.edges.toFinset := by
  classical
  intro v
  rw [inc, hp.isTrail.edges_nodup.card_eq_countP]
  exact (hp.isTrail.even_countP_edges_iff v).mpr (by simp)

private theorem chooseCycle {S : Finset (Sym2 V)} (ne : S.Nonempty) (hG : S ⊆ G.edgeFinset)
    (es : EvenEdges S) : ∃ C ⊆ S, C.Nonempty ∧ EvenEdges C ∧
    (∀ T ⊆ C, EvenEdges T → T.Nonempty → T = C) ∧
    ∃ (a : V) (p : G.Walk a a), p.IsCycle ∧ p.length = C.card := by
  classical
  let U := (family S).filter Finset.Nonempty
  have sU : S ∈ U := Finset.mem_filter.mpr ⟨memFamily.mpr ⟨Finset.Subset.refl _,es⟩,ne⟩
  obtain ⟨C, hC, minimal⟩ := U.exists_min_image Finset.card ⟨_,sU⟩
  obtain ⟨hCS, cn⟩ := Finset.mem_filter.mp hC
  obtain ⟨sub, ee⟩ := memFamily.mp hCS
  have atom (T) (h : T ⊆ C) (e : EvenEdges T) (hn : T.Nonempty) : T=C :=
    Finset.eq_of_subset_of_card_le h (minimal _ (Finset.mem_filter.mpr ⟨memFamily.mpr ⟨h.trans sub,e⟩,hn⟩))
  obtain ⟨a,p,hp,inC⟩ := cycleSubset cn (sub.trans hG) ee
  have cp : p.edges.toFinset.Nonempty := by
    have hlen := hp.three_le_length
    rw [← Finset.card_pos, List.toFinset_card_of_nodup hp.isTrail.edges_nodup, Walk.length_edges]
    omega
  have eq := atom _ inC (cycleEven p hp) cp
  refine ⟨C,sub,cn,ee,atom,a,p,hp,?_⟩
  rw [← eq, List.toFinset_card_of_nodup hp.isTrail.edges_nodup, Walk.length_edges]

private theorem evenUnion {C T : Finset (Sym2 V)} (hd : Disjoint C T) (hc : EvenEdges C) (ht : EvenEdges T) :
    EvenEdges (C ∪ T) := by
  classical
  intro v
  change Even (((C ∪ T).filter (fun e => v ∈ e)).card)
  rw [Finset.filter_union, Finset.card_union_of_disjoint (hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  exact (hc v).add (ht v)

private theorem twoChoices {S C : Finset (Sym2 V)} (hc : C ⊆ S) (ne : C.Nonempty)
    (ec : EvenEdges C) (bound : Bounded S)
    (atom : ∀ T ⊆ C, EvenEdges T → T.Nonempty → T = C) :
    (family S).card = 2 * (family (S \ C)).card := by
  classical
  let A := family (S \ C)
  have dis {T} (h : T ∈ A) : Disjoint C T :=
    (Finset.subset_sdiff.mp (memFamily.mp h).1).2.symm
  have split : family S = A ∪ A.image (fun T => C ∪ T) := by
    ext T
    rw [Finset.mem_union, Finset.mem_image]
    constructor
    · intro hT
      obtain ⟨hs,ev⟩ := memFamily.mp hT
      by_cases hn : (T ∩ C).Nonempty
      · have heq := atom _ Finset.inter_subset_right (evenInter hs hc ev ec bound) hn
        have hct : C ⊆ T := heq ▸ Finset.inter_subset_left
        exact Or.inr ⟨T \ C,memFamily.mpr ⟨Finset.sdiff_subset_sdiff_left C hs,evenDiff hct ec ev⟩,
          Finset.union_sdiff_of_subset hct⟩
      · have hdis : Disjoint T C := Finset.disjoint_left.mpr (fun e hT hC => hn ⟨e,Finset.mem_inter.mpr ⟨hT,hC⟩⟩)
        exact Or.inl (memFamily.mpr ⟨Finset.subset_sdiff.mpr ⟨hs,hdis⟩,ev⟩)
    · rintro (h | ⟨W, hw, rfl⟩)
      · obtain ⟨hs,he⟩ := memFamily.mp h
        exact memFamily.mpr ⟨hs.trans Finset.sdiff_subset,he⟩
      · obtain ⟨hs,he⟩ := memFamily.mp hw
        exact memFamily.mpr ⟨Finset.union_subset hc (hs.trans Finset.sdiff_subset),evenUnion (dis hw) ec he⟩
  have hdis : Disjoint A (A.image (fun T => C ∪ T)) := by
    apply Finset.disjoint_left.mpr
    intro T hT himg
    obtain ⟨W,_,rfl⟩ := Finset.mem_image.mp himg
    obtain ⟨e,he⟩ := ne
    exact Finset.disjoint_left.mp (dis hT) he (Finset.mem_union_left _ he)
  have inj : Set.InjOn (fun T => C ∪ T) (↑A : Set (Finset (Sym2 V))) := by
    intro X hx Y hy h
    have eq := congrArg (fun T => T \ C) h
    simpa only [Finset.union_sdiff_cancel_left (dis hx), Finset.union_sdiff_cancel_left (dis hy)] using eq
  rw [split, Finset.card_union_of_disjoint hdis, Finset.card_image_of_injOn inj]
  change A.card + A.card = 2 * A.card
  omega

private theorem decompose (S : Finset (Sym2 V)) (hg : S ⊆ G.edgeFinset) (bounded : Bounded S) (es : EvenEdges S) :
    ∃ cs : List ℕ, (∀ d ∈ cs, ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = d) ∧
      (family S).card = 2 ^ cs.length ∧ S.card = cs.sum := by
  classical
  by_cases hn : S.Nonempty
  · obtain ⟨C,hc,cn,ec,atom,a,p,hp,hl⟩ := chooseCycle hn hg es
    have rest (x) := (Finset.card_le_card (incMono (Finset.sdiff_subset (s:=S) (t:=C)) x)).trans (bounded x)
    obtain ⟨cs,mem,num,sm⟩ := decompose (S \ C) (Finset.sdiff_subset.trans hg) rest (evenDiff hc ec es)
    refine ⟨C.card :: cs, ?_, ?_, ?_⟩
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact ⟨_,p,hp,hl⟩
      · exact mem d hd
    · rw [twoChoices hc cn ec bounded atom, num, List.length_cons, pow_succ, Nat.mul_comm]
    · have := Finset.card_sdiff_add_card_eq_card hc
      simp only [List.sum_cons]
      omega
  · have hz := Finset.not_nonempty_iff_eq_empty.mp hn
    subst S
    refine ⟨[],by simp,?_,by simp⟩
    have eq : family (∅ : Finset (Sym2 V)) = {∅} := by
      ext T
      rw [memFamily]
      simp only [Finset.subset_empty, Finset.mem_singleton]
      exact ⟨And.left, fun h => ⟨h, h ▸ evenEmpty⟩⟩
    simp [eq]
termination_by S.card
decreasing_by
  have h := Finset.card_sdiff_add_card_eq_card hc
  have := Finset.card_pos.mpr cn
  omega


private theorem pathRemove {x y : V} (hne : x ≠ y) (S : Finset (Sym2 V)) (hG : S ⊆ G.edgeFinset)
    (hodd : ∀ v : V, Odd (inc S v).card ↔ v = x ∨ v = y) (bound : Bounded S) :
    ∃ (p : G.Walk x y), p.IsPath ∧ p.edges.toFinset ⊆ S ∧
    EvenEdges (S \ p.edges.toFinset) ∧ family S = family (S \ p.edges.toFinset) := by
  classical
  obtain ⟨w,hw⟩ := reach x y S hne hG hodd
  let p := w.bypass
  have hp : p.IsPath := w.bypass_isPath
  have sub : p.edges.toFinset ⊆ S := fun e he =>
    hw e (w.edges_bypass_subset_edges (List.mem_toFinset.mp he))
  let R := S \ p.edges.toFinset
  have er : EvenEdges R := by
    intro v
    have h := hp.isTrail.even_countP_edges_iff v
    have q := hp.isTrail.edges_nodup.card_eq_countP (P := fun e => v ∈ e)
    rw [← q] at h
    rw [splitDegree sub, Nat.even_sub' (Finset.card_le_card (incMono sub _)), hodd,
      ← not_iff_not, Nat.not_odd_iff_even]
    change _ ↔ Even ((p.edges.toFinset.filter (fun e => v ∈ e)).card)
    rw [h]
    tauto
  refine ⟨p,hp,sub,er,?_⟩
  ext T
  rw [memFamily, memFamily]
  constructor
  · rintro ⟨hT,et⟩
    have int := evenInter hT (show R ⊆ S from Finset.sdiff_subset) et er bound
    have diff := evenDiff (show T ∩ R ⊆ T from Finset.inter_subset_left) int et
    rw [Finset.sdiff_inter_self_left] at diff
    have hs : T \ R ⊆ p.edges.toFinset := by
      intro e he
      have he' := Finset.mem_sdiff.mp he
      by_contra nope
      exact he'.2 (Finset.mem_sdiff.mpr ⟨hT he'.1,nope⟩)
    have eq := pathEmpty p hp _ hs diff
    exact ⟨Finset.sdiff_eq_empty_iff_subset.mp eq,et⟩
  · exact fun ⟨h,e⟩ => ⟨h.trans Finset.sdiff_subset,e⟩

end PP77Forest

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H2_R1_H1_R1.H2 := by
  classical
  intro V G _ _ x y hxy dx dy degrees b S sub parity
  have upper (v : V) : (PP77Forest.inc S v).card ≤ G.degree v := by
    rw [← G.card_incidenceFinset_eq_degree]
    apply Finset.card_le_card
    intro e he
    obtain ⟨hs, hv⟩ := Finset.mem_filter.mp he
    exact (G.mem_incidenceFinset v e).mpr ⟨G.mem_edgeFinset.mp (sub hs),hv⟩
  have bound : PP77Forest.Bounded S := by
    intro v
    by_cases hx : v=x
    · subst v
      exact (upper x).trans dx.le
    by_cases hy : v=y
    · subst v
      exact (upper y).trans dy.le
    have hu := upper v
    rw [degrees v hx hy] at hu
    have hev : Even (PP77Forest.inc S v).card := Nat.not_odd_iff_even.mp (fun h => by
      have := (parity v).mp h
      tauto)
    obtain ⟨k,hk⟩ := hev
    omega
  cases b with
  | false =>
    have even : PP77Forest.EvenEdges S := by
      intro v
      exact Nat.not_odd_iff_even.mp (fun h => Bool.noConfusion ((parity v).mp h).1)
    obtain ⟨cs,hcs,hn,hs⟩ := PP77Forest.decompose S sub bound even
    refine ⟨cs,hcs,?_,hs⟩
    convert hn using 2 <;> ext T <;> simp [PP77Forest.family, PP77Forest.EvenEdges,PP77Forest.inc]
  | true =>
    have od (v) : Odd (PP77Forest.inc S v).card ↔ v=x ∨ v=y := by simpa [PP77Forest.inc] using parity v
    obtain ⟨p,hp,hs,er,eq⟩ := PP77Forest.pathRemove hxy S sub od bound
    have boundR (v) := (Finset.card_le_card (PP77Forest.incMono (Finset.sdiff_subset (s:=S) (t:=p.edges.toFinset)) v)).trans (bound v)
    obtain ⟨cs,hcs,hn,hl⟩ := PP77Forest.decompose _ (Finset.sdiff_subset.trans sub) boundR er
    have hcount : (PP77Forest.family S).card = 2 ^ cs.length := eq ▸ hn
    refine ⟨cs,hcs,?_,p,hp,?_⟩
    · convert hcount using 2 <;> ext T <;> simp [PP77Forest.family,PP77Forest.EvenEdges,PP77Forest.inc]
    have hsum := Finset.card_sdiff_add_card_eq_card hs
    rw [List.toFinset_card_of_nodup hp.isTrail.edges_nodup,Walk.length_edges] at hsum
    omega

