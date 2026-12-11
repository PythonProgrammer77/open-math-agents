import MatrixCount
import Mathlib

/-!
# Complete simple voting games with two voter types

The input objects are ordinary monotone winning-coalition families on `Fin n`.
The equivalence relation allows arbitrary permutations preserving winning coalitions.
`votingGameMatrixEquiv` classifies the resulting isomorphism classes. The final
count and recurrence use the matrix enumeration contributed by @AmfixXx in
https://github.com/lefttosolve2/open-math-agents/issues/200662.
The mathematical theorems are due to Carreras–Freixas and Freixas–Molinero–Roura.
This formalization of the classification and its application is by @PythonProgrammer77.
-/

/-! Classification of winning profiles by their shift-minimal rows, following
Carreras–Freixas and Theorem 2.6 of Freixas–Molinero–Roura. -/
namespace A163250
namespace Classification

abbrev Box (a b : ℕ) (r : Row) := r.1 ≤ a ∧ r.2 ≤ b
abbrev Dom (u v : Row) := u.1 ≤ v.1 ∧ u.1+u.2 ≤ v.1+v.2

structure Rule (n : ℕ) where
  a : ℕ
  b : ℕ
  total : a + b = n
  win : Row → Prop
  bounded : ∀ {p}, win p → Box a b p
  upper : ∀ {p q}, win p → Box a b q → Dom p q → win q
  pivotal : ∃ x y : ℕ, y < b ∧ win (x+1,y) ∧ ¬win (x,y+1)

structure Canonical (n : ℕ) where
  a : ℕ
  b : ℕ
  total : a + b = n
  rs : List Row
  ordered : rs.Pairwise before
  bounded : ∀ r ∈ rs, Box a b r
  interior : ∃ r ∈ rs, 0 < r.1 ∧ r.2 < b

theorem Rule.ext {n} {r s : Rule n} (a : r.a=s.a) (b : r.b=s.b) (w : r.win=s.win) : r=s := by
  cases r; cases s; congr

theorem Canonical.ext {n} {r s : Canonical n} (a : r.a=s.a) (b : r.b=s.b) (l : r.rs=s.rs) : r=s := by
  cases r; cases s; congr

private theorem antichain {l : List Row} (h : l.Pairwise before) {u v : Row}
    (hu : u∈l) (hv : v∈l) (d : Dom u v) : u=v := by
  induction l with
  | nil => simp at hu
  | cons p l ih =>
    obtain ⟨hp,hl⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hu with h | hu
    · subst u; rcases List.mem_cons.mp hv with e | hv
      · exact e.symm
      · exact False.elim ((Nat.not_lt_of_ge d.1) (hp _ hv).1)
    · rcases List.mem_cons.mp hv with e | hv
      · subst v; exact False.elim ((Nat.not_lt_of_ge d.2) (hp _ hu).2)
      · exact ih hl hu hv

def Canonical.toRule {n} (c : Canonical n) : Rule n where
  a := c.a
  b := c.b
  total := c.total
  win p := Box c.a c.b p ∧ ∃ r ∈ c.rs, Dom r p
  bounded := fun h => h.1
  upper := by
    rintro p q ⟨_,r,hr,hp⟩ hq h; exact ⟨hq,r,hr,hp.1.trans h.1,hp.2.trans h.2⟩
  pivotal := by
    obtain ⟨⟨x,y⟩,hr,hx,hy⟩ := c.interior
    cases x with
    | zero => simp at hx
    | succ x =>
      refine ⟨x,y,hy,⟨c.bounded _ hr,_,hr,le_rfl,le_rfl⟩,?_⟩
      rintro ⟨_,r,hm,d⟩
      have e := antichain c.ordered hm hr (show Dom r (x+1,y) from ⟨by simpa using d.1.trans (Nat.le_succ x), by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using d.2⟩)
      rw [e] at d; exact Nat.not_succ_le_self x d.1

def MinimalRow {n} (g : Rule n) (p : Row) := g.win p ∧ ∀ q, g.win q → Dom q p → q=p

private theorem minimal_below {n} (g : Rule n) (p : Row) (hp : g.win p) :
    ∃ r, MinimalRow g r ∧ Dom r p := by
  by_cases h : MinimalRow g p
  · exact ⟨p,h,le_rfl,le_rfl⟩
  · have ex : ∃ q, g.win q ∧ Dom q p ∧ q≠p := by
      by_contra! no
      exact h ⟨hp,fun q w d => no q w d⟩
    obtain ⟨q,hq,d,ne⟩ := ex
    obtain ⟨r,hm,dr⟩ := minimal_below g q hq
    exact ⟨r,hm,dr.1.trans d.1,dr.2.trans d.2⟩
termination_by p.1+(p.1+p.2)
decreasing_by
  have ne' : q.1 ≠ p.1 ∨ q.2 ≠ p.2 := by by_contra! a; exact ne (Prod.ext a.1 a.2)
  obtain ⟨_d₁,_d₂⟩ := d; omega

noncomputable def minSet {n} (g : Rule n) : Finset Row := by
  classical
  exact ((Finset.range (g.a+1)) ×ˢ (Finset.range (g.b+1))).filter (MinimalRow g)

private theorem mem_minSet {n} {g : Rule n} {p : Row} : p ∈ minSet g ↔ MinimalRow g p := by
  classical
  constructor
  · intro h; exact (Finset.mem_filter.mp h).2
  · intro h; exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (g.bounded h.1).1), Finset.mem_range.mpr (Nat.lt_succ_of_le (g.bounded h.1).2)⟩,h⟩

private def descending (u v : Row) : Bool := decide (v.1 ≤ u.1)
noncomputable def sortedMin {n} (g : Rule n) : List Row := (minSet g).toList.mergeSort descending

private theorem sorted_mem {n} {g : Rule n} {p : Row} : p∈sortedMin g ↔ MinimalRow g p := by
  rw [sortedMin,(List.mergeSort_perm _ _).mem_iff,Finset.mem_toList,mem_minSet]

private theorem sorted_before {n} (g : Rule n) : (sortedMin g).Pairwise before := by
  have hs : (sortedMin g).Pairwise fun u v => descending u v = true :=
    List.pairwise_mergeSort (fun a b c => by simp [descending]; omega)
      (fun a b => by simp [descending]; omega) _
  have hn : (sortedMin g).Nodup := (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)
  apply (hs.and hn).imp_of_mem
  intro x y hx hy hp
  have X := sorted_mem.mp hx; have Y := sorted_mem.mp hy
  obtain ⟨hxy,ne⟩ := hp
  have le : y.1 ≤ x.1 := by simpa [descending] using hxy
  have sum : x.1+x.2 < y.1+y.2 := by
    by_contra! h
    exact ne (X.2 _ Y.1 ⟨le,h⟩).symm
  refine ⟨?_,sum⟩
  by_contra! h
  exact ne (Y.2 _ X.1 ⟨h,sum.le⟩)

noncomputable def Rule.toCanonical {n} (g : Rule n) : Canonical n where
  a := g.a
  b := g.b
  total := g.total
  rs := sortedMin g
  ordered := sorted_before g
  bounded := fun _ hr => g.bounded (sorted_mem.mp hr).1
  interior := by
    obtain ⟨x,y,hy,hw,hl⟩ := g.pivotal
    obtain ⟨r,hm,d⟩ := minimal_below g _ hw
    have hx := (g.bounded hw).1
    have d1 : r.1 ≤ x+1 := d.1; have d2 : r.1+r.2 ≤ x+1+y := d.2
    have e : r.1=x+1 := by
      by_contra ne; apply hl; apply g.upper hm.1
      · exact ⟨by simpa using (Nat.le_succ x).trans hx,hy⟩
      · exact ⟨by omega,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using d2⟩
    exact ⟨r,sorted_mem.mpr hm,by omega,by omega⟩

private theorem generated_min {n} {c : Canonical n} {p : Row} :
    MinimalRow c.toRule p ↔ p ∈ c.rs := by
  constructor
  · rintro ⟨⟨_,r,hr,d⟩,h⟩
    have e := h r ⟨c.bounded r hr,r,hr,le_rfl,le_rfl⟩ d
    simpa [←e] using hr
  · intro hp; refine ⟨⟨c.bounded _ hp,p,hp,le_rfl,le_rfl⟩,?_⟩
    rintro q ⟨_,r,hr,dr⟩ dq
    have e := antichain c.ordered hr hp ⟨dr.1.trans dq.1,dr.2.trans dq.2⟩
    subst r
    have h1 := dr.1.antisymm dq.1; have h2 := dr.2.antisymm dq.2
    exact Prod.ext h1.symm (by omega)

noncomputable def ruleEquiv (n : ℕ) : Rule n ≃ Canonical n where
  toFun := Rule.toCanonical
  invFun := Canonical.toRule
  left_inv g := by
    apply Rule.ext <;> try rfl
    funext p; apply propext; constructor
    · rintro ⟨box,r,hr,d⟩; exact g.upper (sorted_mem.mp hr).1 box d
    · intro h; obtain ⟨r,hm,d⟩ := minimal_below g _ h
      exact ⟨g.bounded h,r,sorted_mem.mpr hm,d⟩
  right_inv c := by
    apply Canonical.ext <;> try rfl
    change sortedMin c.toRule = c.rs
    have h₁ := sorted_before c.toRule
    have nod : ∀ {l : List Row}, l.Pairwise before → l.Nodup :=
      fun h => h.imp (fun hb e => by subst_vars; exact Nat.lt_irrefl _ hb.1)
    exact List.Perm.eq_of_pairwise (fun a b _ _ h k => False.elim (Nat.lt_asymm h.1 k.1)) h₁ c.ordered
      ((List.perm_ext_iff_of_nodup (nod h₁) (nod c.ordered)).2 (fun _ => sorted_mem.trans generated_min))

end Classification
end A163250


namespace A163250.Classification

private theorem multi_interior {l : List Row} {a b : ℕ} (hn : 2 ≤ l.length)
    (hs : l.Pairwise before) (hb : ∀ p∈l, Box a b p) : ∃ p∈l, 0<p.1 ∧ p.2<b := by
  obtain ⟨u,v,rest,rfl⟩ : ∃ u v rest, l=u::v::rest := by
    cases l with
    | nil => simp at hn
    | cons u l => cases l with
      | nil => simp at hn
      | cons v rest => exact ⟨_,_,_,rfl⟩
  have h := (List.pairwise_cons.mp hs).1 v (by simp)
  have h₁ := h.1; have h₂ := h.2; have h₃ := (hb v (by simp)).2
  exact ⟨u,by simp,by omega,by omega⟩

def matrixToCanonical {n : ℕ} : Single n ⊕ Multi n → Canonical n
  | .inl ⟨m,h⟩ =>
    {a:=m.a, b:=m.b, total:=h.1, rs:=[(m.x,m.y)], ordered:=by simp,
     bounded:=by intro r hr; simp only [List.mem_singleton] at hr; subst r; exact ⟨h.2.2.1,h.2.2.2.le⟩,
     interior:=⟨(m.x,m.y),by simp,h.2.1,h.2.2.2⟩}
  | .inr ⟨m,h⟩ =>
    {a:=m.a, b:=m.b, total:=h.1, rs:=m.rs, ordered:=(valid_iff_pairwise _).mp h.2.2.1,
     bounded:=h.2.2.2, interior:=multi_interior h.2.1 ((valid_iff_pairwise _).mp h.2.2.1) h.2.2.2}

private theorem matrix_injective (n : ℕ) : Function.Injective (matrixToCanonical (n:=n)) := by
  rintro (⟨⟨a,b,x,y⟩,h⟩|⟨⟨a,b,rs⟩,h⟩) (⟨⟨c,d,u,v⟩,k⟩|⟨⟨c,d,ts⟩,k⟩) eq
  all_goals
    have ea := congrArg Canonical.a eq
    have eb := congrArg Canonical.b eq
    have er := congrArg Canonical.rs eq
    simp only [matrixToCanonical] at ea eb er
  · simp only [List.cons.injEq,Prod.mk.injEq,and_true] at er
    obtain ⟨rfl,rfl⟩ := er; subst c; subst d; rfl
  · have len := k.2.1; change 2 ≤ ts.length at len; rw [←er] at len; simp at len
  · have len := h.2.1; change 2 ≤ rs.length at len; rw [er] at len; simp at len
  · subst c; subst d; subst ts; rfl

private theorem matrix_surjective (n : ℕ) : Function.Surjective (matrixToCanonical (n:=n)) := by
  rintro ⟨a,b,hab,l,hs,hb,hi⟩
  cases l with
  | nil => simp at hi
  | cons r tail =>
    cases tail with
    | nil =>
      obtain ⟨s,h,e⟩ := hi; simp only [List.mem_singleton] at h; subst s
      exact ⟨.inl ⟨⟨a,b,r.1,r.2⟩,hab,e.1,(hb r (by simp)).1,e.2⟩,rfl⟩
    | cons q rest =>
      exact ⟨.inr ⟨⟨a,b,r::q::rest⟩,hab,by simp,(valid_iff_pairwise _).mpr hs,hb⟩,rfl⟩

noncomputable def matrixEquiv (n : ℕ) : Single n ⊕ Multi n ≃ Canonical n :=
  Equiv.ofBijective matrixToCanonical ⟨matrix_injective n,matrix_surjective n⟩

end A163250.Classification


/-! Ordinary simple games on labelled voters. Voter types are determined by
replacement in every coalition, as in the Isbell desirability relation. -/
namespace A163250.Classification

abbrev Coalition (n : ℕ) := Finset (Fin n)

def Desirable {n} (win : Coalition n → Prop) (i j : Fin n) :=
  ∀ S : Coalition n, i∉S → j∉S → win (insert j S) → win (insert i S)

structure Game (n : ℕ) where
  win : Coalition n → Prop
  mono : ∀ {S T}, S⊆T → win S → win T
  empty_loses : ¬win ∅
  full_wins : win Finset.univ
  strong : Coalition n
  has_strong : strong.Nonempty
  has_weak : strongᶜ.Nonempty
  types : ∀ i j, Desirable win i j ↔ (j∈strong → i∈strong)

def profile {n} (A S : Coalition n) : Row := ((S∩A).card,(S\A).card)

theorem profile_total {n} (A S : Coalition n) : (profile A S).1+(profile A S).2 = S.card :=
  Finset.card_inter_add_card_sdiff S A

theorem profile_box {n} (A S : Coalition n) : Box A.card Aᶜ.card (profile A S) := by
  constructor
  · exact Finset.card_le_card Finset.inter_subset_right
  · apply Finset.card_le_card; intro i hi; exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2

theorem profile_insert {n} (A S : Coalition n) {i} (hs : i∉S) :
    profile A (insert i S) = if i∈A then ((profile A S).1+1,(profile A S).2)
    else ((profile A S).1,(profile A S).2+1) := by
  by_cases h : i∈A
  · have e₁ : (insert i S)∩A = insert i (S∩A) := by ext k; simp; grind
    have e₂ : (insert i S)\A = S\A := by ext k; simp; grind
    simp [profile,h,e₁,e₂,hs]
  · have e₁ : (insert i S)∩A = S∩A := by ext k; simp; grind
    have e₂ : (insert i S)\A = insert i (S\A) := by ext k; simp; grind
    simp [profile,h,e₁,e₂,hs]

theorem realize_with {n} (A L R : Coalition n) (hL : L ⊆ A) (hR : R ⊆ Aᶜ)
    {x y : ℕ} (hx : x≤L.card) (hy : y≤R.card) :
    ∃ S ⊆ L∪R, profile A S = (x,y) := by
  obtain ⟨U,hU,hu⟩ := Finset.exists_subset_card_eq hx
  obtain ⟨V,hV,hv⟩ := Finset.exists_subset_card_eq hy
  have uA : ∀ i∈U, i∈A := fun _ h => hL (hU h)
  have vA : ∀ i∈V, i∉A := fun _ h => Finset.mem_compl.mp (hR (hV h))
  have e₁ : (U∪V)∩A=U := by ext i; simp; grind
  have e₂ : (U∪V)\A=V := by ext i; simp; grind
  exact ⟨U∪V,Finset.union_subset_union hU hV,by simp [profile,e₁,e₂,hu,hv]⟩

theorem realize {n} (A : Coalition n) {p : Row} (hp : Box A.card Aᶜ.card p) :
    ∃ S, profile A S = p := by
  obtain ⟨S,_,hs⟩ := realize_with A A Aᶜ (by rfl) (by rfl) hp.1 hp.2
  exact ⟨S,hs⟩

private theorem other_member {n} {S T : Coalition n} {i : Fin n} (hi : i∈S) (ht : i∉T)
    (cards : S.card≤T.card) : ∃ j∈T, j∉S := by
  by_contra! h
  have e : T=S := Finset.eq_of_subset_of_card_le h cards
  exact ht (e ▸ hi)

/-- Replacing a voter by an at-least-as-desirable voter, or adding a voter,
realizes dominance in the first-coordinate and total-size partial order. -/
theorem Game.transfer {n} (g : Game n) (S T : Coalition n)
    (h₁ : (profile g.strong S).1 ≤ (profile g.strong T).1)
    (h₂ : S.card ≤ T.card) (w : g.win S) : g.win T := by
  classical
  by_cases included : S ⊆ T
  · exact g.mono included w
  · let A := g.strong
    have pick : ∃ i∈S, i∉T ∧ (i∉A → S∩A ⊆ T∩A) := by
      by_cases h : S∩A ⊆ T∩A
      · obtain ⟨i,his,hit⟩ := Finset.not_subset.mp included
        exact ⟨i,his,hit,fun _ => h⟩
      · obtain ⟨i,hi,hj⟩ := Finset.not_subset.mp h
        obtain ⟨his,hia⟩ := Finset.mem_inter.mp hi
        exact ⟨i,his,fun hit => hj (Finset.mem_inter.mpr ⟨hit,hia⟩),fun hn => (hn hia).elim⟩
    obtain ⟨i,his,hit,ha⟩ := pick
    have target : ∃ j∈T, j∉S ∧ (i∈A → j∈A) := by
      by_cases hi : i∈A
      · obtain ⟨j,hj,hk⟩ := other_member (S:=S∩A) (T:=T∩A) (i:=i)
            (Finset.mem_inter.mpr ⟨his,hi⟩) (by simp [hit]) h₁
        obtain ⟨hjt,hja⟩ := Finset.mem_inter.mp hj
        exact ⟨j,hjt,fun hjs => hk (Finset.mem_inter.mpr ⟨hjs,hja⟩),fun _ => hja⟩
      · obtain ⟨j,hjt,hjs⟩ := other_member his hit h₂
        exact ⟨j,hjt,hjs,fun h => (hi h).elim⟩
    obtain ⟨j,hjt,hjs,more⟩ := target
    let U := S.erase i
    have hiU : i∉U := Finset.notMem_erase _ _
    have hjU : j∉U := fun h => hjs (Finset.mem_of_mem_erase h)
    have restore : insert i U=S := Finset.insert_erase his
    have win' : g.win (insert j U) := (g.types j i).mpr more U hjU hiU (restore ▸ w)
    have size' : (insert j U).card=S.card := by
      rw [←restore,Finset.card_insert_of_notMem hjU,Finset.card_insert_of_notMem hiU]
    have strong' : (profile A (insert j U)).1 ≤ (profile A T).1 := by
      have old := congrArg Prod.fst ((profile_insert A U hiU).symm.trans (congrArg (profile A) restore))
      rw [profile_insert A U hjU]
      change (profile A S).1≤(profile A T).1 at h₁
      by_cases hi : i∈A <;> by_cases hj : j∈A <;> simp [hi,hj] at old ⊢
      · omega
      · exact (hj (more hi)).elim
      · have strict : (S∩A).card < (T∩A).card := by
          apply Finset.card_lt_card; apply ssubset_of_subset_of_ne (ha hi); intro eq
          have mem : j∈S∩A := eq ▸ Finset.mem_inter.mpr ⟨hjt,hj⟩
          exact hjs (Finset.mem_inter.mp mem).1
        change (profile A S).1 < (profile A T).1 at strict
        omega
      · omega
    have decrease : ((insert j U)\T).card < (S\T).card := by
      have eq : (insert j U)\T = (S\T).erase i := by ext k; simp [U]; grind
      rw [eq]; exact Finset.card_erase_lt_of_mem (Finset.mem_sdiff.mpr ⟨his,hit⟩)
    exact g.transfer (insert j U) T strong' (size' ▸ h₂) win'
termination_by (S\T).card
decreasing_by assumption

end A163250.Classification


namespace A163250.Classification

theorem Game.same_profile {n} (g : Game n) {S T : Coalition n}
    (eq : profile g.strong S = profile g.strong T) : g.win S ↔ g.win T := by
  have e₁ := congrArg Prod.fst eq
  have e₂ := congrArg (fun r : Row => r.1+r.2) eq
  change (profile g.strong S).1+(profile g.strong S).2 = (profile g.strong T).1+(profile g.strong T).2 at e₂
  rw [profile_total,profile_total] at e₂
  exact ⟨g.transfer S T e₁.le e₂.le,g.transfer T S e₁.ge e₂.ge⟩

noncomputable def Game.toRule {n} (g : Game n) : Rule n where
  a := g.strong.card
  b := g.strongᶜ.card
  total := by simp
  win p := ∃ S, profile g.strong S=p ∧ g.win S
  bounded := by rintro _ ⟨S,rfl,_⟩; exact profile_box _ _
  upper := by
    rintro _ q ⟨S,rfl,h⟩ box d
    obtain ⟨T,e⟩ := realize g.strong box; subst q
    exact ⟨T,rfl,g.transfer S T d.1 (by simpa only [profile_total] using d.2) h⟩
  pivotal := by
    obtain ⟨i,hi⟩ := g.has_strong; obtain ⟨j,hj⟩ := g.has_weak
    have hj' := Finset.mem_compl.mp hj
    have no : ¬Desirable g.win j i := fun h => hj' ((g.types j i).mp h hi)
    unfold Desirable at no; push Not at no
    obtain ⟨S,hjs,his,w,l⟩ := no
    have ei := profile_insert g.strong S his; rw [if_pos hi] at ei
    have ej := profile_insert g.strong S hjs; rw [if_neg hj'] at ej
    have b := (profile_box g.strong (insert j S)).2; rw [ej] at b
    refine ⟨(profile g.strong S).1,(profile g.strong S).2,b,⟨_,ei,w⟩,?_⟩
    rintro ⟨T,ht,wt⟩; exact l ((g.same_profile (ht.trans ej.symm)).mp wt)

@[simp] theorem Game.win_profile {n} (g : Game n) (S : Coalition n) :
    g.toRule.win (profile g.strong S) ↔ g.win S := by
  constructor
  · rintro ⟨T,e,h⟩; exact (g.same_profile e).mp h
  · exact fun h => ⟨S,rfl,h⟩

private theorem class_complement {n} (r : Rule n) (A : Coalition n) (h : A.card=r.a) : Aᶜ.card=r.b := by
  have sum : A.card+Aᶜ.card=n := by simp
  have den := r.total; omega

/-- Realize an abstract profile rule on an actual n-element electorate. Its two
classes are certified to be the intrinsic voter types under arbitrary replacements. -/
noncomputable def Rule.onVoters {n} (r : Rule n) (A : Coalition n) (hA : A.card=r.a) : Game n := by
  classical
  have hB := class_complement r A hA
  have box (S : Coalition n) : Box r.a r.b (profile A S) := by
    rw [←hA,←hB]; exact profile_box _ _
  let x := Classical.choose r.pivotal
  let y := Classical.choose (Classical.choose_spec r.pivotal)
  have wit : y < r.b ∧ r.win (x+1,y) ∧ ¬r.win (x,y+1) := Classical.choose_spec (Classical.choose_spec r.pivotal)
  have hy := wit.1; have win := wit.2.1; have lose := wit.2.2
  have hx : x+1 ≤ r.a := (r.bounded win).1
  refine {win:=fun S => r.win (profile A S),strong:=A,
          has_strong:=Finset.card_pos.mp (by omega),has_weak:=Finset.card_pos.mp (by omega),
          mono:=?_,empty_loses:=?_,full_wins:=?_,types:=?_}
  · intro S T h w; apply r.upper w (box T); constructor
    · exact Finset.card_le_card (Finset.inter_subset_inter_right h)
    · simpa only [profile_total] using Finset.card_le_card h
  · intro w; apply lose; apply r.upper w
    · exact ⟨by omega,hy⟩
    · simp [profile,Dom]
  · apply r.upper win (box _); constructor
    · simpa [profile,hA] using hx
    · rw [profile_total]; simp only [Finset.card_univ,Fintype.card_fin];
      have total:=r.total; change x+1+y ≤ n; omega
  · intro i j; constructor
    · intro des hj; by_contra hi
      have hi' : i∈Aᶜ := Finset.mem_compl.mpr hi
      have sizeL : x ≤ (A.erase j).card := by rw [Finset.card_erase_of_mem hj,hA]; omega
      have sizeR : y ≤ (Aᶜ.erase i).card := by rw [Finset.card_erase_of_mem hi',hB]; omega
      obtain ⟨S,sub,e⟩ := realize_with A (A.erase j) (Aᶜ.erase i) (Finset.erase_subset ..) (Finset.erase_subset ..) sizeL sizeR
      have iS : i∉S := by intro h; have m:=sub h; simp [hi] at m
      have jS : j∉S := by intro h; have m:=sub h; simp [hj] at m
      have e₁ := profile_insert A S jS; rw [if_pos hj,e] at e₁
      have e₂ := profile_insert A S iS; rw [if_neg hi,e] at e₂
      have w : r.win (profile A (insert j S)) := e₁ ▸ win
      exact lose (e₂ ▸ des S iS jS w)
    · intro inh S hi hj w
      apply r.upper w (box _); constructor
      · rw [profile_insert A S hj,profile_insert A S hi]
        by_cases h₁ : i∈A <;> by_cases h₂ : j∈A <;> simp_all
      · rw [profile_total,profile_total,Finset.card_insert_of_notMem hi,Finset.card_insert_of_notMem hj]

theorem Game.toRule_surjective (n : ℕ) : Function.Surjective (Game.toRule (n:=n)) := by
  intro r
  have h : r.a ≤ (Finset.univ : Coalition n).card := by
    simp only [Finset.card_univ,Fintype.card_fin]; have t:=r.total; omega
  obtain ⟨A,_,ha⟩ := Finset.exists_subset_card_eq h
  have hb := class_complement r A ha
  let g := r.onVoters A ha
  refine ⟨g,?_⟩
  apply Rule.ext
  · exact ha
  · exact hb
  · funext p; apply propext; constructor
    · rintro ⟨S,e,hw⟩; change profile A S = p at e; change r.win (profile A S) at hw; exact e ▸ hw
    · intro w; have box := r.bounded w; rw [←ha,←hb] at box
      obtain ⟨S,hS⟩ := realize A box
      exact ⟨S,hS,show r.win (profile A S) by simpa only [hS] using w⟩

end A163250.Classification


namespace A163250.Classification

def rename {n} (e : Equiv.Perm (Fin n)) (S : Coalition n) := S.map e.toEmbedding

@[simp] theorem rename_symm {n} (e : Equiv.Perm (Fin n)) (S : Coalition n) :
    rename e (rename e.symm S)=S := by ext i; simp [rename,Finset.mem_map_equiv]

@[simp] theorem rename_insert {n} (e : Equiv.Perm (Fin n)) (S : Coalition n) (i : Fin n) :
    rename e (insert i S)=insert (e i) (rename e S) := Finset.map_insert ..

theorem profile_rename {n} (e : Equiv.Perm (Fin n)) (A S : Coalition n) :
    profile (rename e A) (rename e S)=profile A S := by
  simp [profile,rename,← Finset.map_inter,← Finset.map_sdiff]

/-- An ordinary game isomorphism only has to preserve winning coalitions. -/
def Preserves {n} (g h : Game n) (e : Equiv.Perm (Fin n)) :=
  ∀ S : Coalition n, g.win S ↔ h.win (rename e S)

def Isomorphic {n} (g h : Game n) := ∃ e, Preserves g h e

theorem Preserves.reverse {n} {g h : Game n} {e} (m : Preserves g h e) : Preserves h g e.symm := by
  intro S; simpa only [rename_symm] using (m (rename e.symm S)).symm

private theorem preserves_desirable {n} {g h : Game n} {e} (m : Preserves g h e) {i j}
    (d : Desirable g.win i j) : Desirable h.win (e i) (e j) := by
  intro S hi hj w
  have iS : i ∉ rename e.symm S := by simpa [rename,Finset.mem_map_equiv] using hi
  have jS : j ∉ rename e.symm S := by simpa [rename,Finset.mem_map_equiv] using hj
  have X := m (insert j (rename e.symm S)); rw [rename_insert,rename_symm] at X
  have Y := m (insert i (rename e.symm S)); rw [rename_insert,rename_symm] at Y
  exact Y.mp (d _ iS jS (X.mpr w))

theorem Preserves.desirable_iff {n} {g h : Game n} {e} (m : Preserves g h e) (i j) :
    Desirable g.win i j ↔ Desirable h.win (e i) (e j) := by
  refine ⟨preserves_desirable m,fun d => ?_⟩
  simpa only [Equiv.symm_apply_apply] using preserves_desirable m.reverse d

/-- The strong class can be read from the winning rule alone. -/
theorem Game.mem_strong_iff {n} (g : Game n) (i) :
    i∈g.strong ↔ ∃ j, ¬Desirable g.win j i := by
  constructor
  · intro hi; obtain ⟨j,hj⟩ := g.has_weak
    exact ⟨j,fun d => Finset.mem_compl.mp hj ((g.types j i).mp d hi)⟩
  · rintro ⟨j,no⟩; by_contra hi; exact no ((g.types _ _).mpr (fun h => (hi h).elim))

theorem Preserves.map_strong {n} {g h : Game n} {e} (m : Preserves g h e) :
    rename e g.strong=h.strong := by
  ext i; rw [rename,Finset.mem_map_equiv,g.mem_strong_iff,h.mem_strong_iff]
  constructor
  · rintro ⟨j,no⟩; refine ⟨e j,fun d => no ((m.desirable_iff _ _).mpr ?_)⟩; simpa using d
  · rintro ⟨j,no⟩; refine ⟨e.symm j,fun d => no ?_⟩; simpa using (m.desirable_iff _ _).mp d

/-- Equality of all winning profiles and of the two class sizes is exactly
ordinary isomorphism of the underlying winning-coalition families. -/
theorem isomorphic_iff {n} (g h : Game n) : Isomorphic g h ↔ g.toRule=h.toRule := by
  constructor
  · rintro ⟨e,m⟩
    have ea : g.strong.card=h.strong.card := by rw [←m.map_strong]; simp [rename]
    have eb : g.strongᶜ.card=h.strongᶜ.card := by simp [Finset.card_compl,ea]
    have P (S : Coalition n) : profile h.strong (rename e S) = profile g.strong S := by
      rw [←m.map_strong]; exact profile_rename ..
    apply Rule.ext ea eb
    funext p; apply propext; constructor
    · rintro ⟨S,rfl,w⟩; exact ⟨rename e S,P S,(m S).mp w⟩
    · rintro ⟨T,rfl,w⟩
      have eq := P (rename e.symm T); rw [rename_symm] at eq
      exact ⟨rename e.symm T,eq.symm,(m.reverse T).mp w⟩
  · intro eq
    have ea : g.strong.card=h.strong.card := congrArg Rule.a eq
    obtain ⟨e,he⟩ := Equiv.Perm.exists_map_finset_eq g.strong h.strong ea
    change rename e g.strong = h.strong at he
    refine ⟨e,fun S => ?_⟩
    rw [←g.win_profile S,←h.win_profile (rename e S)]
    rw [←he,profile_rename,eq]

def isoSetoid (n : ℕ) : Setoid (Game n) where
  r := Isomorphic
  iseqv := ⟨fun g => (isomorphic_iff g g).mpr rfl,
    fun {g h} i => (isomorphic_iff h g).mpr ((isomorphic_iff g h).mp i).symm,
    fun {g h k} i j => (isomorphic_iff g k).mpr (((isomorphic_iff g h).mp i).trans ((isomorphic_iff h k).mp j))⟩

abbrev GameClass (n : ℕ) := Quotient (isoSetoid n)

noncomputable def classRule {n} : GameClass n → Rule n :=
  Quotient.lift Game.toRule (fun g h i => (isomorphic_iff g h).mp i)

noncomputable def classEquivRule (n : ℕ) : GameClass n ≃ Rule n :=
  Equiv.ofBijective classRule <| by
    constructor
    · intro x y; refine Quotient.inductionOn₂ x y ?_
      intro g h e; exact Quotient.sound ((isomorphic_iff g h).mpr e)
    · intro r; obtain ⟨g,h⟩ := Game.toRule_surjective n r
      exact ⟨Quotient.mk (isoSetoid n) g,h⟩

noncomputable def gameMatrixEquiv (n : ℕ) : GameClass n ≃ Single n ⊕ Multi n :=
  ((classEquivRule n).trans (ruleEquiv n)).trans (matrixEquiv n).symm

end A163250.Classification


/-! The count uses unrestricted renamings of the n voters. Its starting objects
are monotone families of coalitions, with the usual desirability preorder and
exactly two equivalence classes. The matrix enumeration is by @AmfixXx (#200662).
The mathematical counting theorem is Freixas–Molinero–Roura, Theorem 3.2 (2009).
Formalization of the game-to-matrix correspondence: @PythonProgrammer77. -/
namespace A163250.Classification

abbrev EquallyDesirable {n} (w : Coalition n → Prop) (i j : Fin n) :=
  Desirable w i j ∧ Desirable w j i

/-- The replacement relation is a total preorder. Two distinct equivalence
classes exhaust the voters, represented by a strictly stronger and a weaker voter. -/
def CompleteTwo {n} (w : Coalition n → Prop) : Prop :=
  (∀ i j k, Desirable w i j → Desirable w j k → Desirable w i k) ∧
  (∀ i j, Desirable w i j ∨ Desirable w j i) ∧
  ∃ i j, Desirable w i j ∧ ¬Desirable w j i ∧
    ∀ k, EquallyDesirable w k i ∨ EquallyDesirable w k j

structure VotingGame (n : ℕ) where
  win : Coalition n → Prop
  monotone : ∀ {S T}, S⊆T → win S → win T
  empty_loses : ¬win ∅
  grand_wins : win Finset.univ
  complete_two : CompleteTwo win

def Game.forget {n} (g : Game n) : VotingGame n where
  win := g.win
  monotone := g.mono
  empty_loses := g.empty_loses
  grand_wins := g.full_wins
  complete_two := by
    obtain ⟨i,hi⟩ := g.has_strong; obtain ⟨j,hj⟩ := g.has_weak
    have nj := Finset.mem_compl.mp hj
    refine ⟨?_,?_,i,j,(g.types i j).mpr (fun _ => hi),fun h => nj ((g.types _ _).mp h hi),?_⟩
    · intro a b c d e; exact (g.types _ _).mpr (fun h => (g.types _ _).mp d ((g.types _ _).mp e h))
    · intro a b; by_cases ha : a∈g.strong
      · exact Or.inl ((g.types _ _).mpr (fun _ => ha))
      · exact Or.inr ((g.types _ _).mpr (fun h => (ha h).elim))
    · intro k; by_cases hk : k∈g.strong
      · exact Or.inl ⟨(g.types _ _).mpr (fun _ => hk),(g.types _ _).mpr (fun _ => hi)⟩
      · exact Or.inr ⟨(g.types _ _).mpr (fun h => (nj h).elim),(g.types _ _).mpr (fun h => (hk h).elim)⟩

/-- Extract the strong class from the ordinary winning predicate. -/
noncomputable def VotingGame.classify {n} (g : VotingGame n) : Game n := by
  classical
  let i := Classical.choose g.complete_two.2.2
  let j := Classical.choose (Classical.choose_spec g.complete_two.2.2)
  have witness : Desirable g.win i j ∧ ¬Desirable g.win j i ∧ ∀ k,
      EquallyDesirable g.win k i ∨ EquallyDesirable g.win k j :=
    Classical.choose_spec (Classical.choose_spec g.complete_two.2.2)
  let A : Coalition n := Finset.univ.filter (fun k => Desirable g.win k i)
  have mem (k) : k∈A ↔ Desirable g.win k i := by simp [A]
  have hi : i∈A := (mem _).mpr (fun _ _ _ h => h)
  have hj : j∈Aᶜ := Finset.mem_compl.mpr (fun h => witness.2.1 ((mem _).mp h))
  have trans := g.complete_two.1
  have top (k) : Desirable g.win i k := by
    rcases witness.2.2 k with a | b
    · exact a.2
    · exact trans _ _ _ witness.1 b.2
  have bot (k) : Desirable g.win k j := by
    rcases witness.2.2 k with a | b
    · exact trans _ _ _ a.1 witness.1
    · exact b.1
  refine {win:=g.win,mono:=g.monotone,empty_loses:=g.empty_loses,full_wins:=g.grand_wins,
          strong:=A,has_strong:=⟨i,hi⟩,has_weak:=⟨j,hj⟩,types:=?_}
  intro u v
  constructor
  · intro d hv; exact (mem _).mpr (trans _ _ _ d ((mem _).mp hv))
  · intro d; by_cases vA : v∈A
    · exact trans _ _ _ ((mem _).mp (d vA)) (top v)
    · rcases witness.2.2 v with a | b
      · exact (vA ((mem _).mpr a.1)).elim
      · exact trans _ _ _ (bot u) b.2

/-- A bijection of labelled voters preserving the winning status of every coalition. -/
def VotingGame.Iso {n} (g h : VotingGame n) : Prop :=
  ∃ e : Equiv.Perm (Fin n), ∀ S : Coalition n, g.win S ↔ h.win (rename e S)

def votingSetoid (n : ℕ) : Setoid (VotingGame n) where
  r := VotingGame.Iso
  iseqv := ⟨fun g => (isoSetoid n).iseqv.refl g.classify,
    fun {g h} i => (isoSetoid n).iseqv.symm (x:=g.classify) (y:=h.classify) i,
    fun {g h k} i j => (isoSetoid n).iseqv.trans (x:=g.classify) (y:=h.classify) (z:=k.classify) i j⟩

abbrev VotingGameClass (n : ℕ) := Quotient (votingSetoid n)

noncomputable def ordinaryEquiv (n : ℕ) : VotingGameClass n ≃ GameClass n where
  toFun := Quotient.map VotingGame.classify (fun _ _ h => h)
  invFun := Quotient.map Game.forget (fun _ _ h => h)
  left_inv x := by
    refine Quotient.inductionOn x (fun g => ?_)
    apply Quotient.sound
    exact ⟨Equiv.refl _,fun S => by change g.win S ↔ g.win (S.map _); simp⟩
  right_inv x := by
    refine Quotient.inductionOn x (fun g => ?_)
    apply Quotient.sound
    exact ⟨Equiv.refl _,fun S => by change g.win S ↔ g.win (S.map _); simp⟩

/-- The Carreras–Freixas classification for two voter types, with isomorphism
quantifying over all voter permutations and all coalitions. -/
noncomputable def votingGameMatrixEquiv (n : ℕ) : VotingGameClass n ≃ Single n ⊕ Multi n :=
  (ordinaryEquiv n).trans (gameMatrixEquiv n)

instance finiteVotingGameClasses (n : ℕ) : Finite (VotingGameClass n) :=
  Finite.of_equiv (Single n ⊕ Multi n) (votingGameMatrixEquiv n).symm

/-- Freixas–Molinero–Roura's closed formula for actual isomorphism classes. -/
theorem count_voting_games (n : ℕ) :
    (Nat.card (VotingGameClass n) : ℤ) = (Nat.fib (n+6) : ℤ) - ((n:ℤ)^2 + 4*n + 8) := by
  rw [Nat.card_congr (votingGameMatrixEquiv n)]; exact admissible_matrix_count n

/-- McEachen's recurrence for the original combinatorial count in OEIS A163250. -/
theorem voting_game_recurrence (n : ℕ) (hn : 2<n) :
    Nat.card (VotingGameClass n) = (n-1)^2 + Nat.card (VotingGameClass (n-1)) + Nat.card (VotingGameClass (n-2)) := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+3 := ⟨n-3,by omega⟩
  change Nat.card (VotingGameClass (k+3)) = (k+2)^2 + Nat.card (VotingGameClass (k+2)) + Nat.card (VotingGameClass (k+1))
  apply (Nat.cast_inj (R:=ℤ)).mp
  simp only [Nat.cast_add,Nat.cast_pow,count_voting_games]
  push_cast
  have f : (Nat.fib (k+9) : ℤ) = Nat.fib (k+7) + Nat.fib (k+8) := by
    exact_mod_cast (Nat.fib_add_two (n:=k+7))
  linear_combination f

end A163250.Classification


namespace A163250.Classification

/-- The natural-number form used in the registered Lean sequence definition. -/
theorem count_voting_games_nat (n : ℕ) : Nat.card (VotingGameClass n) =
    Nat.fib (n+6) - (n^2+4*n+8) := by
  have h := count_voting_games n
  have hi : (Nat.fib (n+6) : ℤ) = Nat.card (VotingGameClass n) + ((n:ℤ)^2+4*n+8) := by omega
  have hn : Nat.fib (n+6) = Nat.card (VotingGameClass n) + (n^2+4*n+8) := by exact_mod_cast hi
  omega

end A163250.Classification
