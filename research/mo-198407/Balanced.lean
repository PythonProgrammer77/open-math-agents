import Mathlib

/-!
# Balanced decompositions of binary matrices, MathOverflow 198407

A row cut, a split of one pivotal row or a column transfer gives a small
balanced decomposition, except for partial permutations of odd rank.
-/

noncomputable section
namespace RankSplit
open Finset Submodule Module

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
abbrev Row (J : Type) := J → ℝ
abbrev Table (I J : Type) := I → Row J
abbrev Space (J : Type) := Submodule ℝ (Row J)
def unitRow (j : J) : Row J := Pi.single j 1
def Bit (u : Row J) : Prop := ∀ j, u j = 0 ∨ u j = 1
def Binary (M : Table I J) : Prop := ∀ i, Bit (M i)

def rows (M : Table I J) (s : Finset I) : Space J := span ℝ (M '' (s : Set I))
abbrev dim (A : Space J) := finrank ℝ A
abbrev rk (M : Table I J) (s : Finset I) := dim (rows M s)
abbrev total (M : Table I J) := rk M univ

def Good (M : Table I J) : Prop :=
  ∃ Q R : Table I J, Binary Q ∧ Binary R ∧ Q + R = M ∧
    total Q = total R ∧ total Q ≤ total M ∧ 2 * total Q ≤ Fintype.card I + 1

def Cut (s t : Finset I) := ∀ i, i ∈ s ↔ i ∉ t

structure Pivot (M : Table I J) (s t : Finset I) (v : I) : Prop where
  vs : v ∉ s
  vt : v ∉ t
  cut : Cut (insert v s) t
  same : rk M s = rk M t
  left : M v ∉ rows M s
  right : M v ∉ rows M t

variable {M : Table I J} {s t : Finset I} {i v : I}

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
lemma rm (M : Table I J) (hi : i ∈ s) : M i ∈ rows M s :=
  subset_span ⟨i,hi,rfl⟩

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
lemma rows_le {A : Space J} (h : ∀ i ∈ s, M i ∈ A) : rows M s ≤ A := by
  apply span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  exact h i hi

omit [Fintype I] [Fintype J] [DecidableEq J] in
lemma ri (M : Table I J) (i : I) (s : Finset I) :
    rows M (insert i s) = ℝ ∙ (M i) ⊔ rows M s := by
  rw [rows, coe_insert, Set.image_insert_eq, span_insert]; rfl

omit [DecidableEq J] in
lemma plus_le (u : Row J) (A : Space J) : dim (ℝ ∙ u ⊔ A) ≤ dim A + 1 := by
  by_cases hu : u = 0
  · simp [hu]
  have h := finrank_sup_add_finrank_inf_eq (ℝ ∙ u) A
  rw [finrank_span_singleton hu] at h
  unfold dim
  omega

omit [DecidableEq J] in
lemma plus_eq {u : Row J} {A : Space J} (h : u ∉ A) : dim (ℝ ∙ u ⊔ A) = dim A + 1 := by
  have hle : A ≤ ℝ ∙ u ⊔ A := le_sup_right
  have hne : A ≠ ℝ ∙ u ⊔ A := by
    intro he
    exact h (he.symm ▸ (show u ∈ ℝ ∙ u ⊔ A from mem_sup_left (mem_span_singleton_self u)))
  have hlt := (finrank_mono hle).lt_of_ne (fun e => hne (eq_of_le_of_finrank_eq hle e))
  exact le_antisymm (plus_le u A) hlt

omit [Fintype I] [Fintype J] [DecidableEq J] in
lemma ri_eq (h : M i ∈ rows M s) : rows M (insert i s) = rows M s := by
  rw [ri,sup_eq_right.mpr ((span_singleton_le_iff_mem _ _).mpr h)]

omit [Fintype I] in
omit [DecidableEq J] in
lemma inc (h : M i ∉ rows M s) : rk M (insert i s) = rk M s + 1 := by
  unfold rk; rw [ri,plus_eq h]

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
lemma rzero (M : Table I J) : rk M ∅ = 0 := by
  have e : rows M ∅ = ⊥ := bot_unique (rows_le (by simp))
  unfold rk dim; rw [e]; simp

omit [Fintype I] [DecidableEq J] in
lemma bound (M : Table I J) (s : Finset I) : rk M s ≤ s.card := by
  induction s using Finset.induction_on with
  | empty => simp [rzero]
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi]
    unfold rk
    rw [ri]
    exact (plus_le _ _).trans (Nat.add_le_add_right ih 1)

omit [DecidableEq I] [DecidableEq J] in
lemma le_total (M : Table I J) (s : Finset I) : rk M s ≤ total M :=
  finrank_mono (rows_le (fun i _ => rm M (mem_univ i)))

lemma cut_card (c : Cut s t) : s.card + t.card = Fintype.card I := by
  have h : Disjoint s t := disjoint_left.mpr (fun i hi => (c i).mp hi)
  have u : s ∪ t = univ := by
    ext i; simp only [mem_union,mem_univ,c i]; tauto
  rw [← card_union_of_disjoint h, u,card_univ]

def takeRows (M : Table I J) (s : Finset I) : Table I J :=
  fun i => if i ∈ s then M i else 0

omit [Fintype J] [DecidableEq J] in
lemma taken (M : Table I J) (s : Finset I) : rows (takeRows M s) univ = rows M s := by
  apply le_antisymm
  · apply rows_le; intro i _
    unfold takeRows
    split
    · exact rm _ (by assumption)
    · exact (rows M s).zero_mem
  · apply rows_le; intro i hi
    simpa [takeRows,hi] using rm (takeRows M s) (mem_univ i)

omit [DecidableEq J] in
lemma tie (hb : Binary M) (c : Cut s t) (e : rk M s = rk M t) : Good M := by
  have hb' (u : Finset I) : Binary (takeRows M u) := by
    intro i j
    by_cases hi : i ∈ u <;> simp [takeRows,hi,hb i j]
  have hh (u : Finset I) : total (takeRows M u) = rk M u := by
    unfold total rk; rw [taken]
  refine ⟨takeRows M s,takeRows M t,hb' _,hb' _,?_,by rw [hh,hh,e],by rw [hh]; exact le_total _ _,?_⟩
  · funext i
    by_cases hi : i ∈ t <;> simp [takeRows,c i,hi]
  · rw [hh]
    have := cut_card c
    have := bound M s
    have := bound M t
    omega

omit [DecidableEq J] in
lemma pivot_exists (hb : Binary M) (hn : ¬Good M) : ∃ s t v, Pivot M s t v := by
  have neq (s : Finset I) : rk M s ≠ rk M sᶜ :=
    fun e => hn (tie hb (show Cut s sᶜ by intro i; simp) e)
  let W := univ.filter (fun s : Finset I => rk M sᶜ < rk M s)
  have hW : W.Nonempty := by
    refine ⟨univ,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    exact lt_of_le_of_ne (le_total M _) (neq univ).symm
  obtain ⟨u,hu,hmin⟩ := exists_min_image W Finset.card hW
  have h1 := (mem_filter.mp hu).2
  obtain ⟨v,hv⟩ : u.Nonempty := by
    by_contra! he
    subst u; simp [rzero] at h1
  let s := u.erase v
  let t := uᶜ
  have ea : insert v s = u := insert_erase hv
  have eb : insert v t = sᶜ := by ext i; simp [t,s]
  have h2 : rk M s < rk M sᶜ := by
    rcases lt_or_gt_of_ne (neq s) with h|h
    · exact h
    · exact False.elim ((not_le.mpr (card_erase_lt_of_mem hv))
        (hmin s (mem_filter.mpr ⟨mem_univ _,h⟩)))
  change rk M t < rk M u at h1
  rw [← ea] at h1
  rw [← eb] at h2
  have hle (r : Finset I) : rk M (insert v r) ≤ rk M r + 1 := by
    unfold rk; rw [ri]; apply plus_le
  have e : rk M s = rk M t := by have := hle s; have := hle t; omega
  refine ⟨s,t,v,by simp [s],by simp [t,hv],?_,e,?_,?_⟩
  · rw [ea]; intro i; simp [t]
  · intro h; rw [show rk M (insert v s) = rk M s by unfold rk; rw [ri_eq h], e] at h1
    omega
  · intro h; rw [show rk M (insert v t) = rk M t by unfold rk; rw [ri_eq h], e] at h2
    omega

omit [Fintype I] [Fintype J] [DecidableEq J] in
lemma Pivot.flip (p : Pivot M s t v) : Pivot M t s v := by
  refine ⟨p.vt,p.vs,?_,p.same.symm,p.right,p.left⟩
  intro i
  have := p.cut i
  have := p.vs
  simp only [mem_insert] at *
  grind

omit [DecidableEq J] in
lemma Pivot.size (p : Pivot M s t v) :
    rk M s + 1 ≤ total M ∧ 2 * (rk M s + 1) ≤ Fintype.card I + 1 := by
  have h := cut_card p.cut
  rw [card_insert_of_notMem p.vs] at h
  have hs := bound M s
  have ht := bound M t
  have e := p.same
  exact ⟨by rw [← inc p.left]; apply le_total, by omega⟩

omit [DecidableEq J] in
lemma choose_rows (hb : Binary M) (p : Pivot M s t v)
    {u w : Row J} (hu : Bit u) (hw : Bit w) (he : u+w = M v)
    (hs : u ∉ rows M s) (ht : w ∉ rows M t) : Good M := by
  let part : Finset I → Row J → Table I J := fun r z i =>
    if i = v then z else takeRows M r i
  have bit (r : Finset I) (z : Row J) (hz : Bit z) : Binary (part r z) := by
    intro i
    by_cases hi : i = v
    · simpa [part,hi] using hz
    by_cases h : i ∈ r
    · simpa [part,hi,takeRows,h] using hb i
    simp [part,hi,takeRows,h,Bit]
  have rank (r : Finset I) (z : Row J) (hv : v ∉ r) (hz : z ∉ rows M r) :
      total (part r z) = rk M r + 1 := by
    have e : rows (part r z) univ = ℝ ∙ z ⊔ rows M r := by
      apply le_antisymm
      · apply rows_le; intro i _
        by_cases hi : i = v
        · simpa [part,hi] using (show z ∈ ℝ ∙ z ⊔ rows M r from
            mem_sup_left (mem_span_singleton_self z))
        apply mem_sup_right
        simpa [part,hi,taken] using
          (show takeRows M r i ∈ rows (takeRows M r) univ from rm _ (mem_univ i))
      · refine sup_le ((span_singleton_le_iff_mem _ _).mpr ?_) (rows_le ?_)
        · simpa [part] using rm (part r z) (mem_univ v)
        · intro i hi
          have h : i ≠ v := by grind
          simpa [part,h,takeRows,hi] using rm (part r z) (mem_univ i)
    unfold total rk
    rw [e,plus_eq hz]
  have r := rank s u p.vs hs
  refine ⟨part s u,part t w,bit _ _ hu,bit _ _ hw,?_,by rw [r,rank t w p.vt ht,p.same],
    r.le.trans p.size.1,by rw [r]; exact p.size.2⟩
  funext i
  by_cases hi : i = v
  · simp [part,hi,he]
  have h := p.cut i
  simp only [mem_insert,hi,false_or] at h
  by_cases hi' : i ∈ t <;> simp [part,hi,takeRows,h,hi']

/-- Shift a shared coordinate column onto the side with one fewer rank. -/
lemma column (hb : Binary M) (p : Pivot M s t v) (j : J)
    (hs : unitRow j ∈ rows M s) (ht : unitRow j ∈ rows M t) : Good M := by
  let e := unitRow j
  let u := insert v s
  let Q : Table I J := fun i => if i ∈ t then M i else M i j • e
  let R : Table I J := fun i => if i ∈ t then 0 else M i - M i j • e
  have hQ : Binary Q := by
    intro i k
    by_cases h : i ∈ t
    · simpa [Q,h] using hb i k
    by_cases hk : k = j <;> simp [Q,h,e,unitRow,hk,hb i j]
  have hR : Binary R := by
    intro i k
    by_cases h : i ∈ t
    · simp [R,h]
    by_cases hk : k = j <;> simp [R,h,e,unitRow,hk,hb i k]
  have add : Q+R=M := by
    funext i; by_cases h : i ∈ t <;> simp [Q,R,h]
  have rq : total Q = rk M t := by
    have eq : rows Q univ = rows M t := by
      apply le_antisymm
      · apply rows_le; intro i _
        by_cases h : i ∈ t
        · simpa [Q,h] using rm M h
        simpa [Q,h] using (rows M t).smul_mem (M i j) ht
      · apply rows_le; intro i h
        simpa [Q,h] using rm Q (mem_univ i)
    unfold total rk; rw [eq]
  have he : e ∈ rows M u := by
    dsimp [u]; rw [ri]; exact mem_sup_right hs
  have hn : e ∉ rows R univ := by
    have h : rows R univ ≤ LinearMap.ker (LinearMap.proj j : Row J →ₗ[ℝ] ℝ) := by
      apply rows_le; intro i _
      by_cases ht' : i ∈ t <;> simp [R,ht',e,unitRow]
    intro h'
    have h0 : e j = 0 := h h'
    simp [e,unitRow] at h0
  have er : ℝ ∙ e ⊔ rows R univ = rows M u := by
    apply le_antisymm
    · refine sup_le ((span_singleton_le_iff_mem _ _).mpr he) (rows_le ?_)
      intro i _
      by_cases h : i ∈ t
      · simp [R,h]
      simpa [R,h] using (rows M u).sub_mem (rm M ((p.cut i).mpr h))
        ((rows M u).smul_mem (M i j) he)
    · apply rows_le; intro i hi
      have h := (p.cut i).mp hi
      have hh : M i - M i j • e ∈ rows R univ := by simpa [R,h] using rm R (mem_univ i)
      exact mem_sup.mpr ⟨_,(ℝ ∙ e).smul_mem (M i j) (mem_span_singleton_self e),_,hh,by abel⟩
  have z := plus_eq hn
  rw [er] at z
  change rk M (insert v s) = total R + 1 at z
  rw [inc p.left] at z
  have := p.same
  have := p.size
  exact ⟨Q,R,hQ,hR,add,by omega,by omega,by omega⟩

lemma in_parts (hb : Binary M) (hn : ¬Good M) (p : Pivot M s t v)
    {j : J} (hj : M v j = 1) : M v - unitRow j ∈ rows M t := by
  have hu : Bit (unitRow j) := by
    intro k; by_cases h : k=j <;> simp [unitRow,h]
  have hw : Bit (M v - unitRow j) := by
    intro k; by_cases h : k=j
    · simp [unitRow,h,hj]
    simpa [unitRow,Pi.single_apply,h] using hb v k
  have hs : unitRow j ∉ rows M s := by
    intro h
    have ht : unitRow j ∉ rows M t := fun e => hn (column hb p j h e)
    have h' : M v - unitRow j ∉ rows M s := by
      intro e
      exact p.left (by simpa using (rows M s).add_mem e h)
    exact hn (choose_rows hb p hw hu (sub_add_cancel _ _) h' ht)
  by_contra h
  exact hn (choose_rows hb p hu hw (by abel) hs h)

/-- Every pivotal row has a single one if the requested bound fails. -/
lemma pivot_unit (hb : Binary M) (hn : ¬Good M) (p : Pivot M s t v) :
    ∃ j, M v = unitRow j := by
  let d := univ.filter (fun j => M v j = 1)
  have hv : ∑ j ∈ d, unitRow j = M v := by
    ext k
    simp only [Finset.sum_apply,unitRow,Pi.single_apply,Finset.sum_ite_eq]
    rcases hb v k with h|h <;> simp [d,h]
  have hsum : (∑ j ∈ d, (M v - unitRow j)) ∈ rows M t :=
    (rows M t).sum_mem (fun j hj => in_parts hb hn p (mem_filter.mp hj).2)
  rw [sum_sub_distrib, sum_const, hv, ← Nat.cast_smul_eq_nsmul ℝ] at hsum
  have H : ((d.card : ℝ) - 1) • M v ∈ rows M t := by rw [sub_smul,one_smul]; exact hsum
  have one : d.card = 1 := by
    by_contra he
    have h : (d.card : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast he)
    exact p.right ((rows M t).smul_mem_iff h |>.mp H)
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp one
  exact ⟨j,by simpa [hj] using hv.symm⟩

omit [Fintype I] [Fintype J] [DecidableEq J] in
lemma exchange_cut (p : Pivot M s t v) (hi : i ∈ s) :
    Cut (insert v (s.erase i)) (insert i t) := by
  intro k
  have h := p.cut k
  have := p.vs
  simp only [mem_insert,mem_erase] at *
  grind

omit [DecidableEq J] in
lemma redundant (hb : Binary M) (hn : ¬Good M) (p : Pivot M s t v)
    (hi : i ∈ s) (hr : M i ∈ rows M (s.erase i)) :
    M i ∈ rows M t ∧ Pivot M (s.erase i) (insert i t) v := by
  have e : rows M s = rows M (s.erase i) := by simpa only [insert_erase hi] using ri_eq hr
  have ev : M v ∉ rows M (s.erase i) := e ▸ p.left
  have er : rk M (s.erase i) = rk M t := by unfold rk; rw [← e]; exact p.same
  have ht : M i ∈ rows M t := by
    by_contra h
    exact hn (tie hb (exchange_cut p hi) (by rw [inc ev,inc h,er]))
  have hv := p.vs
  have hv' := p.vt
  refine ⟨ht,⟨by grind,by grind,exchange_cut p hi,?_,ev,by rw [ri_eq ht]; exact p.right⟩⟩
  unfold rk; rw [ri_eq ht]; exact er

lemma essential (hb : Binary M) (hn : ¬Good M) (p : Pivot M s t v)
    (hi : i ∈ s) (hr : M i ∉ rows M (s.erase i)) : ∃ j, M i = unitRow j := by
  let u := insert v (s.erase i)
  have hv : M v ∉ rows M (s.erase i) :=
    fun h => p.left (rows_le (M := M) (s := s.erase i)
      (A := rows M s) (fun k hk => rm M (mem_erase.mp hk).2) h)
  have eu : rk M u = rk M s := by
    have e := inc hr
    rw [insert_erase hi] at e
    exact (inc hv).trans e.symm
  have it : M i ∉ rows M t := by
    intro h
    exact hn (tie hb (exchange_cut p hi) (by unfold rk; rw [ri_eq h]; exact eu.trans p.same))
  have iu : M i ∉ rows M u := by
    intro h
    have e := ri_eq h
    have r : insert i u = insert v s := by dsimp [u]; rw [Finset.insert_comm, insert_erase hi]
    rw [r] at e
    have he : rk M (insert v s) = rk M u := congrArg dim e
    rw [inc p.left,eu] at he; omega
  have vs := p.vs
  have hi' := p.cut i
  apply pivot_unit hb hn (s := u) (t := t)
  refine ⟨by simp [u]; grind, by simp_all, ?_, eu.trans p.same, iu, it⟩
  dsimp [u]; rw [Finset.insert_comm,insert_erase hi]; exact p.cut

def Coordinate (A : Space J) : Prop :=
  ∀ u ∈ A, ∀ j, u j ≠ 0 → unitRow j ∈ A

lemma coordinates (hb : Binary M) (hn : ¬Good M) (p : Pivot M s t v) :
    Coordinate (rows M s) := by
  induction s using Finset.strongInductionOn generalizing t with
  | _ s ih =>
    by_cases hall : ∀ i ∈ s, M i ∉ rows M (s.erase i)
    · intro u hu j hj
      by_contra he
      have hzero : rows M s ≤ LinearMap.ker (LinearMap.proj j : Row J →ₗ[ℝ] ℝ) := by
        apply rows_le; intro i hi
        obtain ⟨k,hk⟩ := essential hb hn p hi (hall i hi)
        have hne : j ≠ k := by
          intro h; subst k
          exact he (hk ▸ rm M hi)
        change M i j = 0
        rw [hk]; simp [unitRow,hne]
      exact hj (hzero hu)
    · push Not at hall
      obtain ⟨i,hi,hr⟩ := hall
      have h := ih _ (erase_ssubset hi) (redundant hb hn p hi hr).2
      have e := ri_eq hr
      rw [insert_erase hi] at e
      rw [e]; exact h

lemma separate (hb : Binary M) (hn : ¬Good M) (p : Pivot M s t v) :
    Disjoint (rows M s) (rows M t) := by
  apply Submodule.disjoint_def.mpr
  intro u hu hv
  funext j
  change u j = 0
  by_contra hj
  exact hn (column hb p j (coordinates hb hn p u hu j hj)
    (coordinates hb hn p.flip u hv j hj))

lemma nonzero_essential (hb : Binary M) (hn : ¬Good M) (p : Pivot M s t v)
    (hi : i ∈ s) (hm : M i ≠ 0) : M i ∉ rows M (s.erase i) := by
  intro h
  exact hm (Submodule.disjoint_def.mp (separate hb hn p) _
    (rm M hi) (redundant hb hn p hi h).1)

lemma rows_units (hb : Binary M) (hn : ¬Good M) (i : I) :
    M i = 0 ∨ ∃ j, M i = unitRow j := by
  obtain ⟨s,t,v,p⟩ := pivot_exists hb hn
  by_cases h : M i = 0
  · exact Or.inl h
  right
  by_cases hit : i ∈ t
  · exact essential hb hn p.flip hit (nonzero_essential hb hn p.flip hit h)
  rcases mem_insert.mp ((p.cut i).mpr hit) with rfl|hi
  · exact pivot_unit hb hn p
  exact essential hb hn p hi (nonzero_essential hb hn p hi h)

lemma parity (hb : Binary M) (hn : ¬Good M) : Odd (total M) := by
  obtain ⟨s,t,v,p⟩ := pivot_exists hb hn
  let A := rows M s
  let B := rows M t
  have he : M v ∉ A ⊔ B := by
    intro h
    obtain ⟨j,hj⟩ := pivot_unit hb hn p
    obtain ⟨u,hu,w,hw,hadd⟩ := mem_sup.mp h
    have h1 : u j = 0 := by
      by_contra h'
      exact p.left (hj.symm ▸ coordinates hb hn p u hu j h')
    have h2 : w j = 0 := by
      by_contra h'
      exact p.right (hj.symm ▸ coordinates hb hn p.flip w hw j h')
    have hh := congrFun (hadd.trans hj) j
    simp [unitRow,h1,h2] at hh
  have es : univ = insert v (s ∪ t) := by
    ext i; have h := p.cut i; simp only [mem_insert,mem_univ,mem_union] at *; tauto
  have eu : rows M (s ∪ t) = A ⊔ B := by
    rw [rows,Finset.coe_union,Set.image_union,span_union]; rfl
  have hsum := finrank_sup_add_finrank_inf_eq A B
  have h0 : A ⊓ B = ⊥ := (separate hb hn p).eq_bot
  rw [h0,finrank_bot,add_zero] at hsum
  refine ⟨rk M s,?_⟩
  unfold total rk
  rw [es,ri,eu,plus_eq he]
  have hh : dim (A ⊔ B) = rk M s + rk M t := hsum
  rw [hh,← p.same,two_mul]

/-- At most one nonzero per row. -/
def Sparse (M : Table I J) : Prop :=
  ∀ i j k, M i j ≠ 0 → M i k ≠ 0 → j = k

lemma sparse_of_failure (hb : Binary M) (hn : ¬Good M) : Sparse M := by
  intro i j k hj hk
  rcases rows_units hb hn i with h|⟨l,h⟩
  · simp [h] at hj
  rw [h] at hj hk
  by_cases h1 : j = l
  · by_cases h2 : k = l
    · exact h1.trans h2.symm
    simp [unitRow,h2] at hk
  simp [unitRow,h1] at hj

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
lemma single_color {Q R : Table I J} (hb : Binary M) (hq : Binary Q) (hr : Binary R)
    (hadd : Q+R=M) (hs : Sparse M) (i : I) : Q i = 0 ∨ R i = 0 := by
  by_cases h : Q i = 0
  · exact Or.inl h
  right
  obtain ⟨j,hj⟩ : ∃ j, Q i j ≠ 0 := Function.ne_iff.mp h
  funext k
  change R i k = 0
  by_contra hk
  have e (l : J) : Q i l + R i l = M i l := congrFun (congrFun hadd i) l
  have h1 : Q i j = 1 := (hq i j).resolve_left hj
  have h2 : R i k = 1 := (hr i k).resolve_left hk
  have em : M i j ≠ 0 := by rcases hr i j with hz|hz <;> linarith [e j]
  have en : M i k ≠ 0 := by rcases hq i k with hz|hz <;> linarith [e k]
  have := hs i j k em en
  subst k
  rcases hb i j with hz|hz <;> linarith [e j]

def tr (M : Table I J) : Table J I := fun j i => M i j
omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] in
lemma binary_tr (hb : Binary M) : Binary (tr M) := fun i j => hb j i

omit [Fintype J] [DecidableEq I] [DecidableEq J] in
lemma row_ker (Q : Table I J) {j : J} (h : tr Q j = 0) {u : Row J}
    (hu : u ∈ rows Q univ) : u j = 0 := by
  have h0 : rows Q univ ≤ LinearMap.ker (LinearMap.proj j : Row J →ₗ[ℝ] ℝ) := by
    apply rows_le; intro i _
    exact congrFun h i
  exact h0 hu

omit [DecidableEq I] [DecidableEq J] in
lemma sparse_add {Q R : Table I J} (hb : Binary M) (hq : Binary Q) (hr : Binary R)
    (hadd : Q+R=M) (hs : Sparse M) (ht : Sparse (tr M)) :
    total M = total Q + total R := by
  have he : rows M univ = rows Q univ ⊔ rows R univ := by
    apply le_antisymm
    · apply rows_le; intro i _
      rw [← hadd,Pi.add_apply]
      exact add_mem_sup (rm Q (mem_univ i)) (rm R (mem_univ i))
    · apply sup_le <;> apply rows_le <;> intro i _
      · rcases single_color hb hq hr hadd hs i with h|h
        · rw [h]; exact (rows M univ).zero_mem
        have e : Q i = M i := by simpa [h] using congrFun hadd i
        rw [e]; exact rm _ (mem_univ i)
      · rcases single_color hb hq hr hadd hs i with h|h
        · have e : R i = M i := by simpa [h] using congrFun hadd i
          rw [e]; exact rm _ (mem_univ i)
        rw [h]; exact (rows M univ).zero_mem
  have hd : Disjoint (rows Q univ) (rows R univ) := by
    apply Submodule.disjoint_def.mpr
    intro u hu hw
    funext j
    have e : tr Q + tr R = tr M := by rw [← hadd]; rfl
    rcases single_color (binary_tr hb) (binary_tr hq) (binary_tr hr) e ht j with h|h
    · exact row_ker Q h hu
    · exact row_ker R h hw
  have h := finrank_sup_add_finrank_inf_eq (rows Q univ) (rows R univ)
  rw [← he,hd.eq_bot,finrank_bot,add_zero] at h
  exact h

section Matrices

variable {n : ℕ}
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def Fits (A Q : Mat n) : Prop :=
  Binary Q.row ∧ Binary (A-Q).row ∧ Q.rank = (A-Q).rank

def Obstruction (A : Mat n) : Prop :=
  Odd A.rank ∧ Sparse A.row ∧ Sparse A.transpose.row

lemma real_rank (A : Mat n) : A.rank = total A.row := by
  rw [Matrix.rank_eq_finrank_span_row]
  have e : A.row '' (↑(univ : Finset (Fin n)) : Set (Fin n)) = Set.range A.row := by
    ext x; simp
  unfold total rk dim rows
  rw [e]

lemma table_good (A : Mat n) : Good A.row ↔
    ∃ Q, Fits A Q ∧ Q.rank ≤ A.rank ∧ 2*Q.rank ≤ n+1 := by
  constructor
  · rintro ⟨q,r,hq,hr,he,heq,h1,h2⟩
    let Q : Mat n := Matrix.of q
    have hh : (A-Q).row = r := by
      change A.row - q = r
      rw [← he,add_sub_cancel_left]
    refine ⟨Q,⟨hq,hh.symm ▸ hr,?_⟩,?_,?_⟩
    · rw [real_rank,real_rank,hh]
      exact heq
    · rw [real_rank,real_rank]; exact h1
    · rw [real_rank]; rw [Fintype.card_fin] at h2; exact h2
  · rintro ⟨Q,⟨hq,hr,he⟩,h1,h2⟩
    simp only [real_rank] at he h1 h2
    refine ⟨Q.row,(A-Q).row,hq,hr,?_,he,h1,by simpa using h2⟩
    change Q.row + (A.row-Q.row) = A.row
    abel

lemma transpose_good (A : Mat n) (h : Good A.transpose.row) : Good A.row := by
  obtain ⟨Q,⟨hq,hr,e⟩,h1,h2⟩ := (table_good _).mp h
  rw [Matrix.rank_transpose] at h1
  refine (table_good _).mpr ⟨Q.transpose,⟨binary_tr hq,?_,?_⟩,?_,?_⟩
  · exact binary_tr hr
  · rw [Matrix.rank_transpose,e,← Matrix.rank_transpose (A-Q.transpose),
      Matrix.transpose_sub,Matrix.transpose_transpose]
  · rwa [Matrix.rank_transpose]
  · rwa [Matrix.rank_transpose]

lemma blocked (A : Mat n) (hb : Binary A.row) (h : Obstruction A) :
    ¬∃ Q, Fits A Q := by
  rintro ⟨Q,hq,hr,e⟩
  have hadd : Q.row + (A-Q).row = A.row := by
    change Q.row + (A.row-Q.row) = A.row
    abel
  have hsum := sparse_add hb hq hr hadd h.2.1 h.2.2
  obtain ⟨k,hk⟩ := h.1
  rw [real_rank] at hk
  rw [real_rank,real_rank] at e
  omega

/-- Full obstruction and the upper bound for every feasible instance. -/
theorem solution (A : Mat n) (hb : Binary A.row) :
    ((∃ Q, Fits A Q) ↔ ¬ Obstruction A) ∧
    ((∃ Q, Fits A Q) → ∃ Q, Fits A Q ∧ Q.rank ≤ A.rank ∧ 2*Q.rank ≤ n+1) := by
  have e : ¬ Obstruction A → Good A.row := by
    intro ho
    by_contra hn
    apply ho
    refine ⟨by rw [real_rank]; exact parity hb hn,sparse_of_failure hb hn,?_⟩
    exact sparse_of_failure (M := A.transpose.row) (binary_tr hb)
      (fun h => hn (transpose_good A h))
  have f : (∃ Q, Fits A Q) → ¬ Obstruction A := fun h ho => blocked A hb ho h
  refine ⟨⟨f,?_⟩,fun h => (table_good A).mp (e (f h))⟩
  intro ho
  obtain ⟨Q,h,_⟩ := (table_good A).mp (e ho)
  exact ⟨Q,h⟩

theorem lower (A Q : Mat n) (h : Fits A Q) : A.rank ≤ 2 * Q.rank := by
  have he : A.row = Q.row + (A-Q).row := by
    change A.row = Q.row + (A.row - Q.row)
    abel
  have le : rows A.row univ ≤ rows Q.row univ ⊔ rows (A-Q).row univ := by
    apply rows_le
    intro i hi
    have hi' := congrFun he i
    rw [hi',Pi.add_apply]
    exact add_mem_sup (rm Q.row hi) (rm (A-Q).row hi)
  have hs := finrank_sup_add_finrank_inf_eq (rows Q.row univ) (rows (A-Q).row univ)
  have hl := finrank_mono le
  have e := h.2.2
  simp only [real_rank,total,rk,dim] at e ⊢
  omega

/-- Count the rows outside the span of all later rows in the scan. -/
def gains (X : Table (Fin n) (Fin n)) : List (Fin n) → ℕ
  | [] => 0
  | i :: is => gains X is + @ite ℕ (X i ∈ rows X is.toFinset)
      (Classical.propDecidable _) 0 1

lemma gains_eq (X : Table (Fin n) (Fin n)) (l : List (Fin n)) :
    gains X l = rk X l.toFinset := by
  classical
  induction l with
  | nil => simp [gains,rzero]
  | cons i l ih =>
    rw [gains, ih, List.toFinset_cons]
    by_cases h : X i ∈ rows X l.toFinset
    · rw [if_pos h,add_zero]; unfold rk; rw [ri_eq h]
    · rw [if_neg h, inc h]

/-- Membership can be checked by counting span gains on the same scan. -/
theorem scan (A Q : Mat n) (l : List (Fin n)) (hl : l.toFinset = univ) :
    Fits A Q ↔ Binary Q.row ∧ Binary (A-Q).row ∧
      gains Q.row l = gains (A-Q).row l := by
  rw [Fits,gains_eq,gains_eq,hl,real_rank,real_rank]

end Matrices
end RankSplit
