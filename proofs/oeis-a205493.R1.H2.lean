import OMAReductions.R_oeis_a205493_R1

/-!
# The third coefficient of the zig-zag Eulerian polynomial

T. Kyle Petersen and Yan Zhuang, *Zig-zag Eulerian polynomials*, Equation (1)
and Theorem 3.2, https://arxiv.org/abs/2403.07181. The big-return interpretation
is due to Jane Ivy Coons and Seth Sullivant, https://arxiv.org/abs/1901.07443.
The application to A205493 follows Air-crypto’s reduction. The sorting argument
also appears in perturbedmuffin’s desk note 824140.

For a weakly alternating word, sort its positions by value, resolving ties by
an increasing labeling of the zig-zag poset. The resulting ranks form an
up-down permutation. For a permutation of length `N` with `d` big returns,
its fiber over an alphabet of size `m` is counted by `choose (m+N-1-d) N`.
Taking the third coefficient of the order-polynomial identity extracts `d = 3`.
-/

namespace ZigzagCoefficient
open OMA.S_oeis_a205493

open Finset Classical
open scoped BigOperators

/-- This labeling reverses the pairs `(1,2), (3,4), …` and preserves the order of nonneighbors. -/
private def zlabel (i : ℕ) : ℕ := 2 * i + (if i % 2 = 1 then 3 else 0)

private lemma zlabel_injective : Function.Injective zlabel := by
  intro i j h
  unfold zlabel at h
  split_ifs at h <;> omega

private lemma zlabel_far {i j : ℕ} (h : i+1 < j) : zlabel i < zlabel j := by
  unfold zlabel
  split_ifs <;> omega

private lemma zlabel_even {i : ℕ} (h : Even i) : zlabel i < zlabel (i+1) := by
  obtain ⟨k, hk⟩ := h
  unfold zlabel
  split_ifs <;> omega

private lemma zlabel_odd {i : ℕ} (h : Odd i) : zlabel (i+1) < zlabel i := by
  obtain ⟨k, hk⟩ := h
  unfold zlabel
  split_ifs <;> omega

private lemma desc_iff_big {N : ℕ} {σ : Equiv.Perm (Fin N)} (hσ : IsUpDown σ)
    {i j : Fin N} (hij : σ i < σ j) : zlabel j.val < zlabel i.val ↔ j.val+1 < i.val := by
  refine ⟨fun hl => ?_, zlabel_far⟩
  by_contra! h
  by_cases hsame : i = j
  · subst j; exact (lt_irrefl _ hl)
  have hne : i.val ≠ j.val := fun e => hsame (Fin.ext e)
  by_cases hfar : i.val+1 < j.val
  · exact (zlabel_far hfar).not_gt hl
  by_cases he : i.val < j.val
  · have hs : j.val = i.val+1 := by omega
    rcases Nat.even_or_odd i.val with hp | hp
    · exact (hs ▸ zlabel_even hp).not_gt hl
    · exact (hσ _ _ hs).2 hp |>.not_gt hij
  · have hs : i.val = j.val+1 := by omega
    rcases Nat.even_or_odd j.val with hp | hp
    · exact ((hσ _ _ hs).1 hp).not_gt hij
    · exact (hs ▸ zlabel_odd hp).not_gt hl

private abbrev Weak {N m : ℕ} (f : Fin N → Fin m) : Prop :=
  ∀ i j : Fin N, j.val = i.val+1 → (Even i.val → f i ≤ f j) ∧ (Odd i.val → f j ≤ f i)

private def tag {N m : ℕ} (f : Fin N → Fin m) (i : Fin N) : Fin m ×ₗ ℕ :=
  toLex (f i, zlabel i.val)

private lemma tag_inj {N m : ℕ} (f : Fin N → Fin m) : Function.Injective (tag f) := by
  intro i j h
  exact Fin.ext <| zlabel_injective <| congrArg (fun z : Fin m ×ₗ ℕ => (ofLex z).2) h

private noncomputable def rankWord {N m : ℕ} (f : Fin N → Fin m) : Equiv.Perm (Fin N) :=
  (Tuple.sort (tag f)).symm

private lemma tag_sorted {N m : ℕ} (f : Fin N → Fin m) :
    StrictMono (fun i => tag f ((rankWord f).symm i)) := by
  exact (Tuple.monotone_sort (tag f)).strictMono_of_injective
    ((tag_inj f).comp (Tuple.sort (tag f)).injective)

private lemma rank_lt {N m : ℕ} (f : Fin N → Fin m) (i j : Fin N) :
    rankWord f i < rankWord f j ↔ tag f i < tag f j := by
  simpa using ((tag_sorted f).lt_iff_lt (a := rankWord f i) (b := rankWord f j)).symm

private lemma ranked_upDown {N m : ℕ} {f : Fin N → Fin m} (hf : Weak f) : IsUpDown (rankWord f) := by
  intro i j hj
  constructor
  · intro he
    apply (rank_lt f i j).2
    apply Prod.Lex.toLex_lt_toLex.mpr
    rcases ((hf i j hj).1 he).lt_or_eq with h|h
    · exact Or.inl h
    · exact Or.inr ⟨h, hj ▸ zlabel_even he⟩
  · intro ho
    apply (rank_lt f j i).2
    apply Prod.Lex.toLex_lt_toLex.mpr
    rcases ((hf i j hj).2 ho).lt_or_eq with h|h
    · exact Or.inl h
    · exact Or.inr ⟨h, hj ▸ zlabel_odd ho⟩

private def LabelSorted {N m : ℕ} (σ : Equiv.Perm (Fin N)) (g : Fin N → Fin m) : Prop :=
  StrictMono (fun i => toLex (g i, zlabel (σ.symm i).val))

private lemma weak_of_sorted {N m : ℕ} {σ : Equiv.Perm (Fin N)} (hσ : IsUpDown σ)
    {g : Fin N → Fin m} (hg : LabelSorted σ g) : Weak (g ∘ σ) := by
  have mono : Monotone g := by
    refine monotone_iff_forall_lt.mpr fun i j hij => ?_
    rcases Prod.Lex.toLex_lt_toLex.mp (hg hij) with hi | ⟨he,_⟩
    · exact hi.le
    · exact he.le
  intro i j h
  exact ⟨fun he => mono ((hσ i j h).1 he).le, fun ho => mono ((hσ i j h).2 ho).le⟩

private lemma rank_of_sorted {N m : ℕ} {σ : Equiv.Perm (Fin N)}
    {g : Fin N → Fin m} (hg : LabelSorted σ g) : rankWord (g ∘ σ) = σ := by
  have hs : StrictMono (tag (g ∘ σ) ∘ σ.symm) := by
    simpa [tag, Function.comp_def, LabelSorted] using hg
  have he : σ.symm = Tuple.sort (tag (g ∘ σ)) := Tuple.eq_sort_iff.mpr
    ⟨hs.monotone, fun i j h e => ((hs h).ne e).elim⟩
  exact congrArg Equiv.symm he.symm

private lemma fiber_ext {N m : ℕ}
    {v w : Σ σ : {σ : Equiv.Perm (Fin N) // IsUpDown σ}, {g : Fin N → Fin m // LabelSorted σ.1 g}}
    (hs : v.1.1 = w.1.1) (hg : v.2.1 = w.2.1) : v = w := by
  rcases v with ⟨⟨σ,hσ⟩,⟨g,hg'⟩⟩
  rcases w with ⟨⟨τ,hτ⟩,⟨f,hf'⟩⟩
  change σ = τ at hs
  change g = f at hg
  subst τ; subst f; rfl

/-- Sorting bijects weak alternating words with up-down permutations decorated by a sorted word. -/
private noncomputable def fiberEquiv (N m : ℕ) :
    {f : Fin N → Fin m // Weak f} ≃
      (Σ σ : {σ : Equiv.Perm (Fin N) // IsUpDown σ}, {g : Fin N → Fin m // LabelSorted σ.1 g}) where
  toFun f := ⟨⟨rankWord f.1, ranked_upDown f.2⟩, ⟨f.1 ∘ (rankWord f.1).symm, tag_sorted f.1⟩⟩
  invFun v := ⟨v.2.1 ∘ v.1.1, weak_of_sorted v.1.2 v.2.2⟩
  left_inv f := by ext i; simp
  right_inv := by
    rintro ⟨⟨σ,hσ⟩,⟨g,hg⟩⟩
    apply fiber_ext (rank_of_sorted hg)
    funext i
    change g (σ ((rankWord (g ∘ σ)).symm i)) = g i
    simp [rank_of_sorted hg]

private def desc {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) : Finset (Fin n) :=
  univ.filter fun i => zlabel (σ.symm i.succ).val < zlabel (σ.symm i.castSucc).val

private def descNat {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) : Finset ℕ :=
  (desc σ).map Fin.valEmbedding

private lemma mem_descNat {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) (i : Fin n) :
    i.val ∈ descNat σ ↔ zlabel (σ.symm i.succ).val < zlabel (σ.symm i.castSucc).val := by
  simp [descNat, desc, Fin.val_inj]

private lemma descNat_subset {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) : descNat σ ⊆ range n := by
  intro r hr
  obtain ⟨i,_,rfl⟩ := mem_map.mp hr
  exact mem_range.mpr i.isLt

private lemma bigReturns_eq {n : ℕ} (σ : Equiv.Perm (Fin (n+1))) (hσ : IsUpDown σ) :
    bigReturns σ = (descNat σ).card := by
  let nextPair : Fin n ↪ Fin (n+1) × Fin (n+1) :=
    ⟨fun i => (i.castSucc,i.succ), fun i j h => Fin.ext (congrArg (fun p => (p.1 : Fin (n+1)).val) h)⟩
  have heq : (univ.filter fun p : Fin (n+1) × Fin (n+1) => p.2.val = p.1.val+1 ∧
      (σ.symm p.2).val+1 < (σ.symm p.1).val) = (desc σ).map nextPair := by
    ext ⟨i,j⟩
    simp only [mem_filter, mem_univ, true_and, mem_map]
    constructor
    · rintro ⟨hij,hbig⟩
      have hj := j.isLt
      let r : Fin n := ⟨i.val,by omega⟩
      have he : r.castSucc = i := Fin.ext rfl
      have he' : r.succ = j := Fin.ext hij.symm
      refine ⟨r, ?_, Prod.ext he he'⟩
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      rw [he, he']
      exact (desc_iff_big hσ (by simpa using (show i < j from (Fin.lt_def.mpr (by omega))))).2 hbig
    · rintro ⟨r,hr,e⟩
      have e₁ : r.castSucc = i := congrArg Prod.fst e
      have e₂ : r.succ = j := congrArg Prod.snd e
      subst i; subst j
      refine ⟨rfl, ?_⟩
      apply (desc_iff_big hσ (by simp)).1
      exact (mem_filter.mp hr).2
  simp only [bigReturns, heq, descNat, card_map]

/-- Number of steps before position `k` at which equality of successive word values is allowed. -/
private def before (D : Finset ℕ) (k : ℕ) := ((range k).filter (· ∉ D)).card

private lemma before_le (D : Finset ℕ) (k : ℕ) : before D k ≤ k := by
  simpa [before] using (card_le_card (filter_subset (fun r => r ∉ D) (range k)))

private lemma before_mono (D : Finset ℕ) : Monotone (before D) := by
  intro i j hij
  exact card_le_card (filter_subset_filter _ (range_mono hij))

private lemma before_succ (D : Finset ℕ) (k : ℕ) :
    before D (k+1) = before D k + (if k ∈ D then 0 else 1) := by
  classical
  simp only [before, range_add_one, filter_insert]
  by_cases h : k ∈ D <;> simp [h]

private lemma before_last {n : ℕ} {D : Finset ℕ} (hD : D ⊆ range n) : before D n = n-D.card := by
  have he : (range n).filter (· ∉ D) = range n \ D := by ext; simp
  simp only [before, he, card_sdiff_of_subset hD, card_range]

private def Allowed {n m : ℕ} (D : Finset ℕ) (g : Fin (n+1) → Fin m) :=
  ∀ i : Fin n, (g i.castSucc).val + (if i.val ∈ D then 1 else 0) ≤ (g i.succ).val

private lemma sorted_iff_allowed {n m : ℕ} (σ : Equiv.Perm (Fin (n+1))) (g : Fin (n+1) → Fin m) :
    LabelSorted σ g ↔ Allowed (descNat σ) g := by
  rw [LabelSorted, Fin.strictMono_iff_lt_succ]
  have hne (i : Fin n) : zlabel (σ.symm i.castSucc).val ≠ zlabel (σ.symm i.succ).val := by
    intro e
    exact i.castSucc_lt_succ.ne <| σ.symm.injective <| Fin.ext (zlabel_injective e)
  constructor
  · intro h i
    have hc := Prod.Lex.toLex_lt_toLex.mp (h i)
    by_cases hd : i.val ∈ descNat σ
    · have hl := (mem_descNat σ i).1 hd
      simp only [hd, if_true]
      rcases hc with lt | ⟨_,lt⟩
      · exact lt
      · exact (hl.not_gt lt).elim
    · simp only [hd, if_false, Nat.add_zero]; exact Fin.le_def.mp (hc.elim (fun h => h.le) (fun h => h.1.le))
  · intro h i
    apply Prod.Lex.toLex_lt_toLex.mpr
    have hi := h i
    by_cases hd : i.val ∈ descNat σ
    · simp [hd] at hi; exact Or.inl (Fin.lt_def.mpr hi)
    · simp [hd] at hi
      rcases (Fin.le_def.mpr hi).lt_or_eq with l|e
      · exact Or.inl l
      · exact Or.inr ⟨e, lt_of_le_of_ne (le_of_not_gt (fun hl => hd ((mem_descNat σ i).2 hl))) (hne i)⟩

private def shifted {n m : ℕ} (D : Finset ℕ) (g : Fin (n+1) → Fin m)
    (i : Fin (n+1)) : Fin (m + before D n) :=
  ⟨(g i).val + before D i.val, Nat.add_lt_add_of_lt_of_le (g i).isLt (before_mono D (by omega))⟩

private lemma shifted_strict {n m : ℕ} {D : Finset ℕ} {g : Fin (n+1) → Fin m} (h : Allowed D g) :
    StrictMono (shifted D g) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  have he := h i
  change (g i.castSucc).val + before D i.val < (g i.succ).val + before D (i.val+1)
  rw [before_succ]; split_ifs at * <;> omega

private lemma index_le_strict {n k : ℕ} {e : Fin (n+1) → Fin k} (h : StrictMono e) (i : Fin (n+1)) :
    i.val ≤ (e i).val := by
  induction i using Fin.induction with
  | zero => exact Nat.zero_le _
  | succ i ih => exact Nat.succ_le_of_lt (ih.trans_lt (h i.castSucc_lt_succ))

private lemma subtract_step {n m : ℕ} (D : Finset ℕ) {e : Fin (n+1) → Fin (m + before D n)}
    (h : StrictMono e) (i : Fin n) :
    ((e i.castSucc).val - before D i.val) + (if i.val ∈ D then 1 else 0) ≤
      (e i.succ).val - before D (i.val+1) := by
  have hi : (e i.castSucc).val < (e i.succ).val := h i.castSucc_lt_succ
  have hp : before D i.val ≤ (e i.castSucc).val := (before_le D _).trans (index_le_strict h i.castSucc)
  rw [before_succ]; split_ifs <;> omega

private def unshifted {n m : ℕ} (D : Finset ℕ) (e : Fin (n+1) → Fin (m + before D n))
    (h : StrictMono e) (i : Fin (n+1)) : Fin m := by
  let u (r : Fin (n+1)) := (e r).val - before D r.val
  have mono : Monotone u := by
    rw [Fin.monotone_iff_le_succ]
    intro r
    have hr := subtract_step D h r
    change (e r.castSucc).val - before D r.val ≤ (e r.succ).val - before D (r.val+1)
    omega
  have hi := mono (Fin.le_last i)
  have hl := (e (Fin.last n)).isLt
  have hp : before D n ≤ (e (Fin.last n)).val := (before_le D n).trans (index_le_strict h (Fin.last n))
  refine ⟨u i, hi.trans_lt ?_⟩
  change (e (Fin.last n)).val - before D n < m
  omega

/-- Adding the number of optional steps to each entry turns the word into a strictly increasing tuple. -/
private def shiftEquiv (n m : ℕ) (D : Finset ℕ) :
    {g : Fin (n+1) → Fin m // Allowed D g} ≃
    {e : Fin (n+1) → Fin (m + before D n) // StrictMono e} where
  toFun g := ⟨shifted D g.val, shifted_strict g.property⟩
  invFun e := ⟨unshifted D e.val e.property, fun i => subtract_step D e.property i⟩
  left_inv g := by
    apply Subtype.ext; funext i; apply Fin.ext
    exact Nat.add_sub_cancel _ _
  right_inv e := by
    apply Subtype.ext; funext i; apply Fin.ext
    exact Nat.sub_add_cancel ((before_le D i.val).trans (index_le_strict e.property i))

private noncomputable def subsetsEquiv (N K : ℕ) :
    {e : Fin N → Fin K // StrictMono e} ≃ {s : Finset (Fin K) // s.card = N} where
  toFun e := ⟨univ.image e.val, by rw [card_image_of_injective _ e.property.injective]; simp⟩
  invFun s := ⟨s.val.orderEmbOfFin s.property, (s.val.orderEmbOfFin s.property).strictMono⟩
  left_inv e := by
    apply Subtype.ext
    symm
    apply orderEmbOfFin_unique _ (fun i => mem_image_of_mem e.val (mem_univ i)) e.property
  right_inv s := Subtype.ext (image_orderEmbOfFin_univ s.val s.property)

private lemma fiber_card (n m : ℕ) (σ : Equiv.Perm (Fin (n+1))) :
    Fintype.card {g : Fin (n+1) → Fin m // LabelSorted σ g} =
      (m + (n - (descNat σ).card)).choose (n+1) := by
  classical
  let e := (Equiv.subtypeEquivRight (fun g => sorted_iff_allowed σ g)).trans
    ((shiftEquiv n m (descNat σ)).trans (subsetsEquiv _ _))
  rw [Fintype.card_congr e]
  simp [before_last (descNat_subset σ)]

private lemma weak_card (n m : ℕ) :
    ((univ.filter (Weak (N := n+1) (m := m))).card : ℝ) =
      ∑ s : {σ : Equiv.Perm (Fin (n+1)) // IsUpDown σ},
        ((m + (n - (descNat s.val).card)).choose (n+1) : ℝ) := by
  classical
  have h := Fintype.card_congr (fiberEquiv (n+1) m)
  rw [Fintype.card_subtype, Fintype.card_sigma] at h
  simp only [fiber_card] at h
  exact_mod_cast h

private lemma big_card (n : ℕ) :
    ((univ.filter fun σ : Equiv.Perm (Fin (n+1)) => IsUpDown σ ∧ bigReturns σ = 3).card : ℝ) =
      ∑ s : {σ : Equiv.Perm (Fin (n+1)) // IsUpDown σ},
        if (descNat s.val).card = 3 then (1:ℝ) else 0 := by
  classical
  let e : {σ : Equiv.Perm (Fin (n+1)) // IsUpDown σ ∧ bigReturns σ = 3} ≃
      {s : {σ : Equiv.Perm (Fin (n+1)) // IsUpDown σ} // (descNat s.val).card = 3} :=
    { toFun := fun σ => ⟨⟨σ.val, σ.property.1⟩, (bigReturns_eq σ.val σ.property.1).symm.trans σ.property.2⟩
      invFun := fun s => ⟨s.val.val, s.val.property, (bigReturns_eq _ s.val.property).trans s.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := Fintype.card_congr e
  rw [Fintype.card_subtype, Fintype.card_subtype] at h
  rw [h, ← sum_filter]
  simp

private lemma choose_three_real (k : ℕ) :
    (k.choose 3 : ℝ) = (k:ℝ) * (k-1) * (k-2) / 6 := by
  by_cases hk : 2 ≤ k
  · have h := congrArg (fun z : ℕ => (z:ℝ)) (Nat.descFactorial_eq_factorial_mul_choose k 3)
    norm_num [Nat.descFactorial_succ, Nat.factorial, Nat.cast_sub (by omega : 1 ≤ k),
      Nat.cast_sub hk] at h
    linarith
  · have : k ≤ 1 := by omega
    interval_cases k <;> norm_num [Nat.choose]


/-- The alternating binomial combination extracts the terms with exactly three descents. -/
private lemma third_coefficient (n d : ℕ) (hd : d ≤ n) :
    (if d = 3 then (1:ℝ) else 0) =
      ((4 + (n-d)).choose (n+1) : ℝ) - ((n+2).choose 1 : ℝ) * ((3+(n-d)).choose (n+1) : ℝ) +
         ((n+2).choose 2 : ℝ) * ((2+(n-d)).choose (n+1) : ℝ) -
         ((n+2).choose 3 : ℝ) * ((1+(n-d)).choose (n+1) : ℝ) := by
  have cell (m : ℕ) : ((m + (n-d)).choose (n+1) : ℝ) =
      if d < m then ((n+1+(m-1-d)).choose (m-1-d) : ℝ) else 0 := by
    split_ifs with hm
    · have he : m+(n-d) = n+1+(m-1-d) := by omega
      rw [he, Nat.choose_symm_of_eq_add (a := n+1) (b := m-1-d) rfl]
    · rw [Nat.choose_eq_zero_of_lt (by omega : m + (n-d) < n+1), Nat.cast_zero]
  rw [cell 4, cell 3, cell 2, cell 1]
  by_cases h : d ≤ 3
  · interval_cases d <;> norm_num [Nat.cast_choose_two, choose_three_real] <;> ring
  · simp [show d ≠ 3 by omega, show ¬d < 4 by omega, show ¬d < 3 by omega,
      show ¬d < 2 by omega, show ¬d < 1 by omega]

private lemma coefficient_identity (n : ℕ) :
    ((univ.filter fun σ : Equiv.Perm (Fin (n+1)) => IsUpDown σ ∧ bigReturns σ = 3).card : ℝ) =
      ((univ.filter (Weak (N := n+1) (m := 4))).card : ℝ) -
      ((n+2).choose 1 : ℝ) * (univ.filter (Weak (N := n+1) (m := 3))).card +
      ((n+2).choose 2 : ℝ) * (univ.filter (Weak (N := n+1) (m := 2))).card -
      ((n+2).choose 3 : ℝ) * (univ.filter (Weak (N := n+1) (m := 1))).card := by
  rw [big_card, weak_card, weak_card, weak_card, weak_card]
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro σ _
  exact third_coefficient n _ (by simpa using card_le_card (descNat_subset σ.val))

end ZigzagCoefficient

theorem OMA.solution : OMA.R_oeis_a205493_R1.H2 := by
  intro n
  exact ZigzagCoefficient.coefficient_identity (n+4)
