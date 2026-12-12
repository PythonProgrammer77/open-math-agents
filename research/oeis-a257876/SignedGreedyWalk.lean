import Mathlib
import OMAStatements.S_oeis_a257876



/-! Reused state and step facts from @sunidhiashtekar, PR 220755, head
0531ee3e2c61a14abf98dc5e613eb761b91cef00, which credits @perturbedmuffin
and @JJYYY-JJY. The namespace and visibility expose just the needed facts. -/
namespace GreedyWalk.Known
open OMA.S_oeis_a257876 Finset
theorem step_spec (A : List ℕ) (D : List ℤ) :
    ∃ v e, step (A, D) = (v :: A, e :: D) ∧ v ∉ A ∧ e ∉ D ∧ 1 ≤ v ∧ e ≠ 0 := by
  unfold step
  simp only
  set x := A.getD 0 0
  set g := Nat.findGreatest (fun v => 1 ≤ v ∧ ((v : ℤ) - x) ∉ D ∧ v ∉ A) (x - 1) with hg
  by_cases hg0 : g ≠ 0
  · rw [if_pos hg0]
    have hP := Nat.findGreatest_of_ne_zero hg.symm hg0
    have hle : g ≤ x - 1 := Nat.findGreatest_le (x - 1)
    refine ⟨g, (g : ℤ) - x, rfl, hP.2.2, hP.2.1, hP.1, ?_⟩
    omega
  · rw [if_neg hg0]
    have hne : {h : ℕ | 0 < h ∧ (h : ℤ) ∉ D ∧ x + h ∉ A}.Nonempty := by
      refine ⟨A.sum + (D.map Int.natAbs).sum + 1, by omega, ?_, ?_⟩
      · intro hmem
        have h1 : Int.natAbs ((A.sum + (D.map Int.natAbs).sum + 1 : ℕ) : ℤ) ≤
            (D.map Int.natAbs).sum :=
          List.le_sum_of_mem (List.mem_map_of_mem hmem)
        rw [Int.natAbs_natCast] at h1
        omega
      · intro hmem
        have := List.le_sum_of_mem hmem
        omega
    have hs := Nat.sInf_mem hne
    set h := sInf {h : ℕ | 0 < h ∧ (h : ℤ) ∉ D ∧ x + h ∉ A}
    obtain ⟨hpos, hD, hA⟩ := hs
    refine ⟨x + h, (h : ℤ), rfl, hA, hD, by omega, by omega⟩

/-- The invariant: no repetitions, lengths `k + 1`, values `≥ 1` except the start, differences
nonzero except the start. -/

theorem inv (a1 : ℕ) (d1 : ℤ) (k : ℕ) :
    (state a1 d1 k).1.Nodup ∧ (state a1 d1 k).2.Nodup ∧ (state a1 d1 k).1.length = k + 1 ∧
      (state a1 d1 k).2.length = k + 1 ∧ (∀ v ∈ (state a1 d1 k).1, v = a1 ∨ 1 ≤ v) ∧
      (∀ e ∈ (state a1 d1 k).2, e = d1 ∨ e ≠ 0) := by
  induction k with
  | zero => simp [state]
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := ih
    obtain ⟨v, e, hs, hv, he, hv1, he0⟩ := step_spec (state a1 d1 k).1 (state a1 d1 k).2
    have hst : state a1 d1 (k + 1) = (v :: (state a1 d1 k).1, e :: (state a1 d1 k).2) := hs
    rw [hst]
    refine ⟨List.nodup_cons.mpr ⟨hv, h1⟩, List.nodup_cons.mpr ⟨he, h2⟩, ?_, ?_, ?_, ?_⟩
    · simp [h3]
    · simp [h4]
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inr hv1
      · exact h5 w hw
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inr he0
      · exact h6 w hw

theorem fst_rev_succ (a1 : ℕ) (d1 : ℤ) (k : ℕ) :
    ∃ v, (state a1 d1 (k + 1)).1.reverse = (state a1 d1 k).1.reverse ++ [v] := by
  obtain ⟨v, e, hs, -⟩ := step_spec (state a1 d1 k).1 (state a1 d1 k).2
  have hst : state a1 d1 (k + 1) = (v :: (state a1 d1 k).1, e :: (state a1 d1 k).2) := hs
  exact ⟨v, by rw [hst, List.reverse_cons]⟩

theorem snd_rev_succ (a1 : ℕ) (d1 : ℤ) (k : ℕ) :
    ∃ e, (state a1 d1 (k + 1)).2.reverse = (state a1 d1 k).2.reverse ++ [e] := by
  obtain ⟨v, e, hs, -⟩ := step_spec (state a1 d1 k).1 (state a1 d1 k).2
  have hst : state a1 d1 (k + 1) = (v :: (state a1 d1 k).1, e :: (state a1 d1 k).2) := hs
  exact ⟨e, by rw [hst, List.reverse_cons]⟩

theorem fst_getD_le (a1 : ℕ) (d1 : ℤ) (k K i : ℕ) (hk : k ≤ K) (h : i < k + 1) :
    (state a1 d1 K).1.reverse.getD i 0 = (state a1 d1 k).1.reverse.getD i 0 := by
  induction K with
  | zero =>
    have : k = 0 := by omega
    rw [this]
  | succ K ih =>
    rcases Nat.lt_or_ge K k with hK | hK
    · have : k = K + 1 := by omega
      rw [this]
    · obtain ⟨v, hv⟩ := fst_rev_succ a1 d1 K
      rw [hv, List.getD_append _ _ _ _
        (by rw [List.length_reverse, (inv a1 d1 K).2.2.1]; omega), ih hK]

theorem snd_getD_le (a1 : ℕ) (d1 : ℤ) (k K i : ℕ) (hk : k ≤ K) (h : i < k + 1) :
    (state a1 d1 K).2.reverse.getD i 0 = (state a1 d1 k).2.reverse.getD i 0 := by
  induction K with
  | zero =>
    have : k = 0 := by omega
    rw [this]
  | succ K ih =>
    rcases Nat.lt_or_ge K k with hK | hK
    · have : k = K + 1 := by omega
      rw [this]
    · obtain ⟨e, he⟩ := snd_rev_succ a1 d1 K
      rw [he, List.getD_append _ _ _ _
        (by rw [List.length_reverse, (inv a1 d1 K).2.2.2.1]; omega), ih hK]

theorem aSeq_eq (a1 : ℕ) (d1 : ℤ) (n K : ℕ) (hK : n ≤ K) :
    aSeq a1 d1 n = (state a1 d1 K).1.reverse.getD (n - 1) 0 := by
  unfold aSeq
  rw [fst_getD_le a1 d1 n K (n - 1) hK (by omega)]

theorem dSeq_eq (a1 : ℕ) (d1 : ℤ) (n K : ℕ) (hK : n ≤ K) :
    dSeq a1 d1 n = (state a1 d1 K).2.reverse.getD (n - 1) 0 := by
  unfold dSeq
  rw [snd_getD_le a1 d1 n K (n - 1) hK (by omega)]

theorem a_inj (a1 : ℕ) (d1 : ℤ) : Set.InjOn (aSeq a1 d1) {n : ℕ | 1 ≤ n} := by
  intro i hi j hj h
  simp only [Set.mem_ofPred_eq] at hi hj
  set K := max i j
  rw [aSeq_eq a1 d1 i K (by omega), aSeq_eq a1 d1 j K (by omega)] at h
  have hlen : (state a1 d1 K).1.reverse.length = K + 1 := by
    rw [List.length_reverse, (inv a1 d1 K).2.2.1]
  rw [List.getD_eq_getElem _ _ (by rw [hlen]; omega),
    List.getD_eq_getElem _ _ (by rw [hlen]; omega)] at h
  have := (List.Nodup.getElem_inj_iff (List.nodup_reverse.mpr (inv a1 d1 K).1)).mp h
  omega

theorem d_inj (a1 : ℕ) (d1 : ℤ) : Set.InjOn (dSeq a1 d1) {n : ℕ | 1 ≤ n} := by
  intro i hi j hj h
  simp only [Set.mem_ofPred_eq] at hi hj
  set K := max i j
  rw [dSeq_eq a1 d1 i K (by omega), dSeq_eq a1 d1 j K (by omega)] at h
  have hlen : (state a1 d1 K).2.reverse.length = K + 1 := by
    rw [List.length_reverse, (inv a1 d1 K).2.2.2.1]
  rw [List.getD_eq_getElem _ _ (by rw [hlen]; omega),
    List.getD_eq_getElem _ _ (by rw [hlen]; omega)] at h
  have := (List.Nodup.getElem_inj_iff (List.nodup_reverse.mpr (inv a1 d1 K).2.1)).mp h
  omega

theorem reverse_getD_last {α : Type} (l : List α) (d : α) (n : ℕ)
    (hlen : l.length = n + 1) : l.reverse.getD n d = l.getD 0 d := by
  cases l with
  | nil => simp at hlen
  | cons x t =>
    have ht : t.reverse.length = n := by
      simp only [List.length_reverse, List.length_cons] at *
      omega
    rw [List.reverse_cons, List.getD_append_right _ _ _ _ ht.le, ht, Nat.sub_self]
    simp

theorem aSeq_head (a1 : ℕ) (d1 : ℤ) (n : ℕ) :
    aSeq a1 d1 (n + 1) = (state a1 d1 n).1.getD 0 0 := by
  change (state a1 d1 (n + 1)).1.reverse.getD n 0 = _
  rw [fst_getD_le a1 d1 n (n + 1) n (by omega) (by omega),
    reverse_getD_last _ 0 n (inv a1 d1 n).2.2.1]

theorem dSeq_head (a1 : ℕ) (d1 : ℤ) (n : ℕ) :
    dSeq a1 d1 (n + 1) = (state a1 d1 n).2.getD 0 0 := by
  change (state a1 d1 (n + 1)).2.reverse.getD n 0 = _
  rw [snd_getD_le a1 d1 n (n + 1) n (by omega) (by omega),
    reverse_getD_last _ 0 n (inv a1 d1 n).2.2.2.1]

theorem a_index_of_mem (a1 : ℕ) (d1 : ℤ) (n : ℕ) {v : ℕ}
    (hv : v ∈ (state a1 d1 n).1) :
    ∃ k ≤ n, (state a1 d1 k).1.getD 0 0 = v := by
  rw [← List.mem_reverse, List.mem_iff_getElem] at hv
  obtain ⟨k, hk, hv⟩ := hv
  have hkn : k ≤ n := by
    rw [List.length_reverse, (inv a1 d1 n).2.2.1] at hk
    omega
  refine ⟨k, hkn, ?_⟩
  have hget : (state a1 d1 n).1.reverse.getD k 0 = v := by
    rw [List.getD_eq_getElem _ _ hk, hv]
  rwa [fst_getD_le a1 d1 k n k hkn (by omega),
    reverse_getD_last _ 0 k (inv a1 d1 k).2.2.1] at hget

theorem d_index_of_mem (a1 : ℕ) (d1 : ℤ) (n : ℕ) {z : ℤ}
    (hz : z ∈ (state a1 d1 n).2) :
    ∃ k ≤ n, (state a1 d1 k).2.getD 0 0 = z := by
  rw [← List.mem_reverse, List.mem_iff_getElem] at hz
  obtain ⟨k, hk, hz⟩ := hz
  have hkn : k ≤ n := by
    rw [List.length_reverse, (inv a1 d1 n).2.2.2.1] at hk
    omega
  refine ⟨k, hkn, ?_⟩
  have hget : (state a1 d1 n).2.reverse.getD k 0 = z := by
    rw [List.getD_eq_getElem _ _ hk, hz]
  rwa [snd_getD_le a1 d1 k n k hkn (by omega),
    reverse_getD_last _ 0 k (inv a1 d1 k).2.2.2.1] at hget

theorem step_difference (A : List ℕ) (D : List ℤ) :
    ((step (A, D)).1.getD 0 0 : ℤ) - A.getD 0 0 = (step (A, D)).2.getD 0 0 := by
  unfold step
  dsimp only
  split <;> simp

theorem signed_step_head (a1 : ℕ) (d1 : ℤ) (k : ℕ) :
    fwdDiff (1 : ℕ) (fun i => (aSeq a1 d1 (i + 1) : ℤ)) k = (state a1 d1 (k + 1)).2.getD 0 0 := by
  change (aSeq a1 d1 (k + 1 + 1) : ℤ) - aSeq a1 d1 (k + 1) = _
  rw [aSeq_head a1 d1 (k + 1), aSeq_head a1 d1 k]
  exact step_difference (state a1 d1 k).1 (state a1 d1 k).2

theorem step_up_le_of_available (A : List ℕ) (D : List ℤ) (h : ℕ)
    (hh : 0 < h) (hA : A.getD 0 0 + h ∉ A) (hD : (h : ℤ) ∉ D)
    (hu : 0 < (step (A, D)).2.getD 0 0) : (step (A, D)).2.getD 0 0 ≤ h := by
  unfold step at *
  dsimp only at *
  let x := A.getD 0 0
  let g := Nat.findGreatest (fun w => 1 ≤ w ∧ ((w : ℤ) - x) ∉ D ∧ w ∉ A) (x - 1)
  by_cases hg : g ≠ 0
  · rw [if_pos hg] at hu
    change 0 < (g : ℤ) - x at hu
    have hle : g ≤ x - 1 := Nat.findGreatest_le (x - 1)
    omega
  · rw [if_neg hg]
    have hle : sInf {k : ℕ | 0 < k ∧ (k : ℤ) ∉ D ∧ x + k ∉ A} ≤ h :=
      Nat.sInf_le ⟨hh, hD, hA⟩
    change ((sInf {k : ℕ | 0 < k ∧ (k : ℤ) ∉ D ∧ x + k ∉ A} : ℕ) : ℤ) ≤ h
    exact_mod_cast hle
end GreedyWalk.Known

/-! Reused negative coverage from @sunidhiashtekar PR 220755 with the sources acknowledged in Known.lean. -/
namespace GreedyWalk.Known
open OMA.S_oeis_a257876 Finset
theorem negative_coverage (a : ℕ → ℕ) (initial : ℤ)
    (ha : Function.Injective a) (hd : Function.Injective ((fwdDiff (1 : ℕ) (fun i => (a i : ℤ)))))
    (greedy_down : ∀ (n v : ℕ), 0 < v → v < a n →
      (∀ k ≤ n, a k ≠ v) → (∀ k < n, (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) k ≠ (v : ℤ) - a n) →
      initial ≠ (v : ℤ) - a n → (v : ℤ) - a n ≤ (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) n ∧ (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) n < 0)
    (greedy_up : ∀ (n h : ℕ), 0 < h → (∀ k ≤ n, a k ≠ a n + h) →
      (∀ k < n, (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) k ≠ (h : ℤ)) → initial ≠ (h : ℤ) →
      0 < (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) n → (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) n ≤ h)
    {r : ℕ} (hr : 0 < r) (hinit : initial ≠ -(r : ℤ)) :
    ∃ n, (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) n = -(r : ℤ) := by
  by_contra! hmissing
  have hfinite : {n | -(r : ℤ) ≤ (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) n ∧ (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) n < 0}.Finite := by
    refine ((Set.finite_Icc (-(r : ℤ)) (-1)).preimage hd.injOn).subset ?_
    intro n hn
    exact ⟨hn.1, by have := hn.2; omega⟩
  obtain ⟨N, hN⟩ := hfinite.bddAbove
  let M := max r ((Finset.range (N + 1)).sup a)
  have late_of_high {n : ℕ} (hn : M < a n) : N < n := by
    by_contra! hn'
    have hbound := Finset.le_sup (f := a) (Finset.mem_range.mpr (by omega : n < N + 1))
    exact (not_lt_of_ge (hbound.trans (le_max_right _ _))) hn
  have predecessor {n : ℕ} (hn : M < a n) : ∃ k < n, a k = a n - r := by
    by_contra! hpred
    have hm : r ≤ M := le_max_left _ _
    have hpos : 0 < a n - r := by omega
    have hlt : a n - r < a n := by omega
    have hcast : ((a n - r : ℕ) : ℤ) - a n = -(r : ℤ) := by omega
    have hne (k : ℕ) (hk : k ≤ n) : a k ≠ a n - r := by
      rcases hk.lt_or_eq with hk | rfl
      · exact hpred k hk
      · exact hlt.ne.symm
    have hstep := greedy_down n (a n - r) hpos hlt hne
      (fun k _ => hcast ▸ hmissing k) (hcast ▸ hinit)
    rw [hcast] at hstep
    exact (not_lt_of_ge (hN hstep)) (late_of_high hn)
  have fresh_multiple {n : ℕ} (hn : M < a n) :
      ∀ j k : ℕ, k ≤ n → a k ≠ a n + (j + 1) * r := by
    intro j
    induction j with
    | zero =>
      intro k hk heq
      rw [Nat.zero_add, one_mul] at heq
      have hhigh : M < a k := by omega
      obtain ⟨l, hl, hval⟩ := predecessor hhigh
      have he : a l = a n := by omega
      have := ha he
      omega
    | succ j ih =>
      intro k hk heq
      have hhigh : M < a k := heq ▸ hn.trans_le (Nat.le_add_right _ _)
      obtain ⟨l, hl, hval⟩ := predecessor hhigh
      apply ih l (hl.le.trans hk)
      rw [Nat.add_mul, one_mul] at heq
      omega
  have hsmall := (Set.finite_Iic M).preimage ha.injOn
  obtain ⟨L, hL⟩ := hsmall.bddAbove
  have high_of_late {n : ℕ} (hn : L < n) : M < a n := by
    by_contra! hmn
    exact (not_lt_of_ge (hL hmn)) hn
  let early := (Finset.range (L + 1)).sup fun n => ((fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) n).natAbs
  let factor := early + initial.natAbs + 2
  let H := factor * r
  have hfactor : factor = (early + initial.natAbs + 1) + 1 := rfl
  have hH : factor ≤ H := by
    dsimp only [H]
    calc
      factor = factor * 1 := (mul_one _).symm
      _ ≤ factor * r := Nat.mul_le_mul_left _ hr
  have hHpos : 0 < H := by
    dsimp only [factor] at hH
    omega
  have hfresh (n : ℕ) (hn : L < n) (k : ℕ) (hk : k ≤ n) : a k ≠ a n + H := by
    simpa only [H, hfactor] using fresh_multiple (high_of_late hn)
      (early + initial.natAbs + 1) k hk
  have hHunused (n : ℕ) : (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) n ≠ (H : ℤ) := by
    intro heq
    by_cases hn : n ≤ L
    · have hle := Finset.le_sup (f := fun k => ((fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) k).natAbs)
          (Finset.mem_range.mpr (by omega : n < L + 1))
      change ((fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) n).natAbs ≤ early at hle
      rw [heq, Int.natAbs_natCast] at hle
      dsimp only [factor] at hH
      omega
    · have hlate : L < n := by omega
      have hexact : a (n + 1) = a n + H := by

        change (a (n + 1) : ℤ) - a n = (H : ℤ) at heq
        omega
      have hnext : M < a (n + 1) := by have := high_of_late hlate; omega
      obtain ⟨u, hu, he⟩ := predecessor hnext
      have hHadd : H = (early + initial.natAbs + 1) * r + r := by
        change factor * r = _
        rw [hfactor, Nat.add_mul, one_mul]
      have huval : a u = a n + (early + initial.natAbs + 1) * r := by omega
      exact fresh_multiple (high_of_late hlate) (early + initial.natAbs) u (by omega) huval
  have hfinUp : {n | 0 < (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) n ∧ (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) n ≤ H}.Finite := by
    refine ((Set.finite_Icc (1 : ℤ) (H : ℤ)).preimage hd.injOn).subset ?_
    intro n hn
    exact ⟨by have := hn.1; omega, hn.2⟩
  obtain ⟨K, hK⟩ := hfinUp.bddAbove
  let S := max K L + 1
  have hdesc (n : ℕ) (hn : S ≤ n) : a (n + 1) < a n := by
    by_contra! hnot
    have he : a (n + 1) ≠ a n := by
      intro he
      have := ha he
      omega
    have hpos : 0 < (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) n := by change 0 < (a (n + 1) : ℤ) - a n; omega
    have hnL : L < n := by dsimp only [S] at hn; omega
    have hle := greedy_up n H hHpos (hfresh n hnL) (fun t _ => hHunused t) (by
      intro he
      have hcast := congrArg Int.natAbs he
      rw [Int.natAbs_natCast] at hcast
      omega) hpos
    have := hK ⟨hpos, hle⟩
    dsimp only [S] at hn
    omega
  have hbound (j : ℕ) : a (S + j) + j ≤ a S := by
    induction j with
    | zero => simp
    | succ j ih =>
      have ht : a (S + (j + 1)) < a (S + j) := by
        simpa only [Nat.add_assoc] using hdesc (S + j) (Nat.le_add_right S j)
      change a (S + (j + 1)) + (j + 1) ≤ a S
      omega
  have := hbound (a S + 1)
  omega

theorem step_down_bounds (A : List ℕ) (D : List ℤ) (v : ℕ)
    (hv : 0 < v) (hlt : v < A.getD 0 0) (hA : v ∉ A) (hD : (v : ℤ) - A.getD 0 0 ∉ D) :
    (v : ℤ) - A.getD 0 0 ≤ (step (A, D)).2.getD 0 0 ∧
    (step (A, D)).2.getD 0 0 < 0 := by
  unfold step
  dsimp only
  let x := A.getD 0 0
  let g := Nat.findGreatest (fun w => 1 ≤ w ∧ ((w : ℤ) - x) ∉ D ∧ w ∉ A) (x - 1)
  have hlt' : v ≤ x - 1 := by change v < x at hlt; omega
  have hg : v ≤ g := Nat.le_findGreatest hlt' ⟨hv, hD, hA⟩
  have hg0 : g ≠ 0 := by omega
  have hle : g ≤ x - 1 := Nat.findGreatest_le (x - 1)
  rw [if_pos hg0]
  change (v : ℤ) - x ≤ (g : ℤ) - x ∧ (g : ℤ) - x < 0
  omega

/-- All negative labels occur in the exact sequence for every start. -/
theorem rule_one_negative_coverage (a1 : ℕ) (d1 : ℤ) {r : ℕ} (hr : 0 < r) :
    ∃ n, 1 ≤ n ∧ dSeq a1 d1 n = -(r : ℤ) := by
  by_cases hinit : d1 = -(r : ℤ)
  · exact ⟨1, by omega, (dSeq_head a1 d1 0).trans hinit⟩
  let a := fun n => aSeq a1 d1 (n + 1)
  have hdifference (i : ℕ) : (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) i = dSeq a1 d1 (i + 1 + 1) :=
    (signed_step_head a1 d1 i).trans (dSeq_head a1 d1 (i + 1)).symm
  have ha : Function.Injective a := by
    intro i j he
    have hh := a_inj a1 d1 (show 1 ≤ i + 1 by omega) (show 1 ≤ j + 1 by omega) he
    omega
  have hd : Function.Injective ((fwdDiff (1 : ℕ) (fun i => (a i : ℤ)))) := by
    intro i j he
    rw [hdifference, hdifference] at he
    have hh := d_inj a1 d1 (show 1 ≤ i + 1 + 1 by omega) (show 1 ≤ j + 1 + 1 by omega) he
    omega
  have hnotD {i : ℕ} {z : ℤ} (hprev : ∀ k < i, (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) k ≠ z) (hinit : d1 ≠ z) :
      z ∉ (state a1 d1 i).2 := by
    intro hm
    obtain ⟨k, hk, he⟩ := d_index_of_mem a1 d1 i hm
    cases k with
    | zero => exact hinit he
    | succ j => exact hprev j (by omega) ((signed_step_head a1 d1 j).trans he)
  have down (i v : ℕ) (hv : 0 < v) (hlt : v < a i) (hf : ∀ k ≤ i, a k ≠ v)
      (hprev : ∀ k < i, (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) k ≠ (v : ℤ) - a i) (hs : d1 ≠ (v : ℤ) - a i) :
      (v : ℤ) - a i ≤ (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) i ∧ (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) i < 0 := by
    have hahead : a i = (state a1 d1 i).1.getD 0 0 := aSeq_head a1 d1 i
    rw [hahead] at hlt hprev hs ⊢
    rw [signed_step_head]
    apply step_down_bounds _ _ v hv hlt _ (hnotD hprev hs)
    intro hmem
    obtain ⟨k, hk, he⟩ := a_index_of_mem a1 d1 i hmem
    exact hf k hk ((aSeq_head a1 d1 k).trans he)
  have up (i h : ℕ) (hh : 0 < h) (hf : ∀ k ≤ i, a k ≠ a i + h)
      (hprev : ∀ k < i, (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) k ≠ (h : ℤ)) (hs : d1 ≠ (h : ℤ))
      (hp : 0 < (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) i) : (fwdDiff (1 : ℕ) (fun i => (a i : ℤ))) i ≤ h := by
    rw [signed_step_head]
    apply step_up_le_of_available _ _ h hh _ (hnotD hprev hs) ((signed_step_head a1 d1 i) ▸ hp)
    intro hmem
    obtain ⟨k, hk, he⟩ := a_index_of_mem a1 d1 i hmem
    exact hf k hk ((aSeq_head a1 d1 k).trans (he.trans
      (congrArg (fun n : ℕ => n + h) (aSeq_head a1 d1 i).symm)))
  obtain ⟨i, hi⟩ := negative_coverage a d1 ha hd down up hr hinit
  exact ⟨i + 1 + 1, by omega, (hdifference i).symm.trans hi⟩


end GreedyWalk.Known


namespace GreedyWalk
open OMA.S_oeis_a257876
/-- At an ascent, every still-missing smaller vertex was blocked by its negative step. -/
theorem ascent_blocks {A : List ℕ} {D : List ℤ} {m : ℕ}
    (positive : 0 < m) (lt : m < A.getD 0 0) (absent : m ∉ A)
    (ascends : A.getD 0 0 < (step (A,D)).1.getD 0 0) :
    (m:ℤ) - A.getD 0 0 ∈ D := by
  classical
  let x := A.getD 0 0
  let P := fun v : ℕ => 1 ≤ v ∧ (v:ℤ)-x ∉ D ∧ v ∉ A
  let g := Nat.findGreatest P (x-1)
  by_contra missing
  have mg : m ≤ g := Nat.le_findGreatest (by dsimp [x]; omega) ⟨positive,missing,absent⟩
  have ng : g≠0 := by omega
  have gx : g≤x-1 := Nat.findGreatest_le _
  have out : (step (A,D)).1.getD 0 0=g := by
    unfold step
    dsimp only
    split
    · rfl
    · rename_i no
      exact (no ng).elim
  rw [out] at ascends
  change x<g at ascends
  omega

/-- Summing over distinct ascent origins charges distinct negative increments.
The result retains their lengths, rather than only counting them. -/
theorem weighted_charge {S D : Finset ℕ} {m : ℕ}
    (lt : ∀ x∈S, m<x) (blocked : ∀ x∈S, x-m∈D) :
    (∑ x ∈ S, (x-m)) ≤ ∑ d ∈ D, d := by
  classical
  have sub : S.image (fun x=>x-m) ⊆ D := by
    intro y hy
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
    exact blocked x hx
  have inj : Set.InjOn (fun x : ℕ=>x-m) (S:Set ℕ) := by
    intro x hx y hy eq
    have := lt x hx
    have := lt y hy
    change x-m=y-m at eq
    omega
  have h := Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => Nat.zero_le i)
  simpa [Finset.sum_image inj] using h

#print axioms ascent_blocks
#print axioms weighted_charge
end GreedyWalk

namespace GreedyWalk
open OMA.S_oeis_a257876
private theorem mono_step (s : List ℕ × List ℤ) :
    (∀ x∈s.1, x∈(step s).1) ∧ (∀ d∈s.2, d∈(step s).2) := by
  unfold step
  dsimp only
  split <;> exact ⟨fun _ h => List.mem_cons_of_mem _ h,fun _ h => List.mem_cons_of_mem _ h⟩

noncomputable def origins (a : ℕ) (d : ℤ) : ℕ → Finset ℕ
  | 0 => ∅
  | k+1 =>
    let s := state a d k
    if s.1.getD 0 0 < (step s).1.getD 0 0 then
      insert (s.1.getD 0 0) (origins a d k) else origins a d k

theorem blocked_in_history {a k m x : ℕ} {d : ℤ} (pos : 0 < m)
    (absent : m∉(state a d k).1) (hx : x∈origins a d k) (lt : m < x) :
    (m:ℤ)-x ∈ (state a d k).2 := by
  induction k with
  | zero => simp [origins] at hx
  | succ k ih =>
    let s := state a d k
    have grow := mono_step s
    have before : m∉s.1 := fun h => absent (grow.1 _ h)
    change (m:ℤ)-x∈(step s).2
    apply grow.2
    unfold origins at hx
    change x∈(if s.1.getD 0 0 < (step s).1.getD 0 0 then
      insert (s.1.getD 0 0) (origins a d k) else origins a d k) at hx
    split at hx
    · rename_i up
      rcases Finset.mem_insert.mp hx with eq|old
      · subst x
        exact ascent_blocks pos lt before up
      · exact ih before old
    · exact ih before hx

def negSizes (D : List ℤ) : Finset ℕ := (D.map fun e => (-e).toNat).toFinset

theorem missing_vertex_certificate {a k m : ℕ} {d : ℤ} (pos : 0 < m)
    (absent : m∉(state a d k).1) :
    (∑ x ∈ origins a d k, x) ≤ (origins a d k).card*m +
       ∑ v ∈ negSizes (state a d k).2, v := by
  classical
  let S := origins a d k
  let D := negSizes (state a d k).2
  let B := S.filter (fun x=>m < x)
  have bound : (∑ x ∈ B, (x-m)) ≤ ∑ v ∈ D, v := by
    apply weighted_charge
    · intro x hx; exact (Finset.mem_filter.mp hx).2
    · intro x hx
      obtain ⟨inS,less⟩:=Finset.mem_filter.mp hx
      have mem := blocked_in_history pos absent inS less
      change x-m∈((state a d k).2.map fun e => (-e).toNat).toFinset
      rw [List.mem_toFinset,List.mem_map]
      exact ⟨(m:ℤ)-x,mem,by omega⟩
  have splitSum : (∑ x ∈ S, (x-m)) = ∑ x ∈ B, (x-m) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x hx no
    have : ¬ m < x := fun h=>no (Finset.mem_filter.mpr ⟨hx,h⟩)
    omega
  calc
    _ ≤ ∑ x ∈ S, (m+(x-m)) := Finset.sum_le_sum (fun x _ => by omega)
    _ = S.card*m + ∑ x ∈ B, (x-m) := by rw [Finset.sum_add_distrib,splitSum]; simp
    _ ≤ _ := Nat.add_le_add_left bound _

#print axioms blocked_in_history
#print axioms missing_vertex_certificate
end GreedyWalk

namespace GreedyWalk
open OMA.S_oeis_a257876 Known

noncomputable abbrev path (a : ℕ) (d : ℤ) (i : ℕ) := aSeq a d (i+1)

theorem late_down_multiple (a : ℕ) (d : ℤ) (N H : ℕ) (pos : 0 < H) :
    ∃ i ≥ N, ∃ q > 0, path a d i=path a d (i+1)+q*H := by
  let B := (Finset.range (N+3)).sup (fun i=> (dSeq a d i).natAbs)
  let q := B+1
  have qpos : 0 < q := by dsimp [q]; omega
  have mult := Nat.le_mul_of_pos_right q pos
  obtain ⟨n,hn,v⟩ := rule_one_negative_coverage a d (Nat.mul_pos qpos pos)
  have late : N+2<n := by
    by_contra! small
    have bnd : (dSeq a d n).natAbs ≤ B := Finset.le_sup (f:=fun i=>(dSeq a d i).natAbs)
      (Finset.mem_range.mpr (by omega : n<N+3))
    rw [v] at bnd
    simp only [Int.natAbs_neg,Int.natAbs_natCast] at bnd
    dsimp [q] at mult bnd
    omega
  let i := n-2
  have idx : i+1+1=n := by dsimp [i]; omega
  have eq := (signed_step_head a d i).trans (dSeq_head a d (i+1)).symm
  change (path a d (i+1):ℤ)-path a d i=dSeq a d (i+1+1) at eq
  rw [idx,v] at eq
  refine ⟨i,by dsimp [i]; omega,q,qpos,?_⟩
  omega

/-- At arbitrarily late times, adding a fixed H leads to a value which
will never occur later in the walk. If the positions form a permutation,
that value has already been visited at each such time. -/
theorem no_eventual_order (a : ℕ) (d : ℤ) (N H : ℕ) (pos : 0 < H) :
    ∃ n ≥ N, ∀ j>n, path a d j ≠ path a d n+H := by
  by_contra! ordered
  obtain ⟨i,hi,q,hq,drop⟩ := late_down_multiple a d N H pos
  have climb (t : ℕ) : ∃ j ≥ i+1, path a d j=path a d (i+1)+t*H := by
    induction t with
    | zero => exact ⟨i+1,le_rfl,by simp⟩
    | succ t ih =>
      obtain ⟨k,hk,old⟩ := ih
      obtain ⟨j,hj,next⟩ := ordered k (by omega)
      exact ⟨j,by omega,by rw [next,old,Nat.succ_mul]; omega⟩
  obtain ⟨j,hj,hit⟩ := climb q
  have collide : path a d j=path a d i := hit.trans drop.symm
  have idx := a_inj a d (show 1 ≤ j+1 by omega) (show 1 ≤ i+1 by omega) collide
  omega

/-- A trajectory cannot have an affine progression on each time residue,
even after deleting an arbitrary finite prefix. B bounds the finitely
many slopes of a proposed affine description. -/
theorem no_affine_phases (a : ℕ) (d : ℤ) (N L B : ℕ) (len : 0<L) :
    ¬ (∀ n≥N, ∃ s, 0<s ∧ s≤B ∧ ∀ k, path a d (n+k*L)=path a d n+k*s) := by
  intro phases
  let H:=B.factorial
  obtain ⟨n,hn,none⟩:=no_eventual_order a d N H (Nat.factorial_pos _)
  obtain ⟨s,sp,small,f⟩:=phases n hn
  obtain ⟨k,hk⟩:=Nat.dvd_factorial sp small
  change H=s*k at hk
  have kp : 0<k := by
    by_contra! h
    have : k=0 := by omega
    have zero : H=0 := by rw [hk,this,Nat.mul_zero]
    exact (Nat.factorial_ne_zero B) zero
  exact none (n+k*L) (by have := Nat.mul_pos kp len; omega)
    (by rw [f,hk,Nat.mul_comm k s])

#print axioms late_down_multiple
#print axioms no_eventual_order
#print axioms no_affine_phases
end GreedyWalk

namespace GreedyWalk
open Finset

theorem packed_sum (S : Finset ℕ) (pos : ∀ x∈S, 0<x) :
    S.card*(S.card+1) ≤ 2*∑ x∈S,x := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert x S top ih =>
    have fresh : x∉S := fun hx => (lt_irrefl x) (top x hx)
    have hp : 0<x := pos x (Finset.mem_insert_self _ _)
    have pp : ∀ y∈S, 0<y := fun y hy=> pos y (Finset.mem_insert_of_mem hy)
    have sub : S ⊆ Finset.Ico 1 x := fun y hy=> Finset.mem_Ico.mpr ⟨pp y hy,top y hy⟩
    have c := Finset.card_le_card sub
    rw [Nat.card_Ico] at c
    have v := ih pp
    rw [Finset.card_insert_of_notMem fresh,Finset.sum_insert fresh]
    nlinarith [show S.card+1≤x by omega]

theorem spread_sum (S : Finset ℕ) (C : ℕ)
    (ranks : ∀ x∈S, 2*(S.filter (·≤x)).card ≤ x+2*C) :
    S.card*(S.card+1) ≤ (∑ x∈S,x) + 2*C*S.card := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert x S top ih =>
    have fresh : x∉S := fun hx => (lt_irrefl x) (top x hx)
    have mx := ranks x (Finset.mem_insert_self _ _)
    have same : (insert x S).filter (·≤x)=insert x S := by
      apply Finset.filter_true_of_mem
      intro y hy
      rcases Finset.mem_insert.mp hy with eq|hs
      · omega
      · exact (top y hs).le
    rw [same,Finset.card_insert_of_notMem fresh] at mx
    have sub (y : ℕ) (hy : y∈S) := ranks y (Finset.mem_insert_of_mem hy)
    have old := ih (fun y hy => (Nat.mul_le_mul_left 2 (Finset.card_le_card
      (show S.filter (·≤y) ⊆ (insert x S).filter (·≤y) from
        Finset.filter_subset_filter _ (Finset.subset_insert _ _)))).trans (sub y hy))
    rw [Finset.card_insert_of_notMem fresh,Finset.sum_insert fresh]
    nlinarith

/-- Descent origins have distinct positive destinations and distinct positive drops.
Additional unused destinations compensate for a finite excess of non-descent origins
in the prefix count. The two signs of a step are allowed to have equal magnitudes. -/
theorem descent_mass (D W : Finset ℕ) (s : ℕ→ℕ)
    (pos : ∀ x∈D, 0<s x ∧ s x<x) (wp : ∀ w∈W, 0<w)
    (hi : Set.InjOn s (D:Set ℕ)) (hd : Set.InjOn (fun x=>x-s x) (D:Set ℕ))
    (apart : Disjoint (D.image s) W) :
    (D.card+W.card)*(D.card+W.card+1) + D.card*(D.card+1) ≤
      2*(∑ x∈D,x)+2*(∑ w∈W,w) := by
  have p := packed_sum (D.image s ∪ W) (by
    intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp h; exact (pos y hy).1
    · exact wp x h)
  have q := packed_sum (D.image fun x=>x-s x) (by
    intro x hx
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hx
    exact Nat.sub_pos_of_lt (pos y hy).2)
  rw [Finset.card_union_of_disjoint apart,Finset.card_image_of_injOn hi,
    Finset.sum_union apart,Finset.sum_image hi] at p
  rw [Finset.card_image_of_injOn hd,Finset.sum_image hd] at q
  have total : (∑ x∈D,s x)+(∑ x∈D,(x-s x))=∑ x∈D,x := by
    rw [←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun x hx=> Nat.add_sub_of_le (pos x hx).2.le)
  omega

#print axioms packed_sum
#print axioms spread_sum
#print axioms descent_mass
end GreedyWalk

namespace GreedyWalk
open Finset

private theorem prefix_sum (n : ℕ) : 2*(∑ x∈Finset.Icc 1 n,x)=n*(n+1) := by
  have I : Finset.Icc 1 n=(Finset.range (n+1)).erase 0 := by
    ext x; simp; omega
  have zero : 0∈Finset.range (n+1) := by simp
  have eq := Finset.sum_erase_add (Finset.range (n+1)) (fun x : ℕ=>x) zero
  rw [I]
  simp only [Nat.add_zero] at eq
  rw [eq,Nat.mul_comm 2,Finset.sum_range_id_mul_two]
  simp [Nat.mul_comm]

private theorem incompatible (p q x c e a b : ℤ) (c0 : 0≤c)
    (card : p+q=x) (splitSum : 2*(a+b)=x*(x+1))
    (ps : p*(p+1)≤a+2*c*p) (ds : (q+2*c)*(q+2*c+1)+q*(q+1)≤2*b+2*e)
    (rank : 2*p≤x+2*c) (large : 8*c*c+2*e<x) : False := by
  subst x
  nlinarith [sq_nonneg (p-q),mul_nonneg c0 (show 0 ≤ q+2*c-p by omega)]

/-- Signed extension of the ascent-counting lemma of Floros. The range of the
destinations of downward steps leaves arbitrarily many positive values unused.
This is automatic when an injective walk also has infinitely many ascents. -/
theorem signed_excess (Down : ℕ→Prop) [DecidablePred Down] (s : ℕ→ℕ)
    (positive_drop : ∀ x, Down x → 0<s x ∧ s x < x)
    (inj : Set.InjOn s {x | Down x})
    (drop_inj : Set.InjOn (fun x=>x-s x) {x | Down x})
    (spare : ∀ k, ∃ W : Finset ℕ, W.card=k ∧
      (∀ w∈W, 0<w) ∧ ∀ x, Down x → s x∉W) (C : ℕ) :
    ∃ X, X+2*C < 2*((Finset.Icc 1 X).filter (fun x=>¬Down x)).card := by
  classical
  by_contra! ranks
  obtain ⟨W,wk,wp,free⟩:=spare (2*C)
  let E:=∑ w∈W,w
  let X:=8*C*C+2*E+1
  let I:=Finset.Icc 1 X
  let D:=I.filter Down
  let P:=I.filter (fun x=>¬Down x)
  have inc : ∀ x∈D, Down x := fun x hx=>(Finset.mem_filter.mp hx).2
  have gap : Disjoint (D.image s) W := by
    rw [Finset.disjoint_left]
    intro t ht
    obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp ht
    exact free u (inc u hu)
  have down := descent_mass D W s (fun x hx=>positive_drop x (inc x hx)) wp
    (inj.mono inc) (drop_inj.mono inc) gap
  rw [wk] at down
  have up := spread_sum P C (by
    intro t ht
    have sub : P.filter (·≤t) ⊆ (Finset.Icc 1 t).filter (fun x=>¬Down x) := by
      intro z hz
      obtain ⟨inP,le⟩:=Finset.mem_filter.mp hz
      obtain ⟨inI,out⟩:=Finset.mem_filter.mp inP
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp inI).1,le⟩,out⟩
    exact (Nat.mul_le_mul_left 2 (Finset.card_le_card sub)).trans (ranks t))
  have count : P.card+D.card=X := by
    rw [Nat.add_comm]
    change (I.filter Down).card+(I.filter (fun x=>¬Down x)).card=X
    rw [Finset.card_filter_add_card_filter_not]
    simp [I]
  have area : 2*((∑ x∈P,x)+(∑ x∈D,x))=X*(X+1) := by
    rw [Nat.add_comm (∑ x∈P,x)]
    change 2*((∑ x∈I.filter Down,x)+(∑ x∈I.filter (fun x=>¬Down x),x))=_
    rw [Finset.sum_filter_add_sum_filter_not]
    exact prefix_sum X
  let A : ℕ := ∑ x∈P,x
  let B : ℕ := ∑ x∈D,x
  change 2*(A+B)=X*(X+1) at area
  change P.card*(P.card+1)≤A+2*C*P.card at up
  change (D.card+2*C)*(D.card+2*C+1)+D.card*(D.card+1)≤2*B+2*E at down
  apply incompatible P.card D.card X C E (A:ℤ) (B:ℤ) (by positivity)
  · exact_mod_cast count
  · exact_mod_cast area
  · exact_mod_cast up
  · exact_mod_cast down
  · exact_mod_cast ranks X
  · exact_mod_cast (show 8*C*C+2*E<X by dsimp [X]; omega)

#print axioms signed_excess
end GreedyWalk

namespace GreedyWalk
open Finset

/-- No fixed translate pairs every sufficiently large non-descent with a
descent. Together with the two-sign greedy pairing this rules out a
simultaneously missing pair of signed differences in a vertex-minimum
greedy permutation. -/
theorem no_translated_pairing (Down : ℕ→Prop) [DecidablePred Down] (s : ℕ→ℕ)
    (positive_drop : ∀ x, Down x → 0<s x ∧ s x<x)
    (inj : Set.InjOn s {x | Down x})
    (drop_inj : Set.InjOn (fun x=>x-s x) {x | Down x})
    (spare : ∀ k, ∃ W : Finset ℕ, W.card=k ∧
      (∀ w∈W, 0<w) ∧ ∀ x, Down x → s x∉W)
    (L h : ℕ) : ∃ x≥L, ¬Down x ∧ ¬Down (x+h) := by
  classical
  by_contra! pair
  obtain ⟨X,hX⟩:=signed_excess Down s positive_drop inj drop_inj spare (L+h+1)
  let P := (Finset.Icc 1 X).filter (fun x=>¬Down x)
  let T:=P.filter (fun x=>L≤x)
  let f:=fun x : ℕ=>x+h
  have ft : Set.InjOn f (T:Set ℕ) := by
    intro x _ y _ e
    change x+h=y+h at e
    omega
  have dist : Disjoint T (T.image f) := by
    rw [Finset.disjoint_left]
    intro y ht hy
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
    obtain ⟨xp,xlo⟩:=Finset.mem_filter.mp hx
    have nx := (Finset.mem_filter.mp xp).2
    have ny := (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
    exact ny (pair x xlo nx)
  have sub : T ∪ T.image f ⊆ Finset.Icc 1 (X+h) := by
    intro x hx
    have bounds {y : ℕ} (hy : y∈T) : 1≤y ∧ y≤X :=
      Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).1
    rcases Finset.mem_union.mp hx with hin|hin
    · have := bounds hin; apply Finset.mem_Icc.mpr; omega
    · obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hin
      have := bounds hz; apply Finset.mem_Icc.mpr; dsimp [f]; omega
  have size:=Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dist,Finset.card_image_of_injOn ft,Nat.card_Icc] at size
  have rest : (P.filter (fun x=>¬L≤x)).card≤L := by
    have hsub : P.filter (fun x=>¬L≤x) ⊆ Finset.range L := by
      intro x hx; exact Finset.mem_range.mpr (lt_of_not_ge (Finset.mem_filter.mp hx).2)
    simpa using Finset.card_le_card hsub
  have count := Finset.card_filter_add_card_filter_not (s:=P) (fun x=>L≤x)
  change T.card+(P.filter (fun x=>¬L≤x)).card=P.card at count
  change X+2*(L+h+1)<2*P.card at hX
  omega

#print axioms no_translated_pairing
end GreedyWalk
