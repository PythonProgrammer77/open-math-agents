import Mathlib

/-!
# Hardin’s canonical lower triangular arrays

The matching condition, numbers of labeled and canonical colorings,
all-palette finite-difference law and the four-color conjectures.
-/

namespace TriangleArrays

/-- The lower triangle of an m by m array. -/
abbrev Cell (m : ℕ) := {p : Fin m × Fin m // p.2 ≤ p.1}

def neighbors {m : ℕ} (u v : Cell m) : Prop :=
  Nat.dist u.val.1.val v.val.1.val + Nat.dist u.val.2.val v.val.2.val = 1

/-- The local matching condition on an array with any palette. -/
def rawValid {A : Type*} {m : ℕ} (w : Cell m → A) : Prop :=
  ∀ u, Nat.card {v : Cell m // neighbors u v ∧ w u ≠ w v} ≤ 1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b289c1faaf62c82e7db49c2b0b9787a073bfbdeb/proofs/oeis-a194772.lean (via LTS Wiki)
lemma rawValid_iff {A : Type*} {m : ℕ} (w : Cell m → A) :
    rawValid w ↔
      ∀ u v₁ v₂ : Cell m, neighbors u v₁ → w u ≠ w v₁ →
        neighbors u v₂ → w u ≠ w v₂ → v₁ = v₂ := by
  unfold rawValid
  constructor
  · intro h u v₁ v₂ hn1 hd1 hn2 hd2
    have hcard := h u
    have hsub : Subsingleton {v : Cell m // neighbors u v ∧ w u ≠ w v} := by
      have : Fintype {v : Cell m // neighbors u v ∧ w u ≠ w v} := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Fintype.card_le_one_iff_subsingleton] at hcard
      exact hcard
    exact congrArg Subtype.val
      (hsub.elim ⟨v₁, hn1, hd1⟩ ⟨v₂, hn2, hd2⟩)
  · intro h u
    have : Fintype {v : Cell m // neighbors u v ∧ w u ≠ w v} := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_le_one_iff]
    rintro ⟨v₁, hn1, hd1⟩ ⟨v₂, hn2, hd2⟩
    exact Subtype.ext (h u v₁ v₂ hn1 hd1 hn2 hd2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b289c1faaf62c82e7db49c2b0b9787a073bfbdeb/proofs/oeis-a194772.lean (via LTS Wiki)
def cellIdx {m : ℕ} (u : Cell m) : ℕ :=
  m * u.val.1.val + u.val.2.val

lemma cellIdx_injective {m : ℕ} : Function.Injective (@cellIdx m) := by
  intro u v h
  dsimp [cellIdx] at h
  have hu2 := u.val.2.isLt
  have hv2 := v.val.2.isLt
  have h1 : u.val.1.val = v.val.1.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
  have h2 : u.val.2.val = v.val.2.val := by rw [h1] at h; omega
  exact Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2))

def topCell {m : ℕ} (hm : 0 < m) : Cell m :=
  ⟨(⟨0, hm⟩, ⟨0, hm⟩), le_rfl⟩

/-- The side has L+1 cells along each leg. All q colors are available. -/
noncomputable def rawCount (L q : ℕ) := Nat.card {w : Cell (L+1) → Fin q // rawValid w}

end TriangleArrays

namespace TriangleArrays

variable {q : ℕ}

/-! The three-color seam equivalence of the project proof of A194772, adapted
to all cyclic palettes. The source links identify the earlier geometric argument. -/

/-- No two adjacent indices in `Fin N` are simultaneously nonzero. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b289c1faaf62c82e7db49c2b0b9787a073bfbdeb/proofs/oeis-a194772.lean (via LTS Wiki)
def NoAdj {N : ℕ} (d : Fin N → Fin (q+1)) : Prop :=
  ∀ i j : Fin N, i.val + 1 = j.val → d i ≠ 0 → d j = 0

/-- Valid pair of vertical-step (`dH`) and horizontal-step (`dV`) difference vectors. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b289c1faaf62c82e7db49c2b0b9787a073bfbdeb/proofs/oeis-a194772.lean (via LTS Wiki)
def GoodPair {N : ℕ} (dH dV : Fin N → Fin (q+1)) : Prop :=
  NoAdj dH ∧ NoAdj dV ∧ ∀ i j : Fin N, dH i ≠ 0 → dV j ≠ 0 → i.val < j.val

/-- Evaluate the coloring determined by `(c0, dH, dV)`. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b289c1faaf62c82e7db49c2b0b9787a073bfbdeb/proofs/oeis-a194772.lean (via LTS Wiki)
def decode {m : ℕ} (c0 : Fin (q+1)) (dH dV : Fin (m - 1) → Fin (q+1)) (u : Cell m) : Fin (q+1) :=
  c0 +
    (∑ i : Fin (m - 1), if i.val < u.val.1.val then dH i else 0) +
    (∑ j : Fin (m - 1), if j.val < u.val.2.val then dV j else 0)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b289c1faaf62c82e7db49c2b0b9787a073bfbdeb/proofs/oeis-a194772.lean (via LTS Wiki)
lemma sum_lt_succ {N : ℕ} (d : Fin N → Fin (q+1)) (k : ℕ) (hk : k < N) :
    (∑ i : Fin N, if i.val < k + 1 then d i else 0) =
      (∑ i : Fin N, if i.val < k then d i else 0) + d ⟨k, hk⟩ := by
  have h1 : ∀ i : Fin N,
      (if i.val < k + 1 then d i else 0) =
        (if i.val < k then d i else 0) + (if i = ⟨k, hk⟩ then d i else 0) := by
    intro i
    by_cases hlt : i.val < k
    · have hne : i ≠ ⟨k, hk⟩ := fun h => by simp [h] at hlt
      simp [hlt, show i.val < k + 1 by omega, hne]
    · by_cases heq : i.val = k
      · have hi : i = ⟨k, hk⟩ := Fin.ext heq
        simp [hi]
      · have hne : i ≠ ⟨k, hk⟩ := fun h => heq (congrArg Fin.val h)
        have hnot : ¬ i.val < k + 1 := by omega
        simp [hlt, hnot, hne]
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b289c1faaf62c82e7db49c2b0b9787a073bfbdeb/proofs/oeis-a194772.lean (via LTS Wiki)
lemma decode_step_row {m : ℕ} (c0 : Fin (q+1)) (dH dV : Fin (m - 1) → Fin (q+1))
    (u v : Cell m) (hr : v.val.1.val = u.val.1.val + 1) (hc : v.val.2.val = u.val.2.val) :
    decode c0 dH dV v - decode c0 dH dV u = dH ⟨u.val.1.val, by have := v.val.1.isLt; omega⟩ := by
  have hlt : u.val.1.val < m - 1 := by have := v.val.1.isLt; omega
  have hsum : (∑ i : Fin (m - 1), if i.val < v.val.1.val then dH i else 0) =
      (∑ i : Fin (m - 1), if i.val < u.val.1.val then dH i else 0) + dH ⟨u.val.1.val, hlt⟩ := by
    rw [hr]
    exact sum_lt_succ dH u.val.1.val hlt
  have hsum2 : (∑ j : Fin (m - 1), if j.val < v.val.2.val then dV j else 0) =
      (∑ j : Fin (m - 1), if j.val < u.val.2.val then dV j else 0) := by
    rw [hc]
  unfold decode
  rw [hsum, hsum2]
  abel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b289c1faaf62c82e7db49c2b0b9787a073bfbdeb/proofs/oeis-a194772.lean (via LTS Wiki)
lemma decode_step_col {m : ℕ} (c0 : Fin (q+1)) (dH dV : Fin (m - 1) → Fin (q+1))
    (u v : Cell m) (hr : v.val.1.val = u.val.1.val) (hc : v.val.2.val = u.val.2.val + 1) :
    decode c0 dH dV v - decode c0 dH dV u = dV ⟨u.val.2.val, by have := v.val.2.isLt; omega⟩ := by
  have hlt : u.val.2.val < m - 1 := by have := v.val.2.isLt; omega
  have hsum : (∑ j : Fin (m - 1), if j.val < v.val.2.val then dV j else 0) =
      (∑ j : Fin (m - 1), if j.val < u.val.2.val then dV j else 0) + dV ⟨u.val.2.val, hlt⟩ := by
    rw [hc]
    exact sum_lt_succ dV u.val.2.val hlt
  have hsum1 : (∑ i : Fin (m - 1), if i.val < v.val.1.val then dH i else 0) =
      (∑ i : Fin (m - 1), if i.val < u.val.1.val then dH i else 0) := by
    rw [hr]
  unfold decode
  rw [hsum, hsum1]
  abel

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b289c1faaf62c82e7db49c2b0b9787a073bfbdeb/proofs/oeis-a194772.lean (via LTS Wiki)
lemma decode_rawValid {m : ℕ} (c0 : Fin (q+1)) (dH dV : Fin (m - 1) → Fin (q+1))
    (hgood : GoodPair dH dV) : rawValid (decode c0 dH dV) := by
  rw [rawValid_iff]
  intro u v₁ v₂ hn1 hd1 hn2 hd2
  -- Classify each neighbor step relative to u
  have classify : ∀ v : Cell m, neighbors u v → decode c0 dH dV u ≠ decode c0 dH dV v →
      (∃ h : v.val.1.val + 1 = u.val.1.val, v.val.2.val = u.val.2.val ∧
        dH ⟨v.val.1.val, by have := u.val.1.isLt; omega⟩ ≠ 0) ∨
      (∃ h : u.val.1.val + 1 = v.val.1.val, v.val.2.val = u.val.2.val ∧
        dH ⟨u.val.1.val, by have := v.val.1.isLt; omega⟩ ≠ 0) ∨
      (∃ h : v.val.2.val + 1 = u.val.2.val, v.val.1.val = u.val.1.val ∧
        dV ⟨v.val.2.val, by have := u.val.2.isLt; omega⟩ ≠ 0) ∨
      (∃ h : u.val.2.val + 1 = v.val.2.val, v.val.1.val = u.val.1.val ∧
        dV ⟨u.val.2.val, by have := v.val.2.isLt; omega⟩ ≠ 0) := by
    intro v hn hd
    unfold neighbors at hn
    have hcase : (v.val.1.val + 1 = u.val.1.val ∧ v.val.2.val = u.val.2.val) ∨
        (u.val.1.val + 1 = v.val.1.val ∧ v.val.2.val = u.val.2.val) ∨
        (v.val.2.val + 1 = u.val.2.val ∧ v.val.1.val = u.val.1.val) ∨
        (u.val.2.val + 1 = v.val.2.val ∧ v.val.1.val = u.val.1.val) := by
      rw [Nat.dist, Nat.dist] at hn
      omega
    rcases hcase with ⟨hr, hc⟩ | ⟨hr, hc⟩ | ⟨hc, hr⟩ | ⟨hc, hr⟩
    · left
      refine ⟨hr, hc, ?_⟩
      have hdiff := decode_step_row c0 dH dV v u hr.symm hc.symm
      intro h0
      rw [h0, sub_eq_zero] at hdiff
      exact hd hdiff
    · right; left
      refine ⟨hr, hc, ?_⟩
      have hdiff := decode_step_row c0 dH dV u v hr.symm hc
      intro h0
      rw [h0, sub_eq_zero] at hdiff
      exact hd hdiff.symm
    · right; right; left
      refine ⟨hc, hr, ?_⟩
      have hdiff := decode_step_col c0 dH dV v u hr.symm hc.symm
      intro h0
      rw [h0, sub_eq_zero] at hdiff
      exact hd hdiff
    · right; right; right
      refine ⟨hc, hr, ?_⟩
      have hdiff := decode_step_col c0 dH dV u v hr hc.symm
      intro h0
      rw [h0, sub_eq_zero] at hdiff
      exact hd hdiff.symm
  have h1 := classify v₁ hn1 hd1
  have h2 := classify v₂ hn2 hd2
  have huv1 := v₁.property
  have huv2 := v₂.property
  have hu := u.property
  rcases h1 with ⟨r1, c1, nz1⟩ | ⟨r1, c1, nz1⟩ | ⟨c1, r1, nz1⟩ | ⟨c1, r1, nz1⟩ <;>
  rcases h2 with ⟨r2, c2, nz2⟩ | ⟨r2, c2, nz2⟩ | ⟨c2, r2, nz2⟩ | ⟨c2, r2, nz2⟩
  · exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  · exact absurd (hgood.1 _ _ (by dsimp; omega) nz1) nz2
  · have := hgood.2.2 _ _ nz1 nz2; dsimp at this; omega
  · have := hgood.2.2 _ _ nz1 nz2; dsimp at this; omega
  · exact absurd (hgood.1 _ _ (by dsimp; omega) nz2) nz1
  · exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  · have := hgood.2.2 _ _ nz1 nz2; dsimp at this; omega
  · have := hgood.2.2 _ _ nz1 nz2; dsimp at this; omega
  · have := hgood.2.2 _ _ nz2 nz1; dsimp at this; omega
  · have := hgood.2.2 _ _ nz2 nz1; dsimp at this; omega
  · exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  · exact absurd (hgood.2.1 _ _ (by dsimp; omega) nz1) nz2
  · have := hgood.2.2 _ _ nz2 nz1; dsimp at this; omega
  · have := hgood.2.2 _ _ nz2 nz1; dsimp at this; omega
  · exact absurd (hgood.2.1 _ _ (by dsimp; omega) nz2) nz1
  · exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

/-- In any `2 × 2` square inside `Cell m`, vertical differences match and horizontal differences
match. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b289c1faaf62c82e7db49c2b0b9787a073bfbdeb/proofs/oeis-a194772.lean (via LTS Wiki)
lemma square_diffs_eq {m : ℕ} {w : Cell m → Fin (q+1)} (hw : rawValid w)
    (r c : ℕ) (hcr : c + 1 ≤ r) (hrm : r + 1 < m) :
    let u00 : Cell m := ⟨(⟨r, by omega⟩, ⟨c, by omega⟩), by change c ≤ r; omega⟩
    let u01 : Cell m := ⟨(⟨r, by omega⟩, ⟨c + 1, by omega⟩), by change c + 1 ≤ r; omega⟩
    let u10 : Cell m := ⟨(⟨r + 1, hrm⟩, ⟨c, by omega⟩), by change c ≤ r + 1; omega⟩
    let u11 : Cell m := ⟨(⟨r + 1, hrm⟩, ⟨c + 1, by omega⟩), by change c + 1 ≤ r + 1; omega⟩
    w u11 - w u01 = w u10 - w u00 ∧ w u11 - w u10 = w u01 - w u00 := by
  intro u00 u01 u10 u11
  rw [rawValid_iff] at hw
  have n00_01 : neighbors u00 u01 := by simp [neighbors, u00, u01, Nat.dist]
  have n00_10 : neighbors u00 u10 := by simp [neighbors, u00, u10, Nat.dist]
  have n01_00 : neighbors u01 u00 := by simp [neighbors, u00, u01, Nat.dist]
  have n01_11 : neighbors u01 u11 := by simp [neighbors, u01, u11, Nat.dist]
  have n10_00 : neighbors u10 u00 := by simp [neighbors, u00, u10, Nat.dist]
  have n10_11 : neighbors u10 u11 := by simp [neighbors, u10, u11, Nat.dist]
  have ne01_10 : u01 ≠ u10 := by
    intro h; have := congrArg (fun x : Cell m => x.val.1.val) h; dsimp [u01, u10] at this; omega
  have ne00_11 : u00 ≠ u11 := by
    intro h; have := congrArg (fun x : Cell m => x.val.1.val) h; dsimp [u00, u11] at this; omega
  by_cases h1 : w u00 = w u01
  · by_cases h2 : w u00 = w u10
    · by_cases h3 : w u00 = w u11
      · simp [← h1, ← h2, ← h3]
      · -- u00 = u01 = u10 ≠ u11: impossible since u11 has two unequal neighbors u01, u10
        have n11_01 : neighbors u11 u01 := by simp [neighbors, u01, u11, Nat.dist]
        have n11_10 : neighbors u11 u10 := by simp [neighbors, u10, u11, Nat.dist]
        exact absurd (hw u11 u01 u10 n11_01 (by rwa [← h1, ne_comm])
          n11_10 (by rwa [← h2, ne_comm])) ne01_10
    · -- u00 = u01 ≠ u10: then u10 ≠ u00 forces u10 = u11
      have h3 : w u10 = w u11 := by
        by_contra hne
        exact ne00_11 (hw u10 u00 u11 n10_00 (Ne.symm h2) n10_11 hne)
      rw [← h1, ← h3]
      exact ⟨rfl, by simp⟩
  · -- u00 ≠ u01: then u00 = u10, and u01 ≠ u00 forces u01 = u11
    have h2 : w u00 = w u10 := by
      by_contra hne
      exact ne01_10 (hw u00 u01 u10 n00_01 h1 n00_10 hne)
    have h3 : w u01 = w u11 := by
      by_contra hne
      exact ne00_11 (hw u01 u00 u11 n01_00 (Ne.symm h1) n01_11 hne)
    rw [← h2, ← h3]
    exact ⟨by simp, rfl⟩

/-- Extract `(c0, dH, dV)` from a raw coloring `w : Cell m → Fin (q+1)`. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b289c1faaf62c82e7db49c2b0b9787a073bfbdeb/proofs/oeis-a194772.lean (via LTS Wiki)
def encodeC0 {m : ℕ} (hm : 0 < m) (w : Cell m → Fin (q+1)) : Fin (q+1) :=
  w (topCell hm)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b289c1faaf62c82e7db49c2b0b9787a073bfbdeb/proofs/oeis-a194772.lean (via LTS Wiki)
def encodeDH {m : ℕ} (w : Cell m → Fin (q+1)) (i : Fin (m - 1)) : Fin (q+1) :=
  w ⟨(⟨i.val + 1, by have := i.isLt; omega⟩, ⟨0, by have := i.isLt; omega⟩),
    by change 0 ≤ i.val + 1; omega⟩ -
  w ⟨(⟨i.val, by have := i.isLt; omega⟩, ⟨0, by have := i.isLt; omega⟩),
    by change 0 ≤ i.val; omega⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b289c1faaf62c82e7db49c2b0b9787a073bfbdeb/proofs/oeis-a194772.lean (via LTS Wiki)
def encodeDV {m : ℕ} (w : Cell m → Fin (q+1)) (j : Fin (m - 1)) : Fin (q+1) :=
  w ⟨(⟨m - 1, by have := j.isLt; omega⟩, ⟨j.val + 1, by have := j.isLt; omega⟩),
    by have := j.isLt; change j.val + 1 ≤ m - 1; omega⟩ -
  w ⟨(⟨m - 1, by have := j.isLt; omega⟩, ⟨j.val, by have := j.isLt; omega⟩),
    by have := j.isLt; change j.val ≤ m - 1; omega⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b289c1faaf62c82e7db49c2b0b9787a073bfbdeb/proofs/oeis-a194772.lean (via LTS Wiki)
lemma rawValid_row_diff_eq {m : ℕ} {w : Cell m → Fin (q+1)} (hw : rawValid w)
    (r c : ℕ) (hcr : c ≤ r) (hrm : r + 1 < m) :
    w ⟨(⟨r + 1, hrm⟩, ⟨c, by omega⟩), by change c ≤ r + 1; omega⟩ -
      w ⟨(⟨r, by omega⟩, ⟨c, by omega⟩), by change c ≤ r; omega⟩ =
    encodeDH w ⟨r, by omega⟩ := by
  induction c with
  | zero => rfl
  | succ c ih =>
    have hsq := (square_diffs_eq hw r c (by omega) hrm).1
    exact hsq.trans (ih (by omega))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b289c1faaf62c82e7db49c2b0b9787a073bfbdeb/proofs/oeis-a194772.lean (via LTS Wiki)
lemma rawValid_col_diff_eq {m : ℕ} {w : Cell m → Fin (q+1)} (hw : rawValid w)
    (c r : ℕ) (hcr : c + 1 ≤ r) (hrm : r < m) :
    w ⟨(⟨r, hrm⟩, ⟨c + 1, by omega⟩), by change c + 1 ≤ r; omega⟩ -
      w ⟨(⟨r, hrm⟩, ⟨c, by omega⟩), by change c ≤ r; omega⟩ =
    encodeDV w ⟨c, by omega⟩ := by
  -- Downward induction on `d = (m - 1) - r`
  have haux : ∀ d r : ℕ, r + d = m - 1 → (hcr' : c + 1 ≤ r) → (hrm' : r < m) →
      w ⟨(⟨r, hrm'⟩, ⟨c + 1, by omega⟩), by change c + 1 ≤ r; omega⟩ -
        w ⟨(⟨r, hrm'⟩, ⟨c, by omega⟩), by change c ≤ r; omega⟩ =
      encodeDV w ⟨c, by omega⟩ := by
    intro d
    induction d with
    | zero =>
      intro r hr hcr' hrm'
      have hreq : r = m - 1 := by omega
      subst hreq
      rfl
    | succ d ih =>
      intro r hr hcr' hrm'
      have hsq := (square_diffs_eq hw r c hcr' (by omega)).2
      exact hsq.symm.trans (ih (r + 1) (by omega) (by omega) (by omega))
  exact haux ((m - 1) - r) r (by omega) hcr hrm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b289c1faaf62c82e7db49c2b0b9787a073bfbdeb/proofs/oeis-a194772.lean (via LTS Wiki)
lemma encode_goodPair {m : ℕ} {w : Cell m → Fin (q+1)} (hw : rawValid w) :
    GoodPair (encodeDH w) (encodeDV w) := by
  have hw' := (rawValid_iff w).mp hw
  refine ⟨?_, ?_, ?_⟩
  · -- NoAdj (encodeDH w)
    intro i j hij hni
    by_contra hnj
    let u0 : Cell m := ⟨(⟨i.val, by omega⟩, ⟨0, by omega⟩), by change 0 ≤ i.val; omega⟩
    let u1 : Cell m := ⟨(⟨i.val + 1, by omega⟩, ⟨0, by omega⟩), by change 0 ≤ i.val + 1; omega⟩
    let u2 : Cell m := ⟨(⟨i.val + 2, by omega⟩, ⟨0, by omega⟩), by change 0 ≤ i.val + 2; omega⟩
    have hn0 : neighbors u1 u0 := by simp [neighbors, u0, u1, Nat.dist]
    have hn2 : neighbors u1 u2 := by simp [neighbors, u1, u2, Nat.dist]
    have hd0 : w u1 ≠ w u0 := fun h => hni (by unfold encodeDH; exact sub_eq_zero.mpr h)
    have hd2 : w u1 ≠ w u2 := fun h => hnj (by
      have hj : j = ⟨i.val + 1, by omega⟩ := Fin.ext hij.symm
      rw [hj]; unfold encodeDH; exact sub_eq_zero.mpr h.symm)
    have heq := hw' u1 u0 u2 hn0 hd0 hn2 hd2
    have := congrArg (fun x : Cell m => x.val.1.val) heq
    dsimp [u0, u2] at this
    omega
  · -- NoAdj (encodeDV w)
    intro i j hij hni
    by_contra hnj
    let u0 : Cell m := ⟨(⟨m - 1, by omega⟩, ⟨i.val, by omega⟩), by change i.val ≤ m - 1; omega⟩
    let u1 : Cell m :=
      ⟨(⟨m - 1, by omega⟩, ⟨i.val + 1, by omega⟩), by change i.val + 1 ≤ m - 1; omega⟩
    let u2 : Cell m :=
      ⟨(⟨m - 1, by omega⟩, ⟨i.val + 2, by omega⟩), by change i.val + 2 ≤ m - 1; omega⟩
    have hn0 : neighbors u1 u0 := by simp [neighbors, u0, u1, Nat.dist]
    have hn2 : neighbors u1 u2 := by simp [neighbors, u1, u2, Nat.dist]
    have hd0 : w u1 ≠ w u0 := fun h => hni (by unfold encodeDV; exact sub_eq_zero.mpr h)
    have hd2 : w u1 ≠ w u2 := fun h => hnj (by
      have hj : j = ⟨i.val + 1, by omega⟩ := Fin.ext hij.symm
      rw [hj]; unfold encodeDV; exact sub_eq_zero.mpr h.symm)
    have heq := hw' u1 u0 u2 hn0 hd0 hn2 hd2
    have := congrArg (fun x : Cell m => x.val.2.val) heq
    dsimp [u0, u2] at this
    omega
  · -- ∀ i j, encodeDH w i ≠ 0 → encodeDV w j ≠ 0 → i.val < j.val
    intro i j hni hnj
    by_contra hge
    have hji : j.val ≤ i.val := by omega
    let u : Cell m := ⟨(⟨i.val + 1, by omega⟩, ⟨j.val, by omega⟩), by change j.val ≤ i.val + 1; omega⟩
    let uUp : Cell m := ⟨(⟨i.val, by omega⟩, ⟨j.val, by omega⟩), by change j.val ≤ i.val; omega⟩
    let uRt : Cell m :=
      ⟨(⟨i.val + 1, by omega⟩, ⟨j.val + 1, by omega⟩), by change j.val + 1 ≤ i.val + 1; omega⟩
    have hnUp : neighbors u uUp := by simp [neighbors, u, uUp, Nat.dist]
    have hnRt : neighbors u uRt := by simp [neighbors, u, uRt, Nat.dist]
    have hdUp : w u ≠ w uUp := by
      intro h
      have hdiff := rawValid_row_diff_eq hw i.val j.val hji (by omega)
      have heq : (⟨i.val, by omega⟩ : Fin (m - 1)) = i := Fin.ext rfl
      rw [heq] at hdiff
      exact hni (by rw [← hdiff]; exact sub_eq_zero.mpr h)
    have hdRt : w u ≠ w uRt := by
      intro h
      have hdiff := rawValid_col_diff_eq hw j.val (i.val + 1) (by omega) (by omega)
      have heq : (⟨j.val, by omega⟩ : Fin (m - 1)) = j := Fin.ext rfl
      rw [heq] at hdiff
      exact hnj (by rw [← hdiff]; exact sub_eq_zero.mpr h.symm)
    have heq := hw' u uUp uRt hnUp hdUp hnRt hdRt
    have := congrArg (fun x : Cell m => x.val.1.val) heq
    dsimp [uUp, uRt] at this
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b289c1faaf62c82e7db49c2b0b9787a073bfbdeb/proofs/oeis-a194772.lean (via LTS Wiki)
lemma decode_encode {m : ℕ} (hm : 0 < m) {w : Cell m → Fin (q+1)} (hw : rawValid w) :
    decode (encodeC0 hm w) (encodeDH w) (encodeDV w) = w := by
  funext u
  rcases u with ⟨⟨⟨r, hr⟩, ⟨c, hc⟩⟩, hcr⟩
  change c ≤ r at hcr
  -- First prove for c = 0 by induction on r, then for general c by induction on c
  have hcol0 : ∀ r' : ℕ, (hr' : r' < m) →
      decode (encodeC0 hm w) (encodeDH w) (encodeDV w)
        ⟨(⟨r', hr'⟩, ⟨0, hm⟩), by change 0 ≤ r'; omega⟩ =
      w ⟨(⟨r', hr'⟩, ⟨0, hm⟩), by change 0 ≤ r'; omega⟩ := by
    intro r'
    induction r' with
    | zero =>
      intro hr'
      simp [decode, encodeC0, topCell]
    | succ r' ih =>
      intro hr'
      have hstep := decode_step_row (encodeC0 hm w) (encodeDH w) (encodeDV w)
        ⟨(⟨r', by omega⟩, ⟨0, hm⟩), by change 0 ≤ r'; omega⟩
        ⟨(⟨r' + 1, hr'⟩, ⟨0, hm⟩), by change 0 ≤ r' + 1; omega⟩ rfl rfl
      have hprev := ih (by omega)
      rw [hprev] at hstep
      dsimp only at hstep
      have hdh : encodeDH w ⟨r', by omega⟩ =
          w ⟨(⟨r' + 1, hr'⟩, ⟨0, hm⟩), by change 0 ≤ r' + 1; omega⟩ -
            w ⟨(⟨r', by omega⟩, ⟨0, hm⟩), by change 0 ≤ r'; omega⟩ := rfl
      rw [hdh] at hstep
      have := congrArg (· + w ⟨(⟨r', by omega⟩, ⟨0, hm⟩), by change 0 ≤ r'; omega⟩) hstep
      simpa using this
  induction c with
  | zero =>
    exact hcol0 r hr
  | succ c ih =>
    have hstep := decode_step_col (encodeC0 hm w) (encodeDH w) (encodeDV w)
      ⟨(⟨r, hr⟩, ⟨c, by omega⟩), by change c ≤ r; omega⟩
      ⟨(⟨r, hr⟩, ⟨c + 1, hc⟩), by change c + 1 ≤ r; omega⟩ rfl rfl
    have hprev := ih (by omega) (by omega) hcol0
    rw [hprev] at hstep
    have hcol := rawValid_col_diff_eq hw c r (by omega) hr
    rw [← hcol] at hstep
    have := congrArg (· + w ⟨(⟨r, hr⟩, ⟨c, by omega⟩), by change c ≤ r; omega⟩) hstep
    simpa using this

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b289c1faaf62c82e7db49c2b0b9787a073bfbdeb/proofs/oeis-a194772.lean (via LTS Wiki)
lemma encode_decode {m : ℕ} (hm : 0 < m) (c0 : Fin (q+1)) (dH dV : Fin (m - 1) → Fin (q+1)) :
    encodeC0 hm (decode c0 dH dV) = c0 ∧
    encodeDH (decode c0 dH dV) = dH ∧
    encodeDV (decode c0 dH dV) = dV := by
  refine ⟨?_, ?_, ?_⟩
  · simp [encodeC0, decode, topCell]
  · funext i
    exact (decode_step_row c0 dH dV
      ⟨(⟨i.val, by omega⟩, ⟨0, hm⟩), by change 0 ≤ i.val; omega⟩
      ⟨(⟨i.val + 1, by omega⟩, ⟨0, hm⟩), by change 0 ≤ i.val + 1; omega⟩ rfl rfl)
  · funext j
    exact (decode_step_col c0 dH dV
      ⟨(⟨m - 1, by omega⟩, ⟨j.val, by omega⟩), by change j.val ≤ m - 1; omega⟩
      ⟨(⟨m - 1, by omega⟩, ⟨j.val + 1, by omega⟩), by change j.val + 1 ≤ m - 1; omega⟩ rfl rfl)

noncomputable def pairCount (q L : ℕ) :=
  Nat.card {d : (Fin L → Fin (q+1)) × (Fin L → Fin (q+1)) // GoodPair d.1 d.2}

/-- The geometry contributes a free color at the apex and a pair of ordered
nonadjacent seam vectors. -/
theorem raw_seams (L q : ℕ) : rawCount L (q+1) = (q+1)*pairCount q L := by
  let e : {w : Cell (L+1) → Fin (q+1) // rawValid w} ≃
      Fin (q+1) × {p : (Fin L → Fin (q+1)) × (Fin L → Fin (q+1)) // GoodPair p.1 p.2} :=
    { toFun := fun ⟨w,hw⟩ => ⟨encodeC0 (Nat.succ_pos L) w,⟨(encodeDH w,encodeDV w),encode_goodPair hw⟩⟩
      invFun := fun ⟨c,⟨⟨a,b⟩,good⟩⟩ => ⟨decode (m:=L+1) c a b,decode_rawValid (m:=L+1) c a b good⟩
      left_inv := fun ⟨_,hw⟩ => Subtype.ext (decode_encode (Nat.succ_pos L) hw)
      right_inv := fun ⟨c,⟨⟨a,b⟩,_⟩⟩ => by
        obtain ⟨h₁,h₂,h₃⟩ := encode_decode (m:=L+1) (by omega) c a b
        exact Prod.ext h₁ (Subtype.ext (Prod.ext h₂ h₃)) }
  rw [rawCount,Nat.card_congr e,Nat.card_prod,Nat.card_fin,pairCount]

end TriangleArrays

namespace TriangleArrays
variable {q : ℕ}

/-- Counts single-direction vectors with non-adjacent nonzero entries. -/
noncomputable def singleCount (q n : ℕ) :=
  Nat.card {d : Fin n → Fin (q+1) // NoAdj d}

/-! The deletion and extension bijections in the three-color proof of A194772
are parametrized here by the number of available nonzero seam differences. -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b289c1faaf62c82e7db49c2b0b9787a073bfbdeb/proofs/oeis-a194772.lean (via LTS Wiki)
def appendEntry {N : ℕ} (d : Fin N → Fin (q+1)) (x : Fin (q+1)) : Fin (N + 1) → Fin (q+1) :=
  fun i => if h : i.val < N then d ⟨i.val, h⟩ else x

/-- Drop the last coordinate of a `Fin (N + 1) → Fin (q+1)` vector. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b289c1faaf62c82e7db49c2b0b9787a073bfbdeb/proofs/oeis-a194772.lean (via LTS Wiki)
def dropLast {N : ℕ} (d : Fin (N + 1) → Fin (q+1)) : Fin N → Fin (q+1) :=
  fun i => d i.castSucc

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b289c1faaf62c82e7db49c2b0b9787a073bfbdeb/proofs/oeis-a194772.lean (via LTS Wiki)
lemma dropLast_appendEntry {N : ℕ} (d : Fin N → Fin (q+1)) (x : Fin (q+1)) : dropLast (appendEntry d x) = d := by
  ext i
  simp [dropLast, appendEntry, i.isLt]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b289c1faaf62c82e7db49c2b0b9787a073bfbdeb/proofs/oeis-a194772.lean (via LTS Wiki)
lemma appendEntry_last {N : ℕ} (d : Fin N → Fin (q+1)) (x : Fin (q+1)) :
    appendEntry d x (Fin.last N) = x := by
  simp [appendEntry]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b289c1faaf62c82e7db49c2b0b9787a073bfbdeb/proofs/oeis-a194772.lean (via LTS Wiki)
lemma appendEntry_dropLast {N : ℕ} (d : Fin (N + 1) → Fin (q+1)) :
    appendEntry (dropLast d) (d (Fin.last N)) = d := by
  ext i
  by_cases h : i.val < N
  · simp [appendEntry, dropLast, h]
  · have hi : i = Fin.last N := Fin.ext (by have := i.isLt; simp; omega)
    simp [appendEntry, hi]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b289c1faaf62c82e7db49c2b0b9787a073bfbdeb/proofs/oeis-a194772.lean (via LTS Wiki)
lemma noAdj_dropLast {N : ℕ} {d : Fin (N + 1) → Fin (q+1)} (h : NoAdj d) : NoAdj (dropLast d) := by
  intro i j hij hni
  exact h i.castSucc j.castSucc hij hni

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b289c1faaf62c82e7db49c2b0b9787a073bfbdeb/proofs/oeis-a194772.lean (via LTS Wiki)
lemma noAdj_appendEntry_zero {N : ℕ} {d : Fin N → Fin (q+1)} (h : NoAdj d) : NoAdj (appendEntry d 0) := by
  intro i j hij hni
  by_cases hj : j.val < N
  · have hi : i.val < N := by omega
    simp only [appendEntry, dif_pos hi, dif_pos hj] at hni ⊢
    exact h ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij hni
  · simp [appendEntry, hj]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b289c1faaf62c82e7db49c2b0b9787a073bfbdeb/proofs/oeis-a194772.lean (via LTS Wiki)
lemma noAdj_appendEntry_zero_nz {N : ℕ} {d : Fin N → Fin (q+1)} (h : NoAdj d) (c : Fin (q+1)) :
    NoAdj (appendEntry (appendEntry d 0) c) := by
  intro i j hij hni
  by_cases hj : j.val < N + 1
  · have hi : i.val < N + 1 := by omega
    simp only [appendEntry, dif_pos hi, dif_pos hj] at hni ⊢
    exact noAdj_appendEntry_zero h ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij hni
  · have hiN : i.val = N := by have := j.isLt; omega
    have hi1 : i.val < N + 1 := by omega
    have hi0 : ¬ i.val < N := by omega
    simp only [appendEntry, dif_pos hi1, dif_neg hi0] at hni
    exact absurd rfl hni

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b289c1faaf62c82e7db49c2b0b9787a073bfbdeb/proofs/oeis-a194772.lean (via LTS Wiki)
lemma singleCount_zero (q : ℕ) : singleCount q 0 = 1 := by
  unfold singleCount
  have : Unique {d : Fin 0 → Fin (q+1) // NoAdj d} :=
    { default := ⟨Fin.elim0, fun i => Fin.elim0 i⟩
      uniq := fun ⟨d, _⟩ => Subtype.ext (funext fun i => Fin.elim0 i) }
  exact Nat.card_unique

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b289c1faaf62c82e7db49c2b0b9787a073bfbdeb/proofs/oeis-a194772.lean (via LTS Wiki)
lemma singleCount_one (q : ℕ) : singleCount q 1 = q+1 := by
  unfold singleCount
  have heq : {d : Fin 1 → Fin (q+1) // NoAdj d} ≃ Fin (q+1) :=
    { toFun := fun d => d.1 0
      invFun := fun c => ⟨fun _ => c, fun i j hij => by have := i.isLt; have := j.isLt; omega⟩
      left_inv := fun ⟨d, _⟩ => Subtype.ext (funext fun i => by fin_cases i; rfl)
      right_inv := fun _ => rfl }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_fin]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b289c1faaf62c82e7db49c2b0b9787a073bfbdeb/proofs/oeis-a194772.lean (via LTS Wiki)
lemma singleCount_add_two (N : ℕ) : singleCount q (N + 2) = singleCount q (N + 1) + q * singleCount q N := by
  classical
  let _ := Fintype.ofFinite {d : Fin (N + 2) → Fin (q+1) // NoAdj d}
  let _ := Fintype.ofFinite {d : Fin (N + 1) → Fin (q+1) // NoAdj d}
  let _ := Fintype.ofFinite {d : Fin N → Fin (q+1) // NoAdj d}
  let A : Finset (Fin (N + 2) → Fin (q+1)) := Finset.univ.filter NoAdj
  let B : Finset (Fin (N + 1) → Fin (q+1)) := Finset.univ.filter NoAdj
  let C : Finset (Fin N → Fin (q+1)) := Finset.univ.filter NoAdj
  have hA : singleCount q (N + 2) = A.card := by
    unfold singleCount; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hB : singleCount q (N + 1) = B.card := by
    unfold singleCount; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hC : singleCount q N = C.card := by
    unfold singleCount; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hA, hB, hC]
  let A0 := A.filter fun d => d (Fin.last (N + 1)) = 0
  let A1 := A.filter fun d => d (Fin.last (N + 1)) ≠ 0
  have hsplit : A.card = A0.card + A1.card :=
    (Finset.card_filter_add_card_filter_not (s := A) (fun d => d (Fin.last (N + 1)) = 0)).symm
  have hA0 : A0.card = B.card := by
    refine Finset.card_bij (fun d _ => dropLast d) ?_ ?_ ?_
    · intro d hd
      simp only [A0, A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      exact noAdj_dropLast hd.1
    · intro d₁ h1 d₂ h2 heq
      simp only [A0, Finset.mem_filter] at h1 h2
      rw [← appendEntry_dropLast d₁, ← appendEntry_dropLast d₂, heq, h1.2, h2.2]
    · intro d hd
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hd
      refine ⟨appendEntry d 0, ?_, dropLast_appendEntry d 0⟩
      simp only [A0, A, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨noAdj_appendEntry_zero hd, appendEntry_last d 0⟩
  let NZ : Finset (Fin (q+1)) := Finset.univ.filter fun c => c ≠ 0
  have hNZ : NZ.card = q := by
    change (Finset.univ.filter (fun c : Fin (q+1) => c ≠ 0)).card = q
    have h : (Finset.univ.filter (fun c : Fin (q+1) => c ≠ 0)) = Finset.univ.erase 0 := by
      ext c
      simp
    rw [h]
    simp
  have hA1 : A1.card = q * C.card := by
    have hbij : A1.card = (NZ ×ˢ C).card := by
      refine Finset.card_bij (fun d _ => (d (Fin.last (N + 1)), dropLast (dropLast d))) ?_ ?_ ?_
      · intro d hd
        simp only [A1, A, C, NZ, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
          true_and] at hd ⊢
        exact ⟨hd.2, noAdj_dropLast (noAdj_dropLast hd.1)⟩
      · intro d₁ h1 d₂ h2 heq
        simp only [A1, A, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        have hlast : d₁ (Fin.last (N + 1)) = d₂ (Fin.last (N + 1)) := congrArg Prod.fst heq
        have hinit : dropLast (dropLast d₁) = dropLast (dropLast d₂) := congrArg Prod.snd heq
        have hN1 : d₁ ⟨N, by omega⟩ = 0 := by
          by_contra hne
          exact h1.2 (h1.1 ⟨N, by omega⟩ (Fin.last (N + 1)) (by simp) hne)
        have hN2 : d₂ ⟨N, by omega⟩ = 0 := by
          by_contra hne
          exact h2.2 (h2.1 ⟨N, by omega⟩ (Fin.last (N + 1)) (by simp) hne)
        have hinit1 : dropLast d₁ = dropLast d₂ := by
          rw [← appendEntry_dropLast (dropLast d₁), ← appendEntry_dropLast (dropLast d₂), hinit]
          have he1 : dropLast d₁ (Fin.last N) = 0 := hN1
          have he2 : dropLast d₂ (Fin.last N) = 0 := hN2
          rw [he1, he2]
        rw [← appendEntry_dropLast d₁, ← appendEntry_dropLast d₂, hinit1, hlast]
      · rintro ⟨c, d⟩ hcd
        simp only [NZ, C, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hcd
        refine ⟨appendEntry (appendEntry d 0) c, ?_, ?_⟩
        · simp only [A1, A, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨noAdj_appendEntry_zero_nz hcd.2 c, by simp [appendEntry_last, hcd.1]⟩
        · exact Prod.ext (appendEntry_last _ _) (by rw [dropLast_appendEntry, dropLast_appendEntry])
    rw [hbij, Finset.card_product, hNZ]
  omega


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b289c1faaf62c82e7db49c2b0b9787a073bfbdeb/proofs/oeis-a194772.lean (via LTS Wiki)
lemma pairCount_zero (q : ℕ) : pairCount q 0 = 1 := by
  unfold pairCount
  have : Unique {p : (Fin 0 → Fin (q+1)) × (Fin 0 → Fin (q+1)) // GoodPair p.1 p.2} :=
    { default := ⟨(Fin.elim0, Fin.elim0),
        ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩
      uniq := fun ⟨⟨dH, dV⟩, _⟩ =>
        Subtype.ext (Prod.ext (funext fun i => Fin.elim0 i) (funext fun i => Fin.elim0 i)) }
  exact Nat.card_unique

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b289c1faaf62c82e7db49c2b0b9787a073bfbdeb/proofs/oeis-a194772.lean (via LTS Wiki)
lemma pairCount_one (q : ℕ) : pairCount q 1 = 2*q+1 := by
  unfold pairCount
  let _ := Fintype.ofFinite {p : (Fin 1 → Fin (q+1)) × (Fin 1 → Fin (q+1)) // GoodPair p.1 p.2}
  have heq : {p : (Fin 1 → Fin (q+1)) × (Fin 1 → Fin (q+1)) // GoodPair p.1 p.2} ≃
      {q : Fin (q+1) × Fin (q+1) // q.1 = 0 ∨ q.2 = 0} :=
    { toFun := fun ⟨⟨dH, dV⟩, hg⟩ =>
        ⟨(dH 0, dV 0), by
          by_contra h
          push Not at h
          have := hg.2.2 0 0 h.1 h.2
          omega⟩
      invFun := fun ⟨⟨a, b⟩, hab⟩ =>
        ⟨(fun _ => a, fun _ => b),
          ⟨fun i j hij => by have := i.isLt; have := j.isLt; omega,
           fun i j hij => by have := i.isLt; have := j.isLt; omega,
           fun i j ha hb => by rcases hab with rfl | rfl <;> contradiction⟩⟩
      left_inv := fun ⟨⟨dH, dV⟩, _⟩ =>
        Subtype.ext (Prod.ext (funext fun i => by fin_cases i; rfl)
          (funext fun i => by fin_cases i; rfl))
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card]
  let axis : {z : Fin (q+1) × Fin (q+1) // z.1=0 ∨ z.2=0} ≃
      Fin (q+1) ⊕ {z : Fin (q+1) // z≠0} :=
    { toFun := fun p => if z : p.val.1=0 then .inl p.val.2 else .inr ⟨p.val.1,z⟩
      invFun := fun p => match p with
        | .inl b => ⟨(0,b),Or.inl rfl⟩
        | .inr a => ⟨(a.val,0),Or.inr rfl⟩
      left_inv := by
        rintro ⟨⟨a,b⟩,eq⟩
        by_cases z : a=0
        · subst a; simp
        · have eb : b=0 := eq.resolve_left z
          subst b; simp [z]
      right_inv := by
        rintro (b|⟨a,na⟩) <;> simp_all }
  rw [←Nat.card_eq_fintype_card,Nat.card_congr axis,Nat.card_eq_fintype_card,Fintype.card_sum,
      Fintype.card_fin,Fintype.card_subtype_compl]
  simp
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b289c1faaf62c82e7db49c2b0b9787a073bfbdeb/proofs/oeis-a194772.lean (via LTS Wiki)
lemma goodPair_dropLast {N : ℕ} {dH dV : Fin (N + 1) → Fin (q+1)} (h : GoodPair dH dV) :
    GoodPair (dropLast dH) (dropLast dV) :=
  ⟨noAdj_dropLast h.1, noAdj_dropLast h.2.1, fun i j hi hj => h.2.2 i.castSucc j.castSucc hi hj⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b289c1faaf62c82e7db49c2b0b9787a073bfbdeb/proofs/oeis-a194772.lean (via LTS Wiki)
lemma goodPair_appendEntry_zero_zero {N : ℕ} {dH dV : Fin N → Fin (q+1)} (h : GoodPair dH dV) :
    GoodPair (appendEntry dH 0) (appendEntry dV 0) := by
  refine ⟨noAdj_appendEntry_zero h.1, noAdj_appendEntry_zero h.2.1, fun i j hi hj => ?_⟩
  by_cases hiN : i.val < N
  · by_cases hjN : j.val < N
    · simp only [appendEntry, dif_pos hiN, dif_pos hjN] at hi hj
      exact h.2.2 ⟨i.val, hiN⟩ ⟨j.val, hjN⟩ hi hj
    · simp [appendEntry, hjN] at hj
  · simp [appendEntry, hiN] at hi

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b289c1faaf62c82e7db49c2b0b9787a073bfbdeb/proofs/oeis-a194772.lean (via LTS Wiki)
lemma goodPair_appendEntry_zero_nz {N : ℕ} {dH dV : Fin N → Fin (q+1)} (h : GoodPair dH dV) (c : Fin (q+1)) :
    GoodPair (appendEntry (appendEntry dH 0) 0) (appendEntry (appendEntry dV 0) c) := by
  refine ⟨noAdj_appendEntry_zero (noAdj_appendEntry_zero h.1), noAdj_appendEntry_zero_nz h.2.1 c, fun i j hi hj => ?_⟩
  have hiN : i.val < N := by
    by_contra hge
    by_cases hi1 : i.val < N + 1
    · simp only [appendEntry, dif_pos hi1, dif_neg hge] at hi
      exact hi rfl
    · simp only [appendEntry, dif_neg hi1] at hi
      exact hi rfl
  by_cases hjN : j.val < N
  · have hi1 : i.val < N + 1 := by omega
    have hj1 : j.val < N + 1 := by omega
    simp only [appendEntry, dif_pos hi1, dif_pos hiN, dif_pos hj1, dif_pos hjN] at hi hj
    exact h.2.2 ⟨i.val, hiN⟩ ⟨j.val, hjN⟩ hi hj
  · omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b289c1faaf62c82e7db49c2b0b9787a073bfbdeb/proofs/oeis-a194772.lean (via LTS Wiki)
lemma pairCount_add_two (N : ℕ) :
    pairCount q (N + 2) = pairCount q (N + 1) + q * pairCount q N + q * singleCount q (N + 1) := by
  classical
  let _ := Fintype.ofFinite {p : (Fin (N + 2) → Fin (q+1)) × (Fin (N + 2) → Fin (q+1)) // GoodPair p.1 p.2}
  let _ := Fintype.ofFinite {p : (Fin (N + 1) → Fin (q+1)) × (Fin (N + 1) → Fin (q+1)) // GoodPair p.1 p.2}
  let _ := Fintype.ofFinite {p : (Fin N → Fin (q+1)) × (Fin N → Fin (q+1)) // GoodPair p.1 p.2}
  let _ := Fintype.ofFinite {d : Fin (N + 1) → Fin (q+1) // NoAdj d}
  let P2 : Finset ((Fin (N + 2) → Fin (q+1)) × (Fin (N + 2) → Fin (q+1))) :=
    Finset.univ.filter fun p => GoodPair p.1 p.2
  let P1 : Finset ((Fin (N + 1) → Fin (q+1)) × (Fin (N + 1) → Fin (q+1))) :=
    Finset.univ.filter fun p => GoodPair p.1 p.2
  let P0 : Finset ((Fin N → Fin (q+1)) × (Fin N → Fin (q+1))) :=
    Finset.univ.filter fun p => GoodPair p.1 p.2
  let F1 : Finset (Fin (N + 1) → Fin (q+1)) := Finset.univ.filter NoAdj
  have hP2 : pairCount q (N + 2) = P2.card := by
    unfold pairCount; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hP1 : pairCount q (N + 1) = P1.card := by
    unfold pairCount; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hP0 : pairCount q N = P0.card := by
    unfold pairCount; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hF1 : singleCount q (N + 1) = F1.card := by
    unfold singleCount; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hP2, hP1, hP0, hF1]
  let idxLast : Fin (N + 2) := Fin.last (N + 1)
  let idxPen : Fin (N + 2) := ⟨N, by omega⟩
  -- Partition P2 into three disjoint pieces:
  -- Q1: dV last = 0 ∧ dH last = 0  (size P1)
  -- The last column seam follows a blank position.
  -- The type of the last nonzero seam changes at most once.
  let Q1 := P2.filter fun p => p.2 idxLast = 0 ∧ p.1 idxLast = 0
  let Q2 := P2.filter fun p => p.2 idxLast ≠ 0 ∧ p.1 idxPen = 0
  let Q3 := P2.filter fun p =>
    (p.2 idxLast = 0 ∧ p.1 idxLast ≠ 0) ∨ (p.2 idxLast ≠ 0 ∧ p.1 idxPen ≠ 0)
  have hdisj12 : Disjoint Q1 Q2 := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [Q1, Q2, Finset.mem_filter] at h1 h2; exact h2.2.1 h1.2.1
  have hdisj13 : Disjoint Q1 Q3 := by
    rw [Finset.disjoint_left]; intro p h1 h3
    simp only [Q1, Q3, Finset.mem_filter] at h1 h3
    rcases h3.2 with ⟨_, hne⟩ | ⟨hne, _⟩
    · exact hne h1.2.2
    · exact hne h1.2.1
  have hdisj23 : Disjoint Q2 Q3 := by
    rw [Finset.disjoint_left]; intro p h2 h3
    simp only [Q2, Q3, Finset.mem_filter] at h2 h3
    rcases h3.2 with ⟨heq, _⟩ | ⟨_, hne⟩
    · exact h2.2.1 heq
    · exact hne h2.2.2
  have hunion : (Q1 ∪ Q2) ∪ Q3 = P2 := by
    ext p
    simp only [Q1, Q2, Q3, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hp
      by_cases hv : p.2 idxLast = 0
      · by_cases hh : p.1 idxLast = 0
        · exact Or.inl (Or.inl ⟨hp, hv, hh⟩)
        · exact Or.inr ⟨hp, Or.inl ⟨hv, hh⟩⟩
      · by_cases hpen : p.1 idxPen = 0
        · exact Or.inl (Or.inr ⟨hp, hv, hpen⟩)
        · exact Or.inr ⟨hp, Or.inr ⟨hv, hpen⟩⟩
  have hQ1 : Q1.card = P1.card := by
    refine Finset.card_bij (fun p _ => (dropLast p.1, dropLast p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [Q1, P2, P1, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact goodPair_dropLast hp.1
    · intro p₁ h1 p₂ h2 heq
      simp only [Q1, Finset.mem_filter] at h1 h2
      have h1' : dropLast p₁.1 = dropLast p₂.1 := congrArg Prod.fst heq
      have h2' : dropLast p₁.2 = dropLast p₂.2 := congrArg Prod.snd heq
      exact Prod.ext
        (by rw [← appendEntry_dropLast p₁.1, ← appendEntry_dropLast p₂.1, h1', h1.2.2, h2.2.2])
        (by rw [← appendEntry_dropLast p₁.2, ← appendEntry_dropLast p₂.2, h2', h1.2.1, h2.2.1])
    · rintro ⟨dH, dV⟩ hp
      simp only [P1, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨(appendEntry dH 0, appendEntry dV 0), ?_, Prod.ext (dropLast_appendEntry _ _) (dropLast_appendEntry _ _)⟩
      simp only [Q1, P2, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨goodPair_appendEntry_zero_zero hp, appendEntry_last _ _, appendEntry_last _ _⟩
  let NZ : Finset (Fin (q+1)) := Finset.univ.filter fun c => c ≠ 0
  have hNZ : NZ.card = q := by
    change (Finset.univ.filter (fun c : Fin (q+1) => c ≠ 0)).card = q
    have h : (Finset.univ.filter (fun c : Fin (q+1) => c ≠ 0)) = Finset.univ.erase 0 := by
      ext c
      simp
    rw [h]
    simp
  have hQ2 : Q2.card = q * P0.card := by
    have hbij : Q2.card = (NZ ×ˢ P0).card := by
      refine Finset.card_bij
        (fun p _ => (p.2 idxLast, (dropLast (dropLast p.1), dropLast (dropLast p.2)))) ?_ ?_ ?_
      · intro p hp
        simp only [Q2, P2, P0, NZ, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
          true_and] at hp ⊢
        exact ⟨hp.2.1, goodPair_dropLast (goodPair_dropLast hp.1)⟩
      · intro p₁ h1 p₂ h2 heq
        simp only [Q2, P2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        have hc : p₁.2 idxLast = p₂.2 idxLast := congrArg Prod.fst heq
        have hH0 : dropLast (dropLast p₁.1) = dropLast (dropLast p₂.1) := congrArg (fun x => x.2.1) heq
        have hV0 : dropLast (dropLast p₁.2) = dropLast (dropLast p₂.2) := congrArg (fun x => x.2.2) heq
        have hHlast1 : p₁.1 idxLast = 0 := by
          by_contra hne
          have := h1.1.2.2 idxLast idxLast hne h1.2.1; omega
        have hHlast2 : p₂.1 idxLast = 0 := by
          by_contra hne
          have := h2.1.2.2 idxLast idxLast hne h2.2.1; omega
        have hVpen1 : p₁.2 idxPen = 0 := by
          by_contra hne
          exact h1.2.1 (h1.1.2.1 idxPen idxLast (by simp [idxPen, idxLast]) hne)
        have hVpen2 : p₂.2 idxPen = 0 := by
          by_contra hne
          exact h2.2.1 (h2.1.2.1 idxPen idxLast (by simp [idxPen, idxLast]) hne)
        have hH1 : dropLast p₁.1 = dropLast p₂.1 := by
          rw [← appendEntry_dropLast (dropLast p₁.1), ← appendEntry_dropLast (dropLast p₂.1), hH0]
          change appendEntry _ (p₁.1 idxPen) = appendEntry _ (p₂.1 idxPen)
          rw [h1.2.2, h2.2.2]
        have hV1 : dropLast p₁.2 = dropLast p₂.2 := by
          rw [← appendEntry_dropLast (dropLast p₁.2), ← appendEntry_dropLast (dropLast p₂.2), hV0]
          change appendEntry _ (p₁.2 idxPen) = appendEntry _ (p₂.2 idxPen)
          rw [hVpen1, hVpen2]
        exact Prod.ext
          (by rw [← appendEntry_dropLast p₁.1, ← appendEntry_dropLast p₂.1, hH1, hHlast1, hHlast2])
          (by rw [← appendEntry_dropLast p₁.2, ← appendEntry_dropLast p₂.2, hV1, hc])
      · rintro ⟨c, ⟨dH, dV⟩⟩ hcd
        simp only [NZ, P0, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hcd
        refine ⟨(appendEntry (appendEntry dH 0) 0, appendEntry (appendEntry dV 0) c), ?_, ?_⟩
        · simp only [Q2, P2, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨goodPair_appendEntry_zero_nz hcd.2 c, ?_, ?_⟩
          · simpa [idxLast, appendEntry_last] using hcd.1
          · simp [idxPen, appendEntry]
        · exact Prod.ext (by simp [idxLast, appendEntry_last])
            (Prod.ext (by simp [dropLast_appendEntry]) (by simp [dropLast_appendEntry]))
    rw [hbij, Finset.card_product, hNZ]
  have hQ3 : Q3.card = q * F1.card := by
    have hbij : (NZ ×ˢ F1).card = Q3.card := by
      refine Finset.card_bij
        (fun cd _ =>
          if cd.2 (Fin.last N) = 0 then
            (appendEntry cd.2 cd.1, fun _ => 0)
          else
            (appendEntry cd.2 0, appendEntry (fun _ => 0) cd.1)) ?_ ?_ ?_
      · rintro ⟨c, d⟩ hcd
        simp only [NZ, F1, Q3, P2, Finset.mem_product, Finset.mem_filter, Finset.mem_univ,
          true_and] at hcd ⊢
        by_cases hlast : d (Fin.last N) = 0
        · rw [if_pos hlast]
          have hNoAdjH : NoAdj (appendEntry d c) := by
            intro i j hij hni
            by_cases hj : j.val < N + 1
            · have hi : i.val < N + 1 := by omega
              simp only [appendEntry, dif_pos hi, dif_pos hj] at hni ⊢
              exact hcd.2 ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij hni
            · have hi : i.val = N := by have := j.isLt; omega
              have hi1 : i.val < N + 1 := by omega
              simp only [appendEntry, dif_pos hi1] at hni
              have hieq : (⟨i.val, hi1⟩ : Fin (N + 1)) = Fin.last N := Fin.ext (by simp [hi])
              rw [hieq, hlast] at hni
              exact absurd rfl hni
          refine ⟨⟨hNoAdjH, fun _ _ _ h => absurd rfl h, fun _ _ _ h => absurd rfl h⟩,
            Or.inl ⟨rfl, by simpa [idxLast, appendEntry_last] using hcd.1⟩⟩
        · rw [if_neg hlast]
          have hNoAdjV : NoAdj (appendEntry (fun _ : Fin (N + 1) => (0 : Fin (q+1))) c) := by
            intro i j hij hni
            by_cases hi : i.val < N + 1
            · simp only [appendEntry, dif_pos hi] at hni
              exact absurd rfl hni
            · have := j.isLt; omega
          have hHV : ∀ i j : Fin (N + 2), appendEntry d 0 i ≠ 0 →
              appendEntry (fun _ : Fin (N + 1) => (0 : Fin (q+1))) c j ≠ 0 → i.val < j.val := by
            intro i j hi hj
            have hi1 : i.val < N + 1 := by
              by_contra h; simp [appendEntry, h] at hi
            have hj1 : ¬ j.val < N + 1 := by
              intro h; simp [appendEntry, h] at hj
            omega
          refine ⟨⟨noAdj_appendEntry_zero hcd.2, hNoAdjV, hHV⟩, Or.inr ⟨?_, ?_⟩⟩
          · simpa [idxLast, appendEntry_last] using hcd.1
          · simp only [idxPen, appendEntry, dif_pos (Nat.lt_succ_self N)]
            exact hlast
      · rintro ⟨c₁, d₁⟩ h1 ⟨c₂, d₂⟩ h2 heq
        simp only [NZ, F1, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        by_cases hl1 : d₁ (Fin.last N) = 0 <;> by_cases hl2 : d₂ (Fin.last N) = 0
        · rw [if_pos hl1, if_pos hl2] at heq
          have hH := congrArg Prod.fst heq
          have hd : d₁ = d₂ := by
            have := congrArg dropLast hH
            rwa [dropLast_appendEntry, dropLast_appendEntry] at this
          have hc : c₁ = c₂ := by
            have := congrFun hH idxLast
            simpa [idxLast, appendEntry_last] using this
          exact Prod.ext hc hd
        · rw [if_pos hl1, if_neg hl2] at heq
          have hV := congrFun (congrArg Prod.snd heq) idxLast
          simp only [idxLast, appendEntry_last] at hV
          exact absurd hV.symm h2.1
        · rw [if_neg hl1, if_pos hl2] at heq
          have hV := congrFun (congrArg Prod.snd heq) idxLast
          simp only [idxLast, appendEntry_last] at hV
          exact absurd hV h1.1
        · rw [if_neg hl1, if_neg hl2] at heq
          have hH := congrArg Prod.fst heq
          have hV := congrArg Prod.snd heq
          have hd : d₁ = d₂ := by
            have := congrArg dropLast hH
            rwa [dropLast_appendEntry, dropLast_appendEntry] at this
          have hc : c₁ = c₂ := by
            have := congrFun hV idxLast
            simpa [idxLast, appendEntry_last] using this
          exact Prod.ext hc hd
      · rintro ⟨dH, dV⟩ hp
        simp only [Q3, P2, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases hp.2 with ⟨hv0, hhne⟩ | ⟨hvne, hpenne⟩
        · have hVzero : dV = fun _ => 0 := by
            funext j
            by_contra hj
            have hlt := hp.1.2.2 idxLast j hhne hj
            have hjlt := j.isLt
            simp only [idxLast, Fin.val_last] at hlt
            omega
          have hHpen : dH idxPen = 0 := by
            by_contra hne
            exact hhne (hp.1.1 idxPen idxLast (by simp [idxPen, idxLast]) hne)
          refine ⟨(dH idxLast, dropLast dH), ?_, ?_⟩
          · simp only [NZ, F1, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hhne, noAdj_dropLast hp.1.1⟩
          · have hl : dropLast dH (Fin.last N) = 0 := hHpen
            rw [if_pos hl]
            exact Prod.ext (appendEntry_dropLast dH) hVzero.symm
        · have hHlast : dH idxLast = 0 := by
            by_contra hne
            have := hp.1.2.2 idxLast idxLast hne hvne; omega
          have hVinit : dropLast dV = fun _ => 0 := by
            funext j
            by_contra hj
            have hlt := hp.1.2.2 idxPen j.castSucc hpenne hj
            have hjlt := j.isLt
            simp only [idxPen, Fin.val_castSucc] at hlt
            omega
          refine ⟨(dV idxLast, dropLast dH), ?_, ?_⟩
          · simp only [NZ, F1, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hvne, noAdj_dropLast hp.1.1⟩
          · have hl : dropLast dH (Fin.last N) ≠ 0 := hpenne
            rw [if_neg hl]
            exact Prod.ext
              (by rw [← hHlast]; exact appendEntry_dropLast dH)
              (by rw [← hVinit]; exact appendEntry_dropLast dV)
    rw [← hbij, Finset.card_product, hNZ]
  rw [← hunion, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩),
    Finset.card_union_of_disjoint hdisj12, hQ1, hQ2, hQ3]

end TriangleArrays

namespace TriangleArrays

/-- A partition of the board whose edges between different parts form a matching. -/
abbrev Pattern (L : ℕ) := {P : Setoid (Cell (L+1)) // rawValid (Quotient.mk P)}
abbrev Blocks {L : ℕ} (P : Pattern L) := Quotient P.val
noncomputable def blockCount {L : ℕ} (P : Pattern L) := Nat.card (Blocks P)

instance patternFinite (L : ℕ) : Finite (Pattern L) := by
  classical
  apply Finite.of_injective (fun P : Pattern L => P.val.r)
  intro P Q eq
  change P.val.r=Q.val.r at eq
  exact Subtype.ext (Setoid.ext (fun x y => Iff.of_eq (congrFun (congrFun eq x) y)))

noncomputable instance patternFintype (L : ℕ) : Fintype (Pattern L) := Fintype.ofFinite _

private theorem raw_injective {A B : Type*} {m : ℕ} (f : A ↪ B) (w : Cell m → A) :
    rawValid (f ∘ w) ↔ rawValid w := by
  simp only [rawValid_iff,Function.comp_apply,ne_eq,f.injective.eq_iff]

def label {L q : ℕ} (p : (P : Pattern L) × (Blocks P ↪ Fin q)) :
    {w : Cell (L+1) → Fin q // rawValid w} :=
  ⟨p.2 ∘ Quotient.mk p.1.val,(raw_injective p.2 _).2 p.1.property⟩

theorem label_rel {L q : ℕ} (P : Pattern L) (e : Blocks P ↪ Fin q) (u v : Cell (L+1)) :
    (label ⟨P,e⟩).val u = (label ⟨P,e⟩).val v ↔ P.val.r u v := by
  change e (Quotient.mk P.val u) = e (Quotient.mk P.val v) ↔ _
  rw [e.injective.eq_iff]
  exact Quotient.eq

theorem label_bijective (L q : ℕ) : Function.Bijective (@label L q) := by
  constructor
  · rintro ⟨P,e⟩ ⟨Q,f⟩ he
    have epq : P=Q := by
      apply Subtype.ext
      apply Setoid.ext
      intro u v
      rw [←label_rel P e,←label_rel Q f,he]
    subst Q
    have ef : e=f := by
      apply DFunLike.ext
      intro c
      induction c using Quotient.inductionOn with
      | _ x => exact congrFun (congrArg Subtype.val he) x
    rw [ef]
  · rintro ⟨w,hw⟩
    let P := Setoid.ker w
    let e : Quotient P ↪ Fin q :=
      ⟨Quotient.lift w (fun _ _ h => h),by
        intro a b
        induction a using Quotient.inductionOn with
        | _ x =>
          induction b using Quotient.inductionOn with
          | _ y => exact fun h => Quotient.sound h⟩
    have hv : rawValid (Quotient.mk P) := (raw_injective e _).1 hw
    exact ⟨⟨⟨P,hv⟩,e⟩,rfl⟩

/-- A labeled array is an admissible partition and an injection of its
parts into the available colors. -/
theorem raw_partition_sum (L q : ℕ) :
    rawCount L q = ∑ P : Pattern L, q.descFactorial (blockCount P) := by
  classical
  let (P : Pattern L) : Fintype (Blocks P) := Fintype.ofFinite _
  rw [rawCount,←Nat.card_congr (Equiv.ofBijective label (label_bijective L q)),Nat.card_eq_fintype_card]
  simp [Fintype.card_sigma,blockCount,Nat.card_eq_fintype_card,Fintype.card_embedding_eq]

noncomputable def patternCount (L q : ℕ) : ℕ :=
  ∑ P : Pattern L, if blockCount P ≤ q then 1 else 0

theorem blocks_positive {L : ℕ} (P : Pattern L) : 0 < blockCount P := by
  let : Nonempty (Blocks P) := ⟨Quotient.mk P.val (topCell (Nat.succ_pos L))⟩
  exact Nat.card_pos

/-- Four-color orbit count. Each partition with r blocks has q falling r
labelings. The scalar identity follows for all positive r. -/
theorem four_colors (L : ℕ) :
    24 * patternCount L 4 = rawCount L 4 + 6*rawCount L 2 + 8*rawCount L 1 := by
  have weights (r : ℕ) (hr : 0<r) :
      24*(if r≤4 then 1 else 0) =
        (4:ℕ).descFactorial r+6*(2:ℕ).descFactorial r+8*(1:ℕ).descFactorial r := by
    by_cases h : r≤4
    · interval_cases r <;> decide
    · rw [if_neg h,Nat.descFactorial_of_lt (by omega : 4<r),
          Nat.descFactorial_of_lt (by omega : 2<r),Nat.descFactorial_of_lt (by omega : 1<r)]
  simp only [patternCount,raw_partition_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun P _ => weights _ (blocks_positive P))

end TriangleArrays

namespace TriangleArrays

def FirstAppearance {m q : ℕ} (w : Cell m → Fin q) : Prop :=
  ∀ u c, c < w u → ∃ v, cellIdx v < cellIdx u ∧ w v = c

abbrev Canonical (L q : ℕ) :=
  {w : Cell (L+1) → Fin q // rawValid w ∧ FirstAppearance w}

noncomputable def count (L q : ℕ) := Nat.card (Canonical L q)

private theorem witnessed {L : ℕ} (P : Pattern L) (a : Blocks P) :
    ∃ i : ℕ, ∃ u : Cell (L+1), cellIdx u=i ∧ Quotient.mk P.val u=a := by
  induction a using Quotient.inductionOn with
  | _ u => exact ⟨cellIdx u,u,rfl,rfl⟩

private noncomputable def first {L : ℕ} (P : Pattern L) (a : Blocks P) : ℕ := by
  classical exact Nat.find (witnessed P a)

private theorem first_spec {L : ℕ} (P : Pattern L) (a : Blocks P) :
    ∃ u : Cell (L+1), cellIdx u=first P a ∧ Quotient.mk P.val u=a := by
  classical exact Nat.find_spec (witnessed P a)

private theorem first_le {L : ℕ} (P : Pattern L) (u : Cell (L+1)) :
    first P (Quotient.mk P.val u) ≤ cellIdx u := by
  classical exact Nat.find_min' (witnessed P _) ⟨u,rfl,rfl⟩

private theorem first_injective {L : ℕ} (P : Pattern L) : Function.Injective (first P) := by
  intro a b eq
  obtain ⟨u,iu,ru⟩ := first_spec P a
  obtain ⟨v,iv,rv⟩ := first_spec P b
  obtain rfl := cellIdx_injective (iu.trans (eq.trans iv.symm))
  exact ru.symm.trans rv

private theorem rank_exists {L : ℕ} (P : Pattern L) :
    ∃ e : Blocks P ≃ Fin (blockCount P), ∀ a b, e a < e b ↔ first P a < first P b := by
  classical
  let : Fintype (Blocks P) := Fintype.ofFinite _
  let vals := Finset.univ.image (first P)
  let f (a : Blocks P) : ↥vals := ⟨first P a,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have bij : Function.Bijective f := by
    constructor
    · exact fun _ _ eq => first_injective P (congrArg Subtype.val eq)
    · rintro ⟨i,hi⟩
      obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hi
      exact ⟨a,Subtype.ext ha⟩
  let e := Equiv.ofBijective f bij
  have card : vals.card=blockCount P := by
    have eq := Fintype.card_congr e
    simpa [blockCount,Nat.card_eq_fintype_card] using eq.symm
  let ord := vals.orderIsoOfFin card
  exact ⟨e.trans ord.symm.toEquiv,fun _ _ => ord.symm.lt_iff_lt⟩

private theorem canonical_unique {L q : ℕ} {w z : Cell (L+1) → Fin q}
    (hw : FirstAppearance w) (hz : FirstAppearance z)
    (same : ∀ u v, w u=w v ↔ z u=z v) : w=z := by
  have all (n : ℕ) : ∀ u, cellIdx u=n → w u=z u := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro u index
      apply le_antisymm
      · by_contra! lt
        obtain ⟨v,earlier,hv⟩ := hw u (z u) lt
        have atV := ih (cellIdx v) (index ▸ earlier) v rfl
        have zu : z u=z v := hv ▸ atV
        exact lt.ne ((same u v).2 zu ▸ hv).symm
      · by_contra! lt
        obtain ⟨v,earlier,hv⟩ := hz u (w u) lt
        have atV := ih (cellIdx v) (index ▸ earlier) v rfl
        have wu : w u=w v := hv ▸ atV.symm
        exact lt.ne ((same u v).1 wu ▸ hv).symm
  exact funext (fun u => all (cellIdx u) u rfl)

private theorem kernelPattern {L q : ℕ} (w : Cell (L+1) → Fin q) (h : rawValid w) :
    ∃ P : Pattern L, blockCount P≤q ∧ ∀ u v, P.val.r u v ↔ w u=w v := by
  obtain ⟨⟨P,e⟩,eq⟩ := (label_bijective L q).2 ⟨w,h⟩
  have hq : Nat.card (Blocks P) ≤ Nat.card (Fin q) := Nat.card_le_card_of_injective _ e.injective
  refine ⟨P,by simpa [blockCount] using hq,?_⟩
  intro u v
  rw [←label_rel P e,eq]

noncomputable def forget {L q : ℕ} (w : Canonical L q) : {P : Pattern L // blockCount P≤q} :=
  ⟨(kernelPattern w.val w.2.1).choose,(kernelPattern w.val w.2.1).choose_spec.1⟩

private theorem forget_rel {L q : ℕ} (w : Canonical L q) (u v : Cell (L+1)) :
    (forget w).val.val.r u v ↔ w.val u=w.val v :=
  (kernelPattern w.val w.2.1).choose_spec.2 u v

/-- Each partition with at most q classes has exactly one first-appearance labeling. -/
theorem forget_bijective (L q : ℕ) : Function.Bijective (@forget L q) := by
  constructor
  · intro w z eq
    apply Subtype.ext
    apply canonical_unique w.2.2 z.2.2
    intro u v
    rw [←forget_rel w,←forget_rel z,eq]
  · rintro ⟨P,bound⟩
    obtain ⟨ord,sorted⟩ := rank_exists P
    let e : Blocks P ↪ Fin q := ord.toEmbedding.trans (Fin.castLEEmb bound)
    let w := label ⟨P,e⟩
    have canon : FirstAppearance w.val := by
      intro u c small
      change c.val < (ord (Quotient.mk P.val u)).val at small
      let i : Fin (blockCount P) := ⟨c.val,lt_trans small (ord _).isLt⟩
      let a := ord.symm i
      have earlier : first P a < first P (Quotient.mk P.val u) := by
        apply (sorted _ _).1
        change ord (ord.symm i) < _
        rw [ord.apply_symm_apply]
        exact small
      obtain ⟨v,iv,rv⟩ := first_spec P a
      refine ⟨v,by rw [iv]; exact lt_of_lt_of_le earlier (first_le P u),?_⟩
      apply Fin.ext
      change (ord (Quotient.mk P.val v)).val=c.val
      simp [rv,a,i]
    let result : Canonical L q := ⟨w.val,w.2,canon⟩
    refine ⟨result,Subtype.ext (Subtype.ext (Setoid.ext (fun u v => ?_)))⟩
    exact (forget_rel result u v).trans (label_rel P e u v)

theorem canonical_count (L q : ℕ) : count L q = patternCount L q := by
  classical
  rw [count,Nat.card_congr (Equiv.ofBijective forget (forget_bijective L q)),Nat.card_eq_fintype_card,
      Fintype.card_subtype,patternCount,Finset.sum_boole]
  simp

end TriangleArrays

namespace TriangleArrays
open PowerSeries

abbrev RingSeries := ℤ⟦X⟧

def series (f : ℕ → ℕ) (k : ℕ) : RingSeries := mk (fun n => (f (n+k) : ℤ))

theorem series_step (f : ℕ → ℕ) (k : ℕ) :
    series f k = C (f k : ℤ) + X * series f (k+1) := by
  ext n
  cases n with
  | zero => simp [series]
  | succ n =>
    simp only [series,map_add,coeff_mk,coeff_C,coeff_succ_X_mul,Nat.succ_ne_zero,if_false,zero_add]
    rw [Nat.succ_add,Nat.add_succ]

noncomputable def denominator (q : ℕ) : RingSeries := 1-X-C (q:ℤ)*X^2

theorem single_series (q : ℕ) :
    denominator q * series (singleCount q) 0 = 1+C (q:ℤ)*X := by
  let f := singleCount q
  have h₀ := series_step f 0
  have h₁ := series_step f 1
  change series f 0 = C (singleCount q 0:ℤ) + X * series f 1 at h₀
  change series f 1 = C (singleCount q 1:ℤ) + X * series f 2 at h₁
  rw [singleCount_zero] at h₀
  rw [singleCount_one] at h₁
  push_cast at h₀ h₁
  simp only [map_add,map_one] at h₀ h₁
  have recur : series f 2 = series f 1 + C (q:ℤ)*series f 0 := by
    ext n
    simp only [series,map_add,coeff_mk,coeff_C_mul,Nat.add_zero]
    exact_mod_cast singleCount_add_two (q:=q) n
  change (1-X-C (q:ℤ)*X^2)*series f 0 = _
  linear_combination (1-X)*h₀ + X*h₁ + X^2*recur

theorem pair_series (q : ℕ) :
    denominator q ^ 2 * series (pairCount q) 0 = (1-X)*(1+C (q:ℤ)*X)^2 := by
  let f := singleCount q
  let g := pairCount q
  let Q : RingSeries := C (q:ℤ)
  have f₀ := series_step f 0
  have g₀ := series_step g 0
  have g₁ := series_step g 1
  change series f 0 = C (singleCount q 0:ℤ) + X * series f 1 at f₀
  change series g 0 = C (pairCount q 0:ℤ) + X * series g 1 at g₀
  change series g 1 = C (pairCount q 1:ℤ) + X * series g 2 at g₁
  rw [singleCount_zero] at f₀
  rw [pairCount_zero] at g₀
  rw [pairCount_one] at g₁
  push_cast at f₀ g₀ g₁
  simp only [map_add,map_mul,map_ofNat,map_one] at f₀ g₀ g₁
  have recur : series g 2 = series g 1 + Q*series g 0 + Q*series f 1 := by
    ext n
    simp only [series,Q,map_add,coeff_mk,coeff_C_mul,Nat.add_zero]
    exact_mod_cast pairCount_add_two (q:=q) n
  have mix : denominator q * series g 0 = 1+Q*X+Q*X*series f 0 := by
    unfold denominator
    dsimp only [Q] at *
    linear_combination (1-X)*g₀ + X*g₁ + X^2*recur - C (q:ℤ)*X*f₀
  have single := single_series q
  change denominator q * series f 0 = 1+Q*X at single
  change denominator q ^ 2 * series g 0 = (1-X)*(1+Q*X)^2
  unfold denominator at *
  dsimp only [Q] at *
  linear_combination (1-X-C (q:ℤ)*X^2)*mix + C (q:ℤ)*X*single

end TriangleArrays

namespace TriangleArrays
open Finset

/-- Forward differences in the number of available colors. -/
def difference : ℕ → (ℕ → ℤ) → ℕ → ℤ
  | 0, f, x => f x
  | r+1, f, x => difference r (fun j => f (j+1)-f j) x

private theorem diff_zero (r x : ℕ) : difference r (fun _ => 0) x=0 := by
  induction r with
  | zero => rfl
  | succ r ih => simpa [difference] using ih

private theorem diff_scale (r : ℕ) (t : ℤ) (f : ℕ → ℤ) (x : ℕ) :
    difference r (fun j => t*f j) x = t*difference r f x := by
  induction r generalizing f with
  | zero => rfl
  | succ r ih => simpa only [difference,mul_sub] using ih (fun j => f (j+1)-f j)

private theorem diff_sum {I : Type*} [Fintype I] (r : ℕ) (F : I → ℕ → ℤ) (x : ℕ) :
    difference r (fun j => ∑ i, F i j) x = ∑ i, difference r (F i) x := by
  induction r generalizing F with
  | zero => rfl
  | succ r ih =>
    simp only [difference,←sum_sub_distrib]
    exact ih (fun i j => F i (j+1)-F i j)

private theorem diff_choose (r s : ℕ) :
    difference r (fun j => (j.choose s:ℤ)) 0 = if r=s then 1 else 0 := by
  induction r generalizing s with
  | zero =>
    cases s <;> simp [difference]
  | succ r ih =>
    cases s with
    | zero => simp [difference,diff_zero]
    | succ s =>
      have steps : (fun j : ℕ => ((j+1).choose (s+1):ℤ) - j.choose (s+1)) =
          (fun j => (j.choose s:ℤ)) := by
        funext j
        rw [Nat.choose_succ_succ,Nat.cast_add]
        ring
      simpa only [difference,steps,Nat.succ.injEq] using ih s

noncomputable def exactParts (L r : ℕ) : ℤ :=
  ∑ P : Pattern L, if blockCount P=r then 1 else 0

theorem difference_counts (L r : ℕ) :
    difference r (fun j => (rawCount L j:ℤ)) 0 = (r.factorial:ℤ)*exactParts L r := by
  have form : (fun j : ℕ => (rawCount L j:ℤ)) =
      fun j => ∑ P : Pattern L, ((blockCount P).factorial:ℤ)*(j.choose (blockCount P):ℤ) := by
    funext j
    simp [raw_partition_sum,Nat.descFactorial_eq_factorial_mul_choose]
  rw [form,diff_sum]
  simp_rw [diff_scale,diff_choose]
  rw [exactParts,mul_sum]
  apply sum_congr rfl
  intro P _
  by_cases same : r=blockCount P
  · simp [same]
  · simp [same,Ne.symm same]

/-- All canonical palette counts are explicit finite differences of labeled counts. -/
theorem full_palette (L q : ℕ) : (count L q : ℤ) =
    ∑ r ∈ range (q+1), difference r (fun j => (rawCount L j:ℤ)) 0 / (r.factorial:ℤ) := by
  have cancel (r : ℕ) : difference r (fun j => (rawCount L j:ℤ)) 0 / (r.factorial:ℤ) =
      exactParts L r := by
    rw [difference_counts,Int.mul_ediv_cancel_left]
    exact_mod_cast (Nat.factorial_ne_zero r)
  simp_rw [cancel]
  rw [canonical_count,patternCount,Nat.cast_sum]
  unfold exactParts
  rw [sum_comm]
  apply sum_congr rfl
  intro P _
  simp [Finset.mem_range]

end TriangleArrays

namespace TriangleArrays
open PowerSeries

theorem zero_pair (n : ℕ) : pairCount 0 n = 1 := by
  cases n with
  | zero => exact pairCount_zero 0
  | succ n =>
    induction n with
    | zero => simpa using pairCount_one 0
    | succ n ih => simpa only [Nat.zero_mul,Nat.add_zero] using (pairCount_add_two (q:=0) n).trans (by simpa using ih)

theorem six_count (L : ℕ) :
    6*count L 4 = pairCount 3 L + 3*pairCount 1 L + 2 := by
  have eq := four_colors L
  rw [←canonical_count,raw_seams L 3,raw_seams L 1,raw_seams L 0,zero_pair] at eq
  omega

noncomputable def allFour : RingSeries := series (fun L => count L 4) 0
noncomputable def ones : RingSeries := mk (fun _ => (1:ℤ))

private theorem one_series : (1-X)*ones=1 := by
  rw [sub_mul,one_mul]
  ext n
  cases n with
  | zero => simp [ones]
  | succ n => simp [ones,coeff_succ_X_mul,coeff_one]

private theorem four_mix :
    6*allFour = series (pairCount 3) 0 + 3*series (pairCount 1) 0 + 2*ones := by
  ext n
  have h := six_count n
  simp only [←map_ofNat (C : ℤ →+* RingSeries),coeff_C_mul,map_add,series,coeff_mk,
      allFour,ones,Nat.add_zero]
  exact_mod_cast h

noncomputable def denFour (x : RingSeries) :=
  (1-x)*(1-x-x^2)^2*(1-x-3*x^2)^2

noncomputable def numFour (x : RingSeries) :=
  x*(43 - 110*x - 174*x^2 + 486*x^3 + 303*x^4 - 706*x^5 - 310*x^6 + 318*x^7 + 153*x^8)

private theorem unshifted :
    6*denFour X*allFour =
      (1-X)^2*(1-X-X^2)^2*(1+3*X)^2 +
      3*(1-X)^2*(1-X-3*X^2)^2*(1+X)^2 +
      2*(1-X-X^2)^2*(1-X-3*X^2)^2 := by
  let a := series (pairCount 3) 0
  let b := series (pairCount 1) 0
  have ha := pair_series 3
  have hb := pair_series 1
  norm_num [denominator] at ha hb
  have hm : 6*allFour = a+3*b+2*ones := four_mix
  change (1-X-3*X^2)^2*a = _ at ha
  change (1-X-X^2)^2*b = _ at hb
  unfold denFour
  linear_combination
    (1-X)*(1-X-X^2)^2*(1-X-3*X^2)^2*hm +
    (1-X)*(1-X-X^2)^2*ha +
    3*(1-X)*(1-X-3*X^2)^2*hb +
    2*(1-X-X^2)^2*(1-X-3*X^2)^2*one_series

/-- The source numbers its four-color arrays from n=1, with side n+4. -/
noncomputable def hardin (n : ℕ) := if n=0 then 0 else count (n+3) 4

private theorem first_four :
    count 0 4 = 1 ∧ count 1 4 = 3 ∧ count 2 4 = 7 ∧ count 3 4 = 17 := by
  have h₀ := six_count 0
  have h₁ := six_count 1
  have h₂ := six_count 2
  have h₃ := six_count 3
  have ps₂ (q : ℕ) := pairCount_add_two (q:=q) 0
  have ps₃ (q : ℕ) := pairCount_add_two (q:=q) 1
  have fs₂ (q : ℕ) := singleCount_add_two (q:=q) 0
  simp only [pairCount_zero,pairCount_one,singleCount_zero,singleCount_one,Nat.zero_add] at ps₂ ps₃ fs₂ h₀ h₁
  have a := ps₂ 3
  have b := ps₂ 1
  have c := ps₃ 3
  have d := ps₃ 1
  have e := fs₂ 3
  have f := fs₂ 1
  norm_num at a b c d e f h₀ h₁ h₂ h₃
  omega

theorem four_gf : denFour X * series hardin 0 = numFour X := by
  let c (i : ℕ) := count i 4
  obtain ⟨c₀,c₁,c₂,c₃⟩ := first_four
  have s₀ := series_step c 0
  have s₁ := series_step c 1
  have s₂ := series_step c 2
  have s₃ := series_step c 3
  have h := series_step hardin 0
  have tail : series hardin 1 = series c 4 := by
    ext n
    simp [series,hardin,c,Nat.add_assoc]
  rw [tail] at h
  simp only [hardin,if_pos,zero_add,Nat.cast_zero,map_zero] at h
  change allFour = _ at s₀
  simp only [c,c₀,c₁,c₂,c₃,Nat.cast_ofNat,Nat.cast_one,map_ofNat,map_one] at s₀ s₁ s₂ s₃
  have shift : allFour = 1+3*X+7*X^2+17*X^3 + X^3*series hardin 0 := by
    linear_combination s₀ + X*s₁ + X^2*s₂ + X^3*s₃ - X^3*h
  have mult : 6*X^3*(denFour X * series hardin 0) = 6*X^3*numFour X := by
    have eq := unshifted
    rw [shift] at eq
    unfold denFour numFour at *
    linear_combination eq
  have six : (6:RingSeries) ≠ 0 := by
    rw [←map_ofNat (C : ℤ →+* RingSeries),←map_zero (C : ℤ →+* RingSeries)]
    exact fun h => (by decide : (6:ℤ) ≠ 0) (C_injective h)
  exact mul_left_cancel₀ (by
    apply mul_ne_zero six
    exact pow_ne_zero _ (X_ne_zero : (X:RingSeries) ≠ 0)) mult

end TriangleArrays

namespace TriangleArrays
open PowerSeries

private theorem expanded :
    let S := series hardin 0
    S - 5 • (S*X^1) + 2 • (S*X^2) + 22 • (S*X^3) - 21 • (S*X^4) -
      35 • (S*X^5) + 34 • (S*X^6) + 26 • (S*X^7) - 15 • (S*X^8) - 9 • (S*X^9) =
    43 • X^1 - 110 • X^2 - 174 • X^3 + 486 • X^4 + 303 • X^5 - 706 • X^6 -
       310 • X^7 + 318 • X^8 + 153 • X^9 := by
  dsimp only
  have h := four_gf
  unfold denFour numFour at h
  simp only [nsmul_eq_mul]
  linear_combination h

noncomputable def residual (n : ℕ) : ℤ :=
  (hardin n:ℤ) - 5*hardin (n-1) + 2*hardin (n-2) + 22*hardin (n-3) -
    21*hardin (n-4) - 35*hardin (n-5) + 34*hardin (n-6) + 26*hardin (n-7) -
    15*hardin (n-8) - 9*hardin (n-9)

/-- Hardin's empirical recurrence at every applicable index, with the
boundary discrepancy using Barker's zero constant coefficient. -/
theorem recurrence {n : ℕ} (hn : 9≤n) : residual n = if n=9 then 153 else 0 := by
  have e := congrArg (coeff n) expanded
  simp only [map_add,map_sub,map_nsmul,coeff_mul_X_pow',coeff_X_pow,series,coeff_mk,Nat.add_zero] at e
  simp only [nsmul_eq_mul,Nat.cast_ofNat] at e
  unfold residual
  by_cases boundary : n=9
  · subst n
    norm_num at e ⊢
    exact e
  · rw [if_neg boundary]
    simp (disch := omega) only [if_pos,if_neg,mul_zero,sub_zero,add_zero] at e
    exact e

end TriangleArrays

namespace TriangleArrays
open PowerSeries

theorem raw_zero (L : ℕ) : rawCount L 0 = 0 := by
  let : IsEmpty {w : Cell (L+1) → Fin 0 // rawValid w} :=
    ⟨fun w => Fin.elim0 (w.val (topCell (Nat.succ_pos L)))⟩
  exact Nat.card_of_isEmpty

/-- Both empirical claims about the original, row-major four-color arrays
in A194773. The first defined homogeneous recurrence is at n=10. -/
theorem four_color_conjectures :
    denFour X * series hardin 0 = numFour X ∧
    ∀ n : ℕ, 10≤n → (hardin n:ℤ) =
      5*hardin (n-1) - 2*hardin (n-2) - 22*hardin (n-3) + 21*hardin (n-4) +
      35*hardin (n-5) - 34*hardin (n-6) - 26*hardin (n-7) + 15*hardin (n-8) + 9*hardin (n-9) := by
  refine ⟨four_gf,?_⟩
  intro n hn
  have h := recurrence (n:=n) (by omega)
  rw [if_neg (by omega : n≠9),residual] at h
  linarith only [h]

end TriangleArrays
