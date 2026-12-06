import OMAStatements.S_oeis_a164338
import Mathlib

namespace RATSTwoCycles
open OMA.S_oeis_a164338

/-- Three blocks of equal length, least significant block first. -/
def blocks (m a b c : ℕ) : List ℕ :=
  List.replicate m a ++ (List.replicate m b ++ List.replicate m c)

def repunit (m : ℕ) := Nat.ofDigits 10 (List.replicate m 1)

private lemma repunit_id (m : ℕ) : 9 * repunit m + 1 = 10 ^ m := by
  induction m with
  | zero => simp [repunit]
  | succ m ih =>
    have h : repunit (m + 1) = 1 + 10 * repunit m := by simp [repunit, List.replicate_succ, Nat.ofDigits_cons]
    rw [h, pow_succ, ← ih]; ring

private lemma replicate_value (d m : ℕ) :
    Nat.ofDigits 10 (List.replicate m d) = d * repunit m := by
  induction m with
  | zero => simp [repunit]
  | succ m ih =>
    have h : repunit (m + 1) = 1 + 10 * repunit m := by simp [repunit, List.replicate_succ, Nat.ofDigits_cons]
    rw [List.replicate_succ, Nat.ofDigits_cons, ih, h]; ring

private lemma block_value (m a b c : ℕ) :
    Nat.ofDigits 10 (blocks m a b c) = (a + 10 ^ m * (b + 10 ^ m * c)) * repunit m := by
  simp [blocks, Nat.ofDigits_append, replicate_value]
  ring

private lemma reverse_blocks (m a b c : ℕ) : (blocks m a b c).reverse = blocks m c b a := by
  simp [blocks, List.reverse_append, List.append_assoc]

private lemma blocks_digits (m a b c : ℕ) (ha : 0 < a ∧ a < 10) (hb : 0 < b ∧ b < 10)
    (hc : 0 < c ∧ c < 10) : Nat.digits 10 (Nat.ofDigits 10 (blocks m a b c)) = blocks m a b c := by
  apply Nat.digits_ofDigits _ (by decide)
  · intro x hx
    simp only [blocks, List.mem_append, List.mem_replicate] at hx
    rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  · intro hn hz
    have h : 0 ∈ blocks m a b c := hz ▸ List.getLast_mem hn
    simp [blocks] at h
    omega

private lemma sort_to {l s : List ℕ} (hp : l.Perm s) (hs : s.Pairwise (· ≥ ·)) :
    (l.mergeSort fun a b => decide (b ≤ a)) = s :=
  ((List.mergeSort_perm _ _).trans hp).eq_of_pairwise' (List.pairwise_mergeSort' (· ≥ ·) _) hs

private lemma blocks_sorted (m a b c : ℕ) (hab : b ≤ a) (hbc : c ≤ b) :
    (blocks m a b c).Pairwise (· ≥ ·) := by
  have hac : c ≤ a := hbc.trans hab
  simp [blocks, List.pairwise_append, List.mem_replicate]
  aesop

private lemma fwd (m : ℕ) : rats (Nat.ofDigits 10 (blocks m 7 1 1)) = Nat.ofDigits 10 (blocks m 8 8 2) := by
  unfold rats
  dsimp only
  rw [blocks_digits _ _ _ _ (by decide) (by decide) (by decide), reverse_blocks]
  have h : Nat.ofDigits 10 (blocks m 7 1 1) + Nat.ofDigits 10 (blocks m 1 1 7) =
      Nat.ofDigits 10 (blocks m 8 2 8) := by
    simp only [block_value]; ring
  rw [h, blocks_digits _ _ _ _ (by decide) (by decide) (by decide)]
  congr 1
  apply sort_to _ (blocks_sorted _ _ _ _ (by decide) (by decide))
  exact List.Perm.append_left _ List.perm_append_comm

private lemma back (k : ℕ) :
    rats (Nat.ofDigits 10 (blocks (k+1) 8 8 2)) = Nat.ofDigits 10 (blocks (k+1) 7 1 1) := by
  let m := k + 1
  let t := List.replicate k 1 ++ (List.replicate m 7 ++ List.replicate m 1)
  let raw := (0 :: t) ++ [1]
  have mones : (1 :: t) = blocks m 1 7 1 := by simp [m, t, blocks, List.replicate_succ]
  have hlen : (0 :: t).length = m + m + m := by simp [t, m]; omega
  have raw_relation : Nat.ofDigits 10 raw + 1 = Nat.ofDigits 10 (blocks m 1 7 1) + 10 ^ (m+m+m) := by
    change Nat.ofDigits 10 ((0 :: t) ++ [1]) + 1 = _
    rw [Nat.ofDigits_append, Nat.ofDigits_singleton, hlen, ← mones]
    simp [Nat.ofDigits_cons]; omega
  have hsum : Nat.ofDigits 10 (blocks m 8 8 2) + Nat.ofDigits 10 (blocks m 2 8 8) = Nat.ofDigits 10 raw := by
    apply Nat.add_right_cancel (m := 1)
    rw [raw_relation]
    simp only [block_value, pow_add]
    linear_combination (norm := ring_nf) ((10^m)^2 + 10^m + 1) * (repunit_id m)
  have hd : Nat.digits 10 (Nat.ofDigits 10 raw) = raw := by
    apply Nat.digits_ofDigits _ (by decide)
    · intro x hx
      simp [raw, t] at hx
      omega
    · intro hn; simp [raw]
  have perm : raw.Perm (blocks m 7 1 1 ++ [0]) := by
    apply List.perm_iff_count.mpr
    intro i
    simp [raw, t, blocks, m, List.count_cons, List.count_replicate]
    split_ifs <;> omega
  have sorted : (blocks m 7 1 1 ++ [0]).Pairwise (· ≥ ·) := by
    simp [List.pairwise_append, blocks_sorted m 7 1 1 (by decide) (by decide)]
  change rats (Nat.ofDigits 10 (blocks m 8 8 2)) = Nat.ofDigits 10 (blocks m 7 1 1)
  unfold rats
  dsimp only
  rw [blocks_digits _ _ _ _ (by decide) (by decide) (by decide), reverse_blocks, hsum, hd,
    sort_to perm sorted, Nat.ofDigits_append_zero]

/-- In ordinary decimal notation the numbers with 2m ones followed by m sevens
and with m twos followed by 2m eights form a 2-cycle for every positive m. -/
theorem explicit_cycle (k : ℕ) :
    rats (Nat.ofDigits 10 (blocks (k+1) 7 1 1)) = Nat.ofDigits 10 (blocks (k+1) 8 8 2) ∧
    rats (Nat.ofDigits 10 (blocks (k+1) 8 8 2)) = Nat.ofDigits 10 (blocks (k+1) 7 1 1) :=
  ⟨fwd _, back _⟩

end RATSTwoCycles
