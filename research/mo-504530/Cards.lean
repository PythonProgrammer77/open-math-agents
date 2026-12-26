import Mathlib

/-! MO 504530. An explicit in-place card trick. Cards have numbers 0 to n-1.
No information about the order or location of the gap is needed to decode. -/

namespace CardTrick
open Finset

def score (s : Finset ℕ) (k : ℕ) : ℤ :=
  2 * ((s.filter (· < k)).card : ℤ) - (k : ℤ)

def first (f : ℕ → ℤ) : ℕ → ℕ
  | 0 => 0
  | n+1 => let p := first f n
           if f p < f (n+1) then n+1 else p

def last (f : ℕ → ℤ) : ℕ → ℕ
  | 0 => 0
  | n+1 => let p := last f n
           if f p ≤ f (n+1) then n+1 else p

def hide (n : ℕ) (s : Finset ℕ) := first (score s) n - 1
def reveal (n : ℕ) (s : Finset ℕ) := last (score s) n

theorem first_spec (f : ℕ → ℤ) (n : ℕ) :
    first f n ≤ n ∧ (∀ k ≤ n, f k ≤ f (first f n)) ∧
    ∀ k < first f n, f k < f (first f n) := by
  induction n with
  | zero => simp [first]
  | succ n ih =>
    obtain ⟨hle,hmax,he⟩ := ih
    rw [first]
    split_ifs with h
    · refine ⟨le_rfl,?_,fun k hk => lt_of_le_of_lt (hmax k (by omega)) h⟩
      intro k hk
      rcases Nat.eq_or_lt_of_le hk with rfl | hlt
      · exact le_rfl
      exact (hmax k (by omega)).trans h.le
    · refine ⟨by omega,?_,he⟩
      intro k hk
      rcases Nat.eq_or_lt_of_le hk with rfl | hlt
      · omega
      exact hmax k (by omega)

theorem last_spec (f : ℕ → ℤ) (n : ℕ) :
    last f n ≤ n ∧ (∀ k ≤ n, f k ≤ f (last f n)) ∧
    ∀ k ≤ n, last f n < k → f k < f (last f n) := by
  induction n with
  | zero => simp [last]
  | succ n ih =>
    obtain ⟨hle,hmax,he⟩ := ih
    rw [last]
    split_ifs with h
    · refine ⟨le_rfl,?_,fun k hk hl => by omega⟩
      intro k hk
      rcases Nat.eq_or_lt_of_le hk with rfl | hlt
      · exact le_rfl
      exact (hmax k (by omega)).trans h
    · refine ⟨by omega,?_,?_⟩
      · intro k hk
        rcases Nat.eq_or_lt_of_le hk with rfl | hlt
        · omega
        exact hmax k (by omega)
      · intro k hk hl
        rcases Nat.eq_or_lt_of_le hk with rfl | hlt
        · omega
        exact he k (by omega) hl

theorem increment (s : Finset ℕ) (i : ℕ) :
    score s (i+1) = score s i + if i ∈ s then 1 else -1 := by
  unfold score
  by_cases hi : i ∈ s
  · have he : s.filter (· < i+1) = insert i (s.filter (· < i)) := by
      ext a
      simp only [mem_filter,mem_insert]
      by_cases ha : a = i
      · simp [ha,hi]
      · simp [ha,show a < i+1 ↔ a < i by omega]
    rw [he,card_insert_of_notMem (by simp),if_pos hi]
    omega
  · have he : s.filter (· < i+1) = s.filter (· < i) := by
      ext a
      by_cases ha : a = i
      · simp [ha,hi]
      simp only [mem_filter,show a < i+1 ↔ a < i by omega]
    rw [he, if_neg hi]
    omega

theorem erase_effect (s : Finset ℕ) (i k : ℕ) (hi : i ∈ s) :
    score (s.erase i) k = score s k - if i < k then 2 else 0 := by
  unfold score
  have he : (s.erase i).filter (· < k) = (s.filter (· < k)).erase i := by
    ext
    simp [and_assoc]
  rw [he]
  split_ifs with h
  · have hm : i ∈ s.filter (· < k) := mem_filter.mpr ⟨hi,h⟩
    have hp := card_pos.mpr (show (s.filter (· < k)).Nonempty from ⟨_,hm⟩)
    rw [card_erase_of_mem hm]
    omega
  · rw [erase_eq_of_notMem (by simp [h])]
    omega

theorem roundtrip (n : ℕ) (s : Finset ℕ) (hs : ∀ i ∈ s, i < n) (hm : n < 2*s.card) :
    hide n s ∈ s ∧ reveal n (s.erase (hide n s)) = hide n s := by
  obtain ⟨hb,hbest,hstrict⟩ := first_spec (score s) n
  have hpos : 0 < score s n := by
    have he : s.filter (· < n) = s := filter_true_of_mem hs
    unfold score
    rw [he]
    omega
  have hz : score s 0 = 0 := by simp [score]
  have hp : 0 < first (score s) n := by
    have h := hbest n le_rfl
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he] at h
    omega
  let i := hide n s
  have hi : i+1 = first (score s) n := Nat.sub_add_cancel hp
  rw [← hi] at hb hbest hstrict
  have hstep := increment s i
  have hin : i ∈ s := by
    have h := hstrict i (by omega)
    by_contra hh
    rw [if_neg hh] at hstep
    omega
  rw [if_pos hin] at hstep
  refine ⟨hin,?_⟩
  let t := s.erase i
  let j := last (score t) n
  change j = i
  obtain ⟨hjl,hj,hlate⟩ := last_spec (score t) n
  have h1 : score t i = score s i := by simp [t,erase_effect s i i hin]
  rcases lt_trichotomy j i with h|h|h
  · have hu : score t i < score t j := hlate i (by omega) h
    have he : score t j = score s j := by
      rw [show t = s.erase i by rfl,erase_effect s i j hin,if_neg (by omega)]
      omega
    have hx := hstrict j (by omega)
    omega
  · exact h
  · have hu : score t i ≤ score t j := hj i (by omega)
    have he : score t j = score s j - 2 := by
      rw [show t = s.erase i by rfl,erase_effect s i j hin,if_pos h]
    have hx := hbest j hjl
    omega

theorem trick52 (s : Finset ℕ) (hs : ∀ i ∈ s, i < 52) (h : s.card = 27) :
    hide 52 s ∈ s ∧ reveal 52 (s.erase (hide 52 s)) = hide 52 s :=
  roundtrip 52 s hs (by omega)


def assistant (n : ℕ) (row : List ℕ) := row.idxOf (hide n row.toFinset)
def magician (n : ℕ) (visible : List ℕ) := reveal n visible.toFinset

/-- The assistant points to a valid index of the actual ordered row. Removing
the card at that position from the visible list leaves enough to decode it. -/
theorem ordered (n : ℕ) (row : List ℕ) (hd : row.Nodup)
    (hs : ∀ i ∈ row, i < n) (hm : n < 2*row.length) :
    ∃ h : assistant n row < row.length,
      magician n (row.erase row[assistant n row]) = row[assistant n row] := by
  obtain ⟨ha,hb⟩ := roundtrip n row.toFinset
    (fun i hi => hs i (List.mem_toFinset.mp hi)) (by rwa [List.toFinset_card_of_nodup hd])
  have hp : assistant n row < row.length := List.idxOf_lt_length_iff.mpr (List.mem_toFinset.mp ha)
  have he : row[assistant n row] = hide n row.toFinset := List.getElem_idxOf hp
  have her (i : ℕ) : (row.erase i).toFinset = row.toFinset.erase i := by
    ext a
    simp [hd.mem_erase_iff]
  refine ⟨hp,?_⟩
  rw [he,magician,her,hb]

end CardTrick
