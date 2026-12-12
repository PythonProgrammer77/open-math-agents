import OMAStatements.S_oeis_a288222

/-!
# A uniform positive discrepancy for the one positions in A288220

The five-tile coding and contraction for complete tiles are from the accepted
A288221 proof in https://github.com/lefttosolve2/open-math-agents/pull/26660.
The signed tenth-level bounds and their consequences begin in GoldenOnes.
-/

/-! Tile and discrepancy estimates from the accepted A288221 companion, PR 26660. -/
namespace GoldenSource
open OMA.S_oeis_a288222

open Filter Topology





/-! ### One pass -/

/-- Induction along the cases of `step`. -/
theorem step_rec {P : List ℕ → Prop} (h0 : P []) (h00 : ∀ l, P l → P (0 :: 0 :: l))
    (h10 : ∀ l, P l → P (1 :: 0 :: l)) (hz : P [0]) (ho : P [1])
    (hzy : ∀ y l, P ((y + 1) :: l) → P (0 :: (y + 1) :: l))
    (hoy : ∀ y l, P ((y + 1) :: l) → P (1 :: (y + 1) :: l))
    (hx : ∀ x l, P l → P ((x + 2) :: l)) : ∀ u, P u := by
  have key : ∀ n, ∀ u : List ℕ, u.length ≤ n → P u := by
    intro n
    induction n with
    | zero =>
      intro u hu
      cases u with
      | nil => exact h0
      | cons x l => simp at hu
    | succ n ih =>
      intro u hu
      rcases u with _ | ⟨x, l⟩
      · exact h0
      · simp only [List.length_cons] at hu
        rcases x with _ | _ | x
        · rcases l with _ | ⟨y, l⟩
          · exact hz
          · rcases y with _ | y
            · exact h00 l (ih l (by simp at hu; omega))
            · exact hzy y l (ih _ (by simpa using hu))
        · rcases l with _ | ⟨y, l⟩
          · exact ho
          · rcases y with _ | y
            · exact h10 l (ih l (by simp at hu; omega))
            · exact hoy y l (ih _ (by simpa using hu))
        · exact hx x l (ih l (by omega))
  exact fun u => key u.length u le_rfl

/-- A pass reads a final 10 as one pair, so the pass over x 1 0 w is the pass over x 1 0
followed by the pass over w. -/
lemma step_cut (u : List ℕ) : ∀ w, step (u ++ 1 :: 0 :: w) = step (u ++ [1, 0]) ++ step w := by
  refine step_rec (P := fun u => ∀ w, step (u ++ 1 :: 0 :: w) = step (u ++ [1, 0]) ++ step w)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ u
  · intro w
    rfl
  · intro l ih w
    show 1 :: 0 :: 0 :: 0 :: step (l ++ 1 :: 0 :: w) =
      1 :: 0 :: 0 :: 0 :: step (l ++ [1, 0]) ++ step w
    rw [ih]
    rfl
  · intro l ih w
    show 0 :: 1 :: 0 :: step (l ++ 1 :: 0 :: w) = 0 :: 1 :: 0 :: step (l ++ [1, 0]) ++ step w
    rw [ih]
    rfl
  · intro w
    rfl
  · intro w
    rfl
  · intro y l ih w
    show 0 :: step ((y + 1) :: l ++ 1 :: 0 :: w) = 0 :: step ((y + 1) :: l ++ [1, 0]) ++ step w
    rw [ih]
    rfl
  · intro y l ih w
    show 1 :: step ((y + 1) :: l ++ 1 :: 0 :: w) = 1 :: step ((y + 1) :: l ++ [1, 0]) ++ step w
    rw [ih]
    rfl
  · intro x l ih w
    show (x + 2) :: step (l ++ 1 :: 0 :: w) = (x + 2) :: step (l ++ [1, 0]) ++ step w
    rw [ih]
    rfl

/-! ### Tokens -/

/-- The token j is the word 0^j 1 0. -/
def tok (j : ℕ) : List ℕ := List.replicate j 0 ++ [1, 0]

/-- The word of a list of tokens. -/
def flat (s : List ℕ) : List ℕ := s.flatMap tok

/-- The images of the tokens: 10 -> 010, 010 -> 0010, 0010 -> 10.00010, 00010 -> 10.000010,
000010 -> 10.0010.00010. -/
def tauT : ℕ → List ℕ
  | 0 => [1]
  | 1 => [2]
  | 2 => [0, 3]
  | 3 => [0, 4]
  | _ => [0, 2, 3]

/-- The token morphism. -/
def tau (s : List ℕ) : List ℕ := s.flatMap tauT

/-- All tokens are 0, 1, 2, 3 or 4. -/
def Valid (s : List ℕ) : Prop := ∀ k ∈ s, k ≤ 4

lemma flat_cons (k : ℕ) (s : List ℕ) : flat (k :: s) = tok k ++ flat s := by
  simp [flat]

lemma flat_append (u v : List ℕ) : flat (u ++ v) = flat u ++ flat v := by
  simp [flat]

lemma tau_cons (k : ℕ) (s : List ℕ) : tau (k :: s) = tauT k ++ tau s := by
  simp [tau]

lemma tau_append (u v : List ℕ) : tau (u ++ v) = tau u ++ tau v := by
  simp [tau]

lemma tau_single (k : ℕ) : tau [k] = tauT k := by
  simp [tau]

lemma tauT_valid (k : ℕ) : Valid (tauT k) := by
  intro x hx
  rcases k with _ | _ | _ | _ | k <;> simp [tauT] at hx <;> omega

lemma tau_valid (s : List ℕ) : Valid (tau s) := by
  intro x hx
  simp only [tau, List.mem_flatMap] at hx
  obtain ⟨k, -, hk⟩ := hx
  exact tauT_valid k x hk

lemma valid_cons {k : ℕ} {s : List ℕ} (h : Valid (k :: s)) : k ≤ 4 ∧ Valid s :=
  ⟨h k (by simp), fun x hx => h x (by simp [hx])⟩

lemma valid_single {x : ℕ} (hx : x ≤ 4) : Valid [x] := by
  intro y hy
  simp at hy
  omega

lemma step_flat_append (s w : List ℕ) : step (flat s ++ w) = step (flat s) ++ step w := by
  induction s with
  | nil => rfl
  | cons k s ih =>
    have e1 : flat (k :: s) ++ w = List.replicate k 0 ++ 1 :: 0 :: (flat s ++ w) := by
      simp [flat_cons, tok]
    have e2 : flat (k :: s) = List.replicate k 0 ++ 1 :: 0 :: flat s := by
      simp [flat_cons, tok]
    rw [e1, step_cut (List.replicate k 0) (flat s ++ w), ih, e2,
      step_cut (List.replicate k 0) (flat s)]
    simp only [List.append_assoc]

lemma step_tok (k : ℕ) (hk : k ≤ 4) : step (tok k) = flat (tauT k) := by
  interval_cases k <;> rfl

lemma step_flat (s : List ℕ) (hs : Valid s) : step (flat s) = flat (tau s) := by
  induction s with
  | nil => rfl
  | cons k s ih =>
    obtain ⟨hk, hs'⟩ := valid_cons hs
    have e : flat (k :: s) = flat [k] ++ flat s := by simp [flat]
    rw [e, step_flat_append, show flat [k] = tok k by simp [flat], step_tok k hk, ih hs',
      tau_cons, flat_append]

lemma tauIter_append (n : ℕ) (u v : List ℕ) : tau^[n] (u ++ v) = tau^[n] u ++ tau^[n] v := by
  induction n generalizing u v with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, tau_append, ih]

lemma tauIter_valid (n : ℕ) (s : List ℕ) (hs : Valid s) : Valid (tau^[n] s) := by
  cases n with
  | zero => exact hs
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact tau_valid _

/-! ### The iterates -/

/-- X n: the tokens of iterate n before its last two letters 00. -/
def X : ℕ → List ℕ
  | 0 => []
  | n + 1 => tau (X n) ++ [0]

lemma X_valid (n : ℕ) : Valid (X n) := by
  induction n with
  | zero => intro x hx; simp [X] at hx
  | succ n ih =>
    intro x hx
    simp only [X, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | hx
    · exact tau_valid _ x hx
    · omega

lemma iter_eq (n : ℕ) : iter n = flat (X n) ++ [0, 0] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show iter (n + 1) = step (iter n) from rfl, ih, step_flat_append,
      step_flat _ (X_valid n), X, flat_append, List.append_assoc]
    rfl

lemma X_succ (n : ℕ) : X (n + 1) = tau^[n] [0] ++ X n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : X (n + 1 + 1) = tau (X (n + 1)) ++ [0] := rfl
    rw [h1]
    conv_lhs => rw [ih]
    rw [tau_append, Function.iterate_succ_apply', List.append_assoc]
    rfl

/-- The first part of iterate n + 1 is the word of the tokens tau^n(0). -/
lemma iter_first (n : ℕ) : flat (tau^[n] [0]) <+: iter (n + 1) := by
  rw [iter_eq, X_succ, flat_append, List.append_assoc]
  exact List.prefix_append _ _

/-! ### The limiting word -/

/-- Q m: the word of the tokens tau^(3m)(0). -/
def Q (m : ℕ) : List ℕ := flat (tau^[3 * m] [0])

lemma tau_three_two : tau^[3] [0] = [0] ++ [3] := rfl

lemma Q_prefix_succ (m : ℕ) : Q m <+: Q (m + 1) := by
  unfold Q
  rw [show 3 * (m + 1) = 3 * m + 3 by ring, Function.iterate_add_apply, tau_three_two,
    tauIter_append, flat_append]
  exact List.prefix_append _ _

lemma Q_prefix {m n : ℕ} (h : m ≤ n) : Q m <+: Q n := by
  induction n, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ n _ ih => exact ih.trans (Q_prefix_succ n)

lemma flat_length_pos (s : List ℕ) (hs : s ≠ []) : 1 ≤ (flat s).length := by
  rcases s with _ | ⟨k, s⟩
  · exact absurd rfl hs
  · rw [flat_cons, List.length_append]
    simp [tok]
    omega

lemma tauT_ne_nil (k : ℕ) : tauT k ≠ [] := by
  rcases k with _ | _ | _ | _ | k <;> simp [tauT]

lemma tau_ne_nil (s : List ℕ) (hs : s ≠ []) : tau s ≠ [] := by
  rcases s with _ | ⟨k, s⟩
  · exact absurd rfl hs
  · rw [tau_cons]
    intro h
    exact tauT_ne_nil k (List.append_eq_nil_iff.mp h).1

lemma tauIter_ne_nil (n : ℕ) (s : List ℕ) (hs : s ≠ []) : tau^[n] s ≠ [] := by
  induction n generalizing s with
  | zero => exact hs
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih _ (tau_ne_nil s hs)

lemma tauIter_nil (n : ℕ) : tau^[n] [] = [] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih

lemma Q_length_succ (m : ℕ) : (Q m).length + 1 ≤ (Q (m + 1)).length := by
  unfold Q
  rw [show 3 * (m + 1) = 3 * m + 3 by ring, Function.iterate_add_apply, tau_three_two,
    tauIter_append, flat_append, List.length_append]
  have := flat_length_pos _ (tauIter_ne_nil (3 * m) [3] (by simp))
  omega

lemma Q_length (m : ℕ) : m + 2 ≤ (Q m).length := by
  induction m with
  | zero => decide
  | succ m ih =>
    have := Q_length_succ m
    omega

/-- Q m begins iterate 3(k + 1) + 1 for every k + 1 >= m. -/
lemma stable (m k : ℕ) (h : m ≤ k + 1) : Q m <+: iter (3 * (k + 1) + 1) :=
  (Q_prefix h).trans (iter_first _)

lemma getD_prefix {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) {i : ℕ} (hi : i < l₁.length) :
    l₁.getD i 0 = l₂.getD i 0 := by
  obtain ⟨s, rfl⟩ := h
  rw [List.getD_append _ _ _ _ hi]

lemma W_eq (m i : ℕ) (hi : i < (Q m).length) : W i = (Q m).getD i 0 := by
  unfold W
  have hi' : i < (Q (i + 1)).length := by have := Q_length (i + 1); omega
  rw [← getD_prefix (stable (i + 1) i le_rfl) hi']
  rcases le_total (i + 1) m with h | h
  · exact getD_prefix (Q_prefix h) hi'
  · exact (getD_prefix (Q_prefix h) hi).symm

/-! ### The golden ratio -/

lemma phi_exists : ∃ x : ℝ, 1.618 ≤ x ∧ x ≤ 1.6181 ∧ x ^ 2 - x - 1 = 0 := by
  have hc : ContinuousOn (fun x : ℝ => x ^ 2 - x - 1) (Set.Icc 1.618 1.6181) := by
    fun_prop
  have h := intermediate_value_Icc (show (1.618 : ℝ) ≤ 1.6181 by norm_num) hc
  have h0 : (0 : ℝ) ∈ Set.Icc ((fun x : ℝ => x ^ 2 - x - 1) 1.618)
      ((fun x : ℝ => x ^ 2 - x - 1) 1.6181) := by
    constructor <;> norm_num
  obtain ⟨x, ⟨hx1, hx2⟩, hx⟩ := h h0
  exact ⟨x, hx1, hx2, hx⟩

/-- The golden ratio, the Perron root of the token morphism. -/
noncomputable def phi : ℝ := Classical.choose phi_exists

lemma phi_spec : 1.618 ≤ phi ∧ phi ≤ 1.6181 ∧ phi ^ 2 - phi - 1 = 0 :=
  Classical.choose_spec phi_exists

/-- The limiting number of letters 0 per letter 1, phi^2 = phi + 1. -/
noncomputable def cc : ℝ := phi + 1

lemma cc_bounds : 2.618 ≤ cc ∧ cc ≤ 2.6181 := by
  obtain ⟨h1, h2, -⟩ := phi_spec
  unfold cc
  constructor <;> linarith

/-! ### Deviation of token lists -/

/-- For a list of tokens, the number of letters 0 minus c times the number of letters 1. -/
noncomputable def g (s : List ℕ) : ℝ := (s.sum : ℝ) + (s.length : ℝ) - cc * (s.length : ℝ)

lemma g_append (u v : List ℕ) : g (u ++ v) = g u + g v := by
  simp only [g, List.sum_append, List.length_append]
  push_cast
  ring

lemma g_single (k : ℕ) : g [k] = k + 1 - cc := by
  simp [g]

lemma counts (s : List ℕ) (hs : Valid s) :
    s.sum = s.count 1 + 2 * s.count 2 + 3 * s.count 3 + 4 * s.count 4 ∧
      s.length = s.count 0 + s.count 1 + s.count 2 + s.count 3 + s.count 4 := by
  induction s with
  | nil => simp
  | cons k s ih =>
    obtain ⟨hk, hs'⟩ := valid_cons hs
    obtain ⟨h1, h2⟩ := ih hs'
    interval_cases k <;> simp [List.count_cons] <;> omega

lemma tau_counts (s : List ℕ) (hs : Valid s) :
    (tau s).count 0 = s.count 2 + s.count 3 + s.count 4 ∧ (tau s).count 1 = s.count 0 ∧
      (tau s).count 2 = s.count 1 + s.count 4 ∧ (tau s).count 3 = s.count 2 + s.count 4 ∧
      (tau s).count 4 = s.count 3 := by
  induction s with
  | nil => simp [tau]
  | cons k s ih =>
    obtain ⟨hk, hs'⟩ := valid_cons hs
    obtain ⟨h0, h1, h2, h3, h4⟩ := ih hs'
    rw [tau_cons, List.count_append, List.count_append, List.count_append, List.count_append,
      List.count_append]
    interval_cases k <;> simp [tauT, List.count_cons] <;> omega

lemma g_counts (s : List ℕ) (hs : Valid s) :
    g s = (1 - cc) * (s.count 0 : ℝ) + (2 - cc) * (s.count 1 : ℝ) + (3 - cc) * (s.count 2 : ℝ) +
      (4 - cc) * (s.count 3 : ℝ) + (5 - cc) * (s.count 4 : ℝ) := by
  obtain ⟨h1, h2⟩ := counts s hs
  unfold g
  rw [h1, h2]
  push_cast
  ring

/-- After one step the deviation is multiplied by 1 - phi = -1/phi at every step. -/
lemma g_rec (s : List ℕ) (hs : Valid s) : g (tau (tau s)) = (1 - phi) * g (tau s) := by
  obtain ⟨-, -, hp⟩ := phi_spec
  have hv := tau_valid s
  obtain ⟨a0, a1, a2, a3, a4⟩ := tau_counts s hs
  obtain ⟨b0, b1, b2, b3, b4⟩ := tau_counts (tau s) hv
  rw [g_counts _ (tau_valid _), g_counts _ hv, b0, b1, b2, b3, b4, a0, a1, a2, a3, a4]
  unfold cc
  push_cast
  linear_combination (-(s.count 0 : ℝ) - (s.count 1 : ℝ) - 2 * (s.count 2 : ℝ) -
    2 * (s.count 3 : ℝ) - 3 * (s.count 4 : ℝ)) * hp

lemma g_one (x : ℕ) (hx : x ≤ 4) : |g (tau [x])| ≤ 0.77 := by
  obtain ⟨h1, h2⟩ := cc_bounds
  have e0 : g [1] = 2 - cc := by simp [g] <;> ring
  have e1 : g [2] = 3 - cc := by simp [g] <;> ring
  have e2 : g [0, 3] = 5 - 2 * cc := by simp [g] <;> ring
  have e3 : g [0, 4] = 6 - 2 * cc := by simp [g] <;> ring
  have e4 : g [0, 2, 3] = 8 - 3 * cc := by simp [g] <;> ring
  rw [tau_single]
  interval_cases x
  · rw [show tauT 0 = [1] from rfl, e0, abs_le]; constructor <;> linarith
  · rw [show tauT 1 = [2] from rfl, e1, abs_le]; constructor <;> linarith
  · rw [show tauT 2 = [0, 3] from rfl, e2, abs_le]; constructor <;> linarith
  · rw [show tauT 3 = [0, 4] from rfl, e3, abs_le]; constructor <;> linarith
  · rw [show tauT 4 = [0, 2, 3] from rfl, e4, abs_le]; constructor <;> linarith

lemma g_decay (j x : ℕ) (hx : x ≤ 4) : |g (tau^[j + 1] [x])| ≤ 0.77 * 0.62 ^ j := by
  obtain ⟨hp1, hp2, -⟩ := phi_spec
  induction j with
  | zero =>
    simp only [zero_add, Function.iterate_one, pow_zero, mul_one]
    exact g_one x hx
  | succ j ih =>
    have hv : Valid (tau^[j] [x]) := tauIter_valid j _ (valid_single hx)
    have e : tau^[j + 1 + 1] [x] = tau (tau (tau^[j] [x])) := by
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have e1 : tau^[j + 1] [x] = tau (tau^[j] [x]) := Function.iterate_succ_apply' _ _ _
    rw [e, g_rec _ hv, ← e1, abs_mul, abs_of_neg (by linarith : 1 - phi < 0), neg_sub, pow_succ]
    have hp : 0 ≤ (0.62 : ℝ) ^ j := by positivity
    have h := mul_le_mul_of_nonneg_left ih (by linarith : (0 : ℝ) ≤ phi - 1)
    have h2 : (phi - 1) * (0.77 * 0.62 ^ j) ≤ 0.62 * (0.77 * 0.62 ^ j) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith

lemma g_bound (j x : ℕ) (hx : x ≤ 4) : |g (tau^[j] [x])| ≤ 2.4 := by
  obtain ⟨h1, h2⟩ := cc_bounds
  rcases j with _ | j
  · simp only [Function.iterate_zero, id, g_single]
    have : (x : ℝ) ≤ 4 := by exact_mod_cast hx
    have h0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
    rw [abs_le]
    constructor <;> linarith
  · have h := g_decay j x hx
    have : (0.62 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith

/-! ### Prefixes of token lists -/

lemma tauIter_morph (j : ℕ) : ∀ u v, tau^[j] (u ++ v) = tau^[j] u ++ tau^[j] v :=
  tauIter_append j

/-- Splitting a prefix of the image of a token list along its tokens. -/
lemma pref_split (T : List ℕ → List ℕ) (hT : ∀ u v, T (u ++ v) = T u ++ T v) (b : ℝ)
    (hb0 : 0 ≤ b)
    (hb : ∀ y, y ≤ 4 → ∀ i ≤ (T [y]).length, |g ((T [y]).take i)| ≤ b) :
    ∀ ys : List ℕ, Valid ys → ∀ i ≤ (T ys).length,
      ∃ q ≤ ys.length, |g ((T ys).take i) - g (T (ys.take q))| ≤ b := by
  have hnil : T [] = [] := by
    have h := hT [] []
    simp only [List.append_nil] at h
    have hl := congrArg List.length h
    rw [List.length_append] at hl
    exact List.eq_nil_of_length_eq_zero (by omega)
  intro ys
  induction ys with
  | nil =>
    intro _ i hi
    rw [hnil] at hi ⊢
    simp at hi
    subst hi
    exact ⟨0, le_rfl, by simp [hnil, g, hb0]⟩
  | cons y ys ih =>
    intro hv i hi
    obtain ⟨hy, hv'⟩ := valid_cons hv
    have e : T (y :: ys) = T [y] ++ T ys := by rw [← hT]; rfl
    rw [e] at hi ⊢
    rw [List.length_append] at hi
    rcases le_or_gt i (T [y]).length with h | h
    · refine ⟨0, by omega, ?_⟩
      rw [List.take_append_of_le_length h, List.take_zero, hnil]
      simpa [g] using hb y hy i h
    · obtain ⟨q, hq, hq'⟩ := ih hv' (i - (T [y]).length) (by omega)
      refine ⟨q + 1, by simp; omega, ?_⟩
      rw [List.take_append, List.take_of_length_le h.le, g_append,
        show (y :: ys).take (q + 1) = [y] ++ ys.take q from rfl, hT, g_append]
      have : g (T [y]) + g ((T ys).take (i - (T [y]).length)) - (g (T [y]) + g (T (ys.take q)))
          = g ((T ys).take (i - (T [y]).length)) - g (T (ys.take q)) := by ring
      rw [this]
      exact hq'

/-- The deviation of the image of a short token list under tau^(J+1). -/
lemma g_short (J : ℕ) : ∀ u : List ℕ, Valid u →
    |g (tau^[J + 1] u)| ≤ u.length * (0.77 * 0.62 ^ J) := by
  intro u
  induction u with
  | nil =>
    intro _
    rw [tauIter_nil]
    simp [g]
  | cons y u ih =>
    intro hu
    obtain ⟨hy, hu'⟩ := valid_cons hu
    rw [show y :: u = [y] ++ u from rfl, tauIter_append, g_append, List.length_append]
    have a1 := g_decay J y hy
    have a2 := ih hu'
    have a3 := abs_add_le (g (tau^[J + 1] [y])) (g (tau^[J + 1] u))
    push_cast
    simp only [List.length_singleton, Nat.cast_one]
    linarith

lemma tauT_length (x : ℕ) : (tauT x).length ≤ 3 := by
  rcases x with _ | _ | _ | _ | x <;> simp [tauT]

/-- |g| over the prefixes of tau^(J+1)(x). -/
lemma prefix_bound_succ (J : ℕ) : ∀ x, x ≤ 4 → ∀ i ≤ (tau^[J + 1] [x]).length,
    |g ((tau^[J + 1] [x]).take i)| ≤ 16 - 9.9 * 0.62 ^ (J + 1) := by
  obtain ⟨hc1, hc2⟩ := cc_bounds
  induction J with
  | zero =>
    intro x hx i hi
    simp only [zero_add, Function.iterate_one, tau_single] at hi ⊢
    have hv : Valid ((tauT x).take i) := fun y hy => tauT_valid x y (List.mem_of_mem_take hy)
    have hl : ((tauT x).take i).length ≤ 3 := by
      rw [List.length_take]; have := tauT_length x; omega
    have key : ∀ u : List ℕ, Valid u → |g u| ≤ u.length * 2.4 := by
      intro u
      induction u with
      | nil => intro _; simp [g]
      | cons y u ih =>
        intro hu
        obtain ⟨hy, hu'⟩ := valid_cons hu
        rw [show y :: u = [y] ++ u from rfl, g_append, List.length_append]
        have b1 := g_bound 0 y hy
        simp only [Function.iterate_zero, id] at b1
        have b2 := ih hu'
        have b3 := abs_add_le (g [y]) (g u)
        push_cast
        simp only [List.length_singleton, Nat.cast_one]
        linarith
    have h := key _ hv
    have hl' : (((tauT x).take i).length : ℝ) ≤ 3 := by exact_mod_cast hl
    norm_num
    nlinarith
  | succ J ih =>
    intro x hx i hi
    have hp : 0 ≤ (0.62 : ℝ) ^ J := by positivity
    have e : tau^[J + 1 + 1] [x] = tau^[J + 1] (tauT x) := by
      rw [Function.iterate_succ_apply, tau_single]
    rw [e] at hi ⊢
    have hb0 : (0 : ℝ) ≤ 16 - 9.9 * 0.62 ^ (J + 1) := by
      have : (0.62 : ℝ) ^ (J + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    obtain ⟨q, hq, hq'⟩ := pref_split (tau^[J + 1]) (tauIter_morph (J + 1)) _ hb0 ih (tauT x)
      (tauT_valid x) i hi
    have hvq : Valid ((tauT x).take q) := fun y hy => tauT_valid x y (List.mem_of_mem_take hy)
    have hfirst : |g (tau^[J + 1] ((tauT x).take q))| ≤ 3 * (0.77 * 0.62 ^ J) := by
      have h := g_short J _ hvq
      have hl : (((tauT x).take q).length : ℝ) ≤ 3 := by
        have : ((tauT x).take q).length ≤ 3 := by
          rw [List.length_take]; have := tauT_length x; omega
        exact_mod_cast this
      have hpos : 0 ≤ 0.77 * (0.62 : ℝ) ^ J := by positivity
      nlinarith
    have htri : |g ((tau^[J + 1] (tauT x)).take i)| ≤
        |g (tau^[J + 1] ((tauT x).take q))| + (16 - 9.9 * 0.62 ^ (J + 1)) := by
      have := abs_sub_abs_le_abs_sub (g ((tau^[J + 1] (tauT x)).take i))
        (g (tau^[J + 1] ((tauT x).take q)))
      linarith
    have e1 : (0.62 : ℝ) ^ (J + 1) = 0.62 ^ J * 0.62 := pow_succ _ _
    have e2 : (0.62 : ℝ) ^ (J + 1 + 1) = 0.62 ^ J * 0.62 * 0.62 := by rw [pow_succ, pow_succ]
    rw [e2]
    rw [e1] at htri
    linarith

/-- |g| <= 16 over the prefixes of tau^J(x). -/
lemma prefix_bound (J x : ℕ) (hx : x ≤ 4) (i : ℕ) (hi : i ≤ (tau^[J] [x]).length) :
    |g ((tau^[J] [x]).take i)| ≤ 16 := by
  rcases J with _ | J
  · obtain ⟨hc1, hc2⟩ := cc_bounds
    simp only [Function.iterate_zero, id, List.length_cons, List.length_nil] at hi ⊢
    interval_cases i
    · simp [g]
    · simp only [List.take_succ_cons, List.take_zero, g_single]
      have : (x : ℝ) ≤ 4 := by exact_mod_cast hx
      have h0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
      rw [abs_le]
      constructor <;> linarith
  · have h := prefix_bound_succ J x hx i hi
    have : (0 : ℝ) ≤ 0.62 ^ (J + 1) := by positivity
    linarith

/-! ### Letters -/

/-- For a word, the number of letters 0 minus c times the number of letters 1. -/
noncomputable def gL (L : List ℕ) : ℝ := (L.count 0 : ℝ) - cc * (L.count 1 : ℝ)

lemma gL_append (u v : List ℕ) : gL (u ++ v) = gL u + gL v := by
  simp only [gL, List.count_append]
  push_cast
  ring

lemma gL_tok (k : ℕ) : gL (tok k) = g [k] := by
  simp [gL, g, tok, List.count_replicate, List.count_cons] <;> ring

lemma gL_tok_take (k : ℕ) (hk : k ≤ 4) (r : ℕ) : |gL ((tok k).take r)| ≤ 5 := by
  obtain ⟨hc1, hc2⟩ := cc_bounds
  have hz : ((tok k).take r).count 0 ≤ 5 := by
    calc ((tok k).take r).count 0 ≤ (tok k).count 0 := List.Sublist.count_le _ (List.take_sublist _ _)
      _ ≤ 5 := by simp [tok, List.count_replicate]; omega
  have ho : ((tok k).take r).count 1 ≤ 1 := by
    calc ((tok k).take r).count 1 ≤ (tok k).count 1 := List.Sublist.count_le _ (List.take_sublist _ _)
      _ ≤ 1 := by simp [tok, List.count_replicate]
  have hz' : (((tok k).take r).count 0 : ℝ) ≤ 5 := by exact_mod_cast hz
  have ho' : (((tok k).take r).count 1 : ℝ) ≤ 1 := by exact_mod_cast ho
  have hz0 : (0 : ℝ) ≤ ((tok k).take r).count 0 := Nat.cast_nonneg _
  have ho0 : (0 : ℝ) ≤ ((tok k).take r).count 1 := Nat.cast_nonneg _
  unfold gL
  rw [abs_le]
  constructor <;> nlinarith

lemma flat_split : ∀ S : List ℕ, Valid S → ∀ t ≤ (flat S).length,
    ∃ i ≤ S.length, |gL ((flat S).take t) - g (S.take i)| ≤ 5 := by
  intro S
  induction S with
  | nil =>
    intro _ t ht
    simp [flat] at ht
    subst ht
    exact ⟨0, le_rfl, by simp [gL, g]⟩
  | cons k S ih =>
    intro hv t ht
    obtain ⟨hk, hv'⟩ := valid_cons hv
    rw [flat_cons] at ht ⊢
    rw [List.length_append] at ht
    rcases le_or_gt t (tok k).length with h | h
    · refine ⟨0, by omega, ?_⟩
      rw [List.take_append_of_le_length h]
      simpa [g] using gL_tok_take k hk t
    · obtain ⟨i, hi, hi'⟩ := ih hv' (t - (tok k).length) (by omega)
      refine ⟨i + 1, by simp; omega, ?_⟩
      rw [List.take_append, List.take_of_length_le h.le, gL_append, gL_tok,
        show (k :: S).take (i + 1) = [k] ++ S.take i from rfl, g_append]
      have : g [k] + gL ((flat S).take (t - (tok k).length)) - (g [k] + g (S.take i)) =
          gL ((flat S).take (t - (tok k).length)) - g (S.take i) := by ring
      rw [this]
      exact hi'

/-- Over the prefixes of Q m, |g| <= 21. -/
lemma word_prefix_bound (m N : ℕ) (hN : N ≤ (Q m).length) : |gL ((Q m).take N)| ≤ 21 := by
  unfold Q at hN ⊢
  obtain ⟨i, hi, hi'⟩ := flat_split _ (tauIter_valid _ _ (valid_single (by norm_num))) N hN
  have h := prefix_bound (3 * m) 0 (by norm_num) i hi
  have := abs_sub_abs_le_abs_sub (gL ((flat (tau^[3 * m] [0])).take N))
    (g ((tau^[3 * m] [0]).take i))
  linarith

/-! ### Counting along the limiting word -/

lemma Q_letters (m : ℕ) : ∀ x ∈ Q m, x ≤ 1 := by
  intro x hx
  simp only [Q, flat, List.mem_flatMap, tok] at hx
  obtain ⟨k, -, hk⟩ := hx
  simp at hk
  omega

lemma W_le (i : ℕ) : W i ≤ 1 := by
  have hi : i < (Q i).length := by have := Q_length i; omega
  rw [W_eq i i hi, List.getD_eq_getElem _ _ hi]
  exact Q_letters _ _ (List.getElem_mem hi)

/-- Z(N): the number of letters 0 among the first N letters of W. -/
noncomputable def Z (N : ℕ) : ℕ := Nat.count (fun i => W i = 0) N

/-- O(N): the number of letters 1 among the first N letters of W. -/
noncomputable def O (N : ℕ) : ℕ := Nat.count (fun i => W i = 1) N

lemma Z_succ (N : ℕ) : Z (N + 1) = Z N + if W N = 0 then 1 else 0 := Nat.count_succ _ _

lemma O_succ (N : ℕ) : O (N + 1) = O N + if W N = 1 then 1 else 0 := Nat.count_succ _ _

lemma counts_eq (m N : ℕ) (hN : N ≤ (Q m).length) :
    Z N = ((Q m).take N).count 0 ∧ O N = ((Q m).take N).count 1 := by
  induction N with
  | zero => simp [Z, O]
  | succ N ih =>
    have hN' : N < (Q m).length := by omega
    have hW : W N = (Q m)[N] := by rw [W_eq m N hN', List.getD_eq_getElem _ _ hN']
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [Z_succ, O_succ, h1, h2, List.take_add_one, List.getElem?_eq_getElem hN',
      List.count_append, List.count_append, hW]
    constructor <;> simp [List.count_singleton]

/-- D(N) = Z(N) - c O(N) is the deviation over the first N letters of W. -/
noncomputable def D (N : ℕ) : ℝ := (Z N : ℝ) - cc * (O N : ℝ)

lemma D_bound (N : ℕ) : |D N| ≤ 21 := by
  have hN : N ≤ (Q N).length := by have := Q_length N; omega
  obtain ⟨h1, h2⟩ := counts_eq N N hN
  have e : D N = gL ((Q N).take N) := by simp [D, gL, h1, h2]
  rw [e]
  exact word_prefix_bound N N hN

lemma O_add_Z (N : ℕ) : O N + Z N = N := by
  induction N with
  | zero => simp [O, Z]
  | succ N ih =>
    rw [O_succ, Z_succ]
    have := W_le N
    split_ifs <;> omega

end GoldenSource

namespace GoldenOnes
open GoldenSource OMA.S_oeis_a288222

def good : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | x :: l, p, n =>
    if x = 1 then
      decide (1000*(p+1)+500 < 3618*(n+1) ∧ 36181*(n+1) < 10000*(p+1)+35000) &&
        good l (p+1) (n+1)
    else good l (p+1) n

lemma good_spec (u v : List ℕ) (p n : ℕ) (h : good (u++1::v) p n=true) :
    1000*(p+u.length+1)+500 < 3618*(n+u.count 1+1) ∧
    36181*(n+u.count 1+1) < 10000*(p+u.length+1)+35000 := by
  induction u generalizing p n with
  | nil =>
    simp [good] at h
    simpa using h.1
  | cons x u ih =>
    by_cases hx : x=1
    · subst x
      simp [good] at h
      have h' : good (u++1::v) (p+1) (n+1)=true := h.2
      have z := ih (p+1) (n+1) h'
      simp only [List.length_cons,List.count_cons_self]
      omega
    · have h' : good (u++1::v) (p+1) n=true := by simpa only [List.cons_append,good,if_neg hx] using h
      have z := ih (p+1) n h'
      simp [hx]
      omega

def tile (t : ℕ) : List ℕ := flat (tau^[10] [t])

set_option maxRecDepth 10000 in
lemma local_certificate (t : ℕ) (ht : t≤4) : good (tile t) 0 0=true := by
  interval_cases t <;> decide +kernel

lemma local_margin (t : ℕ) (ht : t≤4) (u v : List ℕ) (he : tile t=u++1::v) :
    (0.5:ℝ) < (1+cc)*((u.count 1:ℝ)+1)-((u.length:ℝ)+1) ∧
    (1+cc)*((u.count 1:ℝ)+1)-((u.length:ℝ)+1) < 3.5 := by
  have cert := local_certificate t ht
  rw [he] at cert
  have b := good_spec u v 0 0 cert
  simp only [Nat.zero_add] at b
  have lo : (1000:ℝ)*((u.length:ℝ)+1)+500 < 3618*((u.count 1:ℝ)+1) := by exact_mod_cast b.1
  have hi : (36181:ℝ)*((u.count 1:ℝ)+1) < 10000*((u.length:ℝ)+1)+35000 := by exact_mod_cast b.2
  obtain ⟨cl,ch⟩ := cc_bounds
  have on : 0 ≤ (u.count 1:ℝ)+1 := by positivity
  have l := mul_le_mul_of_nonneg_right cl on
  have r := mul_le_mul_of_nonneg_right ch on
  constructor <;> linarith

lemma g_iteration (k : ℕ) (s : List ℕ) (hs : Valid s) :
    g (tau^[k+1] s)=(1-phi)^k * g (tau s) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : tau^[(k+1)+1] s = tau (tau (tau^[k] s)) := by simp [Function.iterate_succ_apply']
    rw [e,g_rec _ (tauIter_valid k s hs)]
    rw [←Function.iterate_succ_apply' tau k s,ih,pow_succ]
    ring

lemma small_start {j : ℕ} {u v : List ℕ} (hu : tau^[j] [0]=u++v) :
    |g (tau^[10] u)| < 0.24 := by
  have hv := tauIter_valid j [0] (valid_single (by decide))
  have hvalid : Valid u := fun x hx => hv x (by rw [hu]; simp [hx])
  have hpre : tau u <+: tau^[j+1] [0] := by
    rw [Function.iterate_succ_apply',hu,tau_append]
    exact ⟨tau v,rfl⟩
  have bound := prefix_bound (j+1) 0 (by decide) (tau u).length hpre.length_le
  rw [←List.prefix_iff_eq_take.mp hpre] at bound
  rw [g_iteration 9 u hvalid,abs_mul,abs_pow]
  obtain ⟨lo,hi,_⟩ := phi_spec
  have ha : |1-phi| ≤ 0.62 := abs_le.mpr ⟨by linarith,by linarith⟩
  have b := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha 9) bound (abs_nonneg _) (by positivity)
  exact lt_of_le_of_lt b (by norm_num)

end GoldenOnes

namespace GoldenOnes
open GoldenSource OMA.S_oeis_a288222

lemma locate (s : List ℕ) (u v : List ℕ) (h : s.flatMap tile = u ++ 1::v) :
    ∃ l t r b d, s=l++t::r ∧ tile t=b++1::d ∧ u=l.flatMap tile ++ b := by
  induction s generalizing u v with
  | nil => simp at h
  | cons t s ih =>
    rw [List.flatMap_cons] at h
    rcases List.append_eq_append_iff.mp h with ⟨z,hu,hz⟩ | ⟨z,ht,hv⟩
    · obtain ⟨l,a,r,b,d,hs,ha,hz'⟩ := ih _ _ hz
      exact ⟨t::l,a,r,b,d,by simp [hs],ha,by simp [hu,hz',List.append_assoc]⟩
    · cases z with
      | nil =>
        have hg : s.flatMap tile=[]++1::v := by simpa using hv.symm
        obtain ⟨l,a,r,b,d,hs,ha,hz⟩ := ih [] v hg
        refine ⟨t::l,a,r,b,d,by simp [hs],ha,?_⟩
        simp only [List.append_nil] at ht
        simp [List.flatMap_cons,List.append_assoc,←hz,ht]
      | cons c z =>
        simp only [List.cons_append,List.cons.injEq] at hv
        refine ⟨[],t,s,u,z,rfl,?_,rfl⟩
        simpa [←hv.1] using ht

lemma flat_level (k : ℕ) (s : List ℕ) :
    s.flatMap (fun t => flat (tau^[k] [t])) = flat (tau^[k] s) := by
  induction s with
  | nil =>
    change [] = flat (tau^[k] [])
    rw [tauIter_nil k]; rfl
  | cons t s ih =>
    calc
      _ = flat (tau^[k] [t]) ++ flat (tau^[k] s) := by rw [List.flatMap_cons,ih]
      _ = flat (tau^[k] ([t]++s)) := by rw [tauIter_append,flat_append]
      _ = _ := rfl

lemma tile_flat (s : List ℕ) : s.flatMap tile = flat (tau^[10] s) :=
  flat_level 10 s

noncomputable def weight (u : List ℕ) : ℝ := (1+cc)*(u.count 1:ℝ)-(u.length:ℝ)

lemma weight_append (u v : List ℕ) : weight (u++v) = weight u + weight v := by
  simp [weight,List.count_append]
  ring

lemma weight_tile (t : ℕ) : weight (tok t) = -g [t] := by
  simp [weight,tok,g_single,List.count_append,List.count_replicate]
  ring

lemma weight_flat (u : List ℕ) : weight (flat u) = -g u := by
  induction u with
  | nil => simp [flat,g,weight]
  | cons j u ih =>
    rw [flat_cons,weight_append,weight_tile,ih,show j::u=[j]++u from rfl,g_append]
    ring

lemma local_weight (t : ℕ) (ht : t≤4) (b d : List ℕ) (hc : tile t=b++1::d) :
    0.5 < weight (b++[1]) ∧ weight (b++[1]) < 3.5 := by
  simpa [weight,List.count_append] using local_margin t ht b d hc

lemma stage (j : ℕ) (u v : List ℕ) (he : flat (tau^[10+j] [0]) = u++1::v) :
    0.25 < weight (u++[1]) ∧ weight (u++[1]) < 4 := by
  rw [Function.iterate_add_apply,←tile_flat] at he
  obtain ⟨l,t,r,b,d,hs,hb,hu⟩ := locate _ u v he
  have hvalid := tauIter_valid j [0] (valid_single (by decide))
  have ht : t≤4 := hvalid t (by rw [hs]; simp)
  have hs' := small_start (u:=l) (v:=t::r) hs
  have loc := local_weight t ht b d hb
  rw [hu,List.append_assoc,weight_append,tile_flat,weight_flat]
  rw [abs_lt] at hs'
  constructor <;> linarith [loc.1,loc.2,hs'.1,hs'.2]

lemma ones_infinite : (Set.ofPred (fun i => W i=1)).Infinite := by
  intro hf
  let K := hf.toFinset.card
  let N := 5*(K+22)
  have h := Nat.count_le_card hf N
  change O N ≤ K at h
  have h' : (O N:ℝ) ≤ K := by exact_mod_cast h
  have count : (O N:ℝ)+(Z N:ℝ)=N := by exact_mod_cast O_add_Z N
  have large : (N:ℝ)=5*((K:ℝ)+22) := by simp [N]
  have upper := (abs_le.mp (D_bound N)).2
  unfold D at upper
  have le : cc*(O N:ℝ) ≤ 3*O N := mul_le_mul_of_nonneg_right (by linarith [cc_bounds.2]) (Nat.cast_nonneg _)
  have nonneg := Nat.cast_nonneg (α:=ℝ) K
  linarith

lemma linear_margin (n : ℕ) (hn : 1≤n) :
    0.25 < (1+cc)*n-(a n:ℝ) ∧ (1+cc)*n-(a n:ℝ) < 4 := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
  let i := Nat.nth (fun i => W i=1) b
  have hit : W i=1 := Nat.nth_mem_of_infinite ones_infinite b
  have rank : O i=b := Nat.count_nth_of_infinite ones_infinite b
  have apos : a (b+1)=i+1 := by simp [a,i]
  let k := i+10
  have len : i < (Q k).length := (show i < k+2 by dsimp [k]; omega).trans_le (Q_length k)
  have digit : (Q k)[i]=1 := by rw [←List.getD_eq_getElem (Q k) 0 len,←W_eq k i len]; exact hit
  let u := (Q k).take i
  let v := (Q k).drop (i+1)
  have he : Q k=u++1::v := by
    have h := List.take_append_drop i (Q k)
    rw [List.drop_eq_getElem_cons len,digit] at h
    exact h.symm
  have eq : 3*k=10+(3*k-10) := by dsimp [k]; omega
  change flat (tau^[3*k] [0])=u++1::v at he
  rw [eq] at he
  have w := stage _ u v he
  have size : u.length=i := List.length_take_of_le len.le
  have ones : u.count 1=b := ((counts_eq k i len.le).2).symm.trans rank
  simp only [weight,List.count_append,List.length_append,List.count_singleton,List.length_cons,
    List.length_nil,Nat.zero_add,beq_self_eq_true,if_true,ones,size,Nat.cast_add,Nat.cast_one] at w
  rw [show b.succ=b+1 from rfl,apos]
  push_cast
  simpa using w

end GoldenOnes

namespace GoldenOnes
open GoldenSource OMA.S_oeis_a288222 Filter Topology

noncomputable def slope : ℝ := (5 + Real.sqrt 5)/2

lemma slope_eq : slope = 1+cc := by
  obtain ⟨lo,hi,h⟩ := phi_spec
  unfold slope cc
  have e : (5:ℝ) = (2*phi-1)^2 := by nlinarith
  rw [show Real.sqrt 5 = 2*phi-1 by nth_rw 1 [e]; exact Real.sqrt_sq (by linarith)]
  ring

lemma ratio_lower (n : ℕ) (hn : 1≤n) : 1 ≤ (a n:ℝ)/(n:ℝ) := by
  have h := (Nat.nth_strictMono ones_infinite).id_le (n-1)
  change n-1 ≤ Nat.nth (fun i => W i=1) (n-1) at h
  have ind : n ≤ a n := by unfold a; omega
  have pos : 0 < (n:ℝ) := by exact_mod_cast hn
  exact (le_div_iff₀ pos).2 (by simpa using (show (n:ℝ)≤(a n:ℝ) by exact_mod_cast ind))

lemma frequency : Tendsto (fun n : ℕ => (a n:ℝ)/(n:ℝ)) atTop (𝓝 slope) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (4/ε)
  refine ⟨N+1,?_⟩
  intro n hn
  have hn' : 1≤n := by omega
  have pos : 0 < (n:ℝ) := by exact_mod_cast hn'
  have gt : (4:ℝ)<ε*n := by
    have h : (N:ℝ) ≤ n := by exact_mod_cast (show N≤n by omega)
    nlinarith [(div_lt_iff₀ hε).mp (hN.trans_le h)]
  have h := linear_margin n hn'
  rw [slope_eq,Real.dist_eq,abs_lt]
  constructor
  · have := (lt_div_iff₀ pos).mpr (show (1+cc-ε)*n < (a n:ℝ) by nlinarith [h.2])
    linarith
  · have := (div_lt_iff₀ pos).mpr (show (a n:ℝ)<(1+cc)*n by linarith [h.1])
    linarith

lemma first_one : a 1=1 := by
  simp [a,Nat.nth_zero_of_zero (p:=fun i => W i=1) (by decide +kernel)]

theorem intended :
    (3.618 ≤ slope ∧ slope ≤ 3.6181) ∧
    Tendsto (fun n : ℕ => (a n:ℝ)/(n:ℝ)) atTop (𝓝 slope) ∧
    (∀ n : ℕ, 1≤n → 1/4 < slope*n-(a n:ℝ) ∧ slope*n-(a n:ℝ)<4) ∧
    (∀ n : ℕ, 1 ≤ n → (0 < slope - (a n : ℝ) / (n : ℝ)) ∧ (slope - (a n : ℝ) / (n : ℝ) ≤ slope - 1)) ∧ a 1=1 := by
  obtain ⟨lo,hi⟩ := cc_bounds
  refine ⟨⟨by rw [slope_eq];linarith,by rw [slope_eq];linarith⟩,frequency,?_,?_,first_one⟩
  · intro n hn
    rw [slope_eq]
    rw [show (1:ℝ)/4=0.25 by norm_num]
    exact linear_margin n hn
  · intro n hn
    have bound := (linear_margin n hn).1
    have pos : 0 < (n:ℝ) := by exact_mod_cast hn
    have lt : (a n:ℝ)/(n:ℝ)<slope := (div_lt_iff₀ pos).mpr (by rw [slope_eq];linarith)
    have low := ratio_lower n hn
    constructor <;> linarith

end GoldenOnes

-- Earlier disproof of the printed empty range: https://github.com/lefttosolve2/open-math-agents/pull/47106

-- Credit: @uchiha-asha

/-!
The statement asks for a real number `m` with `0 < m - a n / n` and `m - a n / n < 0` for every
`n ≥ 1`. No real number is both positive and negative, so already `n = 1` is impossible.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a288222.main) := fun ⟨_, _, _, h⟩ => by have ⟨a, b⟩ := h 1 le_rfl; linarith
