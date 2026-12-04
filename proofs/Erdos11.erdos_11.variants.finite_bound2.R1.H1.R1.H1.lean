import OMAReductions.R_Erdos11_erdos_11_variants_finite_bound2_R1_H1_R1
import Mathlib

-- Credit: @PythonProgrammer77
/-!
This proves the catalogued lower range of Hercher's published finite computation
(Christian Hercher, Journal of Integer Sequences 28 (2025), Article 25.3.1).
For n = 2*j+1, divisibility of n-2^(t+1) by an odd prime square q² puts j-2^t
at index (q²-1)/2+q²*i. Each segment includes the 4096 earlier indices needed
by the thirteen shifts. Small q are handled by periodic masks, larger q by
a pruned, ordered binary tree for each possible odd cofactor. The kernel
checks the intersection of the thirteen translated masks on each segment.

The doubling-mask proof, monotonicity of the position function, and the use of
odd cofactor indices adapt @LordMike's proof for the smaller all_odd range.
-/


namespace OMA.E11Segment

def shared {α : Type} (x : ℕ) (f : ℕ → α) : α :=
  match x+1 with | 0 => f x | n+1 => f n

def spread (s : ℕ) : ℕ → ℕ
  | 0 => 1
  | j+1 => shared (spread s j) fun a => a ||| (a <<< (s * 2^j))

def wheel (q : ℕ) : Bool := 5 ≤ q && q%2 == 1 && q%3 != 0 && (q ≤ 31 ||
  [5,7,11,13,17,19,23,29,31].all (fun d => q%d != 0))

def site (base width q : ℕ) : ℕ :=
  if wheel q then
    let s := q*q
    let off := (s/2+s-base%s)%s
    if off < width then
      if width ≤ s then 1 <<< off
      else spread s (Nat.log2 (width/s)+1) <<< off
    else 0
  else 0

def small (base width : ℕ) : ℕ → ℕ → ℕ
  | 0, q => site base width q
  | h+1, q => small base width h q ||| small base width h (q+2^h)

def pos (q i : ℕ) : ℕ := (q*q-1)/2 + q*q*i

def tree (base bound i : ℕ) : ℕ → ℕ → ℕ
  | 0, q => if base ≤ pos q i && pos q i < bound && wheel q then 1 else 0
  | h+1, q =>
    if bound ≤ pos q i || pos (q+2^(h+1)-1) i < base then 0
    else
      let m := q + 2^h
      let d := max base (pos m i) - max base (pos q i)
      if bound ≤ pos m i then tree base bound i h q
      else tree base bound i h q ||| (tree base bound i h m <<< d)

def big (base bound Q : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => (tree base bound i 15 Q <<< (pos Q i - base)) ||| big base bound Q i

def overlap (mask : ℕ) : ℕ → ℕ
  | 0 => mask <<< 1
  | e+1 => (mask <<< 2^(e+1)) &&& overlap mask e

def clearChunk (base width d : ℕ) : Bool :=
  let Q := 2^d
  let bound := base+width+4096
  shared (small base (width+4096) d 0 ||| big base bound Q (bound/(Q*Q)+1)) fun mask =>
    ((overlap mask 12 >>> 4096) &&& ((1 <<< width)-1)) == 0


theorem shared_eq {α : Type} (x : ℕ) (f : ℕ → α) : shared x f = f x := rfl
theorem spread_testBit (p : ℕ) (hp : 0 < p) (j i : ℕ) :
    (spread p j).testBit i = decide (p ∣ i ∧ i < p * 2 ^ j) := by
  induction j generalizing i with
  | zero =>
    show (2 ^ 0).testBit i = _
    rw [Nat.testBit_two_pow, decide_eq_decide]
    constructor
    · rintro rfl
      exact ⟨dvd_zero p, by simpa using hp⟩
    · rintro ⟨⟨k, rfl⟩, h⟩
      have : k = 0 := by
        by_contra hk
        have : p * 1 ≤ p * k := Nat.mul_le_mul_left p (Nat.pos_of_ne_zero hk)
        simp at h
        omega
      simp [this]
  | succ j ih =>
    rw [spread, shared_eq, Nat.testBit_or, Nat.testBit_shiftLeft, ih, ih, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
    have h2 : p * 2 ^ (j + 1) = 2 * (p * 2 ^ j) := by rw [pow_succ]; ring
    have hd : p ∣ p * 2 ^ j := ⟨2 ^ j, rfl⟩
    rw [h2]
    generalize p * 2 ^ j = s at hd ⊢
    constructor
    · rintro (⟨h1, h3⟩ | ⟨h1, h3, h4⟩)
      · exact ⟨h1, by omega⟩
      · refine ⟨?_, by omega⟩
        have : p ∣ (i - s) + s := dvd_add h3 hd
        rwa [Nat.sub_add_cancel h1] at this
    · rintro ⟨h1, h3⟩
      by_cases h : i < s
      · left; exact ⟨h1, h⟩
      · right; exact ⟨by omega, Nat.dvd_sub h1 hd, by omega⟩

theorem pos_mono {q q' : ℕ} (i : ℕ) (h : q ≤ q') : pos q i ≤ pos q' i := by
  have h1 : q * q ≤ q' * q' := Nat.mul_le_mul h h
  have h2 : q * q * i ≤ q' * q' * i := Nat.mul_le_mul_right i h1
  have h3 : (q * q - 1) / 2 ≤ (q' * q' - 1) / 2 := Nat.div_le_div_right (by omega)
  unfold pos
  omega

theorem pos_mono_i (q : ℕ) {i i' : ℕ} (h : i ≤ i') : pos q i ≤ pos q i' := by
  have : q * q * i ≤ q * q * i' := Nat.mul_le_mul_left _ h
  unfold pos
  omega


theorem wheel_prime (q : ℕ) (hp : q.Prime) (hq : 3 < q) : wheel q = true := by
  have odd : q % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have no3 : q % 3 ≠ 0 := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h | h <;> omega
  have h5 : 5 ≤ q := by omega
  by_cases hq' : q ≤ 31
  · simp [wheel, odd, no3, h5, hq']
  · have hall : [5,7,11,13,17,19,23,29,31].all (fun d => q%d != 0) = true := by
      rw [List.all_eq_true]
      intro d hd
      have hd' : 5 ≤ d ∧ d ≤ 31 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
        omega
      rw [bne_iff_ne, ne_eq]
      intro h
      rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h) with h | h <;> omega
    simp [wheel, odd, no3, h5, hq', hall]

theorem first_residue {s base a i : ℕ} (hs : 0 < s) (ha : a < s) (hi : (base+i) % s = a) :
    i % s = (a+s-base%s)%s := by
  have hb := Nat.mod_lt base hs
  have hbase : base % s ≡ base [MOD s] := Nat.mod_modEq _ _
  have hadd : base % s + i ≡ a [MOD s] :=
    (hbase.add_right i).trans (by simpa [Nat.ModEq, Nat.mod_eq_of_lt ha] using hi)
  have hh : base%s + (a+s-base%s) = a+s := by omega
  have hz : base % s + (a+s-base%s) ≡ a [MOD s] := by rw [hh]; simp [Nat.ModEq]
  exact Nat.ModEq.add_left_cancel' _ (hadd.trans hz.symm)

theorem site_cover (base width q i : ℕ) (hg : wheel q = true) (hp : 0 < q)
    (hl : base ≤ pos q i) (hu : pos q i < base+width) :
    (site base width q).testBit (pos q i - base) = true := by
  let s := q*q
  have hs : 0 < s := Nat.mul_pos hp hp
  have odd : q % 2 = 1 := by
    unfold wheel at hg
    simp only [Bool.and_eq_true, beq_iff_eq] at hg
    exact hg.1.1.2
  have so : s % 2 = 1 := by simp [s, Nat.mul_mod, odd]
  have he : (q*q-1)/2 = s/2 := by change (s-1)/2=s/2; omega
  have ha : s/2 < s := by omega
  let j := pos q i - base
  have hj : base + j = pos q i := by dsimp [j]; omega
  have hw : j < width := by omega
  have hmod : (base+j)%s = s/2 := by
    rw [hj, pos, he]
    change (s/2+s*i)%s=s/2
    simp [Nat.add_mod, Nat.mod_eq_of_lt ha]
  have hr := first_residue hs ha hmod
  have hle := Nat.mod_le j s
  have hd : s ∣ j - j%s := Nat.dvd_sub_mod _
  have hlw : j%s < width := by omega
  change (site base width q).testBit j = true
  simp only [site, hg, if_true]
  change Nat.testBit (if (s/2+s-base%s)%s < width then (if width ≤ s then 1 <<< ((s/2+s-base%s)%s) else spread s (Nat.log2 (width/s)+1) <<< ((s/2+s-base%s)%s)) else 0) j = true
  rw [← hr, if_pos hlw]
  by_cases hsw : width ≤ s
  · rw [if_pos hsw, Nat.testBit_shiftLeft, Nat.mod_eq_of_lt (show j < s by omega)]
    simp
  · rw [if_neg hsw, Nat.testBit_shiftLeft, spread_testBit _ hs, Bool.and_eq_true,
      decide_eq_true_eq, decide_eq_true_eq]
    have hlarge : width < s * 2^(Nat.log2 (width/s)+1) := by
      have h := (Nat.div_lt_iff_lt_mul hs).mp (Nat.lt_log2_self (n := width/s))
      simpa [Nat.mul_comm] using h
    exact ⟨hle, hd, by omega⟩

theorem small_cover (base width : ℕ) : ∀ h lo q i, lo ≤ q → q < lo+2^h →
    (site base width q).testBit i = true → (small base width h lo).testBit i = true := by
  intro h
  induction h with
  | zero =>
    intro lo q i hl hu hs
    have : lo = q := by simp at hu; omega
    simpa [small, this] using hs
  | succ h ih =>
    intro lo q i hl hu hs
    rw [small, Nat.testBit_or, Bool.or_eq_true]
    by_cases hm : q < lo+2^h
    · exact Or.inl (ih _ _ _ hl hm hs)
    · exact Or.inr (ih _ _ _ (by omega) (by rw [pow_succ] at hu; omega) hs)

theorem tree_cover (base bound i : ℕ) : ∀ h lo q, lo ≤ q → q < lo+2^h →
    wheel q = true → base ≤ pos q i → pos q i < bound →
    (tree base bound i h lo).testBit (pos q i - max base (pos lo i)) = true := by
  intro h
  induction h with
  | zero =>
    intro lo q hl hu hg hb he
    have hlo : lo = q := by simp at hu; omega
    subst lo
    simp [tree, hb, he, hg]
  | succ h ih =>
    intro lo q hl hu hg hb he
    have hlp := pos_mono i hl
    have hup := pos_mono i (show q ≤ lo+2^(h+1)-1 by omega)
    have hbound : ¬ bound ≤ pos lo i := by omega
    have hbase : ¬ pos (lo+2^(h+1)-1) i < base := by omega
    rw [tree]
    simp only [decide_eq_false hbound, decide_eq_false hbase, Bool.false_or, Bool.false_eq_true,
      if_false]
    by_cases hc : bound ≤ pos (lo+2^h) i
    · rw [if_pos hc]
      exact ih lo q hl (by
        by_contra! h
        have := pos_mono i h
        omega) hg hb he
    · rw [if_neg hc, Nat.testBit_or, Bool.or_eq_true]
      by_cases hm : q < lo+2^h
      · exact Or.inl (ih _ _ hl hm hg hb he)
      · right
        have h1 := pos_mono i (show lo+2^h ≤ q by omega)
        have h2 := pos_mono i (show lo ≤ lo+2^h by omega)
        have ha : max base (pos lo i) ≤ max base (pos (lo+2^h) i) := max_le_max_left _ h2
        have hc' : max base (pos (lo+2^h) i) ≤ pos q i := max_le hb h1
        rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨by omega, ?_⟩
        have hd : pos q i - max base (pos lo i) -
            (max base (pos (lo+2^h) i) - max base (pos lo i)) =
            pos q i - max base (pos (lo+2^h) i) := by omega
        rw [hd]
        exact ih _ _ (by omega) (by rw [pow_succ] at hu; omega) hg hb he

theorem big_cover (base bound Q : ℕ) : ∀ I i q, i < I → Q ≤ q → q < Q+2^15 →
    wheel q = true → base ≤ pos q i → pos q i < bound →
    (big base bound Q I).testBit (pos q i - base) = true := by
  intro I
  induction I with
  | zero => intro i q hi; omega
  | succ I ih =>
    intro i q hi hl hu hg hb he
    rw [big, Nat.testBit_or, Bool.or_eq_true]
    by_cases h : i = I
    · subst I
      left
      have hm := pos_mono i hl
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨by omega, ?_⟩
      have hd : pos q i - base - (pos Q i - base) = pos q i - max base (pos Q i) := by omega
      rw [hd]
      exact tree_cover base bound i 15 Q q hl hu hg hb he
    · exact Or.inr (ih _ _ (by omega) hl hu hg hb he)

theorem mark_cover (base width d q i : ℕ) (hq : q.Prime) (h3 : 3 < q) (hu : q < 2^d+2^15)
    (hl : base ≤ pos q i) (he : pos q i < base+width) :
    (small base width d 0 ||| big base (base+width) (2^d) ((base+width)/(2^d*2^d)+1)).testBit
      (pos q i-base) = true := by
  rw [Nat.testBit_or, Bool.or_eq_true]
  have hg := wheel_prime q hq h3
  by_cases ht : q < 2^d
  · left
    exact small_cover base width d 0 q _ (by omega) (by simpa) (site_cover _ _ _ _ hg hq.pos hl he)
  · right
    have hQ : 2^d ≤ q := by omega
    have hsq := Nat.mul_le_mul hQ hQ
    have hi := Nat.mul_le_mul_right i hsq
    have hw : i*(2^d*2^d) ≤ base+width := by unfold pos at he; rw [Nat.mul_comm]; omega
    have hI := (Nat.le_div_iff_mul_le (show 0 < 2^d*2^d by positivity)).mpr hw
    exact big_cover _ _ _ _ _ _ (by omega) hQ hu hg hl he

theorem overlap_true (mask n : ℕ) : ∀ T, (∀ t ≤ T, 2^t ≤ n ∧ mask.testBit (n-2^t) = true) →
    (overlap mask T).testBit n = true := by
  intro T
  induction T with
  | zero =>
    intro h
    simpa only [overlap, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
      pow_zero] using (h 0 (le_refl 0))
  | succ T ih =>
    intro h
    rw [overlap, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq]
    exact ⟨h _ (le_refl _), ih (fun k hk => h k (by omega))⟩

theorem witness_index {j t q : ℕ} (ht : 2^t ≤ j) (hhi : 2*j+1 ≤ 2^30)
    (hp : q.Prime) (h3 : 3 < q) (hd : q^2 ∣ 2*j+1 - 2^(t+1)) :
    q ≤ 32768 ∧ ∃ i, j-2^t = pos q i := by
  obtain ⟨m, hm⟩ := hd
  have ht2 : 2^(t+1) = 2*2^t := by rw [pow_succ, Nat.mul_comm]
  have hn : 2*(j-2^t)+1 = q*q*m := by rw [← sq, ← hm, ht2]; omega
  have hodd : m%2=1 := by
    rcases Nat.even_or_odd m with ⟨r,hr⟩ | ⟨r,hr⟩
    · have he : 2*(j-2^t)+1=2*(q*q*r) := by rw [hn, hr]; ring
      omega
    · omega
  obtain ⟨i, rfl⟩ : ∃ i, m = 2*i+1 := ⟨m/2, by omega⟩
  have hh : 2*(j-2^t)+1 = 2*(q*q*i)+q*q := by rw [hn]; ring
  have qo : q%2=1 := hp.eq_two_or_odd.resolve_left (by omega)
  have so : (q*q)%2=1 := by simp [Nat.mul_mod, qo]
  constructor
  · by_contra! hc
    have hs := Nat.mul_le_mul (show 32769 ≤ q by omega) (show 32769 ≤ q by omega)
    norm_num at hhi hs
    omega
  · exact ⟨i, by unfold pos; omega⟩

theorem reject_chunk {base width d j : ℕ} (hl : base+4096 ≤ j) (hu : j < base+4096+width)
    (hhi : 2*j+1 ≤ 2^30) (hc : clearChunk base width d = true)
    (p : Fin 13 → ℕ) (hp : ∀ i, (p i).Prime ∧ 3 < p i ∧ (p i)^2 ∣ 2*j+1-2^(i.val+1)) : False := by
  let mask := small base (width+4096) d 0 |||
    big base (base+width+4096) (2^d) ((base+width+4096)/(2^d*2^d)+1)
  have hm : ∀ t ≤ 12, 2^t ≤ j-base ∧ mask.testBit (j-base-2^t) = true := by
    intro t ht
    let f : Fin 13 := ⟨t, by omega⟩
    have hpow : 2^t ≤ 4096 := calc
      _ ≤ (2:ℕ)^12 := Nat.pow_le_pow_right (by decide) ht
      _ = _ := by decide
    have ⟨hq, h3, hdiv⟩ := hp f
    obtain ⟨hb, i, hi⟩ := witness_index (show 2^t ≤ j by omega) hhi hq h3 hdiv
    have hupper : pos (p f) i ≤ j := hi ▸ Nat.sub_le j _
    have hm := mark_cover base (width+4096) d (p f) i hq h3
      (by have := Nat.two_pow_pos d; norm_num; omega) (by omega) (by omega)
    have hbit : pos (p f) i - base = j-base-2^t := by omega
    rw [hbit, ← Nat.add_assoc] at hm
    exact ⟨by omega, hm⟩
  have overlapBit := overlap_true mask (j-base) 12 hm
  rw [clearChunk, shared_eq, beq_iff_eq] at hc
  change ((overlap mask 12 >>> 4096) &&& ((1 <<< width)-1)) = 0 at hc
  have hcbit := congrArg (fun b => Nat.testBit b (j-(base+4096))) hc
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.one_shiftLeft,
    Nat.testBit_two_pow_sub_one, Nat.zero_testBit] at hcbit
  rw [show 4096 + (j - (base+4096)) = j-base by omega, overlapBit,
    decide_eq_true (show j-(base+4096) < width by omega)] at hcbit
  contradiction

def checkedThrough (m : ℕ) : Prop :=
  ∀ c < m, clearChunk (c*2097152) 2097152 11 = true

theorem checkedZero : checkedThrough 0 := by intro c hc; omega

theorem checkedNext {m : ℕ} (previous : checkedThrough m)
    (current : clearChunk (m*2097152) 2097152 11 = true) : checkedThrough (m+1) := by
  intro c hc
  by_cases hl : c < m
  · exact previous c hl
  · have : c = m := by omega
    rwa [this]

theorem noWitness (allChunks : checkedThrough 256) {n : ℕ} (hn : Odd n) (hl : 2^13 < n)
    (hu : n ≤ 2^30) (p : Fin 13 → ℕ)
    (hp : ∀ i, (p i).Prime ∧ 3 < p i ∧ p i < 2^25 ∧ (p i)^2 ∣ n-2^(i.val+1)) : False := by
  obtain ⟨j, rfl⟩ := hn
  let c := (j-4096)/2097152
  have h : 4096 ≤ j := by norm_num at hl; omega
  have hleft : c*2097152+4096 ≤ j := by dsimp [c]; omega
  have hright : j < c*2097152+4096+2097152 := by dsimp [c]; omega
  have hc : c < 256 := by dsimp [c]; norm_num at hu; omega
  exact reject_chunk hleft hright hu (allChunks c hc) p (fun i =>
    ⟨(hp i).1, (hp i).2.1, (hp i).2.2.2⟩)

/-- The index is data so the kernel finishes the preceding segment before starting the next. -/
structure Cursor where
  index : ℕ
  covered : checkedThrough index

def initial : Cursor := ⟨0, checkedZero⟩

def advance (a : Cursor) (h : clearChunk (a.index*2097152) 2097152 11 = true) : Cursor :=
  ⟨a.index+1, checkedNext a.covered h⟩

def c1 : Cursor := advance initial (by decide +kernel)
def c2 : Cursor := advance c1 (by decide +kernel)
def c3 : Cursor := advance c2 (by decide +kernel)
def c4 : Cursor := advance c3 (by decide +kernel)
def c5 : Cursor := advance c4 (by decide +kernel)
def c6 : Cursor := advance c5 (by decide +kernel)
def c7 : Cursor := advance c6 (by decide +kernel)
def c8 : Cursor := advance c7 (by decide +kernel)
def c9 : Cursor := advance c8 (by decide +kernel)
def c10 : Cursor := advance c9 (by decide +kernel)
def c11 : Cursor := advance c10 (by decide +kernel)
def c12 : Cursor := advance c11 (by decide +kernel)
def c13 : Cursor := advance c12 (by decide +kernel)
def c14 : Cursor := advance c13 (by decide +kernel)
def c15 : Cursor := advance c14 (by decide +kernel)
def c16 : Cursor := advance c15 (by decide +kernel)
def c17 : Cursor := advance c16 (by decide +kernel)
def c18 : Cursor := advance c17 (by decide +kernel)
def c19 : Cursor := advance c18 (by decide +kernel)
def c20 : Cursor := advance c19 (by decide +kernel)
def c21 : Cursor := advance c20 (by decide +kernel)
def c22 : Cursor := advance c21 (by decide +kernel)
def c23 : Cursor := advance c22 (by decide +kernel)
def c24 : Cursor := advance c23 (by decide +kernel)
def c25 : Cursor := advance c24 (by decide +kernel)
def c26 : Cursor := advance c25 (by decide +kernel)
def c27 : Cursor := advance c26 (by decide +kernel)
def c28 : Cursor := advance c27 (by decide +kernel)
def c29 : Cursor := advance c28 (by decide +kernel)
def c30 : Cursor := advance c29 (by decide +kernel)
def c31 : Cursor := advance c30 (by decide +kernel)
def c32 : Cursor := advance c31 (by decide +kernel)
def c33 : Cursor := advance c32 (by decide +kernel)
def c34 : Cursor := advance c33 (by decide +kernel)
def c35 : Cursor := advance c34 (by decide +kernel)
def c36 : Cursor := advance c35 (by decide +kernel)
def c37 : Cursor := advance c36 (by decide +kernel)
def c38 : Cursor := advance c37 (by decide +kernel)
def c39 : Cursor := advance c38 (by decide +kernel)
def c40 : Cursor := advance c39 (by decide +kernel)
def c41 : Cursor := advance c40 (by decide +kernel)
def c42 : Cursor := advance c41 (by decide +kernel)
def c43 : Cursor := advance c42 (by decide +kernel)
def c44 : Cursor := advance c43 (by decide +kernel)
def c45 : Cursor := advance c44 (by decide +kernel)
def c46 : Cursor := advance c45 (by decide +kernel)
def c47 : Cursor := advance c46 (by decide +kernel)
def c48 : Cursor := advance c47 (by decide +kernel)
def c49 : Cursor := advance c48 (by decide +kernel)
def c50 : Cursor := advance c49 (by decide +kernel)
def c51 : Cursor := advance c50 (by decide +kernel)
def c52 : Cursor := advance c51 (by decide +kernel)
def c53 : Cursor := advance c52 (by decide +kernel)
def c54 : Cursor := advance c53 (by decide +kernel)
def c55 : Cursor := advance c54 (by decide +kernel)
def c56 : Cursor := advance c55 (by decide +kernel)
def c57 : Cursor := advance c56 (by decide +kernel)
def c58 : Cursor := advance c57 (by decide +kernel)
def c59 : Cursor := advance c58 (by decide +kernel)
def c60 : Cursor := advance c59 (by decide +kernel)
def c61 : Cursor := advance c60 (by decide +kernel)
def c62 : Cursor := advance c61 (by decide +kernel)
def c63 : Cursor := advance c62 (by decide +kernel)
def c64 : Cursor := advance c63 (by decide +kernel)
def c65 : Cursor := advance c64 (by decide +kernel)
def c66 : Cursor := advance c65 (by decide +kernel)
def c67 : Cursor := advance c66 (by decide +kernel)
def c68 : Cursor := advance c67 (by decide +kernel)
def c69 : Cursor := advance c68 (by decide +kernel)
def c70 : Cursor := advance c69 (by decide +kernel)
def c71 : Cursor := advance c70 (by decide +kernel)
def c72 : Cursor := advance c71 (by decide +kernel)
def c73 : Cursor := advance c72 (by decide +kernel)
def c74 : Cursor := advance c73 (by decide +kernel)
def c75 : Cursor := advance c74 (by decide +kernel)
def c76 : Cursor := advance c75 (by decide +kernel)
def c77 : Cursor := advance c76 (by decide +kernel)
def c78 : Cursor := advance c77 (by decide +kernel)
def c79 : Cursor := advance c78 (by decide +kernel)
def c80 : Cursor := advance c79 (by decide +kernel)
def c81 : Cursor := advance c80 (by decide +kernel)
def c82 : Cursor := advance c81 (by decide +kernel)
def c83 : Cursor := advance c82 (by decide +kernel)
def c84 : Cursor := advance c83 (by decide +kernel)
def c85 : Cursor := advance c84 (by decide +kernel)
def c86 : Cursor := advance c85 (by decide +kernel)
def c87 : Cursor := advance c86 (by decide +kernel)
def c88 : Cursor := advance c87 (by decide +kernel)
def c89 : Cursor := advance c88 (by decide +kernel)
def c90 : Cursor := advance c89 (by decide +kernel)
def c91 : Cursor := advance c90 (by decide +kernel)
def c92 : Cursor := advance c91 (by decide +kernel)
def c93 : Cursor := advance c92 (by decide +kernel)
def c94 : Cursor := advance c93 (by decide +kernel)
def c95 : Cursor := advance c94 (by decide +kernel)
def c96 : Cursor := advance c95 (by decide +kernel)
def c97 : Cursor := advance c96 (by decide +kernel)
def c98 : Cursor := advance c97 (by decide +kernel)
def c99 : Cursor := advance c98 (by decide +kernel)
def c100 : Cursor := advance c99 (by decide +kernel)
def c101 : Cursor := advance c100 (by decide +kernel)
def c102 : Cursor := advance c101 (by decide +kernel)
def c103 : Cursor := advance c102 (by decide +kernel)
def c104 : Cursor := advance c103 (by decide +kernel)
def c105 : Cursor := advance c104 (by decide +kernel)
def c106 : Cursor := advance c105 (by decide +kernel)
def c107 : Cursor := advance c106 (by decide +kernel)
def c108 : Cursor := advance c107 (by decide +kernel)
def c109 : Cursor := advance c108 (by decide +kernel)
def c110 : Cursor := advance c109 (by decide +kernel)
def c111 : Cursor := advance c110 (by decide +kernel)
def c112 : Cursor := advance c111 (by decide +kernel)
def c113 : Cursor := advance c112 (by decide +kernel)
def c114 : Cursor := advance c113 (by decide +kernel)
def c115 : Cursor := advance c114 (by decide +kernel)
def c116 : Cursor := advance c115 (by decide +kernel)
def c117 : Cursor := advance c116 (by decide +kernel)
def c118 : Cursor := advance c117 (by decide +kernel)
def c119 : Cursor := advance c118 (by decide +kernel)
def c120 : Cursor := advance c119 (by decide +kernel)
def c121 : Cursor := advance c120 (by decide +kernel)
def c122 : Cursor := advance c121 (by decide +kernel)
def c123 : Cursor := advance c122 (by decide +kernel)
def c124 : Cursor := advance c123 (by decide +kernel)
def c125 : Cursor := advance c124 (by decide +kernel)
def c126 : Cursor := advance c125 (by decide +kernel)
def c127 : Cursor := advance c126 (by decide +kernel)
def c128 : Cursor := advance c127 (by decide +kernel)
def c129 : Cursor := advance c128 (by decide +kernel)
def c130 : Cursor := advance c129 (by decide +kernel)
def c131 : Cursor := advance c130 (by decide +kernel)
def c132 : Cursor := advance c131 (by decide +kernel)
def c133 : Cursor := advance c132 (by decide +kernel)
def c134 : Cursor := advance c133 (by decide +kernel)
def c135 : Cursor := advance c134 (by decide +kernel)
def c136 : Cursor := advance c135 (by decide +kernel)
def c137 : Cursor := advance c136 (by decide +kernel)
def c138 : Cursor := advance c137 (by decide +kernel)
def c139 : Cursor := advance c138 (by decide +kernel)
def c140 : Cursor := advance c139 (by decide +kernel)
def c141 : Cursor := advance c140 (by decide +kernel)
def c142 : Cursor := advance c141 (by decide +kernel)
def c143 : Cursor := advance c142 (by decide +kernel)
def c144 : Cursor := advance c143 (by decide +kernel)
def c145 : Cursor := advance c144 (by decide +kernel)
def c146 : Cursor := advance c145 (by decide +kernel)
def c147 : Cursor := advance c146 (by decide +kernel)
def c148 : Cursor := advance c147 (by decide +kernel)
def c149 : Cursor := advance c148 (by decide +kernel)
def c150 : Cursor := advance c149 (by decide +kernel)
def c151 : Cursor := advance c150 (by decide +kernel)
def c152 : Cursor := advance c151 (by decide +kernel)
def c153 : Cursor := advance c152 (by decide +kernel)
def c154 : Cursor := advance c153 (by decide +kernel)
def c155 : Cursor := advance c154 (by decide +kernel)
def c156 : Cursor := advance c155 (by decide +kernel)
def c157 : Cursor := advance c156 (by decide +kernel)
def c158 : Cursor := advance c157 (by decide +kernel)
def c159 : Cursor := advance c158 (by decide +kernel)
def c160 : Cursor := advance c159 (by decide +kernel)
def c161 : Cursor := advance c160 (by decide +kernel)
def c162 : Cursor := advance c161 (by decide +kernel)
def c163 : Cursor := advance c162 (by decide +kernel)
def c164 : Cursor := advance c163 (by decide +kernel)
def c165 : Cursor := advance c164 (by decide +kernel)
def c166 : Cursor := advance c165 (by decide +kernel)
def c167 : Cursor := advance c166 (by decide +kernel)
def c168 : Cursor := advance c167 (by decide +kernel)
def c169 : Cursor := advance c168 (by decide +kernel)
def c170 : Cursor := advance c169 (by decide +kernel)
def c171 : Cursor := advance c170 (by decide +kernel)
def c172 : Cursor := advance c171 (by decide +kernel)
def c173 : Cursor := advance c172 (by decide +kernel)
def c174 : Cursor := advance c173 (by decide +kernel)
def c175 : Cursor := advance c174 (by decide +kernel)
def c176 : Cursor := advance c175 (by decide +kernel)
def c177 : Cursor := advance c176 (by decide +kernel)
def c178 : Cursor := advance c177 (by decide +kernel)
def c179 : Cursor := advance c178 (by decide +kernel)
def c180 : Cursor := advance c179 (by decide +kernel)
def c181 : Cursor := advance c180 (by decide +kernel)
def c182 : Cursor := advance c181 (by decide +kernel)
def c183 : Cursor := advance c182 (by decide +kernel)
def c184 : Cursor := advance c183 (by decide +kernel)
def c185 : Cursor := advance c184 (by decide +kernel)
def c186 : Cursor := advance c185 (by decide +kernel)
def c187 : Cursor := advance c186 (by decide +kernel)
def c188 : Cursor := advance c187 (by decide +kernel)
def c189 : Cursor := advance c188 (by decide +kernel)
def c190 : Cursor := advance c189 (by decide +kernel)
def c191 : Cursor := advance c190 (by decide +kernel)
def c192 : Cursor := advance c191 (by decide +kernel)
def c193 : Cursor := advance c192 (by decide +kernel)
def c194 : Cursor := advance c193 (by decide +kernel)
def c195 : Cursor := advance c194 (by decide +kernel)
def c196 : Cursor := advance c195 (by decide +kernel)
def c197 : Cursor := advance c196 (by decide +kernel)
def c198 : Cursor := advance c197 (by decide +kernel)
def c199 : Cursor := advance c198 (by decide +kernel)
def c200 : Cursor := advance c199 (by decide +kernel)
def c201 : Cursor := advance c200 (by decide +kernel)
def c202 : Cursor := advance c201 (by decide +kernel)
def c203 : Cursor := advance c202 (by decide +kernel)
def c204 : Cursor := advance c203 (by decide +kernel)
def c205 : Cursor := advance c204 (by decide +kernel)
def c206 : Cursor := advance c205 (by decide +kernel)
def c207 : Cursor := advance c206 (by decide +kernel)
def c208 : Cursor := advance c207 (by decide +kernel)
def c209 : Cursor := advance c208 (by decide +kernel)
def c210 : Cursor := advance c209 (by decide +kernel)
def c211 : Cursor := advance c210 (by decide +kernel)
def c212 : Cursor := advance c211 (by decide +kernel)
def c213 : Cursor := advance c212 (by decide +kernel)
def c214 : Cursor := advance c213 (by decide +kernel)
def c215 : Cursor := advance c214 (by decide +kernel)
def c216 : Cursor := advance c215 (by decide +kernel)
def c217 : Cursor := advance c216 (by decide +kernel)
def c218 : Cursor := advance c217 (by decide +kernel)
def c219 : Cursor := advance c218 (by decide +kernel)
def c220 : Cursor := advance c219 (by decide +kernel)
def c221 : Cursor := advance c220 (by decide +kernel)
def c222 : Cursor := advance c221 (by decide +kernel)
def c223 : Cursor := advance c222 (by decide +kernel)
def c224 : Cursor := advance c223 (by decide +kernel)
def c225 : Cursor := advance c224 (by decide +kernel)
def c226 : Cursor := advance c225 (by decide +kernel)
def c227 : Cursor := advance c226 (by decide +kernel)
def c228 : Cursor := advance c227 (by decide +kernel)
def c229 : Cursor := advance c228 (by decide +kernel)
def c230 : Cursor := advance c229 (by decide +kernel)
def c231 : Cursor := advance c230 (by decide +kernel)
def c232 : Cursor := advance c231 (by decide +kernel)
def c233 : Cursor := advance c232 (by decide +kernel)
def c234 : Cursor := advance c233 (by decide +kernel)
def c235 : Cursor := advance c234 (by decide +kernel)
def c236 : Cursor := advance c235 (by decide +kernel)
def c237 : Cursor := advance c236 (by decide +kernel)
def c238 : Cursor := advance c237 (by decide +kernel)
def c239 : Cursor := advance c238 (by decide +kernel)
def c240 : Cursor := advance c239 (by decide +kernel)
def c241 : Cursor := advance c240 (by decide +kernel)
def c242 : Cursor := advance c241 (by decide +kernel)
def c243 : Cursor := advance c242 (by decide +kernel)
def c244 : Cursor := advance c243 (by decide +kernel)
def c245 : Cursor := advance c244 (by decide +kernel)
def c246 : Cursor := advance c245 (by decide +kernel)
def c247 : Cursor := advance c246 (by decide +kernel)
def c248 : Cursor := advance c247 (by decide +kernel)
def c249 : Cursor := advance c248 (by decide +kernel)
def c250 : Cursor := advance c249 (by decide +kernel)
def c251 : Cursor := advance c250 (by decide +kernel)
def c252 : Cursor := advance c251 (by decide +kernel)
def c253 : Cursor := advance c252 (by decide +kernel)
def c254 : Cursor := advance c253 (by decide +kernel)
def c255 : Cursor := advance c254 (by decide +kernel)
def c256 : Cursor := advance c255 (by decide +kernel)

set_option maxRecDepth 100000 in
theorem fullRange : checkedThrough 256 := c256.covered

end OMA.E11Segment

theorem OMA.solution : OMA.R_Erdos11_erdos_11_variants_finite_bound2_R1_H1_R1.H1 := by
  intro n hn hlo hhi _ p _ hp
  exact OMA.E11Segment.noWitness OMA.E11Segment.fullRange hn hlo hhi p hp
