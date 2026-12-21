import Mathlib


/-! Incidence sums for signed configurations in a possible plane of order twelve.
The first and second moments reuse the earlier OrderTwelve proof. -/

open Configuration Finset
open scoped Classical

namespace SignedTwelve

variable {P L : Type} [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]

noncomputable def lineSum (x : P → ℤ) (l : L) : ℤ :=
  ∑ p, if p ∈ l then x p else 0

theorem through_point (h : ProjectivePlane.order P L = 12) (p : P) :
    (∑ l : L, if p ∈ l then (1 : ℤ) else 0) = 13 := by
  rw [Finset.sum_boole, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  change (lineCount L p : ℤ) = _
  rw [ProjectivePlane.lineCount_eq L p, h]
  norm_num

-- The common-line count is adapted from the Left to Solve Bruck–Ryser proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos723.erdos_723.variants.bruck_ryser.lean
theorem common_lines (h : ProjectivePlane.order P L = 12) (p q : P) :
    (∑ l : L, if p ∈ l ∧ q ∈ l then (1 : ℤ) else 0) = if p = q then 13 else 1 := by
  by_cases hpq : p = q
  · subst q
    simpa using through_point h p
  · obtain ⟨l₀, hl₀, unique⟩ := HasLines.existsUnique_line P L p q hpq
    have eqn (l : L) : (p ∈ l ∧ q ∈ l) ↔ l = l₀ := ⟨unique l, fun e => e ▸ hl₀⟩
    simp [eqn, hpq]

omit [ProjectivePlane P L] in
theorem incidence_pairing (x : P → ℤ) (y : L → ℤ) :
    (∑ l, lineSum x l * y l) = ∑ p, x p * ∑ l, if p ∈ l then y l else 0 := by
  simp only [lineSum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [ite_mul, mul_ite]

theorem pencil (h : ProjectivePlane.order P L = 12) (x : P → ℤ) (p : P) :
    (∑ l : L, if p ∈ l then lineSum x l else 0) = (∑ q, x q) + 12 * x p := by
  have expand (l : L) : (if p ∈ l then lineSum x l else 0) =
      ∑ q, (if p ∈ l ∧ q ∈ l then (1 : ℤ) else 0) * x q := by
    by_cases hp : p ∈ l <;> simp [hp, lineSum, ite_mul]
  have splitTerm (q : P) : (if p = q then (13 : ℤ) else 1) * x q =
      x q + (if p = q then 12 * x p else 0) := by
    by_cases he : p = q
    · subst q; simp; ring
    · simp [he]
  simp_rw [expand]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, common_lines h, splitTerm]
  simp [Finset.sum_add_distrib]

theorem first_moment (h : ProjectivePlane.order P L = 12) (x : P → ℤ) :
    (∑ l : L, lineSum x l) = 13 * ∑ p, x p := by
  have pair := incidence_pairing x (fun _ : L => (1 : ℤ))
  simp only [mul_one, through_point h, ← Finset.sum_mul] at pair
  simpa [mul_comm] using pair

theorem second_moment (h : ProjectivePlane.order P L = 12) (x : P → ℤ) :
    (∑ l : L, (lineSum x l)^2) = (∑ p, x p)^2 + 12 * ∑ p, (x p)^2 := by
  calc
    _ = ∑ p, x p * ((∑ q, x q) + 12 * x p) := by
      simpa only [pow_two, pencil h] using incidence_pairing x (lineSum x : L → ℤ)
    _ = ∑ p, (x p * (∑ q, x q) + 12 * (x p)^2) := by
      apply Finset.sum_congr rfl
      intro p _
      ring
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, pow_two]

omit [Fintype L] [ProjectivePlane P L] in
theorem lsum_add (f g : P → ℤ) (l : L) :
    lineSum (fun p => f p + g p) l = lineSum f l + lineSum g l := by
  simp only [lineSum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun p _ => by split_ifs <;> simp)

omit [Fintype L] [ProjectivePlane P L] in
theorem lsum_sub (f g : P → ℤ) (l : L) :
    lineSum (fun p => f p - g p) l = lineSum f l - lineSum g l := by
  simp only [lineSum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun p _ => by split_ifs <;> simp)

omit [Fintype L] [ProjectivePlane P L] in
theorem lsum_mul (c : ℤ) (f : P → ℤ) (l : L) :
    lineSum (fun p => c * f p) l = c * lineSum f l := by
  simp [lineSum, Finset.mul_sum, mul_ite]

omit [Fintype L] [ProjectivePlane P L] in
theorem lsum_nonneg {f : P → ℤ} (hf : ∀ p, 0 ≤ f p) (l : L) : 0 ≤ lineSum f l :=
  Finset.sum_nonneg (fun p _ => by split_ifs <;> simp [hf])

theorem lsum_one (h : ProjectivePlane.order P L = 12) (l : L) :
    lineSum (fun _ : P => 1) l = 13 :=
  through_point ((ProjectivePlane.Dual.order P L).trans h) (l : Dual L)

omit [Fintype L] [ProjectivePlane P L] in
theorem lsum_mono_at (f g : P → ℤ) (l : L) (le : ∀ p, p ∈ l → f p ≤ g p) :
    lineSum f l ≤ lineSum g l := by
  apply Finset.sum_le_sum
  intro p _
  split_ifs with hp
  · exact le p hp
  · rfl

omit [Fintype L] [ProjectivePlane P L] in
theorem witness_pos {f : P → ℤ} {l : L} (pos : 0 < lineSum f l) :
    ∃ p, p ∈ l ∧ 0 < f p := by
  by_contra! nh
  have bound := lsum_mono_at f (fun _ => 0) l nh
  have nz : lineSum f l ≤ 0 := by simpa [lineSum] using bound
  exact (not_lt_of_ge nz) pos

theorem pencil_bound (h : ProjectivePlane.order P L = 12) (f : P → ℤ)
    {p : P} {l : L} (hp : p ∈ l) (k : ℤ) (low : ∀ m : L, p ∈ m → k ≤ lineSum f m) :
    lineSum f l + 12*k ≤ (∑ q, f q) + 12*f p := by
  let cost (m : L) : ℤ := if p ∈ m then lineSum f m-k else 0
  have nn (m : L) : 0 ≤ cost m := by
    dsimp [cost]
    split_ifs with hm
    · exact sub_nonneg.mpr (low m hm)
    · rfl
  have split (m : L) : cost m =
      (if p ∈ m then lineSum f m else 0) - k*(if p ∈ m then 1 else 0) := by
    by_cases hm : p ∈ m <;> simp [cost, hm]
  have total : (∑ m, cost m) = (∑ q, f q) + 12*f p - k*13 := by
    simp_rw [split]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, through_point h, pencil h]
  have le := Finset.single_le_sum (fun m _ => nn m) (Finset.mem_univ l)
  rw [total] at le
  simp only [cost, hp, if_true] at le
  omega

theorem mixed_moment (h : ProjectivePlane.order P L = 12) (f g : P → ℤ) :
    (∑ l : L, lineSum f l * lineSum g l) =
      (∑ p, f p)*(∑ p, g p) + 12*∑ p, f p*g p := by
  rw [incidence_pairing]
  simp_rw [pencil h g]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ring

end SignedTwelve

/-! A finite certificate for the signed incidence count in order twelve. -/

open Finset
namespace SignedTwelve

structure Quadratic where
  k : ℤ
  x : ℤ
  y : ℤ
  xx : ℤ
  xy : ℤ
  yy : ℤ
  deriving DecidableEq

def Quadratic.atPair (c : Quadratic) (i j : ℤ) : ℤ :=
  c.k + c.x*i + c.y*j + c.xx*(i*(i-1)) + c.xy*(i*j) + c.yy*(j*(j-1))

def Quadratic.total (c : Quadratic) (a b : ℤ) : ℤ :=
  c.k*157 + c.x*(13*a) + c.y*(13*b) + c.xx*(a*(a-1)) + c.xy*(a*b) + c.yy*(b*(b-1))

def admissible (a b i j : ℤ) : Prop :=
  0 ≤ i ∧ 0 ≤ j ∧ i ≤ a ∧ j ≤ b ∧ i+j < 13 ∧ (i-j)%3 = 1 ∧
    2*i+j ≤ 2*a+b-24 ∧ (0 < j → i+2*j ≤ a+2*b-24)

instance (a b i j : ℤ) : Decidable (admissible a b i j) := by unfold admissible; infer_instance

def separator : ℤ → ℤ → Quadratic
  | 4, 18 => ⟨0, 0, 0, -1, 0, 0⟩
  | 7, 12 => ⟨0, 0, 0, -1, 0, 0⟩
  | 7, 15 => ⟨-4, 4, 2, -1, -2, 0⟩
  | 10, 6 => ⟨0, 0, -1, 0, 0, 0⟩
  | 10, 9 => ⟨-2, 2, 0, -1, 0, 1⟩
  | 10, 12 => ⟨-2, 2, 0, 1, -2, 1⟩
  | 13, 0 => ⟨0, 0, 0, -1, 0, 0⟩
  | 13, 3 => ⟨0, 0, -1, 0, 0, 0⟩
  | 13, 6 => ⟨0, 0, -1, 0, 0, 0⟩
  | 13, 9 => ⟨-10, 10, 0, -1, -4, 5⟩
  | 16, 0 => ⟨-4, 4, 0, -1, 0, 0⟩
  | 16, 3 => ⟨0, 0, -1, 0, 0, 0⟩
  | 16, 6 => ⟨-14, 14, 0, -2, -5, 7⟩
  | 19, 0 => ⟨4, -4, 0, 1, 0, 0⟩
  | 19, 3 => ⟨0, 0, -1, 0, 0, 0⟩
  | 22, 0 => ⟨4, -4, 0, 1, 0, 0⟩
  | _, _ => ⟨-1, 0, 0, 0, 0, 0⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 12000000 in
private theorem finite_separation :
    ∀ a b : Fin 23, (a.val : ℤ)%3 = 1 → (b.val : ℤ)%3 = 0 → a.val+b.val ≤ 22 →
    (separator a.val b.val).total a.val b.val < 0 ∧
    ∀ i j : Fin 14, admissible a.val b.val i.val j.val →
      0 ≤ (separator a.val b.val).atPair i.val j.val := by decide

theorem signed_counts_impossible {L : Type} [Fintype L] (card : Fintype.card L = 157)
    (a b : ℤ) (i j : L → ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (small : a+b ≤ 22)
    (ra : a%3=1) (rb : b%3=0) (types : ∀ l, admissible a b (i l) (j l))
    (s₁ : ∑ l, i l = 13*a) (s₂ : ∑ l, j l = 13*b)
    (s₃ : ∑ l, i l*(i l-1) = a*(a-1)) (s₄ : ∑ l, i l*j l = a*b)
    (s₅ : ∑ l, j l*(j l-1) = b*(b-1)) : False := by
  let A : Fin 23 := ⟨a.toNat, by omega⟩
  let B : Fin 23 := ⟨b.toNat, by omega⟩
  have eqA : (A.val : ℤ) = a := Int.toNat_of_nonneg ha
  have eqB : (B.val : ℤ) = b := Int.toNat_of_nonneg hb
  obtain ⟨bad, point⟩ := finite_separation A B (by simpa [eqA] using ra)
    (by simpa [eqB] using rb) (by omega)
  rw [eqA, eqB] at bad point
  let c := separator a b
  have nn (l : L) : 0 ≤ c.atPair (i l) (j l) := by
    have h := types l
    obtain ⟨hi,hj,_,_,hcap,_⟩ := h
    let I : Fin 14 := ⟨(i l).toNat, by omega⟩
    let J : Fin 14 := ⟨(j l).toNat, by omega⟩
    have ei : (I.val : ℤ) = i l := Int.toNat_of_nonneg hi
    have ej : (J.val : ℤ) = j l := Int.toNat_of_nonneg hj
    simpa only [c, ei, ej] using point I J (by simpa only [ei, ej] using types l)
  have total : (∑ l, c.atPair (i l) (j l)) = c.total a b := by
    simp only [Quadratic.atPair, Quadratic.total, Finset.sum_add_distrib, ← Finset.mul_sum,
      s₁, s₂, s₃, s₄, s₅, Finset.sum_const, Finset.card_univ, card, nsmul_eq_mul]
    ring
  exact (not_lt_of_ge (total ▸ Finset.sum_nonneg (fun l _ => nn l))) bad

end SignedTwelve

/-! Pencil bounds, sparse support and signed residues for the order-twelve plane. -/
open Configuration Finset
open scoped Classical
namespace SignedTwelve

variable {P L : Type} [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]

noncomputable def block (l : L) (p : P) : ℤ := if p ∈ l then 1 else 0

theorem block_meets (h : ProjectivePlane.order P L = 12) (l m : L) :
    lineSum (block l) m = if l=m then 13 else 1 := by
  have v := common_lines ((ProjectivePlane.Dual.order P L).trans h) (l : Dual L) (m : Dual L)
  change (∑ p : P, if p ∈ l ∧ p ∈ m then (1 : ℤ) else 0) = (if l=m then 13 else 1) at v
  calc
    _ = ∑ p : P, if p ∈ l ∧ p ∈ m then (1 : ℤ) else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      by_cases hl : p ∈ l <;> by_cases hm : p ∈ m <;> simp [block, hl, hm]
    _ = _ := v

omit [Fintype L] [ProjectivePlane P L] in
theorem lsum_le_total (f : P → ℤ) (nn : ∀ p, 0 ≤ f p) (l : L) :
    lineSum f l ≤ ∑ p, f p := by
  apply Finset.sum_le_sum
  intro p _
  split_ifs
  · rfl
  · exact nn p

omit [Fintype L] [ProjectivePlane P L] in
theorem value_le_lsum (f : P → ℤ) (nn : ∀ p, 0 ≤ f p) {p : P} {l : L} (hp : p ∈ l) :
    f p ≤ lineSum f l := by
  have nn' (q : P) : 0 ≤ (if q ∈ l then f q else 0) := by split_ifs <;> simp [nn]
  simpa only [hp, if_true, lineSum] using
    (Finset.single_le_sum (s := Finset.univ) (fun q _ => nn' q) (Finset.mem_univ p))

theorem sparse_zero (h : ProjectivePlane.order P L = 12) (x f : P → ℤ)
    (nn : ∀ p, 0 ≤ f p) (hs : ∀ p, f p=0 → x p=0) (small : ∑ p, f p < 13)
    (res : ∀ l : L, lineSum x l % 3 = 0) (p : P) : x p % 3 = 0 := by
  let g (q : P) : ℤ := if q=p then 0 else f q
  have ng (q : P) : 0 ≤ g q := by by_cases e : q=p <;> simp [g,e,nn]
  have gp : g p=0 := by simp [g]
  have gf (q : P) : g q ≤ f q := by by_cases he : q=p <;> simp [g,he,nn]
  have sg : ∑ q, g q < 13 := lt_of_le_of_lt (Finset.sum_le_sum (fun q _ => gf q)) small
  have ex : ∃ l : L, p ∈ l ∧ lineSum g l = 0 := by
    by_contra! hn
    have b := Finset.sum_le_sum (s := (Finset.univ : Finset L)) (fun l _ => show
      (if p ∈ l then (1 : ℤ) else 0) ≤ (if p ∈ l then lineSum g l else 0) by
        by_cases hp : p ∈ l
        · have := hn l hp
          have := lsum_nonneg ng l
          simp only [hp, if_true]
          omega
        · simp [hp])
    rw [through_point h, pencil h, gp] at b
    omega
  obtain ⟨l,hl,hzero⟩ := ex
  have zero (q : P) (hq : q ∈ l) (ne : q ≠ p) : x q = 0 := by
    have b := value_le_lsum g ng hq
    rw [hzero] at b
    have ge : g q = 0 := le_antisymm b (ng q)
    exact hs q (by simpa [g,ne] using ge)
  have eqn : lineSum x l = x p := by
    unfold lineSum
    rw [Finset.sum_eq_single p]
    · simp [hl]
    · intro q _ ne
      by_cases hq : q ∈ l <;> simp [hq, fun t => zero q t ne]
    · simp
  simpa only [eqn] using res l

theorem composition_residues {T : Type} [Fintype T] (card : Fintype.card T=157)
    (s : T → ℤ) (m w : ℤ) (r : ∀ l, s l % 3 = 1)
    (hm : ∑ l, s l = 13*m) (hw : ∑ l, (s l)^2=m^2+12*w) :
    m % 3 = 1 ∧ w % 3 = 1 := by
  let k (l : T) := (s l-1)/3
  have ek (l : T) : s l = 1+3*k l := by have := r l; dsimp [k]; omega
  have h1 : 13*m = 157+3*∑ l, k l := by
    rw [← hm]
    calc
      _ = ∑ l, (1+3*k l) := Finset.sum_congr rfl (fun l _ => ek l)
      _ = _ := by simp [Finset.sum_add_distrib, ← Finset.mul_sum, card]
  have sq (l : T) : 9*(k l)^2 = (s l)^2 - 2*s l + 1 := by rw [ek l]; ring
  have h2 : 9*∑ l, (k l)^2 = m^2+12*w-26*m+157 := by
    rw [Finset.mul_sum]
    simp_rw [sq]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hw, hm]
    simp [card]
    ring
  have e : m=13+3*((m-13)/3) := by omega
  have factor : m^2+12*w-26*m+157 = 9*((m-13)/3)^2+12*(w-1) := by
    linear_combination (m + 3*((m-13)/3) - 13)*e
  rw [factor] at h2
  constructor <;> omega

end SignedTwelve

/-! The small-weight gap in the ternary coset with line sums one, in order twelve. -/
open Configuration Finset
open scoped Classical
namespace SignedTwelve

variable {P L : Type} [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]

private theorem pencil_pair (h : ProjectivePlane.order P L = 12) (f g : P → ℤ)
    {p : P} {l : L} (hp : p ∈ l) (u v k : ℤ)
    (low : ∀ m : L, p ∈ m → k ≤ u*lineSum f m + v*lineSum g m) :
    u*lineSum f l + v*lineSum g l + 12*k ≤
      u*(∑ q, f q) + v*(∑ q, g q) + 12*(u*f p+v*g p) := by
  let z q := u*f q + v*g q
  have line (m : L) : lineSum z m=u*lineSum f m+v*lineSum g m := by
    simp only [z, lsum_add, lsum_mul]
  have hb := pencil_bound h z hp k (by intro m hm; rw [line]; exact low m hm)
  rw [line] at hb
  simpa only [z, Finset.sum_add_distrib, ← Finset.mul_sum] using hb

/-- A signed vector of weight at most 22 with all line sums congruent to one is a line. -/
theorem signed_weight_gap (h : ProjectivePlane.order P L = 12) (x : P → ℤ)
    (sign : ∀ p, x p = -1 ∨ x p = 0 ∨ x p = 1)
    (syndrome : ∀ l : L, lineSum x l % 3 = 1) (small : ∑ p, (x p)^2 ≤ 22) :
    ∃ l : L, x = block l := by
  let f (p : P) : ℤ := if x p = 1 then 1 else 0
  let g (p : P) : ℤ := if x p = -1 then 1 else 0
  let a := ∑ p, f p
  let b := ∑ p, g p
  let i (l : L) := lineSum f l
  let j (l : L) := lineSum g l
  have state (p : P) : (f p=0 ∧ g p=1 ∧ x p= -1) ∨
      (f p=0 ∧ g p=0 ∧ x p=0) ∨ (f p=1 ∧ g p=0 ∧ x p=1) := by
    rcases sign p with e|e|e <;> simp [f,g,e]
  have fnn (p : P) : 0 ≤ f p := by rcases state p with s|s|s <;> omega
  have gnn (p : P) : 0 ≤ g p := by rcases state p with s|s|s <;> omega
  have cap (p : P) : f p+g p ≤ 1 := by rcases state p with s|s|s <;> omega
  have xf : x = fun p => f p-g p := by
    funext p; rcases state p with s|s|s <;> omega
  have xsq (p : P) : (x p)^2=f p+g p := by
    rcases state p with ⟨hf,hg,hx⟩|⟨hf,hg,hx⟩|⟨hf,hg,hx⟩ <;> norm_num [hf,hg,hx]
  have fsq (p : P) : (f p)^2=f p := by by_cases hp : x p=1 <;> simp [f,hp]
  have gsq (p : P) : (g p)^2=g p := by by_cases hp : x p= -1 <;> simp [g,hp]
  have fgc (p : P) : f p*g p=0 := by
    rcases state p with ⟨hf,hg,_⟩|⟨hf,hg,_⟩|⟨hf,hg,_⟩ <;> norm_num [hf,hg]
  have w : ∑ p, (x p)^2=a+b := by simp only [xsq, Finset.sum_add_distrib, a, b]
  have mass : ∑ p, x p=a-b := by conv_lhs => rw [xf]; rw [Finset.sum_sub_distrib]
  have slim : a+b ≤ 22 := w ▸ small
  have noni (l : L) : 0 ≤ i l := lsum_nonneg fnn l
  have nonj (l : L) : 0 ≤ j l := lsum_nonneg gnn l
  have smix (l : L) : (i l-j l)%3=1 := by
    have z := syndrome l
    conv at z => lhs; arg 1; rw [xf]
    simpa only [lsum_sub] using z
  have ijcap (l : L) : i l+j l≤13 := by
    have z := lsum_mono_at (fun p => f p+g p) (fun _ => 1) l (fun p _ => cap p)
    simpa only [lsum_add, lsum_one h] using z
  have card : Fintype.card L=157 := by simpa [h] using ProjectivePlane.card_lines P L
  have rr := composition_residues card (lineSum x : L → ℤ) (a-b) (a+b) syndrome
    (by rw [first_moment h, mass]) (by rw [second_moment h, mass, w])
  have negpoint {l : L} (hl : 0<j l) : ∃ p, p ∈ l ∧ g p=1 ∧ f p=0 := by
    obtain ⟨p,hp,gt⟩ := witness_pos hl
    refine ⟨p,hp,?_⟩
    rcases state p with s|s|s <;> omega
  by_cases full : ∃ l, i l+j l=13
  · obtain ⟨l,hl⟩ := full
    have clean : j l=0 := by
      by_contra! ne
      obtain ⟨p,hp,hg,hf⟩ := negpoint (lt_of_le_of_ne (nonj l) (Ne.symm ne))
      have lower (m : L) (hm : p ∈ m) : 2 ≤ 1*lineSum f m + 1*lineSum g m := by
        have q := value_le_lsum g gnn hm
        change g p ≤ j m at q
        have := smix m; have := noni m
        change 2 ≤ 1*i m+1*j m
        omega
      have q := pencil_pair h f g hp 1 1 2 lower
      change 1*i l+1*j l+12*2 ≤ 1*a+1*b+12*(1*f p+1*g p) at q
      omega
    have ones (p : P) (hp : p ∈ l) : x p=1 := by
      have q := value_le_lsum (fun t => 1-f t) (fun t => by have := cap t; have := gnn t; omega) hp
      rw [lsum_sub, lsum_one h] at q
      change 1-f p ≤ 13-i l at q
      rcases state p with s|s|s <;> omega
    let off (p : P) : ℤ := if p ∈ l then 0 else f p+g p
    have noff (p : P) : 0 ≤ off p := by
      by_cases hp : p ∈ l <;> simp [off,hp,add_nonneg (fnn p) (gnn p)]
    have offtotal : ∑ p, off p=a+b-13 := by
      have ep (p : P) : off p=(f p+g p)-(if p ∈ l then f p+g p else 0) := by
        by_cases hp : p ∈ l <;> simp [off,hp]
      simp_rw [ep]
      rw [Finset.sum_sub_distrib]
      change (∑ p, (f p+g p)) - lineSum (fun p => f p+g p) l = _
      rw [Finset.sum_add_distrib, lsum_add]
      change a+b-(i l+j l)=_
      omega
    let y (p : P) := x p - block l p
    have supp (p : P) (hz : off p=0) : y p=0 := by
      by_cases hp : p ∈ l
      · simp [y,block,hp,ones p hp]
      · simp [off,hp] at hz
        simp only [y,block,hp,if_false,sub_zero]
        rcases state p with s|s|s <;> omega
    have zero (m : L) : lineSum y m % 3=0 := by
      change lineSum (fun p => x p-block l p) m % 3 = 0
      rw [lsum_sub, block_meets h]
      have := syndrome m
      split_ifs <;> omega
    refine ⟨l,funext fun p => ?_⟩
    by_cases hp : p ∈ l
    · simp [block,hp,ones p hp]
    · have sy := sparse_zero h y off noff supp (by rw [offtotal]; omega) zero p
      simp [y,block,hp] at sy ⊢
      rcases sign p with e|e|e <;> omega
  · have localType (l : L) : admissible a b (i l) (j l) := by
      have notall : i l+j l<13 := by have := ijcap l; by_contra! eqn; exact full ⟨l, by omega⟩
      have find : 0 < lineSum (fun p => 1-(f p+g p)) l := by
        rw [lsum_sub, lsum_one h, lsum_add]
        change 0<13-(i l+j l)
        omega
      obtain ⟨p,hp,free⟩ := witness_pos find
      have hf : f p=0 := by rcases state p with s|s|s <;> omega
      have hg : g p=0 := by rcases state p with s|s|s <;> omega
      refine ⟨noni l, nonj l, lsum_le_total f fnn l, lsum_le_total g gnn l, notall, smix l, ?_, ?_⟩
      · have low (m : L) (_ : p ∈ m) : 2 ≤ 2*lineSum f m + 1*lineSum g m := by
          change 2 ≤ 2*i m + 1*j m
          have := smix m; have := noni m; have := nonj m; omega
        have z := pencil_pair h f g hp 2 1 2 low
        change 2*i l+1*j l+12*2 ≤ 2*a+1*b+12*(2*f p+1*g p) at z
        omega
      · intro jl
        obtain ⟨q,hq,hgq,hfq⟩ := negpoint jl
        have low (m : L) (hm : q ∈ m) : 4 ≤ 1*lineSum f m + 2*lineSum g m := by
          have z := value_le_lsum g gnn hm
          change g q ≤ j m at z
          change 4 ≤ 1*i m + 2*j m
          have := smix m; have := noni m; omega
        have z := pencil_pair h f g hq 1 2 4 low
        change 1*i l+2*j l+12*4 ≤ 1*a+2*b+12*(1*f q+2*g q) at z
        omega
    have sums (u : P → ℤ) (sq : ∀ p, (u p)^2=u p) :
        (∑ l : L, lineSum u l*(lineSum u l-1))=(∑ p, u p)*((∑ p, u p)-1) := by
      have e (l : L) : lineSum u l*(lineSum u l-1)=(lineSum u l)^2-lineSum u l := by ring
      simp_rw [e]
      rw [Finset.sum_sub_distrib, second_moment h, first_moment h]
      simp_rw [sq]
      ring
    exact False.elim (signed_counts_impossible card a b i j
      (Finset.sum_nonneg (fun p _ => fnn p)) (Finset.sum_nonneg (fun p _ => gnn p)) slim
      (by omega) (by omega) localType (first_moment h f) (first_moment h g)
      (sums f fsq) (by simpa [i,j,a,b,fgc] using mixed_moment h f g) (sums g gsq))

end SignedTwelve

#print axioms SignedTwelve.signed_weight_gap
