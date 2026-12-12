import OMAStatements.S_oeis_a337136

/-!
# Residues attained by the A337136 greedy sequence

Every tail contains multiples of three and multiples of four. No nonzero residue class
contains an entire tail. The question whether every positive integer occurs is open.

Credit: PythonProgrammer77. The occurrence lemma below is from pat198707's reduction R2
(public PR 191792). The argument that compares counts of visited classes was inspired by
wzwzwz9394's A076043 proof (public PR 260398). The EKG permutation of Lagarias, Rains,
and Sloane has a different eligibility condition.
-/

namespace OMA.R_oeis_a337136_R2
open OMA.S_oeis_a337136

/-- Infinitely many pair sums `a(n-2) + a(n-1)` are even. -/
def H1 : Prop := ∀ a : ℕ → ℕ, IsA337136 a → ∀ N : ℕ, ∃ n, N ≤ n ∧ 3 ≤ n ∧
  2 ∣ a (n - 2) + a (n - 1)

/-- Every odd prime divides infinitely many pair sums `a(n-2) + a(n-1)`. -/
def H2 : Prop := ∀ a : ℕ → ℕ, IsA337136 a → ∀ p : ℕ, p.Prime → 2 < p → ∀ N : ℕ, ∃ n, N ≤ n ∧
  3 ≤ n ∧ p ∣ a (n - 2) + a (n - 1)

lemma multiple_occurs {a : ℕ → ℕ} (ha : IsA337136 a) {p : ℕ} (hp : p.Prime)
    (hinf : ∀ N : ℕ, ∃ n, N ≤ n ∧ 3 ≤ n ∧ p ∣ a (n - 2) + a (n - 1))
    {m : ℕ} (hm : 1 ≤ m) (hd : p ∣ m) : ∃ n, 1 ≤ n ∧ a n = m := by
  by_contra hne
  push Not at hne
  set T : Set ℕ := {n | 3 ≤ n ∧ p ∣ a (n - 2) + a (n - 1)} with hT
  have hlt : ∀ n ∈ T, a n < m := by
    intro n hn
    obtain ⟨h3, hpd⟩ := hn
    have step := ha.2.2 n h3
    have mem : m ∈ {m : ℕ | 1 ≤ m ∧ (∀ i ∈ Finset.Ico 1 n, a i ≠ m) ∧
        Nat.gcd m (a (n - 2) + a (n - 1)) ≠ 1} := by
      refine ⟨hm, fun i hi => hne i (Finset.mem_Ico.mp hi).1, ?_⟩
      intro eq
      have h := Nat.dvd_gcd hd hpd
      rw [eq] at h
      exact hp.ne_one (Nat.eq_one_of_dvd_one h)
    have hle := step.2 mem
    have hne' := hne n (by omega)
    omega
  have hinj : Set.InjOn a T := by
    intro i hi j hj hij
    by_contra hneq
    rcases lt_or_gt_of_ne hneq with h | h
    · exact (ha.2.2 j hj.1).1.2.1 i (Finset.mem_Ico.mpr ⟨by have := hi.1; omega, h⟩) hij
    · exact (ha.2.2 i hi.1).1.2.1 j (Finset.mem_Ico.mpr ⟨by have := hj.1; omega, h⟩) hij.symm
  have himg : (a '' T).Finite :=
    (Set.finite_Iio m).subset (by
      rintro _ ⟨n, hn, rfl⟩
      exact hlt n hn)
  have hfin : T.Finite := Set.Finite.of_finite_image himg hinj
  obtain ⟨B, hB⟩ := hfin.bddAbove
  obtain ⟨n, hn, h3, hpd⟩ := hinf (B + 1)
  have := hB ⟨h3, hpd⟩
  omega

end OMA.R_oeis_a337136_R2

namespace GreedyTransfer
open OMA.S_oeis_a337136

/-- When a coprime factor contributes no eligibility, greedy selection certifies
a whole initial interval of multiples of the remaining cofactor. -/
theorem earlier_core_multiples {a : ℕ → ℕ} (ha : IsA337136 a) {n d r t : ℕ}
    (hn : 3 ≤ n) (hv : a n = d*r) (hcop : r.Coprime (a (n-2)+a (n-1)))
    (ht : 0 < t) (hlt : t < r) :
    ∃ i ∈ Finset.Ico 1 n, a i = d*t := by
  obtain ⟨_,_,hgreedy⟩ := ha
  have least := hgreedy n hn
  obtain ⟨hpos,_,hel⟩ := least.1
  rw [hv] at hpos hel
  have hd : 0 < d := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hpos
  have hde : ¬ d.Coprime (a (n-2)+a (n-1)) := by
    intro h
    exact hel ((Nat.coprime_mul_iff_left).mpr ⟨h,hcop⟩)
  by_contra! hmiss
  have he : Nat.gcd (d*t) (a (n-2)+a (n-1)) ≠ 1 := by
    intro co
    exact hde ((Nat.coprime_mul_iff_left).mp co).1
  have hw : a n ≤ d*t := least.2 ⟨Nat.mul_pos hd ht,hmiss,he⟩
  rw [hv] at hw
  exact (not_lt_of_ge hw) (Nat.mul_lt_mul_of_pos_left hlt hd)

/-- A still-unseen multiple gives a bound on the p-part of every p-free control step. -/
theorem blocked_factor {a : ℕ → ℕ} (ha : IsA337136 a) {n d r t : ℕ}
    (hn : 3 ≤ n) (hv : a n = d*r) (ht : 0 < t)
    (hmiss : ∀ i ∈ Finset.Ico 1 n, a i ≠ d*t) (hlt : t < r) :
    ¬r.Coprime (a (n-2)+a (n-1)) := by
  intro co
  obtain ⟨i,hi,h⟩ := earlier_core_multiples ha hn hv co ht hlt
  exact hmiss i hi h

end GreedyTransfer

namespace GreedyTransfer
open OMA.S_oeis_a337136

def record (a : ℕ → ℕ) (n : ℕ) : Prop := ∀ i, 1 ≤ i → i ≤ n → a i ≤ a n

theorem term_pos {a : ℕ → ℕ} (ha : IsA337136 a) {n : ℕ} (hn : 1 ≤ n) : 0 < a n := by
  rcases ha with ⟨h1,h2,h⟩
  rcases Nat.eq_or_lt_of_le hn with e|l
  · rw [← e,h1]; decide
  by_cases e : n=2
  · rw [e,h2]; decide
  · exact (h n (by omega)).1.1

theorem unseen_prime_at_record {a : ℕ → ℕ} (ha : IsA337136 a) {n : ℕ} (hn : 2 ≤ n)
    (recn : record a n) (hp : (a (n-1) + a n).Prime) :
    a (n+1) = a (n-1) + a n ∧ record a (n+1) := by
  let s := a (n-1) + a n
  have hx := term_pos ha (n:=n-1) (by omega)
  have hs : a n < s := by dsimp [s]; omega
  have hpos := hp.pos
  have hnew : ∀ i ∈ Finset.Ico 1 (n+1), a i ≠ s := by
    intro i hi
    have hi' := Finset.mem_Ico.mp hi
    have := recn i hi'.1 (by omega)
    omega
  have least := ha.2.2 (n+1) (by omega)
  rw [show n+1-2 = n-1 by omega, show n+1-1 = n by omega] at least
  have upper : a (n+1) ≤ s := least.2 ⟨hpos,hnew,by simpa [s] using hp.ne_one⟩
  have sf : s ∣ a (n+1) := by
    by_contra hn'
    exact least.1.2.2 (Nat.Coprime.symm (hp.coprime_iff_not_dvd.mpr hn'))
  have low := Nat.le_of_dvd (term_pos ha (n:=n+1) (by omega)) sf
  have eq := Nat.le_antisymm upper low
  refine ⟨eq, ?_⟩
  intro i hi hin
  by_cases e : i=n+1
  · rw [e]
  have := recn i hi (by omega)
  omega

/-- Within the next three updates after a running maximum there is a composite pair sum. -/
theorem composite_after_record {a : ℕ → ℕ} (ha : IsA337136 a) {n : ℕ} (hn : 3 ≤ n)
    (recn : record a n) :
    ¬ (a (n-1)+a n).Prime ∨ ¬ (a n+a (n+1)).Prime ∨ ¬ (a (n+1)+a (n+2)).Prime := by
  by_contra! hp
  obtain ⟨h1,r1⟩ := unseen_prime_at_record ha (by omega : 2≤n) recn hp.1
  have p2 : (a ((n+1)-1)+a (n+1)).Prime := by simpa using hp.2.1
  obtain ⟨h2,_⟩ := unseen_prime_at_record ha (by omega : 2≤n+1) r1 p2
  simp only [Nat.add_sub_cancel] at h2
  have base : 2 ≤ a n := by simpa [ha.2.1] using recn 2 (by omega) (by omega)
  have x := term_pos ha (n:=n-1) (by omega)
  change a (n+2) = a n + a (n+1) at h2
  have p1' : (a (n+1)).Prime := h1 ▸ hp.1
  have p2' : (a (n+2)).Prime := h2 ▸ hp.2.1
  have xpos : 2 < a (n+1) := by omega
  have ypos : 2 < a (n+2) := by omega
  have hh1 : Odd (a (n+1)) := p1'.odd_of_ne_two (by omega)
  have hh2 := p2'.odd_of_ne_two (by omega)
  have hh3 := hp.2.2.odd_of_ne_two (by omega)
  rcases hh1 with ⟨u,hu⟩
  rcases hh2 with ⟨v,hv⟩
  rcases hh3 with ⟨w,hw⟩
  omega

end GreedyTransfer

namespace GreedyTransfer
open OMA.S_oeis_a337136

def occursInSums (a : ℕ → ℕ) (p : ℕ) := ∀ B : ℕ, ∃ j ≥ B, p ∣ a j + a (j+1)

def cap (a : ℕ → ℕ) (N : ℕ) := ∑ i ∈ Finset.range (N+1), a i

lemma prefix_le_cap (a : ℕ → ℕ) {i N : ℕ} (hi : i ≤ N) : a i ≤ cap a N :=
  Finset.single_le_sum_of_canonicallyOrdered (f := a) (Finset.mem_range.mpr (by omega))

/-- The underlying finite-image argument is from pat198707's R2 multiple occurrence proof. -/
theorem escapes {a : ℕ → ℕ} (ha : IsA337136 a) (M : ℕ) :
    ∃ K, ∀ i ≥ K, M < a i := by
  let T : Set ℕ := {n | 3 ≤ n ∧ a n ≤ M}
  have hinj : Set.InjOn a T := by
    intro i hi j hj e
    by_contra neq
    rcases lt_or_gt_of_ne neq with h|h
    · exact (ha.2.2 j hj.1).1.2.1 i (Finset.mem_Ico.mpr ⟨by have := hi.1; omega,h⟩) e
    · exact (ha.2.2 i hi.1).1.2.1 j (Finset.mem_Ico.mpr ⟨by have := hj.1; omega,h⟩) e.symm
  have hImg : (a '' T).Finite := (Set.finite_Iic M).subset (by rintro _ ⟨n,hn,rfl⟩; exact hn.2)
  obtain ⟨B,hB⟩ := (Set.Finite.of_finite_image hImg hinj).bddAbove
  refine ⟨B+3, ?_⟩
  intro i hi
  by_contra! hlo
  have := hB (show i ∈ T from ⟨by omega,hlo⟩)
  omega

theorem multiples_late {a : ℕ → ℕ} (ha : IsA337136 a) {p : ℕ} (hp : p.Prime)
    (hs : occursInSums a p) {m : ℕ} (hm : 0 < m) (N : ℕ) :
    ∃ i ≥ N, m ∣ a i := by
  have hpair (B : ℕ) : ∃ n, B ≤ n ∧ 3 ≤ n ∧ p ∣ a (n-2) + a (n-1) := by
    obtain ⟨j,hj,jp⟩ := hs (B+1)
    exact ⟨j+2,by omega,by omega, by simpa using jp⟩
  let x := p * m * (cap a N + 1)
  have pm : 0 < p*m := Nat.mul_pos hp.pos hm
  have xbig : cap a N < x := by dsimp [x]; nlinarith [Nat.one_le_iff_ne_zero.mpr (ne_of_gt pm)]
  have xp : p ∣ x := ⟨m*(cap a N+1), by simp [x,Nat.mul_assoc]⟩
  obtain ⟨i,_,eq⟩ := OMA.R_oeis_a337136_R2.multiple_occurs ha hp hpair (by omega : 1≤x) xp
  refine ⟨i,?_,?_⟩
  · by_contra! hi; have := prefix_le_cap a hi.le; omega
  · rw [eq]; exact ⟨p*(cap a N+1),by dsimp [x]; ring⟩

/-- No nonzero residue class can contain the eventual tail of A337136. -/
theorem no_constant_nonzero {a : ℕ → ℕ} (ha : IsA337136 a) {m r : ℕ}
    (hr : 0 < r) (hrm : r < m) :
    ¬ ∃ N, ∀ i ≥ N, a i % m = r := by
  rintro ⟨N,fixed⟩
  by_cases he : occursInSums a 2
  · obtain ⟨i,hi,hd⟩ := multiples_late ha Nat.prime_two he (by omega : 0 < m) N
    have := Nat.mod_eq_zero_of_dvd hd
    have := fixed i hi
    omega
  unfold occursInSums at he
  push Not at he
  obtain ⟨B,noEven⟩ := he
  obtain ⟨K,hK⟩ := escapes ha (2*cap a N)
  let j := max (max (B+3) K) N
  have hj : B+3 ≤ j := le_trans (le_max_left _ _) (le_max_left _ _)
  have hjK : K ≤ j := le_trans (le_max_right _ _) (le_max_left _ _)
  have hjN : N ≤ j := le_max_right _ _
  have hs := noEven j (by omega)
  have hit : ∃ i ≥ j, 2 ∣ a i := by
    by_cases ev : 2 ∣ a j
    · exact ⟨j, le_rfl, ev⟩
    · exact ⟨j+1,by omega,by omega⟩
  obtain ⟨i,hi,d,hd⟩ := hit
  have ns := noEven (i-2) (by omega)
  rw [show i-2+1 = i-1 by omega] at ns
  obtain ⟨l,_,ld⟩ := earlier_core_multiples ha (n:=i) (d:=d) (r:=2) (t:=1)
    (by omega) (by omega) (Nat.prime_two.coprime_iff_not_dvd.mpr ns) (by decide) (by decide)
  simp only [Nat.mul_one] at ld
  have large := hK i (by omega)
  have late : N ≤ l := by by_contra! small; have := prefix_le_cap a small.le; omega
  have c := fixed i (by omega)
  have c' := fixed l late
  rw [ld] at c'
  have congru : d+d ≡ d+0 [MOD m] := by
    change (d+d)%m = (d+0)%m
    rw [Nat.add_zero,show d+d = a i by omega,c,c']
  have dvd := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' d congru)
  have := Nat.mod_eq_zero_of_dvd dvd
  omega

/-- The two nonzero residues modulo three cannot switch without producing a divisible pair sum. -/
theorem multiples_three_unbounded {a : ℕ → ℕ} (ha : IsA337136 a) (N : ℕ) :
    ∃ i ≥ N, 3 ∣ a i := by
  by_contra! missing
  by_cases h : occursInSums a 3
  · obtain ⟨i,hi,hd⟩ := multiples_late ha (by decide : Nat.Prime 3) h (by decide : 0 < 3) N
    exact missing i hi hd
  unfold occursInSums at h; push Not at h
  obtain ⟨B,noSum⟩ := h
  let T := max N B
  have constant (k : ℕ) : a (T+k) % 3 = a T % 3 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := missing (T+k) (by have := le_max_left N B; dsimp [T]; omega)
      have h2 := missing (T+k+1) (by have := le_max_left N B; dsimp [T]; omega)
      have hs := noSum (T+k) (by have := le_max_right N B; dsimp [T]; omega)
      change a (T+k+1) % 3 = a T % 3
      omega
  have hn := missing T (le_max_left _ _)
  apply no_constant_nonzero ha (m:=3) (r:=a T % 3) (by omega) (by omega)
  refine ⟨T,fun i hi => ?_⟩
  simpa [Nat.add_sub_of_le hi] using constant (i-T)

end GreedyTransfer

namespace GreedyTransfer
open OMA.S_oeis_a337136

lemma no_large_four {a : ℕ → ℕ} {N : ℕ} (omit4 : ∀ i ≥ N, ¬4 ∣ a i)
    {w : ℕ} (hw : cap a N < w) (dw : 4 ∣ w) : ∀ i, a i ≠ w := by
  intro i h
  by_cases hi : N ≤ i
  · exact omit4 i hi (h ▸ dw)
  · have := prefix_le_cap a (i:=i) (N:=N) (by omega); omega

lemma eligible_bound {a : ℕ → ℕ} (ha : IsA337136 a) {i q y : ℕ} (hi : 3 ≤ i)
    (hq : q.Prime) (hs : q ∣ a (i-2)+a (i-1)) (hy : 0 < y) (hd : q ∣ y)
    (un : ∀ j, a j ≠ y) : a i ≤ y := by
  apply (ha.2.2 i hi).2
  refine ⟨hy, fun j _ => un j, ?_⟩
  intro e
  have h := Nat.dvd_gcd hd hs
  rw [e] at h
  exact hq.ne_one (Nat.eq_one_of_dvd_one h)

theorem tail_even_prime_half {a : ℕ → ℕ} (ha : IsA337136 a) {N : ℕ}
    (omit4 : ∀ i ≥ N, ¬4 ∣ a i) :
    ∃ K, ∀ i ≥ K, 2 ∣ a i → ∃ q, q.Prime ∧ 3 < q ∧ a i = 2*q ∧ ∃ j < i, a j = q := by
  let C := cap a N + 5
  let M := 4*C*(C+1)
  obtain ⟨B,big⟩ := escapes ha M
  refine ⟨max B 3, ?_⟩
  intro i hi even
  have hB : B ≤ i := (le_max_left _ _).trans hi
  have h3 : 3 ≤ i := (le_max_right _ _).trans hi
  have huge := big i hB
  have pos := term_pos ha (n:=i) (by omega)
  obtain ⟨q,hp,hg⟩ := Nat.exists_prime_and_dvd ((ha.2.2 i h3).1.2.2)
  have hq : q ∣ a i := hg.trans (Nat.gcd_dvd_left _ _)
  have hs : q ∣ a (i-2)+a (i-1) := hg.trans (Nat.gcd_dvd_right _ _)
  have qp := hp.pos
  have cc : 0 < C+1 := by omega
  have large_q : C < q := by
    by_contra! bound
    let y := 4*q*(C+1)
    have y4 : 4 ∣ y := ⟨q*(C+1),by dsimp [y]; ring⟩
    have yq : q ∣ y := ⟨4*(C+1),by dsimp [y]; ring⟩
    have low : cap a N < y := by
      have h : C+1 ≤ y := by dsimp [y]; nlinarith [Nat.zero_le ((4*q-1)*(C+1))]
      dsimp [C] at h; omega
    have b := eligible_bound ha h3 hp hs (by omega : 0 < y) yq (no_large_four omit4 low y4)
    have eqbound : y ≤ M := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 bound)
    omega
  have q4 : 3 < q := by dsimp [C] at large_q; omega
  have small : a i < 4*q := by
    have u := no_large_four omit4 (w:=4*q) (by dsimp [C] at large_q; omega) (dvd_mul_right 4 q)
    have b := eligible_bound ha h3 hp hs (by omega : 0 < 4*q) (dvd_mul_left q 4) u
    exact lt_of_le_of_ne b (u i)
  obtain ⟨t,ht⟩ := hq
  have t4 : t < 4 := by by_contra! ht4; have := Nat.mul_le_mul_left q ht4; nlinarith
  have odd := hp.odd_of_ne_two (by omega)
  have tv : t=2 := by
    interval_cases t <;> simp_all [Nat.mul_succ] <;> rcases odd with ⟨u,hu⟩ <;> omega
  have value : a i = 2*q := by rw [ht,tv,Nat.mul_comm]
  refine ⟨q,hp,q4,value,?_⟩
  by_contra! skip
  have upper : a i ≤ q := by
    apply (ha.2.2 i h3).2
    exact ⟨qp,fun j hj => skip j (Finset.mem_Ico.mp hj).2, hp.coprime_iff_not_dvd.not.mpr (by simpa using hs)⟩
  omega

end GreedyTransfer

namespace GreedyTransfer
open OMA.S_oeis_a337136 Finset

theorem many_in_prefix (P : ℕ → Prop) [DecidablePred P]
    (hinf : ∀ N, ∃ i ≥ N, P i) (k : ℕ) :
    ∃ T, k ≤ ((range T).filter P).card := by
  induction k with
  | zero => exact ⟨0,Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨T,b⟩ := ih
    obtain ⟨i,hi,hp⟩ := hinf T
    have sub : insert i ((range T).filter P) ⊆ (range (i+1)).filter P := by
      intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩
      · obtain ⟨ht,hj'⟩ := mem_filter.mp hj
        exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp ht; omega),hj'⟩
    have no : i ∉ (range T).filter P := fun h => (Nat.not_lt_of_ge hi) (mem_range.mp (mem_filter.mp h).1)
    have hh := card_le_card sub
    rw [card_insert_of_notMem no] at hh
    exact ⟨i+1,by omega⟩

theorem half_even_count (a : ℕ → ℕ) (K : ℕ) (alt : ∀ j ≥ K, ¬2 ∣ a j + a (j+1)) (h : ℕ) :
    ((Ico K (K+2*h)).filter (fun i => 2 ∣ a i)).card = h := by
  induction h with
  | zero => simp
  | succ h ih =>
    let b := K+2*h
    have hb : K ≤ b := by dsimp [b]; omega
    have ht : K+2*(h+1)=b+1+1 := by dsimp [b]; omega
    have pair := alt b hb
    have end1 : b ∉ Ico K b := by simp
    have end2 : b+1 ∉ Ico K b := by simp
    rw [ht,Nat.Ico_succ_right_eq_insert_Ico (by omega),Nat.Ico_succ_right_eq_insert_Ico hb]
    change ((Ico K b).filter (fun i => 2 ∣ a i)).card = h at ih
    by_cases ev : 2 ∣ a b
    · have od : ¬2 ∣ a (b+1) := by omega
      simp [filter_insert,ev,od,end1,ih]
    · have ev' : 2 ∣ a (b+1) := by omega
      simp [filter_insert,ev,ev',end2,ih]

theorem multiples_four_unbounded {a : ℕ → ℕ} (ha : IsA337136 a) (N : ℕ) :
    ∃ i ≥ N, 4 ∣ a i := by
  classical
  by_contra! no4
  have noE : ¬occursInSums a 2 := by
    intro e
    obtain ⟨i,hi,hd⟩ := multiples_late ha Nat.prime_two e (by decide : 0 < 4) N
    exact no4 i hi hd
  unfold occursInSums at noE; push Not at noE
  obtain ⟨B,hs⟩ := noE
  obtain ⟨C,hc⟩ := tail_even_prime_half ha no4
  let K := max 3 (max B C)
  have k3 : 3 ≤ K := le_max_left _ _
  have kB : B ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have kC : C ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  let P := fun j => ¬2 ∣ a j ∧ ¬(a j).Prime
  have hits : ∀ L, ∃ i ≥ L, P i := by
    intro L
    obtain ⟨U,hU⟩ := escapes ha 3
    obtain ⟨i,hi,hd⟩ := multiples_three_unbounded ha (max (max L K) U)
    have x1 : max L K ≤ i := (le_max_left _ _).trans hi
    have iK : K ≤ i := (le_max_right _ _).trans x1
    have gt : 3 < a i := hU i ((le_max_right _ _).trans hi)
    refine ⟨i,(le_max_left _ _).trans x1,?_,?_⟩
    · intro ev
      obtain ⟨q,qp,q3,e,_⟩ := hc i (kC.trans iK) ev
      rw [e] at hd
      have d : 3 ∣ q := ((show Nat.Prime 3 by decide).dvd_mul.mp hd).resolve_left (by decide)
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) qp).mp d
      omega
    · intro pr
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) pr).mp hd
      omega
  obtain ⟨h,hh⟩ := many_in_prefix P hits (K+1)
  let T := K+2*h
  let E := (Ico K T).filter (fun i => 2 ∣ a i)
  let O := (range T).filter (fun i => ¬2 ∣ a i)
  let V := O.filter (fun i => (a i).Prime)
  let X := O.filter (fun i => ¬(a i).Prime)
  have ecard : E.card = h := half_even_count a K (fun j hj => hs j (kB.trans hj)) h
  have eAll : E ⊆ (range T).filter (fun i => 2 ∣ a i) := by
    intro i hi
    obtain ⟨ii,ie⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr (mem_Ico.mp ii).2,ie⟩
  have oCard : O.card ≤ K+h := by
    have sum := (range T).card_filter_add_card_filter_not (fun i => 2 ∣ a i)
    have b := card_le_card eAll
    rw [card_range] at sum
    change _ + O.card = T at sum
    have total : ((range T).filter (fun i => 2 ∣ a i)).card + O.card = K+2*h := sum
    rw [ecard] at b
    omega
  have extra : K+1 ≤ X.card := by
    apply hh.trans (card_le_card ?_)
    intro i hi
    obtain ⟨ii,ip⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp ii; dsimp [T]; omega),ip.1⟩,ip.2⟩
  have each (i : ℕ) (hi : i ∈ E) : ∃ j ∈ V, a i = 2*a j := by
    obtain ⟨ir,ev⟩ := mem_filter.mp hi
    obtain ⟨lo,up⟩ := mem_Ico.mp ir
    obtain ⟨q,qp,q3,e,j,ji,jq⟩ := hc i (kC.trans lo) ev
    have odd := qp.odd_of_ne_two (by omega)
    obtain ⟨z,hz⟩ := odd
    exact ⟨j,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩,jq ▸ qp⟩,by omega⟩
  let f (i : ℕ) := if h : i ∈ E then (each i h).choose else 0
  have spec (i : ℕ) (hi : i ∈ E) : f i ∈ V ∧ a i = 2*a (f i) := by
    simp only [f,dif_pos hi]; exact (each i hi).choose_spec
  have bnd : E.card ≤ V.card := by
    apply card_le_card_of_injOn f (fun i hi => (spec i hi).1)
    intro i hi j hj same
    have av : a i = a j := by rw [(spec i hi).2,(spec j hj).2,same]
    have ik := (mem_Ico.mp (mem_filter.mp hi).1).1
    have jk := (mem_Ico.mp (mem_filter.mp hj).1).1
    by_contra neq
    rcases lt_or_gt_of_ne neq with lt|gt
    · exact (ha.2.2 j (by omega)).1.2.1 i (mem_Ico.mpr ⟨by omega,lt⟩) av
    · exact (ha.2.2 i (by omega)).1.2.1 j (mem_Ico.mpr ⟨by omega,gt⟩) av.symm
  have split : V.card + X.card = O.card := O.card_filter_add_card_filter_not _
  omega

end GreedyTransfer

#print axioms GreedyTransfer.no_constant_nonzero
#print axioms GreedyTransfer.multiples_three_unbounded
#print axioms GreedyTransfer.multiples_four_unbounded
#print axioms GreedyTransfer.composite_after_record
