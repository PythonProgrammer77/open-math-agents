import OMAStatements.S_oeis_a271648

/-!
# Reversing a two-letter layer at codimension three

An interior two-letter reversal changes the number of containing permutations by at most one.
The exceptional diagram gives the exact difference from a long increasing subsequence in A271648.
-/

namespace LayerSwitch

abbrev Dot (m : ℕ) := Fin m × Fin m

def Below {m : ℕ} (a b : Dot m) : Prop := a.1 < b.1 ∧ a.2 < b.2

theorem Below.trans {m : ℕ} {a b c : Dot m} (h : Below a b) (k : Below b c) : Below a c :=
  ⟨h.1.trans k.1, h.2.trans k.2⟩

/-- A pattern occurrence in a strict quadrant. The same definition serves both quadrants. -/
def Under {X : Type*} (r : X → X → Prop) (P : Finset X → Prop) (s : Finset X) (c : X) : Prop :=
  ∃ w : Finset X, w ⊆ s ∧ P w ∧ ∀ a ∈ w, r a c

theorem Under.mono {X : Type*} {r : X → X → Prop} {P : Finset X → Prop}
    {s t : Finset X} {c : X} (h : Under r P s c) (hst : s ⊆ t) : Under r P t c := by
  obtain ⟨w, hw, hp, hc⟩ := h
  exact ⟨w, hw.trans hst, hp, hc⟩

theorem Under.move {X : Type*} {r : X → X → Prop} {P : Finset X → Prop}
    {s : Finset X} {b c : X} (h : Under r P s b)
    (step : ∀ ⦃a⦄, r a b → r a c) : Under r P s c := by
  obtain ⟨w, hw, hp, hb⟩ := h
  exact ⟨w, hw, hp, fun a ha => step (hb a ha)⟩

/-- Choose a witness whose own entries have no witness strictly before them. -/
theorem frontier_witness {X : Type*} (r : X → X → Prop) (P : Finset X → Prop)
    (s : Finset X) (rk : X → ℕ) (inc : ∀ ⦃a b⦄, r a b → rk a < rk b)
    (tr : ∀ ⦃a b c⦄, r a b → r b c → r a c) (z : X) (h : Under r P s z) :
    ∃ w : Finset X, w ⊆ s ∧ P w ∧ ∀ a ∈ w, r a z ∧ ¬ Under r P s a := by
  classical
  obtain ⟨u, hu, hp, hz⟩ := h
  by_cases recurring : ∃ x ∈ u, Under r P s x
  · obtain ⟨x, hx, hocc⟩ := recurring
    have smaller : rk x < rk z := inc (hz x hx)
    obtain ⟨w, hw, hpat, hfront⟩ := frontier_witness r P s rk inc tr x hocc
    exact ⟨w, hw, hpat, fun a ha => ⟨tr (hfront a ha).1 (hz x hx), (hfront a ha).2⟩⟩
  · exact ⟨u, hu, hp, fun a ha => ⟨hz a ha, fun occ => recurring ⟨a, ha, occ⟩⟩⟩
termination_by rk z

abbrev South {m : ℕ} := @Under (Dot m) Below
abbrev North {m : ℕ} := @Under (Dot m) (fun a b => Below b a)

def Eligible {m : ℕ} (P Q : Finset (Dot m) → Prop) (s : Finset (Dot m)) (z : Dot m) : Prop :=
  South P s z ∧ North Q s z

noncomputable def exterior {m : ℕ} (P Q : Finset (Dot m) → Prop) (s : Finset (Dot m)) :
    Finset (Dot m) := by
  classical
  exact s.filter fun z => ¬ Eligible P Q s z

@[simp] theorem mem_exterior {m : ℕ} {P Q : Finset (Dot m) → Prop} {s : Finset (Dot m)}
    {z : Dot m} : z ∈ exterior P Q s ↔ z ∈ s ∧ ¬ Eligible P Q s z := by
  classical
  simp [exterior]

theorem south_frontier {m : ℕ} {P : Finset (Dot m) → Prop} {s : Finset (Dot m)}
    {c : Dot m} (h : South P s c) :
    ∃ w : Finset (Dot m), w ⊆ s ∧ P w ∧ ∀ a ∈ w, Below a c ∧ ¬ South P s a :=
  frontier_witness Below P s (fun a => a.1.val) (fun {_ _} h => h.1) (fun {_ _ _} h k => h.trans k) c h

theorem north_frontier {m : ℕ} {Q : Finset (Dot m) → Prop} {s : Finset (Dot m)}
    {c : Dot m} (h : North Q s c) :
    ∃ w : Finset (Dot m), w ⊆ s ∧ Q w ∧ ∀ a ∈ w, Below c a ∧ ¬ North Q s a := by
  apply frontier_witness (fun a b => Below b a) Q s (fun a => m-a.1.val) _ _ c h
  · intro a b hab
    have lt : b.1.val < a.1.val := hab.1
    have := a.1.isLt
    omega
  · exact fun {_ _ _} ha hb => hb.trans ha

theorem south_exterior {m : ℕ} (P Q : Finset (Dot m) → Prop) (s : Finset (Dot m)) (c : Dot m) :
    South P (exterior P Q s) c ↔ South P s c := by
  constructor
  · exact fun h => h.mono fun _ ha => (mem_exterior.mp ha).1
  · intro h
    obtain ⟨w, hw, hp, hf⟩ := south_frontier h
    exact ⟨w, fun a ha => mem_exterior.mpr ⟨hw ha, fun he => (hf a ha).2 he.1⟩,
      hp, fun a ha => (hf a ha).1⟩

theorem north_exterior {m : ℕ} (P Q : Finset (Dot m) → Prop) (s : Finset (Dot m)) (c : Dot m) :
    North Q (exterior P Q s) c ↔ North Q s c := by
  constructor
  · exact fun h => h.mono fun _ ha => (mem_exterior.mp ha).1
  · intro h
    obtain ⟨w, hw, hp, hf⟩ := north_frontier h
    exact ⟨w, fun a ha => mem_exterior.mpr ⟨hw ha, fun he => (hf a ha).2 he.2⟩,
      hp, fun a ha => (hf a ha).1⟩

/-- A refilling fixes every exterior point and places all new points in eligible cells. -/
structure Refills {m : ℕ} (P Q : Finset (Dot m) → Prop) (s t : Finset (Dot m)) : Prop where
  keeps : exterior P Q s ⊆ t
  places : ∀ a ∈ t, a ∈ exterior P Q s ∨ Eligible P Q s a

theorem Refills.south {m : ℕ} {P Q : Finset (Dot m) → Prop} {s t : Finset (Dot m)}
    (h : Refills P Q s t) (c : Dot m) : South P t c ↔ South P s c := by
  constructor
  · rintro ⟨w, hw, hp, hc⟩
    by_cases e : ∃ z ∈ w, Eligible P Q s z
    · obtain ⟨z, hz, he⟩ := e
      exact he.1.move fun {_} ha => ha.trans (hc z hz)
    · exact ⟨w, fun z hz => (mem_exterior.mp
        ((h.places z (hw hz)).resolve_right fun he => e ⟨z, hz, he⟩)).1, hp, hc⟩
  · exact fun hs => ((south_exterior P Q s c).mpr hs).mono h.keeps

theorem Refills.north {m : ℕ} {P Q : Finset (Dot m) → Prop} {s t : Finset (Dot m)}
    (h : Refills P Q s t) (c : Dot m) : North Q t c ↔ North Q s c := by
  constructor
  · rintro ⟨w, hw, hq, hc⟩
    by_cases e : ∃ z ∈ w, Eligible P Q s z
    · obtain ⟨z, hz, he⟩ := e
      exact he.2.move fun {_} ha => (hc z hz).trans ha
    · exact ⟨w, fun z hz => (mem_exterior.mp
        ((h.places z (hw hz)).resolve_right fun he => e ⟨z, hz, he⟩)).1, hq, hc⟩
  · exact fun hs => ((north_exterior P Q s c).mpr hs).mono h.keeps

theorem Refills.eligible {m : ℕ} {P Q : Finset (Dot m) → Prop} {s t : Finset (Dot m)}
    (h : Refills P Q s t) (c : Dot m) : Eligible P Q t c ↔ Eligible P Q s c :=
  and_congr (h.south c) (h.north c)

theorem refills_iff_exterior_eq {m : ℕ} (P Q : Finset (Dot m) → Prop) (s t : Finset (Dot m)) :
    Refills P Q s t ↔ exterior P Q t = exterior P Q s := by
  constructor
  · intro h
    ext z
    simp only [mem_exterior, h.eligible]
    constructor
    · exact fun ⟨ht, hn⟩ => ⟨(mem_exterior.mp ((h.places z ht).resolve_right hn)).1, hn⟩
    · exact fun ⟨hs, hn⟩ => ⟨h.keeps (mem_exterior.mpr ⟨hs, hn⟩), hn⟩
  · intro eq
    have hs (c) : Eligible P Q t c ↔ Eligible P Q s c := by
      unfold Eligible
      rw [← south_exterior P Q t c, ← north_exterior P Q t c, eq,
        south_exterior, north_exterior]
    constructor
    · intro a ha
      rw [← eq] at ha
      exact (mem_exterior.mp ha).1
    · intro a ha
      by_cases he : Eligible P Q t a
      · exact Or.inr ((hs a).mp he)
      · exact Or.inl (eq ▸ mem_exterior.mpr ⟨ha, he⟩)

end LayerSwitch

namespace LayerSwitch

/-- Columns run from left to right. Free rows are numbered from top to bottom. -/
structure Board (d : ℕ) where
  south : Fin d → Fin d → Prop
  north : Fin d → Fin d → Prop
  south_extend : ∀ ⦃i i' j j'⦄, i ≤ i' → j' ≤ j → south i j → south i' j'
  north_extend : ∀ ⦃i i' j j'⦄, i' ≤ i → j ≤ j' → north i j → north i' j'

namespace Board

variable {d : ℕ} (B : Board d)

def Cell (i j : Fin d) : Prop := B.south i j ∧ B.north i j

def Fits (p : Equiv.Perm (Fin d)) : Prop := ∀ i, B.Cell i (p i)

/-- No pair can be exchanged to increase the row inversion number. -/
def Terminal (p : Equiv.Perm (Fin d)) : Prop :=
  B.Fits p ∧ ∀ ⦃i j : Fin d⦄, i < j → p i < p j → ¬ (B.Cell i (p j) ∧ B.Cell j (p i))

def exchange (p : Equiv.Perm (Fin d)) (i j : Fin d) : Equiv.Perm (Fin d) :=
  (Equiv.swap i j).trans p

theorem exchange_fits {p : Equiv.Perm (Fin d)} (hp : B.Fits p) {i j : Fin d}
    (hi : B.Cell i (p j)) (hj : B.Cell j (p i)) : B.Fits (exchange p i j) := by
  intro k
  by_cases ki : k = i
  · simpa [exchange, ki] using hi
  by_cases kj : k = j
  · simpa [exchange, kj] using hj
  simpa [exchange, Equiv.swap_apply_of_ne_of_ne ki kj] using hp k

def weight (p : Equiv.Perm (Fin d)) : ℤ :=
  ∑ i : Fin d, (i.val : ℤ) * (p i).val

theorem exchange_weight (p : Equiv.Perm (Fin d)) {i j : Fin d} (ne : i ≠ j) :
    weight (exchange p i j) - weight p =
      ((j.val : ℤ) - i.val) * ((p i).val - ((p j).val : ℤ)) := by
  classical
  unfold weight
  rw [← Finset.sum_sub_distrib]
  let a : ℤ := (i.val : ℤ)*((p j).val - ((p i).val : ℤ))
  let b : ℤ := (j.val : ℤ)*((p i).val - ((p j).val : ℤ))
  calc
    _ = ∑ k : Fin d, ((if k=i then a else 0) + (if k=j then b else 0)) := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases ki : k = i
      · subst k
        simp [ne, exchange, a]; ring
      by_cases kj : k = j
      · subst k
        simp [ne.symm, exchange, b]; ring
      simp [exchange, Equiv.swap_apply_of_ne_of_ne ki kj, ki, kj]
    _ = _ := by simp [Finset.sum_add_distrib, a, b]; ring

theorem terminal_exists {p : Equiv.Perm (Fin d)} (hp : B.Fits p) :
    ∃ t, B.Terminal t := by
  classical
  let s := Finset.univ.filter B.Fits
  have mem (q) : q ∈ s ↔ B.Fits q := by simp [s]
  obtain ⟨t, ht, least⟩ := s.exists_min_image weight ⟨p, (mem p).mpr hp⟩
  refine ⟨t, (mem t).mp ht, ?_⟩
  intro i j hij hval hcells
  have feasible := B.exchange_fits ((mem t).mp ht) hcells.1 hcells.2
  have le := least _ ((mem _).mpr feasible)
  have wi := exchange_weight t hij.ne
  have x : (0 : ℤ) < (j.val : ℤ) - i.val := sub_pos.mpr (by exact_mod_cast hij)
  have y : ((t i).val : ℤ) - (t j).val < 0 := sub_neg.mpr (by exact_mod_cast hval)
  linarith [mul_neg_of_pos_of_neg x y]

/-- Sorting an inversion stays in the board. -/
theorem sort_cells {p : Equiv.Perm (Fin d)} (hp : B.Fits p) {i j : Fin d}
    (hij : i ≤ j) (hval : p j ≤ p i) : B.Cell i (p j) ∧ B.Cell j (p i) :=
  ⟨⟨B.south_extend le_rfl hval (hp i).1, B.north_extend hij le_rfl (hp j).2⟩,
   ⟨B.south_extend hij le_rfl (hp i).1, B.north_extend le_rfl hval (hp j).2⟩⟩

theorem mono_perm_eq_refl (t : Equiv.Perm (Fin d)) (h : StrictMono t) : t = Equiv.refl _ := by
  exact Equiv.ext (congrFun h.eq_id)

theorem diagonal_fits {p : Equiv.Perm (Fin d)} (hp : B.Fits p) : B.Fits (Equiv.refl _) := by
  classical
  let s := Finset.univ.filter B.Fits
  have mem (q) : q ∈ s ↔ B.Fits q := by simp [s]
  obtain ⟨t, ht, most⟩ := s.exists_max_image weight ⟨p, (mem p).mpr hp⟩
  have ht' := (mem t).mp ht
  suffices StrictMono t by simpa [mono_perm_eq_refl t this] using ht'
  intro i j hij
  by_contra! hn
  have hs : t j < t i := lt_of_le_of_ne hn (fun e => hij.ne (t.injective e.symm))
  obtain ⟨hi,hj⟩ := B.sort_cells ht' hij.le hs.le
  have le := most _ ((mem _).mpr (B.exchange_fits ht' hi hj))
  have we := exchange_weight t hij.ne
  have x : (0 : ℤ) < (j.val : ℤ) - i.val := sub_pos.mpr (by exact_mod_cast hij)
  have y : (0 : ℤ) < ((t i).val : ℤ) - (t j).val := sub_pos.mpr (by exact_mod_cast hs)
  linarith [mul_pos x y]

private theorem first_conflict {p q : Equiv.Perm (Fin d)} (hp : B.Terminal p) (hq : B.Fits q)
    (allNorth : ∀ i j, B.north i j) {i : Fin d}
    (before : ∀ k < i, p k = q k) (lt : p i < q i) : False := by
  let j := p.symm (q i)
  have eq : p j = q i := p.apply_symm_apply _
  have later : i < j := by
    by_contra! hle
    rcases hle.eq_or_lt with e | l
    · exact lt.ne (e ▸ eq)
    · exact l.ne (q.injective ((before j l).symm.trans eq))
  apply hp.2 later (eq ▸ lt)
  exact ⟨by simpa [eq] using hq i,
    B.south_extend later.le le_rfl (hp.1 i).1, allNorth j (p i)⟩

theorem terminal_unique_north {p q : Equiv.Perm (Fin d)} (hp : B.Terminal p)
    (hq : B.Terminal q) (allNorth : ∀ i j, B.north i j) : p = q := by
  classical
  by_contra neq
  have diff : ∃ i, p i ≠ q i := by simpa [Equiv.ext_iff] using neq
  let s := Finset.univ.filter fun i => p i ≠ q i
  have m (k) : k ∈ s ↔ p k ≠ q k := by simp [s]
  obtain ⟨i,hi,least⟩ := s.exists_min_image id (diff.imp fun x hx => (m x).mpr hx)
  have before (k) (h : k < i) : p k = q k := by
    by_contra nk
    exact h.not_ge (least k ((m k).mpr nk))
  rcases lt_or_gt_of_ne ((m i).mp hi) with h | h
  · exact B.first_conflict hp hq.1 allNorth before h
  · exact B.first_conflict hq hp.1 allNorth (fun k hk => (before k hk).symm) h

private theorem last_conflict {p q : Equiv.Perm (Fin d)} (hp : B.Terminal p) (hq : B.Fits q)
    (allSouth : ∀ i j, B.south i j) {j : Fin d}
    (after : ∀ k > j, p k = q k) (lt : q j < p j) : False := by
  let i := p.symm (q j)
  have eq : p i = q j := p.apply_symm_apply _
  have earlier : i < j := by
    by_contra! hle
    rcases hle.eq_or_lt with e | l
    · exact lt.ne (e ▸ eq.symm)
    · exact l.ne (q.injective ((after i l).symm.trans eq)).symm
  apply hp.2 earlier (eq ▸ lt)
  exact ⟨⟨allSouth i (p j), B.north_extend earlier.le le_rfl (hp.1 j).2⟩,
    by simpa [eq] using hq j⟩

theorem terminal_unique_south {p q : Equiv.Perm (Fin d)} (hp : B.Terminal p)
    (hq : B.Terminal q) (allSouth : ∀ i j, B.south i j) : p = q := by
  classical
  by_contra neq
  have diff : ∃ i, p i ≠ q i := by simpa [Equiv.ext_iff] using neq
  let s := Finset.univ.filter fun i => p i ≠ q i
  have m (k) : k ∈ s ↔ p k ≠ q k := by simp [s]
  obtain ⟨j,hj,most⟩ := s.exists_max_image id (diff.imp fun x hx => (m x).mpr hx)
  have after (k) (h : j < k) : p k = q k := by
    by_contra nk
    exact h.not_ge (most k ((m k).mpr nk))
  rcases lt_or_gt_of_ne ((m j).mp hj) with h | h
  · exact B.last_conflict hq hp.1 allSouth (fun k hk => (after k hk).symm) h
  · exact B.last_conflict hp hq.1 allSouth after h

end Board
end LayerSwitch

namespace LayerSwitch

noncomputable def interior {m : ℕ} (P Q : Finset (Dot m) → Prop)
    (s : Finset (Dot m)) : Finset (Dot m) := by
  classical
  exact s.filter (Eligible P Q s)

noncomputable def prefixPool {m : ℕ} (P Q : Finset (Dot m) → Prop)
    (s : Finset (Dot m)) : Finset (Dot m) := by
  classical
  exact s.filter fun a => ¬ South P s a ∧ North Q s a

noncomputable def suffixPool {m : ℕ} (P Q : Finset (Dot m) → Prop)
    (s : Finset (Dot m)) : Finset (Dot m) := by
  classical
  exact s.filter fun a => South P s a ∧ ¬ North Q s a

@[simp] theorem mem_interior {m : ℕ} {P Q : Finset (Dot m) → Prop} {s : Finset (Dot m)}
    {z : Dot m} : z ∈ interior P Q s ↔ z ∈ s ∧ Eligible P Q s z := by
  classical
  simp [interior]

@[simp] theorem mem_prefixPool {m : ℕ} {P Q : Finset (Dot m) → Prop} {s : Finset (Dot m)}
    {z : Dot m} : z ∈ prefixPool P Q s ↔ z ∈ s ∧ ¬ South P s z ∧ North Q s z := by
  classical
  simp [prefixPool]

@[simp] theorem mem_suffixPool {m : ℕ} {P Q : Finset (Dot m) → Prop} {s : Finset (Dot m)}
    {z : Dot m} : z ∈ suffixPool P Q s ↔ z ∈ s ∧ South P s z ∧ ¬ North Q s z := by
  classical
  simp [suffixPool]

theorem south_in_pool {m : ℕ} {P Q : Finset (Dot m) → Prop} {s : Finset (Dot m)}
    {c : Dot m} (h : Eligible P Q s c) : South P (prefixPool P Q s) c := by
  obtain ⟨w, hw, hp, hf⟩ := south_frontier h.1
  exact ⟨w, fun a ha => mem_prefixPool.mpr
    ⟨hw ha, (hf a ha).2, h.2.move fun {_} hz => (hf a ha).1.trans hz⟩,
    hp,fun a ha => (hf a ha).1⟩

theorem north_in_pool {m : ℕ} {P Q : Finset (Dot m) → Prop} {s : Finset (Dot m)}
    {c : Dot m} (h : Eligible P Q s c) : North Q (suffixPool P Q s) c := by
  obtain ⟨w, hw, hp, hf⟩ := north_frontier h.2
  exact ⟨w, fun a ha => mem_suffixPool.mpr
    ⟨hw ha, h.1.move fun {_} hz => hz.trans (hf a ha).1, (hf a ha).2⟩,
    hp, fun a ha => (hf a ha).1⟩

theorem two_witnesses {X : Type*} {p : ℕ} {x y pool : Finset X}
    (hx : x ⊆ pool) (hy : y ⊆ pool) (cx : x.card = p) (cy : y.card = p)
    (ne : x ≠ y) : p+1 ≤ pool.card := by
  by_contra! h
  exact ne ((Finset.eq_of_subset_of_card_le hx (by omega)).trans
    (Finset.eq_of_subset_of_card_le hy (by omega)).symm)

theorem prefix_extra {m p : ℕ} {P Q : Finset (Dot m) → Prop} {s : Finset (Dot m)}
    (size : ∀ w, P w → w.card = p) {c e : Dot m}
    (hc : Eligible P Q s c) (he : Eligible P Q s e) (corner : ¬ South P s (c ⊓ e)) :
    p+1 ≤ (prefixPool P Q s).card := by
  obtain ⟨w, hw, pw, wc⟩ := south_in_pool hc
  obtain ⟨v, hv, pv, ve⟩ := south_in_pool he
  apply two_witnesses hw hv (size _ pw) (size _ pv)
  rintro rfl
  apply corner
  refine ⟨w, fun _ ha => (mem_prefixPool.mp (hw ha)).1, pw, ?_⟩
  intro a ha
  exact ⟨lt_min (wc a ha).1 (ve a ha).1, lt_min (wc a ha).2 (ve a ha).2⟩

theorem suffix_extra {m q : ℕ} {P Q : Finset (Dot m) → Prop} {s : Finset (Dot m)}
    (size : ∀ w, Q w → w.card = q) {c e : Dot m}
    (hc : Eligible P Q s c) (he : Eligible P Q s e) (corner : ¬ North Q s (c ⊔ e)) :
    q+1 ≤ (suffixPool P Q s).card := by
  obtain ⟨w, hw, qw, wc⟩ := north_in_pool hc
  obtain ⟨v, hv, qv, ve⟩ := north_in_pool he
  apply two_witnesses hw hv (size _ qw) (size _ qv)
  rintro rfl
  apply corner
  refine ⟨w, fun _ ha => (mem_suffixPool.mp (hw ha)).1, qw, ?_⟩
  intro a ha
  exact ⟨max_lt (wc a ha).1 (ve a ha).1, max_lt (wc a ha).2 (ve a ha).2⟩

theorem pool_budget {m : ℕ} (P Q : Finset (Dot m) → Prop) (s : Finset (Dot m)) :
    (prefixPool P Q s).card + (suffixPool P Q s).card + (interior P Q s).card ≤ s.card := by
  classical
  have lr : Disjoint (prefixPool P Q s) (suffixPool P Q s) :=
    Finset.disjoint_left.mpr fun _ a b => (mem_prefixPool.mp a).2.1 (mem_suffixPool.mp b).2.1
  have li : Disjoint (prefixPool P Q s) (interior P Q s) :=
    Finset.disjoint_left.mpr fun _ a b => (mem_prefixPool.mp a).2.1 (mem_interior.mp b).2.1
  have ri : Disjoint (suffixPool P Q s) (interior P Q s) :=
    Finset.disjoint_left.mpr fun _ a b => (mem_suffixPool.mp a).2.2 (mem_interior.mp b).2.2
  rw [← Finset.card_union_of_disjoint lr, ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨li,ri⟩)]
  apply Finset.card_le_card
  intro a ha
  rcases Finset.mem_union.mp ha with h | h
  · rcases Finset.mem_union.mp h with h | h
    · exact (mem_prefixPool.mp h).1
    · exact (mem_suffixPool.mp h).1
  · exact (mem_interior.mp h).1

/-- Each of the two restrictive corners costs an additional exterior point. -/
theorem interior_le_three {m p q : ℕ} {P Q : Finset (Dot m) → Prop} {s : Finset (Dot m)}
    (ps : ∀ w, P w → w.card = p) (qs : ∀ w, Q w → w.card = q)
    (length : s.card = p+q+5) {a b c e : Dot m}
    (ha : Eligible P Q s a) (hb : Eligible P Q s b)
    (hc : Eligible P Q s c) (he : Eligible P Q s e)
    (sw : ¬ South P s (a ⊓ b)) (ne : ¬ North Q s (c ⊔ e)) :
    (interior P Q s).card ≤ 3 := by
  have := prefix_extra ps ha hb sw
  have := suffix_extra qs hc he ne
  have := pool_budget P Q s
  omega

end LayerSwitch

namespace LayerSwitch.Board

noncomputable def terminals {d : ℕ} (B : Board d) : Finset (Equiv.Perm (Fin d)) := by
  classical
  exact Finset.univ.filter B.Terminal

@[simp] theorem mem_terminals {d : ℕ} {B : Board d} {p : Equiv.Perm (Fin d)} :
    p ∈ terminals B ↔ B.Terminal p := by classical simp [terminals]

theorem terminal_card_one {d : ℕ} {B : Board d} {p : Equiv.Perm (Fin d)} (hp : B.Fits p)
    (unique : ∀ ⦃v w⦄, B.Terminal v → B.Terminal w → v = w) : (terminals B).card = 1 := by
  obtain ⟨t, ht⟩ := B.terminal_exists hp
  apply Finset.card_eq_one.mpr
  refine ⟨t, Finset.ext fun q => ?_⟩
  simp only [mem_terminals, Finset.mem_singleton]
  exact ⟨fun hq => unique hq ht, fun e => e ▸ ht⟩

abbrev leftExchange : Equiv.Perm (Fin 3) := Equiv.swap 0 1
abbrev rightExchange : Equiv.Perm (Fin 3) := Equiv.swap 1 2
abbrev diagonal3 : Equiv.Perm (Fin 3) := Equiv.refl _

theorem left_ne_right : leftExchange ≠ rightExchange := by
  intro h
  have v := DFunLike.congr_fun h (0 : Fin 3)
  exact (by decide : (1 : Fin 3) ≠ 0) v

private theorem ext3 {p q : Equiv.Perm (Fin 3)}
    (zero : p 0 = q 0) (one : p 1 = q 1) (two : p 2 = q 2) : p = q := by
  apply Equiv.ext
  intro i
  fin_cases i <;> assumption

/-- The middle row determines the matching when the two distant corners are forbidden. -/
theorem three_fillings (p : Equiv.Perm (Fin 3)) (left : p 0 ≠ 2) (right : p 2 ≠ 0) :
    p = diagonal3 ∨ p = leftExchange ∨ p = rightExchange := by
  have h01 : p 0 ≠ p 1 := p.injective.ne (by decide)
  have h12 : p 1 ≠ p 2 := p.injective.ne (by decide)
  have h02 : p 0 ≠ p 2 := p.injective.ne (by decide)
  by_cases mid : p 1 = 1
  · left
    apply ext3 <;> simp [diagonal3] <;> omega
  by_cases top : p 1 = 0
  · right; left
    apply ext3
    · change p 0 = 1; omega
    · exact top
    · change p 2 = 2; omega
  · right; right
    apply ext3
    · change p 0 = 0; omega
    · change p 1 = 2; omega
    · change p 2 = 1; omega

theorem lower_weight_terminal {d : ℕ} {B : Board d} {p : Equiv.Perm (Fin d)} (hp : B.Fits p)
    (least : ∀ v, B.Fits v → weight p ≤ weight v) : B.Terminal p := by
  refine ⟨hp, ?_⟩
  intro i j hij hval hpair
  have bound := least _ (B.exchange_fits hp hpair.1 hpair.2)
  have delta := exchange_weight p hij.ne
  have x : (0 : ℤ) < (j.val : ℤ) - i.val := sub_pos.mpr (by exact_mod_cast hij)
  have y : ((p i).val : ℤ) - (p j).val < 0 := sub_neg.mpr (by exact_mod_cast hval)
  linarith [mul_neg_of_pos_of_neg x y]

theorem diag_weight : weight diagonal3 = 5 := by
  norm_num [weight, diagonal3, Fin.sum_univ_succ]

theorem left_weight : weight leftExchange = 4 := by
  decide

theorem right_weight : weight rightExchange = 4 := by
  decide

private theorem three_of_fits {B : Board 3} (sw : ¬ B.south 0 2) (ne : ¬ B.north 2 0)
    {p : Equiv.Perm (Fin 3)} (hp : B.Fits p) :
    p = diagonal3 ∨ p = leftExchange ∨ p = rightExchange :=
  three_fillings p (fun e => sw (e ▸ (hp 0).1)) (fun e => ne (e ▸ (hp 2).2))

private theorem at_least_four {B : Board 3} (sw : ¬ B.south 0 2) (ne : ¬ B.north 2 0)
    {p : Equiv.Perm (Fin 3)} (hp : B.Fits p) : 4 ≤ weight p := by
  rcases three_of_fits sw ne hp with rfl | rfl | rfl <;>
    simp [diag_weight, left_weight, right_weight]

private theorem diag_forbids_left {B : Board 3} (diag : B.Terminal diagonal3) :
    ¬ B.Fits leftExchange := by
  intro h
  apply diag.2 (show (0 : Fin 3) < 1 by decide) (show diagonal3 0 < diagonal3 1 by decide)
  exact ⟨by simpa [diagonal3, leftExchange] using h 0,
    by simpa [diagonal3, leftExchange] using h 1⟩

private theorem diag_forbids_right {B : Board 3} (diag : B.Terminal diagonal3) :
    ¬ B.Fits rightExchange := by
  intro h
  apply diag.2 (show (1 : Fin 3) < 2 by decide) (show diagonal3 1 < diagonal3 2 by decide)
  exact ⟨by simpa [diagonal3, rightExchange] using h 1,
    by simpa [diagonal3, rightExchange] using h 2⟩

theorem terminal_count_three {B : Board 3} {p : Equiv.Perm (Fin 3)} (hp : B.Fits p)
    (sw : ¬ B.south 0 2) (ne : ¬ B.north 2 0) :
    (terminals B).card = (by classical exact if B.Fits leftExchange ∧ B.Fits rightExchange then 2 else 1) := by
  classical
  by_cases both : B.Fits leftExchange ∧ B.Fits rightExchange
  · rw [if_pos both]
    have eq : terminals B = {leftExchange, rightExchange} := by
      ext t
      simp only [mem_terminals, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro ht
        rcases three_of_fits sw ne ht.1 with rfl | e | e
        · exact False.elim ((diag_forbids_left ht) both.1)
        · exact Or.inl e
        · exact Or.inr e
      · rintro (rfl | rfl)
        · exact lower_weight_terminal both.1 fun v hv => left_weight ▸ at_least_four sw ne hv
        · exact lower_weight_terminal both.2 fun v hv => right_weight ▸ at_least_four sw ne hv
    simp [eq, left_ne_right]
  · rw [if_neg both]
    apply terminal_card_one hp
    intro v w hv hw
    rcases three_of_fits sw ne hv.1 with rfl | rfl | rfl <;>
      rcases three_of_fits sw ne hw.1 with rfl | rfl | rfl
    all_goals first | rfl | exact False.elim (diag_forbids_left hv hw.1) |
      exact False.elim (diag_forbids_right hv hw.1) | exact False.elim (diag_forbids_left hw hv.1) |
      exact False.elim (diag_forbids_right hw hv.1) | exact False.elim (both ⟨hv.1, hw.1⟩) |
      exact False.elim (both ⟨hw.1, hv.1⟩)

theorem small_terminal_unique {d : ℕ} {B : Board d} (small : d ≤ 2)
    {p q : Equiv.Perm (Fin d)} (hp : B.Terminal p) (hq : B.Terminal q) : p = q := by
  classical
  by_cases south : ∀ i j, B.south i j
  · exact B.terminal_unique_south hp hq south
  have split : d=0 ∨ d=1 ∨ d=2 := by omega
  rcases split with rfl | rfl | rfl
  · exact Subsingleton.elim _ _
  · exact Subsingleton.elim _ _
  push Not at south
  obtain ⟨i,j,missing⟩ := south
  have miss : ¬ B.south 0 1 := fun h => missing (B.south_extend (by omega) (by omega) h)
  have fixed (v : Equiv.Perm (Fin 2)) (fit : B.Fits v) : v 0 = 0 := by
    have : v 0 ≠ 1 := fun e => miss (e ▸ (fit 0).1)
    omega
  have p0 := fixed p hp.1
  have q0 := fixed q hq.1
  have pn : p 0 ≠ p 1 := p.injective.ne (by decide)
  have qn : q 0 ≠ q 1 := q.injective.ne (by decide)
  apply Equiv.ext
  intro x
  fin_cases x
  · exact p0.trans q0.symm
  · change p 1 = q 1; omega

end LayerSwitch.Board

namespace LayerSwitch

def graph {m : ℕ} (σ : Equiv.Perm (Fin m)) : Finset (Dot m) :=
  Finset.univ.image fun i => (i, σ i)

@[simp] theorem mem_graph {m : ℕ} {σ : Equiv.Perm (Fin m)} {a : Dot m} :
    a ∈ graph σ ↔ σ a.1 = a.2 := by
  rcases a with ⟨i,j⟩
  simp [graph]

@[simp] theorem graph_card {m : ℕ} (σ : Equiv.Perm (Fin m)) : (graph σ).card = m := by
  rw [graph, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
  simp

/-- Position order and relative value order, precisely as in the registered pattern. -/
def HasType {m k : ℕ} (pat : Fin k → ℕ) (w : Finset (Dot m)) : Prop :=
  ∃ f : Fin k → Dot m, StrictMono (fun i => (f i).1) ∧
    (∀ i j, pat i < pat j ↔ (f i).2 < (f j).2) ∧
    w = Finset.univ.image f

theorem HasType.size {m k : ℕ} {pat : Fin k → ℕ} {w : Finset (Dot m)}
    (h : HasType pat w) : w.card = k := by
  obtain ⟨f,hf,_,rfl⟩ := h
  rw [Finset.card_image_of_injective _ (fun _ _ eq => hf.injective (congrArg Prod.fst eq))]
  simp

theorem contains_iff {m k : ℕ} (σ : Equiv.Perm (Fin m)) (pat : Fin k → ℕ) :
    OMA.S_oeis_a271648.Contains σ pat ↔ ∃ w ⊆ graph σ, HasType pat w := by
  constructor
  · rintro ⟨f,hf,hv⟩
    let a : Fin k → Dot m := fun i => (f i, σ (f i))
    refine ⟨Finset.univ.image a, ?_, a, hf, hv, rfl⟩
    intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact mem_graph.mpr rfl
  · rintro ⟨_,hs,f,hf,hv,rfl⟩
    have pos (i) : σ (f i).1 = (f i).2 := mem_graph.mp (hs (Finset.mem_image_of_mem f (Finset.mem_univ i)))
    exact ⟨fun i => (f i).1,hf,fun i j => by simpa [pos] using hv i j⟩

noncomputable def freeCols {m : ℕ} (P Q : Finset (Dot m) → Prop) (σ : Equiv.Perm (Fin m)) :
    Finset (Fin m) := by
  classical
  exact Finset.univ.filter fun i => Eligible P Q (graph σ) (i, σ i)

@[simp] theorem mem_freeCols {m : ℕ} {P Q : Finset (Dot m) → Prop} {σ : Equiv.Perm (Fin m)}
    {i : Fin m} : i ∈ freeCols P Q σ ↔ Eligible P Q (graph σ) (i, σ i) := by
  classical
  simp [freeCols]

theorem free_card {m : ℕ} (P Q : Finset (Dot m) → Prop) (σ : Equiv.Perm (Fin m)) :
    (freeCols P Q σ).card = (interior P Q (graph σ)).card := by
  let f : Fin m → Dot m := fun i => (i, σ i)
  have eq : (freeCols P Q σ).image f = interior P Q (graph σ) := by
    ext a
    rcases a with ⟨i,j⟩
    by_cases h : σ i = j
    · subst j; simp [f]
    · simp [f, h]
  rw [← eq, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]

/-- A free-coordinate system can be chosen for any subset of columns. -/
structure Coordinates (m : ℕ) where
  base : Equiv.Perm (Fin m)
  cols : Finset (Fin m)

namespace Coordinates

variable {m : ℕ} (D : Coordinates m)

abbrev d := D.cols.card

def rows : Finset (Fin m) := D.cols.image D.base

theorem rows_card : D.rows.card = D.d := Finset.card_image_of_injective _ D.base.injective

noncomputable def colEquiv : Fin D.d ≃ D.cols := (D.cols.orderIsoOfFin rfl).toEquiv

noncomputable def rowEquiv : Fin D.d ≃ D.rows :=
  Fin.revPerm.trans (D.rows.orderIsoOfFin D.rows_card).toEquiv

noncomputable def x (i : Fin D.d) : Fin m := (D.colEquiv i).val
noncomputable def y (j : Fin D.d) : Fin m := (D.rowEquiv j).val

theorem x_strict : StrictMono D.x := (D.cols.orderEmbOfFin rfl).strictMono
theorem y_strict : StrictAnti D.y := (D.rows.orderEmbOfFin D.rows_card).strictMono.comp_strictAnti Fin.rev_strictAnti

def Agrees (τ : Equiv.Perm (Fin m)) : Prop := ∀ i, i ∉ D.cols → τ i = D.base i

theorem rows_iff {τ : Equiv.Perm (Fin m)} (ht : D.Agrees τ) (i : Fin m) :
    i ∈ D.cols ↔ τ i ∈ D.rows := by
  constructor
  · intro hi
    let j := D.base.symm (τ i)
    have eq : D.base j = τ i := D.base.apply_symm_apply _
    by_cases hj : j ∈ D.cols
    · exact Finset.mem_image.mpr ⟨j,hj,eq⟩
    · exact False.elim (hj ((τ.injective ((ht j hj).trans eq)).symm ▸ hi))
  · intro hv
    by_contra hi
    obtain ⟨j,hj,hv⟩ := Finset.mem_image.mp hv
    have eq : j = i := D.base.injective (hv.trans (ht i hi))
    exact hi (eq ▸ hj)

noncomputable def encode (τ : Equiv.Perm (Fin m)) (ht : D.Agrees τ) : Equiv.Perm (Fin D.d) :=
  D.colEquiv.trans ((τ.subtypeEquiv (D.rows_iff ht)).trans D.rowEquiv.symm)

theorem value_encode (τ : Equiv.Perm (Fin m)) (ht : D.Agrees τ) (i : Fin D.d) :
    D.y (D.encode τ ht i) = τ (D.x i) := by
  simp [y, x, encode]

noncomputable def place (ρ : Equiv.Perm (Fin D.d)) (i : Fin m) : Fin m :=
  if h : i ∈ D.cols then D.y (ρ (D.colEquiv.symm ⟨i,h⟩)) else D.base i

theorem place_free (ρ : Equiv.Perm (Fin D.d)) (i : Fin D.d) :
    D.place ρ (D.x i) = D.y (ρ i) := by
  simp [place, x]

theorem place_fixed (ρ : Equiv.Perm (Fin D.d)) {i : Fin m} (h : i ∉ D.cols) :
    D.place ρ i = D.base i := by simp [place,h]

theorem place_rows (ρ : Equiv.Perm (Fin D.d)) {i : Fin m} :
    D.place ρ i ∈ D.rows ↔ i ∈ D.cols := by
  by_cases hi : i ∈ D.cols
  · simp [place, hi, y]
  · rw [D.place_fixed ρ hi, ← D.rows_iff (τ := D.base) (fun _ _ => rfl)]
 
theorem place_injective (ρ : Equiv.Perm (Fin D.d)) : Function.Injective (D.place ρ) := by
  intro a b eq
  by_cases ha : a ∈ D.cols
  · have hb : b ∈ D.cols := (D.place_rows ρ).mp (eq ▸ (D.place_rows ρ).mpr ha)
    simp only [place, dif_pos ha, dif_pos hb] at eq
    exact congrArg Subtype.val (D.colEquiv.symm.injective (ρ.injective (D.y_strict.injective eq)))
  · have hb : b ∉ D.cols := fun h => ha ((D.place_rows ρ).mp (eq.symm ▸ (D.place_rows ρ).mpr h))
    rw [D.place_fixed ρ ha,D.place_fixed ρ hb] at eq
    exact D.base.injective eq

noncomputable def decode (ρ : Equiv.Perm (Fin D.d)) : Equiv.Perm (Fin m) :=
  Equiv.ofBijective (D.place ρ) (Finite.injective_iff_bijective.mp (D.place_injective ρ))

theorem decode_agrees (ρ : Equiv.Perm (Fin D.d)) : D.Agrees (D.decode ρ) :=
  fun _ h => D.place_fixed ρ h

theorem decode_x (ρ : Equiv.Perm (Fin D.d)) (i : Fin D.d) :
    D.decode ρ (D.x i) = D.y (ρ i) := D.place_free ρ i

noncomputable def matchingEquiv : {τ : Equiv.Perm (Fin m) // D.Agrees τ} ≃ Equiv.Perm (Fin D.d) where
  toFun a := D.encode a.val a.property
  invFun ρ := ⟨D.decode ρ, D.decode_agrees ρ⟩
  left_inv := by
    rintro ⟨τ,ht⟩
    apply Subtype.ext
    apply Equiv.ext
    intro i
    by_cases hi : i ∈ D.cols
    · let j := D.colEquiv.symm ⟨i,hi⟩
      have xj : D.x j = i := congrArg Subtype.val (D.colEquiv.apply_symm_apply ⟨i,hi⟩)
      change D.decode (D.encode τ ht) i = τ i
      rw [← xj,D.decode_x,D.value_encode]
    · exact (D.decode_agrees _ i hi).trans (ht i hi).symm
  right_inv := by
    intro ρ
    apply Equiv.ext
    intro i
    apply D.y_strict.injective
    exact (D.value_encode _ _ i).trans (D.decode_x ρ i)

end Coordinates
end LayerSwitch

namespace LayerSwitch

theorem south_increasing {m : ℕ} {P : Finset (Dot m) → Prop} {s : Finset (Dot m)}
    {a b : Dot m} (le : a ≤ b) (h : South P s a) : South P s b :=
  h.move fun {_} k => ⟨k.1.trans_le le.1,k.2.trans_le le.2⟩

theorem north_decreasing {m : ℕ} {Q : Finset (Dot m) → Prop} {s : Finset (Dot m)}
    {a b : Dot m} (le : a ≤ b) (h : North Q s b) : North Q s a :=
  h.move fun {_} k => ⟨le.1.trans_lt k.1,le.2.trans_lt k.2⟩

noncomputable def axes {m : ℕ} (P Q : Finset (Dot m) → Prop) (σ : Equiv.Perm (Fin m)) : Coordinates m :=
  ⟨σ, freeCols P Q σ⟩

noncomputable def Coordinates.board {m : ℕ} (D : Coordinates m) (P Q : Finset (Dot m) → Prop) :
    Board D.d where
  south i j := South P (graph D.base) (D.x i,D.y j)
  north i j := North Q (graph D.base) (D.x i,D.y j)
  south_extend := fun {i i' j j'} h k v => south_increasing (a := (D.x i,D.y j)) (b := (D.x i',D.y j')) ⟨D.x_strict.monotone h,D.y_strict.antitone k⟩ v
  north_extend := fun {i i' j j'} h k v => north_decreasing (a := (D.x i',D.y j')) (b := (D.x i,D.y j)) ⟨D.x_strict.monotone h,D.y_strict.antitone k⟩ v

noncomputable abbrev freeBoard {m : ℕ} (P Q : Finset (Dot m) → Prop)
    (σ : Equiv.Perm (Fin m)) := Coordinates.board (axes P Q σ) P Q

section Fiber
variable {m : ℕ} (P Q : Finset (Dot m) → Prop) (σ : Equiv.Perm (Fin m))


theorem fiber_conditions (τ : Equiv.Perm (Fin m)) :
    exterior P Q (graph τ) = exterior P Q (graph σ) ↔
      (axes P Q σ).Agrees τ ∧ ∀ i ∈ (axes P Q σ).cols, Eligible P Q (graph σ) (i,τ i) := by
  rw [← refills_iff_exterior_eq]
  constructor
  · intro h
    constructor
    · intro i hi
      have ext : (i,σ i) ∈ exterior P Q (graph σ) :=
        mem_exterior.mpr ⟨mem_graph.mpr rfl,fun he => hi (mem_freeCols.mpr he)⟩
      exact mem_graph.mp (h.keeps ext)
    · intro i hi
      rcases h.places (i,τ i) (mem_graph.mpr rfl) with ext | good
      · have val : σ i = τ i := mem_graph.mp (mem_exterior.mp ext).1
        exact val ▸ mem_freeCols.mp hi
      · exact good
  · rintro ⟨agree, good⟩
    constructor
    · rintro ⟨i,j⟩ he
      obtain ⟨hg,hn⟩ := mem_exterior.mp he
      have val : σ i = j := mem_graph.mp hg
      subst j
      exact mem_graph.mpr (agree i (fun hi => hn (mem_freeCols.mp hi)))
    · rintro ⟨i,j⟩ ht
      have val : τ i = j := mem_graph.mp ht
      subst j
      by_cases hi : i ∈ (axes P Q σ).cols
      · exact Or.inr (good i hi)
      · left
        rw [show τ i = σ i from agree i hi]
        exact mem_exterior.mpr ⟨mem_graph.mpr rfl,fun he => hi (mem_freeCols.mpr he)⟩

theorem fits_encode (τ : Equiv.Perm (Fin m)) (ht : (axes P Q σ).Agrees τ) :
    (freeBoard P Q σ).Fits ((axes P Q σ).encode τ ht) ↔ ∀ i ∈ (axes P Q σ).cols, Eligible P Q (graph σ) (i,τ i) := by
  change (∀ k, Eligible P Q (graph σ) ((axes P Q σ).x k,(axes P Q σ).y ((axes P Q σ).encode τ ht k))) ↔ _
  simp only [Coordinates.value_encode]
  constructor
  · intro h i hi
    let k := (axes P Q σ).colEquiv.symm ⟨i,hi⟩
    have xk : (axes P Q σ).x k = i := congrArg Subtype.val ((axes P Q σ).colEquiv.apply_symm_apply ⟨i,hi⟩)
    simpa [xk] using h k
  · exact fun h k => h _ ((axes P Q σ).colEquiv k).property

theorem base_fits : ∃ ρ, (freeBoard P Q σ).Fits ρ := by
  have ht : (axes P Q σ).Agrees σ := fun _ _ => rfl
  exact ⟨(axes P Q σ).encode σ ht, (fits_encode P Q σ σ ht).mpr fun _ hi => mem_freeCols.mp hi⟩

theorem decode_fiber {ρ : Equiv.Perm (Fin (axes P Q σ).d)} (fit : (freeBoard P Q σ).Fits ρ) :
    exterior P Q (graph ((axes P Q σ).decode ρ)) = exterior P Q (graph σ) := by
  have ht := (axes P Q σ).decode_agrees ρ
  apply (fiber_conditions P Q σ _).mpr
  refine ⟨ht, (fits_encode P Q σ _ ht).mp ?_⟩
  change (freeBoard P Q σ).Fits ((axes P Q σ).matchingEquiv ((axes P Q σ).matchingEquiv.symm ρ))
  simpa using fit

/-- The entire exterior fiber is the set of allowed matchings of its free rows and columns. -/
noncomputable def fiberEquiv :
    {τ : Equiv.Perm (Fin m) // exterior P Q (graph τ) = exterior P Q (graph σ)} ≃
    {ρ : Equiv.Perm (Fin (axes P Q σ).d) // (freeBoard P Q σ).Fits ρ} where
  toFun τ :=
    let h := (fiber_conditions P Q σ _).mp τ.property
    ⟨(axes P Q σ).encode τ.val h.1, (fits_encode P Q σ _ h.1).mpr h.2⟩
  invFun ρ := ⟨(axes P Q σ).decode ρ.val,decode_fiber P Q σ ρ.property⟩
  left_inv := by
    rintro ⟨τ, h⟩
    have agree := ((fiber_conditions P Q σ τ).mp h).1
    apply Subtype.ext
    exact congrArg (fun v : {v // (axes P Q σ).Agrees v} => v.val) ((axes P Q σ).matchingEquiv.left_inv ⟨τ,agree⟩)
  right_inv := by
    rintro ⟨ρ, fit⟩
    apply Subtype.ext
    exact (axes P Q σ).matchingEquiv.right_inv ρ

theorem eligible_decode_iff {ρ : Equiv.Perm (Fin (axes P Q σ).d)} (fit : (freeBoard P Q σ).Fits ρ) {z : Dot m} :
    z ∈ interior P Q (graph ((axes P Q σ).decode ρ)) ↔ ∃ k, z = ((axes P Q σ).x k,(axes P Q σ).y (ρ k)) := by
  have refill := (refills_iff_exterior_eq P Q _ _).mpr (decode_fiber P Q σ fit)
  constructor
  · rcases z with ⟨i,j⟩
    intro h
    obtain ⟨hg,he⟩ := mem_interior.mp h
    have val : (axes P Q σ).decode ρ i = j := mem_graph.mp hg
    have hi : i ∈ (axes P Q σ).cols := by
      by_contra no
      have fixed : (axes P Q σ).decode ρ i = σ i := (axes P Q σ).decode_agrees ρ i no
      apply no
      exact mem_freeCols.mpr (fixed.symm ▸ val.symm ▸ (refill.eligible _).mp he)
    let k := (axes P Q σ).colEquiv.symm ⟨i,hi⟩
    have xk : (axes P Q σ).x k = i := congrArg Subtype.val ((axes P Q σ).colEquiv.apply_symm_apply ⟨i,hi⟩)
    refine ⟨k,Prod.ext xk.symm ?_⟩
    exact val.symm.trans (xk ▸ (axes P Q σ).decode_x ρ k)
  · rintro ⟨k,rfl⟩
    exact mem_interior.mpr ⟨mem_graph.mpr ((axes P Q σ).decode_x ρ k), (refill.eligible _).mpr (fit k)⟩

/-- A blocked southwest cell and a blocked northeast cell consume two extra witnesses. -/
theorem blocked_board_small {p q : ℕ} (ps : ∀ w, P w → w.card=p) (qs : ∀ w, Q w → w.card=q)
    (length : m=p+q+5) (sMiss : ∃ i j, ¬ (freeBoard P Q σ).south i j) (nMiss : ∃ i j, ¬ (freeBoard P Q σ).north i j) :
    (axes P Q σ).d ≤ 3 := by
  obtain ⟨ρ,fit⟩ := base_fits P Q σ
  obtain ⟨a,b,hs⟩ := sMiss
  obtain ⟨c,e,hn⟩ := nMiss
  have good (i) : Eligible P Q (graph σ) ((axes P Q σ).x i,(axes P Q σ).y (ρ i)) := fit i
  have sw := good (ρ.symm b)
  have ne := good (ρ.symm e)
  simp only [Equiv.apply_symm_apply] at sw ne
  have hs' : ¬ South P (graph σ) (((axes P Q σ).x a,(axes P Q σ).y (ρ a)) ⊓ ((axes P Q σ).x (ρ.symm b),(axes P Q σ).y b)) := by
    exact fun h => hs (south_increasing ⟨min_le_left _ _,min_le_right _ _⟩ h)
  have hn' : ¬ North Q (graph σ) (((axes P Q σ).x c,(axes P Q σ).y (ρ c)) ⊔ ((axes P Q σ).x (ρ.symm e),(axes P Q σ).y e)) := by
    exact fun h => hn (north_decreasing ⟨le_max_left _ _,le_max_right _ _⟩ h)
  rw [show (axes P Q σ).d = (interior P Q (graph σ)).card from free_card P Q σ]
  exact interior_le_three ps qs (by simpa using length) (good a) sw (good c) ne hs' hn'

end Fiber
end LayerSwitch

namespace LayerSwitch

/-- An increasing or decreasing two-letter middle layer, with a common prefix and suffix. -/
def Middle {m : ℕ} (P Q : Finset (Dot m) → Prop) (down : Bool) (s : Finset (Dot m)) : Prop :=
  ∃ a ∈ s, ∃ b ∈ s, a.1 < b.1 ∧ (if down then b.2 < a.2 else a.2 < b.2) ∧
    South P s (a ⊓ b) ∧ North Q s (a ⊔ b)

theorem corners_eligible {m : ℕ} {P Q : Finset (Dot m) → Prop} {s : Finset (Dot m)} {a b : Dot m}
    (sw : South P s (a ⊓ b)) (ne : North Q s (a ⊔ b)) : Eligible P Q s a ∧ Eligible P Q s b :=
  ⟨⟨south_increasing inf_le_left sw,north_decreasing le_sup_left ne⟩,
   ⟨south_increasing inf_le_right sw,north_decreasing le_sup_right ne⟩⟩

variable {m : ℕ} (P Q : Finset (Dot m) → Prop) (σ : Equiv.Perm (Fin m))

theorem middle_coordinates {ρ : Equiv.Perm (Fin (axes P Q σ).d)} (fit : (freeBoard P Q σ).Fits ρ) (down : Bool) :
    Middle P Q down (graph ((axes P Q σ).decode ρ)) ↔
      ∃ i j : Fin (axes P Q σ).d, i < j ∧ (if down then ρ i < ρ j else ρ j < ρ i) ∧
        South P (graph σ) ((((axes P Q σ).x i,(axes P Q σ).y (ρ i)) : Dot m) ⊓ ((axes P Q σ).x j,(axes P Q σ).y (ρ j))) ∧
        North Q (graph σ) ((((axes P Q σ).x i,(axes P Q σ).y (ρ i)) : Dot m) ⊔ ((axes P Q σ).x j,(axes P Q σ).y (ρ j))) := by
  have refill := (refills_iff_exterior_eq P Q _ _).mpr (decode_fiber P Q σ fit)
  constructor
  · rintro ⟨a,ha,b,hb,pos,val,sw,ne⟩
    obtain ⟨ea,eb⟩ := corners_eligible sw ne
    obtain ⟨i,rfl⟩ := (eligible_decode_iff P Q σ fit).mp (mem_interior.mpr ⟨ha,ea⟩)
    obtain ⟨j,rfl⟩ := (eligible_decode_iff P Q σ fit).mp (mem_interior.mpr ⟨hb,eb⟩)
    refine ⟨i,j,(axes P Q σ).x_strict.lt_iff_lt.mp pos, ?_,(refill.south _).mp sw,(refill.north _).mp ne⟩
    cases down <;> exact (axes P Q σ).y_strict.lt_iff_gt.mp val
  · rintro ⟨i,j,hi,hv,sw,ne⟩
    refine ⟨((axes P Q σ).x i,(axes P Q σ).y (ρ i)),mem_graph.mpr ((axes P Q σ).decode_x ρ i),_,
      mem_graph.mpr ((axes P Q σ).decode_x ρ j),(axes P Q σ).x_strict hi,?_,(refill.south _).mpr sw,(refill.north _).mpr ne⟩
    cases down <;> exact (axes P Q σ).y_strict hv

theorem avoids_up_iff {ρ : Equiv.Perm (Fin (axes P Q σ).d)} (fit : (freeBoard P Q σ).Fits ρ) :
    ¬ Middle P Q false (graph ((axes P Q σ).decode ρ)) ↔ ρ = Equiv.refl _ := by
  rw [middle_coordinates P Q σ fit]
  constructor
  · intro h
    apply Board.mono_perm_eq_refl
    intro i j hij
    by_contra! rev
    have lt := lt_of_le_of_ne rev (fun e => hij.ne (ρ.injective e.symm))
    have hab : (((axes P Q σ).x i,(axes P Q σ).y (ρ i)) : Dot m) ≤ ((axes P Q σ).x j,(axes P Q σ).y (ρ j)) :=
      ⟨((axes P Q σ).x_strict hij).le,((axes P Q σ).y_strict lt).le⟩
    apply h
    exact ⟨i,j,hij,lt,by rw [inf_eq_left.mpr hab]; exact (fit i).1,
      by rw [sup_eq_right.mpr hab]; exact (fit j).2⟩
  · rintro rfl ⟨i,j,hij,hji,_,_⟩
    exact hij.not_gt hji

theorem crossing_corners {x u y v : Fin m} (hx : x ≤ u) (hy : v ≤ y) :
    (((x,y) : Dot m) ⊓ (u,v)) = (x,v) ∧ (((x,y) : Dot m) ⊔ (u,v)) = (u,y) :=
  ⟨Prod.ext (min_eq_left hx) (min_eq_right hy), Prod.ext (max_eq_right hx) (max_eq_left hy)⟩

theorem avoids_down_iff {ρ : Equiv.Perm (Fin (axes P Q σ).d)} (fit : (freeBoard P Q σ).Fits ρ) :
    ¬ Middle P Q true (graph ((axes P Q σ).decode ρ)) ↔ (freeBoard P Q σ).Terminal ρ := by
  rw [middle_coordinates P Q σ fit]
  constructor
  · intro h
    refine ⟨fit,?_⟩
    intro i j hij hv cell
    obtain ⟨e₁,e₂⟩ := crossing_corners ((axes P Q σ).x_strict hij).le ((axes P Q σ).y_strict hv).le
    exact h ⟨i,j,hij,hv,e₁ ▸ cell.1.1,e₂ ▸ cell.2.2⟩
  · rintro h ⟨i,j,hij,hv,sw,ne⟩
    change ρ i < ρ j at hv
    obtain ⟨e₁,e₂⟩ := crossing_corners ((axes P Q σ).x_strict hij).le ((axes P Q σ).y_strict hv).le
    rw [e₁] at sw
    rw [e₂] at ne
    have le : (((axes P Q σ).x i,(axes P Q σ).y (ρ j)) : Dot m) ≤ ((axes P Q σ).x j,(axes P Q σ).y (ρ i)) :=
      ⟨((axes P Q σ).x_strict hij).le,((axes P Q σ).y_strict hv).le⟩
    exact h.2 hij hv ⟨⟨sw,north_decreasing le ne⟩,⟨south_increasing le sw,ne⟩⟩

/-- Each exterior class has exactly one avoiding permutation for the increasing middle. -/
theorem unique_up_avoider :
    ∃! τ : Equiv.Perm (Fin m), exterior P Q (graph τ) = exterior P Q (graph σ) ∧
        ¬ Middle P Q false (graph τ) := by
  obtain ⟨ρ,fit⟩ := base_fits P Q σ
  have diag := (freeBoard P Q σ).diagonal_fits fit
  refine ⟨(axes P Q σ).decode (Equiv.refl _), ⟨decode_fiber P Q σ diag,(avoids_up_iff P Q σ diag).mpr rfl⟩, ?_⟩
  rintro τ ⟨ext,avoid⟩
  let e := fiberEquiv P Q σ
  let t := e ⟨τ,ext⟩
  have actual : (axes P Q σ).decode t.val = τ := congrArg Subtype.val (e.symm_apply_apply ⟨τ,ext⟩)
  have eq := (avoids_up_iff P Q σ t.property).mp (actual ▸ avoid)
  exact actual.symm.trans (congrArg (axes P Q σ).decode eq)

noncomputable def downAvoiderEquiv :
    {τ : Equiv.Perm (Fin m) // exterior P Q (graph τ) = exterior P Q (graph σ) ∧
      ¬ Middle P Q true (graph τ)} ≃ ↥(Board.terminals (freeBoard P Q σ)) := by
  let e := fiberEquiv P Q σ
  refine ⟨fun τ => ?_,fun t => ?_,?_,?_⟩
  · let r := e ⟨τ.val,τ.property.1⟩
    have eq : (axes P Q σ).decode r.val = τ.val := congrArg Subtype.val (e.symm_apply_apply _)
    exact ⟨r.val, Board.mem_terminals.mpr ((avoids_down_iff P Q σ r.property).mp (eq ▸ τ.property.2))⟩
  · have terminal := Board.mem_terminals.mp t.property
    exact ⟨(axes P Q σ).decode t.val,decode_fiber P Q σ terminal.1,(avoids_down_iff P Q σ terminal.1).mpr terminal⟩
  · intro τ
    apply Subtype.ext
    exact congrArg (fun v : {v // exterior P Q (graph v) = exterior P Q (graph σ)} => v.val)
      (e.symm_apply_apply ⟨τ.val,τ.property.1⟩)
  · intro t
    apply Subtype.ext
    have ht := Board.mem_terminals.mp t.property
    exact congrArg (fun v : {v // (freeBoard P Q σ).Fits v} => v.val) (e.apply_symm_apply ⟨t.val,ht.1⟩)

end LayerSwitch

namespace LayerSwitch

/-- The two missing corners and four necessary witnesses, in the original axes. -/
structure Critical {m : ℕ} (P Q : Finset (Dot m) → Prop) (σ : Equiv.Perm (Fin m)) where
  x : Fin 3 → Fin m
  y : Fin 3 → Fin m
  xpos : StrictMono x
  ypos : StrictAnti y
  dots : ∀ i, σ (x i) = y i
  lowerLeft : South P (graph σ) (x 0,y 1)
  lowerMiddle : South P (graph σ) (x 1,y 2)
  upperMiddle : North Q (graph σ) (x 1,y 0)
  upperRight : North Q (graph σ) (x 2,y 1)
  noLower : ¬ South P (graph σ) (x 0,y 2)
  noUpper : ¬ North Q (graph σ) (x 2,y 0)

namespace Critical
variable {m : ℕ} {P Q : Finset (Dot m) → Prop} {σ : Equiv.Perm (Fin m)} (C : Critical P Q σ)

theorem diagonal (i : Fin 3) : Eligible P Q (graph σ) (C.x i,C.y i) := by
  have x01 := (C.xpos (show (0:Fin 3)<1 by decide)).le
  have x12 := (C.xpos (show (1:Fin 3)<2 by decide)).le
  have y10 := (C.ypos (show (0:Fin 3)<1 by decide)).le
  have y21 := (C.ypos (show (1:Fin 3)<2 by decide)).le
  fin_cases i
  · exact ⟨south_increasing (a := (C.x 0,C.y 1)) ⟨le_rfl,y10⟩ C.lowerLeft,north_decreasing (b := (C.x 1,C.y 0)) ⟨x01,le_rfl⟩ C.upperMiddle⟩
  · exact ⟨south_increasing (a := (C.x 0,C.y 1)) ⟨x01,le_rfl⟩ C.lowerLeft,north_decreasing (b := (C.x 2,C.y 1)) ⟨x12,le_rfl⟩ C.upperRight⟩
  · exact ⟨south_increasing (a := (C.x 1,C.y 2)) ⟨x12,le_rfl⟩ C.lowerMiddle,north_decreasing (b := (C.x 2,C.y 1)) ⟨le_rfl,y21⟩ C.upperRight⟩

include C in
theorem three_free {p q : ℕ} (ps : ∀ w, P w → w.card=p) (qs : ∀ w, Q w → w.card=q)
    (length : m=p+q+5) : (freeCols P Q σ).card = 3 := by
  have f (i : Fin 3) : C.x i ∈ freeCols P Q σ := mem_freeCols.mpr (C.dots i ▸ C.diagonal i)
  have inj : Function.Injective (fun i : Fin 3 => (⟨C.x i,f i⟩ : ↥(freeCols P Q σ))) :=
    fun _ _ e => C.xpos.injective (congrArg Subtype.val e)
  have low := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_fin,Fintype.card_coe] at low
  have cr := crossing_corners ((C.xpos (show (0:Fin 3)<2 by decide)).le)
    ((C.ypos (show (0:Fin 3)<2 by decide)).le)
  have high := interior_le_three ps qs (by simpa using length)
    (C.diagonal 0) (C.diagonal 2) (C.diagonal 0) (C.diagonal 2)
    (cr.1 ▸ C.noLower) (cr.2 ▸ C.noUpper)
  exact le_antisymm ((free_card P Q σ).trans_le high) low

end Critical

namespace Board

def Exceptional {d : ℕ} (B : Board d) : Prop :=
  ∃ h : 3=d, let k := Fin.cast h
    ¬ B.south (k 0) (k 2) ∧ ¬ B.north (k 2) (k 0) ∧
    B.south (k 0) (k 1) ∧ B.south (k 1) (k 2) ∧
    B.north (k 1) (k 0) ∧ B.north (k 2) (k 1)

theorem exceptional_three (B : Board 3) {p : Equiv.Perm (Fin 3)} (hp : B.Fits p) :
    B.Exceptional ↔ ¬ B.south 0 2 ∧ ¬ B.north 2 0 ∧ B.Fits leftExchange ∧ B.Fits rightExchange := by
  have diag := B.diagonal_fits hp
  constructor
  · rintro ⟨h,sw,ne,sl,sm,nm,nr⟩
    refine ⟨sw,ne,?_,?_⟩
    · intro i
      fin_cases i
      · exact ⟨sl,B.north_extend (by decide : (0:Fin 3)≤1) (by decide : (0:Fin 3)≤1) nm⟩
      · exact ⟨B.south_extend (by decide : (0:Fin 3)≤1) (by decide : (0:Fin 3)≤1) sl,nm⟩
      · exact diag 2
    · intro i
      fin_cases i
      · exact diag 0
      · exact ⟨sm,B.north_extend (by decide : (1:Fin 3)≤2) (by decide : (1:Fin 3)≤2) nr⟩
      · exact ⟨B.south_extend (by decide : (1:Fin 3)≤2) (by decide : (1:Fin 3)≤2) sm,nr⟩
  · rintro ⟨sw,ne,fl,fr⟩
    exact ⟨rfl, sw,ne,(fl 0).1,(fr 1).1,(fl 1).2,(fr 2).2⟩

/-- The witness budget implies that every exterior has either one or two terminal matchings. -/
theorem terminal_formula {d : ℕ} (B : Board d) {p : Equiv.Perm (Fin d)} (hp : B.Fits p)
    (budget : (∃ i j, ¬ B.south i j) → (∃ i j, ¬ B.north i j) → d ≤ 3) :
    (terminals B).card = (by classical exact if B.Exceptional then 2 else 1) := by
  classical
  by_cases sw : ∀ i j, B.south i j
  · have ex : ¬ B.Exceptional := fun ⟨h,c⟩ => c.1 (sw _ _)
    rw [if_neg ex]; exact terminal_card_one hp (fun {_ _} ha hb => B.terminal_unique_south ha hb sw)
  by_cases ne : ∀ i j, B.north i j
  · have ex : ¬ B.Exceptional := fun ⟨h,c⟩ => c.2.1 (ne _ _)
    rw [if_neg ex]; exact terminal_card_one hp (fun {_ _} ha hb => B.terminal_unique_north ha hb ne)
  push Not at sw ne
  have bounded := budget sw ne
  by_cases small : d ≤ 2
  · have ex : ¬ B.Exceptional := fun ⟨h,_⟩ => by omega
    rw [if_neg ex]; exact terminal_card_one hp (fun {_ _} ha hb => small_terminal_unique small ha hb)
  have size : d=3 := by omega
  subst d
  obtain ⟨i,j,sw⟩ := sw
  obtain ⟨k,l,ne⟩ := ne
  have bsw : ¬ B.south 0 2 := fun yes => sw (B.south_extend (by omega) (by omega) yes)
  have bne : ¬ B.north 2 0 := fun yes => ne (B.north_extend (by omega) (by omega) yes)
  rw [terminal_count_three hp bsw bne,exceptional_three B hp]
  simp [bsw,bne]

end Board

variable {m : ℕ} (P Q : Finset (Dot m) → Prop) (σ : Equiv.Perm (Fin m))

theorem base_diagonal (avoid : ¬ Middle P Q false (graph σ)) (i : Fin (axes P Q σ).d) :
    σ ((axes P Q σ).x i) = (axes P Q σ).y i := by
  have agree : (axes P Q σ).Agrees σ := fun _ _ => rfl
  let t := (axes P Q σ).encode σ agree
  have fit : (freeBoard P Q σ).Fits t := (fits_encode P Q σ σ agree).mpr fun _ hi => mem_freeCols.mp hi
  have eq : (axes P Q σ).decode t = σ := congrArg (fun v : {v // (axes P Q σ).Agrees v} => v.val)
    ((axes P Q σ).matchingEquiv.left_inv ⟨σ,agree⟩)
  have idt := (avoids_up_iff P Q σ fit).mp (by rw [eq]; exact avoid)
  exact ((axes P Q σ).value_encode σ agree i).symm.trans (by change (axes P Q σ).y (t i) = _; rw [idt]; rfl)

theorem critical_of_exceptional (avoid : ¬ Middle P Q false (graph σ)) (ex : (freeBoard P Q σ).Exceptional) :
    Nonempty (Critical P Q σ) := by
  obtain ⟨h,sw,ne,sl,sm,nm,nr⟩ := ex
  let k := Fin.cast h
  have mono : StrictMono k := fun _ _ hi => hi
  exact ⟨⟨(axes P Q σ).x ∘ k,(axes P Q σ).y ∘ k,(axes P Q σ).x_strict.comp mono,(axes P Q σ).y_strict.comp_strictMono mono,
    fun i => base_diagonal P Q σ avoid (k i),sl,sm,nm,nr,sw,ne⟩⟩

theorem exceptional_of_critical {p q : ℕ} (ps : ∀ w, P w → w.card=p) (qs : ∀ w, Q w → w.card=q)
    (length : m=p+q+5) (C : Critical P Q σ) : (freeBoard P Q σ).Exceptional := by
  have e : 3=(axes P Q σ).d := (C.three_free ps qs length).symm
  let k := Fin.cast e
  have colmem (i) : C.x i ∈ (axes P Q σ).cols := mem_freeCols.mpr (C.dots i ▸ C.diagonal i)
  have rowmem (i) : C.y i ∈ (axes P Q σ).rows := Finset.mem_image.mpr ⟨C.x i,colmem i,C.dots i⟩
  let col (i : Fin 3) : (axes P Q σ).cols := ⟨C.x i,colmem i⟩
  let row (i : Fin 3) : (axes P Q σ).rows := ⟨C.y i,rowmem i⟩
  have colpos (i) : (axes P Q σ).x (k i) = C.x i := by
    let v : Fin 3 → Fin 3 := fun t => Fin.cast e.symm ((axes P Q σ).colEquiv.symm (col t))
    have inc : StrictMono v := by
      intro a b h
      change (axes P Q σ).colEquiv.symm (col a) < (axes P Q σ).colEquiv.symm (col b)
      apply ((axes P Q σ).cols.orderIsoOfFin rfl).symm.strictMono
      exact C.xpos h
    have vi := congrFun inc.eq_id i
    have eq : (axes P Q σ).colEquiv.symm (col i) = k i := Fin.ext (congrArg (fun z : Fin 3 => z.val) vi)
    rw [← eq]
    exact congrArg Subtype.val ((axes P Q σ).colEquiv.apply_symm_apply (col i))
  have rowpos (i) : (axes P Q σ).y (k i) = C.y i := by
    let v : Fin 3 → Fin 3 := fun t => Fin.cast e.symm ((axes P Q σ).rowEquiv.symm (row t))
    have inc : StrictMono v := by
      intro a b h
      have lt := C.ypos h
      change (axes P Q σ).rowEquiv.symm (row a) < (axes P Q σ).rowEquiv.symm (row b)
      apply (axes P Q σ).y_strict.lt_iff_gt.mp
      simpa [Coordinates.y,row] using lt
    have vi := congrFun inc.eq_id i
    have eq : (axes P Q σ).rowEquiv.symm (row i) = k i := Fin.ext (congrArg (fun z : Fin 3 => z.val) vi)
    rw [← eq]
    exact congrArg Subtype.val ((axes P Q σ).rowEquiv.apply_symm_apply (row i))
  refine ⟨e,?_⟩
  change ¬ South P (graph σ) ((axes P Q σ).x (k 0),(axes P Q σ).y (k 2)) ∧
    ¬ North Q (graph σ) ((axes P Q σ).x (k 2),(axes P Q σ).y (k 0)) ∧
    South P (graph σ) ((axes P Q σ).x (k 0),(axes P Q σ).y (k 1)) ∧
    South P (graph σ) ((axes P Q σ).x (k 1),(axes P Q σ).y (k 2)) ∧
    North Q (graph σ) ((axes P Q σ).x (k 1),(axes P Q σ).y (k 0)) ∧
    North Q (graph σ) ((axes P Q σ).x (k 2),(axes P Q σ).y (k 1))
  simpa only [colpos,rowpos] using And.intro C.noLower
    ⟨C.noUpper,C.lowerLeft,C.lowerMiddle,C.upperMiddle,C.upperRight⟩

end LayerSwitch

namespace LayerSwitch

theorem graph_fst_inj {m : ℕ} {σ : Equiv.Perm (Fin m)} {w : Finset (Dot m)}
    (hw : w ⊆ graph σ) : Set.InjOn Prod.fst (w : Set (Dot m)) := by
  intro a ha b hb eq
  exact Prod.ext eq ((mem_graph.mp (hw ha)).symm.trans ((congrArg σ eq).trans (mem_graph.mp (hw hb))))

theorem graph_snd_inj {m : ℕ} {σ : Equiv.Perm (Fin m)} {w : Finset (Dot m)}
    (hw : w ⊆ graph σ) : Set.InjOn Prod.snd (w : Set (Dot m)) := by
  intro a ha b hb eq
  exact Prod.ext (σ.injective ((mem_graph.mp (hw ha)).trans (eq.trans (mem_graph.mp (hw hb)).symm))) eq

theorem cardinal_below {m : ℕ} {w : Finset (Dot m)} (f : Dot m → Fin m)
    (inj : Set.InjOn f (w : Set (Dot m))) {x : Fin m} (bounds : ∀ z ∈ w, f z < x) :
    w.card ≤ x.val := by
  let incl (z : w) : Fin x.val := ⟨(f z.val).val, bounds z.val z.property⟩
  have one : Function.Injective incl := fun a b e =>
    Subtype.ext (inj a.property b.property (Fin.ext (congrArg (fun z : Fin x.val => z.val) e)))
  simpa using Fintype.card_le_of_injective incl one

theorem cardinal_above {m : ℕ} {w : Finset (Dot m)} (f : Dot m → Fin m)
    (inj : Set.InjOn f (w : Set (Dot m))) {x : Fin m} (bounds : ∀ z ∈ w, x < f z) :
    x.val + w.card < m := by
  have rev := cardinal_below (fun z => (f z).rev)
    (fun _ ha _ hb eq => inj ha hb (Fin.rev_injective eq))
    (x := x.rev) (fun z hz => Fin.rev_strictAnti (bounds z hz))
  change w.card ≤ m - (x.val + 1) at rev
  have := x.isLt
  omega

theorem South.room {m p : ℕ} {P : Finset (Dot m) → Prop} {σ : Equiv.Perm (Fin m)}
    (size : ∀ w, P w → w.card=p) {x y : Fin m} (h : South P (graph σ) (x,y)) :
    p ≤ x.val ∧ p ≤ y.val := by
  obtain ⟨w,hw,hp,lt⟩ := h
  rw [← size w hp]
  exact ⟨cardinal_below Prod.fst (graph_fst_inj hw) (fun a ha => (lt a ha).1),
    cardinal_below Prod.snd (graph_snd_inj hw) (fun a ha => (lt a ha).2)⟩

theorem North.room {m q : ℕ} {Q : Finset (Dot m) → Prop} {σ : Equiv.Perm (Fin m)}
    (size : ∀ w, Q w → w.card=q) {x y : Fin m} (h : North Q (graph σ) (x,y)) :
    x.val + q < m ∧ y.val + q < m := by
  obtain ⟨w,hw,hq,lt⟩ := h
  rw [← size w hq]
  exact ⟨cardinal_above Prod.fst (graph_fst_inj hw) (fun a ha => (lt a ha).1),
    cardinal_above Prod.snd (graph_snd_inj hw) (fun a ha => (lt a ha).2)⟩

/-- Losing an already available southwest witness forces a point in the intervening columns. -/
theorem lower_column_gap {m : ℕ} {P : Finset (Dot m) → Prop} {σ : Equiv.Perm (Fin m)}
    {a b v : Fin m} (dot : v ≤ σ a) (yes : South P (graph σ) (b,v))
    (no : ¬ South P (graph σ) (a,v)) : a.val+1 < b.val := by
  by_contra! adjacent
  obtain ⟨w,hw,hp,h⟩ := yes
  apply no
  refine ⟨w,hw,hp,fun z hz => ⟨?_,(h z hz).2⟩⟩
  have lt : z.1.val < b.val := (h z hz).1
  have diff : z.1 ≠ a := by
    intro eq
    have bad : v ≤ z.2 := (mem_graph.mp (hw hz)) ▸ eq.symm ▸ dot
    exact (h z hz).2.not_ge bad
  change z.1.val < a.val
  omega

theorem lower_row_gap {m : ℕ} {P : Finset (Dot m) → Prop} {σ : Equiv.Perm (Fin m)}
    {a b u t : Fin m} (dot : σ t = a) (ut : u ≤ t) (yes : South P (graph σ) (u,b))
    (no : ¬ South P (graph σ) (u,a)) : a.val+1 < b.val := by
  by_contra! adjacent
  obtain ⟨w,hw,hp,h⟩ := yes
  apply no
  refine ⟨w,hw,hp,fun z hz => ⟨(h z hz).1,?_⟩⟩
  have lt : z.2.val < b.val := (h z hz).2
  have diff : z.2 ≠ a := by
    intro eq
    have zi := σ.injective ((mem_graph.mp (hw hz)).trans (eq.trans dot.symm))
    exact (h z hz).1.not_ge (zi ▸ ut)
  change z.2.val < a.val
  omega

theorem upper_column_gap {m : ℕ} {Q : Finset (Dot m) → Prop} {σ : Equiv.Perm (Fin m)}
    {a b v : Fin m} (dot : σ b ≤ v) (yes : North Q (graph σ) (a,v))
    (no : ¬ North Q (graph σ) (b,v)) : a.val+1 < b.val := by
  by_contra! adjacent
  obtain ⟨w,hw,hq,h⟩ := yes
  apply no
  refine ⟨w,hw,hq,fun z hz => ⟨?_,(h z hz).2⟩⟩
  have lt : a.val < z.1.val := (h z hz).1
  have diff : z.1 ≠ b := by
    intro eq
    have bad : z.2 ≤ v := (mem_graph.mp (hw hz)) ▸ eq.symm ▸ dot
    exact (h z hz).2.not_ge bad
  change b.val < z.1.val
  omega

theorem upper_row_gap {m : ℕ} {Q : Finset (Dot m) → Prop} {σ : Equiv.Perm (Fin m)}
    {a b u t : Fin m} (dot : σ t = b) (tu : t ≤ u) (yes : North Q (graph σ) (u,a))
    (no : ¬ North Q (graph σ) (u,b)) : a.val+1 < b.val := by
  by_contra! adjacent
  obtain ⟨w,hw,hq,h⟩ := yes
  apply no
  refine ⟨w,hw,hq,fun z hz => ⟨(h z hz).1,?_⟩⟩
  have lt : a.val < z.2.val := (h z hz).2
  have diff : z.2 ≠ b := by
    intro eq
    have zi := σ.injective ((mem_graph.mp (hw hz)).trans (eq.trans dot.symm))
    exact (h z hz).1.not_ge (zi ▸ tu)
  change b.val < z.2.val
  omega

namespace Critical
variable {m : ℕ} {P Q : Finset (Dot m) → Prop} {σ : Equiv.Perm (Fin m)} (C : Critical P Q σ)

theorem frame {p q : ℕ} (ps : ∀ w, P w → w.card=p) (qs : ∀ w, Q w → w.card=q)
    (length : m=p+q+5) :
    (C.x 0).val = p ∧ (C.x 1).val = p+2 ∧ (C.x 2).val = p+4 ∧
    (C.y 2).val = p ∧ (C.y 1).val = p+2 ∧ (C.y 0).val = p+4 := by
  have x02 := C.xpos (show (0:Fin 3)<2 by decide)
  have y20 := C.ypos (show (0:Fin 3)<2 by decide)
  have xl := (South.room ps C.lowerLeft).1
  have yl := (South.room ps C.lowerMiddle).2
  have xu := (North.room qs C.upperRight).1
  have yu := (North.room qs C.upperMiddle).2
  have x01 := lower_column_gap (σ := σ) (a := C.x 0) (by rw [C.dots]; exact y20.le) C.lowerMiddle C.noLower
  have x12 := upper_column_gap (σ := σ) (b := C.x 2) (by rw [C.dots]; exact y20.le) C.upperMiddle C.noUpper
  have y21 := lower_row_gap (C.dots 2) x02.le C.lowerLeft C.noLower
  have y10 := upper_row_gap (C.dots 0) x02.le C.upperRight C.noUpper
  omega

end Critical
end LayerSwitch

namespace LayerSwitch

def word {m k : ℕ} (α : Equiv.Perm (Fin k)) (w : Finset (Dot m)) : Prop :=
  HasType (fun i => (α i).val) w

theorem word_length {m k : ℕ} (α : Equiv.Perm (Fin k)) (w : Finset (Dot m)) :
    word α w → w.card=k := HasType.size

def Ordered {p : ℕ} (α : Equiv.Perm (Fin p)) (v : Fin p → ℕ) : Prop :=
  ∀ i j, α i < α j ↔ v i < v j

theorem quadrant_word {m k : ℕ} (r : Dot m → Dot m → Prop) (α : Equiv.Perm (Fin k))
    (σ : Equiv.Perm (Fin m)) (c : Dot m) :
    Under r (word α) (graph σ) c ↔ ∃ f : Fin k → Fin m, StrictMono f ∧
      Ordered α (fun i => (σ (f i)).val) ∧ ∀ i, r (f i,σ (f i)) c := by
  constructor
  · rintro ⟨_,hw,⟨a,mono,ord,rfl⟩,zone⟩
    have mem (i) : a i ∈ Finset.univ.image a := Finset.mem_image_of_mem a (Finset.mem_univ i)
    have eq (i) : σ (a i).1 = (a i).2 := mem_graph.mp (hw (mem i))
    refine ⟨_,mono,fun i j => ?_,fun i => ?_⟩
    · change ((α i).val < (α j).val ↔ σ (a i).1 < σ (a j).1)
      rw [eq,eq]
      exact ord i j
    · simpa only [eq,Prod.mk.eta] using zone (a i) (mem i)
  · rintro ⟨f,mono,ord,zone⟩
    let a : Fin k → Dot m := fun i => (f i,σ (f i))
    refine ⟨Finset.univ.image a,?_,⟨a,mono,ord,rfl⟩,?_⟩
    · intro v hv
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
      exact mem_graph.mpr rfl
    · intro v hv
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
      exact zone i

theorem empty_quadrant {m : ℕ} (r : Dot m → Dot m → Prop) (α : Equiv.Perm (Fin 0))
    (σ : Equiv.Perm (Fin m)) (c : Dot m) : Under r (word α) (graph σ) c :=
  (quadrant_word r α σ c).mpr ⟨Fin.elim0,fun {i} => i.elim0,fun i => i.elim0,fun i => i.elim0⟩

/-- The order type and the ambient interval determine all the ranks when the sizes agree. -/
theorem complete_interval {k : ℕ} (α : Equiv.Perm (Fin k)) (f : Fin k → ℕ) (ord : Ordered α f)
    (lo : ℕ) (bound : ∀ i, lo ≤ f i ∧ f i < lo+k) (i : Fin k) : f i = lo + (α i).val := by
  let rank (j : Fin k) : Fin k := ⟨f (α.symm j) - lo,by have := bound (α.symm j); omega⟩
  have inc : StrictMono rank := by
    intro a b hab
    have lt : f (α.symm a) < f (α.symm b) := (ord _ _).mp (by simpa using hab)
    have := bound (α.symm a)
    change f (α.symm a)-lo < f (α.symm b)-lo
    omega
  have v := congrArg (fun j : Fin k => j.val) (congrFun inc.eq_id (α i))
  change f (α.symm (α i)) - lo = (α i).val at v
  rw [α.symm_apply_apply] at v
  have := bound i
  omega

theorem complete_common {k : ℕ} (α : Equiv.Perm (Fin k)) {f g : Fin k → ℕ}
    (of' : Ordered α f) (og : Ordered α g) (s : Finset ℕ) (size : s.card=k)
    (hf : ∀ i, f i ∈ s) (hg : ∀ i,g i ∈ s) : f = g := by
  have sorts (w : Fin k → ℕ) (ord : Ordered α w) (mem : ∀ i,w i ∈ s) :
      (fun j => w (α.symm j)) = s.orderEmbOfFin size := by
    apply Finset.orderEmbOfFin_unique size (fun j => mem (α.symm j))
    intro i j hij
    exact (ord _ _).mp (by simpa using hij)
  have eq := (sorts f of' hf).trans (sorts g og hg).symm
  funext i
  simpa using congrFun eq (α i)

/-- The natural-coordinate extension fixes positions outside the finite diagram. -/
def value {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : ℕ) : ℕ :=
  if h : i < m then (σ ⟨i,h⟩).val else i

@[simp] theorem value_fin {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    value σ i.val = (σ i).val := by simp [value]

theorem value_injective {m : ℕ} (σ : Equiv.Perm (Fin m)) : Function.Injective (value σ) := by
  intro a b eq
  by_cases ha : a < m <;> by_cases hb : b < m
  · simp only [value,dif_pos ha,dif_pos hb] at eq
    exact congrArg Fin.val (σ.injective (Fin.ext eq))
  · simp only [value,dif_pos ha,dif_neg hb] at eq
    have := (σ ⟨a,ha⟩).isLt
    omega
  · simp only [value,dif_neg ha,dif_pos hb] at eq
    have := (σ ⟨b,hb⟩).isLt
    omega
  · simpa [value,ha,hb] using eq

theorem pos_interval {m k : ℕ} {f : Fin k → Fin m} (hf : StrictMono f) (lo : ℕ)
    (h : ∀ i, lo ≤ (f i).val ∧ (f i).val < lo+k) (i : Fin k) : (f i).val = lo+i.val :=
  complete_interval (Equiv.refl _) (fun i => (f i).val) (fun _ _ => hf.lt_iff_lt.symm) lo h i

end LayerSwitch

namespace LayerSwitch

abbrev Avoiders {m : ℕ} (P Q : Finset (Dot m) → Prop) (down : Bool) :=
  {σ : Equiv.Perm (Fin m) // ¬ Middle P Q down (graph σ)}

abbrev Containing {m : ℕ} (P Q : Finset (Dot m) → Prop) (down : Bool) :=
  {σ : Equiv.Perm (Fin m) // Middle P Q down (graph σ)}

variable {m : ℕ} (P Q : Finset (Dot m) → Prop)

noncomputable def canonical (σ : Equiv.Perm (Fin m)) : Avoiders P Q false :=
  let h := (unique_up_avoider P Q σ).exists.choose_spec
  ⟨_, h.2⟩

theorem canonical_exterior (σ : Equiv.Perm (Fin m)) :
    exterior P Q (graph (canonical P Q σ).val) = exterior P Q (graph σ) :=
  (unique_up_avoider P Q σ).exists.choose_spec.1

theorem canonical_eq_iff (σ : Equiv.Perm (Fin m)) (u : Avoiders P Q false) :
    canonical P Q σ = u ↔ exterior P Q (graph σ) = exterior P Q (graph u.val) := by
  constructor
  · intro h
    rw [← canonical_exterior P Q σ,h]
  · intro h
    apply Subtype.ext
    exact (unique_up_avoider P Q u.val).unique
      ⟨(canonical_exterior P Q σ).trans h,(canonical P Q σ).property⟩ ⟨rfl,u.property⟩

noncomputable def fiberAt (u : Avoiders P Q false) :
    {v : Avoiders P Q true // canonical P Q v.val = u} ≃
    {σ : Equiv.Perm (Fin m) // exterior P Q (graph σ) = exterior P Q (graph u.val) ∧
      ¬ Middle P Q true (graph σ)} where
  toFun v := ⟨v.val.val,(canonical_eq_iff P Q _ u).mp v.property,v.val.property⟩
  invFun v := ⟨⟨v.val,v.property.2⟩,(canonical_eq_iff P Q _ u).mpr v.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem critical_avoids {p q : ℕ} (ps : ∀ w, P w → w.card=p) (qs : ∀ w, Q w → w.card=q)
    (length : m=p+q+5) {σ : Equiv.Perm (Fin m)} (C : Critical P Q σ) :
    ¬ Middle P Q false (graph σ) := by
  classical
  have sub : Finset.univ.image C.x ⊆ freeCols P Q σ := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact mem_freeCols.mpr (C.dots i ▸ C.diagonal i)
  have eq := Finset.eq_of_subset_of_card_le sub (by
    rw [Finset.card_image_of_injective _ C.xpos.injective, C.three_free ps qs length]
    simp)
  rintro ⟨a,ha,b,hb,lt,v,sw,ne⟩
  obtain ⟨ea,eb⟩ := corners_eligible sw ne
  have locate {z : Dot m} (h : z ∈ graph σ) (e : Eligible P Q (graph σ) z) :
      ∃ i, z = (C.x i,C.y i) := by
    have val := mem_graph.mp h
    have col : z.1 ∈ freeCols P Q σ := mem_freeCols.mpr (by simpa [val] using e)
    rw [← eq] at col
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp col
    exact ⟨i,Prod.ext hi.symm (val.symm.trans ((congrArg σ hi.symm).trans (C.dots i)))⟩
  obtain ⟨i,rfl⟩ := locate ha ea
  obtain ⟨j,rfl⟩ := locate hb eb
  exact (C.ypos (C.xpos.lt_iff_lt.mp lt)).not_gt v

/-- Exact counting identity. The correction is the number of exceptional diagrams. -/
theorem switch_count {p q : ℕ} (ps : ∀ w, P w → w.card=p) (qs : ∀ w, Q w → w.card=q)
    (length : m=p+q+5) :
    Nat.card (Containing P Q true) +
      Nat.card {σ : Equiv.Perm (Fin m) // Nonempty (Critical P Q σ)} =
    Nat.card (Containing P Q false) := by
  classical
  let U := Avoiders P Q false
  let V := Avoiders P Q true
  let f : V → U := fun v => canonical P Q v.val
  let excess (u : U) := Nonempty (Critical P Q u.val)
  have count (u : U) :
      Nat.card {v : V // f v = u} = 1 + (if excess u then 1 else 0) := by
    let B := (axes P Q u.val).board P Q
    have equiv := (fiberAt P Q u).trans (downAvoiderEquiv P Q u.val)
    rw [Nat.card_congr equiv,Nat.card_eq_fintype_card,Fintype.card_coe]
    obtain ⟨ρ,fit⟩ := base_fits P Q u.val
    have val := B.terminal_formula fit (blocked_board_small P Q u.val ps qs length)
    have iff : B.Exceptional ↔ excess u :=
      ⟨critical_of_exceptional P Q _ u.property,fun ⟨C⟩ => exceptional_of_critical P Q _ ps qs length C⟩
    change (Board.terminals B).card = _
    rw [val,iff]
    split <;> rfl
  have total : Nat.card V = Nat.card U + Nat.card {u : U // excess u} := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
    simp only [count,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
      Finset.sum_boole,Nat.card_eq_fintype_card,Fintype.card_subtype,Nat.cast_id]
  let e : {u : U // excess u} ≃ {σ : Equiv.Perm (Fin m) // Nonempty (Critical P Q σ)} :=
    { toFun := fun u => ⟨u.val.val,u.property⟩
      invFun := fun v => ⟨⟨v.val,critical_avoids P Q ps qs length v.property.some⟩,v.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e] at total
  have partition (b : Bool) :
      Nat.card (Containing P Q b) + Nat.card (Avoiders P Q b) = Nat.card (Equiv.Perm (Fin m)) := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl (fun σ : Equiv.Perm (Fin m) => Middle P Q b (graph σ)))
  have up := partition false
  have down := partition true
  change Nat.card (Avoiders P Q true) = Nat.card (Avoiders P Q false) + _ at total
  omega

end LayerSwitch

namespace LayerSwitch.Critical

variable {m p q : ℕ} {α : Equiv.Perm (Fin p)} {β : Equiv.Perm (Fin q)} {σ : Equiv.Perm (Fin m)}
    (C : Critical (word α) (word β) σ) (len : m=p+q+5)

include C len

theorem middle_values :
    value σ p = p+4 ∧ value σ (p+2) = p+2 ∧ value σ (p+4) = p := by
  obtain ⟨x0,x1,x2,y2,y1,y0⟩ := C.frame (word_length α) (word_length β) len
  have vi (i) : value σ (C.x i).val = (C.y i).val := by rw [value_fin,C.dots]
  exact ⟨by simpa only [x0,y0] using vi 0, by simpa only [x1,y1] using vi 1,
    by simpa only [x2,y2] using vi 2⟩

theorem prefix_values :
    Ordered α (fun i => value σ i.val) ∧ ∀ i : Fin p, value σ i.val < p+2 := by
  obtain ⟨x0,_,_,_,y1,_⟩ := C.frame (word_length α) (word_length β) len
  obtain ⟨f,hf,ord,zone⟩ := (quadrant_word Below α σ _).mp C.lowerLeft
  have pos (i) : (f i).val = i.val := by
    apply (zero_add i.val) ▸ pos_interval hf 0 ?_ i
    exact fun j => ⟨Nat.zero_le _,by rw [zero_add,← x0]; exact (zone j).1⟩
  have val (i) : value σ i.val = (σ (f i)).val := by rw [← pos i,value_fin]
  exact ⟨fun i j => by simpa only [val] using ord i j, fun i => by
    rw [val,←y1]; exact (zone i).2⟩

theorem suffix_values :
    Ordered β (fun i => value σ (p+5+i.val)) ∧
      ∀ i : Fin q, p+2 < value σ (p+5+i.val) ∧ value σ (p+5+i.val) < p+5+q := by
  obtain ⟨_,_,x2,_,y1,_⟩ := C.frame (word_length α) (word_length β) len
  obtain ⟨f,hf,ord,zone⟩ := (quadrant_word (fun a b => Below b a) β σ _).mp C.upperRight
  have pos (i) : (f i).val = p+5+i.val := by
    apply pos_interval hf (p+5) _ i
    intro j
    have lb : (C.x 2).val < (f j).val := (zone j).1
    have ub := (f j).isLt
    omega
  have val (i) : value σ (p+5+i.val) = (σ (f i)).val := by rw [← pos i,value_fin]
  exact ⟨fun i j => by simpa only [val] using ord i j, fun i => by
    rw [val,←y1]
    have lb : (C.y 1).val < (σ (f i)).val := (zone i).2
    have ub := (σ (f i)).isLt
    omega⟩

theorem low_bridge (hp : 0 < p) :
    value σ (p+1) = (α ⟨p-1,by omega⟩).val := by
  obtain ⟨x0,x1,_,y2,_,y0⟩ := C.frame (word_length α) (word_length β) len
  obtain ⟨f,hf,ord,zone⟩ := (quadrant_word Below α σ _).mp C.lowerMiddle
  let last : Fin p := ⟨p-1,by omega⟩
  have low (i) : (σ (f i)).val < p := by rw [← y2]; exact (zone i).2
  have row (i) : (σ (f i)).val = (α i).val := by
    simpa using complete_interval α (fun j => (σ (f j)).val) ord 0 (fun j => ⟨Nat.zero_le _,by simpa using low j⟩) i
  have imax (i : Fin p) : i ≤ last := by change i.val ≤ p-1; have := i.isLt; omega
  have col : (f last).val = p+1 := by
    by_contra bad
    have last_lt : (f last).val < (C.x 1).val := (zone last).1
    apply C.noLower
    apply (quadrant_word Below α σ _).mpr
    refine ⟨f,hf,ord,fun i => ⟨?_,(zone i).2⟩⟩
    have le : (f i).val ≤ (f last).val := hf.monotone (imax i)
    have diff : f i ≠ C.x 0 := by
      intro eq
      have high := congrArg Fin.val ((congrArg σ eq).trans (C.dots 0))
      have := low i
      omega
    change (f i).val < (C.x 0).val
    omega
  change value σ (p+1) = (α last).val
  rw [← col,value_fin,row]

theorem high_bridge (hq : 0 < q) :
    value σ (p+3) = p+5+(β ⟨0,hq⟩).val := by
  obtain ⟨_,x1,x2,y2,_,y0⟩ := C.frame (word_length α) (word_length β) len
  obtain ⟨f,hf,ord,zone⟩ := (quadrant_word (fun a b => Below b a) β σ _).mp C.upperMiddle
  let first : Fin q := ⟨0,hq⟩
  have high (i) : p+5 ≤ (σ (f i)).val := by
    have lt : (C.y 0).val < (σ (f i)).val := (zone i).2
    omega
  have row (i) : (σ (f i)).val = p+5+(β i).val := by
    apply complete_interval β (fun j => (σ (f j)).val) ord (p+5) _ i
    exact fun j => ⟨high j,by have := (σ (f j)).isLt; omega⟩
  have col : (f first).val = p+3 := by
    by_contra bad
    have first_lt : (C.x 1).val < (f first).val := (zone first).1
    apply C.noUpper
    apply (quadrant_word (fun a b => Below b a) β σ _).mpr
    refine ⟨f,hf,ord,fun i => ⟨?_,(zone i).2⟩⟩
    have le : (f first).val ≤ (f i).val := hf.monotone (show first ≤ i from Nat.zero_le _)
    have diff : f i ≠ C.x 2 := by
      intro eq
      have low := congrArg Fin.val ((congrArg σ eq).trans (C.dots 2))
      have := high i
      omega
    change (C.x 2).val < (f i).val
    omega
  change value σ (p+3) = p+5+(β first).val
  rw [← col,value_fin,row]

end LayerSwitch.Critical

namespace LayerSwitch
namespace Critical

private def prefixSpectrum (p hole : ℕ) : Finset ℕ :=
  insert (p+1) ((Finset.range p).erase hole)

private def suffixSpectrum (p q hole : ℕ) : Finset ℕ :=
  insert (p+3) ((Finset.Ico (p+5) (p+5+q)).erase hole)

private theorem prefixSpectrum_card {p hole : ℕ} (h : hole < p) : (prefixSpectrum p hole).card = p := by
  have fresh : p+1 ∉ (Finset.range p).erase hole := by simp
  rw [prefixSpectrum,Finset.card_insert_of_notMem fresh,Finset.card_erase_of_mem (Finset.mem_range.mpr h),Finset.card_range]
  omega

private theorem suffixSpectrum_card {p q hole : ℕ} (h : hole ∈ Finset.Ico (p+5) (p+5+q)) :
    (suffixSpectrum p q hole).card = q := by
  have fresh : p+3 ∉ (Finset.Ico (p+5) (p+5+q)).erase hole := by simp [Finset.mem_Ico]
  rw [suffixSpectrum,Finset.card_insert_of_notMem fresh,Finset.card_erase_of_mem h,Nat.card_Ico]
  have := Finset.mem_Ico.mp h
  omega

variable {m p q : ℕ} {α : Equiv.Perm (Fin p)} {β : Equiv.Perm (Fin q)} {σ : Equiv.Perm (Fin m)}
    (C : Critical (word α) (word β) σ) (len : m=p+q+5)
include C len

private theorem prefix_mem (hp : 0<p) (i : Fin p) :
    value σ i.val ∈ prefixSpectrum p (α ⟨p-1,by omega⟩).val := by
  have bound := (C.prefix_values len).2 i
  have low := C.low_bridge len hp
  obtain ⟨_,_,right⟩ := C.middle_values len
  have neq (u) (h : i.val ≠ u) : value σ i.val ≠ value σ u := (value_injective σ).ne h
  have hole := neq (p+1) (by have := i.isLt; omega)
  have far := neq (p+4) (by have := i.isLt; omega)
  rw [low] at hole
  rw [right] at far
  by_cases last : value σ i.val = p+1
  · exact Finset.mem_insert.mpr (Or.inl last)
  · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hole,Finset.mem_range.mpr (by omega)⟩))

private theorem suffix_mem (hq : 0<q) (i : Fin q) :
    value σ (p+5+i.val) ∈ suffixSpectrum p q (p+5+(β ⟨0,hq⟩).val) := by
  obtain ⟨lb,ub⟩ := (C.suffix_values len).2 i
  have high := C.high_bridge len hq
  obtain ⟨left,_,_⟩ := C.middle_values len
  have neq (u) (h : p+5+i.val ≠ u) : value σ (p+5+i.val) ≠ value σ u := (value_injective σ).ne h
  have hole := neq (p+3) (by omega)
  have far := neq p (by omega)
  rw [high] at hole
  rw [left] at far
  by_cases first : value σ (p+5+i.val) = p+3
  · exact Finset.mem_insert.mpr (Or.inl first)
  · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hole,Finset.mem_Ico.mpr ⟨by omega,ub⟩⟩))

/-- For arbitrary prefix and suffix patterns the exceptional diagram, if present, is unique. -/
theorem unique_permutation {τ : Equiv.Perm (Fin m)} (E : Critical (word α) (word β) τ) : σ = τ := by
  have hp : 0<p := by
    by_contra! h
    have : p=0 := by omega
    subst p
    exact C.noLower (empty_quadrant Below α σ _)
  have hq : 0<q := by
    by_contra! h
    have : q=0 := by omega
    subst q
    exact C.noUpper (empty_quadrant (fun a b => Below b a) β σ _)
  have front : (fun i : Fin p => value σ i.val) = (fun i : Fin p => value τ i.val) :=
    complete_common α (C.prefix_values len).1 (E.prefix_values len).1 _
      (prefixSpectrum_card (α ⟨p-1,by omega⟩).isLt) (C.prefix_mem len hp) (E.prefix_mem len hp)
  have high : p+5+(β ⟨0,hq⟩).val ∈ Finset.Ico (p+5) (p+5+q) :=
    Finset.mem_Ico.mpr ⟨by omega,by have := (β ⟨0,hq⟩).isLt; omega⟩
  have back : (fun i : Fin q => value σ (p+5+i.val)) = (fun i : Fin q => value τ (p+5+i.val)) :=
    complete_common β (C.suffix_values len).1 (E.suffix_values len).1 _
      (suffixSpectrum_card high) (C.suffix_mem len hq) (E.suffix_mem len hq)
  have c0 := C.middle_values len
  have e0 := E.middle_values len
  have c1 := (C.low_bridge len hp).trans (E.low_bridge len hp).symm
  have c3 := (C.high_bridge len hq).trans (E.high_bridge len hq).symm
  apply Equiv.ext
  intro i
  apply Fin.ext
  rw [← value_fin,← value_fin]
  by_cases low : i.val < p
  · exact congrFun front ⟨i.val,low⟩
  by_cases upper : p+5 ≤ i.val
  · let j : Fin q := ⟨i.val-(p+5),by have := i.isLt; omega⟩
    have eq : p+5+j.val=i.val := by change p+5+(i.val-(p+5))=i.val; omega
    simpa only [eq] using congrFun back j
  have middle : i.val=p ∨ i.val=p+1 ∨ i.val=p+2 ∨ i.val=p+3 ∨ i.val=p+4 := by omega
  rcases middle with h|h|h|h|h <;> rw [h]
  · exact c0.1.trans e0.1.symm
  · exact c1
  · exact c0.2.1.trans e0.2.1.symm
  · exact c3
  · exact c0.2.2.trans e0.2.2.symm

end Critical

/-- At codimension three the change in the containing count is always zero or one. -/
theorem zero_or_one_switch {m p q : ℕ} (α : Equiv.Perm (Fin p)) (β : Equiv.Perm (Fin q))
    (len : m=p+q+5) :
    Nat.card (Containing (m := m) (word α) (word β) false) =
      Nat.card (Containing (m := m) (word α) (word β) true) +
        (by classical exact if ∃ σ : Equiv.Perm (Fin m), Nonempty (Critical (word α) (word β) σ) then 1 else 0) := by
  classical
  let T := {σ : Equiv.Perm (Fin m) // Nonempty (Critical (word α) (word β) σ)}
  have sub : Subsingleton T := ⟨fun a b => Subtype.ext (a.property.some.unique_permutation len b.property.some)⟩
  rw [← switch_count (word α) (word β) (word_length α) (word_length β) len]
  congr 1
  split
  · rename_i h
    obtain ⟨σ,hc⟩ := h
    exact Nat.card_eq_one_iff_unique.mpr ⟨sub, ⟨(⟨σ,hc⟩ : T)⟩⟩
  · rename_i h
    have : IsEmpty T := ⟨fun t => h ⟨t.val,t.property⟩⟩
    change Nat.card T = 0
    simp

end LayerSwitch

namespace LayerSwitch

def domino (i : ℕ) : ℕ := if i%2=0 then i+1 else i-1

theorem domino_involutive (i : ℕ) : domino (domino i) = i := by
  simp only [domino]
  split_ifs <;> omega

theorem domino_below {i t : ℕ} (hi : i < 2*t) : domino i < 2*t := by
  unfold domino; split <;> omega

theorem domino_even (u : ℕ) : domino (2*u) = 2*u+1 := by simp [domino]
theorem domino_odd (u : ℕ) : domino (2*u+1) = 2*u := by
  simp only [domino]; split <;> omega

/-- The first t pairs are reversed and every later position is fixed. -/
def mixedNat (t : ℕ) (i : ℕ) : ℕ := if i < 2*t then domino i else i

theorem mixed_involutive (t i : ℕ) : mixedNat t (mixedNat t i) = i := by
  by_cases h : i < 2*t
  · simp [mixedNat,h,domino_below h,domino_involutive]
  · simp [mixedNat,h]

theorem mixed_bounded {m t i : ℕ} (size : 2*t ≤ m) (hi : i < m) : mixedNat t i < m := by
  unfold mixedNat
  split
  · exact (domino_below ‹_›).trans_le size
  · exact hi

def mixedPerm (m t : ℕ) (size : 2*t ≤ m) : Equiv.Perm (Fin m) :=
  let f (i : Fin m) : Fin m := ⟨mixedNat t i.val,mixed_bounded size i.isLt⟩
  ⟨f,f,fun i => Fin.ext (mixed_involutive t i.val),fun i => Fin.ext (mixed_involutive t i.val)⟩

@[simp] theorem mixed_value {m t : ℕ} {size : 2*t ≤ m} (i : Fin m) :
    (mixedPerm m t size i).val = mixedNat t i.val := rfl

theorem source_pat (n : ℕ) (i : Fin (2*n)) :
    OMA.S_oeis_a271648.pat n i = (mixedPerm (2*n) n le_rfl i).val := by
  simp [OMA.S_oeis_a271648.pat,mixedNat,domino,i.isLt]

/-- The exceptional eight-letter block consists of three disjoint transpositions. -/
def threeSwaps (b : ℕ) : Equiv.Perm ℕ :=
  (Equiv.swap b (b+3)).trans ((Equiv.swap (b+2) (b+6)).trans (Equiv.swap (b+5) (b+7)))

theorem swaps_outside {b i : ℕ} (h : i < b ∨ b+8 ≤ i) : threeSwaps b i = i := by
  unfold threeSwaps
  simp only [Equiv.trans_apply]
  rw [Equiv.swap_apply_of_ne_of_ne (by omega : i ≠ b) (by omega : i ≠ b+3),
    Equiv.swap_apply_of_ne_of_ne (by omega : i ≠ b+2) (by omega : i ≠ b+6),
    Equiv.swap_apply_of_ne_of_ne (by omega : i ≠ b+5) (by omega : i ≠ b+7)]

theorem swaps_values (b : ℕ) :
    threeSwaps b b = b+3 ∧ threeSwaps b (b+1) = b+1 ∧ threeSwaps b (b+2) = b+6 ∧
    threeSwaps b (b+3) = b ∧ threeSwaps b (b+4) = b+4 ∧ threeSwaps b (b+5) = b+7 ∧
    threeSwaps b (b+6) = b+2 ∧ threeSwaps b (b+7) = b+5 := by
  simp (disch := omega) [threeSwaps,Equiv.swap_apply_def]

private theorem swap_bounded {m a b i : ℕ} (ha : a < m) (hb : b < m) (hi : i < m) :
    Equiv.swap a b i < m := by simp only [Equiv.swap_apply_def]; split_ifs <;> assumption

theorem swaps_bounded {m b i : ℕ} (room : b+7 < m) (hi : i < m) : threeSwaps b i < m := by
  apply swap_bounded (by omega) (by omega)
  apply swap_bounded (by omega) (by omega)
  exact swap_bounded (by omega) (by omega) hi

/-- u earlier pairs stay in place relative to the eight-letter block; the last v entries are fixed. -/
noncomputable def exceptionalPerm (u v : ℕ) : Equiv.Perm (Fin (2*u+8+v)) :=
  let b := 2*u
  let f (i : Fin (2*u+8+v)) : Fin (2*u+8+v) :=
    ⟨threeSwaps b (mixedNat u i.val), swaps_bounded (by dsimp [b]; omega) (mixed_bounded (by omega) i.isLt)⟩
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp (by
    intro i j eq
    have e := (threeSwaps b).injective (congrArg (fun z : Fin (2*u+8+v) => z.val) eq)
    apply Fin.ext
    rw [← mixed_involutive u i.val, e, mixed_involutive]))

theorem exceptional_value {u v i : ℕ} (hi : i < 2*u+8+v) :
    value (exceptionalPerm u v) i = threeSwaps (2*u) (mixedNat u i) := by
  simp [value,hi,exceptionalPerm]

theorem exceptional_prefix {u v i : ℕ} (hi : i < 2*u) :
    value (exceptionalPerm u v) i = domino i := by
  rw [exceptional_value (by omega)]
  simp only [mixedNat,if_pos hi]
  exact swaps_outside (Or.inl (domino_below hi))

theorem exceptional_tail {u v i : ℕ} (hi : 2*u+8 ≤ i) :
    value (exceptionalPerm u v) i = i := by
  by_cases small : i < 2*u+8+v
  · rw [exceptional_value small,mixedNat,if_neg (by omega)]
    exact swaps_outside (Or.inr hi)
  · simp [value,small]

theorem exceptional_block (u v : ℕ) :
    let b := 2*u
    let s := value (exceptionalPerm u v)
    s b = b+3 ∧ s (b+1) = b+1 ∧ s (b+2) = b+6 ∧ s (b+3) = b ∧
    s (b+4) = b+4 ∧ s (b+5) = b+7 ∧ s (b+6) = b+2 ∧ s (b+7) = b+5 := by
  dsimp only
  simp (disch := omega) only [exceptional_value,mixedNat,if_neg]
  exact swaps_values _

end LayerSwitch

namespace LayerSwitch

def gap (b i : ℕ) : ℕ := if i < b then i else if i=b then b+1 else i+2

theorem gap_strict (b : ℕ) : StrictMono (gap b) := by
  intro i j lt
  simp only [gap]
  split_ifs <;> omega

theorem gap_bound {b i : ℕ} (hi : i < b+2) : gap b i < b+4 := by
  unfold gap; split_ifs <;> omega

theorem left_bridge_values (u v : ℕ) (i : Fin (2*(u+1))) :
    let b := 2*u
    let a := mixedPerm (2*(u+1)) (u+1) le_rfl
    let s := value (exceptionalPerm u v)
    s i.val = gap b (a i).val ∧ s (gap b i.val) = (a i).val := by
  dsimp only
  rw [mixed_value,mixedNat,if_pos i.isLt]
  by_cases h : i.val < 2*u
  · rw [exceptional_prefix h]
    simp [gap,h,domino_below h,exceptional_prefix h]
  have bound := i.isLt
  have ends : i.val=2*u ∨ i.val=2*u+1 := by omega
  obtain ⟨x0,x1,_,x3,_⟩ := exceptional_block u v
  rcases ends with hi|hi
  · rw [hi,domino_even,x0]
    simp (disch := omega) [gap,x1]
  · rw [hi,domino_odd,x1]
    simp (disch := omega) [gap,x3]

def suffixGap (b i : ℕ) : ℕ := if i=0 then b+5 else b+7+i

theorem suffixGap_strict (b : ℕ) : StrictMono (suffixGap b) := by
  intro i j lt
  simp only [suffixGap]
  split_ifs <;> omega

theorem right_bridge_values (u v i : ℕ) :
    let b := 2*u
    let s := value (exceptionalPerm u v)
    s (b+7+i) = suffixGap b i ∧ s (suffixGap b i) = b+7+i := by
  dsimp only
  obtain ⟨_,_,_,_,_,x5,_,x7⟩ := exceptional_block u v
  by_cases hi : i=0
  · subst i; simpa [suffixGap] using And.intro x7 x5
  · have h : 2*u+8 ≤ 2*u+7+i := by omega
    simp [suffixGap,hi,exceptional_tail h]

/-- Natural position presentations of the same southwest and northeast witnesses. -/
theorem south_natural {m k : ℕ} (α : Equiv.Perm (Fin k)) (σ : Equiv.Perm (Fin m)) (x y : Fin m) :
    South (word α) (graph σ) (x,y) ↔ ∃ f : Fin k → ℕ, StrictMono f ∧
      Ordered α (fun i => value σ (f i)) ∧ ∀ i, f i < x.val ∧ value σ (f i) < y.val := by
  apply (quadrant_word Below α σ (x,y)).trans
  constructor
  · rintro ⟨f,mono,ord,bounds⟩
    refine ⟨fun i => (f i).val, fun _ _ h => mono h, ?_,?_⟩
    · simpa only [value_fin] using ord
    · intro i; rw [value_fin]; exact bounds i
  · rintro ⟨f,mono,ord,bounds⟩
    let g (i) : Fin m := ⟨f i,(bounds i).1.trans x.isLt⟩
    have val (i) : (σ (g i)).val = value σ (f i) := (value_fin σ (g i)).symm
    refine ⟨g, fun _ _ h => mono h, fun i j => ?_, fun i => ⟨(bounds i).1,?_⟩⟩
    · simpa only [val] using ord i j
    · change (σ (g i)).val < y.val
      rw [val]; exact (bounds i).2

theorem north_natural {m k : ℕ} (β : Equiv.Perm (Fin k)) (σ : Equiv.Perm (Fin m)) (x y : Fin m) :
    North (word β) (graph σ) (x,y) ↔ ∃ f : Fin k → ℕ, StrictMono f ∧
      Ordered β (fun i => value σ (f i)) ∧ ∀ i, x.val < f i ∧ f i < m ∧ y.val < value σ (f i) := by
  apply (quadrant_word (fun a b => Below b a) β σ (x,y)).trans
  constructor
  · rintro ⟨f,mono,ord,bounds⟩
    refine ⟨fun i => (f i).val,fun _ _ h => mono h,?_,fun i => ⟨(bounds i).1,(f i).isLt,?_⟩⟩
    · simpa only [value_fin] using ord
    · rw [value_fin]; exact (bounds i).2
  · rintro ⟨f,mono,ord,bounds⟩
    let g (i) : Fin m := ⟨f i,(bounds i).2.1⟩
    have val (i) : (σ (g i)).val = value σ (f i) := (value_fin σ (g i)).symm
    refine ⟨g,fun _ _ h => mono h,fun i j => ?_,fun i => ⟨(bounds i).1,?_⟩⟩
    · simpa only [val] using ord i j
    · change y.val < (σ (g i)).val
      rw [val]; exact (bounds i).2.2

theorem exceptional_exists (u v : ℕ) :
    ∃ σ : Equiv.Perm (Fin (2*u+8+v)),
      Nonempty (Critical (word (mixedPerm (2*(u+1)) (u+1) le_rfl))
        (word (Equiv.refl (Fin (v+1)))) σ) := by
  let b := 2*u
  let σ := exceptionalPerm u v
  let α := mixedPerm (2*(u+1)) (u+1) le_rfl
  let β := Equiv.refl (Fin (v+1))
  let x (i : Fin 3) : Fin (2*u+8+v) := ⟨b+2+2*i.val,by dsimp [b]; have := i.isLt; omega⟩
  let y := x ∘ Fin.rev
  have h0 : (x 0).val = b+2 := rfl
  have h1 : (x 1).val = b+4 := by dsimp [x]
  have h2 : (x 2).val = b+6 := by dsimp [x]
  have g0 : (y 0).val = b+6 := h2
  have g1 : (y 1).val = b+4 := h1
  have g2 : (y 2).val = b+2 := h0
  have inc : StrictMono x := by
    intro i j h
    change b+2+2*i.val < b+2+2*j.val
    omega
  have left (i) : value σ i.val = gap b (α i).val ∧ value σ (gap b i.val) = (α i).val :=
    left_bridge_values u v i
  have right (i) : value σ (b+7+i) = suffixGap b i ∧ value σ (suffixGap b i) = b+7+i :=
    right_bridge_values u v i
  obtain ⟨_,_,r2,_,r4,_,r6,_⟩ := exceptional_block u v
  refine ⟨σ,⟨⟨x,y,inc,inc.comp_strictAnti Fin.rev_strictAnti,?_,?_,?_,?_,?_,?_,?_⟩⟩⟩
  · intro i
    apply Fin.ext; rw [← value_fin]
    fin_cases i
    · exact r2
    · exact r4
    · exact r6
  · apply (south_natural α σ _ _).mpr
    refine ⟨Fin.val,Fin.val_strictMono,fun i j => ?_,fun i => ?_⟩
    · change α i < α j ↔ value σ i.val < value σ j.val
      rw [(left i).1,(left j).1]
      exact (gap_strict b).lt_iff_lt.symm
    · rw [h0,g1,(left i).1]
      exact ⟨i.isLt,gap_bound (α i).isLt⟩
  · apply (south_natural α σ _ _).mpr
    refine ⟨fun i => gap b i.val,(gap_strict b).comp Fin.val_strictMono,fun i j => ?_,fun i => ?_⟩
    · change α i < α j ↔ value σ (gap b i.val) < value σ (gap b j.val)
      rw [(left i).2,(left j).2]; rfl
    · rw [h1,g2,(left i).2]; exact ⟨gap_bound i.isLt,(α i).isLt⟩
  · apply (north_natural β σ _ _).mpr
    refine ⟨fun i => suffixGap b i.val,(suffixGap_strict b).comp Fin.val_strictMono,
      fun i j => ?_, fun i => ?_⟩
    · change i.val < j.val ↔ value σ (suffixGap b i.val) < value σ (suffixGap b j.val)
      rw [(right i.val).2,(right j.val).2]
      omega
    · rw [h1,g0,(right i.val).2]
      have := i.isLt; dsimp [suffixGap,b]; split <;> omega
  · apply (north_natural β σ _ _).mpr
    refine ⟨fun i => b+7+i.val,fun i j h => by change b+7+i.val < b+7+j.val; omega,
      fun i j => ?_,fun i => ?_⟩
    · change i.val < j.val ↔ value σ (b+7+i.val) < value σ (b+7+j.val)
      rw [(right i.val).1,(right j.val).1]
      exact (suffixGap_strict b).lt_iff_lt.symm
    · rw [h2,g1,(right i.val).1]; have := i.isLt; dsimp [suffixGap,b]; split <;> omega
  · intro bad
    obtain ⟨f,mono,_,bound⟩ := (south_natural α σ _ _).mp bad
    have pos (i) : f i = i.val := by
      simpa using complete_interval (Equiv.refl _) f (fun _ _ => mono.lt_iff_lt.symm) 0
        (fun j => ⟨Nat.zero_le _,by have h := (bound j).1; rw [h0] at h; dsimp [b] at h; omega⟩) i
    let j : Fin (2*(u+1)) := ⟨b,by dsimp [b]; omega⟩
    have no := (bound j).2
    rw [pos,g2] at no
    have large : value σ b = b+3 := (exceptional_block u v).1
    change value σ b < b+2 at no
    omega
  · intro bad
    obtain ⟨f,mono,_,bound⟩ := (north_natural β σ _ _).mp bad
    have pos (i) : f i = b+7+i.val :=
      complete_interval (Equiv.refl _) f (fun _ _ => mono.lt_iff_lt.symm) (b+7)
        (fun j => by have lo := (bound j).1; rw [h2] at lo; have hi := (bound j).2.1; dsimp [b] at *; omega) i
    let j : Fin (v+1) := 0
    have no := (bound j).2.2
    rw [pos,g0] at no
    change b+6 < value σ (b+7) at no
    have small : value σ (b+7) = b+5 := (exceptional_block u v).2.2.2.2.2.2.2
    omega

end LayerSwitch

namespace LayerSwitch

def directSum {p q : ℕ} (α : Equiv.Perm (Fin p)) (β : Equiv.Perm (Fin q)) :
    Equiv.Perm (Fin (p+q)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr α β).trans finSumFinEquiv)

@[simp] theorem direct_left {p q : ℕ} (α : Equiv.Perm (Fin p)) (β : Equiv.Perm (Fin q)) (i : Fin p) :
    directSum α β (Fin.castAdd q i) = Fin.castAdd q (α i) := by simp [directSum]

@[simp] theorem direct_right {p q : ℕ} (α : Equiv.Perm (Fin p)) (β : Equiv.Perm (Fin q)) (i : Fin q) :
    directSum α β (Fin.natAdd p i) = Fin.natAdd p (β i) := by simp [directSum]

@[local simp] private theorem castAdd_lt {p q : ℕ} {i j : Fin p} :
    Fin.castAdd q i < Fin.castAdd q j ↔ i < j := Iff.rfl

theorem left_lt_right {p q : ℕ} (i : Fin p) (j : Fin q) : Fin.castAdd q i < Fin.natAdd p j := by
  change i.val < p+j.val; have := i.isLt; omega

/-- One chosen occurrence. Counting uses existence of an occurrence. -/
structure Drawing {m k : ℕ} (α : Equiv.Perm (Fin k)) (s : Finset (Dot m)) where
  point : Fin k → Dot m
  inside : ∀ i, point i ∈ s
  positions : StrictMono (fun i => (point i).1)
  values : ∀ i j, α i < α j ↔ (point i).2 < (point j).2

namespace Drawing
variable {m p q : ℕ} {α : Equiv.Perm (Fin p)} {β : Equiv.Perm (Fin q)} {s : Finset (Dot m)}

def leftPart (d : Drawing (directSum α β) s) : Drawing α s where
  point i := d.point (Fin.castAdd q i)
  inside i := d.inside _
  positions := fun _ _ h => d.positions h
  values i j := by simpa using d.values (Fin.castAdd q i) (Fin.castAdd q j)

def rightPart (d : Drawing (directSum α β) s) : Drawing β s where
  point i := d.point (Fin.natAdd p i)
  inside i := d.inside _
  positions := fun i j h => d.positions (by simpa using h)
  values i j := by simpa using d.values (Fin.natAdd p i) (Fin.natAdd p j)

theorem parts_separate (d : Drawing (directSum α β) s) (i : Fin p) (j : Fin q) :
    Below (d.leftPart.point i) (d.rightPart.point j) := by
  refine ⟨d.positions (left_lt_right i j),(d.values _ _).mp ?_⟩
  rw [direct_left,direct_right]
  exact left_lt_right _ _

def append (d : Drawing α s) (e : Drawing β s) (sep : ∀ i j, Below (d.point i) (e.point j)) :
    Drawing (directSum α β) s where
  point := Fin.append d.point e.point
  inside i := by
    induction i using Fin.addCases
    · simpa using d.inside _
    · simpa using e.inside _
  positions := by
    intro i j
    induction i using Fin.addCases <;> induction j using Fin.addCases
    · simpa using (fun h => d.positions h : _)
    · intro _; simpa using (sep _ _).1
    · intro h; exact False.elim ((left_lt_right _ _).not_gt h)
    · simpa using (fun h => e.positions h : _)
  values := by
    intro i j
    induction i using Fin.addCases <;> induction j using Fin.addCases
    · simpa using d.values _ _
    · simp only [direct_left,direct_right,Fin.append_left,Fin.append_right]
      exact iff_of_true (left_lt_right _ _) (sep _ _).2
    · simp only [direct_left,direct_right,Fin.append_left,Fin.append_right]
      exact iff_of_false (left_lt_right _ _).not_gt (sep _ _).2.not_gt
    · simpa using e.values _ _

end Drawing

theorem drawing_source {m k : ℕ} (σ : Equiv.Perm (Fin m)) (α : Equiv.Perm (Fin k)) :
    Nonempty (Drawing α (graph σ)) ↔ OMA.S_oeis_a271648.Contains σ (fun i => (α i).val) := by
  constructor
  · rintro ⟨d⟩
    refine ⟨fun i => (d.point i).1,d.positions,fun i j => ?_⟩
    rw [mem_graph.mp (d.inside i),mem_graph.mp (d.inside j)]
    exact d.values i j
  · rintro ⟨f,hm,ho⟩
    exact ⟨⟨fun i => (f i,σ (f i)),fun _ => mem_graph.mpr rfl,hm,ho⟩⟩

end LayerSwitch

namespace LayerSwitch

theorem word_quadrant_drawing {m k : ℕ} (r : Dot m → Dot m → Prop) (α : Equiv.Perm (Fin k))
    (s : Finset (Dot m)) (c : Dot m) :
    Under r (word α) s c ↔ ∃ d : Drawing α s, ∀ i, r (d.point i) c := by
  constructor
  · rintro ⟨_,hw,⟨f,hm,ord,rfl⟩,zone⟩
    have mem (i) := Finset.mem_image_of_mem f (Finset.mem_univ i)
    exact ⟨⟨f,fun i => hw (mem i),hm,ord⟩,fun i => zone (f i) (mem i)⟩
  · rintro ⟨d,z⟩
    refine ⟨Finset.univ.image d.point,?_,⟨d.point,d.positions,d.values,rfl⟩,?_⟩
    · intro a ha
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      exact d.inside i
    · intro a ha
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      exact z i

theorem below_inf_iff {m : ℕ} {u a b : Dot m} : Below u (a ⊓ b) ↔ Below u a ∧ Below u b := by
  change (u.1 < min a.1 b.1 ∧ u.2 < min a.2 b.2) ↔ _
  simp only [lt_min_iff,Below]
  tauto

theorem sup_below_iff {m : ℕ} {u a b : Dot m} : Below (a ⊔ b) u ↔ Below a u ∧ Below b u := by
  change (max a.1 b.1 < u.1 ∧ max a.2 b.2 < u.2) ↔ _
  simp only [max_lt_iff,Below]
  tauto

def pairPerm (down : Bool) : Equiv.Perm (Fin 2) := if down then Fin.revPerm else Equiv.refl _

def wholePattern {p q : ℕ} (α : Equiv.Perm (Fin p)) (down : Bool) (β : Equiv.Perm (Fin q)) :
    Equiv.Perm (Fin (p+2+q)) := directSum (directSum α (pairPerm down)) β

private def drawPair {m : ℕ} {s : Finset (Dot m)} {a b : Dot m} (down : Bool)
    (ha : a ∈ s) (hb : b ∈ s) (col : a.1 < b.1)
    (val : if down then b.2 < a.2 else a.2 < b.2) : Drawing (pairPerm down) s where
  point := ![a,b]
  inside i := by fin_cases i <;> assumption
  positions := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | exact col | exact False.elim ((by decide : ¬ _) h)
  values := by
    intro i j
    cases down <;> fin_cases i <;> fin_cases j
    all_goals first | exact iff_of_true (by decide) val |
      exact iff_of_false (by decide) (lt_irrefl _) | exact iff_of_false (by decide) val.not_gt

theorem drawing_middle {m p q : ℕ} (α : Equiv.Perm (Fin p)) (down : Bool)
    (β : Equiv.Perm (Fin q)) (s : Finset (Dot m)) :
    Nonempty (Drawing (wholePattern α down β) s) ↔ Middle (word α) (word β) down s := by
  constructor
  · rintro ⟨d⟩
    let l : Drawing (directSum α (pairPerm down)) s := d.leftPart
    let mid := l.rightPart
    let tag := mid.point
    have val : (if down then (tag 1).2 < (tag 0).2 else (tag 0).2 < (tag 1).2) := by
      cases down
      · exact (mid.values 0 1).mp (by decide)
      · exact (mid.values 1 0).mp (by decide)
    refine ⟨tag 0,mid.inside 0,tag 1,mid.inside 1,
      mid.positions (show (0:Fin 2)<1 by decide),val,?_,?_⟩
    · apply (word_quadrant_drawing Below α s _).mpr
      exact ⟨l.leftPart,fun i => below_inf_iff.mpr ⟨l.parts_separate i 0,l.parts_separate i 1⟩⟩
    · apply (word_quadrant_drawing (fun a b => Below b a) β s _).mpr
      exact ⟨d.rightPart,fun j => sup_below_iff.mpr
        ⟨d.parts_separate (Fin.natAdd p 0) j,d.parts_separate (Fin.natAdd p 1) j⟩⟩
  · rintro ⟨a,ha,b,hb,pos,val,sw,ne⟩
    obtain ⟨l,hl⟩ := (word_quadrant_drawing Below α s _).mp sw
    obtain ⟨r,hr⟩ := (word_quadrant_drawing (fun a b => Below b a) β s _).mp ne
    let mid := drawPair down ha hb pos val
    have lm (i j) : Below (l.point i) (mid.point j) := by
      obtain ⟨u,v⟩ := below_inf_iff.mp (hl i)
      fin_cases j
      · exact u
      · exact v
    let joined := l.append mid lm
    refine ⟨joined.append r ?_⟩
    intro i j
    obtain ⟨u,v⟩ := sup_below_iff.mp (hr j)
    induction i using Fin.addCases with
    | left i =>
      simpa [joined,Drawing.append] using ((below_inf_iff.mp (hl i)).1.trans u)
    | right i =>
      simp only [joined,Drawing.append,Fin.append_right]
      fin_cases i
      · exact u
      · exact v

theorem source_middle {m p q : ℕ} (α : Equiv.Perm (Fin p)) (down : Bool)
    (β : Equiv.Perm (Fin q)) (σ : Equiv.Perm (Fin m)) :
    OMA.S_oeis_a271648.Contains σ (fun i => (wholePattern α down β i).val) ↔
      Middle (word α) (word β) down (graph σ) :=
  (drawing_source σ _).symm.trans (drawing_middle α down β _)

end LayerSwitch

namespace LayerSwitch

def pairDepth (t : ℕ) (b : Bool) : ℕ := if b then t+1 else t

theorem composite_value (t q : ℕ) (down : Bool) (i : Fin (2*t+2+q)) :
    (wholePattern (mixedPerm (2*t) t le_rfl) down (Equiv.refl (Fin q)) i).val =
      mixedNat (pairDepth t down) i.val := by
  unfold wholePattern
  induction i using Fin.addCases with
  | left j =>
    rw [direct_left]
    change (directSum (mixedPerm (2*t) t le_rfl) (pairPerm down) j).val =
      mixedNat (pairDepth t down) j.val
    induction j using Fin.addCases with
    | left k =>
      rw [direct_left]
      change mixedNat t k.val = mixedNat (pairDepth t down) k.val
      have bound := k.isLt
      cases down <;> simp (disch := omega) [pairDepth,mixedNat,k.isLt]
      omega
    | right k =>
      rw [direct_right]
      change 2*t+(pairPerm down k).val = mixedNat (pairDepth t down) (2*t+k.val)
      cases down <;> fin_cases k
      · change 2*t+0 = mixedNat t (2*t+0); simp [mixedNat]
      · change 2*t+1 = mixedNat t (2*t+1); simp (disch := omega) [mixedNat]
      · change 2*t+1 = mixedNat (t+1) (2*t+0)
        simp (disch := omega) [mixedNat,domino_even]
      · change 2*t+0 = mixedNat (t+1) (2*t+1)
        simp (disch := omega) [mixedNat,domino_odd]
        omega
  | right j =>
    rw [direct_right]
    change 2*t+2+j.val = mixedNat (pairDepth t down) (2*t+2+j.val)
    cases down <;> simp (disch := omega) [mixedNat,pairDepth] <;> omega

theorem internal_iff {m t q : ℕ} (len : m=2*t+q+5) :
    (∃ σ : Equiv.Perm (Fin m), Nonempty
      (Critical (word (mixedPerm (2*t) t le_rfl)) (word (Equiv.refl (Fin q))) σ)) ↔ 0<t ∧ 0<q := by
  constructor
  · rintro ⟨σ,⟨C⟩⟩
    constructor
    · by_contra! h
      have : t=0 := by omega
      subst t
      exact C.noLower (empty_quadrant Below _ σ _)
    · by_contra! h
      have : q=0 := by omega
      subst q
      exact C.noUpper (empty_quadrant (fun a b => Below b a) _ σ _)
  · rintro ⟨ht,hq⟩
    obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
    obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
    rw [show m=2*u+8+v by omega]
    exact exceptional_exists u v

noncomputable def stageCount (m k t : ℕ) : ℕ := Nat.card
  {σ : Equiv.Perm (Fin m) // OMA.S_oeis_a271648.Contains σ (fun i : Fin k => mixedNat t i.val)}

theorem composite_count (m t q : ℕ) (down : Bool) :
    Nat.card (Containing (m := m) (word (mixedPerm (2*t) t le_rfl)) (word (Equiv.refl (Fin q))) down) =
      stageCount m (2*t+2+q) (pairDepth t down) := by
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro σ
  have h := (source_middle (mixedPerm (2*t) t le_rfl) down (Equiv.refl (Fin q)) σ).symm
  simpa only [composite_value] using h

theorem stage_switch {m k : ℕ} (t q : ℕ) (size : k=2*t+2+q) (len : m=k+3) :
    stageCount m k t = stageCount m k (t+1) + (if 0<t ∧ 0<q then 1 else 0) := by
  classical
  subst k
  have dim : m=2*t+q+5 := by omega
  have h := zero_or_one_switch (mixedPerm (2*t) t le_rfl) (Equiv.refl (Fin q)) dim
  simp only [composite_count,internal_iff dim] at h
  exact h

noncomputable def phase (n t : ℕ) := stageCount (2*n+3) (2*n) t

theorem step {n t : ℕ} (ht : t < n) :
    phase n t = phase n (t+1) + (if 0<t ∧ t+1 < n then 1 else 0) := by
  have h := stage_switch (m := 2*n+3) (k := 2*n) t (2*(n-(t+1))) (by omega) rfl
  have eq : (0<t ∧ 0<2*(n-(t+1))) ↔ (0<t ∧ t+1 < n) := by omega
  simpa only [eq,phase] using h

theorem layer_telescope (n t : ℕ) (ht : t ≤ n) :
    phase n 0 = phase n t + min (t-1) (n-2) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have prev := ih (by omega)
    rw [step (n := n) (t := t) (by omega)] at prev
    split at prev <;> omega

/-- The exact gap from the increasing-pattern count, for the permutations defined in A271648. -/
theorem source_gap (n : ℕ) :
    phase n 0 = OMA.S_oeis_a271648.a n + (n-2) := by
  have eq : phase n n = OMA.S_oeis_a271648.a n := by
    unfold phase stageCount OMA.S_oeis_a271648.a
    have wordEq : OMA.S_oeis_a271648.pat n = (fun i : Fin (2*n) => mixedNat n i.val) :=
      funext (source_pat n)
    rw [wordEq]
    rfl
  have h := layer_telescope n n le_rfl
  rw [eq,min_eq_right (by omega)] at h
  exact h

end LayerSwitch

namespace LayerSwitch
open OMA.S_oeis_a271648

theorem initial_zero : a 0=6 := by
  have all : {σ : Equiv.Perm (Fin (2*0+3)) | Contains σ (pat 0)}=Set.univ := by
    apply Set.eq_univ_of_forall
    intro σ
    exact ⟨Fin.elim0,fun a => a.elim0,fun a => a.elim0⟩
  rw [a,all,Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]
  decide

theorem two_letter_occurrence (σ : Equiv.Perm (Fin 5)) :
    Contains σ (pat 1) ↔ σ ≠ Equiv.refl _ := by
  constructor
  · rintro ⟨f,pos,order⟩ rfl
    have rise := pos (show (0 : Fin 2) < 1 by decide)
    have fall := (order 1 0).mp (by decide)
    exact (not_lt_of_gt rise) fall
  · intro ne
    have gap : ¬ StrictMono σ := fun h => ne (Board.mono_perm_eq_refl _ h)
    change ¬ ∀ ⦃i j : Fin 5⦄, i < j → σ i < σ j at gap
    push Not at gap
    obtain ⟨i,j,hij,hji⟩ := gap
    have fall : σ j < σ i := lt_of_le_of_ne hji (fun e => hij.ne (σ.injective e).symm)
    let f : Fin 2 → Fin 5 := ![i,j]
    refine ⟨f,Fin.strictMono_iff_lt_succ.mpr ?_,?_⟩
    · intro x
      fin_cases x
      exact hij
    · intro x y
      fin_cases x <;> fin_cases y <;> simp [f,pat,fall,fall.not_gt]

theorem initial_one : a 1=119 := by
  classical
  have eq : {σ : Equiv.Perm (Fin 5) | Contains σ (pat 1)}=
      {Equiv.refl (Fin 5)}ᶜ := by
    ext σ
    exact (two_letter_occurrence σ).trans (by simp)
  change Set.ncard {σ : Equiv.Perm (Fin 5) | Contains σ (pat 1)}=119
  rw [eq,Set.ncard_compl]
  simp [Fintype.card_perm,Nat.card_eq_fintype_card]
  decide

end LayerSwitch

namespace LayerSwitch
open OMA.S_oeis_a271648 PowerSeries

/-- Sum of squared tableau dimensions for the seven partitions with at most three boxes
below the first row, valid in ambient size at least seven. -/
def monotoneBaseline (m : ℚ) : ℚ :=
  1^2 + (m-1)^2 + (m*(m-3)/2)^2 + ((m-1)*(m-2)/2)^2 +
    (m*(m-1)*(m-5)/6)^2 + (m*(m-2)*(m-4)/3)^2 + ((m-1)*(m-2)*(m-3)/6)^2

def sextic (x : ℤ) := 32*x^6+96*x^5+80*x^4+16*x^3+38*x^2+59*x+39

/-- The classical Schensted count is the only input to this arithmetic consequence
of the unconditional layer-switch theorem. -/
theorem sextic_of_monotone {n : ℕ} (hn : 2 ≤ n)
    (count : (phase n 0:ℚ)=monotoneBaseline (2*(n:ℚ)+3)) : 3*(a n:ℤ)=sextic n := by
  have rat : 3*(a n:ℚ)=32*(n:ℚ)^6+96*(n:ℚ)^5+80*(n:ℚ)^4+
      16*(n:ℚ)^3+38*(n:ℚ)^2+59*n+39 := by
    have gap : (phase n 0:ℚ)=(a n:ℚ)+((n:ℚ)-2) := by
      rw [source_gap,Nat.cast_add,Nat.cast_sub hn]
      norm_num
    rw [gap] at count
    unfold monotoneBaseline at count
    linear_combination (norm := ring) 3*count
  unfold sextic
  exact_mod_cast rat

def SexticLaw : Prop := ∀ n : ℕ, 2 ≤ n → 3*(a n:ℤ)=sextic n

def closedValue (n : ℕ) : ℤ := if n=0 then 6 else if n=1 then 119 else sextic n/3

theorem actual_value_of (law : SexticLaw) (n : ℕ) : (a n:ℤ)=closedValue n := by
  by_cases zero : n=0
  · subst n
    simp [closedValue,initial_zero]
  by_cases one : n=1
  · subst n
    simp [closedValue,initial_one]
  have h := law n (by omega)
  simp [closedValue,zero,one]
  omega

theorem polynomial_difference (x : ℤ) :
    sextic x - 7*sextic (x-1)+21*sextic (x-2)-35*sextic (x-3)+35*sextic (x-4)-
      21*sextic (x-5)+7*sextic (x-6)-sextic (x-7)=0 := by
  unfold sextic
  ring

noncomputable def recurrenceRhs (n : ℕ) : ℤ :=
  7*a (n-1) - 21*a (n-2) + 35*a (n-3) - 35*a (n-4) + 21*a (n-5) - 7*a (n-6) + a (n-7)

theorem recurrence_of (law : SexticLaw) {n : ℕ} (hn : 9 ≤ n) : (a n:ℤ)=recurrenceRhs n := by
  have val (k : ℕ) (hk : k ≤ 7) : 3*(a (n-k):ℤ)=sextic ((n:ℤ)-k) := by
    rw [law _ (by omega),Nat.cast_sub (by omega)]
  have h0 := val 0 (by decide)
  have h1 := val 1 (by decide)
  have h2 := val 2 (by decide)
  have h3 := val 3 (by decide)
  have h4 := val 4 (by decide)
  have h5 := val 5 (by decide)
  have h6 := val 6 (by decide)
  have h7 := val 7 (by decide)
  have vanish := polynomial_difference (n:ℤ)
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,sub_zero,Nat.sub_zero] at h0 h1 h2 h3 h4 h5 h6 h7
  unfold recurrenceRhs
  omega

theorem recurrence_range_of (law : SexticLaw) {n : ℕ} (hn : 6 < n) : (a n:ℤ)=recurrenceRhs n ↔ n≠8 := by
  by_cases large : 9 ≤ n
  · simp [recurrence_of law large,show n≠8 by omega]
  have two : n=7 ∨ n=8 := by omega
  rcases two with rfl|rfl <;> norm_num [recurrenceRhs,actual_value_of law,closedValue,sextic]

/-- The sextic and the two proven initial values determine every coefficient of the series. -/
theorem series_of (law : SexticLaw) :
    mk (fun n => (a n : ℤ)) * ((1-X)^7) =
    (6+77*X+1572*X^2+4378*X^3+1531*X^4+137*X^5-22*X^6+X^8 : PowerSeries ℤ) := by
  have lhs (f : PowerSeries ℤ) : f*((1-X)^7) =
    f-7 • (f*X^1)+21 • (f*X^2)-35 • (f*X^3)+35 • (f*X^4)-21 • (f*X^5)+7 • (f*X^6)-f*X^7 := by
    simp only [nsmul_eq_mul]
    ring
  have rhs : (6+77*X+1572*X^2+4378*X^3+1531*X^4+137*X^5-22*X^6+X^8 : PowerSeries ℤ) =
    6 • X^0+77 • X^1+1572 • X^2+4378 • X^3+1531 • X^4+137 • X^5-22 • X^6+X^8 := by
    simp only [nsmul_eq_mul]
    ring
  rw [lhs,rhs]
  apply PowerSeries.ext
  intro n
  simp only [map_add,map_sub,map_nsmul,coeff_mul_X_pow',coeff_X_pow,coeff_mk]
  simp only [nsmul_eq_mul,Nat.cast_ofNat]
  by_cases early : n≤8
  · simp only [actual_value_of law]
    interval_cases n <;> norm_num [closedValue,sextic]
  · have recurrence := recurrence_of law (n:=n) (by omega)
    unfold recurrenceRhs at recurrence
    simp (disch := omega) only [if_neg,if_pos]
    omega

end LayerSwitch
