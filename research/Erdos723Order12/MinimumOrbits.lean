import SignedTransport

/-! Short ternary orbits and minimum nonsparse incidence words. -/
open Finset
namespace SignedTwelve.MinimumOrbits

def mark (a : K) : ℕ := if a = 0 then 0 else 1
def wt {P : Type} [Fintype P] (f : P → K) : ℕ := ∑ p, mark (f p)
def outside {P : Type} [Fintype P] (f g : P → K) : ℕ :=
  ∑ p, if f p = 0 then mark (g p) else 0
def overlap {P : Type} [Fintype P] (f g : P → K) : ℕ :=
  ∑ p, mark (f p) * mark (g p)

private theorem orbit_coord : ∀ a b : K,
    mark b + mark (b+a) + mark (b-a) = 2*mark a + 3*(if a=0 then mark b else 0) := by decide

private theorem overlap_coord : ∀ a b : K,
    mark (a-b) + mark (a+b) + 3*(mark a * mark b) = 2*(mark a + mark b) := by decide

theorem orbit_weight {P : Type} [Fintype P] (f g : P → K) :
    wt g + wt (g+f) + wt (g-f) = 2*wt f + 3*outside f g := by
  simp only [wt, outside, Pi.add_apply, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => orbit_coord _ _

theorem overlap_weight {P : Type} [Fintype P] (f g : P → K) :
    wt (f-g) + wt (f+g) + 3*overlap f g = 2*(wt f + wt g) := by
  simp only [wt, overlap, Pi.add_apply, Pi.sub_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => overlap_coord _ _

/-- A list of at most k generators, permitting repeated entries. -/
def Uses {V : Type} [AddCommGroup V] (G : Set V) (k : ℕ) (v : V) : Prop :=
  ∃ a : List V, a.length ≤ k ∧ (∀ u ∈ a, u ∈ G) ∧ a.sum = v

private theorem neg_list {V : Type} [AddCommGroup V] (a : List V) :
    (a.map Neg.neg).sum = -a.sum := by
  induction a with
  | nil => simp
  | cons v a ih => simp [ih, add_comm]

theorem uses_sub {V : Type} [AddCommGroup V] {G : Set V} (symm : ∀ v ∈ G, -v ∈ G)
    {k l : ℕ} {v w : V} (hv : Uses G k v) (hw : Uses G l w) : Uses G (k+l) (v-w) := by
  obtain ⟨a,ha,ga,ea⟩ := hv
  obtain ⟨b,hb,gb,eb⟩ := hw
  refine ⟨a ++ b.map Neg.neg, ?_, ?_, ?_⟩
  · simp only [List.length_append, List.length_map]
    omega
  · intro u hu
    obtain h | h := List.mem_append.mp hu
    · exact ga u h
    · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
      exact symm w (gb w hw)
  · simp [neg_list, ea, eb, sub_eq_add_neg]

/-- Actual positive and negative incidence rows. -/
noncomputable def lines {P L : Type} [Membership P L] [Fintype L] : Set (P → K) :=
  {v | ∃ l : L, v = (lineGenerator l : incidenceRows P L).val ∨
                 v = -(lineGenerator l : incidenceRows P L).val}

theorem lines_neg {P L : Type} [Membership P L] [Fintype L] :
    ∀ v ∈ lines (P:=P) (L:=L), -v ∈ lines (P:=P) (L:=L) := by
  rintro _ ⟨l,h|h⟩
  · exact ⟨l,Or.inr (congrArg Neg.neg h)⟩
  · exact ⟨l,Or.inl (by rw [h,neg_neg])⟩

private theorem char_three (P : Type) (f : P → K) : -f-f = f := by
  funext p
  exact (show ∀ a : K, -a-a=a by decide) (f p)

theorem sparse_orbit {P : Type} {G : Set (P → K)} (symm : ∀ v ∈ G, -v ∈ G)
    {f : P → K} (large : ¬ Uses G 6 f) (g : P → K) :
    ¬ (Uses G 3 g ∧ Uses G 3 (g+f)) ∧
    ¬ (Uses G 3 g ∧ Uses G 3 (g-f)) ∧
    ¬ (Uses G 3 (g+f) ∧ Uses G 3 (g-f)) := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨h,j⟩
    apply large
    simpa using uses_sub symm j h
  · rintro ⟨h,j⟩
    apply large
    simpa using uses_sub symm h j
  · rintro ⟨h,j⟩
    apply large
    convert uses_sub symm j h using 2
    calc
      f = -f-f := (char_three P f).symm
      _ = g-f-(g+f) := by abel

/-- Every short punctured word has a sparse lift of weight at most three times its exterior weight.
The geometric six-line bound is an explicit premise. -/
theorem short_lift {P L : Type} [Membership P L] [Fintype P] [Fintype L]
    (f g : incidenceRows P L) (large : ¬ Uses (lines (L:=L)) 6 f.val)
    (minimal : ∀ v : incidenceRows P L, wt v.val < wt f.val → Uses (lines (L:=L)) 3 v.val)
    (small : 3*outside f.val g.val < wt f.val) :
    ∃ v ∈ [g.val, g.val+f.val, g.val-f.val],
      Uses (lines (L:=L)) 3 v ∧ wt v ≤ 3*outside f.val g.val := by
  have ⟨a,b,c⟩ := sparse_orbit (lines_neg (P:=P) (L:=L)) large g.val
  have total := orbit_weight f.val g.val
  have lower (v : incidenceRows P L) (h : ¬ Uses (lines (L:=L)) 3 v.val) :
      wt f.val ≤ wt v.val := by
    by_contra! bad
    exact h (minimal v bad)
  by_cases hg : Uses (lines (L:=L)) 3 g.val
  · have h1 := lower (g+f) (fun h => a ⟨hg,h⟩)
    have h2 := lower (g-f) (fun h => b ⟨hg,h⟩)
    change wt f.val ≤ wt (g.val+f.val) at h1
    change wt f.val ≤ wt (g.val-f.val) at h2
    exact ⟨_,by simp,hg,by omega⟩
  have h0 := lower g hg
  by_cases hp : Uses (lines (L:=L)) 3 (g.val+f.val)
  · have h2 := lower (g-f) (fun h => c ⟨hp,h⟩)
    change wt f.val ≤ wt (g.val-f.val) at h2
    exact ⟨g.val+f.val,by simp,hp,by omega⟩
  have h1 := lower (g+f) hp
  change wt f.val ≤ wt (g.val+f.val) at h1
  have hm : wt (g.val-f.val) < wt f.val := by omega
  exact ⟨g.val-f.val,by simp,minimal (g-f) hm,by omega⟩

theorem wt_zero {P : Type} [Fintype P] {v : P → K} (h : wt v = 0) : v = 0 := by
  funext p
  have e : mark (v p) = 0 := (Finset.sum_eq_zero_iff.mp h) p (Finset.mem_univ p)
  simpa [mark] using e

/-- A minimum nonsparse support carries precisely the scalar multiples of the word. -/
theorem support_rigidity {P L : Type} [Membership P L] [Fintype P] [Fintype L]
    (f g : incidenceRows P L) (large : ¬ Uses (lines (L:=L)) 6 f.val)
    (minimal : ∀ v : incidenceRows P L, wt v.val < wt f.val → Uses (lines (L:=L)) 3 v.val)
    (pos : 0 < wt f.val) (inside : outside f.val g.val = 0) :
    g.val = 0 ∨ g.val = f.val ∨ g.val = -f.val := by
  obtain ⟨v,hv,_,hw⟩ := short_lift f g large minimal (by omega)
  have hv0 := wt_zero (v:=v) (by omega)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with h|h|h
  · exact Or.inl (h ▸ hv0)
  · exact Or.inr (Or.inr (eq_neg_of_add_eq_zero_left (h ▸ hv0)))
  · exact Or.inr (Or.inl (sub_eq_zero.mp (h ▸ hv0)))

end SignedTwelve.MinimumOrbits
#print axioms SignedTwelve.MinimumOrbits.orbit_weight
#print axioms SignedTwelve.MinimumOrbits.overlap_weight
#print axioms SignedTwelve.MinimumOrbits.short_lift
#print axioms SignedTwelve.MinimumOrbits.support_rigidity
