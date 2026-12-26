import Mathlib

/-! MO 396132. Integer autocorrelations, reciprocal-factor orbits,
and the rank two norm identity over any commutative ring. -/
open Finset
namespace Reciprocal

theorem norm_identity {R : Type*} [CommRing R] (x y u v : R) (h : x*y=1) :
    (u+x*v)*(u+y*v) = u^2 + (x+y)*u*v + v^2 := by
  linear_combination v^2 * h

/-- On reciprocal orbits, a multiplicity function splits into two reversed
halves exactly when it is invariant and its fixed multiplicities are even. -/
theorem split {α : Type*} [LinearOrder α] (rev : α → α)
    (hr : Function.Involutive rev) (m : α → ℕ) :
    (∃ e : α → ℕ, ∀ i, m i = e i + e (rev i)) ↔
    (∀ i, m (rev i) = m i) ∧ (∀ i, rev i = i → Even (m i)) := by
  constructor
  · rintro ⟨e,he⟩
    exact ⟨fun i => by rw [he (rev i),he i,hr i,add_comm],
      fun i hi => ⟨e i,by rw [he i,hi]⟩⟩
  · rintro ⟨hi,hf⟩
    refine ⟨fun i => if i < rev i then m i else if i = rev i then m i / 2 else 0,?_⟩
    intro i
    dsimp only
    rw [hr i, hi i]
    rcases lt_trichotomy i (rev i) with h|h|h
    · simp [h,h.not_gt,h.ne']
    · obtain ⟨k,hk⟩ := hf i h.symm
      rw [← h]
      simp only [lt_self_iff_false,↓reduceIte]
      omega
    · simp [h,h.not_gt,h.ne']

/-- The input and candidate are indexed as in the original equations. -/
def Solves (n : ℕ) (a c : ℕ → ℤ) : Prop :=
  ∀ j ≤ n, ∑ i ∈ range (n+1-j), c i * c (i+j) = a j

def pad {n : ℕ} (c : Fin (n+1) → ℤ) (i : ℕ) : ℤ :=
  if h : i < n+1 then c ⟨i,h⟩ else 0

def radius (a : ℕ → ℤ) : ℤ := Nat.sqrt (a 0).toNat

theorem bound {n : ℕ} {a c : ℕ → ℤ} (h : Solves n a c) (i : ℕ) (hi : i ≤ n) :
    |c i| ≤ radius a := by
  have he : ∑ j ∈ range (n+1), c j ^ 2 = a 0 := by simpa [sq] using h 0 (Nat.zero_le _)
  have hl : c i ^ 2 ≤ a 0 := by
    rw [← he]
    exact single_le_sum (fun j _ => sq_nonneg (c j)) (mem_range.mpr (by omega))
  have hb : (c i).natAbs ^ 2 ≤ (a 0).toNat := by
    have hc : ((c i).natAbs : ℤ)^2 ≤ ((a 0).toNat : ℤ) := by
      rw [Int.natAbs_sq]; omega
    exact_mod_cast hc
  rw [radius, ← Int.natCast_natAbs]
  exact_mod_cast Nat.le_sqrt'.mpr hb

def interval (r : ℤ) := (range (2*r.toNat+1)).image (fun i : ℕ => (i : ℤ) - r)

lemma inside {v r : ℤ} (h : |v| ≤ r) : v ∈ interval r := by
  obtain ⟨hu,hv⟩ := abs_le.mp h
  exact mem_image.mpr ⟨(v+r).toNat,mem_range.mpr (by omega),by omega⟩

def solutions (n : ℕ) (a : ℕ → ℤ) : Finset (Fin (n+1) → ℤ) :=
  (Fintype.piFinset (fun _ : Fin (n+1) => interval (radius a))).filter
    (fun c => ∀ j : Fin (n+1), ∑ i ∈ range (n+1-j.val), pad c i * pad c (i+j.val) = a j.val)

theorem exact_list (n : ℕ) (a : ℕ → ℤ) (c : Fin (n+1) → ℤ) :
    c ∈ solutions n a ↔ Solves n a (pad c) := by
  rw [solutions, mem_filter]
  constructor
  · exact fun h j hj => h.2 ⟨j,by omega⟩
  · intro h
    refine ⟨Fintype.mem_piFinset.mpr (fun i => inside ?_),
      fun j => h j.val (Nat.le_of_lt_succ j.isLt)⟩
    have hb := bound h i (Nat.le_of_lt_succ i.isLt)
    simpa [pad,i.isLt] using hb

theorem criterion (n : ℕ) (a : ℕ → ℤ) :
    (∃ c, Solves n a c) ↔ (solutions n a).Nonempty := by
  constructor
  · rintro ⟨c,h⟩
    refine ⟨fun i => c i, (exact_list _ _ _).mpr ?_⟩
    intro j hj
    rw [← h j hj]
    refine sum_congr rfl ?_
    intro i hi
    have := mem_range.mp hi
    simp [pad,show i < n+1 by omega,show i+j < n+1 by omega]
  · rintro ⟨c,h⟩
    exact ⟨pad c,(exact_list _ _ _).mp h⟩

end Reciprocal
