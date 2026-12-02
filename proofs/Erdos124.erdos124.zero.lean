import FormalConjectures.ErdosProblems.«124»

-- Problem: Erdős Problem 124 — zero
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/124.lean:48 (declaration Erdos124.erdos124.zero)
-- Credit: @LordMike (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Finset

namespace OMA

theorem brown {α : Type*} [DecidableEq α] (w : α → ℕ) (s : Finset α) :
    (∀ a ∈ s, w a ≤ 1 + ∑ b ∈ s.filter (fun b => w b < w a), w b) →
      ∀ n ≤ ∑ b ∈ s, w b, ∃ t ⊆ s, ∑ b ∈ t, w b = n := by
  induction s using induction_on_max_value w with
  | empty =>
    intro _ n hn
    exact ⟨∅, by simp, by simp at hn; simp [hn]⟩
  | insert a s ha hmax ih =>
    intro h n hn
    have h' : ∀ x ∈ s, w x ≤ 1 + ∑ b ∈ s.filter (fun b => w b < w x), w b := by
      intro x hx
      have := h x (mem_insert_of_mem hx)
      rwa [filter_insert, if_neg (not_lt.2 (hmax x hx))] at this
    have ha' := h a (mem_insert_self a s)
    rw [filter_insert, if_neg (lt_irrefl _)] at ha'
    have hle : ∑ b ∈ s.filter (fun b => w b < w a), w b ≤ ∑ b ∈ s, w b :=
      sum_le_sum_of_subset (filter_subset _ _)
    rw [sum_insert ha] at hn
    by_cases hns : n ≤ ∑ b ∈ s, w b
    · obtain ⟨t, hts, rfl⟩ := ih h' n hns
      exact ⟨t, hts.trans (subset_insert _ _), rfl⟩
    · obtain ⟨t, hts, ht⟩ := ih h' (n - w a) (by omega)
      refine ⟨insert a t, insert_subset_insert _ hts, ?_⟩
      rw [sum_insert (fun hat => ha (hts hat)), ht]
      omega

theorem geo (e x X : ℕ) (he : 2 ≤ e) (hx : x < X) :
    (x : ℚ) - 1 ≤ (∑ j ∈ (range X).filter (fun j => e ^ j < x), (e : ℚ) ^ j) * (e - 1) := by
  have hex : ∃ t, x ≤ e ^ t := ⟨x, (Nat.lt_pow_self (by omega)).le⟩
  have hpow := Nat.find_spec hex
  have hfil : (range X).filter (fun j => e ^ j < x) = range (Nat.find hex) := by
    ext j
    simp only [mem_filter, mem_range]
    constructor
    · intro ⟨_, hj⟩
      exact lt_of_not_ge (fun h => hj.not_ge (hpow.trans (Nat.pow_le_pow_right (by omega) h)))
    · intro hj
      have hlt := lt_of_not_ge (Nat.find_min hex hj)
      exact ⟨((Nat.lt_pow_self (by omega : 1 < e)).trans hlt).trans hx, hlt⟩
  rw [hfil, geom_sum_mul]
  exact sub_le_sub_right (by exact_mod_cast hpow) _

theorem key (D : Finset ℕ) (hD : ∀ d ∈ D, 3 ≤ d) (hsum : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (x X : ℕ) (hx1 : 1 ≤ x) (hx : x < X) :
    x ≤ 1 + ∑ b ∈ ((D ×ˢ range X).filter (fun p : ℕ × ℕ => p.1 ^ p.2 < X)).filter
      (fun b : ℕ × ℕ => b.1 ^ b.2 < x), b.1 ^ b.2 := by
  simp_rw [filter_filter, and_iff_right_of_imp (fun h => lt_trans h hx), sum_filter, sum_product,
    ← sum_filter]
  have h := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr (by exact_mod_cast hx1) : 0 ≤ (x : ℚ) - 1)
  rw [mul_one, mul_sum] at h
  have bound := h.trans (sum_le_sum (g := fun e => ∑ j ∈ (range X).filter (fun j => e ^ j < x),
      (e : ℚ) ^ j) (fun e he => by
    have he' : 1 < e := by have := hD e he; omega
    rw [← div_eq_mul_inv, div_le_iff₀ (sub_pos.mpr (by exact_mod_cast he'))]
    exact geo e x X he' hx))
  rw [sub_le_iff_le_add, add_comm] at bound
  exact_mod_cast bound

end OMA

theorem OMA.solution : type_of% @Erdos124.erdos124.zero := by
  intro D hD hsum
  refine Filter.Eventually.of_forall (fun n => ?_)
  classical
  let w (p : ℕ × ℕ) := p.1 ^ p.2
  let s := (D ×ˢ range (n + 2)).filter (fun p => w p < n + 2)
  have bound (x : ℕ) (h : 1 ≤ x) (hx : x < n + 2) :
      x ≤ 1 + ∑ p ∈ s.filter (fun p => w p < x), w p := OMA.key D hD hsum x _ h hx
  have hcond (a) (ha : a ∈ s) := bound (w a) (by
    have := hD a.1 (mem_product.1 (mem_filter.1 ha).1).1
    exact Nat.one_le_pow _ _ (by omega)) (mem_filter.1 ha).2
  have hn := bound (n + 1) (by omega) (by omega)
  have hle := sum_le_sum_of_subset (f := w) (filter_subset (fun p => w p < n + 1) s)
  obtain ⟨t, hts, htn⟩ := OMA.brown w s hcond n (by omega)
  rw [Set.mem_finsetSum]
  have hmaps : ∀ p ∈ t, p.1 ∈ D := fun p hp =>
    (mem_product.1 (mem_filter.1 (hts hp)).1).1
  refine ⟨fun d => ∑ p ∈ t.filter (fun p => p.1 = d), p.1 ^ p.2, ?_, ?_⟩
  · intro d _
    refine ⟨(t.filter (fun p => p.1 = d)).image Prod.snd, fun _ _ => Nat.zero_le _, ?_⟩
    rw [sum_image]
    · apply sum_congr rfl
      intro p hp
      rw [(mem_filter.1 hp).2]
    · intro p hp q hq hpq
      have h1 := (mem_filter.1 hp).2
      have h2 := (mem_filter.1 hq).2
      exact Prod.ext (h1.trans h2.symm) hpq
  · rw [sum_fiberwise_of_maps_to hmaps]
    exact htn
