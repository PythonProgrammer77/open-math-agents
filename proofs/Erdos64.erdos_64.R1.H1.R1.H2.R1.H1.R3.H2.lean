import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H2_R1_H1_R3
import Mathlib.Combinatorics.SimpleGraph.Trails
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-! A parity certificate with as many steps as edges extracts a trail.
The incidence count bounds force each vertex to occur at most once. -/

open SimpleGraph Finset
open scoped Classical BigOperators
namespace PP77Trail
variable {V : Type} [Fintype V]
noncomputable def adj (S : Finset (Sym2 V)) : Matrix V V (ZMod 2) :=
  Matrix.of (fun i j => if s(i,j) ∈ S then 1 else 0)
noncomputable def coeff (n : ℕ) (S : Finset (Sym2 V)) (a b : V) : ZMod 2 :=
  ∑ T ∈ S.powerset, (adj T ^ n) a b

private theorem partialSum {α : Type} [DecidableEq α] (S : Finset α) (e : α) (f : Finset α → ZMod 2) :
    (∑ T ∈ S.powerset, (if e ∈ T then f T else 0)) =
    (∑ T ∈ S.powerset, f T) - ∑ T ∈ (S.erase e).powerset, f T := by
  classical
  have h : S.powerset.filter (fun T => e ∉ T) = (S.erase e).powerset := by
    ext T
    simp only [mem_filter, mem_powerset]
    exact ⟨fun ⟨hS, hn⟩ x hx => mem_erase.mpr ⟨fun he => hn (he ▸ hx), hS hx⟩,
      fun hS => ⟨fun x hx => (mem_erase.mp (hS hx)).2,
        fun he => (mem_erase.mp (hS he)).1 rfl⟩⟩
  rw [← Finset.sum_filter, ← h, eq_sub_iff_add_eq]
  exact Finset.sum_filter_add_sum_filter_not _ _ _

private theorem step (n : ℕ) (S : Finset (Sym2 V)) (a b : V) :
    coeff (n+1) S a b = ∑ c : V, (coeff n S c b - coeff n (S.erase s(a,c)) c b) := by
  classical
  unfold coeff
  simp_rw [pow_succ', Matrix.mul_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  calc
    _ = ∑ T ∈ S.powerset, (if s(a,c) ∈ T then (adj T ^ n) c b else 0) := by
      apply Finset.sum_congr rfl
      intro T _
      by_cases h : s(a,c) ∈ T <;> simp [adj, h]
    _ = _ := partialSum S s(a,c) (fun T => (adj T ^ n) c b)

private theorem short (n : ℕ) (S : Finset (Sym2 V)) (a b : V) (h : n < S.card) :
    coeff n S a b = 0 := by
  classical
  induction n generalizing S a b with
  | zero =>
    have htwo : (2 : ZMod 2) = 0 := by decide
    simp [coeff, Finset.card_powerset, nsmul_eq_mul, htwo, ne_of_gt h]
  | succ n ih =>
    rw [step]
    apply Finset.sum_eq_zero
    intro c _
    have low := Finset.pred_card_le_card_erase (a := s(a,c)) (s := S)
    rw [ih S c b (by omega), ih (S.erase s(a,c)) c b (by omega), sub_self]

private theorem incidences {G : SimpleGraph V} {a b : V} (p : G.Walk a b) (x : V) :
    2 * p.support.count x = (p.edges.countP (fun e => x ∈ e)) +
      (if x = a then 1 else 0) + (if x = b then 1 else 0) := by
  classical
  induction p with
  | @nil u => by_cases h : x = u <;> simp_all [eq_comm]
  | @cons a c b hac p ih =>
    have hn := hac.ne
    by_cases ha : x = a <;> by_cases hc : x = c <;>
      simp_all [Walk.support_cons, Walk.edges_cons, List.count_cons, List.countP_cons, Sym2.mem_iff, eq_comm (a := a) (b := x)] <;> omega

private theorem extract {G : SimpleGraph V} (n : ℕ) (S : Finset (Sym2 V)) (a b : V)
    (hs : S.card = n) (he : ∀ e ∈ S, e ∈ G.edgeSet) (hn : coeff n S a b ≠ 0) :
    ∃ p : G.Walk a b, p.IsTrail ∧ p.edges.toFinset = S ∧ p.length = n := by
  classical
  induction n generalizing a b S with
  | zero =>
    have hempty : S = ∅ := Finset.card_eq_zero.mp hs
    subst S
    have h : a = b := by
      by_contra h
      exact hn (by simp [coeff, Matrix.one_apply, h])
    subst b
    exact ⟨.nil, Walk.IsTrail.nil, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ : ∃ c : V, coeff n S c b - coeff n (S.erase s(a,c)) c b ≠ 0 := by
      by_contra! hz
      exact hn (by rw [step]; exact Finset.sum_eq_zero (fun c _ => hz c))
    have hmem : s(a,c) ∈ S := by
      by_contra h
      exact hc (by rw [Finset.erase_eq_of_notMem h, sub_self])
    have hnext : coeff n (S.erase s(a,c)) c b ≠ 0 := by
      intro h
      exact hc (by rw [short n S c b (by omega), h, sub_self])
    have hcard := Finset.card_erase_of_mem hmem
    obtain ⟨p, ht, hedges, hlen⟩ := ih (S.erase s(a,c)) c b (by omega)
      (fun e h => he e (Finset.mem_of_mem_erase h)) hnext
    have hac : G.Adj a c := he _ hmem
    have hfresh : s(a,c) ∉ p.edges := by
      intro h
      have := List.mem_toFinset.mpr h
      rw [hedges] at this
      exact Finset.notMem_erase _ _ this
    exact ⟨.cons hac p, ht.cons hac hfresh, by simp [Walk.edges_cons, hedges, hmem],
      by simp [hlen]⟩

end PP77Trail

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H2_R1_H1_R3.H2 := by
  classical
  intro V G _ a b S hab he hv ha hb hm
  obtain ⟨p, ht, hS, hp⟩ := PP77Trail.extract S.card S a b rfl he hm
  refine ⟨p, p.isPath_def.mpr (List.nodup_iff_count_le_one.mpr ?_), hp⟩
  intro x
  have counts := PP77Trail.incidences p x
  have hcard := ht.edges_nodup.card_eq_countP (P := fun e => x ∈ e)
  rw [hS] at hcard
  rw [← hcard] at counts
  by_cases hx : x = a
  · subst x
    simp [hab] at counts
    omega
  by_cases hy : x = b
  · subst x
    simp [hx] at counts
    omega
  simp [hx, hy] at counts
  have := hv x
  omega

