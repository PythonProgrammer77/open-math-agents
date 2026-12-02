import OMAReductions.R_Erdos1154_erdos_1154_parts_i_R2
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.Real.OfDigits
import Mathlib.Probability.Distributions.Uniform
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Topology.Instances.Real.Lemmas
 
/-! Counterexample to multiplicative thickening of every additive subgroup without dimensional growth.
The Erdős–Volkmann construction below is from the merged proof of the group variant by
Kinton (commit d49c887b65). The Edgar–Miller argument is from the merged analytic ring
variant by Ian Qvist (commit 8d07e3502d). The analytic ring closure, the choice of a
half-dimensional witness and the resulting disproof of H2 are assembled here. -/

/-!
# Erdős Problem 1154 (Additive group of given Hausdorff dimension)

Proves `Erdos1154.erdos_1154.variants.group`: for every `a ∈ [0, 1]`, there exists
an `AddSubgroup ℝ` with Hausdorff dimension `a`.
-/

open scoped ENNReal NNReal BigOperators Topology
open Set MeasureTheory Filter Metric

namespace Erdos1154GroupProof

local instance (n : ℕ) : MeasurableSpace (Fin n) := ⊤

private lemma measurableSpace_fin_eq_top (n : ℕ) :
    (inferInstance : MeasurableSpace (Fin n)) = ⊤ := rfl

private def q (j₀ j : ℕ) : ℕ := 2 ^ (j + j₀)

private def Q (j₀ n : ℕ) : ℕ := ∏ j ∈ Finset.range n, q j₀ j

private noncomputable def D (j₀ : ℕ) (α : ℝ) (j : ℕ) : ℕ := Nat.floor ((q j₀ j : ℝ) ^ α)

private noncomputable def P (j₀ : ℕ) (α : ℝ) (n : ℕ) : ℕ := ∏ j ∈ Finset.range n, D j₀ α j

private lemma q_pos (j₀ j : ℕ) : 0 < q j₀ j := by
  unfold q
  positivity

private lemma q_cast (j₀ j : ℕ) : (q j₀ j : ℝ) = (2 : ℝ) ^ ((j + j₀ : ℕ) : ℝ) := by
  unfold q
  simp only [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]

private lemma Q_zero (j₀ : ℕ) : Q j₀ 0 = 1 := by
  simp [Q]

private lemma Q_succ (j₀ n : ℕ) : Q j₀ (n + 1) = Q j₀ n * q j₀ n := by
  simp [Q, Finset.prod_range_succ]

private lemma Q_pos (j₀ n : ℕ) : 0 < Q j₀ n := by
  unfold Q
  exact Finset.prod_pos fun j _ => q_pos j₀ j

private lemma Q_mono (j₀ : ℕ) {m n : ℕ} (h : m ≤ n) : Q j₀ m ≤ Q j₀ n := by
  unfold Q
  exact Finset.prod_le_prod_of_subset_of_one_le' (Finset.range_mono h)
    fun j _ _ => q_pos j₀ j

private lemma Q_ge_pow_sum (j₀ n : ℕ) : 2 ^ (n * (n - 1) / 2) ≤ Q j₀ n := by
  unfold Q q
  have h1 : ∏ j ∈ Finset.range n, 2 ^ j ≤ ∏ j ∈ Finset.range n, 2 ^ (j + j₀) := by
    refine Finset.prod_le_prod' fun j _ => ?_
    exact Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right j j₀)
  rw [Finset.prod_pow_eq_pow_sum, Finset.sum_range_id] at h1
  exact h1

private lemma exists_j₀ {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ j₀ : ℕ, 8 ≤ (2 : ℝ) ^ ((1 - α) * (j₀ : ℝ)) ∧ 2 ≤ (2 : ℝ) ^ (α * (j₀ : ℝ)) := by
  have h1 : Tendsto (fun n : ℕ => (2 : ℝ) ^ ((1 - α) * (n : ℝ))) atTop atTop := by
    have hb : 1 < (2 : ℝ) ^ (1 - α) := Real.one_lt_rpow (by norm_num) (sub_pos.2 hα1)
    have ht := tendsto_pow_atTop_atTop_of_one_lt hb
    refine ht.congr fun n => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have h2 : Tendsto (fun n : ℕ => (2 : ℝ) ^ (α * (n : ℝ))) atTop atTop := by
    have hb : 1 < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα0
    have ht := tendsto_pow_atTop_atTop_of_one_lt hb
    refine ht.congr fun n => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 (h1.eventually_ge_atTop 8)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1 (h2.eventually_ge_atTop 2)
  exact ⟨max N₁ N₂, hN₁ _ (le_max_left _ _), hN₂ _ (le_max_right _ _)⟩

private lemma rpow_one_sub_ge_eight {α : ℝ} (hα1 : α < 1) {j₀ : ℕ}
    (hj₀ : 8 ≤ (2 : ℝ) ^ ((1 - α) * (j₀ : ℝ))) (j : ℕ) :
    8 ≤ (q j₀ j : ℝ) ^ (1 - α) := by
  rw [q_cast, ← Real.rpow_mul (by norm_num), mul_comm ((j + j₀ : ℕ) : ℝ) (1 - α)]
  refine hj₀.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 hα1.le)
  exact_mod_cast Nat.le_add_left j₀ j

private lemma rpow_alpha_ge_two {α : ℝ} (hα0 : 0 < α) {j₀ : ℕ}
    (hj₀ : 2 ≤ (2 : ℝ) ^ (α * (j₀ : ℝ))) (j : ℕ) :
    2 ≤ (q j₀ j : ℝ) ^ α := by
  rw [q_cast, ← Real.rpow_mul (by norm_num), mul_comm ((j + j₀ : ℕ) : ℝ) α]
  refine hj₀.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  refine mul_le_mul_of_nonneg_left ?_ hα0.le
  exact_mod_cast Nat.le_add_left j₀ j

private lemma D_ge_two {α : ℝ} (hα0 : 0 < α) {j₀ : ℕ}
    (hj₀ : 2 ≤ (2 : ℝ) ^ (α * (j₀ : ℝ))) (j : ℕ) :
    2 ≤ D j₀ α j := by
  unfold D
  exact Nat.le_floor (rpow_alpha_ge_two hα0 hj₀ j)

private lemma D_pos {α : ℝ} (hα0 : 0 < α) {j₀ : ℕ}
    (hj₀ : 2 ≤ (2 : ℝ) ^ (α * (j₀ : ℝ))) (j : ℕ) :
    0 < D j₀ α j :=
  lt_of_lt_of_le (by norm_num) (D_ge_two hα0 hj₀ j)

private lemma D_le_rpow {j₀ : ℕ} {α : ℝ} (j : ℕ) :
    (D j₀ α j : ℝ) ≤ (q j₀ j : ℝ) ^ α := by
  unfold D
  exact Nat.floor_le (by positivity)

private lemma rpow_div_two_le_D {α : ℝ} (hα0 : 0 < α) {j₀ : ℕ}
    (hj₀ : 2 ≤ (2 : ℝ) ^ (α * (j₀ : ℝ))) (j : ℕ) :
    (q j₀ j : ℝ) ^ α / 2 ≤ (D j₀ α j : ℝ) := by
  have h1 : (q j₀ j : ℝ) ^ α < (D j₀ α j : ℝ) + 1 := by
    unfold D
    exact Nat.lt_floor_add_one _
  have h2 : (1 : ℝ) ≤ (D j₀ α j : ℝ) := by
    exact_mod_cast le_trans (by norm_num) (D_ge_two hα0 hj₀ j)
  linarith

private lemma D_le_q_div_eight {α : ℝ} (hα1 : α < 1) {j₀ : ℕ}
    (hj₀ : 8 ≤ (2 : ℝ) ^ ((1 - α) * (j₀ : ℝ))) (j : ℕ) :
    (D j₀ α j : ℝ) ≤ (q j₀ j : ℝ) / 8 := by
  have hq : 0 < (q j₀ j : ℝ) := by exact_mod_cast q_pos j₀ j
  have h8 : (8 : ℝ) ≤ (q j₀ j : ℝ) ^ (1 - α) := rpow_one_sub_ge_eight hα1 hj₀ j
  have hmul : (q j₀ j : ℝ) ^ α * (q j₀ j : ℝ) ^ (1 - α) = (q j₀ j : ℝ) := by
    rw [← Real.rpow_add hq, add_sub_cancel, Real.rpow_one]
  have hD : (D j₀ α j : ℝ) ≤ (q j₀ j : ℝ) ^ α := D_le_rpow j
  rw [le_div_iff₀ (by norm_num)]
  calc
    (D j₀ α j : ℝ) * 8 ≤ (q j₀ j : ℝ) ^ α * (q j₀ j : ℝ) ^ (1 - α) :=
      mul_le_mul hD h8 (by norm_num) (by positivity)
    _ = (q j₀ j : ℝ) := hmul

private lemma eight_le_q {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {j₀ : ℕ}
    (hj₀1 : 8 ≤ (2 : ℝ) ^ ((1 - α) * (j₀ : ℝ)))
    (hj₀2 : 2 ≤ (2 : ℝ) ^ (α * (j₀ : ℝ))) (j : ℕ) :
    8 ≤ q j₀ j := by
  have h1 : (2 : ℝ) ≤ (D j₀ α j : ℝ) := by exact_mod_cast D_ge_two hα0 hj₀2 j
  have h2 : (D j₀ α j : ℝ) ≤ (q j₀ j : ℝ) / 8 := D_le_q_div_eight hα1 hj₀1 j
  have h4 : (8 : ℝ) ≤ (q j₀ j : ℝ) := by linarith
  exact_mod_cast h4

private lemma Q_ge_eight_pow {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {j₀ : ℕ}
    (hj₀1 : 8 ≤ (2 : ℝ) ^ ((1 - α) * (j₀ : ℝ)))
    (hj₀2 : 2 ≤ (2 : ℝ) ^ (α * (j₀ : ℝ))) (n : ℕ) :
    8 ^ n ≤ Q j₀ n := by
  unfold Q
  calc
    8 ^ n = ∏ _j ∈ Finset.range n, 8 := by simp
    _ ≤ ∏ j ∈ Finset.range n, q j₀ j :=
      Finset.prod_le_prod' fun j _ => eight_le_q hα0 hα1 hj₀1 hj₀2 j

private lemma P_zero (j₀ : ℕ) (α : ℝ) : P j₀ α 0 = 1 := by
  simp [P]

private lemma P_succ (j₀ : ℕ) (α : ℝ) (n : ℕ) : P j₀ α (n + 1) = P j₀ α n * D j₀ α n := by
  simp [P, Finset.prod_range_succ]

private lemma P_pos {α : ℝ} (hα0 : 0 < α) {j₀ : ℕ}
    (hj₀ : 2 ≤ (2 : ℝ) ^ (α * (j₀ : ℝ))) (n : ℕ) :
    0 < P j₀ α n := by
  unfold P
  exact Finset.prod_pos fun j _ => D_pos hα0 hj₀ j

private lemma P_ge_two_pow {α : ℝ} (hα0 : 0 < α) {j₀ : ℕ}
    (hj₀ : 2 ≤ (2 : ℝ) ^ (α * (j₀ : ℝ))) (n : ℕ) :
    2 ^ n ≤ P j₀ α n := by
  unfold P
  calc
    2 ^ n = ∏ _j ∈ Finset.range n, 2 := by simp
    _ ≤ ∏ j ∈ Finset.range n, D j₀ α j :=
      Finset.prod_le_prod' fun j _ => D_ge_two hα0 hj₀ j

private lemma P_ge_Q_rpow {α : ℝ} (hα0 : 0 < α) {j₀ : ℕ}
    (hj₀ : 2 ≤ (2 : ℝ) ^ (α * (j₀ : ℝ))) (n : ℕ) :
    (Q j₀ n : ℝ) ^ α / (2 : ℝ) ^ n ≤ (P j₀ α n : ℝ) := by
  unfold P Q
  push_cast
  rw [← Real.finsetProd_rpow _ _ fun j _ => by positivity]
  rw [div_eq_mul_one_div, one_div, ← inv_pow]
  have hcard : (2 : ℝ)⁻¹ ^ n = ∏ _j ∈ Finset.range n, (2 : ℝ)⁻¹ := by simp
  rw [hcard, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun j _ => by positivity) (fun j _ => ?_)
  rw [← div_eq_mul_inv]
  exact rpow_div_two_le_D hα0 hj₀ j

private abbrev Ω (j₀ : ℕ) (α : ℝ) : Type := ∀ j : ℕ, Fin (D j₀ α j)

private noncomputable def term (j₀ : ℕ) (α : ℝ) (d : Ω j₀ α) (j : ℕ) : ℝ :=
  ((d j : ℕ) : ℝ) / (Q j₀ (j + 1) : ℝ)

private lemma term_nonneg (j₀ : ℕ) (α : ℝ) (d : Ω j₀ α) (j : ℕ) :
    0 ≤ term j₀ α d j := by
  unfold term
  positivity

private lemma term_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {j₀ : ℕ}
    (hj₀1 : 8 ≤ (2 : ℝ) ^ ((1 - α) * (j₀ : ℝ)))
    (hj₀2 : 2 ≤ (2 : ℝ) ^ (α * (j₀ : ℝ)))
    (d : Ω j₀ α) (j : ℕ) :
    term j₀ α d j ≤ (1 / 8 : ℝ) * (1 / 8 : ℝ) ^ j := by
  unfold term
  have hd : ((d j : ℕ) : ℝ) ≤ (D j₀ α j : ℝ) := by exact_mod_cast (d j).isLt.le
  have hD : (D j₀ α j : ℝ) ≤ (q j₀ j : ℝ) / 8 := D_le_q_div_eight hα1 hj₀1 j
  have hQ : (8 : ℝ) ^ j ≤ (Q j₀ j : ℝ) := by exact_mod_cast Q_ge_eight_pow hα0 hα1 hj₀1 hj₀2 j
  have hQpos : (0 : ℝ) < (Q j₀ j : ℝ) := by exact_mod_cast Q_pos j₀ j
  have hqpos : (0 : ℝ) < (q j₀ j : ℝ) := by exact_mod_cast q_pos j₀ j
  rw [Q_succ, Nat.cast_mul]
  calc
    ((d j : ℕ) : ℝ) / ((Q j₀ j : ℝ) * (q j₀ j : ℝ))
        ≤ ((q j₀ j : ℝ) / 8) / ((Q j₀ j : ℝ) * (q j₀ j : ℝ)) := by
          gcongr
          exact hd.trans hD
    _ = 1 / (8 * (Q j₀ j : ℝ)) := by
          field_simp
    _ ≤ 1 / (8 * (8 : ℝ) ^ j) := by
          gcongr
    _ = (1 / 8 : ℝ) * (1 / 8 : ℝ) ^ j := by
          simp only [one_div, mul_inv, inv_pow]

private lemma summable_term {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {j₀ : ℕ}
    (hj₀1 : 8 ≤ (2 : ℝ) ^ ((1 - α) * (j₀ : ℝ)))
    (hj₀2 : 2 ≤ (2 : ℝ) ^ (α * (j₀ : ℝ)))
    (d : Ω j₀ α) :
    Summable (term j₀ α d) := by
  refine Summable.of_nonneg_of_le (term_nonneg j₀ α d) (term_le hα0 hα1 hj₀1 hj₀2 d) ?_
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 8 : ℝ) < 1)).mul_left (1 / 8)

private noncomputable def π (j₀ : ℕ) (α : ℝ) (d : Ω j₀ α) : ℝ :=
  ∑' j : ℕ, term j₀ α d j

private lemma measurable_π {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {j₀ : ℕ}
    (hj₀1 : 8 ≤ (2 : ℝ) ^ ((1 - α) * (j₀ : ℝ)))
    (hj₀2 : 2 ≤ (2 : ℝ) ^ (α * (j₀ : ℝ))) :
    Measurable (π j₀ α) := by
  have h_lim : ∀ d : Ω j₀ α,
      Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, term j₀ α d j) atTop (𝓝 (π j₀ α d)) :=
    fun d => (summable_term hα0 hα1 hj₀1 hj₀2 d).hasSum.tendsto_sum_nat
  refine measurable_of_tendsto_metrizable (f := fun N d => ∑ j ∈ Finset.range N, term j₀ α d j)
    (fun N => ?_) (tendsto_pi_nhds.2 h_lim)
  refine Finset.measurable_sum _ fun j _ => ?_
  have hcoord : Measurable (fun d : Ω j₀ α => d j) := measurable_pi_apply j
  exact Measurable.comp (measurable_from_top (f := fun x : Fin (D j₀ α j) =>
    ((x : ℕ) : ℝ) / (Q j₀ (j + 1) : ℝ))) hcoord

private lemma tail_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {j₀ : ℕ}
    (hj₀1 : 8 ≤ (2 : ℝ) ^ ((1 - α) * (j₀ : ℝ)))
    (hj₀2 : 2 ≤ (2 : ℝ) ^ (α * (j₀ : ℝ)))
    (d : Ω j₀ α) (N : ℕ) :
    0 ≤ ∑' r : ℕ, term j₀ α d (N + r) ∧
      ∑' r : ℕ, term j₀ α d (N + r) ≤ 1 / (7 * (Q j₀ N : ℝ)) := by
  have hs : Summable (fun r : ℕ => term j₀ α d (N + r)) :=
    (summable_term hα0 hα1 hj₀1 hj₀2 d).comp_injective (add_right_injective N)
  refine ⟨tsum_nonneg fun r => term_nonneg j₀ α d (N + r), ?_⟩
  have h_le : ∀ r : ℕ, term j₀ α d (N + r) ≤ (1 / (8 * (Q j₀ N : ℝ))) * (1 / 8 : ℝ) ^ r := by
    intro r
    unfold term
    have hd : ((d (N + r) : ℕ) : ℝ) ≤ (q j₀ (N + r) : ℝ) / 8 :=
      (Nat.cast_le.2 (d (N + r)).isLt.le).trans (D_le_q_div_eight hα1 hj₀1 (N + r))
    have hQ_split : Q j₀ (N + r) = Q j₀ N * ∏ k ∈ Finset.range r, q j₀ (N + k) := by
      unfold Q
      rw [Finset.prod_range_add]
    have h_prod : (8 : ℝ) ^ r ≤ (∏ k ∈ Finset.range r, q j₀ (N + k) : ℕ) := by
      have : 8 ^ r ≤ ∏ k ∈ Finset.range r, q j₀ (N + k) := by
        calc
          8 ^ r = ∏ _k ∈ Finset.range r, 8 := by simp
          _ ≤ ∏ k ∈ Finset.range r, q j₀ (N + k) :=
            Finset.prod_le_prod' fun k _ => eight_le_q hα0 hα1 hj₀1 hj₀2 (N + k)
      exact_mod_cast this
    have hQN : (0 : ℝ) < (Q j₀ N : ℝ) := by exact_mod_cast Q_pos j₀ N
    have hqr : (0 : ℝ) < (q j₀ (N + r) : ℝ) := by exact_mod_cast q_pos j₀ (N + r)
    rw [Q_succ, hQ_split, Nat.cast_mul, Nat.cast_mul]
    calc
      ((d (N + r) : ℕ) : ℝ) / ((Q j₀ N : ℝ) * (∏ k ∈ Finset.range r, q j₀ (N + k) : ℕ) * (q j₀ (N + r) : ℝ))
          ≤ ((q j₀ (N + r) : ℝ) / 8) /
              ((Q j₀ N : ℝ) * (∏ k ∈ Finset.range r, q j₀ (N + k) : ℕ) * (q j₀ (N + r) : ℝ)) := by
            gcongr
      _ = 1 / (8 * (Q j₀ N : ℝ) * (∏ k ∈ Finset.range r, q j₀ (N + k) : ℕ)) := by
            field_simp
      _ ≤ 1 / (8 * (Q j₀ N : ℝ) * (8 : ℝ) ^ r) := by
            gcongr
      _ = (1 / (8 * (Q j₀ N : ℝ))) * (1 / 8 : ℝ) ^ r := by
            simp only [one_div, mul_inv, inv_pow]
  have hs_geom : Summable (fun r : ℕ => (1 / (8 * (Q j₀ N : ℝ))) * (1 / 8 : ℝ) ^ r) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 8 : ℝ) < 1)).mul_left _
  calc
    ∑' r : ℕ, term j₀ α d (N + r)
        ≤ ∑' r : ℕ, (1 / (8 * (Q j₀ N : ℝ))) * (1 / 8 : ℝ) ^ r :=
          Summable.tsum_le_tsum h_le hs hs_geom
    _ = (1 / (8 * (Q j₀ N : ℝ))) * (1 - (1 / 8 : ℝ))⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    _ = 1 / (7 * (Q j₀ N : ℝ)) := by
          ring

private lemma π_split {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {j₀ : ℕ}
    (hj₀1 : 8 ≤ (2 : ℝ) ^ ((1 - α) * (j₀ : ℝ)))
    (hj₀2 : 2 ≤ (2 : ℝ) ^ (α * (j₀ : ℝ)))
    (d : Ω j₀ α) (N : ℕ) :
    π j₀ α d = (∑ j ∈ Finset.range N, term j₀ α d j) + ∑' r : ℕ, term j₀ α d (N + r) := by
  unfold π
  simpa [add_comm] using ((summable_term hα0 hα1 hj₀1 hj₀2 d).sum_add_tsum_nat_add N).symm

private lemma π_sep {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {j₀ : ℕ}
    (hj₀1 : 8 ≤ (2 : ℝ) ^ ((1 - α) * (j₀ : ℝ)))
    (hj₀2 : 2 ≤ (2 : ℝ) ^ (α * (j₀ : ℝ)))
    {d d' : Ω j₀ α} {j₁ : ℕ} (h_eq : ∀ j < j₁, d j = d' j) (h_ne : d j₁ ≠ d' j₁) :
    1 / (2 * (Q j₀ (j₁ + 1) : ℝ)) ≤ |π j₀ α d - π j₀ α d'| := by
  rw [π_split hα0 hα1 hj₀1 hj₀2 d (j₁ + 1), π_split hα0 hα1 hj₀1 hj₀2 d' (j₁ + 1)]
  have hsum : ∑ j ∈ Finset.range (j₁ + 1), term j₀ α d j -
      ∑ j ∈ Finset.range (j₁ + 1), term j₀ α d' j =
      term j₀ α d j₁ - term j₀ α d' j₁ := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hp : ∑ j ∈ Finset.range j₁, term j₀ α d j = ∑ j ∈ Finset.range j₁, term j₀ α d' j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [term, h_eq j (Finset.mem_range.1 hj)]
    linarith
  have hQpos : (0 : ℝ) < (Q j₀ (j₁ + 1) : ℝ) := by exact_mod_cast Q_pos j₀ (j₁ + 1)
  have h_main : 1 / (Q j₀ (j₁ + 1) : ℝ) ≤ |term j₀ α d j₁ - term j₀ α d' j₁| := by
    unfold term
    rw [← sub_div, abs_div, abs_of_pos hQpos]
    refine div_le_div_of_nonneg_right ?_ hQpos.le
    have hne_nat : (d j₁ : ℕ) ≠ (d' j₁ : ℕ) := fun h => h_ne (Fin.ext h)
    have h_abs : (1 : ℤ) ≤ |(d j₁ : ℤ) - (d' j₁ : ℤ)| :=
      Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast hne_nat))
    exact_mod_cast h_abs
  have ht1 := tail_bound hα0 hα1 hj₀1 hj₀2 d (j₁ + 1)
  have ht2 := tail_bound hα0 hα1 hj₀1 hj₀2 d' (j₁ + 1)
  have h_tail : |∑' r : ℕ, term j₀ α d (j₁ + 1 + r) - ∑' r : ℕ, term j₀ α d' (j₁ + 1 + r)| ≤
      1 / (7 * (Q j₀ (j₁ + 1) : ℝ)) := by
    rw [abs_sub_le_iff]
    constructor <;> linarith
  have h_tri : |term j₀ α d j₁ - term j₀ α d' j₁| -
      |∑' r : ℕ, term j₀ α d (j₁ + 1 + r) - ∑' r : ℕ, term j₀ α d' (j₁ + 1 + r)| ≤
      |((∑ j ∈ Finset.range (j₁ + 1), term j₀ α d j + ∑' r : ℕ, term j₀ α d (j₁ + 1 + r)) -
        (∑ j ∈ Finset.range (j₁ + 1), term j₀ α d' j + ∑' r : ℕ, term j₀ α d' (j₁ + 1 + r)))| := by
    have heq : (∑ j ∈ Finset.range (j₁ + 1), term j₀ α d j + ∑' r : ℕ, term j₀ α d (j₁ + 1 + r)) -
        (∑ j ∈ Finset.range (j₁ + 1), term j₀ α d' j + ∑' r : ℕ, term j₀ α d' (j₁ + 1 + r)) =
        (term j₀ α d j₁ - term j₀ α d' j₁) +
          (∑' r : ℕ, term j₀ α d (j₁ + 1 + r) - ∑' r : ℕ, term j₀ α d' (j₁ + 1 + r)) := by
      linarith
    rw [heq]
    calc
      |term j₀ α d j₁ - term j₀ α d' j₁| -
          |∑' r : ℕ, term j₀ α d (j₁ + 1 + r) - ∑' r : ℕ, term j₀ α d' (j₁ + 1 + r)|
          = |term j₀ α d j₁ - term j₀ α d' j₁| -
              |-(∑' r : ℕ, term j₀ α d (j₁ + 1 + r) - ∑' r : ℕ, term j₀ α d' (j₁ + 1 + r))| := by
            rw [abs_neg]
      _ ≤ |(term j₀ α d j₁ - term j₀ α d' j₁) -
            -(∑' r : ℕ, term j₀ α d (j₁ + 1 + r) - ∑' r : ℕ, term j₀ α d' (j₁ + 1 + r))| :=
            abs_sub_abs_le_abs_sub _ _
      _ = |(term j₀ α d j₁ - term j₀ α d' j₁) +
            (∑' r : ℕ, term j₀ α d (j₁ + 1 + r) - ∑' r : ℕ, term j₀ α d' (j₁ + 1 + r))| := by
            rw [sub_neg_eq_add]
  have h_num : 1 / (2 * (Q j₀ (j₁ + 1) : ℝ)) ≤
      1 / (Q j₀ (j₁ + 1) : ℝ) - 1 / (7 * (Q j₀ (j₁ + 1) : ℝ)) := by
    rw [show 1 / (Q j₀ (j₁ + 1) : ℝ) - 1 / (7 * (Q j₀ (j₁ + 1) : ℝ)) =
        (6 / 7 : ℝ) / (Q j₀ (j₁ + 1) : ℝ) by ring]
    rw [show 1 / (2 * (Q j₀ (j₁ + 1) : ℝ)) = (1 / 2 : ℝ) / (Q j₀ (j₁ + 1) : ℝ) by ring]
    refine div_le_div_of_nonneg_right (by norm_num) hQpos.le
  linarith

private lemma π_injective {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {j₀ : ℕ}
    (hj₀1 : 8 ≤ (2 : ℝ) ^ ((1 - α) * (j₀ : ℝ)))
    (hj₀2 : 2 ≤ (2 : ℝ) ^ (α * (j₀ : ℝ))) :
    Function.Injective (π j₀ α) := by
  classical
  intro d d' h
  by_contra hne
  have hex : ∃ j, d j ≠ d' j := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  let j₁ := Nat.find hex
  have hj₁ : d j₁ ≠ d' j₁ := Nat.find_spec hex
  have hmin : ∀ j < j₁, d j = d' j := fun j hj => by
    by_contra hne'
    exact Nat.lt_le_asymm hj (Nat.find_min' hex hne')
  have hsep := π_sep hα0 hα1 hj₀1 hj₀2 hmin hj₁
  rw [h, sub_self, abs_zero] at hsep
  have hpos : (0 : ℝ) < 1 / (2 * (Q j₀ (j₁ + 1) : ℝ)) := by
    have : (0 : ℝ) < (Q j₀ (j₁ + 1) : ℝ) := by exact_mod_cast Q_pos j₀ (j₁ + 1)
    positivity
  linarith

private lemma π_prefix_sep {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {j₀ : ℕ}
    (hj₀1 : 8 ≤ (2 : ℝ) ^ ((1 - α) * (j₀ : ℝ)))
    (hj₀2 : 2 ≤ (2 : ℝ) ^ (α * (j₀ : ℝ)))
    {d d' : Ω j₀ α} {N : ℕ} (hex : ∃ j < N, d j ≠ d' j) :
    1 / (2 * (Q j₀ N : ℝ)) ≤ |π j₀ α d - π j₀ α d'| := by
  classical
  let j₁ := Nat.find hex
  have hj₁_spec := Nat.find_spec hex
  have hj₁_lt : j₁ < N := hj₁_spec.1
  have hj₁_ne : d j₁ ≠ d' j₁ := hj₁_spec.2
  have hmin : ∀ j < j₁, d j = d' j := fun j hj => by
    by_contra hne'
    exact Nat.lt_le_asymm hj (Nat.find_min' hex ⟨hj.trans hj₁_lt, hne'⟩)
  have hsep := π_sep hα0 hα1 hj₀1 hj₀2 hmin hj₁_ne
  have hQle : (Q j₀ (j₁ + 1) : ℝ) ≤ (Q j₀ N : ℝ) := by
    exact_mod_cast Q_mono j₀ (Nat.succ_le_of_lt hj₁_lt)
  have hQpos : (0 : ℝ) < (Q j₀ (j₁ + 1) : ℝ) := by exact_mod_cast Q_pos j₀ (j₁ + 1)
  have h1 : 1 / (2 * (Q j₀ N : ℝ)) ≤ 1 / (2 * (Q j₀ (j₁ + 1) : ℝ)) := by
    gcongr
  exact h1.trans hsep

private def K (j₀ : ℕ) (α : ℝ) : Set ℝ := Set.range (π j₀ α)

private def G (j₀ : ℕ) (α : ℝ) : AddSubgroup ℝ := AddSubgroup.closure (K j₀ α)

private def Km (j₀ : ℕ) (α : ℝ) (m : ℕ) : Set ℝ :=
  {x : ℝ | ∃ (s : Fin m → Bool) (d : Fin m → Ω j₀ α),
    x = ∑ i : Fin m, (if s i then (1 : ℝ) else -1) * π j₀ α (d i)}

private lemma G_subset_iUnion_Km (j₀ : ℕ) (α : ℝ) :
    (G j₀ α : Set ℝ) ⊆ ⋃ m : ℕ, Km j₀ α m := by
  intro x hx
  unfold G at hx
  refine AddSubgroup.closure_induction (p := fun y _ => y ∈ ⋃ m : ℕ, Km j₀ α m)
    (fun y hy => ?_) ?_ (fun y z _ _ hy hz => ?_) (fun y _ hy => ?_) hx
  · rcases hy with ⟨d, rfl⟩
    refine mem_iUnion.2 ⟨1, fun _ => true, fun _ => d, by simp⟩
  · refine mem_iUnion.2 ⟨0, Fin.elim0, Fin.elim0, by simp⟩
  · rcases mem_iUnion.1 hy with ⟨m, s₁, d₁, rfl⟩
    rcases mem_iUnion.1 hz with ⟨n, s₂, d₂, rfl⟩
    refine mem_iUnion.2 ⟨m + n, Fin.addCases s₁ s₂, Fin.addCases d₁ d₂, ?_⟩
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp [Fin.addCases_left]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp [Fin.addCases_right]
  · rcases mem_iUnion.1 hy with ⟨m, s, d, rfl⟩
    refine mem_iUnion.2 ⟨m, fun i => !(s i), d, ?_⟩
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases h : s i <;> simp [h]

private lemma superexp_tendsto_zero {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) (j₀ : ℕ) :
    Tendsto (fun N : ℕ => C ^ N * (Q j₀ N : ℝ) ^ (-δ)) atTop (𝓝 0) := by
  have h_gt : 1 < (2 : ℝ) ^ δ := Real.one_lt_rpow (by norm_num) hδ
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.1
    ((tendsto_pow_atTop_atTop_of_one_lt h_gt).eventually_ge_atTop (C + 1))
  let B : ℝ := ((2 : ℝ) ^ δ) ^ k
  have hB_pos : 0 < B := by positivity
  have hCB : C / B < 1 := by
    rw [div_lt_one hB_pos]
    linarith [hk k le_rfl]
  have h_tend : Tendsto (fun N : ℕ => (C / B) ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hCB
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_tend
    (Eventually.of_forall fun N => by positivity) ?_
  filter_upwards [Filter.eventually_ge_atTop (2 * k + 1)] with N hN
  have h_exp : k * N ≤ N * (N - 1) / 2 := by
    refine Nat.le_div_iff_mul_le (by norm_num) |>.2 ?_
    have h1 : 2 * k ≤ N - 1 := by omega
    calc
      k * N * 2 = 2 * k * N := by ring
      _ ≤ (N - 1) * N := Nat.mul_le_mul_right N h1
      _ = N * (N - 1) := by ring
  have hQ : (2 : ℝ) ^ ((k * N : ℕ) : ℝ) ≤ (Q j₀ N : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast (Nat.pow_le_pow_right (by norm_num) h_exp).trans (Q_ge_pow_sum j₀ N)
  have hB_inv : B⁻¹ = (2 : ℝ) ^ (-(k : ℝ) * δ) := by
    dsimp [B]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num)]
    congr 1
    ring
  have hQ_neg : (Q j₀ N : ℝ) ^ (-δ) ≤ (B⁻¹) ^ N := by
    have h1 : (Q j₀ N : ℝ) ^ (-δ) ≤ ((2 : ℝ) ^ ((k * N : ℕ) : ℝ)) ^ (-δ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hQ (by linarith)
    refine h1.trans_eq ?_
    rw [← Real.rpow_mul (by norm_num)]
    have hexp : ((k * N : ℕ) : ℝ) * (-δ) = (N : ℝ) * (-(k : ℝ) * δ) := by
      push_cast
      ring
    rw [hexp, mul_comm (N : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast, ← hB_inv]
  calc
    C ^ N * (Q j₀ N : ℝ) ^ (-δ) ≤ C ^ N * (B⁻¹) ^ N := by gcongr
    _ = (C / B) ^ N := by rw [← mul_pow, div_eq_mul_inv]

private lemma hausdorffMeasure_Km_eq_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {j₀ : ℕ}
    (hj₀1 : 8 ≤ (2 : ℝ) ^ ((1 - α) * (j₀ : ℝ)))
    (hj₀2 : 2 ≤ (2 : ℝ) ^ (α * (j₀ : ℝ)))
    (m : ℕ) (hm : 1 ≤ m) {d : ℝ≥0} (hd : α < (d : ℝ)) :
    μH[(d : ℝ)] (Km j₀ α m) = 0 := by
  let ι : ℕ → Type := fun N => ∀ j : Fin N, Fin (2 * m * D j₀ α j + 1)
  let center : ∀ N, ι N → ℝ := fun N c =>
    ∑ j : Fin N, (((c j : ℕ) : ℤ) - (m * D j₀ α j : ℤ) : ℝ) / (Q j₀ (j + 1) : ℝ)
  let t : ∀ N, ι N → Set ℝ := fun N c =>
    Set.Icc (center N c - (m : ℝ) / (Q j₀ N : ℝ)) (center N c + (m : ℝ) / (Q j₀ N : ℝ))
  let r : ℕ → ℝ≥0∞ := fun N => ENNReal.ofReal (2 * (m : ℝ) / (Q j₀ N : ℝ))
  have hr : Tendsto r atTop (𝓝 0) := by
    have h_real : Tendsto (fun N : ℕ => 2 * (m : ℝ) / (Q j₀ N : ℝ)) atTop (𝓝 0) := by
      have h8 : Tendsto (fun N : ℕ => 2 * (m : ℝ) * (1 / 8 : ℝ) ^ N) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 8 : ℝ) < 1)).const_mul (2 * (m : ℝ))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h8
        (Eventually.of_forall fun N => by positivity) (Eventually.of_forall fun N => ?_)
      have hQ : (8 : ℝ) ^ N ≤ (Q j₀ N : ℝ) := by exact_mod_cast Q_ge_eight_pow hα0 hα1 hj₀1 hj₀2 N
      rw [div_eq_mul_one_div, one_div_pow]
      gcongr
    have h_comp : Tendsto (ENNReal.ofReal ∘ fun N : ℕ => 2 * (m : ℝ) / (Q j₀ N : ℝ)) atTop (𝓝 (ENNReal.ofReal 0)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp h_real
    simpa [Function.comp_def, r] using h_comp
  have ht : ∀ N c, ediam (t N c) ≤ r N := by
    intro N c
    refine Metric.ediam_le_of_forall_dist_le fun x hx y hy => ?_
    rw [Real.dist_eq]
    have hx' : center N c - (m : ℝ) / (Q j₀ N : ℝ) ≤ x ∧ x ≤ center N c + (m : ℝ) / (Q j₀ N : ℝ) := hx
    have hy' : center N c - (m : ℝ) / (Q j₀ N : ℝ) ≤ y ∧ y ≤ center N c + (m : ℝ) / (Q j₀ N : ℝ) := hy
    have h2 : 2 * (m : ℝ) / (Q j₀ N : ℝ) = (m : ℝ) / (Q j₀ N : ℝ) + (m : ℝ) / (Q j₀ N : ℝ) := by ring
    rw [abs_le, h2]
    constructor <;> linarith
  have hst : ∀ N, Km j₀ α m ⊆ ⋃ c : ι N, t N c := by
    intro N x hx
    rcases hx with ⟨s, f, rfl⟩
    let k : Fin N → ℤ := fun j =>
      ∑ i : Fin m, (if s i then (1 : ℤ) else -1) * ((f i j : ℕ) : ℤ)
    have hk_bound : ∀ j : Fin N, -(m * D j₀ α j : ℤ) ≤ k j ∧ k j ≤ (m * D j₀ α j : ℤ) := by
      intro j
      have h_abs : |k j| ≤ (m * D j₀ α j : ℤ) := by
        calc
          |k j| ≤ ∑ i : Fin m, |(if s i then (1 : ℤ) else -1) * ((f i j : ℕ) : ℤ)| :=
            Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin m, (D j₀ α j : ℤ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [abs_mul]
            have h1 : |(if s i then (1 : ℤ) else -1)| = 1 := by cases s i <;> norm_num
            rw [h1, one_mul, abs_of_nonneg (Int.natCast_nonneg _)]
            exact_mod_cast (f i j).isLt.le
          _ = (m * D j₀ α j : ℤ) := by simp [Finset.sum_const, nsmul_eq_mul]
      exact abs_le.1 h_abs
    let c : ι N := fun j =>
      ⟨(k j + (m * D j₀ α j : ℤ)).toNat, by
        have hb := hk_bound j
        rw [Int.toNat_lt (by linarith [hb.1])]
        push_cast
        linarith [hb.2]⟩
    refine mem_iUnion.2 ⟨c, ?_⟩
    have hc_val : ∀ j : Fin N, (((c j : ℕ) : ℤ) - (m * D j₀ α j : ℤ) : ℝ) = (k j : ℝ) := by
      intro j
      have hb := hk_bound j
      have hnat : ((c j : ℕ) : ℤ) = k j + (m * D j₀ α j : ℤ) := by
        dsimp [c]
        exact Int.toNat_of_nonneg (by linarith [hb.1])
      exact_mod_cast (show ((c j : ℕ) : ℤ) - (m * D j₀ α j : ℤ) = k j by linarith)
    have hsplit : ∀ i : Fin m,
        π j₀ α (f i) = (∑ j : Fin N, term j₀ α (f i) j) + ∑' r : ℕ, term j₀ α (f i) (N + r) := by
      intro i
      rw [π_split hα0 hα1 hj₀1 hj₀2 (f i) N, Fin.sum_univ_eq_sum_range (f := fun j => term j₀ α (f i) j)]
    have h_center : center N c =
        ∑ i : Fin m, (if s i then (1 : ℝ) else -1) * ∑ j : Fin N, term j₀ α (f i) j := by
      dsimp [center]
      simp_rw [hc_val]
      have hk_real : ∀ j : Fin N, (k j : ℝ) =
          ∑ i : Fin m, (if s i then (1 : ℝ) else -1) * ((f i j : ℕ) : ℝ) := by
        intro j
        dsimp [k]
        push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        cases s i <;> simp
      simp_rw [hk_real, Finset.sum_div]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold term
      ring
    have h_err :
        |(∑ i : Fin m, (if s i then (1 : ℝ) else -1) * π j₀ α (f i)) - center N c| ≤
          (m : ℝ) / (Q j₀ N : ℝ) := by
      rw [h_center]
      have hdiff : (∑ i : Fin m, (if s i then (1 : ℝ) else -1) * π j₀ α (f i)) -
          ∑ i : Fin m, (if s i then (1 : ℝ) else -1) * ∑ j : Fin N, term j₀ α (f i) j =
          ∑ i : Fin m, (if s i then (1 : ℝ) else -1) * ∑' r : ℕ, term j₀ α (f i) (N + r) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hsplit i]
        ring
      rw [hdiff]
      calc
        |∑ i : Fin m, (if s i then (1 : ℝ) else -1) * ∑' r : ℕ, term j₀ α (f i) (N + r)|
            ≤ ∑ i : Fin m, |(if s i then (1 : ℝ) else -1) * ∑' r : ℕ, term j₀ α (f i) (N + r)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin m, (1 / (Q j₀ N : ℝ)) := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [abs_mul]
              have h1 : |(if s i then (1 : ℝ) else -1)| = 1 := by cases s i <;> norm_num
              have ht := tail_bound hα0 hα1 hj₀1 hj₀2 (f i) N
              rw [h1, one_mul, abs_of_nonneg ht.1]
              have hQpos : (0 : ℝ) < (Q j₀ N : ℝ) := by exact_mod_cast Q_pos j₀ N
              refine ht.2.trans ?_
              gcongr
              linarith
        _ = (m : ℝ) / (Q j₀ N : ℝ) := by
              simp [Finset.sum_const, div_eq_mul_inv]
    exact ⟨by linarith [(abs_sub_le_iff.1 h_err).2], by linarith [(abs_sub_le_iff.1 h_err).1]⟩
  have h_le := Measure.hausdorffMeasure_le_liminf_sum (d : ℝ) (Km j₀ α m) r hr t
    (Eventually.of_forall ht) (Eventually.of_forall hst)
  have h_sum_tend : Tendsto (fun N : ℕ => ∑ c : ι N, ediam (t N c) ^ (d : ℝ)) atTop (𝓝 0) := by
    have h_bound : ∀ N : ℕ, ∑ c : ι N, ediam (t N c) ^ (d : ℝ) ≤
        ENNReal.ofReal ((2 * (m : ℝ)) ^ (d : ℝ) * (2 * (m : ℝ) + 1) ^ N * (Q j₀ N : ℝ) ^ (α - (d : ℝ))) := by
      intro N
      have hd_pos : 0 ≤ (d : ℝ) := d.2
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hQpos : (0 : ℝ) < (Q j₀ N : ℝ) := by exact_mod_cast Q_pos j₀ N
      have hterm_le : ∀ c : ι N, ediam (t N c) ^ (d : ℝ) ≤
          ENNReal.ofReal ((2 * (m : ℝ) / (Q j₀ N : ℝ)) ^ (d : ℝ)) := by
        intro c
        refine le_trans (ENNReal.rpow_le_rpow (ht N c) hd_pos) ?_
        rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) hd_pos]
      calc
        ∑ c : ι N, ediam (t N c) ^ (d : ℝ)
            ≤ ∑ _c : ι N, ENNReal.ofReal ((2 * (m : ℝ) / (Q j₀ N : ℝ)) ^ (d : ℝ)) :=
              Finset.sum_le_sum fun c _ => hterm_le c
        _ = (Fintype.card (ι N) : ℝ≥0∞) * ENNReal.ofReal ((2 * (m : ℝ) / (Q j₀ N : ℝ)) ^ (d : ℝ)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ENNReal.ofReal ((2 * (m : ℝ) + 1) ^ N * (Q j₀ N : ℝ) ^ α) *
              ENNReal.ofReal ((2 * (m : ℝ) / (Q j₀ N : ℝ)) ^ (d : ℝ)) := by
              gcongr
              rw [← ENNReal.ofReal_natCast]
              refine ENNReal.ofReal_le_ofReal ?_
              have hcard : (Fintype.card (ι N) : ℝ) =
                  ∏ j : Fin N, (2 * (m : ℝ) * (D j₀ α j : ℝ) + 1) := by
                dsimp [ι]
                rw [Fintype.card_pi]
                push_cast
                simp
              rw [hcard]
              calc
                ∏ j : Fin N, (2 * (m : ℝ) * (D j₀ α j : ℝ) + 1)
                    ≤ ∏ j : Fin N, ((2 * (m : ℝ) + 1) * (q j₀ j : ℝ) ^ α) := by
                      refine Finset.prod_le_prod (fun j _ => by positivity) fun j _ => ?_
                      have hD1 : (1 : ℝ) ≤ (D j₀ α j : ℝ) := by
                        exact_mod_cast le_trans (by norm_num) (D_ge_two hα0 hj₀2 j)
                      have hDr : (D j₀ α j : ℝ) ≤ (q j₀ j : ℝ) ^ α := D_le_rpow j
                      nlinarith
                _ = (2 * (m : ℝ) + 1) ^ N * (Q j₀ N : ℝ) ^ α := by
                      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
                      congr 1
                      unfold Q
                      push_cast
                      rw [← Fin.prod_univ_eq_prod_range (f := fun j => (q j₀ j : ℝ)),
                        Real.finsetProd_rpow _ _ fun j _ => by positivity]
        _ = ENNReal.ofReal ((2 * (m : ℝ)) ^ (d : ℝ) * (2 * (m : ℝ) + 1) ^ N *
              (Q j₀ N : ℝ) ^ (α - (d : ℝ))) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1
              rw [Real.div_rpow (by positivity) hQpos.le, Real.rpow_sub hQpos]
              ring
    have h_real_tend : Tendsto (fun N : ℕ => (2 * (m : ℝ)) ^ (d : ℝ) * (2 * (m : ℝ) + 1) ^ N *
        (Q j₀ N : ℝ) ^ (α - (d : ℝ))) atTop (𝓝 0) := by
      have h1 := (superexp_tendsto_zero (C := 2 * (m : ℝ) + 1) (δ := (d : ℝ) - α)
        (by positivity) (sub_pos.2 hd) j₀).const_mul ((2 * (m : ℝ)) ^ (d : ℝ))
      simpa [mul_assoc, neg_sub] using h1
    have h_enn_tend : Tendsto (fun N : ℕ =>
        ENNReal.ofReal ((2 * (m : ℝ)) ^ (d : ℝ) * (2 * (m : ℝ) + 1) ^ N *
          (Q j₀ N : ℝ) ^ (α - (d : ℝ)))) atTop (𝓝 0) := by
      have h_comp := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h_real_tend
      simpa [Function.comp_def] using h_comp
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_enn_tend
      (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall h_bound)
  rw [h_sum_tend.liminf_eq] at h_le
  exact le_antisymm h_le bot_le

private lemma dimH_G_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {j₀ : ℕ}
    (hj₀1 : 8 ≤ (2 : ℝ) ^ ((1 - α) * (j₀ : ℝ)))
    (hj₀2 : 2 ≤ (2 : ℝ) ^ (α * (j₀ : ℝ))) :
    dimH (G j₀ α : Set ℝ) ≤ ENNReal.ofReal α := by
  refine (dimH_mono (G_subset_iUnion_Km j₀ α)).trans ?_
  rw [dimH_iUnion]
  refine iSup_le fun m => ?_
  rcases eq_or_ne m 0 with rfl | hm
  · have hsub : Km j₀ α 0 ⊆ ({0} : Set ℝ) := by
      rintro x ⟨s, d, rfl⟩
      simp
    exact (dimH_mono hsub).trans (by simp)
  · refine dimH_le fun d hd => ?_
    by_contra hlt
    push Not at hlt
    have hαd : α < (d : ℝ) := by
      have hdpos : 0 < (d : ℝ) := by
        have hlt' : (0 : ℝ≥0∞) < (d : ℝ≥0∞) := lt_of_le_of_lt bot_le hlt
        exact_mod_cast hlt'
      rw [← ENNReal.ofReal_coe_nnreal] at hlt
      exact (ENNReal.ofReal_lt_ofReal_iff hdpos).1 hlt
    have h0 := hausdorffMeasure_Km_eq_zero hα0 hα1 hj₀1 hj₀2 m (Nat.pos_of_ne_zero hm) hαd
    rw [h0] at hd
    exact ENNReal.zero_ne_top hd

private noncomputable def νj (j₀ : ℕ) (α : ℝ) (j : ℕ) : Measure (Fin (D j₀ α j)) :=
  ((D j₀ α j : ℝ≥0∞)⁻¹) • Measure.count

private lemma isProbabilityMeasure_νj {α : ℝ} (hα0 : 0 < α) {j₀ : ℕ}
    (hj₀2 : 2 ≤ (2 : ℝ) ^ (α * (j₀ : ℝ))) (j : ℕ) :
    IsProbabilityMeasure (νj j₀ α j) := by
  constructor
  unfold νj
  rw [Measure.smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin, ENat.toENNReal_coe]
  have hpos : (D j₀ α j : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (D_pos hα0 hj₀2 j).ne'
  exact ENNReal.inv_mul_cancel hpos (ENNReal.natCast_ne_top _)

private noncomputable def ν (j₀ : ℕ) (α : ℝ) : Measure (Ω j₀ α) :=
  Measure.infinitePi (νj j₀ α)

private noncomputable def μ (j₀ : ℕ) (α : ℝ) : Measure ℝ :=
  (ν j₀ α).map (π j₀ α)

private lemma ν_cylinder_singleton {α : ℝ} (hα0 : 0 < α) {j₀ : ℕ}
    (hj₀2 : 2 ≤ (2 : ℝ) ^ (α * (j₀ : ℝ))) (N : ℕ)
    (f : ∀ i : Finset.range N, Fin (D j₀ α i)) :
    ν j₀ α (MeasureTheory.cylinder (Finset.range N) {f}) = (P j₀ α N : ℝ≥0∞)⁻¹ := by
  haveI : ∀ j, IsProbabilityMeasure (νj j₀ α j) := isProbabilityMeasure_νj hα0 hj₀2
  unfold ν
  rw [Measure.infinitePi_cylinder (μ := νj j₀ α) (MeasurableSet.singleton f)]
  rw [Measure.pi_singleton]
  simp only [νj, Measure.smul_apply, smul_eq_mul, Measure.count_singleton, mul_one]
  rw [Finset.prod_coe_sort (Finset.range N) (fun j => (D j₀ α j : ℝ≥0∞)⁻¹)]
  clear f
  induction N with
  | zero => simp [P]
  | succ N ih =>
    rw [Finset.prod_range_succ, ih, P_succ, Nat.cast_mul, ENNReal.mul_inv]
    · left; exact_mod_cast (P_pos hα0 hj₀2 N).ne'
    · left; exact ENNReal.natCast_ne_top _

private lemma μ_singleton_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {j₀ : ℕ}
    (hj₀1 : 8 ≤ (2 : ℝ) ^ ((1 - α) * (j₀ : ℝ)))
    (hj₀2 : 2 ≤ (2 : ℝ) ^ (α * (j₀ : ℝ))) (x : ℝ) :
    μ j₀ α {x} = 0 := by
  have : ∀ j, IsProbabilityMeasure (νj j₀ α j) := isProbabilityMeasure_νj hα0 hj₀2
  unfold μ
  rw [Measure.map_apply (measurable_π hα0 hα1 hj₀1 hj₀2) (measurableSet_singleton x)]
  by_cases hne : (π j₀ α ⁻¹' {x}).Nonempty
  · obtain ⟨d, hd⟩ := hne
    have hsub : π j₀ α ⁻¹' {x} ⊆ {d} := by
      intro d' hd'
      exact π_injective hα0 hα1 hj₀1 hj₀2 (hd'.symm ▸ hd.symm ▸ rfl)
    refine le_antisymm ((measure_mono hsub).trans ?_) bot_le
    have h_le_N : ∀ N : ℕ, ν j₀ α {d} ≤ (P j₀ α N : ℝ≥0∞)⁻¹ := by
      intro N
      have hcyl : ({d} : Set (Ω j₀ α)) ⊆
          MeasureTheory.cylinder (Finset.range N) {fun i : Finset.range N => d i.1} := by
        intro d' hd'
        rw [mem_singleton_iff] at hd'
        subst hd'
        simp [MeasureTheory.cylinder]
        rfl
      exact (measure_mono hcyl).trans_eq (ν_cylinder_singleton hα0 hj₀2 N (fun i : Finset.range N => d i.1))
    have h_tend : Tendsto (fun N : ℕ => (P j₀ α N : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
      have h2 : ∀ N : ℕ, (P j₀ α N : ℝ≥0∞)⁻¹ ≤ ((2 : ℝ≥0∞)⁻¹) ^ N := by
        intro N
        calc
          (P j₀ α N : ℝ≥0∞)⁻¹ ≤ ((2 ^ N : ℕ) : ℝ≥0∞)⁻¹ :=
            ENNReal.inv_le_inv.2 (by exact_mod_cast P_ge_two_pow hα0 hj₀2 N)
          _ = ((2 : ℝ≥0∞)⁻¹) ^ N := by
            push_cast
            simp [ENNReal.inv_pow]
      have ht : Tendsto (fun N : ℕ => ((2 : ℝ≥0∞)⁻¹) ^ N) atTop (𝓝 0) :=
        ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
        (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall h2)
    exact ge_of_tendsto h_tend (Eventually.of_forall h_le_N)
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, measure_empty]

private lemma min_le_rpow_mul_rpow {A B s : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    min A B ≤ A ^ (1 - s) * B ^ s := by
  by_cases hAB : A ≤ B
  · rw [min_eq_left hAB]
    calc
      A = A ^ (1 - s) * A ^ s := by
            rcases eq_or_lt_of_le hA with rfl | hApos
            · by_cases hs0' : s = 0
              · subst hs0'; simp
              · simp [Real.zero_rpow hs0']
            · rw [← Real.rpow_add hApos, sub_add_cancel, Real.rpow_one]
      _ ≤ A ^ (1 - s) * B ^ s := by
            gcongr
  · push Not at hAB
    rw [min_eq_right hAB.le]
    calc
      B = B ^ (1 - s) * B ^ s := by
            rcases eq_or_lt_of_le hB with rfl | hBpos
            · by_cases hs0' : s = 0
              · subst hs0'; simp
              · simp [Real.zero_rpow hs0']
            · rw [← Real.rpow_add hBpos, sub_add_cancel, Real.rpow_one]
      _ ≤ A ^ (1 - s) * B ^ s := by
            gcongr

private lemma alg_step {s D P Q q r : ℝ} (hD : 0 < D) (hQ : 0 ≤ Q) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    3 * ((D ^ (1 - s) * (4 * r * (Q * q)) ^ s) / (P * D)) =
      (3 * 4 ^ s * (Q ^ s / P) * (q / D) ^ s) * r ^ s := by
  have hD_pow : D ^ (1 - s) / D = (D ^ s)⁻¹ := by
    rw [Real.rpow_sub hD, Real.rpow_one, div_div, mul_comm (D ^ s) D, ← div_div,
      div_self hD.ne', one_div]
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) hr,
    Real.mul_rpow hQ hq, Real.div_rpow hq hD.le]
  calc
    3 * (D ^ (1 - s) * (4 ^ s * r ^ s * (Q ^ s * q ^ s)) / (P * D))
        = 3 * ((D ^ (1 - s) / D) * (4 ^ s * r ^ s * (Q ^ s * q ^ s)) / P) := by ring
    _ = 3 * ((D ^ s)⁻¹ * (4 ^ s * r ^ s * (Q ^ s * q ^ s)) / P) := by rw [hD_pow]
    _ = (3 * 4 ^ s * (Q ^ s / P) * (q ^ s / D ^ s)) * r ^ s := by ring

private lemma μ_ball_bound {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {j₀ : ℕ}
    (hj₀1 : 8 ≤ (2 : ℝ) ^ ((1 - α) * (j₀ : ℝ)))
    (hj₀2 : 2 ≤ (2 : ℝ) ^ (α * (j₀ : ℝ)))
    {s : ℝ≥0} (hs0 : 0 < (s : ℝ)) (hsα : (s : ℝ) < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ U : Set ℝ, MeasurableSet U →
      ediam U ≤ ENNReal.ofReal (1 / (2 * (Q j₀ 1 : ℝ))) →
      μ j₀ α U ≤ ENNReal.ofReal C * ediam U ^ (s : ℝ) := by
  have hs1 : (s : ℝ) < 1 := hsα.trans hα1
  let f : ℕ → ℝ := fun N =>
    3 * (4 : ℝ) ^ (s : ℝ) *
      ((Q j₀ (N + 1) : ℝ) ^ (s : ℝ) / (P j₀ α (N + 1) : ℝ)) *
      ((q j₀ (N + 1) : ℝ) / (D j₀ α (N + 1) : ℝ)) ^ (s : ℝ)
  have hf_tend : Tendsto f atTop (𝓝 0) := by
    have h_bound : ∀ N : ℕ, 0 ≤ f N ∧ f N ≤
        (3 * (4 : ℝ) ^ (s : ℝ) * 2 * (2 : ℝ) ^ j₀) *
          ((4 : ℝ) ^ (N + 1) * (Q j₀ (N + 1) : ℝ) ^ ((s : ℝ) - α)) := by
      intro N
      have hQpos : (0 : ℝ) < (Q j₀ (N + 1) : ℝ) := by exact_mod_cast Q_pos j₀ (N + 1)
      have hPpos : (0 : ℝ) < (P j₀ α (N + 1) : ℝ) := by exact_mod_cast P_pos hα0 hj₀2 (N + 1)
      have hqpos : (0 : ℝ) < (q j₀ (N + 1) : ℝ) := by exact_mod_cast q_pos j₀ (N + 1)
      have hDpos : (0 : ℝ) < (D j₀ α (N + 1) : ℝ) := by exact_mod_cast D_pos hα0 hj₀2 (N + 1)
      refine ⟨by positivity, ?_⟩
      have hP_le : (Q j₀ (N + 1) : ℝ) ^ (s : ℝ) / (P j₀ α (N + 1) : ℝ) ≤
          (2 : ℝ) ^ (N + 1) * (Q j₀ (N + 1) : ℝ) ^ ((s : ℝ) - α) := by
        have hP := P_ge_Q_rpow hα0 hj₀2 (N + 1)
        calc
          (Q j₀ (N + 1) : ℝ) ^ (s : ℝ) / (P j₀ α (N + 1) : ℝ)
              ≤ (Q j₀ (N + 1) : ℝ) ^ (s : ℝ) / ((Q j₀ (N + 1) : ℝ) ^ α / (2 : ℝ) ^ (N + 1)) := by
                gcongr
          _ = (2 : ℝ) ^ (N + 1) * (Q j₀ (N + 1) : ℝ) ^ ((s : ℝ) - α) := by
                rw [div_div_eq_mul_div, mul_comm ((Q j₀ (N + 1) : ℝ) ^ (s : ℝ)),
                  mul_div_assoc, ← Real.rpow_sub hQpos]
      have hqD : ((q j₀ (N + 1) : ℝ) / (D j₀ α (N + 1) : ℝ)) ^ (s : ℝ) ≤
          (q j₀ (N + 1) : ℝ) := by
        have h1 : (q j₀ (N + 1) : ℝ) / (D j₀ α (N + 1) : ℝ) ≤ (q j₀ (N + 1) : ℝ) := by
          refine div_le_self hqpos.le ?_
          exact_mod_cast le_trans (by norm_num) (D_ge_two hα0 hj₀2 (N + 1))
        have h2 : ((q j₀ (N + 1) : ℝ) / (D j₀ α (N + 1) : ℝ)) ^ (s : ℝ) ≤
            (q j₀ (N + 1) : ℝ) ^ (s : ℝ) :=
          Real.rpow_le_rpow (by positivity) h1 hs0.le
        have h3 : (q j₀ (N + 1) : ℝ) ^ (s : ℝ) ≤ (q j₀ (N + 1) : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast le_trans (by norm_num) (q_pos j₀ (N + 1))) hs1.le
        simpa using h2.trans h3
      have hq_eq : (q j₀ (N + 1) : ℝ) = (2 : ℝ) ^ (N + 1) * (2 : ℝ) ^ j₀ := by
        unfold q
        push_cast
        rw [← pow_add]
      calc
        f N ≤ 3 * (4 : ℝ) ^ (s : ℝ) * ((2 : ℝ) ^ (N + 1) * (Q j₀ (N + 1) : ℝ) ^ ((s : ℝ) - α)) *
              (q j₀ (N + 1) : ℝ) := by
            dsimp [f]
            gcongr
        _ = (3 * (4 : ℝ) ^ (s : ℝ) * 1 * (2 : ℝ) ^ j₀) *
              ((4 : ℝ) ^ (N + 1) * (Q j₀ (N + 1) : ℝ) ^ ((s : ℝ) - α)) := by
            rw [hq_eq]
            have h4 : (4 : ℝ) ^ (N + 1) = (2 : ℝ) ^ (N + 1) * (2 : ℝ) ^ (N + 1) := by
              rw [← mul_pow]; norm_num
            rw [h4]
            ring
        _ ≤ (3 * (4 : ℝ) ^ (s : ℝ) * 2 * (2 : ℝ) ^ j₀) *
              ((4 : ℝ) ^ (N + 1) * (Q j₀ (N + 1) : ℝ) ^ ((s : ℝ) - α)) := by
            gcongr
            norm_num
    have h_sup := superexp_tendsto_zero (C := 4) (δ := α - (s : ℝ)) (by norm_num) (sub_pos.2 hsα) j₀
    have h_sup_shift : Tendsto (fun N : ℕ =>
        (3 * (4 : ℝ) ^ (s : ℝ) * 2 * (2 : ℝ) ^ j₀) *
          ((4 : ℝ) ^ (N + 1) * (Q j₀ (N + 1) : ℝ) ^ ((s : ℝ) - α))) atTop (𝓝 0) := by
      have h1 := (h_sup.comp (tendsto_add_atTop_nat 1)).const_mul
        (3 * (4 : ℝ) ^ (s : ℝ) * 2 * (2 : ℝ) ^ j₀)
      simpa [neg_sub] using h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_sup_shift
      (Eventually.of_forall fun N => (h_bound N).1)
      (Eventually.of_forall fun N => (h_bound N).2)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (hf_tend.eventually_le_const (by norm_num : (0 : ℝ) < 1))
  let C : ℝ := 1 + ∑ N ∈ Finset.range N₀, f N
  have hC_pos : 0 < C := by
    have : 0 ≤ ∑ N ∈ Finset.range N₀, f N := Finset.sum_nonneg fun N _ => by
      dsimp [f]; positivity
    linarith
  have hf_le_C : ∀ N : ℕ, f N ≤ C := by
    intro N
    by_cases hN : N < N₀
    · have hmem : N ∈ Finset.range N₀ := Finset.mem_range.2 hN
      have h1 : f N ≤ ∑ k ∈ Finset.range N₀, f k :=
        Finset.single_le_sum (fun k _ => by dsimp [f]; positivity) hmem
      linarith
    · push Not at hN
      have h1 : f N ≤ 1 := hN₀ N hN
      have h2 : 0 ≤ ∑ k ∈ Finset.range N₀, f k := Finset.sum_nonneg fun k _ => by
        dsimp [f]; positivity
      linarith
  refine ⟨C, hC_pos, fun U hU_meas hU_diam => ?_⟩
  by_cases hdiam0 : ediam U = 0
  · have hsub : U.Subsingleton := Metric.ediam_eq_zero_iff.1 hdiam0
    have hμ0 : μ j₀ α U = 0 := by
      rcases hsub.eq_empty_or_singleton with rfl | ⟨x, rfl⟩
      · simp
      · exact μ_singleton_zero hα0 hα1 hj₀1 hj₀2 x
    rw [hμ0]
    exact bot_le
  · haveI : ∀ j, IsProbabilityMeasure (νj j₀ α j) := isProbabilityMeasure_νj hα0 hj₀2
    have hdiam_pos : 0 < ediam U := pos_iff_ne_zero.2 hdiam0
    have hdiam_lt_top : ediam U < ⊤ :=
      lt_of_le_of_lt hU_diam ENNReal.ofReal_lt_top
    let r : ℝ := (ediam U).toReal
    have hr_pos : 0 < r := ENNReal.toReal_pos hdiam0 hdiam_lt_top.ne
    have hr_le : r ≤ 1 / (2 * (Q j₀ 1 : ℝ)) := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hU_diam
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    have hr_lt : r < 1 / (Q j₀ 1 : ℝ) := by
      have hQ1 : (0 : ℝ) < (Q j₀ 1 : ℝ) := by exact_mod_cast Q_pos j₀ 1
      linarith [show 1 / (2 * (Q j₀ 1 : ℝ)) < 1 / (Q j₀ 1 : ℝ) by
        rw [one_div, one_div, inv_lt_inv₀ (by positivity) hQ1]; linarith]
    have hex_N : ∃ N : ℕ, 1 / (Q j₀ (N + 2) : ℝ) ≤ r := by
      have h_tend : Tendsto (fun N : ℕ => 1 / (Q j₀ (N + 2) : ℝ)) atTop (𝓝 0) := by
        have h8 : Tendsto (fun N : ℕ => (1 / 8 : ℝ) ^ (N + 2)) atTop (𝓝 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 8 : ℝ) < 1)).comp
            (tendsto_add_atTop_nat 2)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h8
          (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall fun N => ?_)
        have hQ : (8 : ℝ) ^ (N + 2) ≤ (Q j₀ (N + 2) : ℝ) := by
          exact_mod_cast Q_ge_eight_pow hα0 hα1 hj₀1 hj₀2 (N + 2)
        rw [one_div_pow, one_div, one_div]
        exact inv_anti₀ (by positivity) hQ
      obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 (h_tend.eventually_le_const hr_pos)
      exact ⟨a, ha a le_rfl⟩
    classical
    let N : ℕ := Nat.find hex_N
    have hN_lower : 1 / (Q j₀ (N + 2) : ℝ) ≤ r := Nat.find_spec hex_N
    have hN_upper : r < 1 / (Q j₀ (N + 1) : ℝ) := by
      rcases eq_or_ne N 0 with h0 | hpos
      · simpa [h0] using hr_lt
      · have hlt := Nat.find_min hex_N (Nat.pred_lt hpos)
        push Not at hlt
        rwa [show (Nat.find hex_N).pred + 2 = N + 1 by dsimp [N]; omega] at hlt
    have hdist_le : ∀ {x y : ℝ}, x ∈ U → y ∈ U → |x - y| ≤ r := by
      intro x y hx hy
      rw [← Real.dist_eq, ← ENNReal.toReal_ofReal (dist_nonneg : 0 ≤ dist x y), ← edist_dist]
      exact ENNReal.toReal_mono hdiam_lt_top.ne (Metric.edist_le_ediam_of_mem hx hy)
    let Pref : Type := ∀ j : Fin (N + 1), Fin (D j₀ α j)
    let S₁ : Finset Pref := Finset.univ.filter fun p =>
      ∃ d ∈ π j₀ α ⁻¹' U, (fun j : Fin (N + 1) => d j) = p
    have hS₁_card : S₁.card ≤ 3 := by
      by_contra h4
      push Not at h4
      have hrep : ∀ p ∈ S₁, ∃ d ∈ π j₀ α ⁻¹' U, (fun j : Fin (N + 1) => d j) = p :=
        fun p hp => (Finset.mem_filter.1 hp).2
      choose rep hrep_mem hrep_eq using hrep
      let T : Finset ℝ := S₁.attach.image fun p => π j₀ α (rep p.1 p.2)
      have hT_inj : Function.Injective (fun p : S₁ => π j₀ α (rep p.1 p.2)) := by
        intro p₁ p₂ hp
        by_contra hne
        have hpne : p₁.1 ≠ p₂.1 := fun h => hne (Subtype.ext h)
        have hexj : ∃ j < N + 1, rep p₁.1 p₁.2 j ≠ rep p₂.1 p₂.2 j := by
          by_contra hall
          push Not at hall
          apply hpne
          funext j
          rw [← hrep_eq p₁.1 p₁.2, ← hrep_eq p₂.1 p₂.2]
          exact hall j j.isLt
        have hsep := π_prefix_sep hα0 hα1 hj₀1 hj₀2 hexj
        dsimp only at hp
        rw [hp, sub_self, abs_zero] at hsep
        have hQpos : (0 : ℝ) < (Q j₀ (N + 1) : ℝ) := by exact_mod_cast Q_pos j₀ (N + 1)
        linarith [show (0 : ℝ) < 1 / (2 * (Q j₀ (N + 1) : ℝ)) by positivity]
      have hT_card : 4 ≤ T.card := by
        rw [Finset.card_image_of_injective _ hT_inj, Finset.card_attach]
        exact h4
      let l : List ℝ := T.sort (· ≤ ·)
      have hl_len : 4 ≤ l.length := by simpa [l, T.length_sort] using hT_card
      have hl_sorted : l.Pairwise (· ≤ ·) := T.pairwise_sort (· ≤ ·)
      have hl_nodup : l.Nodup := T.sort_nodup (· ≤ ·)
      have hl_mem : ∀ i (hi : i < l.length), l[i] ∈ U := by
        intro i hi
        have hmemT : l[i] ∈ T := (T.mem_sort (· ≤ ·)).1 (List.getElem_mem hi)
        rcases Finset.mem_image.1 hmemT with ⟨p, _, hp⟩
        rw [← hp]
        exact hrep_mem p.1 p.2
      have h_adj : ∀ i (hi : i + 1 < l.length),
          1 / (2 * (Q j₀ (N + 1) : ℝ)) ≤ l[i + 1] - l[i] := by
        intro i hi
        have hle : l[i] ≤ l[i + 1] :=
          List.pairwise_iff_getElem.1 hl_sorted i (i + 1) (Nat.lt_of_succ_lt hi) hi (Nat.lt_succ_self i)
        have hne : l[i] ≠ l[i + 1] := fun h => by
          have := (List.nodup_iff_injective_getElem.1 hl_nodup)
            (a₁ := ⟨i, Nat.lt_of_succ_lt hi⟩) (a₂ := ⟨i + 1, hi⟩) h
          simp at this
        have hlt : l[i] < l[i + 1] := lt_of_le_of_ne hle hne
        have hmem1 : l[i] ∈ T := (T.mem_sort (· ≤ ·)).1 (List.getElem_mem (Nat.lt_of_succ_lt hi))
        have hmem2 : l[i + 1] ∈ T := (T.mem_sort (· ≤ ·)).1 (List.getElem_mem hi)
        rcases Finset.mem_image.1 hmem1 with ⟨p₁, _, hp₁⟩
        rcases Finset.mem_image.1 hmem2 with ⟨p₂, _, hp₂⟩
        have hpne : p₁.1 ≠ p₂.1 := by
          intro h
          have : l[i] = l[i + 1] := by rw [← hp₁, ← hp₂, Subtype.ext h]
          linarith
        have hexj : ∃ j < N + 1, rep p₁.1 p₁.2 j ≠ rep p₂.1 p₂.2 j := by
          by_contra hall
          push Not at hall
          apply hpne
          funext j
          rw [← hrep_eq p₁.1 p₁.2, ← hrep_eq p₂.1 p₂.2]
          exact hall j j.isLt
        have hsep := π_prefix_sep hα0 hα1 hj₀1 hj₀2 hexj
        rw [hp₁, hp₂, abs_of_neg (sub_neg.2 hlt), neg_sub] at hsep
        exact hsep
      have h01 := h_adj 0 (by omega)
      have h12 := h_adj 1 (by omega)
      have h23 := h_adj 2 (by omega)
      have h03 : l[3] - l[0] ≤ r := by
        have := hdist_le (hl_mem 3 (by omega)) (hl_mem 0 (by omega))
        exact (le_abs_self _).trans this
      have h_sum : 3 / (2 * (Q j₀ (N + 1) : ℝ)) ≤ r := by
        have h3 : 3 / (2 * (Q j₀ (N + 1) : ℝ)) =
            1 / (2 * (Q j₀ (N + 1) : ℝ)) + 1 / (2 * (Q j₀ (N + 1) : ℝ)) +
            1 / (2 * (Q j₀ (N + 1) : ℝ)) := by ring
        linarith
      have hQpos : (0 : ℝ) < (Q j₀ (N + 1) : ℝ) := by exact_mod_cast Q_pos j₀ (N + 1)
      have h1 : 1 / (Q j₀ (N + 1) : ℝ) ≤ 3 / (2 * (Q j₀ (N + 1) : ℝ)) := by
        rw [show 3 / (2 * (Q j₀ (N + 1) : ℝ)) = (3 / 2 : ℝ) / (Q j₀ (N + 1) : ℝ) by ring]
        gcongr
        norm_num
      linarith
    let S₂ : Pref → Finset (Fin (D j₀ α (N + 1))) := fun p =>
      Finset.univ.filter fun k =>
        ∃ d ∈ π j₀ α ⁻¹' U, (fun j : Fin (N + 1) => d j) = p ∧ d (N + 1) = k
    have hS₂_card : ∀ p : Pref, ((S₂ p).card : ℝ) ≤
        min (D j₀ α (N + 1) : ℝ) (4 * r * (Q j₀ (N + 2) : ℝ)) := by
      intro p
      refine le_min (by exact_mod_cast (S₂ p).card_le_univ.trans_eq (Fintype.card_fin _)) ?_
      by_cases h0 : (S₂ p).card = 0
      · simp [h0]; positivity
      · have hrep : ∀ k ∈ S₂ p, ∃ d ∈ π j₀ α ⁻¹' U, (fun j : Fin (N + 1) => d j) = p ∧ d (N + 1) = k :=
          fun k hk => (Finset.mem_filter.1 hk).2
        choose rep hrep_mem hrep_p hrep_k using hrep
        let T : Finset ℝ := (S₂ p).attach.image fun k => π j₀ α (rep k.1 k.2)
        have hT_inj : Function.Injective (fun k : S₂ p => π j₀ α (rep k.1 k.2)) := by
          intro k₁ k₂ hk
          by_contra hne
          have hkne : k₁.1 ≠ k₂.1 := fun h => hne (Subtype.ext h)
          have hexj : ∃ j < N + 2, rep k₁.1 k₁.2 j ≠ rep k₂.1 k₂.2 j :=
            ⟨N + 1, Nat.lt_succ_self _, by rw [hrep_k k₁.1 k₁.2, hrep_k k₂.1 k₂.2]; exact hkne⟩
          have hsep := π_prefix_sep hα0 hα1 hj₀1 hj₀2 hexj
          dsimp only at hk
          rw [hk, sub_self, abs_zero] at hsep
          have hQpos : (0 : ℝ) < (Q j₀ (N + 2) : ℝ) := by exact_mod_cast Q_pos j₀ (N + 2)
          linarith [show (0 : ℝ) < 1 / (2 * (Q j₀ (N + 2) : ℝ)) by positivity]
        have hT_card : T.card = (S₂ p).card := by
          rw [Finset.card_image_of_injective _ hT_inj, Finset.card_attach]
        let l : List ℝ := T.sort (· ≤ ·)
        have hl_len : l.length = (S₂ p).card := by simpa [l, T.length_sort] using hT_card
        have hl_sorted : l.Pairwise (· ≤ ·) := T.pairwise_sort (· ≤ ·)
        have hl_nodup : l.Nodup := T.sort_nodup (· ≤ ·)
        have hl_mem : ∀ i (hi : i < l.length), l[i] ∈ U := by
          intro i hi
          have hmemT : l[i] ∈ T := (T.mem_sort (· ≤ ·)).1 (List.getElem_mem hi)
          rcases Finset.mem_image.1 hmemT with ⟨k, _, hk⟩
          rw [← hk]
          exact hrep_mem k.1 k.2
        have h_adj : ∀ i (hi : i + 1 < l.length),
            1 / (2 * (Q j₀ (N + 2) : ℝ)) ≤ l[i + 1] - l[i] := by
          intro i hi
          have hle : l[i] ≤ l[i + 1] :=
            List.pairwise_iff_getElem.1 hl_sorted i (i + 1) (Nat.lt_of_succ_lt hi) hi (Nat.lt_succ_self i)
          have hne : l[i] ≠ l[i + 1] := fun h => by
            have := (List.nodup_iff_injective_getElem.1 hl_nodup)
              (a₁ := ⟨i, Nat.lt_of_succ_lt hi⟩) (a₂ := ⟨i + 1, hi⟩) h
            simp at this
          have hlt : l[i] < l[i + 1] := lt_of_le_of_ne hle hne
          have hmem1 : l[i] ∈ T := (T.mem_sort (· ≤ ·)).1 (List.getElem_mem (Nat.lt_of_succ_lt hi))
          have hmem2 : l[i + 1] ∈ T := (T.mem_sort (· ≤ ·)).1 (List.getElem_mem hi)
          rcases Finset.mem_image.1 hmem1 with ⟨k₁, _, hk₁⟩
          rcases Finset.mem_image.1 hmem2 with ⟨k₂, _, hk₂⟩
          have hkne : k₁.1 ≠ k₂.1 := by
            intro h
            have : l[i] = l[i + 1] := by rw [← hk₁, ← hk₂, Subtype.ext h]
            linarith
          have hexj : ∃ j < N + 2, rep k₁.1 k₁.2 j ≠ rep k₂.1 k₂.2 j :=
            ⟨N + 1, Nat.lt_succ_self _, by rw [hrep_k k₁.1 k₁.2, hrep_k k₂.1 k₂.2]; exact hkne⟩
          have hsep := π_prefix_sep hα0 hα1 hj₀1 hj₀2 hexj
          rw [hk₁, hk₂, abs_of_neg (sub_neg.2 hlt), neg_sub] at hsep
          exact hsep
        have h_tele : ((l.length - 1 : ℕ) : ℝ) / (2 * (Q j₀ (N + 2) : ℝ)) ≤
            l[l.length - 1]'(Nat.sub_lt (by omega) Nat.one_pos) - l[0]'(by omega) := by
          have h_ind : ∀ m (hm : m < l.length),
              (m : ℝ) / (2 * (Q j₀ (N + 2) : ℝ)) ≤ l[m]'hm - l[0]'(by omega) := by
            intro m hm
            induction m with
            | zero => simp
            | succ m ih =>
              have hm' : m < l.length := Nat.lt_of_succ_lt hm
              have h1 := ih hm'
              have h2 := h_adj m hm
              push_cast
              linarith [show ((m : ℝ) + 1) / (2 * (Q j₀ (N + 2) : ℝ)) =
                (m : ℝ) / (2 * (Q j₀ (N + 2) : ℝ)) + 1 / (2 * (Q j₀ (N + 2) : ℝ)) by ring]
          exact h_ind (l.length - 1) (Nat.sub_lt (by omega) Nat.one_pos)
        have h_end : l[l.length - 1]'(Nat.sub_lt (by omega) Nat.one_pos) - l[0]'(by omega) ≤ r := by
          have := hdist_le (hl_mem (l.length - 1) (Nat.sub_lt (by omega) Nat.one_pos)) (hl_mem 0 (by omega))
          exact (le_abs_self _).trans this
        have hQpos : (0 : ℝ) < (Q j₀ (N + 2) : ℝ) := by exact_mod_cast Q_pos j₀ (N + 2)
        have h_len1 : (((S₂ p).card : ℝ) - 1) / (2 * (Q j₀ (N + 2) : ℝ)) ≤ r := by
          have hcast : ((l.length - 1 : ℕ) : ℝ) = ((S₂ p).card : ℝ) - 1 := by
            rw [hl_len, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 h0)]
            simp
          rw [← hcast]
          exact h_tele.trans h_end
        have h_len2 : ((S₂ p).card : ℝ) - 1 ≤ 2 * r * (Q j₀ (N + 2) : ℝ) := by
          rw [div_le_iff₀ (by positivity)] at h_len1
          linarith
        have h_one : 1 ≤ r * (Q j₀ (N + 2) : ℝ) := by
          rw [one_div, inv_eq_one_div, div_le_iff₀ hQpos] at hN_lower
          exact hN_lower
        linarith
    let cyl : ∀ (p : Pref) (k : Fin (D j₀ α (N + 1))), Set (Ω j₀ α) := fun p k =>
      MeasureTheory.cylinder (Finset.range (N + 2))
        {g | (∀ j : Fin (N + 1), g ⟨j, Finset.mem_range.2 (Nat.lt_trans j.isLt (Nat.lt_succ_self _))⟩ = p j) ∧
             g ⟨N + 1, Finset.mem_range.2 (Nat.lt_succ_self _)⟩ = k}
    have h_cover : π j₀ α ⁻¹' U ⊆ ⋃ p ∈ S₁, ⋃ k ∈ S₂ p, cyl p k := by
      intro d hd
      let p : Pref := fun j => d j
      let k : Fin (D j₀ α (N + 1)) := d (N + 1)
      have hp : p ∈ S₁ := Finset.mem_filter.2 ⟨Finset.mem_univ _, d, hd, rfl⟩
      have hk : k ∈ S₂ p := Finset.mem_filter.2 ⟨Finset.mem_univ _, d, hd, rfl, rfl⟩
      refine mem_biUnion hp (mem_biUnion hk ?_)
      simp [cyl, MeasureTheory.cylinder, p, k]
    have h_cyl_meas : ∀ p k, ν j₀ α (cyl p k) = (P j₀ α (N + 2) : ℝ≥0∞)⁻¹ := by
      intro p k
      let g₀ : ∀ i : Finset.range (N + 2), Fin (D j₀ α i) := fun i =>
        if h : i.1 < N + 1 then p ⟨i.1, h⟩
        else (have heq : i.1 = N + 1 := by
                have := Finset.mem_range.1 i.2
                omega
              heq ▸ k)
      have hset : {g : ∀ i : Finset.range (N + 2), Fin (D j₀ α i) |
          (∀ j : Fin (N + 1), g ⟨j, Finset.mem_range.2 (Nat.lt_trans j.isLt (Nat.lt_succ_self _))⟩ = p j) ∧
          g ⟨N + 1, Finset.mem_range.2 (Nat.lt_succ_self _)⟩ = k} = {g₀} := by
        ext g
        simp only [mem_ofPred_eq, mem_singleton_iff]
        constructor
        · rintro ⟨h1, h2⟩
          funext ⟨i, hi⟩
          dsimp [g₀]
          split_ifs with hlt
          · exact h1 ⟨i, hlt⟩
          · have heq : i = N + 1 := by
              have := Finset.mem_range.1 hi
              omega
            subst heq
            exact h2
        · rintro rfl
          refine ⟨fun j => ?_, ?_⟩
          · dsimp [g₀]
            simp [j.isLt]
          · dsimp [g₀]
            simp
      dsimp [cyl]
      rw [hset]
      exact ν_cylinder_singleton hα0 hj₀2 (N + 2) g₀
    have hμU : μ j₀ α U ≤
        (∑ p ∈ S₁, ∑ _k ∈ S₂ p, (P j₀ α (N + 2) : ℝ≥0∞)⁻¹) := by
      unfold μ
      rw [Measure.map_apply (measurable_π hα0 hα1 hj₀1 hj₀2) hU_meas]
      refine (measure_mono h_cover).trans ?_
      refine (measure_biUnion_finset_le _ _).trans ?_
      refine Finset.sum_le_sum fun p _ => ?_
      refine (measure_biUnion_finset_le _ _).trans ?_
      refine Finset.sum_le_sum fun k _ => ?_
      rw [h_cyl_meas p k]
    have hP_pos : (0 : ℝ) < (P j₀ α (N + 2) : ℝ) := by exact_mod_cast P_pos hα0 hj₀2 (N + 2)
    have h_real_bound : (μ j₀ α U).toReal ≤ f N * r ^ (s : ℝ) := by
      have h1 : (μ j₀ α U).toReal ≤
          ((∑ p ∈ S₁, ∑ _k ∈ S₂ p, (P j₀ α (N + 2) : ℝ≥0∞)⁻¹) : ℝ≥0∞).toReal :=
        ENNReal.toReal_mono (by
          refine ne_of_lt (ENNReal.sum_lt_top.2 fun p _ => ENNReal.sum_lt_top.2 fun k _ => ?_)
          exact ENNReal.inv_lt_top.2 (by exact_mod_cast P_pos hα0 hj₀2 (N + 2))) hμU
      have h2 : ((∑ p ∈ S₁, ∑ _k ∈ S₂ p, (P j₀ α (N + 2) : ℝ≥0∞)⁻¹) : ℝ≥0∞).toReal =
          ∑ p ∈ S₁, ((S₂ p).card : ℝ) / (P j₀ α (N + 2) : ℝ) := by
        rw [ENNReal.toReal_sum (fun p _ => ne_of_lt (ENNReal.sum_lt_top.2 fun _ _ =>
          ENNReal.inv_lt_top.2 (by exact_mod_cast P_pos hα0 hj₀2 (N + 2))))]
        simp [Finset.sum_const, div_eq_mul_inv]
      rw [h2] at h1
      refine h1.trans ?_
      have h3 : ∑ p ∈ S₁, ((S₂ p).card : ℝ) / (P j₀ α (N + 2) : ℝ) ≤
          ∑ _p ∈ S₁, ((D j₀ α (N + 1) : ℝ) ^ (1 - (s : ℝ)) *
            (4 * r * (Q j₀ (N + 2) : ℝ)) ^ (s : ℝ)) / (P j₀ α (N + 2) : ℝ) := by
        refine Finset.sum_le_sum fun p _ => ?_
        have hmin : ((S₂ p).card : ℝ) ≤ (D j₀ α (N + 1) : ℝ) ^ (1 - (s : ℝ)) *
            (4 * r * (Q j₀ (N + 2) : ℝ)) ^ (s : ℝ) :=
          (hS₂_card p).trans (min_le_rpow_mul_rpow (Nat.cast_nonneg _)
            (mul_nonneg (mul_nonneg (by norm_num) hr_pos.le) (Nat.cast_nonneg _)) hs0.le hs1.le)
        exact div_le_div_of_nonneg_right hmin hP_pos.le
      refine h3.trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hS₁_r : (S₁.card : ℝ) ≤ 3 := by exact_mod_cast hS₁_card
      have hP_succ : (P j₀ α (N + 2) : ℝ) = (P j₀ α (N + 1) : ℝ) * (D j₀ α (N + 1) : ℝ) := by
        exact_mod_cast P_succ j₀ α (N + 1)
      have hQ_succ : (Q j₀ (N + 2) : ℝ) = (Q j₀ (N + 1) : ℝ) * (q j₀ (N + 1) : ℝ) := by
        exact_mod_cast Q_succ j₀ (N + 1)
      have hDpos : (0 : ℝ) < (D j₀ α (N + 1) : ℝ) := by exact_mod_cast D_pos hα0 hj₀2 (N + 1)
      have hQpos : (0 : ℝ) < (Q j₀ (N + 1) : ℝ) := by exact_mod_cast Q_pos j₀ (N + 1)
      have hqpos : (0 : ℝ) < (q j₀ (N + 1) : ℝ) := by exact_mod_cast q_pos j₀ (N + 1)
      calc
        (S₁.card : ℝ) * (((D j₀ α (N + 1) : ℝ) ^ (1 - (s : ℝ)) *
            (4 * r * (Q j₀ (N + 2) : ℝ)) ^ (s : ℝ)) / (P j₀ α (N + 2) : ℝ))
            ≤ 3 * (((D j₀ α (N + 1) : ℝ) ^ (1 - (s : ℝ)) *
                (4 * r * (Q j₀ (N + 2) : ℝ)) ^ (s : ℝ)) / (P j₀ α (N + 2) : ℝ)) := by
              gcongr
        _ = f N * r ^ (s : ℝ) := by
              dsimp [f]
              rw [hP_succ, hQ_succ]
              exact alg_step hDpos hQpos.le hqpos.le hr_pos.le
    have hμ_lt_top : μ j₀ α U ≠ ⊤ := by
      haveI : IsProbabilityMeasure (ν j₀ α) := by unfold ν; infer_instance
      have h_le_one : μ j₀ α U ≤ 1 := by
        unfold μ
        rw [Measure.map_apply (measurable_π hα0 hα1 hj₀1 hj₀2) hU_meas]
        exact (measure_mono (subset_univ _)).trans_eq measure_univ
      exact ne_top_of_le_ne_top ENNReal.one_ne_top h_le_one
    rw [← ENNReal.ofReal_toReal hμ_lt_top]
    calc
      ENNReal.ofReal (μ j₀ α U).toReal
          ≤ ENNReal.ofReal (f N * r ^ (s : ℝ)) := ENNReal.ofReal_le_ofReal h_real_bound
      _ ≤ ENNReal.ofReal (C * r ^ (s : ℝ)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            gcongr
            exact hf_le_C N
      _ = ENNReal.ofReal C * ENNReal.ofReal (r ^ (s : ℝ)) :=
            ENNReal.ofReal_mul hC_pos.le
      _ = ENNReal.ofReal C * ediam U ^ (s : ℝ) := by
            congr 1
            rw [← ENNReal.ofReal_rpow_of_pos hr_pos, ENNReal.ofReal_toReal hdiam_lt_top.ne]

private lemma hausdorffMeasure_K_ne_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {j₀ : ℕ}
    (hj₀1 : 8 ≤ (2 : ℝ) ^ ((1 - α) * (j₀ : ℝ)))
    (hj₀2 : 2 ≤ (2 : ℝ) ^ (α * (j₀ : ℝ)))
    {s : ℝ≥0} (hs0 : 0 < (s : ℝ)) (hsα : (s : ℝ) < α) :
    μH[(s : ℝ)] (K j₀ α) ≠ 0 := by
  haveI : ∀ j, IsProbabilityMeasure (νj j₀ α j) := isProbabilityMeasure_νj hα0 hj₀2
  haveI : IsProbabilityMeasure (ν j₀ α) := by unfold ν; infer_instance
  obtain ⟨C, hC_pos, h_ball⟩ := μ_ball_bound hα0 hα1 hj₀1 hj₀2 hs0 hsα
  let r₀ : ℝ≥0∞ := ENNReal.ofReal (1 / (2 * (Q j₀ 1 : ℝ)))
  have hr₀ : 0 < r₀ := by
    refine ENNReal.ofReal_pos.2 ?_
    have : (0 : ℝ) < (Q j₀ 1 : ℝ) := by exact_mod_cast Q_pos j₀ 1
    positivity
  have h_lower : (ENNReal.ofReal C)⁻¹ ≤ μH[(s : ℝ)] (K j₀ α) := by
    rw [Measure.hausdorffMeasure_apply]
    refine le_iSup₂_of_le r₀ hr₀ (le_iInf₂ fun t ht_cov => le_iInf fun ht_diam => ?_)
    have h_one : (1 : ℝ≥0∞) ≤ ∑' n : ℕ, μ j₀ α (closure (t n)) := by
      rw [← measure_univ (μ := ν j₀ α)]
      have hsub : Set.univ ⊆ π j₀ α ⁻¹' (⋃ n, closure (t n)) := by
        intro d _
        have hd : π j₀ α d ∈ K j₀ α := ⟨d, rfl⟩
        rcases mem_iUnion.1 (ht_cov hd) with ⟨n, hn⟩
        exact mem_iUnion.2 ⟨n, subset_closure hn⟩
      refine (measure_mono hsub).trans ?_
      rw [preimage_iUnion]
      refine (measure_iUnion_le _).trans ?_
      refine ENNReal.tsum_le_tsum fun n => ?_
      unfold μ
      rw [Measure.map_apply (measurable_π hα0 hα1 hj₀1 hj₀2) isClosed_closure.measurableSet]
    have h_term : ∀ n : ℕ,
        μ j₀ α (closure (t n)) ≤ ENNReal.ofReal C * ⨆ _ : (t n).Nonempty, ediam (t n) ^ (s : ℝ) := by
      intro n
      by_cases hne : (t n).Nonempty
      · have hd : ediam (closure (t n)) ≤ r₀ := by
          rw [Metric.ediam_closure]
          exact ht_diam n
        have hb := h_ball (closure (t n)) isClosed_closure.measurableSet hd
        rw [Metric.ediam_closure] at hb
        refine hb.trans ?_
        gcongr
        exact le_iSup (fun _ : (t n).Nonempty => ediam (t n) ^ (s : ℝ)) hne
      · have hempty : t n = ∅ := Set.not_nonempty_iff_eq_empty.1 hne
        simp [hempty]
    have h_sum : (1 : ℝ≥0∞) ≤ ENNReal.ofReal C *
        ∑' n : ℕ, ⨆ _ : (t n).Nonempty, ediam (t n) ^ (s : ℝ) := by
      refine h_one.trans ((ENNReal.tsum_le_tsum h_term).trans ?_)
      rw [ENNReal.tsum_mul_left]
    rw [ENNReal.inv_le_iff_le_mul (fun _ => (ENNReal.ofReal_pos.2 hC_pos).ne')
      (fun h => absurd h ENNReal.ofReal_ne_top)]
    exact h_sum
  have h_pos : 0 < (ENNReal.ofReal C)⁻¹ := ENNReal.inv_pos.2 ENNReal.ofReal_ne_top
  exact ne_of_gt (lt_of_lt_of_le h_pos h_lower)

private lemma le_dimH_G {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {j₀ : ℕ}
    (hj₀1 : 8 ≤ (2 : ℝ) ^ ((1 - α) * (j₀ : ℝ)))
    (hj₀2 : 2 ≤ (2 : ℝ) ^ (α * (j₀ : ℝ))) :
    ENNReal.ofReal α ≤ dimH (G j₀ α : Set ℝ) := by
  refine le_trans ?_ (dimH_mono (AddSubgroup.subset_closure : K j₀ α ⊆ (G j₀ α : Set ℝ)))
  refine le_of_forall_lt fun t ht => ?_
  by_cases ht0 : t = 0
  · subst ht0
    by_contra hle
    have h0 : dimH (K j₀ α) = 0 := le_antisymm (not_lt.1 hle) bot_le
    let s : ℝ≥0 := ⟨α / 2, by linarith⟩
    have hs0 : 0 < (s : ℝ) := by change 0 < α / 2; linarith
    have hsα : (s : ℝ) < α := by change α / 2 < α; linarith
    have hne := hausdorffMeasure_K_ne_zero hα0 hα1 hj₀1 hj₀2 hs0 hsα
    have hle' := le_dimH_of_hausdorffMeasure_ne_zero hne
    rw [h0] at hle'
    have : (s : ℝ≥0∞) = 0 := le_antisymm hle' bot_le
    simp at this
    linarith [show (s : ℝ) = 0 by exact_mod_cast this]
  · have ht_lt_top : t < ⊤ := lt_of_lt_of_le ht le_top
    let s : ℝ≥0 := t.toNNReal
    have hs_eq : (s : ℝ≥0∞) = t := ENNReal.coe_toNNReal ht_lt_top.ne
    have hs0 : 0 < (s : ℝ) := by
      rw [NNReal.coe_pos]
      exact ENNReal.toNNReal_pos ht0 ht_lt_top.ne
    have hsα : (s : ℝ) < α := by
      refine (ENNReal.ofReal_lt_ofReal_iff hα0).1 ?_
      rw [ENNReal.ofReal_coe_nnreal, hs_eq]
      exact ht
    have hne := hausdorffMeasure_K_ne_zero hα0 hα1 hj₀1 hj₀2 hs0 hsα
    have hle' := le_dimH_of_hausdorffMeasure_ne_zero hne
    rw [hs_eq] at hle'
    rcases lt_or_eq_of_le hle' with h | h_eq
    · exact h
    · let s' : ℝ≥0 := ⟨((s : ℝ) + α) / 2, by positivity⟩
      have hs'0 : (s : ℝ) < (s' : ℝ) := by change (s : ℝ) < ((s : ℝ) + α) / 2; linarith
      have hs'α : (s' : ℝ) < α := by change ((s : ℝ) + α) / 2 < α; linarith
      have hne' := hausdorffMeasure_K_ne_zero hα0 hα1 hj₀1 hj₀2 (hs0.trans hs'0) hs'α
      have hle'' := le_dimH_of_hausdorffMeasure_ne_zero hne'
      have hlt'' : t < (s' : ℝ≥0∞) := by
        rw [← hs_eq, ENNReal.coe_lt_coe]
        exact_mod_cast hs'0
      exact lt_of_lt_of_le hlt'' hle''

/-- The digit set used in the Erdős–Volkmann construction is analytic. -/
private theorem half_group :
    ∃ s : Set ℝ, AnalyticSet s ∧
      dimH (AddSubgroup.closure s : Set ℝ) = ENNReal.ofReal (1 / 2 : ℝ) := by
  let α : ℝ := 1 / 2
  have hα0 : 0 < α := by norm_num [α]
  have hα1 : α < 1 := by norm_num [α]
  obtain ⟨j, h₁, h₂⟩ := exists_j₀ hα0 hα1
  refine ⟨K j α, ?_, le_antisymm (dimH_G_le hα0 hα1 h₁ h₂) (le_dimH_G hα0 hα1 h₁ h₂)⟩
  have hm := measurable_π hα0 hα1 h₁ h₂
  simpa only [K, Set.image_univ] using
    (MeasurableSet.univ : MeasurableSet (Set.univ : Set (Ω j α))).analyticSet_image hm

end Erdos1154GroupProof

/-!
Edgar and Miller, "Borel subrings of the reals", Lemmas 1.2–1.4 and the
analytic extension. https://people.math.osu.edu/edgar.2/preprints/subring/subringpre.pdf
-/

noncomputable section

open Set MeasureTheory Filter
open scoped BigOperators Topology Pointwise

namespace EdgarMiller

def coeffSum (R : Subring ℝ) {n : ℕ} (c : Fin n → ℝ) : (Fin n → R) →+ ℝ where
  toFun x := ∑ i, c i * (x i : ℝ)
  map_zero' := by simp
  map_add' x y := by
    simp [mul_add, Finset.sum_add_distrib]

@[simp] theorem coeffSum_apply (R : Subring ℝ) {n : ℕ} (c : Fin n → ℝ) (x : Fin n → R) :
    coeffSum R c x = ∑ i, c i * (x i : ℝ) := rfl

def realSum {n : ℕ} (c : Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, c i * x i

theorem continuous_realSum {n : ℕ} (c : Fin n → ℝ) : Continuous (realSum c) := by
  unfold realSum
  fun_prop

/-- A shortest surjective coefficient sum over a subring has zero kernel. -/
theorem exists_bijective_coeffSum (R : Subring ℝ)
    (h : ∃ n : ℕ, ∃ c : Fin n → ℝ, Function.Surjective (coeffSum R c)) :
    ∃ n : ℕ, ∃ c : Fin n → ℝ, Function.Bijective (coeffSum R c) := by
  classical
  let has (n : ℕ) := ∃ c : Fin n → ℝ, Function.Surjective (coeffSum R c)
  let n := Nat.find h
  obtain ⟨c,hc⟩ : has n := Nat.find_spec h
  refine ⟨n,c,?_ ,hc⟩
  intro x y hxy
  by_contra hne
  let z : Fin n → R := x-y
  have hz : coeffSum R c z = 0 := by
    rw [show z=x-y by rfl, map_sub, hxy, sub_self]
  have hnez : ∃ i : Fin n, z i ≠ 0 := by
    by_contra! hzero
    exact hne (sub_eq_zero.mp (funext hzero))
  obtain ⟨i,hi⟩ := hnez
  have hpos : 0 < n := i.isLt.trans_le' (Nat.zero_le _)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hmin : ¬ has m := Nat.find_min h (show m < n by omega)
  apply hmin
  change ∃ c : Fin m → ℝ, Function.Surjective (coeffSum R c)
  let e : Fin n ≃ Fin (m+1) := finCongr hm
  let c' : Fin (m+1) → ℝ := c ∘ e.symm
  let b : Fin (m+1) → R := z ∘ e.symm
  let p : Fin (m+1) := e i
  have hb : (b p : ℝ) ≠ 0 := by
    simpa [b,p,Subring.coe_eq_zero_iff] using hi
  have heval (a : Fin n → R) : coeffSum R c' (a ∘ e.symm) = coeffSum R c a := by
    simp only [coeffSum_apply,c',Function.comp_apply]
    exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
  have hzero : coeffSum R c' b = 0 := (heval z).trans hz
  have hs : Function.Surjective (coeffSum R c') := fun r => by
    obtain ⟨v,hv⟩ := hc r
    exact ⟨v ∘ e.symm, (heval v).trans hv⟩
  refine ⟨c' ∘ p.succAbove, fun r => ?_⟩
  obtain ⟨a, ha⟩ := hs (r / (b p : ℝ))
  let a' (j : Fin m) : R := b p * a (p.succAbove j) - a p * b (p.succAbove j)
  refine ⟨a',?_⟩
  simp only [coeffSum_apply] at hzero ha
  rw [Fin.sum_univ_succAbove _ p] at hzero ha
  have hr : r = (c' p * (a p : ℝ) + ∑ j : Fin m, c' (p.succAbove j) * (a (p.succAbove j) : ℝ)) * (b p : ℝ) :=
    (div_eq_iff hb).mp ha.symm
  change (∑ j : Fin m, c' (p.succAbove j) *
    ((b p : ℝ) * (a (p.succAbove j) : ℝ) - (a p : ℝ) * (b (p.succAbove j) : ℝ))) = r
  rw [← add_zero r, hr]
  have heq : (∑ j : Fin m, c' (p.succAbove j) *
    ((b p : ℝ) * (a (p.succAbove j) : ℝ) - (a p : ℝ) * (b (p.succAbove j) : ℝ))) =
    (b p : ℝ) * (∑ j : Fin m, c' (p.succAbove j) * (a (p.succAbove j) : ℝ)) -
    (a p : ℝ) * (∑ j : Fin m, c' (p.succAbove j) * (b (p.succAbove j) : ℝ)) := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [heq]
  linear_combination - (a p : ℝ) * hzero

private theorem analytic_inter {X : Type*} [TopologicalSpace X] [T2Space X]
    {s t : Set X} (hs : AnalyticSet s) (ht : AnalyticSet t) : AnalyticSet (s∩t) := by
  let A : Bool → Set X := fun b => if b then s else t
  have hA : ∀ b, AnalyticSet (A b) := fun b => by cases b <;> simp [A, hs, ht]
  convert AnalyticSet.iInter hA using 1
  ext x
  simp [A, Bool.forall_bool, and_comm]

def tuples (R : Subring ℝ) (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∀ i, x i ∈ R}

private theorem analytic_tuples {R : Subring ℝ} (hR : AnalyticSet (R : Set ℝ))
    {n : ℕ} (hn : 0 < n) : AnalyticSet (tuples R n) := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have he : tuples R n = ⋂ i : Fin n, (fun x : Fin n → ℝ => x i) ⁻¹' (R : Set ℝ) := by
    ext x
    simp [tuples]
  rw [he]
  exact AnalyticSet.iInter (fun i => hR.preimage (continuous_apply i))

/-- Analyticity makes every inverse coordinate of a bijective coefficient sum Borel. -/
theorem eq_top_of_bijective_coeffSum {R : Subring ℝ} (hR : AnalyticSet (R : Set ℝ))
    {n : ℕ} (c : Fin n → ℝ) (hc : Function.Bijective (coeffSum R c)) : R = ⊤ := by
  have hn : 0 < n := by
    by_contra! h
    have hz : n = 0 := Nat.eq_zero_of_le_zero h
    subst n
    obtain ⟨a,ha⟩ := hc.2 1
    simp at ha
  let i : Fin n := ⟨0,hn⟩
  let e : (Fin n → R) ≃+ ℝ := AddEquiv.ofBijective (coeffSum R c) hc
  let τ : ℝ →+ ℝ :=
    { toFun := fun x => ((e.symm x) i : ℝ)
      map_zero' := by simp
      map_add' := fun x y => by simp }
  have preimg_image (U : Set ℝ) :
      τ ⁻¹' U = realSum c '' (tuples R n ∩ (fun x : Fin n → ℝ => x i) ⁻¹' U) := by
    ext x
    constructor
    · intro hx
      refine ⟨fun j => ((e.symm x) j : ℝ), ⟨fun j => ((e.symm x) j).2,hx⟩,?_⟩
      exact e.apply_symm_apply x
    · rintro ⟨a,⟨ha,haU⟩,rfl⟩
      let b : Fin n → R := fun j => ⟨a j, ha j⟩
      have hb : e b = realSum c a := rfl
      change ((e.symm (realSum c a)) i : ℝ) ∈ U
      rw [← hb, e.symm_apply_apply]
      exact haU
  have analyt (U : Set ℝ) (hU : MeasurableSet U) : AnalyticSet (τ ⁻¹' U) := by
    rw [preimg_image]
    exact (analytic_inter (analytic_tuples hR hn)
      (hU.analyticSet.preimage (continuous_apply i))).image_of_continuous (continuous_realSum c)
  have hτ : Measurable τ := by
    intro U hU
    apply (analyt U hU).measurableSet_of_compl
    rw [← preimage_compl]
    exact analyt Uᶜ hU.compl
  have hcont : Continuous τ := Measure.AddMonoidHom.continuous_of_measurable τ hτ
  have hl (x : ℝ) : τ x = x * τ 1 := by
    simpa [smul_eq_mul] using map_real_smul τ hcont x (1:ℝ)
  have hne : τ 1 ≠ 0 := by
    intro hz
    let b : Fin n → R := fun _ => 1
    have hb : τ (e b) = 1 := by change ((e.symm (e b)) i : ℝ) = 1; simp [b]
    rw [hl,hz,mul_zero] at hb
    exact zero_ne_one hb
  apply top_unique
  intro x _
  have hx : τ (x/τ 1) = x := by rw [hl,div_mul_cancel₀ _ hne]
  rw [← hx]
  exact ((e.symm (x/τ 1)) i).2

/-- A positive-measure measurable subset of a coefficient-sum range gives surjectivity. -/
theorem surjective_of_positive_subset {R : Subring ℝ} {n : ℕ} {c : Fin n → ℝ}
    {S : Set ℝ} (hs : MeasurableSet S) (hpos : 0 < volume S)
    (hsub : S ⊆ range (coeffSum R c)) : Function.Surjective (coeffSum R c) := by
  let G : AddSubgroup ℝ := (coeffSum R c).range
  have hsubG : S ⊆ (G : Set ℝ) := hsub
  have h := Measure.sub_mem_nhds_zero_of_addHaar_pos (volume : Measure ℝ) S hs hpos
  have hG : (G : Set ℝ) ∈ 𝓝 0 := mem_of_superset h (by
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact G.sub_mem (hsubG hx) (hsubG hy))
  have hopen : IsOpen (G : Set ℝ) := G.isOpen_of_mem_nhds hG
  have he : (G : Set ℝ) = univ :=
    IsClopen.eq_univ ⟨G.isClosed_of_isOpen hopen,hopen⟩ ⟨0,G.zero_mem⟩
  exact range_eq_univ.mp he

/-- The algebraic and descriptive-set-theoretic part of Edgar–Miller's proof. -/
theorem eq_top_of_positive_projection {R : Subring ℝ} (hR : AnalyticSet (R : Set ℝ))
    (h : ∃ (n : ℕ) (c : Fin n → ℝ) (S : Set ℝ), MeasurableSet S ∧ 0 < volume S ∧
      S ⊆ range (coeffSum R c)) : R = ⊤ := by
  obtain ⟨n,c,S,hs,hpos,hsub⟩ := h
  obtain ⟨_,d,hd⟩ := exists_bijective_coeffSum R ⟨n,c,surjective_of_positive_subset hs hpos hsub⟩
  exact eq_top_of_bijective_coeffSum hR d hd

end EdgarMiller


open Set MeasureTheory Metric
open scoped ENNReal NNReal Topology BigOperators

namespace EdgarMillerProjection

def uniformInterval : Measure ℝ := volume.restrict (Icc (0:ℝ) 1)

instance : IsProbabilityMeasure uniformInterval where
  measure_univ := by simp [uniformInterval, Real.volume_Icc]

def directions (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ => uniformInterval

instance (n : ℕ) : IsProbabilityMeasure (directions n) := by
  unfold directions
  infer_instance

def dot {n : ℕ} (a b : Fin n → ℝ) : ℝ := ∑ i, a i * b i

theorem continuous_dot {n : ℕ} : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) => dot p.1 p.2) := by
  unfold dot
  fun_prop

private theorem measure_one_coordinate {v z t : ℝ} (hv : v ≠ 0) (_ht : 0 ≤ t) :
    uniformInterval {x : ℝ | |v*x+z| ≤ t} ≤ ENNReal.ofReal (2*t/|v|) := by
  let c := -z/v
  have he (x : ℝ) : v*x+z = v*(x-c) := by
    dsimp [c]
    field_simp
    ring
  have hp : 0 < |v| := abs_pos.mpr hv
  have hsub : {x : ℝ | |v*x+z| ≤ t} ⊆ closedBall c (t/|v|) := by
    intro x hx
    rw [mem_closedBall, Real.dist_eq]
    apply (le_div_iff₀ hp).mpr
    have hx' : |v*x+z| ≤ t := hx
    rw [he, abs_mul, mul_comm] at hx'
    exact hx'
  calc
    uniformInterval _ ≤ uniformInterval (closedBall c (t/|v|)) := measure_mono hsub
    _ ≤ volume (closedBall c (t/|v|)) := Measure.restrict_le_self _
    _ = ENNReal.ofReal (2*t/|v|) := by rw [Real.volume_closedBall, mul_div_assoc]

/-- With independent uniform coefficients on [0,1], a slab has mass at most
its one-coordinate width. -/
theorem slab_measure_le {n : ℕ} (v : Fin (n+1) → ℝ) (i : Fin (n+1))
    (hv : v i ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    directions (n+1) {a | |dot v a| ≤ t} ≤ ENNReal.ofReal (2*t/|v i|) := by
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i
  let A : Set (ℝ × (Fin n → ℝ)) := {p | |v i * p.1 + ∑ j : Fin n, v (i.succAbove j) * p.2 j| ≤ t}
  have hA : MeasurableSet A := by
    apply measurableSet_le
    · fun_prop
    · exact measurable_const
  have hE : MeasurePreserving E (directions (n+1)) (uniformInterval.prod (directions n)) :=
    measurePreserving_piFinSuccAbove (fun _ => uniformInterval) i
  have hpre : E ⁻¹' A = {a | |dot v a| ≤ t} := by
    ext a
    simp only [A, mem_preimage, mem_ofPred_eq, dot, Fin.sum_univ_succAbove _ i]
    rfl
  rw [← hpre, hE.measure_preimage hA.nullMeasurableSet, Measure.prod_apply_symm hA]
  calc
    _ ≤ ∫⁻ _ : Fin n → ℝ, ENNReal.ofReal (2*t/|v i|) ∂directions n := by
      refine lintegral_mono (fun a => ?_)
      change uniformInterval {x : ℝ | |v i*x + ∑ j : Fin n, v (i.succAbove j)*a j| ≤ t} ≤ _
      exact measure_one_coordinate hv ht
    _ = _ := by simp

end EdgarMillerProjection



open Set MeasureTheory Metric Filter
open scoped ENNReal NNReal Topology

namespace EdgarMillerEnergy

def near {X : Type*} [EDist X] (r : ℝ≥0∞) : Set (X × X) :=
  {p | edist p.1 p.2 ≤ r}

private theorem measurableSet_near {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] (r : ℝ≥0∞) :
    MeasurableSet (near (X := X) r) := by
  unfold near
  exact measurableSet_le (by fun_prop) measurable_const

def dyadic (k : ℕ) : ℝ≥0∞ := (2:ℝ≥0∞)⁻¹ ^ k

private theorem dyadic_lt : (2:ℝ≥0∞)⁻¹ < 1 := by norm_num

private theorem bound_inverse (a : ℝ≥0∞) :
    a⁻¹ ≤ 1 + ∑' k : ℕ, if a ≤ dyadic k then (2:ℝ≥0∞)^(k+1) else 0 := by
  by_cases hb : 1 ≤ a
  · exact (ENNReal.inv_le_one.mpr hb).trans le_self_add
  by_cases ha : a = 0
  · subst a
    simp only [zero_le, if_true, ENNReal.inv_zero, top_le_iff]
    suffices htop : (∑' k : ℕ, (2:ℝ≥0∞)^(k+1)) = ⊤ by simp [htop]
    apply le_antisymm le_top
    calc
      ⊤ = ∑' _ : ℕ, (1:ℝ≥0∞) := by simp
      _ ≤ _ := ENNReal.tsum_le_tsum (fun k => one_le_pow₀ (by norm_num))
  have hex : ∃ k : ℕ, dyadic k < a := by
    have hlim : Tendsto dyadic atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one dyadic_lt
    exact (hlim.eventually (gt_mem_nhds (pos_iff_ne_zero.mpr ha))).exists
  let k := Nat.find hex
  have hk : dyadic k < a := Nat.find_spec hex
  have hk0 : k ≠ 0 := by
    intro he
    rw [he,dyadic,pow_zero] at hk
    exact hb hk.le
  let j := k-1
  have hj : j < k := by dsimp [j]; omega
  have hjk : j+1 = k := by dsimp [j]; omega
  have hja : a ≤ dyadic j := le_of_not_gt (Nat.find_min hex hj)
  calc
    a⁻¹ ≤ (dyadic k)⁻¹ := ENNReal.inv_le_inv.mpr hk.le
    _ = (2:ℝ≥0∞)^(j+1) := by rw [dyadic, ← ENNReal.inv_pow, inv_inv, hjk]
    _ ≤ ∑' l : ℕ, if a ≤ dyadic l then (2:ℝ≥0∞)^(l+1) else 0 := by
      have h := ENNReal.le_tsum (f := fun l : ℕ => if a ≤ dyadic l then (2:ℝ≥0∞)^(l+1) else 0) j
      rwa [if_pos hja] at h
    _ ≤ _ := le_add_self

/-- Integrate inverse distance using a geometric upper bound on dyadic small-ball probabilities. -/
theorem lintegral_inv_edist_lt_top {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [SecondCountableTopology X] (ν : Measure (X × X)) [IsProbabilityMeasure ν]
    {B q : ℝ≥0∞} (hB : B ≠ ⊤) (hq : 2*q < 1)
    (hnear : ∀ k : ℕ, ν (near (dyadic k)) ≤ B*q^k) :
    (∫⁻ p : X×X, (edist p.1 p.2)⁻¹ ∂ν) < ⊤ := by
  let v (k : ℕ) : X×X → ℝ≥0∞ := (near (dyadic k)).indicator (fun _ => (2:ℝ≥0∞)^(k+1))
  have hv (k : ℕ) : Measurable (v k) := measurable_const.indicator (measurableSet_near _)
  have hdom (p : X×X) : (edist p.1 p.2)⁻¹ ≤ 1 + ∑' k : ℕ, v k p :=
    (bound_inverse (edist p.1 p.2)).trans_eq (by
      congr 1
      apply tsum_congr
      intro k
      by_cases h : edist p.1 p.2 ≤ dyadic k <;> simp [v,near,h])
  refine (lintegral_mono hdom).trans_lt ?_
  rw [lintegral_add_left measurable_const, lintegral_tsum (fun k => (hv k).aemeasurable)]
  simp only [lintegral_const, measure_univ, mul_one]
  have hBd : (∑' k : ℕ, ∫⁻ p : X×X, v k p ∂ν) ≤ (2*B) * ∑' k : ℕ, (2*q)^k := by
    rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro k
    change (∫⁻ p, (near (dyadic k)).indicator (fun _ => (2:ℝ≥0∞)^(k+1)) p ∂ν) ≤ _
    rw [lintegral_indicator_const (measurableSet_near _)]
    calc
      _ ≤ (2:ℝ≥0∞)^(k+1) * (B*q^k) := mul_le_mul_right (hnear k) _
      _ = _ := by rw [pow_succ,mul_pow]; ac_rfl
  have hfin : (2*B) * (∑' k : ℕ, (2*q)^k) < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) hB.lt_top)
      (tsum_geometric_lt_top.mpr hq)
  exact ENNReal.add_lt_top.mpr ⟨by norm_num, hBd.trans_lt hfin⟩

/-- Independent coordinates improve the small-ball exponent by a factor equal to their count. -/
theorem near_product_measure_le (μ : Measure ℝ) [IsProbabilityMeasure μ] {n : ℕ}
    {r B : ℝ≥0∞} (hball : ∀ x : ℝ, μ (closedEBall x r) ≤ B) :
    ((Measure.pi (fun _ : Fin n => μ)).prod (Measure.pi (fun _ : Fin n => μ))) (near r) ≤ B^n := by
  let ν := Measure.pi (fun _ : Fin n => μ)
  change (ν.prod ν) (near r) ≤ B^n
  rw [Measure.prod_apply (measurableSet_near r)]
  have hs (x : Fin n → ℝ) : (Prod.mk x ⁻¹' near r) = Set.pi univ (fun i => closedEBall (x i) r) := by
    ext y
    simp only [Set.mem_preimage, near, Set.mem_ofPred_eq, Set.mem_univ_pi, mem_closedEBall,
      edist_pi_le_iff]
    exact forall_congr' (fun i => by rw [edist_comm])
  calc
    _ ≤ ∫⁻ _ : Fin n → ℝ, B^n ∂ν := by
      refine lintegral_mono (fun x => ?_)
      rw [hs]
      change (Measure.pi (fun _ : Fin n => μ)) (Set.pi univ (fun i => closedEBall (x i) r)) ≤ B^n
      rw [Measure.pi_pi]
      exact (Finset.prod_le_prod' (fun i _ => hball (x i))).trans_eq (by simp)
    _ = _ := by simp [ν]

end EdgarMillerEnergy



open Set MeasureTheory Metric
open scoped ENNReal NNReal

namespace EdgarMillerSmoothing

def kernel (r : ℝ) (z y : ℝ) : ℝ≥0∞ := if dist y z ≤ r then 1 else 0

private theorem measurable_kernel (r : ℝ) :
    Measurable (fun p : ℝ × ℝ => kernel r p.1 p.2) := by
  unfold kernel
  apply Measurable.ite
  · exact measurableSet_le (by fun_prop) measurable_const
  · exact measurable_const
  · exact measurable_const

private theorem kernel_lintegral (r : ℝ) (z : ℝ) (ν : Measure ℝ) :
    (∫⁻ y, kernel r z y ∂ν) = ν (closedBall z r) := by
  change (∫⁻ y, (closedBall z r).indicator (fun _ => (1:ℝ≥0∞)) y ∂ν) = _
  rw [lintegral_indicator_const isClosed_closedBall.measurableSet, one_mul]

def smooth (ν : Measure ℝ) (r : ℝ) (z : ℝ) : ℝ≥0∞ := ∫⁻ y, kernel r z y ∂ν

theorem measurable_smooth (ν : Measure ℝ) [SFinite ν] (r : ℝ) : Measurable (smooth ν r) :=
  (measurable_kernel r).lintegral_prod_right'

def collision (ν : Measure ℝ) (r : ℝ) : ℝ≥0∞ := (ν.prod ν) {p | dist p.1 p.2 ≤ r}

private theorem measurableSet_collision (r : ℝ) : MeasurableSet {p : ℝ×ℝ | dist p.1 p.2 ≤ r} :=
  measurableSet_le (by fun_prop) measurable_const

theorem lintegral_smooth_restrict (ν : Measure ℝ) [IsProbabilityMeasure ν] {r : ℝ}
    {O S : Set ℝ} (_hO : MeasurableSet O) (hS : ∀ᵐ y ∂ν, y ∈ S)
    (hballs : ∀ y ∈ S, closedBall y r ⊆ O) :
    (∫⁻ z, smooth ν r z ∂(volume.restrict O)) = ENNReal.ofReal (2*r) := by
  unfold smooth
  rw [lintegral_lintegral_swap (measurable_kernel r).aemeasurable]
  calc
    _ = ∫⁻ _ : ℝ, ENNReal.ofReal (2*r) ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [hS] with y hy
      have he : (fun z => kernel r z y) = fun z => kernel r y z := by
        funext z
        unfold kernel
        rw [dist_comm]
      rw [he, kernel_lintegral, Measure.restrict_apply isClosed_closedBall.measurableSet,
        inter_eq_left.mpr (hballs y hy), Real.volume_closedBall]
    _ = _ := by simp

theorem lintegral_smooth_sq_le (ν : Measure ℝ) [IsProbabilityMeasure ν] (r : ℝ) (_hr : 0 ≤ r) :
    (∫⁻ z, smooth ν r z ^ (2:ℕ)) ≤ ENNReal.ofReal (2*r) * collision ν (2*r) := by
  let H (p : ℝ × (ℝ × ℝ)) := kernel r p.1 p.2.1 * kernel r p.1 p.2.2
  have hmH : Measurable H := by
    exact ((measurable_kernel r).comp (measurable_fst.prodMk measurable_snd.fst)).mul
      ((measurable_kernel r).comp (measurable_fst.prodMk measurable_snd.snd))
  have hm (z : ℝ) : Measurable (kernel r z) :=
    (measurable_kernel r).comp (measurable_const.prodMk measurable_id)
  have hleft (z : ℝ) : smooth ν r z ^ (2:ℕ) = (∫⁻ p, H (z,p) ∂(ν.prod ν)) := by
    rw [show (fun p : ℝ×ℝ => H (z,p)) = (fun p => kernel r z p.1 * kernel r z p.2) from rfl]
    rw [lintegral_prod_mul (hm z).aemeasurable (hm z).aemeasurable, pow_two, smooth]
  simp_rw [hleft]
  rw [lintegral_lintegral_swap hmH.aemeasurable]
  have hs (p : ℝ×ℝ) : (∫⁻ z, H (z,p)) =
      volume (closedBall p.1 r ∩ closedBall p.2 r) := by
    have he : (fun z => H (z,p)) =
        (closedBall p.1 r ∩ closedBall p.2 r).indicator (fun _ => (1:ℝ≥0∞)) := by
      funext z
      simp only [H,kernel,dist_comm p.1 z,dist_comm p.2 z]
      by_cases ha : dist z p.1 ≤ r <;> by_cases hb : dist z p.2 ≤ r <;> simp [ha,hb]
    rw [he,lintegral_indicator_const (isClosed_closedBall.inter isClosed_closedBall).measurableSet,one_mul]
  simp_rw [hs, collision]
  rw [← lintegral_indicator_const (measurableSet_collision (2*r)) (ENNReal.ofReal (2*r))]
  refine lintegral_mono (fun p => ?_)
  by_cases he : dist p.1 p.2 ≤ 2*r
  · rw [indicator_of_mem (show p ∈ {p : ℝ×ℝ | dist p.1 p.2 ≤ 2*r} from he)]
    exact (measure_mono inter_subset_left).trans_eq (Real.volume_closedBall _ _)
  · rw [indicator_of_notMem (show p ∉ {p : ℝ×ℝ | dist p.1 p.2 ≤ 2*r} from he)]
    have hempty : closedBall p.1 r ∩ closedBall p.2 r = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro z ⟨h1,h2⟩
      exact he ((dist_triangle_left p.1 p.2 z).trans (by
        have h1' : dist z p.1 ≤ r := h1
        have h2' : dist z p.2 ≤ r := h2
        linarith))
    simp [hempty]

/-- A collision upper bound forces positive volume in every open set that contains
the smoothing balls around the support. -/
theorem lower_volume_of_collision (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {r : ℝ} (hr : 0 < r) {C : ℝ≥0∞} (_hCn : C ≠ ⊤)
    (hcollision : collision ν (2*r) ≤ C * ENNReal.ofReal (2*r))
    {O S : Set ℝ} (hO : MeasurableSet O) (hS : ∀ᵐ y ∂ν, y ∈ S)
    (hballs : ∀ y ∈ S, closedBall y r ⊆ O) :
    1 ≤ C * volume O := by
  let R := ENNReal.ofReal (2*r)
  have hR0 : R ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hRn : R ≠ ⊤ := ENNReal.ofReal_ne_top
  let u := smooth ν r
  let μ : Measure ℝ := volume.restrict O
  have hu : Measurable u := measurable_smooth ν r
  have hA : (∫⁻ z, u z ∂μ) = R := lintegral_smooth_restrict ν hO hS hballs
  have hB : (∫⁻ z, (u z)^(2:ℝ) ∂μ) ≤ C * R^2 := by
    simp only [ENNReal.rpow_ofNat]
    calc
      _ ≤ (∫⁻ z, (u z)^(2:ℕ)) := lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl)
      _ ≤ R * collision ν (2*r) := lintegral_smooth_sq_le ν r hr.le
      _ ≤ R * (C * R) := mul_le_mul_right hcollision R
      _ = _ := by rw [pow_two]; ac_rfl
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (Real.HolderConjugate.two_two)
    (f := u) (g := fun _ => 1) hu.aemeasurable measurable_const.aemeasurable
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul] at hH
  have hμ : μ univ = volume O := by simp [μ]
  rw [hA,hμ] at hH
  have hH' := hH.trans (mul_le_mul_left (ENNReal.rpow_le_rpow hB (by norm_num)) _)
  have hSq := pow_le_pow_left' hH' 2
  have h0 : R^2 ≤ (C*R^2)*volume O := by
    have he : (1 / 2 : ℝ) * 2 = 1 := by norm_num
    simpa only [mul_pow, ← ENNReal.rpow_mul_natCast, Nat.cast_ofNat, he,
      ENNReal.rpow_one] using hSq
  by_contra! hlt
  have hmul : C * volume O * R^2 < 1 * R^2 := by
    have hh := ENNReal.mul_lt_mul_right (pow_ne_zero 2 hR0) (ENNReal.pow_ne_top hRn) hlt
    simpa only [mul_comm] using hh
  exact (not_lt_of_ge h0) (by simpa [mul_comm,mul_left_comm,mul_assoc] using hmul)

end EdgarMillerSmoothing

namespace EdgarMillerProjection

open Filter
open EdgarMillerSmoothing EdgarMillerEnergy

def cube (n : ℕ) : Set (Fin n → ℝ) := Set.pi univ (fun _ => Icc (0:ℝ) 1)

theorem isCompact_cube (n : ℕ) : IsCompact (cube n) := isCompact_univ_pi (fun _ => isCompact_Icc)

theorem ae_in_cube (n : ℕ) : ∀ᵐ a ∂directions n, a ∈ cube n := by
  have hmeas := (isCompact_cube n).isClosed.measurableSet
  have h : directions n (cube n) = 1 := by
    rw [cube,directions,Measure.pi_pi]
    simp [uniformInterval,Measure.restrict_apply measurableSet_Icc,Real.volume_Icc]
  rw [ae_iff]
  change directions n (cube n)ᶜ = 0
  rw [measure_compl hmeas (by simp), measure_univ,h,tsub_self]

private theorem dot_sub {n : ℕ} (a x y : Fin n → ℝ) :
    dot a x - dot a y = dot (x-y) a := by
  unfold dot
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.sub_apply]
  ring

private theorem slab_norm_bound {n : ℕ} (x y : Fin (n+1) → ℝ) {t : ℝ} (ht : 0<t) :
    directions (n+1) {a | dist (dot a x) (dot a y) ≤ t} ≤
      ENNReal.ofReal (2*t) * (edist x y)⁻¹ := by
  by_cases he : x = y
  · subst y
    rw [edist_self, ENNReal.inv_zero, ENNReal.mul_top (by positivity)]
    exact le_top
  obtain ⟨i,hi⟩ : ∃ i : Fin (n+1), edist (x i) (y i) = edist x y := by
    rw [edist_pi_def,Finset.sup_univ_eq_iSup]
    exact exists_eq_ciSup_of_finite
  have hv : (x-y) i ≠ 0 := by
    intro hz
    have heq : x i = y i := sub_eq_zero.mp hz
    have hz' : edist x y = 0 := by rw [← hi,heq,edist_self]
    exact he (edist_eq_zero.mp hz')
  have hset : {a | dist (dot a x) (dot a y) ≤ t} = {a | |dot (x-y) a| ≤ t} := by
    ext a
    simp only [mem_ofPred_eq,Real.dist_eq,dot_sub]
  rw [hset, ← hi, edist_dist, Real.dist_eq]
  refine (slab_measure_le (x-y) i hv ht.le).trans_eq ?_
  rw [ENNReal.ofReal_div_of_pos (abs_pos.mpr hv)]
  rfl

private theorem collision_map {n : ℕ} (ν : Measure (Fin n → ℝ)) [IsProbabilityMeasure ν]
    (a : Fin n → ℝ) (t : ℝ) :
    collision (ν.map (dot a)) t = (ν.prod ν) {p | dist (dot a p.1) (dot a p.2) ≤ t} := by
  have hf : Measurable (dot a) := (continuous_dot.comp (continuous_const.prodMk continuous_id)).measurable
  unfold collision
  rw [Measure.map_prod_map _ _ hf hf, Measure.map_apply (hf.prodMap hf)
    (measurableSet_le (by fun_prop) measurable_const)]
  rfl

/-- Finite inverse-distance energy produces a direction with a collision bound at
each positive precision. -/
theorem exists_small_collision {n : ℕ} (ν : Measure (Fin (n+1) → ℝ)) [IsProbabilityMeasure ν]
    (henergy : (∫⁻ p : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ), (edist p.1 p.2)⁻¹ ∂ν.prod ν) < ⊤) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C ≠ ⊤ ∧ ∀ t : ℝ, 0 < t →
      ∃ a ∈ cube (n+1), collision (ν.map (dot a)) t ≤ C * ENNReal.ofReal t := by
  let I := ∫⁻ p : (Fin (n+1) → ℝ) × (Fin (n+1) → ℝ), (edist p.1 p.2)⁻¹ ∂(ν.prod ν)
  let C := 2*I+1
  have hi : I < ⊤ := henergy
  have hC : 2*I < C := ENNReal.lt_add_right (ENNReal.mul_ne_top (by norm_num) hi.ne) (by norm_num)
  have hCn : C ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by norm_num) hi.ne,by norm_num⟩
  refine ⟨C, zero_le.trans_lt hC, hCn, fun t ht => ?_⟩
  let T := {p : (Fin (n+1) → ℝ) × ((Fin (n+1)→ℝ) × (Fin (n+1)→ℝ)) |
    dist (dot p.1 p.2.1) (dot p.1 p.2.2) ≤ t}
  have hT : MeasurableSet T := by
    apply measurableSet_le
    · exact ((continuous_dot.comp (continuous_fst.prodMk continuous_snd.fst)).dist
        (continuous_dot.comp (continuous_fst.prodMk continuous_snd.snd))).measurable
    · exact measurable_const
  have hA : (∫⁻ a, collision (ν.map (dot a)) t ∂directions (n+1)) ≤ ENNReal.ofReal t * (2*I) := by
    simp_rw [collision_map]
    change (∫⁻ a, (ν.prod ν) (Prod.mk a ⁻¹' T) ∂directions (n+1)) ≤ _
    rw [← Measure.prod_apply hT,Measure.prod_apply_symm hT]
    calc
      _ ≤ ∫⁻ p : (Fin (n+1)→ℝ) × (Fin (n+1)→ℝ), ENNReal.ofReal (2*t) * (edist p.1 p.2)⁻¹ ∂ν.prod ν :=
        lintegral_mono (fun p => slab_norm_bound p.1 p.2 ht)
      _ = _ := by
        rw [lintegral_const_mul'' _ (by fun_prop), ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
        simp [I,mul_comm,mul_assoc]
  by_contra! h
  have hL : C * ENNReal.ofReal t ≤ ∫⁻ a, collision (ν.map (dot a)) t ∂directions (n+1) := by
    calc
      _ = ∫⁻ _ : Fin (n+1) → ℝ, C * ENNReal.ofReal t ∂directions (n+1) := by simp
      _ ≤ _ := lintegral_mono_ae (by
        filter_upwards [ae_in_cube (n+1)] with a ha
        exact (h a ha).le)
  exact (not_lt_of_ge (hL.trans hA)) (by
    rw [mul_comm C]
    exact ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top hC)

/-- Uniform collision bounds at arbitrarily fine scales give a positive-measure
projection of a compact set. -/
theorem exists_positive_projection_of_energy {n : ℕ} (ν : Measure (Fin (n+1)→ℝ))
    [IsProbabilityMeasure ν] {K : Set (Fin (n+1)→ℝ)} (hK : IsCompact K) (hν : ∀ᵐ x ∂ν, x∈K)
    (henergy : (∫⁻ p : (Fin (n+1)→ℝ) × (Fin (n+1)→ℝ), (edist p.1 p.2)⁻¹ ∂ν.prod ν) < ⊤) :
    ∃ a ∈ cube (n+1), 0 < volume (dot a '' K) := by
  obtain ⟨C,hCp,hCn,hC⟩ := exists_small_collision ν henergy
  let r (k : ℕ) := (2:ℝ)⁻¹ ^ k
  have hr (k : ℕ) : 0 < r k := by unfold r; positivity
  choose a ha H using fun k : ℕ => hC (2*r k) (by positivity [hr k])
  obtain ⟨b,hbc,φ,hφ,hconv⟩ := (isCompact_cube (n+1)).isSeqCompact ha
  have hcont (x : Fin (n+1) → ℝ) : Continuous (dot x) :=
    continuous_dot.comp (continuous_const.prodMk continuous_id)
  let S := dot b '' K
  have hS : IsCompact S := hK.image (hcont b)
  refine ⟨b,hbc,?_⟩
  by_contra! hzero
  have ho : volume S < C⁻¹ := lt_of_le_of_lt hzero (ENNReal.inv_pos.mpr hCn)
  obtain ⟨O,hOS,hO,hvol⟩ := S.exists_isOpen_lt_of_lt _ ho
  obtain ⟨δ,hδ,hδO⟩ := hS.exists_thickening_subset_open hO hOS
  have hUC : UniformContinuousOn (fun p : (Fin (n+1)→ℝ) × (Fin (n+1)→ℝ) => dot p.1 p.2)
      (cube (n+1) ×ˢ K) :=
    ((isCompact_cube (n+1)).prod hK).uniformContinuousOn_of_continuous continuous_dot.continuousOn
  obtain ⟨ε,hε,hεUC⟩ := Metric.uniformContinuousOn_iff.mp hUC (δ/2) (half_pos hδ)
  have hlimr : Tendsto r atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hrsmall := (hlimr.comp hφ.tendsto_atTop).eventually (gt_mem_nhds (half_pos hδ))
  have haSmall := (tendsto_iff_dist_tendsto_zero.mp hconv).eventually (gt_mem_nhds hε)
  obtain ⟨k,hk,haK⟩ := (hrsmall.and haSmall).exists
  let ν' := ν.map (dot (a (φ k)))
  let S' := dot (a (φ k)) '' K
  have hi : IsProbabilityMeasure ν' := Measure.isProbabilityMeasure_map (hcont _).measurable.aemeasurable
  have hν' : ∀ᵐ x ∂ν', x ∈ S' := by
    have hmeas : MeasurableSet S' := (hK.image (hcont _)).isClosed.measurableSet
    exact (ae_map_iff (hcont (a (φ k))).measurable.aemeasurable hmeas).mpr
      (hν.mono (fun x hx => mem_image_of_mem _ hx))
  have hbO (x : ℝ) (hx : x ∈ S') : closedBall x (r (φ k)) ⊆ O := by
    obtain ⟨y,hy,rfl⟩ := hx
    intro z hz
    apply hδO
    apply Metric.mem_thickening_iff.mpr
    refine ⟨dot b y, mem_image_of_mem _ hy,?_⟩
    have hprod : dist ((a (φ k)),y) (b,y) < ε := by
      rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg]
      exact haK
    have hh := hεUC (a (φ k),y) ⟨ha _,hy⟩ (b,y) ⟨hbc,hy⟩ hprod
    exact (dist_triangle z _ _).trans_lt (by
      have hz' : dist z (dot (a (φ k)) y) ≤ r (φ k) := hz
      change dist (dot (a (φ k)) y) (dot b y) < δ/2 at hh
      change r (φ k) < δ/2 at hk
      linarith)
  have hvol' : 1 ≤ C * volume O :=
    lower_volume_of_collision ν' (hr _) hCn (H _) hO.measurableSet hν' hbO
  apply (not_lt_of_ge hvol')
  exact (ENNReal.mul_lt_mul_right hCp.ne' hCn hvol).trans_eq (ENNReal.mul_inv_cancel hCp.ne' hCn)

end EdgarMillerProjection
namespace EdgarMillerProjection

open EdgarMillerEnergy

/-- Positive Frostman exponent on a compact real set implies that some finite
Cartesian power has a positive-volume linear image. -/
theorem positive_projection_of_frostman (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {K : Set ℝ} (hK : IsCompact K) (hμ : μ K = 1)
    {s : ℝ} (hs : 0 < s) {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hball : ∀ x : ℝ, ∀ k : ℕ, μ (closedEBall x (EdgarMillerEnergy.dyadic k)) ≤ B*(EdgarMillerEnergy.dyadic k)^s) :
    ∃ n : ℕ, ∃ a : Fin n → ℝ, 0 < volume (dot a '' Set.pi univ (fun _ => K)) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (1/s)
  let m := n+1
  have hs' : 1 < s*(m:ℝ) := by
    have h := (div_lt_iff₀ hs).mp hn
    dsimp [m]
    push_cast
    nlinarith
  let ν := Measure.pi (fun _ : Fin m => μ)
  let Kp : Set (Fin m→ℝ) := Set.pi univ (fun _ => K)
  have hKp : IsCompact Kp := isCompact_univ_pi (fun _ => hK)
  have hνK : ν Kp = 1 := by
    unfold ν Kp
    rw [Measure.pi_pi]
    simp [hμ]
  have hν : ∀ᵐ a ∂ν, a ∈ Kp := by
    rw [ae_iff]
    change ν Kpᶜ = 0
    rw [measure_compl hKp.isClosed.measurableSet (by simp), measure_univ,hνK,tsub_self]
  let q : ℝ≥0∞ := (2:ℝ≥0∞)⁻¹ ^ (s*(m:ℝ))
  have hq : 2*q < 1 := by
    have he : 2*q = (2:ℝ≥0∞)^(1-s*(m:ℝ)) := by
      unfold q
      rw [ENNReal.inv_rpow, ← ENNReal.rpow_neg, sub_eq_add_neg,
        ENNReal.rpow_add _ _ (by norm_num) (by norm_num), ENNReal.rpow_one]
    rw [he]
    calc
      _ < (2:ℝ≥0∞)^(0:ℝ) := ENNReal.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
        (sub_neg.mpr hs')
      _ = 1 := ENNReal.rpow_zero
  have hnear (k : ℕ) : (ν.prod ν) (near (dyadic k)) ≤ B^m*q^k := by
    refine (near_product_measure_le μ (fun x => hball x k)).trans_eq ?_
    change (B * (((2:ℝ≥0∞)⁻¹)^k)^s)^m = B^m * (((2:ℝ≥0∞)⁻¹)^(s*(m:ℝ)))^k
    rw [mul_pow]
    congr 1
    rw [← ENNReal.rpow_mul_natCast (((2:ℝ≥0∞)⁻¹)^k) s m,
      ← ENNReal.rpow_natCast_mul ((2:ℝ≥0∞)⁻¹) k (s*(m:ℝ)),
      ← ENNReal.rpow_mul_natCast ((2:ℝ≥0∞)⁻¹) (s*(m:ℝ)) k]
    congr 1
    ring
  have en := lintegral_inv_edist_lt_top (ν.prod ν) (ENNReal.pow_ne_top hB) hq hnear
  obtain ⟨a,_,ha⟩ := exists_positive_projection_of_energy (n := n) ν hKp hν en
  exact ⟨m,a,ha⟩

end EdgarMillerProjection

namespace EdgarMiller

/-- A compact subset carrying a positive-exponent Frostman measure forces an
analytic real subring to be the whole real line. -/
theorem eq_top_of_frostman {R : Subring ℝ} (hR : AnalyticSet (R : Set ℝ))
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {K : Set ℝ} (hK : IsCompact K) (hKR : K ⊆ (R : Set ℝ)) (hμ : μ K = 1)
    {s : ℝ} (hs : 0 < s) {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (hball : ∀ x : ℝ, ∀ k : ℕ, μ (closedEBall x (EdgarMillerEnergy.dyadic k)) ≤ B*(EdgarMillerEnergy.dyadic k)^s) : R = ⊤ := by
  obtain ⟨n,a,ha⟩ := EdgarMillerProjection.positive_projection_of_frostman μ hK hμ hs hB hball
  let S := EdgarMillerProjection.dot a '' Set.pi univ (fun _ => K)
  have hcont : Continuous (EdgarMillerProjection.dot a) :=
    EdgarMillerProjection.continuous_dot.comp (continuous_const.prodMk continuous_id)
  have hSc : IsCompact S := (isCompact_univ_pi (fun _ => hK)).image hcont
  apply eq_top_of_positive_projection hR
  refine ⟨n,a,S,hSc.isClosed.measurableSet,ha,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  exact ⟨fun i => ⟨u i,hKR (hu i (mem_univ _))⟩,rfl⟩

end EdgarMiller

/-
The analytic-set selection step of Choquet capacitability.
A bounded-coordinate recursion in Baire space gives a compact subset retaining
any strict lower bound for a capacity continuous on monotone sequences.
-/

noncomputable section

open Set MeasureTheory Filter Metric
open scoped ENNReal Topology

namespace EdgarMillerCapacity

private structure Active {X : Type*} (c : Set X → ℝ≥0∞) (f : (ℕ → ℕ) → X) (d : ℝ≥0∞) (n : ℕ) where
  domain : Set (ℕ → ℕ)
  above : d < c (f '' domain)
  bounded : ∀ i < n, BddAbove ((fun u : ℕ → ℕ => u i) '' domain)

private structure Refinement {X : Type*} {c : Set X → ℝ≥0∞} {f : (ℕ → ℕ) → X}
    {d : ℝ≥0∞} {n : ℕ} (A : Active c f d n) where
  active : Active c f d (n+1)
  subset : active.domain ⊆ A.domain

private theorem refine_active {X : Type*} {c : Set X → ℝ≥0∞}
    (hup : ∀ s : ℕ → Set X, Monotone s → c (⋃ i, s i) = ⨆ i, c (s i))
    {f : (ℕ → ℕ) → X} {d : ℝ≥0∞} {n : ℕ} (A : Active c f d n) :
    Nonempty (Refinement A) := by
  let D (m : ℕ) := A.domain ∩ {u : ℕ → ℕ | u n ≤ m}
  have hD : Monotone D := fun _ _ h _ hx => ⟨hx.1, hx.2.trans h⟩
  have his : Monotone (fun m => f '' D m) := fun _ _ h => image_mono (hD h)
  have he : f '' A.domain = ⋃ m, f '' D m := by
    apply Subset.antisymm
    · rintro _ ⟨u,hu,rfl⟩
      exact mem_iUnion.mpr ⟨u n, ⟨u,⟨hu,show u n ≤ u n from le_rfl⟩,rfl⟩⟩
    · refine iUnion_subset (fun m => image_mono ?_)
      exact inter_subset_left
  have hcap := A.above
  rw [he,hup _ his,lt_iSup_iff] at hcap
  obtain ⟨m,hm⟩ := hcap
  refine ⟨⟨⟨D m, hm,?_⟩,inter_subset_left⟩⟩
  intro i hi
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
  · exact (A.bounded i h).mono (image_mono inter_subset_left)
  · refine ⟨m, ?_⟩
    rintro z ⟨u,hu,rfl⟩
    exact hu.2

/-- If a capacity is continuous on increasing sets and decreasing compacts, any lower bound
strictly below its value on an analytic set is attained on a compact subset. -/
theorem exists_compact_of_analytic {X : Type*} [MetricSpace X] [CompactSpace X]
    (c : Set X → ℝ≥0∞) (hmono : Monotone c) (hempty : c ∅ = 0)
    (hup : ∀ s : ℕ → Set X, Monotone s → c (⋃ i, s i) = ⨆ i, c (s i))
    (hdown : ∀ s : ℕ → Set X, Antitone s → (∀ n, IsCompact (s n)) →
      c (⋂ i, s i) = ⨅ i, c (s i))
    {S : Set X} (hS : AnalyticSet S) {d : ℝ≥0∞} (hd : d < c S) :
    ∃ K ⊆ S, IsCompact K ∧ d ≤ c K := by
  classical
  rw [AnalyticSet] at hS
  rcases hS with rfl | ⟨f,hf,hfS⟩
  · rw [hempty] at hd
    exact (not_lt_zero hd).elim
  let initial : Active c f d 0 :=
    ⟨univ, by rwa [image_univ,hfS], fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  let stage : (n : ℕ) → Active c f d n :=
    Nat.rec initial (fun _ A => (Classical.choice (refine_active hup A)).active)
  have hnest : Antitone (fun n => (stage n).domain) :=
    antitone_nat_of_succ_le (fun n => (Classical.choice (refine_active hup (stage n))).subset)
  let E (n : ℕ) := closure (f '' (stage n).domain)
  have hE : Antitone E := fun _ _ h => closure_mono (image_mono (hnest h))
  have hcE (n : ℕ) : IsCompact (E n) := isClosed_closure.isCompact
  let K := ⋂ n, E n
  have hcK : IsCompact K := (isClosed_iInter (fun _ => isClosed_closure)).isCompact
  have hcapK : d ≤ c K := by
    change d ≤ c (⋂ n, E n)
    rw [hdown E hE hcE]
    exact le_iInf (fun n => (stage n).above.le.trans (hmono subset_closure))
  refine ⟨K,?_,hcK,hcapK⟩
  intro x hx
  have hxn (n : ℕ) : x ∈ closure (f '' (stage n).domain) := mem_iInter.mp hx n
  have hex (n : ℕ) : ∃ u ∈ (stage n).domain, dist (f u) x < (2:ℝ)⁻¹ ^ n := by
    have hp : 0 < (2:ℝ)⁻¹ ^ n := by positivity
    obtain ⟨z,⟨u,hu,rfl⟩,hz⟩ := Metric.mem_closure_iff.mp (hxn n) _ hp
    exact ⟨u,hu,by simpa only [dist_comm] using hz⟩
  choose u hu hudist using hex
  have column_finite (i : ℕ) : (range (fun n => u n i)).Finite := by
    obtain ⟨b,hb⟩ := (stage (i+1)).bounded i (Nat.lt_succ_self _)
    refine ((finite_Iic b).union ((finite_Iic i).image (fun n => u n i))).subset ?_
    rintro _ ⟨n,rfl⟩
    by_cases h : i+1 ≤ n
    · exact Or.inl (hb ⟨u n,hnest h (hu n),rfl⟩)
    · exact Or.inr ⟨n,mem_Iic.mpr (by omega),rfl⟩
  let C := Set.pi univ (fun i => range (fun n => u n i))
  have hc : IsCompact C := isCompact_univ_pi (fun i => (column_finite i).isCompact)
  have huc (n : ℕ) : u n ∈ C := by intro i _; exact mem_range_self _
  obtain ⟨a,_,φ,hφ,hcon⟩ := hc.isSeqCompact huc
  have hfx : Tendsto (fun n => f (u n)) atTop (𝓝 x) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have ht : Tendsto (fun n : ℕ => (2:ℝ)⁻¹ ^ n) atTop (𝓝 0) := by
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hudist n).le) ht
  have hfsub : Tendsto (fun n => f (u (φ n))) atTop (𝓝 x) :=
    hfx.comp hφ.tendsto_atTop
  have heq : f a = x := tendsto_nhds_unique (hf.continuousAt.tendsto.comp hcon) hfsub
  rw [← hfS,← heq]
  exact mem_range_self _

end EdgarMillerCapacity

/-
Dyadic cylinder content on binary sequence space.
-/

noncomputable section

open Set MeasureTheory Metric Filter
open scoped ENNReal NNReal Topology

namespace EdgarMillerDyadic

abbrev Binary := ℕ → Fin 2

abbrev Word := Σ n : ℕ, Fin n → Fin 2

def cylinder (p : Word) : Set Binary := {x | ∀ i : Fin p.1, x i.val = p.2 i}

def head (x : Binary) (n : ℕ) : Word := ⟨n, fun i => x i.val⟩

theorem mem_head (x : Binary) (n : ℕ) : x ∈ cylinder (head x n) := fun _ => rfl

theorem head_eq {x : Binary} {p : Word} (hx : x ∈ cylinder p) : head x p.1 = p := by
  cases p with
  | mk n p =>
    change (⟨n, fun i => x i.val⟩ : Word) = ⟨n,p⟩
    congr
    exact funext hx

theorem cylinder_nonempty (p : Word) : (cylinder p).Nonempty := by
  classical
  exact ⟨fun i => if h : i < p.1 then p.2 ⟨i,h⟩ else 0,
    fun i => by simp [i.isLt]⟩

theorem isClopen_cylinder (p : Word) : IsClopen (cylinder p) := by
  have he : cylinder p = ⋂ i : Fin p.1, (fun x : Binary => x i.val) ⁻¹' {p.2 i} := by
    ext x
    simp [cylinder]
  rw [he]
  exact ⟨isClosed_iInter (fun i => isClosed_singleton.preimage (continuous_apply _)),
    isOpen_iInter_of_finite (fun i => (isOpen_discrete _).preimage (continuous_apply _))⟩

theorem isCompact_cylinder (p : Word) : IsCompact (cylinder p) :=
  (isClopen_cylinder p).isClosed.isCompact

theorem cylinder_subset_of_overlap {p q : Word} {x : Binary}
    (h : p.1 ≤ q.1) (hp : x ∈ cylinder p) (hq : x ∈ cylinder q) :
    cylinder q ⊆ cylinder p := by
  intro y hy i
  let j : Fin q.1 := ⟨i.val,i.isLt.trans_le h⟩
  exact (hy j).trans ((hq j).symm.trans (hp i))

theorem eq_of_overlap_of_length_eq {p q : Word} {x : Binary}
    (hp : x ∈ cylinder p) (hq : x ∈ cylinder q) (h : p.1 = q.1) : p = q :=
  (head_eq hp).symm.trans (h ▸ head_eq hq)

def weight (s : ℝ) (p : Word) : ℝ≥0∞ := ((2 : ℝ≥0∞)⁻¹)^(s * (p.1:ℝ))

def Covered (A : Set Binary) (C : Set Word) : Prop := A ⊆ ⋃ p : C, cylinder p.val

def cost (s : ℝ) (C : Set Word) : ℝ≥0∞ := ∑' p : C, weight s p.val

def content (s : ℝ) (A : Set Binary) : ℝ≥0∞ := ⨅ C : Set Word, ⨅ _ : Covered A C, cost s C

theorem content_mono (s : ℝ) : Monotone (content s) := by
  intro A B hAB
  exact le_iInf (fun C => le_iInf (fun hC => iInf_le_of_le C (iInf_le_of_le (hAB.trans hC) le_rfl)))

theorem content_le_cost (s : ℝ) {A : Set Binary} {C : Set Word} (hC : Covered A C) :
    content s A ≤ cost s C := iInf_le_of_le C (iInf_le _ hC)

theorem exists_cover_of_content_lt (s : ℝ) {A : Set Binary} {r : ℝ≥0∞}
    (h : content s A < r) : ∃ C : Set Word, Covered A C ∧ cost s C < r := by
  obtain ⟨C,hC,hlt⟩ := (by simpa only [content,iInf_lt_iff] using h : ∃ C, ∃ (_ : Covered A C), cost s C < r)
  exact ⟨C,hC,hlt⟩

theorem content_empty (s : ℝ) : content s ∅ = 0 :=
  le_antisymm ((content_le_cost s (C := ∅) (empty_subset _)).trans_eq (by simp [cost])) zero_le

theorem content_le_one (s : ℝ) (A : Set Binary) : content s A ≤ 1 := by
  let p : Word := ⟨0, fun i => i.elim0⟩
  refine (content_le_cost s (C := {p}) (fun x _ => mem_iUnion.mpr ⟨⟨p,rfl⟩,?_⟩)).trans_eq ?_
  · intro i
    exact i.elim0
  · simp [cost,weight,p]

theorem ediam_image_cylinder (p : Word) :
    ediam (Real.ofDigits '' cylinder p) ≤ ((2:ℝ≥0∞)⁻¹)^p.1 := by
  apply ediam_le_iff.mpr
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  have h := Real.abs_ofDigits_sub_ofDigits_le (b := 2) (x := x) (y := y) (n := p.1)
    (fun i hi => (hx ⟨i,hi⟩).trans (hy ⟨i,hi⟩).symm)
  rw [edist_dist, Real.dist_eq]
  refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
  rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.inv_pow]
  norm_num

theorem content_preimage_pos {A : Set ℝ} (hA : A ⊆ Icc 0 1) {s : ℝ≥0}
    (hs : 0 < s) (hd : (s:ℝ≥0∞)<dimH A) :
    0 < content (s:ℝ) (Real.ofDigits (b := 2) ⁻¹' A) := by
  by_contra! hz
  have hz' := le_antisymm hz (zero_le (a := content (s:ℝ) (Real.ofDigits (b := 2) ⁻¹' A)))
  let r (k : ℕ) : ℝ≥0∞ := (2:ℝ≥0∞)⁻¹ ^ k
  have hr (k : ℕ) : 0 < (r k)^(s:ℝ)*r k := by
    have hbase : (0:ℝ≥0∞) < (2:ℝ≥0∞)⁻¹ := ENNReal.inv_pos.mpr (by norm_num)
    have hk : 0 < r k := pos_iff_ne_zero.mpr (pow_ne_zero _ hbase.ne')
    exact ENNReal.mul_pos (ENNReal.rpow_pos_of_nonneg hk s.2).ne' hk.ne'
  have hlt (k : ℕ) : content (s:ℝ) (Real.ofDigits (b := 2) ⁻¹' A) < (r k)^(s:ℝ)*r k :=
    hz'.symm ▸ hr k
  choose C hC HC using fun k => exists_cover_of_content_lt _ (hlt k)
  let U (k : ℕ) (p : C k) := Real.ofDigits (b := 2) '' cylinder p.val
  have hbound (k : ℕ) : r k ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have hrad (k : ℕ) (p : C k) : ediam (U k p) ≤ r k := by
    have hg := ENNReal.le_tsum (f := fun p : C k => weight (s:ℝ) p.val) p
    have hcost : weight (s:ℝ) p.val ≤ (r k)^(s:ℝ) :=
      hg.trans ((HC k).le.trans (mul_le_of_le_one_right zero_le (hbound k)))
    have hp : ((2:ℝ≥0∞)⁻¹)^p.val.1 ≤ r k := by
      apply (ENNReal.rpow_le_rpow_iff (by exact_mod_cast hs : (0:ℝ)<s)).mp
      rw [← ENNReal.rpow_natCast_mul]
      simpa only [weight,mul_comm (p.val.1:ℝ)] using hcost
    exact (ediam_image_cylinder _).trans hp
  have hcover (k : ℕ) : A ⊆ ⋃ p, U k p := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := Real.ofDigits_SurjOn (by decide : 1<2) (hA hx)
    obtain ⟨p,hp⟩ := mem_iUnion.mp (hC k hx)
    exact mem_iUnion.mpr ⟨p,⟨y,hp,rfl⟩⟩
  have hcost (k : ℕ) : (∑' p, ediam (U k p)^(s:ℝ)) ≤ r k := by
    refine (ENNReal.tsum_le_tsum (fun p => ?_)).trans ((HC k).le.trans ?_)
    · have h := ENNReal.rpow_le_rpow (ediam_image_cylinder p.val) s.coe_nonneg
      rw [← ENNReal.rpow_natCast_mul] at h
      simpa only [weight,mul_comm (p.val.1:ℝ)] using h
    · exact mul_le_of_le_one_left zero_le
        (by simpa using ENNReal.rpow_le_rpow (hbound k) s.coe_nonneg)
  have hlim : Tendsto r atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have hm := Measure.hausdorffMeasure_le_liminf_tsum (s:ℝ) A r hlim U
    (Eventually.of_forall hrad) (Eventually.of_forall hcover)
  have hzero : μH[s] A = 0 := le_antisymm
    (hm.trans ((liminf_le_liminf (Eventually.of_forall hcost)).trans_eq hlim.liminf_eq)) zero_le
  exact ENNReal.top_ne_zero ((hausdorffMeasure_of_lt_dimH hd).symm.trans hzero)

private def coveredUnion (C : Set Word) : Set Binary := ⋃ p : C, cylinder p.val

private def prune (C : Set Word) : Set Word :=
  {p | p ∈ C ∧ ¬ ∃ q ∈ C, q.1 < p.1 ∧ cylinder p ⊆ cylinder q}

private theorem coveredUnion_prune (C : Set Word) : coveredUnion (prune C) = coveredUnion C := by
  classical
  apply Subset.antisymm
  · rintro x hx
    obtain ⟨p,hp⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨⟨p.val,p.2.1⟩,hp⟩
  · intro x hx
    let S := {n : ℕ | ∃ p ∈ C, p.1=n ∧ x∈cylinder p}
    obtain ⟨p,hp⟩ := mem_iUnion.mp hx
    have hex : ∃ n, n∈S := ⟨p.val.1,p.val,p.2,rfl,hp⟩
    obtain ⟨q,hq,hqn,hxq⟩ := Nat.find_spec hex
    refine mem_iUnion.mpr ⟨⟨q,hq,?_⟩,hxq⟩
    rintro ⟨w,hw,hlt,hsub⟩
    exact Nat.find_min hex (hqn ▸ hlt) ⟨w,hw,rfl,hsub hxq⟩

private def interCuts (C D : Set Word) : Set Word :=
  {p | (p ∈ C ∧ ∃ q ∈ D, q.1 ≤ p.1 ∧ cylinder p ⊆ cylinder q) ∨
       (p ∈ D ∧ ∃ q ∈ C, q.1 ≤ p.1 ∧ cylinder p ⊆ cylinder q)}

private theorem coveredUnion_interCuts (C D : Set Word) :
    coveredUnion C ∩ coveredUnion D ⊆ coveredUnion (interCuts C D) := by
  rintro x ⟨hC,hD⟩
  obtain ⟨p,hp⟩ := mem_iUnion.mp hC
  obtain ⟨q,hq⟩ := mem_iUnion.mp hD
  rcases le_total p.val.1 q.val.1 with h | h
  · exact mem_iUnion.mpr ⟨⟨q.val,Or.inr ⟨q.2,p.val,p.2,h,cylinder_subset_of_overlap h hp hq⟩⟩,hq⟩
  · exact mem_iUnion.mpr ⟨⟨p.val,Or.inl ⟨p.2,q.val,q.2,h,cylinder_subset_of_overlap h hq hp⟩⟩,hp⟩

private theorem cost_pair (s : ℝ) (C D : Set Word) :
    cost s (prune (C∪D)) + cost s (interCuts C D) ≤ cost s C + cost s D := by
  classical
  have cost_eq (B : Set Word) : cost s B = ∑' p : Word, B.indicator (weight s) p :=
    tsum_subtype B (weight s)
  simp only [cost_eq, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum (fun p => ?_)
  have hC (h : p ∈ prune (C∪D)) : p∈C ∨ p∈D := h.1
  have hD (h : p ∈ interCuts C D) : p∈C ∨ p∈D := h.elim (fun z => Or.inl z.1) (fun z => Or.inr z.1)
  have hI (h₁ : p ∈ prune (C∪D)) (h₂ : p ∈ interCuts C D) : p ∈ C ∧ p∈D := by
    have he (q : Word) (hq : q ∈ C∪D) (hlen : q.1 ≤ p.1)
        (hsub : cylinder p ⊆ cylinder q) : p = q := by
      obtain ⟨x,hx⟩ := cylinder_nonempty p
      have heq : p.1 = q.1 := le_antisymm
        (le_of_not_gt (fun h => h₁.2 ⟨q,hq,h,hsub⟩)) hlen
      exact eq_of_overlap_of_length_eq hx (hsub hx) heq
    rcases h₂ with ⟨hp,q,hq,hl,hs⟩ | ⟨hp,q,hq,hl,hs⟩
    · exact ⟨hp,(he q (Or.inr hq) hl hs).symm ▸ hq⟩
    · exact ⟨(he q (Or.inl hq) hl hs).symm ▸ hq,hp⟩
  by_cases hc : p∈C <;> by_cases hd : p∈D <;> by_cases hp : p∈prune (C∪D) <;>
    by_cases hq : p∈interCuts C D <;> simp_all [Set.indicator]

/-- Dyadic content is strongly subadditive because intersecting cylinders are nested. -/
theorem content_union_inter_le (s : ℝ) (A B : Set Binary) :
    content s (A∪B) + content s (A∩B) ≤ content s A + content s B := by
  unfold content
  apply ENNReal.le_iInf₂_add_iInf₂
  intro C hC D hD
  have hCD : coveredUnion (C∪D) = coveredUnion C ∪ coveredUnion D := by
    ext x
    simp only [coveredUnion,mem_iUnion,Subtype.exists,exists_prop,mem_union]
    aesop
  have hU : Covered (A∪B) (prune (C∪D)) := by
    change A∪B ⊆ coveredUnion (prune (C∪D))
    rw [coveredUnion_prune,hCD]
    exact union_subset_union hC hD
  have hI : Covered (A∩B) (interCuts C D) :=
    (inter_subset_inter hC hD).trans (coveredUnion_interCuts C D)
  exact (add_le_add (content_le_cost s hU) (content_le_cost s hI)).trans (cost_pair s C D)

private theorem isOpen_coveredUnion (C : Set Word) : IsOpen (coveredUnion C) :=
  isOpen_iUnion (fun p => (isClopen_cylinder p.val).isOpen)

private theorem exists_open_cover_of_content_lt (s : ℝ) {A : Set Binary} {r : ℝ≥0∞}
    (h : content s A < r) :
    ∃ U : Set Binary, A ⊆ U ∧ IsOpen U ∧ content s U < r := by
  obtain ⟨C,hC,hlt⟩ := exists_cover_of_content_lt s h
  exact ⟨coveredUnion C,hC,isOpen_coveredUnion C,(content_le_cost s Subset.rfl).trans_lt hlt⟩

theorem content_iInter_compact (s : ℝ) (A : ℕ→Set Binary) (hA : Antitone A)
    (hK : ∀ n, IsCompact (A n)) : content s (⋂ n, A n) = ⨅ n, content s (A n) := by
  apply le_antisymm (le_iInf (fun n => content_mono s (iInter_subset _ n)))
  apply le_of_forall_gt_imp_ge_of_dense
  intro r hr
  obtain ⟨U,hU,hUo,hUr⟩ := exists_open_cover_of_content_lt s hr
  obtain ⟨n,hn⟩ : ∃ n, A n ⊆ U := by
    have hEmpty : ⋂ n, A n \ U = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr (fun x hx => ?_)
      have hx' : x ∈ ⋂ n, A n := mem_iInter.mpr (fun n => (mem_iInter.mp hx n).1)
      exact (mem_iInter.mp hx 0).2 (hU hx')
    by_contra! h
    have nh : ∀ n, (A n \ U).Nonempty := fun n => not_subset.mp (h n)
    have hd : Antitone (fun n => A n \ U) := fun _ _ hh _ hx => ⟨hA hh hx.1,hx.2⟩
    have hc : ∀ n, IsCompact (A n \ U) := fun n => (hK n).diff hUo
    exact (IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      _ (fun n => hd (Nat.le_succ n)) nh (hc 0) (fun n => (hc n).isClosed)).ne_empty hEmpty
  exact (iInf_le _ n).trans ((content_mono s hn).trans hUr.le)

private def fair : Measure Binary :=
  Measure.infinitePi (fun _ : ℕ => (PMF.uniformOfFintype (Fin 2)).toMeasure)

private theorem fair_cylinder (p : Word) : fair (cylinder p) = ((2:ℝ≥0∞)⁻¹)^p.1 := by
  classical
  let T (i : ℕ) : Set (Fin 2) := if h : i < p.1 then {p.2 ⟨i,h⟩} else univ
  have he : cylinder p = (↑(Finset.range p.1) : Set ℕ).pi T := by
    ext x
    constructor
    · intro hx i hi
      have hi' := Finset.mem_range.mp hi
      simpa [T,hi'] using hx ⟨i,hi'⟩
    · intro hx i
      have hi' := hx i.val (Finset.mem_range.mpr i.isLt)
      simpa [T,i.isLt] using hi'
  rw [he, fair, Measure.infinitePi_pi _ (fun i _ => MeasurableSet.of_discrete)]
  rw [Finset.prod_congr rfl (fun i hi => ?_), Finset.prod_const, Finset.card_range]
  have h := Finset.mem_range.mp hi
  simp [T,h,PMF.uniformOfFintype_apply]

private theorem weight_le_descendant_cost (s : ℝ) (hs : s ≤ 1) (p : Word) (D : Set Word)
    (hD : Covered (cylinder p) D) (hl : ∀ q ∈ D, p.1 ≤ q.1) :
    weight s p ≤ cost s D := by
  have hz : ((2:ℝ≥0∞)⁻¹) ≠ 0 := ENNReal.inv_ne_zero.mpr (by norm_num)
  have ht : ((2:ℝ≥0∞)⁻¹) ≠ ∞ := ENNReal.inv_ne_top.mpr (by norm_num)
  have hfz : fair (cylinder p) ≠ 0 := by rw [fair_cylinder]; exact pow_ne_zero _ hz
  have hft : fair (cylinder p) ≠ ∞ := by rw [fair_cylinder]; exact ENNReal.pow_ne_top ht
  apply (ENNReal.mul_le_mul_iff_left hfz hft).mp
  rw [mul_comm (weight s p),mul_comm (cost s D)]
  calc
        fair (cylinder p)*weight s p ≤ (∑' q : D, fair (cylinder q.val))*weight s p :=
          mul_le_mul' ((measure_mono hD).trans (measure_iUnion_le _)) le_rfl
        _ = ∑' q : D, fair (cylinder q.val)*weight s p := ENNReal.tsum_mul_right.symm
        _ ≤ ∑' q : D, fair (cylinder p)*weight s q.val := by
          apply ENNReal.tsum_le_tsum
          intro q
          rw [fair_cylinder, fair_cylinder, weight, weight, ← ENNReal.rpow_natCast,
            ← ENNReal.rpow_natCast, ← ENNReal.rpow_add _ _ hz ht, ← ENNReal.rpow_add _ _ hz ht]
          apply ENNReal.rpow_le_rpow_of_exponent_ge (by norm_num)
          have h : (p.1:ℝ) ≤ q.val.1 := by exact_mod_cast hl q.val q.2
          nlinarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr h)]
        _ = fair (cylinder p)*cost s D := ENNReal.tsum_mul_left

private def HasAncestor (C : Set Word) (p : Word) : Prop :=
  ∃ q ∈ C, q.1 ≤ p.1 ∧ cylinder p ⊆ cylinder q

private theorem cost_partition (s : ℝ) (C D : Set Word) (hD : D ⊆ C) :
    cost s (C \ D) + cost s D = cost s C := by
  classical
  simp only [cost,tsum_subtype, ← ENNReal.tsum_add]
  apply tsum_congr
  intro p
  by_cases h' : p ∈ D
  · have h := hD h'
    simp [Set.indicator,h,h']
  · by_cases h : p ∈ C <;> simp [Set.indicator,h,h']

private theorem compress_one (s : ℝ) (hs : s ≤ 1) {A : Set Binary} {C : Set Word}
    (hC : Covered A C) (p : Word) (hp : cylinder p ⊆ A) :
    ∃ D : Set Word, Covered A D ∧ cost s D ≤ cost s C ∧ HasAncestor D p ∧
        ∀ q, HasAncestor C q → HasAncestor D q := by
  classical
  by_cases h : HasAncestor C p
  · exact ⟨C,hC,le_rfl,h,fun _ => id⟩
  let E : Set Word := {q ∈ C | p.1 ≤ q.1 ∧ cylinder q ⊆ cylinder p}
  let D : Set Word := insert p (C \ E)
  have hE : E ⊆ C := fun _ h => h.1
  have hCE : Covered (cylinder p) E := by
    intro x hx
    obtain ⟨q,hq⟩ := mem_iUnion.mp (hC (hp hx))
    have hle : p.1 ≤ q.val.1 := by
        by_contra! hh
        exact h ⟨q.val,q.2,hh.le,cylinder_subset_of_overlap hh.le hq hx⟩
    exact mem_iUnion.mpr ⟨⟨q.val,q.2,hle,cylinder_subset_of_overlap hle hx hq⟩,hq⟩
  have hCost : weight s p ≤ cost s E := weight_le_descendant_cost s hs p E hCE (fun _ h => h.2.1)
  have hCostD : cost s D ≤ weight s p + cost s (C \ E) := by
    have he (B : Set Word) : cost s B = ∑' q : Word, B.indicator (weight s) q :=
        tsum_subtype B (weight s)
    have he' : (∑' q : Word, ({p} : Set Word).indicator (weight s) q) = weight s p :=
      (he {p}).symm.trans (by simp [cost])
    rw [he, he (C \ E), ← he', ← ENNReal.tsum_add]
    apply ENNReal.tsum_le_tsum
    intro q
    by_cases heq : q = p <;> simp [D,Set.indicator,heq]
  have hpD : p∈D := mem_insert p _
  refine ⟨D,?_,hCostD.trans ?_,⟨p,hpD,le_rfl,Subset.rfl⟩,?_⟩
  · intro x hx
    obtain ⟨q,hq⟩ := mem_iUnion.mp (hC hx)
    by_cases he : q.val ∈ E
    · exact mem_iUnion.mpr ⟨⟨p,hpD⟩,he.2.2 hq⟩
    · exact mem_iUnion.mpr ⟨⟨q.val,mem_insert_of_mem _ ⟨q.2,he⟩⟩,hq⟩
  · rw [add_comm, ← cost_partition s C E hE]
    exact add_le_add_right hCost _
  · rintro q ⟨w,hw,hlen,hsub⟩
    by_cases he : w∈E
    · exact ⟨p,hpD,he.2.1.trans hlen,hsub.trans he.2.2⟩
    · exact ⟨w,mem_insert_of_mem _ ⟨hw,he⟩,hlen,hsub⟩

private theorem compress_finite (s : ℝ) (hs : s ≤ 1) {A : Set Binary} {C : Set Word}
    (hC : Covered A C) (F : Finset Word) (hF : ∀ p∈F, cylinder p ⊆ A) :
    ∃ D : Set Word, Covered A D ∧ cost s D ≤ cost s C ∧ ∀ p∈F, HasAncestor D p := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨C,hC,le_rfl,by simp⟩
  | @insert p F hp ih =>
    obtain ⟨D,hD,hDC,hDF⟩ := ih (fun q hq => hF q (Finset.mem_insert_of_mem hq))
    obtain ⟨E,hE,hED,hEp,hED'⟩ := compress_one s hs hD p (hF p (Finset.mem_insert_self _ _))
    refine ⟨E,hE,hED.trans hDC,?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact hEp
    · exact hED' q (hDF q hq)

private def selectWords (f : Word → Fin 2) : Set Word := {p | f p = 1}

private theorem isClosed_lowCost (s : ℝ) (b : ℝ≥0∞) :
    IsClosed {f : Word → Fin 2 | cost s (selectWords f) ≤ b} := by
  classical
  let val (f : Word → Fin 2) (p : Word) : ℝ≥0∞ := if f p = 1 then weight s p else 0
  have hval (p : Word) : Continuous (fun f => val f p) := by
    show Continuous ((fun z : Fin 2 => if z = 1 then weight s p else 0) ∘ (fun f : Word → Fin 2 => f p))
    exact continuous_of_discreteTopology.comp (continuous_apply p)
  have he : {f : Word → Fin 2 | cost s (selectWords f) ≤ b} =
      ⋂ F : Finset Word, {f | ∑ p ∈ F, val f p ≤ b} := by
    ext f
    have he' (p : Word) : (selectWords f).indicator (weight s) p = val f p := by
      by_cases h : f p = 1 <;> simp [Set.indicator,selectWords,val,h]
    simp only [mem_ofPred_eq,mem_iInter,cost,tsum_subtype,ENNReal.tsum_eq_iSup_sum,iSup_le_iff,he']
  rw [he]
  exact isClosed_iInter (fun F => isClosed_le (continuous_finsetSum _ (fun p _ => hval p)) continuous_const)

private theorem isClosed_hasAncestor (p : Word) :
    IsClosed {f : Word → Fin 2 | HasAncestor (selectWords f) p} := by
  classical
  obtain ⟨x,hx⟩ := cylinder_nonempty p
  let F := (Finset.range (p.1+1)).image (head x)
  have he : {f : Word → Fin 2 | HasAncestor (selectWords f) p} =
      ⋃ q ∈ F, {f : Word → Fin 2 | f q = 1} := by
    ext f
    change HasAncestor (selectWords f) p ↔ f ∈ ⋃ q ∈ F, {f : Word → Fin 2 | f q = 1}
    simp only [mem_iUnion,mem_ofPred_eq]
    constructor
    · rintro ⟨q,hf,hl,hsub⟩
      exact ⟨q,Finset.mem_image.mpr ⟨q.1,Finset.mem_range.mpr (by omega),head_eq (hsub hx)⟩,hf⟩
    · rintro ⟨q,hq,hf⟩
      obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hq
      have hn' : n ≤ p.1 := by have := Finset.mem_range.mp hn; omega
      exact ⟨head x n,hf,hn',cylinder_subset_of_overlap hn' (mem_head x n) hx⟩
  rw [he]
  exact isClosed_biUnion_finset (fun q _ => isClosed_eq (continuous_apply q) continuous_const)

private def CylinderOpen (U : Set Binary) : Prop :=
  ∀ x ∈ U, ∃ p : Word, x ∈ cylinder p ∧ cylinder p ⊆ U

private theorem cylinderOpen_coveredUnion (C : Set Word) : CylinderOpen (coveredUnion C) := by
  intro x hx
  obtain ⟨p,hp⟩ := mem_iUnion.mp hx
  exact ⟨p.val,hp,subset_iUnion (fun q : C => cylinder q.val) p⟩

private theorem cylinderOpen_union {U V : Set Binary} (hU : CylinderOpen U) (hV : CylinderOpen V) :
    CylinderOpen (U∪V) := by
  rintro x (h | h)
  · obtain ⟨p,hxp,hp⟩ := hU x h
    exact ⟨p,hxp,hp.trans subset_union_left⟩
  · obtain ⟨p,hxp,hp⟩ := hV x h
    exact ⟨p,hxp,hp.trans subset_union_right⟩

private theorem exists_cylinderOpen_cover_of_content_lt (s : ℝ) {A : Set Binary} {r : ℝ≥0∞}
    (h : content s A < r) :
    ∃ U : Set Binary, A ⊆ U ∧ CylinderOpen U ∧ content s U < r := by
  obtain ⟨C,hC,hlt⟩ := exists_cover_of_content_lt s h
  exact ⟨coveredUnion C,hC,cylinderOpen_coveredUnion C,(content_le_cost s Subset.rfl).trans_lt hlt⟩

private theorem content_iUnion_cylinderOpen (s : ℝ) (hs : s ≤ 1) (U : ℕ → Set Binary)
    (hU : Monotone U) (ho : ∀ n, CylinderOpen (U n)) :
    content s (⋃ n, U n) = ⨆ n, content s (U n) := by
  classical
  apply le_antisymm ?_ (iSup_le (fun n => content_mono s (subset_iUnion _ n)))
  apply le_of_not_gt
  intro hgt
  obtain ⟨b,hb,hb'⟩ := exists_between hgt
  let I := {p : Word // ∃ n, cylinder p ⊆ U n}
  let T (p : I) : Set (Word → Fin 2) := {f | HasAncestor (selectWords f) p.val}
  let S : Set (Word → Fin 2) := {f | cost s (selectWords f) ≤ b}
  have hS : IsCompact S := (isClosed_lowCost s b).isCompact
  have hF (F : Finset I) : (S ∩ ⋂ p ∈ F, T p).Nonempty := by
    have hAll (p : I) : ∃ n, cylinder p.val ⊆ U n := p.2
    choose n hn using hAll
    let N := F.sup n
    obtain ⟨C,hC,hcb⟩ := exists_cover_of_content_lt s ((le_iSup (fun j => content s (U j)) N).trans_lt hb)
    obtain ⟨D,_,hDC,hD⟩ := compress_finite s hs hC (F.image Subtype.val) (by
      intro p hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      exact (hn q).trans (hU (Finset.le_sup hq)))
    let f : Word → Fin 2 := fun p => if p∈D then 1 else 0
    have hf : selectWords f = D := by ext p; by_cases hp : p∈D <;> simp [selectWords,f,hp]
    refine ⟨f,?_⟩
    simp only [mem_inter_iff,mem_iInter,S,T,mem_ofPred_eq,hf]
    exact ⟨(hDC.trans hcb.le),fun p hp => hD p.val (Finset.mem_image_of_mem _ hp)⟩
  obtain ⟨f,hf,hAll⟩ := hS.inter_iInter_nonempty T (fun p => isClosed_hasAncestor p.val) hF
  apply (not_le_of_gt hb')
  refine (content_le_cost s (C := selectWords f) ?_).trans hf
  intro x hx
  obtain ⟨n,hxn⟩ := mem_iUnion.mp hx
  obtain ⟨p,hp,hpU⟩ := ho n x hxn
  obtain ⟨q,hq,_,hsub⟩ := mem_iInter.mp hAll ⟨p,n,hpU⟩
  exact mem_iUnion.mpr ⟨⟨q,hq⟩,hsub hp⟩

private theorem content_ne_top (s : ℝ) (A : Set Binary) : content s A ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (content_le_one s A)

set_option maxHeartbeats 2000000 in
theorem content_iUnion (s : ℝ) (hs : s ≤ 1) (A : ℕ → Set Binary) (hA : Monotone A) :
    content s (⋃ n, A n) = ⨆ n, content s (A n) := by
  classical
  apply le_antisymm ?_ (iSup_le (fun n => content_mono s (subset_iUnion _ n)))
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  let δ (n : ℕ) : ℝ≥0 := ε * (2:ℝ≥0)⁻¹^(n+1)
  have hdpos (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hbase : δ 0 + δ 0 = ε := by
    dsimp [δ]
    rw [pow_one, ← mul_add]
    norm_num
  have hδ (n : ℕ) : δ (n+1) + δ (n+1) = δ n := by
    change ε * (2:ℝ≥0)⁻¹^(n+1+1) + ε * (2:ℝ≥0)⁻¹^(n+1+1) = ε * (2:ℝ≥0)⁻¹^(n+1)
    rw [pow_succ, ← mul_assoc, ← mul_add]
    norm_num
  have hδ' (n : ℕ) : (δ (n+1):ℝ≥0∞) + (δ (n+1):ℝ≥0∞) = δ n := by exact_mod_cast hδ n
  have hδne (n : ℕ) : (δ n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (hdpos n).ne'
  choose O hsub ho hl using fun n => exists_cylinderOpen_cover_of_content_lt s
    (ENNReal.lt_add_right (content_ne_top s (A n)) (hδne n))
  let U : ℕ → Set Binary := Nat.rec (O 0) (fun n S => S ∪ O (n+1))
  have hU (n : ℕ) : A n ⊆ U n := by
    cases n with
    | zero => exact hsub 0
    | succ n => exact (hsub (n+1)).trans subset_union_right
  have hUo (n : ℕ) : CylinderOpen (U n) := by
    induction n with
    | zero => exact ho 0
    | succ n ih => exact cylinderOpen_union ih (ho (n+1))
  have hUm : Monotone U := monotone_nat_of_le_succ (fun _ => subset_union_left)
  have hu (n : ℕ) : content s (U n) + δ n ≤ content s (A n) + ε := by
    induction n with
    | zero =>
      have b : (δ 0:ℝ≥0∞) + (δ 0:ℝ≥0∞) = ε := by exact_mod_cast hbase
      calc
        content s (U 0) + δ 0 ≤ content s (A 0) + δ 0 + δ 0 :=
          add_le_add_left (hl 0).le _
        _ = content s (A 0) + ε := by rw [add_assoc,b]
    | succ n ih =>
      have hAn : A n ⊆ U n ∩ O (n+1) :=
        subset_inter (hU n) ((hA (Nat.le_succ n)).trans (hsub (n+1)))
      have hUn : content s (U (n+1)) + content s (A n) ≤ content s (U n) + content s (O (n+1)) :=
        (add_le_add_right (content_mono s hAn) _).trans (content_union_inter_le s _ _)
      apply (ENNReal.add_le_add_iff_right (content_ne_top s (A n))).mp
      calc
         content s (U (n+1)) + δ (n+1) + content s (A n) =
             content s (U (n+1)) + content s (A n) + δ (n+1) := by ac_rfl
         _ ≤ content s (U n) + content s (O (n+1)) + δ (n+1) := add_le_add_left hUn _
         _ ≤ content s (U n) + (content s (A (n+1)) + δ (n+1)) + δ (n+1) :=
           add_le_add_left (add_le_add_right (hl (n+1)).le _) _
         _ = content s (U n) + δ n + content s (A (n+1)) := by rw [← hδ' n]; ac_rfl
         _ ≤ content s (A n) + ε + content s (A (n+1)) := add_le_add_left ih _
         _ = content s (A (n+1)) + ε + content s (A n) := by ac_rfl
  calc
    content s (⋃ n, A n) ≤ content s (⋃ n, U n) :=
      content_mono s (iUnion_mono hU)
    _ = ⨆ n, content s (U n) := content_iUnion_cylinderOpen s hs U hUm hUo
    _ ≤ (⨆ n, content s (A n)) + ε := by
      apply iSup_le
      intro n
      exact (le_add_of_nonneg_right zero_le).trans ((hu n).trans
        (add_le_add_left (le_iSup (fun n => content s (A n)) n) _))

private abbrev Layer (n : ℕ) := Fin n → Fin 2

private def cell (n : ℕ) (u : Layer n) : Set Binary := cylinder ⟨n,u⟩

private theorem cell_zero (u : Layer 0) : cell 0 u = univ := by
  ext x
  simp only [cell,cylinder,mem_ofPred_eq,mem_univ,iff_true]
  intro i
  exact i.elim0

private theorem cell_snoc_subset {n : ℕ} (u : Layer n) (b : Fin 2) :
    cell (n+1) (Fin.snoc u b) ⊆ cell n u := by
  intro x hx i
  simpa only [Fin.val_castSucc,Fin.snoc_castSucc] using hx i.castSucc

private theorem cell_split {n : ℕ} (u : Layer n) :
    cell n u = cell (n+1) (Fin.snoc u 0) ∪ cell (n+1) (Fin.snoc u 1) := by
  apply Subset.antisymm ?_ (union_subset (cell_snoc_subset u 0) (cell_snoc_subset u 1))
  intro x hx
  have hb : x n = 0 ∨ x n = 1 := by rcases x n with ⟨d,hd⟩; interval_cases d <;> simp
  have aux (b : Fin 2) (h : x n = b) : x∈cell (n+1) (Fin.snoc u b) := by
    change ∀ i : Fin (n+1), _
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.val_last,Fin.snoc_last] using h
    · simpa only [Fin.val_castSucc,Fin.snoc_castSucc] using hx j
  exact hb.elim (fun h => Or.inl (aux 0 h)) (fun h => Or.inr (aux 1 h))

private def cellContent (s : ℝ) (K : Set Binary) (n : ℕ) (u : Layer n) : ℝ≥0∞ :=
  content s (K ∩ cell n u)

private theorem cellContent_split (s : ℝ) (K : Set Binary) {n : ℕ} (u : Layer n) :
    cellContent s K n u ≤
      cellContent s K (n+1) (Fin.snoc u 0) + cellContent s K (n+1) (Fin.snoc u 1) := by
  unfold cellContent
  rw [cell_split u, inter_union_distrib_left]
  exact (le_add_of_nonneg_right zero_le).trans (content_union_inter_le s _ _)

private def flow (s : ℝ) (K : Set Binary) : (n : ℕ) → Layer n → ℝ≥0∞
  | 0, _ => content s K
  | n+1, u =>
    let p := Fin.init u
    let left := min (flow s K n p) (cellContent s K (n+1) (Fin.snoc p 0))
    if u (Fin.last n) = 0 then left else flow s K n p - left

private theorem flow_snoc_zero (s : ℝ) (K : Set Binary) {n : ℕ} (u : Layer n) :
    flow s K (n+1) (Fin.snoc u 0) = min (flow s K n u) (cellContent s K (n+1) (Fin.snoc u 0)) := by
  simp only [flow,Fin.init_snoc,Fin.snoc_last,ite_true]

private theorem flow_snoc_one (s : ℝ) (K : Set Binary) {n : ℕ} (u : Layer n) :
    flow s K (n+1) (Fin.snoc u 1) = flow s K n u - min (flow s K n u) (cellContent s K (n+1) (Fin.snoc u 0)) := by
  rw [flow,Fin.init_snoc,Fin.snoc_last,if_neg (by decide : (1 : Fin 2) ≠ 0)]

private theorem flow_split (s : ℝ) (K : Set Binary) {n : ℕ} (u : Layer n) :
    flow s K (n+1) (Fin.snoc u 0) + flow s K (n+1) (Fin.snoc u 1) = flow s K n u := by
  rw [flow_snoc_zero,flow_snoc_one]
  exact add_tsub_cancel_of_le (min_le_left _ _)

private theorem flow_le_cellContent (s : ℝ) (K : Set Binary) (n : ℕ) (u : Layer n) :
    flow s K n u ≤ cellContent s K n u := by
  induction n with
  | zero => simp [flow,cellContent,cell_zero]
  | succ n ih =>
    let p := Fin.init u
    have he : u = Fin.snoc p (u (Fin.last n)) := (Fin.snoc_init_self u).symm
    have hb : u (Fin.last n) = 0 ∨ u (Fin.last n) = 1 := by
      rcases u (Fin.last n) with ⟨d,hd⟩
      interval_cases d <;> simp
    rcases hb with h | h
    · rw [show u = Fin.snoc p 0 from he.trans (by rw [h]), flow_snoc_zero]
      exact min_le_right _ _
    · rw [show u = Fin.snoc p 1 from he.trans (by rw [h]), flow_snoc_one]
      rcases le_total (flow s K n p) (cellContent s K (n+1) (Fin.snoc p 0)) with H | H
      · rw [min_eq_left H,tsub_self]
        exact zero_le
      · rw [min_eq_right H]
        exact tsub_le_iff_right.mpr ((ih p).trans ((cellContent_split s K p).trans_eq (add_comm _ _)))

private theorem cellContent_le_weight (s : ℝ) (K : Set Binary) (n : ℕ) (u : Layer n) :
    cellContent s K n u ≤ weight s ⟨n,u⟩ := by
  have h : Covered (K ∩ cell n u) {⟨n,u⟩} := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨⟨n,u⟩,rfl⟩,hx.2⟩
  exact (content_le_cost s h).trans_eq (by simp [cost])

private theorem sum_snoc {n : ℕ} (f : Layer (n+1) → ℝ≥0∞) :
    ∑ u, f u = ∑ p, (f (Fin.snoc p 0) + f (Fin.snoc p 1)) := by
  let e : (Layer n × Fin 2) ≃ Layer (n+1) :=
    (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ => Fin 2))
  calc
    ∑ u, f u = ∑ p : Layer n × Fin 2, f (Fin.snoc p.1 p.2) :=
      (Fintype.sum_equiv e (fun p => f (Fin.snoc p.1 p.2)) f (fun _ => rfl)).symm
    _ = _ := by simp only [Fintype.sum_prod_type,Fin.sum_univ_two]

private theorem sum_flow (s : ℝ) (K : Set Binary) (n : ℕ) :
    ∑ u, flow s K n u = content s K := by
  induction n with
  | zero =>
    let : Unique (Layer 0) := ⟨⟨fun i => i.elim0⟩, fun _ => funext fun i => i.elim0⟩
    simp [flow]
  | succ n ih => simpa only [sum_snoc,flow_split] using ih

private theorem child_subset_iff {n : ℕ} {p : Word} (hn : p.1 ≤ n) (u : Layer n) (b : Fin 2) :
    cell (n+1) (Fin.snoc u b) ⊆ cylinder p ↔ cell n u ⊆ cylinder p := by
  refine ⟨fun h => ?_, fun h => (cell_snoc_subset u b).trans h⟩
  obtain ⟨x,hx⟩ := cylinder_nonempty ⟨n+1,Fin.snoc u b⟩
  exact cylinder_subset_of_overlap hn (h hx) (cell_snoc_subset u b hx)

open Classical in
private theorem sum_flow_prefix (s : ℝ) (K : Set Binary) (p : Word) (n : ℕ) (hn : p.1 ≤ n) :
    (∑ u : Layer n, if cell n u ⊆ cylinder p then flow s K n u else 0) = flow s K p.1 p.2 := by
  classical
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d with
  | zero =>
    simp only [Nat.add_zero]
    have he (u : Layer p.1) : cell p.1 u ⊆ cylinder p ↔ u = p.2 := by
      constructor
      · intro h
        obtain ⟨x,hx⟩ := cylinder_nonempty ⟨p.1,u⟩
        have he := eq_of_overlap_of_length_eq hx (h hx) rfl
        cases p
        cases he
        rfl
      · rintro rfl
        exact Subset.rfl
    simp [he]
  | succ d ih =>
    rw [Nat.add_succ, sum_snoc]
    have hw : p.1 ≤ p.1+d := Nat.le_add_right _ _
    simp only [child_subset_iff hw]
    calc
      _ = ∑ u : Layer (p.1+d), if cell (p.1+d) u ⊆ cylinder p then flow s K (p.1+d) u else 0 := by
        apply Finset.sum_congr rfl
        intro u _
        split <;> simp_all [flow_split]
      _ = _ := ih hw

private theorem nonempty_of_content_pos (s : ℝ) (K : Set Binary) (hK : 0 < content s K) :
    K.Nonempty := by
  by_contra! h
  rw [h, content_empty] at hK
  exact (lt_irrefl _ hK)

private theorem exists_depth_prob (s : ℝ) (K : Set Binary) (hK : 0 < content s K) (n : ℕ) :
    ∃ μ : ProbabilityMeasure K, ∀ p : Word, p.1 ≤ n →
      (μ : Measure K) (Subtype.val ⁻¹' cylinder p) ≤ weight s p / content s K := by
  classical
  obtain ⟨x0,hx0⟩ := nonempty_of_content_pos s K hK
  let x (u : Layer n) : K :=
    if h : (K ∩ cell n u).Nonempty then ⟨h.choose,h.choose_spec.1⟩ else ⟨x0,hx0⟩
  have hx (u : Layer n) (hu : (K ∩ cell n u).Nonempty) : (x u).val ∈ cell n u := by
    simpa only [x,dif_pos hu] using hu.choose_spec.2
  have hz (u : Layer n) (hu : ¬ (K ∩ cell n u).Nonempty) : flow s K n u = 0 := by
    refine le_antisymm ((flow_le_cellContent s K n u).trans_eq ?_) zero_le
    simp only [cellContent,Set.not_nonempty_iff_eq_empty.mp hu,content_empty]
  let w (u : Layer n) := flow s K n u / content s K
  have hw : ∑ u, w u = 1 := by
    simp only [w,div_eq_mul_inv]
    rw [← Finset.sum_mul,sum_flow,← div_eq_mul_inv,ENNReal.div_self hK.ne' (content_ne_top s K)]
  let P := (PMF.ofFintype w hw).toMeasure
  have hxm : Measurable x := measurable_of_countable x
  let μ : ProbabilityMeasure K :=
    ⟨P.map x, Measure.isProbabilityMeasure_map hxm.aemeasurable⟩
  refine ⟨μ,fun p hp => ?_⟩
  change (P.map x) (Subtype.val ⁻¹' cylinder p) ≤ _
  rw [Measure.map_apply hxm ((isClopen_cylinder p).isClosed.measurableSet.preimage measurable_subtype_coe)]
  change (PMF.ofFintype w hw).toMeasure _ ≤ _
  rw [PMF.toMeasure_apply_eq_tsum,tsum_fintype]
  calc
    _ ≤ ∑ u : Layer n, if cell n u ⊆ cylinder p then w u else 0 := by
      apply Finset.sum_le_sum
      intro u _
      rw [Set.indicator_apply,PMF.ofFintype_apply]
      by_cases he : (x u).val ∈ cylinder p
      · by_cases hnon : (K ∩ cell n u).Nonempty
        · have h : cell n u ⊆ cylinder p := cylinder_subset_of_overlap hp he (hx u hnon)
          simp [he,h]
        · simp [he,w,hz u hnon]
      · simp [he]
    _ = flow s K p.1 p.2 / content s K := by
      rw [show (∑ u : Layer n, if cell n u ⊆ cylinder p then w u else 0) =
          (∑ u : Layer n, if cell n u ⊆ cylinder p then flow s K n u else 0) *
            (content s K)⁻¹ from ?_,sum_flow_prefix s K p n hp, div_eq_mul_inv]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u _
      split <;> simp [w,div_eq_mul_inv, *]
    _ ≤ weight s p / content s K := ENNReal.div_le_div_right
      ((flow_le_cellContent s K p.1 p.2).trans (cellContent_le_weight s K p.1 p.2)) _

/-- Construct a probability measure with cylinder mass bounded by normalized cylinder content. -/
theorem exists_cylinder_probability (s : ℝ) {K : Set Binary} (hK : IsCompact K)
    (hpos : 0 < content s K) : ∃ μ : Measure Binary, IsProbabilityMeasure μ ∧ μ K = 1 ∧
      ∀ p : Word, μ (cylinder p) ≤ weight s p / content s K := by
  classical
  let : MetricSpace Binary := PiNat.metricSpace
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let T (p : Word) : Set (ProbabilityMeasure K) :=
    {μ | (μ : Measure K) (Subtype.val ⁻¹' cylinder p) ≤ weight s p / content s K}
  have hclosed (p : Word) : IsClosed (T p) := by
    have hcont : Continuous fun μ : ProbabilityMeasure K => μ (Subtype.val ⁻¹' cylinder p) := by
      rw [continuous_iff_continuousAt]
      intro μ
      exact ProbabilityMeasure.tendsto_measure_of_isClopen_of_tendsto tendsto_id
        ((isClopen_cylinder p).preimage continuous_subtype_val)
    have hcont' := ENNReal.continuous_coe.comp hcont
    exact isClosed_le (by simpa only [Function.comp_def,
      ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using hcont') continuous_const
  have hfin (F : Finset Word) : ((univ : Set (ProbabilityMeasure K)) ∩ ⋂ p∈F, T p).Nonempty := by
    obtain ⟨μ,hμ⟩ := exists_depth_prob s K hpos (F.sup Sigma.fst)
    exact ⟨μ,mem_univ _,mem_iInter.mpr (fun p => mem_iInter.mpr (fun hp => hμ p (Finset.le_sup hp)))⟩
  obtain ⟨μ,_,hμ⟩ := isCompact_univ.inter_iInter_nonempty T hclosed hfin
  let ν := (μ : Measure K).map Subtype.val
  refine ⟨ν,Measure.isProbabilityMeasure_map measurable_subtype_coe.aemeasurable,?_,?_⟩
  · rw [Measure.map_apply measurable_subtype_coe hK.isClosed.measurableSet]
    have he : Subtype.val ⁻¹' K = (univ : Set K) := Set.eq_univ_iff_forall.mpr (fun y => y.2)
    rw [he,measure_univ]
  · intro p
    rw [Measure.map_apply measurable_subtype_coe (isClopen_cylinder p).isClosed.measurableSet]
    exact mem_iInter.mp hμ p

end EdgarMillerDyadic

namespace EdgarMiller

private theorem unit_slice_dimH (R : Subring ℝ) :
    dimH ((R : Set ℝ) ∩ Icc 0 1) = dimH (R : Set ℝ) := by
  let A : Set ℝ := (R : Set ℝ) ∩ Icc 0 1
  let shift (k : ℤ) (x : ℝ) := x + k
  have hcover : (R : Set ℝ) = ⋃ k : ℤ, shift k '' A := by
    ext x
    constructor
    · intro hx
      refine mem_iUnion.mpr ⟨⌊x⌋,x-(⌊x⌋:ℤ),⟨R.sub_mem hx (intCast_mem R _),?_,?_⟩,?_⟩
      · linarith [Int.floor_le x]
      · linarith [Int.lt_floor_add_one x]
      · exact Int.fract_add_floor x
    · intro hx
      obtain ⟨k,y,hy,rfl⟩ := mem_iUnion.mp hx
      exact R.add_mem hy.1 (intCast_mem R k)
  have hshift (k : ℤ) : Isometry (shift k) := by
    apply isometry_iff_dist_eq.mpr
    intro x y
    simp [Real.dist_eq,shift]
  change dimH A = _
  rw [hcover,dimH_iUnion]
  simp only [fun k => (hshift k).dimH_image A,iSup_const]

theorem exists_binary_prob_of_dimH_pos {R : Subring ℝ} (hR : AnalyticSet (R : Set ℝ))
    (hdim : 0 < dimH (R : Set ℝ)) :
    ∃ (s : ℝ) (B : ℝ≥0∞) (K : Set EdgarMillerDyadic.Binary) (μ : Measure EdgarMillerDyadic.Binary),
      0 < s ∧ B ≠ ⊤ ∧ IsCompact K ∧
      K ⊆ Real.ofDigits ⁻¹' (R : Set ℝ) ∧ IsProbabilityMeasure μ ∧ μ K = 1 ∧
      ∀ p : EdgarMillerDyadic.Word, μ (EdgarMillerDyadic.cylinder p) ≤ B*EdgarMillerDyadic.weight s p := by
  let : MetricSpace EdgarMillerDyadic.Binary := PiNat.metricSpace
  let A : Set ℝ := (R : Set ℝ) ∩ Icc 0 1
  let S : Set EdgarMillerDyadic.Binary := Real.ofDigits (b:=2) ⁻¹' A
  have ha : AnalyticSet A := analytic_inter hR isClosed_Icc.analyticSet
  have hdimA : 0 < dimH A := by simpa only [A,unit_slice_dimH] using hdim
  have hsmin : (0 : ℝ≥0∞) < min (dimH A) 1 := lt_min hdimA zero_lt_one
  obtain ⟨s,hs,hsl⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hsmin
  have hs' : 0 < s := by exact_mod_cast hs
  have hsl' : (s:ℝ) ≤ 1 := by exact_mod_cast ((lt_min_iff.mp hsl).2.le)
  have hpos : 0 < EdgarMillerDyadic.content (s:ℝ) S :=
    EdgarMillerDyadic.content_preimage_pos inter_subset_right hs' (lt_min_iff.mp hsl).1
  have hS : AnalyticSet S := ha.preimage Real.continuous_ofDigits
  obtain ⟨d,hd,hds⟩ := exists_between hpos
  obtain ⟨K,hKS,hK,hdK⟩ := EdgarMillerCapacity.exists_compact_of_analytic
    (EdgarMillerDyadic.content (s:ℝ)) (EdgarMillerDyadic.content_mono _)
    (EdgarMillerDyadic.content_empty _) (fun F hF => EdgarMillerDyadic.content_iUnion _ hsl' F hF)
    (EdgarMillerDyadic.content_iInter_compact _) hS hds
  obtain ⟨μ,hμP,hμK,hμB⟩ := EdgarMillerDyadic.exists_cylinder_probability (s:ℝ) hK (hd.trans_le hdK)
  have hB := ENNReal.inv_ne_top.mpr (hd.trans_le hdK).ne'
  exact ⟨s,(EdgarMillerDyadic.content (s:ℝ) K)⁻¹,K,μ,by exact_mod_cast hs',
    hB,hK,hKS.trans (preimage_mono inter_subset_left),hμP,hμK,
    fun p => by simpa only [div_eq_mul_inv,mul_comm] using hμB p⟩

end EdgarMiller

namespace EdgarMillerDyadic

private def label : (n : ℕ) → Layer n → ℕ
  | 0, _ => 0
  | n+1, u => 2*label n (Fin.init u) + (u (Fin.last n)).val

private theorem label_injective (n : ℕ) : Function.Injective (label n) := by
  induction n with
  | zero =>
    intro u v _
    exact funext fun i => i.elim0
  | succ n ih =>
    intro u v h
    have hu := (u (Fin.last n)).isLt
    have hv := (v (Fin.last n)).isLt
    have h' : 2*label n (Fin.init u)+(u (Fin.last n)).val =
        2*label n (Fin.init v)+(v (Fin.last n)).val := h
    have he : Fin.init u = Fin.init v := ih (by omega)
    have hb : u (Fin.last n) = v (Fin.last n) := Fin.ext (by omega)
    calc
      u = Fin.snoc (Fin.init u) (u (Fin.last n)) := (Fin.snoc_init_self _).symm
      _ = Fin.snoc (Fin.init v) (v (Fin.last n)) := by rw [he,hb]
      _ = v := Fin.snoc_init_self _

private theorem label_head (x : Binary) (n : ℕ) :
    (label n (head x n).2 : ℝ) =
      (2:ℝ)^n * ∑ i ∈ Finset.range n, Real.ofDigitsTerm x i := by
  induction n with
  | zero => simp [label]
  | succ n ih =>
    change ((2*label n (head x n).2+(x n).val : ℕ) : ℝ) = _
    rw [Nat.cast_add,Nat.cast_mul,ih,Finset.sum_range_succ]
    simp only [Real.ofDigitsTerm,Nat.cast_ofNat]
    have h : (2:ℝ)^(n+1) ≠ 0 := by positivity
    field_simp
    rw [pow_succ]
    ring

private theorem label_interval (n : ℕ) (u : Layer n) {x : Binary} (hx : x ∈ cell n u) :
    (label n u : ℝ) ≤ (2:ℝ)^n * Real.ofDigits x ∧
    (2:ℝ)^n * Real.ofDigits x ≤ (label n u : ℝ)+1 := by
  have hh : (head x n).2 = u := by
    funext i
    exact hx i
  have he := label_head x n
  rw [hh] at he
  rw [Real.ofDigits_eq_sum_add_ofDigits x n, mul_add, ← he]
  have hpow : (2:ℝ)^n ≠ 0 := by positivity
  simp only [Nat.cast_ofNat]
  rw [← mul_assoc,mul_inv_cancel₀ hpow,one_mul]
  exact ⟨le_add_of_nonneg_right (Real.ofDigits_nonneg _),add_le_add_right (Real.ofDigits_le_one _) _⟩

open Classical in
private theorem count_ball_cells (n : ℕ) (c : ℝ) :
    let F := Finset.univ.filter (fun u : Layer n =>
      (cell n u ∩ Real.ofDigits ⁻¹' closedBall c ((2:ℝ)^n)⁻¹).Nonempty)
    F.card ≤ 4 := by
  classical
  intro F
  let L := F.image (label n)
  have hL (i : ℕ) (hi : i∈L) :
      (2:ℝ)^n*c-2 ≤ (i:ℝ) ∧ (i:ℝ) ≤ (2:ℝ)^n*c+1 := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨x,hx,hxb⟩ := (Finset.mem_filter.mp hu).2
    have ha := label_interval n u hx
    change Real.ofDigits x ∈ closedBall c ((2:ℝ)^n)⁻¹ at hxb
    rw [mem_closedBall,Real.dist_eq,abs_le] at hxb
    have hp : 0 < (2:ℝ)^n := by positivity
    have hmul0 := (le_div_iff₀ hp).mp (show c - Real.ofDigits x ≤ 1 / (2:ℝ)^n by
      rw [one_div]; linarith [hxb.1])
    have hmul1 := (le_div_iff₀ hp).mp (show Real.ofDigits x-c ≤ 1 / (2:ℝ)^n by
      rw [one_div]; exact hxb.2)
    constructor <;> nlinarith [ha.1,ha.2]
  have hcard : L.card = F.card := Finset.card_image_of_injective _ (label_injective n)
  rw [← hcard]
  by_cases hne : L.Nonempty
  · let j := L.min' hne
    have hj : j∈L := Finset.min'_mem _ _
    have hsub : L ⊆ Finset.Icc j (j+3) := by
      intro i hi
      rw [Finset.mem_Icc]
      refine ⟨Finset.min'_le _ _ hi,?_⟩
      exact_mod_cast (show (i:ℝ) ≤ (j:ℝ)+3 by linarith [(hL i hi).2,(hL j hj).1])
    exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne,Finset.card_empty]
    decide

theorem dyadic_ball_bound (μ : Measure Binary) (s : ℝ) (B : ℝ≥0∞)
    (hm : ∀ p : Word, μ (cylinder p) ≤ B * weight s p) (c : ℝ) (n : ℕ) :
    (μ.map Real.ofDigits) (closedEBall c (EdgarMillerEnergy.dyadic n)) ≤
      (4*B) * (EdgarMillerEnergy.dyadic n)^s := by
  classical
  let r := ((2:ℝ)^n)⁻¹
  have hr : ENNReal.ofReal r = EdgarMillerEnergy.dyadic n := by
    rw [EdgarMillerEnergy.dyadic, ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_pow (by norm_num), ENNReal.inv_pow]
    norm_num
  have hclosed : closedEBall c (EdgarMillerEnergy.dyadic n) = closedBall c r := by
    rw [← hr]
    ext x
    rw [mem_closedEBall,mem_closedBall,edist_dist,ENNReal.ofReal_le_ofReal_iff (by positivity)]
  rw [hclosed,Measure.map_apply Real.continuous_ofDigits.measurable isClosed_closedBall.measurableSet]
  let F := Finset.univ.filter (fun u : Layer n =>
    (cell n u ∩ Real.ofDigits ⁻¹' closedBall c r).Nonempty)
  have hF : F.card ≤ 4 := count_ball_cells n c
  have hcov : Real.ofDigits ⁻¹' closedBall c r ⊆ ⋃ u ∈ F, cell n u := by
    intro x hx
    let u := (head x n).2
    have hu : x ∈ cell n u := mem_head x n
    exact mem_iUnion.mpr ⟨u,mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hu,hx⟩,hu⟩⟩
  refine (measure_mono hcov).trans ((measure_biUnion_finset_le F (cell n)).trans ?_)
  have hwt (u : Layer n) : weight s ⟨n,u⟩ = (EdgarMillerEnergy.dyadic n)^s := by
    rw [weight,EdgarMillerEnergy.dyadic,← ENNReal.rpow_natCast_mul,mul_comm]
  calc
    _ ≤ ∑ u ∈ F, B * (EdgarMillerEnergy.dyadic n)^s := by
      apply Finset.sum_le_sum
      intro u _
      change μ (cylinder ⟨n,u⟩) ≤ _
      rw [← hwt u]
      exact hm ⟨n,u⟩
    _ = (F.card:ℝ≥0∞) * (B * (EdgarMillerEnergy.dyadic n)^s) := by
      rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ 4 * (B * (EdgarMillerEnergy.dyadic n)^s) :=
      mul_le_mul' (by exact_mod_cast hF) le_rfl
    _ = _ := (mul_assoc _ _ _).symm

end EdgarMillerDyadic

/-- Edgar and Miller's analytic extension of their subring theorem.
See https://people.math.osu.edu/edgar.2/preprints/subring/subringpre.pdf. -/
private theorem ringDichotomy {R : Subring ℝ} (hR : AnalyticSet (R : Set ℝ)) :
    R = ⊤ ∨ dimH (R : Set ℝ) = 0 := by
  by_cases hdim : dimH (R : Set ℝ) = 0
  · exact Or.inr hdim
  · apply Or.inl
    obtain ⟨s,B,K,μ,hs,hB,hK,hKR,hμP,hμK,hμBall⟩ :=
      EdgarMiller.exists_binary_prob_of_dimH_pos hR (pos_iff_ne_zero.mpr hdim)
    let ν := μ.map Real.ofDigits
    have hνP : IsProbabilityMeasure ν :=
      Measure.isProbabilityMeasure_map Real.continuous_ofDigits.measurable.aemeasurable
    let C := Real.ofDigits '' K
    have hC : IsCompact C := hK.image Real.continuous_ofDigits
    have hCR : C ⊆ (R : Set ℝ) := image_subset_iff.mpr hKR
    have hνC : ν C = 1 := by
      apply le_antisymm ((measure_mono (subset_univ C)).trans_eq measure_univ)
      rw [Measure.map_apply Real.continuous_ofDigits.measurable hC.isClosed.measurableSet]
      exact hμK ▸ measure_mono (subset_preimage_image _ _)
    exact EdgarMiller.eq_top_of_frostman hR ν hC hCR hνC hs (ENNReal.mul_ne_top (by norm_num) hB)
      (EdgarMillerDyadic.dyadic_ball_bound μ s B hμBall)

open Set MeasureTheory

namespace RingClosure1154

private lemma analyticUnion {s t : Set ℝ} (hs : AnalyticSet s) (ht : AnalyticSet t) :
    AnalyticSet (s ∪ t) := by
  let f : Bool → Set ℝ := fun b => if b then s else t
  have hf : ∀ b, AnalyticSet (f b) := fun b => by cases b <;> simp [f, hs, ht]
  convert AnalyticSet.iUnion hf using 1
  ext x
  simp [f, Bool.exists_bool, or_comm]

private lemma analyticSquare {s : Set ℝ} (hs : AnalyticSet s) : AnalyticSet (s ×ˢ s) := by
  obtain ⟨X, t, p, f, hf, rfl⟩ := analyticSet_iff_exists_polishSpace_range.mp hs
  have h : Set.range (Prod.map f f) = Set.range f ×ˢ Set.range f := by
    ext x
    constructor
    · rintro ⟨⟨a,b⟩, rfl⟩
      exact ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      exact ⟨(a,b), Prod.ext ha hb⟩
  rw [← h]
  exact analyticSet_range_of_polishSpace (hf.prodMap hf)

private def stage (s : Set ℝ) : ℕ → Set ℝ
  | 0 => s ∪ ({0,1} : Set ℝ)
  | n+1 => let t := stage s n
           t ∪ (Neg.neg '' t ∪ ((fun p : ℝ × ℝ => p.1 + p.2) '' (t ×ˢ t) ∪
              (fun p : ℝ × ℝ => p.1 * p.2) '' (t ×ˢ t)))

private lemma stagesAnalytic {s : Set ℝ} (hs : AnalyticSet s) (n : ℕ) :
    AnalyticSet (stage s n) := by
  induction n with
  | zero => exact analyticUnion hs (((Set.finite_singleton (1 : ℝ)).insert 0).isClosed.analyticSet)
  | succ n ih =>
    exact analyticUnion ih (analyticUnion (ih.image_of_continuous continuous_neg)
      (analyticUnion ((analyticSquare ih).image_of_continuous (continuous_fst.add continuous_snd))
        ((analyticSquare ih).image_of_continuous (continuous_fst.mul continuous_snd))))

private lemma stagesMono (s : Set ℝ) : Monotone (stage s) := by
  apply monotone_nat_of_le_succ
  intro n x hx
  exact Or.inl hx

private lemma stagesSubset (s : Set ℝ) (n : ℕ) : stage s n ⊆ (Subring.closure s : Set ℝ) := by
  induction n with
  | zero =>
    rintro x (hx | hx)
    · exact Subring.subset_closure hx
    · rcases hx with rfl | h
      · exact zero_mem _
      · change x = 1 at h
        exact h ▸ one_mem _
  | succ n ih =>
    rintro x (hx | ⟨a, ha, rfl⟩ | ⟨⟨a,b⟩, hab, rfl⟩ | ⟨⟨a,b⟩, hab, rfl⟩)
    · exact ih hx
    · exact neg_mem (ih ha)
    · exact add_mem (ih hab.1) (ih hab.2)
    · exact mul_mem (ih hab.1) (ih hab.2)

private lemma analytic_closure (s : Set ℝ) (hs : AnalyticSet s) :
    AnalyticSet (Subring.closure s : Set ℝ) := by
  suffices h : (Subring.closure s : Set ℝ) = ⋃ n, stage s n by
    rw [h]
    exact AnalyticSet.iUnion (stagesAnalytic hs)
  apply Set.Subset.antisymm _ (Set.iUnion_subset (stagesSubset s))
  intro x hx
  simp only [Set.mem_iUnion]
  induction hx using Subring.closure_induction with
  | mem x hx => exact ⟨0, Or.inl hx⟩
  | zero => exact ⟨0, Or.inr (by simp)⟩
  | one => exact ⟨0, Or.inr (by simp)⟩
  | neg x hx ih =>
    obtain ⟨i, hi⟩ := ih
    exact ⟨i+1, Or.inr (Or.inl ⟨x,hi,rfl⟩)⟩
  | add x y hx hy ix iy =>
    obtain ⟨i, hi⟩ := ix
    obtain ⟨j, hj⟩ := iy
    exact ⟨max i j + 1, Or.inr (Or.inr (Or.inl ⟨(x,y),
      ⟨stagesMono s (le_max_left i j) hi, stagesMono s (le_max_right i j) hj⟩,rfl⟩))⟩
  | mul x y hx hy ix iy =>
    obtain ⟨i, hi⟩ := ix
    obtain ⟨j, hj⟩ := iy
    exact ⟨max i j + 1, Or.inr (Or.inr (Or.inr ⟨(x,y),
      ⟨stagesMono s (le_max_left i j) hi, stagesMono s (le_max_right i j) hj⟩,rfl⟩))⟩

end RingClosure1154

/-- A positive-dimensional analytic generator can force the whole ambient ring. -/
theorem OMA.disproof : ¬ (OMA.R_Erdos1154_erdos_1154_parts_i_R2.H2) := by
  intro h
  obtain ⟨s, hs, hd⟩ := Erdos1154GroupProof.half_group
  let G := AddSubgroup.closure s
  let A := Subring.closure s
  obtain ⟨R, hGR, hdimR⟩ := h G
  have hGA : G ≤ A.toAddSubgroup := (AddSubgroup.closure_le A.toAddSubgroup).mpr Subring.subset_closure
  have hAR : A ≤ R := Subring.closure_le.mpr (fun x hx => hGR (AddSubgroup.subset_closure hx))
  have hhalf0 : 0 < ENNReal.ofReal (1 / 2 : ℝ) := ENNReal.ofReal_pos.mpr (by norm_num)
  have hhalf1 : ENNReal.ofReal (1 / 2 : ℝ) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
  have hpos : 0 < dimH (A : Set ℝ) := by
    calc
      0 < ENNReal.ofReal (1 / 2 : ℝ) := hhalf0
      _ = dimH (G : Set ℝ) := hd.symm
      _ ≤ dimH (A : Set ℝ) := dimH_mono hGA
  obtain htop | hzero := ringDichotomy (RingClosure1154.analytic_closure s hs)
  · have hRtop : R = ⊤ := top_unique (htop ▸ hAR)
    rw [hRtop, Subring.coe_top, Real.dimH_univ] at hdimR
    exact (not_le_of_gt hhalf1) (hdimR.trans_eq hd)
  · exact hpos.ne' hzero
