import Mathlib

/-! MO 79332. A necessary and sufficient test by finite rows for complex ℓ². -/
noncomputable section
open Filter Finset Topology
namespace SincTest

def weight (m n : ℕ) := if n ≤ m^2 then Real.sinc (n * (m : ℝ)⁻¹) else 0
def diff (h : ℝ) (m n : ℕ) : ℝ := Real.sinc (n*h) - weight m n
def row (x : ℕ → ℂ) (m : ℕ) : ℂ :=
  ∑ n ∈ range (m^2+1), (Real.sinc (n * (m : ℝ)⁻¹) : ℂ) * x n
def value (x : ℕ → ℂ) (h : ℝ) : ℂ :=
  ∑' n : ℕ, (Real.sinc (n*h) : ℂ) * x n

def Fits (h : ℝ) (m : ℕ) : Prop :=
  0 < h ∧ 1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ h⁻¹ ∧ h⁻¹ ≤ (m : ℝ)+1

lemma trig (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    |Real.sinc a - Real.sinc b| * b ≤ 2 * (b-a) := by
  have hb := ha.trans_le hab
  have h1 : Real.sinc a * a = Real.sin a := by
    rw [Real.sinc_of_ne_zero ha.ne',div_mul_cancel₀ _ ha.ne']
  have h2 : Real.sinc b * b = Real.sin b := by
    rw [Real.sinc_of_ne_zero hb.ne',div_mul_cancel₀ _ hb.ne']
  have he : (Real.sinc a - Real.sinc b)*b =
      Real.sinc a * (b-a) + (Real.sin a - Real.sin b) := by
    rw [← h1, ← h2]; ring
  have hs := Real.abs_sin_sub_sin_le a b
  rw [abs_of_nonpos (sub_nonpos.mpr hab)] at hs
  rw [show |Real.sinc a - Real.sinc b| * b = |(Real.sinc a - Real.sinc b)*b| by rw [abs_mul,abs_of_pos hb], he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hab)]
  nlinarith [Real.abs_sinc_le_one a]

variable {h : ℝ} {m : ℕ}
lemma envelope (hf : Fits h m) (n : ℕ) :
    |diff h m n| ≤ 4*m/((m:ℝ)^2+n) := by
  obtain ⟨hp,hm,hlo,hhi⟩ := hf
  have hm' : 0 < (m:ℝ) := by linarith
  have hl : h ≤ (m:ℝ)⁻¹ := (le_inv_comm₀ hp hm').mpr hlo
  have hh : 1 ≤ ((m:ℝ)+1)*h := by
    simpa [one_div] using (div_le_iff₀ hp).mp (show 1/h ≤ (m:ℝ)+1 by rwa [one_div])
  unfold diff weight
  split_ifs with hnm
  · by_cases hz : n = 0
    · subst n
      simp only [Nat.cast_zero,zero_mul,sub_self,abs_zero]
      positivity
    have hn : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
    have ht := trig (n*h) (n*(m:ℝ)⁻¹) (by positivity)
      (mul_le_mul_of_nonneg_left hl hn.le)
    have hd : n*(m:ℝ)⁻¹ - n*h ≤ (1/(m:ℝ)) * (n*(m:ℝ)⁻¹) := by
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hl hm'.le,
        mul_inv_cancel₀ hm'.ne']
    refine le_trans (b := 2/(m:ℝ)) ?_ ?_
    · apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ)*(m:ℝ)⁻¹ by positivity)
      exact ht.trans (by simp only [div_eq_mul_inv] at hd ⊢; linarith)
    · rw [div_le_div_iff₀ hm' (by positivity)]
      have hc : (n:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast hnm
      nlinarith
  · have hc : (m:ℝ)^2 < (n:ℝ) := by exact_mod_cast (lt_of_not_ge hnm)
    have hn : 0 < (n:ℝ) := by nlinarith
    rw [sub_zero,Real.sinc_of_ne_zero (by positivity : (n:ℝ)*h ≠ 0),abs_div,
      abs_of_pos (by positivity : 0 < (n:ℝ)*h)]
    refine le_trans (b := 2*(m:ℝ)/n) ?_ ?_
    · rw [div_le_div_iff₀ (by positivity) hn]
      exact le_trans (mul_le_of_le_one_left hn.le (Real.abs_sin_le_one _))
        (by nlinarith [mul_le_mul_of_nonneg_right hh hn.le,
                       mul_le_mul_of_nonneg_left hm (show 0 ≤ (n:ℝ)*h by positivity)])
    · rw [div_le_div_iff₀ hn (by positivity)]
      nlinarith [mul_lt_mul_of_pos_left hc hm']

def budget (m n : ℕ) : ℝ := (32*(m:ℝ)^2)/((m:ℝ)^2+n)

lemma spend (hf : Fits h m) (n : ℕ) :
    diff h m n ^ 2 ≤ budget m n - budget m (n+1) := by
  have h1 := hf.2.1
  have hm : 0 < (m:ℝ) := by linarith
  have ht := envelope hf n
  have hs := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at hs
  refine hs.trans ?_
  unfold budget
  push_cast
  field_simp
  nlinarith [show 0 ≤ (n:ℝ) by positivity]

lemma uniform (hf : Fits h m) (l : ℕ) :
    ∑ n ∈ range l, diff h m n ^ 2 ≤ 32 := by
  have h1 := hf.2.1
  have hm : 0 < (m:ℝ) := by linarith
  refine (sum_le_sum fun i _ => spend hf i).trans ?_
  rw [sum_range_sub']
  have he : budget m 0 = 32 := by unfold budget; push_cast; field_simp; ring
  rw [he]
  exact sub_le_self _ (by unfold budget; positivity)

variable {x : ℕ → ℂ}

def rem (x : ℕ → ℂ) (a : ℝ) (m n : ℕ) :=
  min (‖x n‖^2/a) (4 / (m:ℝ) * ‖x n‖)

lemma rem_small (hx : Summable fun n => ‖x n‖^2) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun m => ∑' n, rem x a m n) atTop (𝓝 0) := by
  have hr : ∀ n, Tendsto (fun m => rem x a m n) atTop (𝓝 ((fun _ : ℕ => (0:ℝ)) n)) := by
    intro n
    have ht : Tendsto (fun m : ℕ => 4 / (m:ℝ) * ‖x n‖) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (((tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.const_mul 4).mul_const ‖x n‖)
    have e := (tendsto_const_nhds (x := ‖x n‖^2/a)).min ht
    rw [min_eq_right (show (0:ℝ) ≤ ‖x n‖^2/a by positivity)] at e
    exact e
  have hb : ∀ᶠ m in atTop, ∀ n, ‖rem x a m n‖ ≤ ‖x n‖^2/a :=
    Eventually.of_forall fun m n => by
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ rem x a m n by unfold rem; positivity)]
      exact min_le_left _ _
  simpa using tendsto_tsum_of_dominated_convergence (hx.div_const a) hr hb

theorem estimate (hx : Summable fun n => ‖x n‖^2) (hf : Fits h m)
    {a : ℝ} (ha : 0 < a) :
    ‖value x h - row x m‖ ≤ a * 32 + ∑' n, rem x a m n := by
  let d := fun n => (diff h m n : ℂ) * x n
  have hu := summable_of_sum_range_le (f := fun n => diff h m n ^ 2)
    (fun n => sq_nonneg _) (uniform hf)
  have hr : Summable (rem x a m) :=
    .of_nonneg_of_le (fun n => by unfold rem; positivity)
      (fun n => min_le_left _ _) (hx.div_const a)
  have hb (n) : ‖d n‖ ≤ a * diff h m n ^ 2 + rem x a m n := by
    simp only [d,norm_mul,Complex.norm_real,Real.norm_eq_abs,rem,← min_add_add_left]
    apply le_min
    · rw [add_comm,← sub_le_iff_le_add,le_div_iff₀ ha,← sq_abs (diff h m n)]
      nlinarith [sq_nonneg (a * |diff h m n| - ‖x n‖),
        sq_abs (diff h m n),mul_nonneg ha.le (mul_nonneg (abs_nonneg (diff h m n))
          (norm_nonneg (x n)))]
    · apply le_add_of_nonneg_of_le (by positivity)
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hm : 0 < (m:ℝ) := lt_of_lt_of_le zero_lt_one hf.2.1
      exact (envelope hf n).trans (by
        rw [div_le_div_iff₀ (by positivity) hm]
        nlinarith [Nat.cast_nonneg (α := ℝ) n])
  have hg := (hu.mul_left a).add hr
  have hd : Summable (fun n => ‖d n‖) := .of_nonneg_of_le (fun _ => norm_nonneg _) hb hg
  let p := fun n => (weight m n : ℂ) * x n
  have he (n) (hn : n ∉ range (m^2+1)) : p n = 0 := by
    simp only [mem_range] at hn
    simp [p,weight,show ¬n ≤ m^2 by omega]
  have hp : Summable p := summable_of_ne_finset_zero he
  have hh : value x h - row x m = ∑' n, d n := by
    have heq : value x h = ∑' n, (d n + p n) := by
      apply tsum_congr
      intro n
      simp [d,p,diff,sub_mul]
    have hp' : ∑' n, p n = row x m := by
      rw [tsum_eq_sum he]
      exact sum_congr rfl fun n hn => by
        simp [p, weight, Nat.le_of_lt_succ (mem_range.mp hn)]
    rw [heq,hd.of_norm.tsum_add hp,hp',add_sub_cancel_right]
  rw [hh]
  refine (norm_tsum_le_tsum_norm hd).trans ((hd.tsum_le_tsum hb hg).trans ?_)
  rw [(hu.mul_left a).tsum_add hr,tsum_mul_left]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (hu.tsum_le_of_sum_range_le (uniform hf)) ha.le) _


lemma asymptotic {ι : Type*} {l : Filter ι} {H : ι → ℝ} {M : ι → ℕ}
    (hx : Summable fun n => ‖x n‖^2) (hM : Tendsto M l atTop)
    (hF : ∀ᶠ i in l, Fits (H i) (M i)) :
    Tendsto (fun i => value x (H i) - row x (M i)) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hp
  have ht := (rem_small hx (show 0 < ε/64 by positivity)).comp hM
  filter_upwards [hF,ht.eventually (gt_mem_nhds (show (0:ℝ) < ε/2 by positivity))]
    with i hi he
  rw [dist_zero_right]
  change (∑' n, rem x (ε/64) (M i) n) < ε/2 at he
  exact (estimate hx hi (show 0 < ε/64 by positivity)).trans_lt (by linarith)

/-- Finite coefficient criterion at every prescribed complex limit. -/
theorem criterion (hx : Summable fun n => ‖x n‖^2) (z : ℂ) :
    Tendsto (value x) (𝓝[>] 0) (𝓝 z) ↔ Tendsto (row x) atTop (𝓝 z) := by
  constructor
  · intro hv
    have ht : Tendsto (fun m : ℕ => (m:ℝ)⁻¹) atTop (𝓝[>] (0:ℝ)) :=
      tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
    have hf : ∀ᶠ m : ℕ in atTop, Fits (m:ℝ)⁻¹ m := by
      filter_upwards [eventually_ge_atTop 1] with m hm
      have hp : 1 ≤ (m:ℝ) := by exact_mod_cast hm
      have hm' : 0 < (m:ℝ) := by linarith
      simp [Fits,hp,hm']
    have hh := (hv.comp ht).sub (asymptotic hx tendsto_id hf)
    simpa [Function.comp_def] using hh
  · intro hr
    have ht : Tendsto (fun h : ℝ => ⌊h⁻¹⌋₊) (𝓝[>] 0) atTop :=
      tendsto_nat_floor_atTop.comp tendsto_inv_nhdsGT_zero
    have hf : ∀ᶠ h : ℝ in 𝓝[>] 0, Fits h ⌊h⁻¹⌋₊ := by
      filter_upwards [self_mem_nhdsWithin, ht.eventually (eventually_ge_atTop 1)] with h hp hm
      change 0 < h at hp
      exact ⟨hp,by exact_mod_cast hm,Nat.floor_le (by positivity),(Nat.lt_floor_add_one _).le⟩
    have hh := (asymptotic hx ht hf).add (hr.comp ht)
    simpa [Function.comp_def] using hh

end SincTest
