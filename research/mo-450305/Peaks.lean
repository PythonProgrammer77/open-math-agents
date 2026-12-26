import Mathlib

/-! MO 450305. Exact maximum for the coprime opposite-parity sine product. -/
noncomputable section
open Real Set
namespace Peaks

def phase (a b z : ℝ) := b*arctan (b*z) + a*arctan (a*z)
def peak (a b z : ℝ) := cos (arctan (b*z)) * cos (arctan (a*z))

theorem unique_root (a b : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∃! z, z ∈ Icc (0:ℝ) 1 ∧ phase a b z = π/2 := by
  have h1 (t : ℝ) (ht : 1 ≤ t) : π/4 ≤ t * arctan (t*1) := by
    rw [mul_one, ← arctan_one]
    exact (arctan_mono ht).trans (le_mul_of_one_le_left
      (arctan_nonneg.mpr (by linarith)) ht)
  have hx : π/2 ∈ Icc (phase a b 0) (phase a b 1) := by
    constructor
    · simp [phase]; positivity
    · unfold phase; linarith [h1 a ha,h1 b hb]
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1)
    (show ContinuousOn (phase a b) _ by unfold phase; fun_prop) hx
  have hu : StrictMono (phase a b) := by
    intro x y h
    have aux (t : ℝ) (ht : 1 ≤ t) : t*arctan (t*x) < t*arctan (t*y) := by
      have hp : 0 < t := by linarith
      exact mul_lt_mul_of_pos_left (arctan_strictMono (mul_lt_mul_of_pos_left h hp)) hp
    exact add_lt_add (aux b hb) (aux a ha)
  exact ⟨z,⟨hz,he⟩,fun _ hy => hu.injective (hy.2.trans he.symm)⟩

lemma tangent (x y : ℝ) (hx : x ∈ Icc (-(π/2)) (π/2)) (hy : y ∈ Icc (-(π/2)) (π/2)) :
    cos y ≤ cos x - sin x * (y-x) := by
  rcases lt_trichotomy x y with h|rfl|h
  · obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope cos h continuous_cos.continuousOn
      differentiable_cos.differentiableOn
    rw [Real.deriv_cos, eq_div_iff (sub_pos.mpr h).ne'] at he
    have hs := sin_le_sin_of_le_of_le_pi_div_two hx.1 (ht.2.le.trans hy.2) ht.1.le
    nlinarith [mul_le_mul_of_nonneg_right hs (sub_pos.mpr h).le]
  · simp
  · obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope cos h continuous_cos.continuousOn
      differentiable_cos.differentiableOn
    rw [Real.deriv_cos, eq_div_iff (sub_pos.mpr h).ne'] at he
    have hs := sin_le_sin_of_le_of_le_pi_div_two (hy.1.trans ht.1.le) hx.2 ht.2.le
    nlinarith [mul_le_mul_of_nonneg_right hs (sub_pos.mpr h).le]

lemma ratio (x y : ℝ) (hy : y ∈ Icc (-(π/2)) (π/2)) :
    cos y / cos (arctan x) ≤ 1 - x*(y-arctan x) := by
  have h := tangent _ _ (Ioo_subset_Icc_self (arctan_mem_Ioo x)) hy
  have hs : sin (arctan x) = x * cos (arctan x) := by rw [sin_arctan,cos_arctan]; ring
  rw [hs] at h
  rw [div_le_iff₀ (cos_arctan_pos _)]
  linarith

lemma optimum {a b z u v : ℝ} (hz : 0 ≤ z) (he : phase a b z = π/2)
    (hu : u ∈ Icc (-(π/2)) (π/2)) (hv : v ∈ Icc (-(π/2)) (π/2))
    (hs : π/2 ≤ b*u + a*v) :
    cos u * cos v ≤ peak a b z := by
  let r := cos u / cos (arctan (b*z))
  let s := cos v / cos (arctan (a*z))
  have h : r+s ≤ 2 := by
    have h0 : 0 ≤ z*((b*u + a*v)-phase a b z) :=
      mul_nonneg hz (sub_nonneg.mpr (he.le.trans hs))
    unfold phase at h0
    unfold r s
    linarith [ratio (b*z) u hu,ratio (a*z) v hv]
  have hr : 0 ≤ r := div_nonneg (cos_nonneg_of_mem_Icc hu) (cos_arctan_pos _).le
  have hs' : 0 ≤ s := div_nonneg (cos_nonneg_of_mem_Icc hv) (cos_arctan_pos _).le
  have ht : r*s ≤ 1 := by nlinarith [sq_nonneg (r-s)]
  unfold r s at ht
  rw [div_mul_div_comm,div_le_iff₀ (mul_pos (cos_arctan_pos _) (cos_arctan_pos _)),one_mul] at ht
  exact ht

def mid (i : ℤ) : ℝ := π/2 + i*π

lemma translate (i : ℤ) (u : ℝ) (hu : u ∈ Icc (-(π/2)) (π/2)) :
    |sin (mid i + u)| = cos u := by
  rw [show mid i + u = u + π/2 + i*π by unfold mid; ring,
    sin_add_int_mul_pi,abs_mul,abs_zpow,sin_add_pi_div_two,
    abs_of_nonneg (cos_nonneg_of_mem_Icc hu)]
  simp

lemma near (x : ℝ) : ∃ i : ℤ, x-mid i ∈ Icc (-(π/2)) (π/2) := by
  let i := ⌊x/π⌋
  have h1 := (le_div_iff₀ pi_pos).mp (Int.floor_le (x/π))
  have h2 := (div_lt_iff₀ pi_pos).mp (Int.lt_floor_add_one (x/π))
  refine ⟨i,?_⟩
  unfold mid i
  constructor <;> linarith

lemma distance {a b : ℕ} (ho : ∃ r : ℤ, (a:ℤ)-b=2*r+1)
    (i j : ℤ) (t : ℝ) :
    π/2 ≤ b*|a*t-mid i| + a*|b*t-mid j| := by
  obtain ⟨r,hr⟩ := ho
  let l : ℤ := (a:ℤ)-b+2*((a:ℤ)*j-(b:ℤ)*i)
  have hl : (1:ℤ) ≤ |l| := by rw [le_abs]; unfold l; omega
  have hc : (1:ℝ) ≤ |(l:ℝ)| := by exact_mod_cast hl
  have h : (l:ℝ)*(π/2) = b*(a*t-mid i) - a*(b*t-mid j) := by
    unfold l mid; push_cast; ring
  calc
    _ ≤ |(l:ℝ)*(π/2)| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < π/2)]
      exact le_mul_of_one_le_left (by positivity) hc
    _ ≤ _ := by
      rw [h]
      simpa only [sub_zero,zero_sub,abs_neg, abs_mul, Nat.abs_cast] using
        abs_sub_le (b*(a*t-mid i)) 0 (a*(b*t-mid j))

theorem sharp {a b : ℕ} (ha : 0 < a) (hc : Nat.Coprime a b)
    (ho : ∃ r : ℤ, (a:ℤ)-b=2*r+1) {z : ℝ} (hz : 0 ≤ z) (he : phase a b z = π/2) :
    IsGreatest (Set.range fun t : ℝ => |sin (a*t)*sin (b*t)|) (peak a b z) := by
  constructor
  · obtain ⟨r,hr⟩ := ho
    let i := r * Nat.gcdB a b
    let j := -r * Nat.gcdA a b
    have hbez := Nat.gcd_eq_gcd_ab a b
    rw [hc.gcd_eq_one] at hbez
    have h1 : (a:ℤ)-b+2*((a:ℤ)*j-(b:ℤ)*i)=1 := by
      unfold i j
      push_cast at hbez
      linarith [congrArg (fun x : ℤ => r*x) hbez]
    have h2 : (a:ℝ)-b+2*((a:ℝ)*j-(b:ℝ)*i)=1 := by exact_mod_cast h1
    let t := (mid i + arctan (b*z))/a
    have hap : (0:ℝ) < a := by exact_mod_cast ha
    have h3 : (a:ℝ)*t = mid i + arctan (b*z) := mul_div_cancel₀ _ hap.ne'
    have h4 : (b:ℝ)*t = mid j + (-arctan (a*z)) := by
      apply mul_left_cancel₀ hap.ne'
      unfold mid at h3 ⊢
      unfold phase at he
      linarith [congrArg (fun x : ℝ => b*x) h3,congrArg (fun x : ℝ => π*x) h2]
    have hs : -arctan (a*z) ∈ Icc (-(π/2)) (π/2) := by
      obtain ⟨h,h'⟩ := arctan_mem_Ioo (a*z)
      constructor <;> linarith
    exact ⟨t, by dsimp only; rw [abs_mul,h3,h4,translate _ _ (Ioo_subset_Icc_self (arctan_mem_Ioo _)),
      translate _ _ hs,cos_neg]; rfl⟩
  · rintro _ ⟨t,rfl⟩
    obtain ⟨i,hi⟩ := near (a*t)
    obtain ⟨j,hj⟩ := near (b*t)
    have hm (x : ℝ) (l : ℤ) (hl : x-mid l ∈ Icc (-(π/2)) (π/2)) :
        |sin x| = cos |x-mid l| := by
      rw [cos_abs]
      have h := translate l (x-mid l) hl
      rw [show mid l + (x-mid l) = x by ring] at h
      exact h
    have hm' (x : ℝ) (hx : x ∈ Icc (-(π/2)) (π/2)) : |x| ∈ Icc (-(π/2)) (π/2) :=
      ⟨by linarith [abs_nonneg x,pi_pos],abs_le.mpr hx⟩
    dsimp only
    rw [abs_mul,hm _ i hi,hm _ j hj]
    exact optimum hz he (hm' _ hi) (hm' _ hj) (distance ho i j t)

def wave (p q : ℕ) (x : ℝ) := |cos (2*p*π*x) - cos (2*q*π*x)|

theorem wrap (p q : ℕ) (x : ℝ) : wave p q (Int.fract x) = wave p q x := by
  have hw (k : ℕ) : cos (2*k*π*Int.fract x) = cos (2*k*π*x) := by
    rw [show 2*k*π*Int.fract x = 2*k*π*x + ((-(k:ℤ)*⌊x⌋ : ℤ):ℝ)*(2*π) by
      rw [Int.fract]; push_cast; ring,cos_add_int_mul_two_pi]
  rw [wave,wave,hw,hw]

theorem cosine_max {a b p q g : ℕ} (hg : 0 < g)
    (hp : q+p=2*g*a) (hq : q=p+2*g*b)
    (ha : 0 < a) (hc : Nat.Coprime a b)
    (ho : ∃ r : ℤ, (a:ℤ)-b=2*r+1) {z : ℝ} (hz : 0 ≤ z) (he : phase a b z = π/2) :
    IsGreatest (wave p q '' Icc 0 1) (2*peak a b z) := by
  let c := 2*(g:ℝ)*π
  have hcp : 0 < c := by unfold c; positivity
  have h1 : (q:ℝ)+p = 2*g*a := by exact_mod_cast hp
  have h2 : (q:ℝ) = p+2*g*b := by exact_mod_cast hq
  have hw (x : ℝ) : wave p q x = 2*|sin (a*(c*x))*sin (b*(c*x))| := by
    have h3 : (2*q*π*x + 2*p*π*x)/2 = a*(c*x) := by
      unfold c; linarith [congrArg (fun y : ℝ => y*π*x) h1]
    have h4 : (2*q*π*x - 2*p*π*x)/2 = b*(c*x) := by
      unfold c; linarith [congrArg (fun y : ℝ => y*π*x) h2]
    rw [wave,abs_sub_comm,cos_sub_cos,h3,h4,mul_assoc,abs_mul]
    norm_num
  obtain ⟨⟨t,ht⟩,hu⟩ := sharp ha hc ho hz he
  dsimp only at ht
  constructor
  · exact ⟨Int.fract (t/c),⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩,
      by rw [wrap,hw,mul_div_cancel₀ _ hcp.ne',ht]⟩
  · rintro _ ⟨x,_,rfl⟩
    rw [hw]
    exact mul_le_mul_of_nonneg_left (hu ⟨c*x,rfl⟩) (by norm_num)

theorem mixed {p q g r s : ℕ} (hg : 0 < g) (hp : p = g*(2*r)) (hq : q = g*(2*s+1)) :
    IsGreatest (wave p q '' Icc 0 1) 2 := by
  have hgp : (0:ℝ) < g := by exact_mod_cast hg
  let x := 1/(2*(g:ℝ))
  have he : 2*p*π*x = (r:ℝ)*(2*π) := by
    unfold x
    rw [hp]
    push_cast
    field_simp
  have ho : 2*q*π*x = π + (s:ℝ)*(2*π) := by
    unfold x
    rw [hq]
    push_cast
    field_simp
    ring
  constructor
  · refine ⟨Int.fract x,⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩,?_⟩
    rw [wrap,wave,he,ho,cos_add_nat_mul_two_pi,cos_nat_mul_two_pi,cos_pi]
    norm_num
  · rintro _ ⟨t,_,rfl⟩
    unfold wave
    rw [abs_le]
    constructor <;> linarith [neg_one_le_cos (2*p*π*t),neg_one_le_cos (2*q*π*t),
      cos_le_one (2*p*π*t),cos_le_one (2*q*π*t)]

end Peaks
