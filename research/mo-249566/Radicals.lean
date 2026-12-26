import Mathlib

/-! MO 249566. A coefficient-only test by strict polynomial witnesses. -/

noncomputable section
open Finset
namespace Radicals
variable {ι : Type*} [Fintype ι]
local notation "V" => (ι → ℝ)
variable (A : ι → ι → ℝ)

def orthant : Set V := {x | ∀ i, 0 < x i}

omit [Fintype ι] in
theorem cvx : Convex ℝ (orthant (ι := ι)) := by
  intro x hx y hy a b ha hb hab i
  change 0 < a * x i + b * y i
  rcases ha.eq_or_lt with h|h
  · have : b = 1 := by linarith
    simpa [← h, this] using hy i
  exact add_pos_of_pos_of_nonneg (mul_pos h (hx i)) (mul_nonneg hb (hy i).le)

def rhs (x u : V) (j : ι) := (x j)^2 * ∑ i, A i j * u i

def Lower (x u : V) : Prop := u ∈ orthant ∧ ∀ i, (u i)^2 ≤ rhs A x u i
def Upper (x u : V) : Prop := u ∈ orthant ∧ ∀ i, rhs A x u i ≤ (u i)^2
def Solution (f : V → V) : Prop :=
  ∀ x ∈ orthant, f x ∈ orthant ∧ ∀ i, (f x i)^2 = rhs A x (f x) i

theorem compare (hA : ∀ i j, 0 ≤ A i j) {x u v : V}
    (hu : Lower A x u) (hv : Upper A x v) (j : ι) : u j ≤ v j := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun k => u k / v k) ⟨j, mem_univ _⟩
  let r := u i / v i
  have hr : 0 < r := div_pos (hu.1 i) (hv.1 i)
  have hk (k : ι) : u k ≤ r * v k :=
    (div_le_iff₀ (hv.1 k)).mp (hi k (mem_univ _))
  have he : u i = r * v i := (div_mul_cancel₀ _ (hv.1 i).ne').symm
  have h : (u i)^2 ≤ r * (v i)^2 := calc
    _ ≤ rhs A x u i := hu.2 i
    _ ≤ r * rhs A x v i := by
      unfold rhs
      rw [mul_left_comm r, mul_sum _ _ r]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact sum_le_sum fun k _ => by
        rw [mul_left_comm r]
        exact mul_le_mul_of_nonneg_left (hk k) (hA k i)
    _ ≤ _ := mul_le_mul_of_nonneg_left (hv.2 i) hr.le
  rw [he,mul_pow] at h
  have h' := le_of_mul_le_mul_right h (sq_pos_of_pos (hv.1 i))
  have hr1 : r ≤ 1 := by nlinarith
  exact (hk j).trans (mul_le_of_le_one_left (hv.1 j).le hr1)

/-- A strict failure certificate using only three trial vectors and polynomial inequalities. -/
def Failure (j : ι) : Prop :=
  ∃ x ∈ orthant, ∃ y ∈ orthant, ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b=1 ∧
    ∃ u v w, Lower A x u ∧ Lower A y v ∧ Upper A (a • x + b • y) w ∧
      w j < u j ∧ w j < v j

theorem test (hA : ∀ i j, 0 ≤ A i j) (f : V → V) (hf : Solution A f) (j : ι) :
    QuasiconcaveOn ℝ orthant (fun x => f x j) ↔ ¬ Failure A j := by
  have lo (x) (hx : x ∈ orthant) : Lower A x (f x) :=
    ⟨(hf x hx).1,fun i => ((hf x hx).2 i).le⟩
  have up (x) (hx : x ∈ orthant) : Upper A x (f x) :=
    ⟨(hf x hx).1,fun i => ((hf x hx).2 i).ge⟩
  rw [quasiconcaveOn_iff_min_le]
  constructor
  · rintro ⟨_,h⟩ ⟨x,hx,y,hy,a,b,ha,hb,hab,u,v,w,hu,hv,hw,h1,h2⟩
    have hz := cvx hx hy ha hb hab
    have hle := (h hx hy ha hb hab).trans (compare A hA (lo _ hz) hw j)
    exact (not_lt.mpr hle) (lt_min (h1.trans_le (compare A hA hu (up _ hx) j))
      (h2.trans_le (compare A hA hv (up _ hy) j)))
  · intro h
    refine ⟨cvx, ?_⟩
    intro x hx y hy a b ha hb hab
    by_contra! hn
    obtain ⟨h1,h2⟩ := lt_min_iff.mp hn
    exact h ⟨x,hx,y,hy,a,b,ha,hb,hab,f x,f y,_,lo _ hx,lo _ hy,
      up _ (cvx hx hy ha hb hab),h1,h2⟩

/-- The two-by-two threshold after reducing the curvature inequality. -/
theorem threshold (r : ℝ) :
    (∀ b : ℝ, 0 < b → b < 1 → (1 + (r-1)*b)*(1+3*b) ≤ 3*(1+b)) ↔
      2*r ≤ 3 := by
  constructor
  · intro h
    have hp : IsClosed {b : ℝ | (1 + (r-1)*b)*(1+3*b) ≤ 3*(1+b)} :=
      isClosed_le (by fun_prop) (by fun_prop)
    have hs : Set.Ioo (0 : ℝ) 1 ⊆ {b : ℝ | (1 + (r-1)*b)*(1+3*b) ≤ 3*(1+b)} :=
      fun b hb => h b hb.1 hb.2
    have hu := closure_minimal hs hp
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)] at hu
    have hx : (1 + (r-1)*1)*(1+3*1) ≤ 3*(1+1) :=
      hu ⟨by norm_num,le_rfl⟩
    linarith
  · intro hr b hb h1
    have h2 : b*b ≤ b := mul_le_of_le_one_right hb.le h1.le
    nlinarith [mul_nonneg (show 0 ≤ 3-2*r by linarith)
      (show 0 ≤ b*(1+3*b) by positivity)]


/-- Nonnegative cubic basis on a unit interval, with no binomial scaling. -/
def mix (t p q r s : ℝ) :=
  (1-t)^3*p + t*(1-t)^2*q + t^2*(1-t)*r + t^3*s

def c₀ (u v : ℝ) :=
  mix u (mix v 0 0 56 56) (mix v 0 0 152 134)
    (mix v 0 0 132 114) (mix v 0 0 36 36)

def c₁ (u v : ℝ) :=
  mix u (mix v 0 96 176 80) (mix v 0 304 540 236)
    (mix v 0 304 532 237) (mix v 0 96 168 90)

theorem mix_nonneg {t p q r s : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ 1-t)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    0 ≤ mix t p q r s := by
  unfold mix
  positivity

/- Discriminant certificate for the zero-diagonal 3 by 3 case. -/
set_option maxHeartbeats 900000 in
theorem determinant_nonneg (a u v : ℝ)
    (ha : 0 ≤ a) (ha' : 0 ≤ 1-a) (hu : 0 ≤ u) (hu' : 0 ≤ 1-u)
    (hv : 0 ≤ v) (hv' : 0 ≤ 1-v) :
    let D := 4-u*v
    let r := 2*a+(1-a)*v
    let s := 2*(1-a)+a*u
    let X := 3*(a^2*D+s*v^2)
    let Y := 3*((1-a)^2*D+r*u^2)
    let Z := 3*a*(1-a)*D-2*(r*u+s*v)
    0 ≤ X*Y-Z^2 := by
  refine le_trans (b := mix a (c₀ u v) (c₁ u v) (c₁ v u) (c₀ v u)) ?_ ?_
  · unfold c₀ c₁
    repeat' first | apply mix_nonneg | assumption | (solve | norm_num)
  · dsimp [c₀,c₁,mix]
    exact le_of_eq (by ring)

/-- The original coefficient convention uses columns for the equations. -/
def exampleA : Fin 4 → Fin 4 → ℝ :=
  ![![0,1,0,0], ![1,0,0,0], ![1,0,0,1], ![0,0,1,0]]

set_option maxHeartbeats 800000 in
theorem four_failure : Failure exampleA 0 := by
  refine ⟨![12/25,4,7/12,7/12], ?_, ![15/34,4,16/15,16/15], ?_,
    1/2,1/2,by norm_num,by norm_num,by norm_num,
    ![1,4,(7/12)^2,(7/12)^2], ![1,4,(16/15)^2,(16/15)^2],
    ![999/1000,4,(33/40)^2,(33/40)^2], ⟨?_,?_⟩, ⟨?_,?_⟩, ⟨?_,?_⟩, ?_, ?_⟩
  all_goals try norm_num
  all_goals
    intro i
    fin_cases i <;> norm_num [rhs, Fin.sum_univ_succ, exampleA]

end Radicals
