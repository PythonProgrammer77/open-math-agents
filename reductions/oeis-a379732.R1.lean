import OMAStatements.S_oeis_a379732
import Mathlib

/-!
# A379732, three independent shears of the Jiao–Torquato dimer lattice

Credit: @PythonProgrammer77. Source: https://arxiv.org/abs/1107.2300.
In barycentric coordinates for a regular tetrahedron a truncated copy has all
four weights in [0,2/3]. Take the first three weights, subtract 1/3 from
each, and multiply by 3. Reflection in the center of the common hexagon
sends x to -x. The union of the two particles is the box |xᵢ| ≤ 1 cut by
|Σxᵢ| ≤ 2. Its volume is 8 − 2/6 = 23/3 in these coordinates.
The three shear columns are (2,0,-w), (-u,2,0), (0,-v,2). Their
determinant is 8-uvw. Two translates overlap in their interiors precisely
when their difference belongs to the interior of twice the centered dimer.

The arithmetic lattice criterion, its sharp density bound and its equality
case are proved below. H1 isolates the geometric realization for the ball
upper density in the statement. H2 is the open geometric comparison with
arbitrary packings. The paper uses the diagonal u=v=w=3γ.
-/

namespace OMA.R_oeis_a379732_R1

open OMA.S_oeis_a379732

private structure Range (u v w : ℝ) : Prop where
  hu : 0 ≤ u
  hv : 0 ≤ v
  hw : 0 ≤ w
  ku : u < 2
  kv : v < 2
  kw : w < 2

private def Inside (u v w : ℝ) (a b c : ℤ) : Prop :=
  |2*(a:ℝ)-u*b| < 2 ∧ |2*(b:ℝ)-v*c| < 2 ∧ |2*(c:ℝ)-w*a| < 2 ∧
  |(2*(a:ℝ)-u*b)+(2*(b:ℝ)-v*c)+(2*(c:ℝ)-w*a)| < 4

private def Admissible (u v w : ℝ) : Prop :=
  ∀ a b c : ℤ, Inside u v w a b c → a = 0 ∧ b = 0 ∧ c = 0

private noncomputable def density (u v w : ℝ) : ℝ := (23/3)/(8-u*v*w)

private theorem propagate {u : ℝ} {a b : ℤ} (hu : 0 ≤ u)
    (ha : 0 < a) (h : |2*(a:ℝ)-u*b| < 2) : 0 < u ∧ 0 < b := by
  have ha' : (1:ℝ) ≤ a := by exact_mod_cast (show (1:ℤ) ≤ a by omega)
  have hp : 0 < u*(b:ℝ) := by linarith [(abs_lt.mp h).2]
  rcases (mul_pos_iff.mp hp) with ⟨h₁,h₂⟩|⟨h₁,_⟩
  · exact ⟨h₁, by exact_mod_cast h₂⟩
  · linarith

private theorem positive_obstruction {u v w : ℝ} (r : Range u v w)
    {a b c : ℤ} (inside : Inside u v w a b c) (pos : 0<a ∨ 0<b ∨ 0<c) :
    0 < u*v*w ∧ 2 < u+v+w := by
  obtain ⟨h₁,h₂,h₃,hs⟩ := inside
  have ha : 0<a := by
    rcases pos with ha|hb|hc
    · exact ha
    · exact (propagate r.hw (propagate r.hv hb h₂).2 h₃).2
    · exact (propagate r.hw hc h₃).2
  obtain ⟨hu,hb⟩ := propagate r.hu ha h₁
  obtain ⟨hv,hc⟩ := propagate r.hv hb h₂
  obtain ⟨hw,_⟩ := propagate r.hw hc h₃
  have ea : (1:ℝ) ≤ a := by exact_mod_cast (show (1:ℤ) ≤ a by omega)
  have eb : (1:ℝ) ≤ b := by exact_mod_cast (show (1:ℤ) ≤ b by omega)
  have ec : (1:ℝ) ≤ c := by exact_mod_cast (show (1:ℤ) ≤ c by omega)
  refine ⟨mul_pos (mul_pos hu hv) hw, ?_⟩
  nlinarith only [(abs_lt.mp hs).2, mul_nonneg (sub_nonneg.mpr ea) (sub_nonneg.mpr r.kw.le),
    mul_nonneg (sub_nonneg.mpr eb) (sub_nonneg.mpr r.ku.le),
    mul_nonneg (sub_nonneg.mpr ec) (sub_nonneg.mpr r.kv.le)]

private theorem inside_neg {u v w : ℝ} {a b c : ℤ} (h : Inside u v w a b c) :
    Inside u v w (-a) (-b) (-c) := by
  unfold Inside at h ⊢
  simp only [Int.cast_neg, mul_neg]
  rw [show -(2*(a:ℝ)) - -(u*b) = -(2*a-u*b) by ring,
      show -(2*(b:ℝ)) - -(v*c) = -(2*b-v*c) by ring,
      show -(2*(c:ℝ)) - -(w*a) = -(2*c-w*a) by ring]
  simpa only [← neg_add, abs_neg] using h

theorem admissible_iff {u v w : ℝ} (r : Range u v w) :
    Admissible u v w ↔ u*v*w = 0 ∨ u+v+w ≤ 2 := by
  constructor
  · intro h
    by_contra! hn
    have hu : 0<u := lt_of_le_of_ne r.hu (by intro e; apply hn.1; simp [← e])
    have hv : 0<v := lt_of_le_of_ne r.hv (by intro e; apply hn.1; simp [← e])
    have hw : 0<w := lt_of_le_of_ne r.hw (by intro e; apply hn.1; simp [← e])
    have collision : Inside u v w 1 1 1 := by
      simp only [Inside, Int.cast_one, mul_one, abs_lt]
      obtain ⟨_,_,_,ku,kv,kw⟩ := r
      refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
              ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith [hn.2]⟩⟩
    have := (h 1 1 1 collision).1
    omega
  · intro h a b c hi
    have excl {i j k : ℤ} (inside : Inside u v w i j k) (pos : 0 < i ∨ 0 < j ∨ 0 < k) : False := by
      obtain ⟨hp,hs⟩ := positive_obstruction r inside pos
      rcases h with h|h <;> linarith
    by_contra! hn
    by_cases hp : 0<a ∨ 0<b ∨ 0<c
    · exact excl hi hp
    · exact excl (inside_neg hi) (by omega)

private theorem product_bound {u v w : ℝ} (r : Range u v w)
    (h : Admissible u v w) : u*v*w ≤ 8/27 := by
  rcases (admissible_iff r).mp h with hz|hs
  · rw [hz]; norm_num
  have h₁ := mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ 2-w+(u+v) by linarith [r.kw,r.hu,r.hv])
  have h₂ : 4*u*v ≤ (2-w)^2 := by nlinarith only [h₁, sq_nonneg (u-v)]
  have h₃ := mul_nonneg (sq_nonneg (3*w-2)) (show 0 ≤ 8-3*w by linarith [r.kw])
  nlinarith only [h₃, mul_le_mul_of_nonneg_right h₂ r.hw]

theorem density_bound {u v w : ℝ} (r : Range u v w)
    (h : Admissible u v w) : density u v w ≤ 207/208 := by
  have hp := product_bound r h
  unfold density
  apply (div_le_iff₀ (show 0 < 8-u*v*w by linarith)).mpr
  linarith

theorem density_equality {u v w : ℝ} (r : Range u v w) (h : Admissible u v w) :
    density u v w = 207/208 ↔ u = 2/3 ∧ v = 2/3 ∧ w = 2/3 := by
  constructor
  · intro he
    have hp := product_bound r h
    have he' := (div_eq_iff (show 8-u*v*w ≠ 0 by linarith)).mp he
    have hp' : u*v*w = 8/27 := by linarith
    rcases (admissible_iff r).mp h with hz|hs
    · linarith
    have h₁ := mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ 2-w+(u+v) by linarith [r.kw,r.hu,r.hv])
    have h₂ : 4*u*v ≤ (2-w)^2 := by nlinarith only [h₁, sq_nonneg (u-v)]
    have hw : w=2/3 := by
      by_contra hn
      have hpos := mul_pos (sq_pos_of_ne_zero (show 3*w-2 ≠ 0 by intro e; apply hn; linarith))
        (show 0<8-3*w by linarith [r.kw])
      nlinarith only [hpos,hp',mul_le_mul_of_nonneg_right h₂ r.hw]
    rw [hw] at hp' hs h₁
    have hz : (u-v)^2=0 := by nlinarith only [h₁,hp',sq_nonneg (u-v)]
    have huv : u=v := by nlinarith
    subst v
    have hu : u=2/3 := by
      have hfac : (u-2/3)*(u+2/3)=0 := by nlinarith only [hp']
      rcases mul_eq_zero.mp hfac with h|h <;> linarith [r.hu]
    exact ⟨hu,hu,hw⟩
  · rintro ⟨rfl,rfl,rfl⟩
    norm_num [density]

/-- Each admissible normalized dimer lattice is realized at its cell-volume density. -/
def H1 : Prop := ∀ u v w : ℝ, Range u v w → Admissible u v w →
  ∃ P, IsPacking P ∧ density u v w = upperDensity P

/-- The unrestricted geometric comparison with the three-shear family. -/
def H2 : Prop := ∀ P, IsPacking P → ∃ u v w : ℝ,
  Range u v w ∧ Admissible u v w ∧ upperDensity P ≤ density u v w

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a379732.main := by
  intro realization comparison
  have r : Range (2/3) (2/3) (2/3) := by constructor <;> norm_num
  have h := (admissible_iff r).mpr (Or.inr (by norm_num))
  have eq := (density_equality r h).mpr ⟨rfl,rfl,rfl⟩
  refine ⟨?_, ?_⟩
  · change ∃ P, IsPacking P ∧ (207/208 : ℝ) = upperDensity P
    simpa only [eq] using realization _ _ _ r h
  · rintro ρ ⟨P,hP,rfl⟩
    obtain ⟨u,v,w,hr,ha,hle⟩ := comparison P hP
    exact hle.trans (density_bound hr ha)

end OMA.R_oeis_a379732_R1
