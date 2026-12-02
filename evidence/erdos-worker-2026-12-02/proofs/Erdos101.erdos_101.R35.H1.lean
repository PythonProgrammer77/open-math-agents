import OMAReductions.R_Erdos101_erdos_101_R35

/-! For a finite planar set, choose a center by avoiding finitely many forbidden coordinates.
For each determined line, use a perpendicular normal and its tangent coordinate. -/

open EuclideanGeometry
open scoped Classical

namespace RadialCoordinates101

private lemma plane_ext {x y : ℝ²} (h₀ : x 0 = y 0) (h₁ : x 1 = y 1) : x = y := by
  ext i
  fin_cases i
  · exact h₀
  · exact h₁

private lemma radial_origin (S : Finset ℝ²) : ∃ o : ℝ²,
    Set.InjOn (fun p : ℝ² => (p 0 - o 0)^2 + (p 1 - o 1)^2) (S : Set ℝ²) := by
  classical
  let pairs := S ×ˢ S
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (pairs.image (fun z => (z.1 0 + z.2 0) / 2))
  let f (z : ℝ² × ℝ²) := ((z.1 0 - x)^2 - (z.2 0 - x)^2 + (z.1 1)^2 - (z.2 1)^2) /
    (2 * (z.1 1 - z.2 1))
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (pairs.image f)
  refine ⟨!₂[x,y], ?_⟩
  intro p hp q hq he
  change (p 0 - x)^2 + (p 1 - y)^2 = (q 0 - x)^2 + (q 1 - y)^2 at he
  have hpq : (p,q) ∈ pairs := Finset.mem_product.mpr ⟨hp,hq⟩
  by_cases h : p 1 = q 1
  · apply plane_ext _ h
    rw [h, add_left_inj] at he
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he | he
    · linarith
    · exfalso
      exact hx (Finset.mem_image.mpr ⟨(p,q),hpq, by dsimp; linarith⟩)
  · exfalso
    apply hy
    refine Finset.mem_image.mpr ⟨(p,q),hpq,?_⟩
    dsimp [f]
    apply (div_eq_iff (mul_ne_zero (by norm_num) (sub_ne_zero.mpr h))).mpr
    nlinarith [he]

private lemma normal_line (p q : ℝ²) (hpq : p ≠ q) :
    let a := q 1 - p 1
    let b := -(q 0 - p 0)
    0 < a^2 + b^2 ∧ ∀ z : ℝ², z ∈ line[ℝ,p,q] ↔ a * (z 0 - p 0) + b * (z 1 - p 1) = 0 := by
  dsimp only
  have hpos : 0 < (q 1 - p 1)^2 + (-(q 0 - p 0))^2 := by
    by_cases h : q 0 = p 0
    · have h' : q 1 - p 1 ≠ 0 := fun he => hpq (plane_ext h.symm (sub_eq_zero.mp he).symm)
      exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h') (sq_nonneg _)
    · have h' : q 0 - p 0 ≠ 0 := sub_ne_zero.mpr h
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (neg_ne_zero.mpr h'))
  refine ⟨hpos, fun z => ?_⟩
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
      PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · intro hz
    by_cases h : q 0 - p 0 = 0
    · have h' : q 1 - p 1 ≠ 0 := fun he => hpq
        (plane_ext (sub_eq_zero.mp h).symm (sub_eq_zero.mp he).symm)
      have hx : z 0 = p 0 := by
        rw [h, neg_zero, zero_mul, add_zero] at hz
        exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left h')
      refine ⟨(z 1 - p 1)/(q 1 - p 1), plane_ext ?_ ?_⟩
      · simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, h, hx]
      · simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, h']
    · refine ⟨(z 0 - p 0)/(q 0 - p 0), plane_ext ?_ ?_⟩
      · simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, h]
      · simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
          PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [h]
        linear_combination hz



private def coordinates (o : ℝ²) (L : AffineSubspace ℝ ℝ²) (a b c : ℝ) : Prop :=
  0 < a^2 + b^2 ∧
    (∀ z : ℝ², z ∈ L ↔ a * (z 0 - o 0) + b * (z 1 - o 1) = c) ∧
    Set.InjOn (fun z : ℝ² => b * (z 0 - o 0) - a * (z 1 - o 1)) (L : Set ℝ²) ∧
    ∀ z ∈ L, (a^2 + b^2) * ((z 0 - o 0)^2 + (z 1 - o 1)^2) =
      c^2 + (b * (z 0 - o 0) - a * (z 1 - o 1))^2

private lemma line_data (o : ℝ²) {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    ∃ a b c : ℝ, coordinates o L a b c := by
  obtain ⟨p, _, q, _, hpq, rfl⟩ := hL.1
  let a := q 1 - p 1
  let b := -(q 0 - p 0)
  let c := a * (p 0 - o 0) + b * (p 1 - o 1)
  obtain ⟨hpos, hn⟩ := normal_line p q hpq
  have ht (z : ℝ²) : z ∈ line[ℝ,p,q] ↔ a * (z 0 - o 0) + b * (z 1 - o 1) = c := by
    rw [hn]
    change a * (z 0 - p 0) + b * (z 1 - p 1) = 0 ↔ _
    dsimp only [c]
    constructor <;> intro h <;> linear_combination h
  refine ⟨a,b,c,hpos,ht,?_,?_⟩
  · intro x hx y hy hxy
    have he := (ht x).mp hx |>.trans ((ht y).mp hy).symm
    have h₀ : (a^2+b^2) * (x 0 - y 0) = 0 := by
      linear_combination a * he + b * hxy
    have h₁ : (a^2+b^2) * (x 1 - y 1) = 0 := by
      linear_combination b * he - a * hxy
    exact plane_ext (sub_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_left hpos.ne'))
      (sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_left hpos.ne'))
  · intro z hz
    rw [← (ht z).mp hz]
    ring

end RadialCoordinates101

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R35.H1 := by
  classical
  intro S B hB
  obtain ⟨o, ho⟩ := RadialCoordinates101.radial_origin S
  have h : ∀ L : AffineSubspace ℝ ℝ², ∃ a b c : ℝ, L ∈ B → RadialCoordinates101.coordinates o L a b c := by
    intro L
    by_cases hL : L ∈ B
    · obtain ⟨a,b,c,h⟩ := RadialCoordinates101.line_data o (hB L hL)
      exact ⟨a,b,c,fun _ => h⟩
    · exact ⟨0,0,0,fun hl => (hL hl).elim⟩
  choose A D C h using h
  exact ⟨o,A,D,C,ho,h⟩
