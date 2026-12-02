import OMAReductions.R_Erdos101_erdos_101_R38

/-! Four points on a line admit signed weights annihilating all quadratic polynomials.
Conversely the linear moments and their coordinate multiples force the last two points
onto the line through the first two. -/

open EuclideanGeometry
open scoped Classical

namespace Veronese101

private def moments (p q r s : ℝ²) (w x y z : ℝ) : Prop :=
  w + x + y + z = 0 ∧
  w*p 0 + x*q 0 + y*r 0 + z*s 0 = 0 ∧
  w*p 1 + x*q 1 + y*r 1 + z*s 1 = 0 ∧
  w*(p 0)^2 + x*(q 0)^2 + y*(r 0)^2 + z*(s 0)^2 = 0 ∧
  w*(p 0*p 1) + x*(q 0*q 1) + y*(r 0*r 1) + z*(s 0*s 1) = 0 ∧
  w*(p 1)^2 + x*(q 1)^2 + y*(r 1)^2 + z*(s 1)^2 = 0

private def minor (a b c : ℝ) := (b-a)*(c-a)*(c-b)

private lemma minor_ne {a b c : ℝ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    minor a b c ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hab.symm) (sub_ne_zero.mpr hac.symm))
    (sub_ne_zero.mpr hbc.symm)

private lemma minor_pos {a b c : ℝ} (hab : a < b) (hbc : b < c) : 0 < minor a b c := by
  exact mul_pos (mul_pos (sub_pos.mpr hab) (sub_pos.mpr (hab.trans hbc))) (sub_pos.mpr hbc)

private lemma line_moments (u v : ℝ²) (a b c d : ℝ) :
    moments (AffineMap.lineMap u v a) (AffineMap.lineMap u v b)
      (AffineMap.lineMap u v c) (AffineMap.lineMap u v d)
      (-(minor b c d)) (minor a c d) (-(minor a b d)) (minor a b c) := by
  unfold moments minor
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ring

private lemma origin_weights (p q r s : ℝ²) (hpq : p ≠ q) (hpr : p ≠ r) (hps : p ≠ s)
    (hqr : q ≠ r) (hqs : q ≠ s) (hrs : r ≠ s)
    (h : Collinear ℝ ({p,q,r,s} : Set ℝ²)) :
    ∃ w x y z : ℝ, w ≠ 0 ∧ x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ moments p q r s w x y z := by
  have he := h.affineSpan_eq_of_ne (p₁ := p) (p₂ := q) (by simp) (by simp) hpq
  have hm (t : ℝ²) (ht : t ∈ ({p,q,r,s} : Set ℝ²)) : t ∈ line[ℝ,p,q] := by
    rw [he]
    exact subset_affineSpan ℝ _ ht
  obtain ⟨c,hc⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hm r (by simp))
  obtain ⟨d,hd⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hm s (by simp))
  have h0c : (0 : ℝ) ≠ c := by rintro rfl; exact hpr (by simpa using hc)
  have h0d : (0 : ℝ) ≠ d := by rintro rfl; exact hps (by simpa using hd)
  have h1c : (1 : ℝ) ≠ c := by rintro rfl; exact hqr (by simpa using hc)
  have h1d : (1 : ℝ) ≠ d := by rintro rfl; exact hqs (by simpa using hd)
  have hcd : c ≠ d := by rintro rfl; exact hrs (hc.symm.trans hd)
  refine ⟨_,_,_,_,neg_ne_zero.mpr (minor_ne h1c h1d hcd), minor_ne h0c h0d hcd,
    neg_ne_zero.mpr (minor_ne zero_ne_one h0d h1d),minor_ne zero_ne_one h0c h1c,?_⟩
  simpa only [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, hc, hd] using
    line_moments p q 0 1 c d

private lemma plane_ext {x y : ℝ²} (h₀ : x 0 = y 0) (h₁ : x 1 = y 1) : x = y := by
  ext i
  fin_cases i
  · exact h₀
  · exact h₁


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





private lemma weights_collinear (p q r s : ℝ²) (hpq : p ≠ q) (hrs : r ≠ s)
    (w x y z : ℝ) (hy : y ≠ 0) (hz : z ≠ 0) (h : moments p q r s w x y z) :
    Collinear ℝ ({p,q,r,s} : Set ℝ²) := by
  obtain ⟨h0,hx,hy',hxx,hxy,hyy⟩ := h
  let a := q 1 - p 1
  let b := -(q 0 - p 0)
  let l (v : ℝ²) := a*(v 0-p 0) + b*(v 1-p 1)
  have hp : l p = 0 := by simp [l]
  have hq : l q = 0 := by dsimp [l,a,b]; ring
  have hL : w*l p+x*l q+y*l r+z*l s=0 := by
    dsimp only [l]
    linear_combination a*hx+b*hy'-(a*p 0+b*p 1)*h0
  have hX : w*p 0*l p+x*q 0*l q+y*r 0*l r+z*s 0*l s=0 := by
    dsimp only [l]
    linear_combination a*hxx+b*hxy-(a*p 0+b*p 1)*hx
  have hY : w*p 1*l p+x*q 1*l q+y*r 1*l r+z*s 1*l s=0 := by
    dsimp only [l]
    linear_combination a*hxy+b*hyy-(a*p 0+b*p 1)*hy'
  simp only [hp,hq,mul_zero,zero_add] at hL hX hY
  have hr : l r = 0 := by
    by_contra hn
    apply hrs
    apply plane_ext
    · have he : y*l r*(r 0-s 0) = 0 := by linear_combination hX-s 0*hL
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero hy hn))
    · have he : y*l r*(r 1-s 1) = 0 := by linear_combination hY-s 1*hL
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero hy hn))
  have hs : l s = 0 := (mul_eq_zero.mp (by simpa [hr] using hL : z * l s = 0)).resolve_left hz
  have ht := (normal_line p q hpq).2
  have hc := collinear_insert_insert_of_mem_affineSpan_pair ((ht r).mpr hr) ((ht s).mpr hs)
  convert hc using 1
  ext v
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private def signedSet (T : Finset ℝ²) (p q r s : ℝ²) (w x y z : ℝ) : Prop :=
  T = {p,q,r,s} ∧ w < 0 ∧ 0 < x ∧ y < 0 ∧ 0 < z ∧ moments p q r s w x y z

private lemma signed_line {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    ∃ (p q r s : ℝ²) (w x y z : ℝ), signedSet (S.filter (· ∈ L)) p q r s w x y z := by
  classical
  obtain ⟨u, _, v, _, huv, hline⟩ := hL.1
  let T := S.filter (· ∈ L)
  let f : ℝ → ℝ² := AffineMap.lineMap u v
  have hf : Function.Injective f := AffineMap.lineMap_injective ℝ huv
  have hall : ∀ z ∈ T, z ∈ Set.range f := by
    intro z hz
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mp
    rw [hline]
    exact (Finset.mem_filter.mp hz).2
  let V := T.preimage f hf.injOn
  have heq : T.filter (· ∈ Set.range f) = T := Finset.filter_true_of_mem hall
  have hcard : V.card = 4 := by
    rw [show V.card = _ from Finset.card_preimage T f hf.injOn, heq]
    exact OMA.R_Erdos101_erdos_101_R38.four_points hL
  let e := V.orderEmbOfFin hcard
  have him : Finset.univ.image (fun i : Fin 4 => f (e i)) = T := by
    change Finset.univ.image (f ∘ e) = T
    rw [← Finset.image_image, show Finset.univ.image e = V from V.image_orderEmbOfFin_univ hcard,
      Finset.image_preimage, heq]
  have hall4 : (Finset.univ : Finset (Fin 4)) = {0,1,2,3} := by decide
  rw [hall4] at him
  have h01 := e.strictMono (show (0 : Fin 4) < 1 by decide)
  have h12 := e.strictMono (show (1 : Fin 4) < 2 by decide)
  have h23 := e.strictMono (show (2 : Fin 4) < 3 by decide)
  refine ⟨f (e 0), f (e 1), f (e 2), f (e 3),_,_,_,_,?_,
    neg_lt_zero.mpr (minor_pos h12 h23),minor_pos (h01.trans h12) h23,
    neg_lt_zero.mpr (minor_pos h01 (h12.trans h23)),minor_pos h01 h12,
    line_moments u v (e 0) (e 1) (e 2) (e 3)⟩
  simpa using him.symm

end Veronese101

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R38.H1 := by
  classical
  constructor
  · intro p q r s hpq hpr hps hqr hqs hrs
    constructor
    · exact Veronese101.origin_weights p q r s hpq hpr hps hqr hqs hrs
    · rintro ⟨w,x,y,z,_,_,hy,hz,h⟩
      exact Veronese101.weights_collinear p q r s hpq hrs w x y z hy hz h
  · intro S B hB
    have h : ∀ L : AffineSubspace ℝ ℝ², ∃ (p q r s : ℝ²) (w x y z : ℝ),
        L ∈ B → Veronese101.signedSet (S.filter (· ∈ L)) p q r s w x y z := by
      intro L
      by_cases hL : L ∈ B
      · obtain ⟨p,q,r,s,w,x,y,z,ht⟩ := Veronese101.signed_line (hB L hL)
        exact ⟨p,q,r,s,w,x,y,z,fun _ => ht⟩
      · exact ⟨0,0,0,0,0,0,0,0,fun hl => (hL hl).elim⟩
    choose P Q R S' W X Y Z h using h
    exact ⟨P,Q,R,S',W,X,Y,Z,h⟩
