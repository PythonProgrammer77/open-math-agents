import OMAReductions.R_Erdos100_erdos_100_variants_strong_R4

-- Step Erdos100.erdos_100.variants.strong.R4.H1
-- Credit: @PythonProgrammer77

/-
# An arbitrary separated planar set containing a unit segment

No hypothesis on the number of distinct distances is needed.
A unit segment forces a cover by its line and its perpendicular
bisector. In a noncollinear example each axis away from the two
endpoints has spacing at least two. A distant point on the bisector
also empties a central interval on the first axis. Compressing this
interval recovers the additive constant in the diameter bound.
-/
namespace UnitCross
open scoped EuclideanGeometry
open Metric Finset
open Erdos100

lemma interval {α : Type*} (S : Finset α) (f : α → ℝ) {r : ℝ} (_hr : 0 < r)
    (sep : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → r ≤ |f p - f q|)
    (l u : ℝ) (hu : l ≤ u+r) (inside : ∀ p ∈ S, l ≤ f p ∧ f p ≤ u) :
    r * S.card ≤ u-l+r := by
  classical
  induction S using Finset.strongInductionOn generalizing l with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|ne
    · subst S; simp only [card_empty,Nat.cast_zero,mul_zero]; linarith
    obtain ⟨p,hp,hmin⟩ := S.exists_min_image f ne
    have sub := erase_ssubset hp
    have hstep := ih (S.erase p) sub
      (fun x hx y hy hxy => sep x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) hxy)
      (f p+r) (by linarith [(inside p hp).2]) (by
        intro q hq
        obtain ⟨ne',hqs⟩ := mem_erase.mp hq
        have hs := sep q hqs p hp ne'
        rw [abs_of_nonneg (sub_nonneg.mpr (hmin q hqs))] at hs
        exact ⟨by linarith,(inside q hqs).2⟩)
    rw [card_erase_of_mem hp, Nat.cast_sub (card_pos.mpr ne), Nat.cast_one] at hstep
    linarith [(inside p hp).1]

lemma pack {α : Type*} (S : Finset α) (f : α → ℝ) {r B : ℝ} (hr : 0 < r) (hb : 0 ≤ B)
    (sep : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → r ≤ |f p - f q|)
    (span : ∀ p ∈ S, ∀ q ∈ S, |f p - f q| ≤ B) :
    r * S.card ≤ B+r := by
  rcases S.eq_empty_or_nonempty with he|ne
  · subst S; simp only [card_empty,Nat.cast_zero,mul_zero]; linarith
  obtain ⟨p,hp,hmin⟩ := S.exists_min_image f ne
  have hi := interval S f hr sep (f p) (f p+B) (by linarith) (by
    intro q hq
    exact ⟨hmin q hq,by linarith [(abs_le.mp (span q hq p hp)).2]⟩)
  linarith

lemma sqdist (p q : ℝ²) :
    dist p q ^ 2 = (p 0-q 0)^2 + (p 1-q 1)^2 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
    sq_abs, sq_abs, Real.sq_sqrt (by positivity)]

lemma axes (a b : ℝ²) (hab : dist a b = 1) :
    ∃ X Y : ℝ² → ℝ, X a = -(1/2) ∧ X b = 1/2 ∧ Y a = 0 ∧ Y b = 0 ∧
      ∀ p q, dist p q ^ 2 = (X p-X q)^2 + (Y p-Y q)^2 := by
  have norm := sqdist a b
  rw [hab] at norm
  refine ⟨fun p => (p 0-a 0)*(b 0-a 0)+(p 1-a 1)*(b 1-a 1)-1/2,
    fun p => (p 0-a 0)*(b 1-a 1)-(p 1-a 1)*(b 0-a 0), ?_, ?_, ?_, ?_, ?_⟩
  · ring
  · linarith only [norm]
  · ring
  · ring
  · intro p q
    rw [sqdist]
    linear_combination ((p 0-q 0)^2+(p 1-q 1)^2) * norm

lemma unit_axis {x y u v : ℝ} (hu : u^2 = (x+1/2)^2+y^2)
    (hv : v^2 = (x-1/2)^2+y^2) (un : 0 ≤ u) (vn : 0 ≤ v)
    (h : u = v ∨ 1 ≤ |u-v|) : x = 0 ∨ y = 0 := by
  rcases h with eq|sep
  · left; rw [eq] at hu; linarith
  right
  rcases le_abs.mp sep with h1|h1
  · have hh : v ≤ x-1/2 := by nlinarith [sq_le_sq₀ (by linarith : 0 ≤ v+1) un |>.mpr (by linarith)]
    have hs := (sq_le_sq₀ vn (by linarith : 0 ≤ x-1/2)).mpr hh
    nlinarith
  · have hh : u ≤ -x-1/2 := by nlinarith [sq_le_sq₀ (by linarith : 0 ≤ u+1) vn |>.mpr (by linarith)]
    have hs := (sq_le_sq₀ un (by linarith : 0 ≤ -x-1/2)).mpr hh
    nlinarith

lemma positive_gap {A : Finset ℝ²} (s : DistancesSeparated A)
    {p q : ℝ²} (hp : p ∈ A) (hq : q ∈ A) (ne : p ≠ q) : 1 ≤ dist p q := by
  have h := s p q p p hp hq hp hp (by rw [dist_self]; exact dist_ne_zero.mpr ne)
  simpa only [dist_self,sub_zero,abs_of_nonneg dist_nonneg] using h

lemma axis_gap {x y u v b : ℝ} (hb : 0 < b)
    (hx : 1/2 < |x|) (hy : 1/2 < |y|)
    (hu : u^2 = x^2+b) (hv : v^2 = y^2+b) (un : 0 ≤ u) (vn : 0 ≤ v)
    (h : u = v ∨ 1 ≤ |u-v|) (eq : |x-y| = 1) : False := by
  have xu : |x| < u := (sq_lt_sq₀ (abs_nonneg _) un).mp (by rw [sq_abs]; linarith)
  have yv : |y| < v := (sq_lt_sq₀ (abs_nonneg _) vn).mp (by rw [sq_abs]; linarith)
  rcases h with e|big
  · rw [e] at hu
    have hsq : x^2 = y^2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with he|he
    · rw [he,sub_self,abs_zero] at eq; linarith
    · rw [he,show -y-y=(-2)*y by ring,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)] at eq
      linarith
  · have prod : |u-v| *(u+v) = |x+y| := by
      rw [← abs_of_nonneg (show 0 ≤ u+v by linarith),← abs_mul,
        show (u-v)*(u+v)=(x-y)*(x+y) by linarith, abs_mul,eq,one_mul]
    have low := mul_le_mul_of_nonneg_right big (show 0 ≤ u+v by linarith)
    linarith [abs_add_le x y]

lemma spread {A : Finset ℝ²} (s : DistancesSeparated A)
    {a b : ℝ²} (ha : a ∈ A) (hb : b ∈ A) (hab : dist a b = 1)
    {w : ℝ²} (hw : w ∈ A) {c : ℝ} (hc : 0 < c)
    {p q : ℝ²} (hp : p ∈ A) (hq : q ∈ A) (ne : p ≠ q)
    {x y : ℝ} (hx : 1/2 < |x|) (hy : 1/2 < |y|)
    (d : dist p q = |x-y|) (dp : dist p w ^ 2 = x^2+c) (dq : dist q w ^ 2 = y^2+c) :
    2 ≤ |x-y| := by
  have hne : dist p q ≠ dist a b := by
    rw [hab,d]
    exact axis_gap hc hx hy dp dq dist_nonneg dist_nonneg
      (or_iff_not_imp_left.mpr (s p w q w hp hw hq hw))
  have hh := s p q a b hp hq ha hb hne
  rw [hab, abs_of_nonneg (sub_nonneg.mpr (positive_gap s hp hq ne)),d] at hh
  linarith

noncomputable def shift (x : ℝ) : ℝ := if 0 ≤ x then x-3 else x+3

lemma shift_span {x y d : ℝ}
    (hx : 6 ≤ |x|) (hy : 6 ≤ |y|) (bx : |x| ≤ d) (by' : |y| ≤ d)
    (span : |x-y| ≤ d) :
    |shift x - shift y| ≤ d-6 := by
  simp only [abs_le] at bx by' span ⊢
  rw [le_abs] at hx hy
  unfold shift
  split_ifs <;> rcases hx with h|h <;> rcases hy with k|k <;> constructor <;> linarith

lemma shift_sep {x y : ℝ} (hx : 6 ≤ |x|) (hy : 6 ≤ |y|) (s : 2 ≤ |x-y|) :
    2 ≤ |shift x - shift y| := by
  rw [le_abs] at hx hy s ⊢
  unfold shift
  split_ifs <;> rcases hx with h|h <;> rcases hy with k|k <;> first | contradiction | grind

lemma central_gap {u v x : ℝ} (hx : 1/2 < |x|)
    (hv : 18 ≤ v) (hu : u^2 = x^2+v^2-1/4)
    (un : 0 ≤ u) (s : u = v ∨ 1 ≤ |u-v|) : 6 ≤ |x| := by
  have xx := (sq_lt_sq₀ (by norm_num : (0:ℝ) ≤ 1/2) (abs_nonneg x)).mpr hx
  rw [sq_abs] at xx
  have gt : v < u := (sq_lt_sq₀ (by linarith) un).mp (by linarith)
  have le : v+1 ≤ u := by
    rcases s with e|e
    · linarith
    rw [abs_of_pos (by linarith : 0 < u-v)] at e
    linarith
  apply (sq_le_sq₀ (by norm_num) (abs_nonneg x)).mp
  rw [sq_abs]
  nlinarith [(sq_le_sq₀ (by linarith : 0 ≤ v+1) un).mpr le]

set_option maxHeartbeats 1800000 in
theorem unit_bound {A : Finset ℝ²} (size : 77 ≤ A.card)
    (s : DistancesSeparated A) {a b : ℝ²} (ha : a ∈ A) (hb : b ∈ A)
    (ab : dist a b = 1) : (A.card : ℝ)-1 ≤ diam (A : Set ℝ²) := by
  classical
  let D := diam (A : Set ℝ²)
  have top (p : ℝ²) (hp : p ∈ A) (q : ℝ²) (hq : q ∈ A) : dist p q ≤ D :=
    dist_le_diam_of_mem A.finite_toSet.isBounded hp hq
  have dpos : 0 ≤ D := diam_nonneg
  obtain ⟨X,Y,xa,xb,ya,yb,e⟩ := axes a b ab
  let V := A.filter (fun p => X p = 0)
  let H := A.filter (fun p => ¬X p = 0)
  have count : (V.card : ℝ) + H.card = A.card := by
    exact_mod_cast card_filter_add_card_filter_not (s:=A) (fun p => X p = 0)
  have mh (p : ℝ²) (hp : p ∈ H) : p ∈ A := (mem_filter.mp hp).1
  have mv (p : ℝ²) (hp : p ∈ V) : p ∈ A := (mem_filter.mp hp).1
  have xv (p : ℝ²) (hp : p ∈ V) : X p = 0 := (mem_filter.mp hp).2
  have yh (p : ℝ²) (hp : p ∈ H) : Y p = 0 := by
    have h := e p a
    have k := e p b
    rw [xa,ya,sub_zero,sub_neg_eq_add] at h
    rw [xb,yb,sub_zero] at k
    exact (unit_axis h k dist_nonneg dist_nonneg
      (or_iff_not_imp_left.mpr (s p a p b (mh p hp) ha (mh p hp) hb))).resolve_left
        (mem_filter.mp hp).2
  have dh (p : ℝ²) (hp : p ∈ H) (q : ℝ²) (hq : q ∈ H) :
      dist p q = |X p - X q| := by
    apply (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp
    rw [e,yh p hp,yh q hq,sq_abs]; ring
  have dv (p : ℝ²) (hp : p ∈ V) (q : ℝ²) (hq : q ∈ V) :
      dist p q = |Y p - Y q| := by
    apply (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp
    rw [e,xv p hp,xv q hq,sq_abs]; ring
  have sh (p : ℝ²) (hp : p ∈ H) (q : ℝ²) (hq : q ∈ H) : |X p-X q| ≤ D :=
    (dh p hp q hq).symm.trans_le (top p (mh p hp) q (mh q hq))
  have sv (p : ℝ²) (hp : p ∈ V) (q : ℝ²) (hq : q ∈ V) : |Y p-Y q| ≤ D :=
    (dv p hp q hq).symm.trans_le (top p (mv p hp) q (mv q hq))
  change (A.card : ℝ)-1 ≤ D
  rcases V.eq_empty_or_nonempty with empty|nonempty
  · have line := pack H X (r:=1) (by norm_num) dpos (by
      intro p hp q hq ne
      rw [← dh p hp q hq]
      exact positive_gap s (mh p hp) (mh q hq) ne) sh
    rw [empty,card_empty,Nat.cast_zero] at count
    linarith
  have ah : a ∈ H := mem_filter.mpr ⟨ha, by rw [xa]; norm_num⟩
  have bh : b ∈ H := mem_filter.mpr ⟨hb, by rw [xb]; norm_num⟩
  have ane : a ≠ b := by intro he; rw [he,dist_self] at ab; norm_num at ab
  let T := (H.erase a).erase b
  have ct : (T.card : ℝ)+2 = H.card := by
    have hb' := mem_erase.mpr ⟨ane.symm,bh⟩
    have ka := card_erase_add_one ah
    have kb := card_erase_add_one hb'
    have cc : T.card + 2 = H.card := by unfold T; omega
    exact_mod_cast cc
  have mt (p : ℝ²) (hp : p ∈ T) : p ∈ H := mem_of_mem_erase (mem_of_mem_erase hp)
  have xt (p : ℝ²) (hp : p ∈ T) : 1/2 < |X p| := by
    have h1 := positive_gap s (mh p (mt p hp)) ha (mem_erase.mp (mem_of_mem_erase hp)).1
    have h2 := positive_gap s (mh p (mt p hp)) hb (mem_erase.mp hp).1
    rw [dh p (mt p hp) a ah,xa,le_abs] at h1
    rw [dh p (mt p hp) b bh,xb,le_abs] at h2
    have hn := (mem_filter.mp (mt p hp)).2
    rw [lt_abs]
    grind
  have va (p : ℝ²) (hp : p ∈ V) : dist p a ^ 2 = (Y p)^2 + 1/4 := by
    rw [e,xv p hp,xa,ya]; ring
  have yv (p : ℝ²) (hp : p ∈ V) : 1/2 < |Y p| := by
    have h1 := positive_gap s (mv p hp) ha (by
      intro h; have := xv p hp; rw [h,xa] at this; norm_num at this)
    apply (sq_lt_sq₀ (by norm_num) (abs_nonneg _)).mp
    rw [sq_abs]
    nlinarith [va p hp]
  have vg (p : ℝ²) (hp : p ∈ V) (q : ℝ²) (hq : q ∈ V) (ne : p ≠ q) :
      2 ≤ |Y p - Y q| :=
    spread s ha hb ab ha (c:=1/4) (by norm_num) (mv p hp) (mv q hq) ne
      (yv p hp) (yv q hq) (dv p hp q hq) (va p hp) (va q hq)
  have vb := pack V Y (by norm_num : (0:ℝ)<2) dpos vg sv
  have cross (p : ℝ²) (hp : p ∈ T) (w : ℝ²) (hw : w ∈ V) :
      dist p w ^ 2 = X p^2+Y w^2 := by
    rw [e,yh p (mt p hp),xv w hw]; ring
  obtain ⟨w,hw⟩ := nonempty
  have wc : 0 < Y w ^ 2 := by
    have ww := yv w hw
    rw [lt_abs] at ww
    rcases ww with h|h <;> nlinarith
  have tg (p : ℝ²) (hp : p ∈ T) (q : ℝ²) (hq : q ∈ T) (ne : p ≠ q) :
      2 ≤ |X p-X q| :=
    spread s ha hb ab (mv w hw) wc (mh p (mt p hp)) (mh q (mt q hq)) ne
      (xt p hp) (xt q hq) (dh p (mt p hp) q (mt q hq)) (cross p hp w hw) (cross q hq w hw)
  by_cases far : ∃ z ∈ V, 18 ≤ dist z a
  · obtain ⟨z,hz,hfar⟩ := far
    have dz := top z (mv z hz) a ha
    have gap (p : ℝ²) (hp : p ∈ T) : 6 ≤ |X p| := by
      apply central_gap (xt p hp) hfar (u:=dist p z) _ dist_nonneg
      · exact or_iff_not_imp_left.mpr (s p z z a (mh p (mt p hp)) (mv z hz) (mv z hz) ha)
      · linarith [cross p hp z hz,va z hz]
    have upper (p : ℝ²) (hp : p ∈ T) : |X p| ≤ D := by
      have lo := abs_le.mp (sh p (mt p hp) a ah)
      have hi := abs_le.mp (sh p (mt p hp) b bh)
      rw [xa] at lo
      rw [xb] at hi
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    have cut := pack T (fun p => shift (X p)) (by norm_num : (0:ℝ)<2)
      (by linarith : 0 ≤ D-6)
      (fun p hp q hq ne => shift_sep (gap p hp) (gap q hq) (tg p hp q hq ne))
      (fun p hp q hq => shift_span (gap p hp) (gap q hq) (upper p hp) (upper q hq)
        (sh p (mt p hp) q (mt q hq)))
    linarith
  · push Not at far
    have short := pack V Y (by norm_num : (0:ℝ)<2) (by norm_num : (0:ℝ) ≤ 36) vg (by
      intro p hp q hq
      rw [← dv p hp q hq]
      have htri := dist_triangle p a q
      rw [dist_comm a q] at htri
      linarith [far p hp,far q hq])
    have tb := pack T X (by norm_num : (0:ℝ)<2) dpos tg
      (fun p hp q hq => sh p (mt p hp) q (mt q hq))
    have sz : (77 : ℝ) ≤ A.card := by exact_mod_cast size
    linarith

/-- Scaling gives the sharp bound whenever the shortest distance is
no greater than the smallest gap between distinct positive distances. -/
theorem scaled_bound {A : Finset ℝ²} (size : 77 ≤ A.card)
    {a b : ℝ²} (ha : a ∈ A) (hb : b ∈ A)
    {r : ℝ} (hr : 0 < r) (edge : dist a b = r)
    (shortest : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → r ≤ dist p q)
    (gaps : ∀ p ∈ A, ∀ q ∈ A, ∀ u ∈ A, ∀ v ∈ A, p ≠ q → u ≠ v →
      dist p q ≠ dist u v → r ≤ |dist p q - dist u v|) :
    r * ((A.card : ℝ)-1) ≤ diam (A : Set ℝ²) := by
  classical
  let f := fun p : ℝ² => r⁻¹ • p
  let B := A.image f
  have df (p q : ℝ²) : dist (f p) (f q) = r⁻¹ * dist p q := by
    simp only [f,dist_smul₀,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
  have inj : Function.Injective f := by
    intro p q h
    have e := df p q
    rw [h,dist_self] at e
    exact dist_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left (inv_ne_zero hr.ne'))
  have card : B.card=A.card := card_image_of_injective A inj
  have sep : DistancesSeparated B := by
    intro p q u v hp hq hu hv ne
    obtain ⟨p',hp',rfl⟩ := mem_image.mp hp
    obtain ⟨q',hq',rfl⟩ := mem_image.mp hq
    obtain ⟨u',hu',rfl⟩ := mem_image.mp hu
    obtain ⟨v',hv',rfl⟩ := mem_image.mp hv
    rw [df,df] at ne ⊢
    rw [← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr hr)]
    apply (le_inv_mul_iff₀ hr).mpr
    rw [mul_one]
    have neq : dist p' q' ≠ dist u' v' := fun h => ne (by rw [h])
    by_cases ep : p'=q'
    · have nu : u' ≠ v' := by intro h; apply neq; rw [ep,h,dist_self,dist_self]
      rw [ep,dist_self,zero_sub,abs_neg,abs_of_nonneg dist_nonneg]
      exact shortest u' hu' v' hv' nu
    by_cases eu : u'=v'
    · rw [eu,dist_self,sub_zero,abs_of_nonneg dist_nonneg]
      exact shortest p' hp' q' hq' ep
    exact gaps p' hp' q' hq' u' hu' v' hv' ep eu neq
  have unit : dist (f a) (f b) = 1 := by rw [df,edge,inv_mul_cancel₀ hr.ne']
  have lo := unit_bound (A:=B) (by omega) sep (mem_image_of_mem f ha) (mem_image_of_mem f hb) unit
  rw [card] at lo
  apply (le_inv_mul_iff₀ hr).mp
  refine lo.trans (diam_le_of_forall_dist_le (mul_nonneg (inv_nonneg.mpr hr.le) diam_nonneg) ?_)
  intro p hp q hq
  obtain ⟨p',hp',rfl⟩ := mem_image.mp hp
  obtain ⟨q',hq',rfl⟩ := mem_image.mp hq
  rw [df]
  exact mul_le_mul_of_nonneg_left
    (dist_le_diam_of_mem A.finite_toSet.isBounded hp' hq') (inv_nonneg.mpr hr.le)

end UnitCross

theorem OMA.solution : OMA.R_Erdos100_erdos_100_variants_strong_R4.H1 := by
  filter_upwards [Filter.eventually_ge_atTop 77] with n hn
  intro A hcard hsep _ hunit
  obtain ⟨a,ha,b,hb,_,hab⟩ := hunit
  subst n
  exact UnitCross.unit_bound hn hsep ha hb hab.symm
