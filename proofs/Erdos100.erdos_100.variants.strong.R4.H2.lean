import OMAReductions.R_Erdos100_erdos_100_variants_strong_R4

-- Step Erdos100.erdos_100.variants.strong.R4.H2
-- Credit: @PythonProgrammer77

/-!
# Strong Erdős 100 for a polynomially growing spectrum deficit

For n ≥ r^4000000, r ≥ 100 and k+r ≥ n, power_deficit gives D ≥ n−1. Here k
counts distinct positive distances. The requested step uses r=100.

Rank increments yield a large subset in a strip of width O(√n). Congruent
triangles yield many rigid motions. The circle argument eliminates large
rotations. Two translations with nearby horizontal components give a bounded
segment repeated at a positive proportion of points. Applying the rank
argument at both ends of a long segment of starts gives a strip containing
almost every point, in a quantitative sense. Pairs of distances in two
opposite directions force approximate periods. Growth of projected sums
of a noncollinear set contradicts the number of these periods.

The polynomial row estimate removes from each row the points without two
sufficiently distant witnesses to their right. Among remaining points a
short projected gap forces a large vertical separation, so a long sparse
interval pays for the gap. No claim that k ≥ n−1 is used.
-/

namespace E100Fixed
open scoped EuclideanGeometry RealInnerProductSpace
open Metric Finset Erdos100

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/330512 (@PythonProgrammer77)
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

lemma positive_gap {A : Finset ℝ²} (s : DistancesSeparated A)
    {p q : ℝ²} (hp : p ∈ A) (hq : q ∈ A) (ne : p ≠ q) : 1 ≤ dist p q := by
  have h := s p q p p hp hq hp hp (by rw [dist_self]; exact dist_ne_zero.mpr ne)
  simpa only [dist_self,sub_zero,abs_of_nonneg dist_nonneg] using h

lemma coords {A S : Finset ℝ²} (ncol : ¬ Collinear ℝ (A : Set ℝ²))
    (col : Collinear ℝ (S : Set ℝ²)) (hs : 1 < S.card) :
    ∃ w ∈ A, ∃ X : ℝ² → ℝ, ∃ c : ℝ, 0 < c ∧
    (∀ p ∈ S, dist p w ^ 2 = X p ^ 2+c) ∧
    (∀ p ∈ S, ∀ q ∈ S, dist p q = |X p-X q|) := by
  classical
  obtain ⟨z,v,hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp col
  have vn : v ≠ 0 := by
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp hs
    obtain ⟨t,ht⟩ := hv x hx
    obtain ⟨u,hu⟩ := hv y hy
    intro vz
    exact ne (by rw [ht,hu,vz,smul_zero,smul_zero])
  let e := ‖v‖⁻¹ • v
  have en : ‖e‖ = 1 := by
    rw [show e = _ from rfl, norm_smul, Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr vn)
  have cover : ∀ p ∈ S, ∃ t : ℝ, p=t • e+z := by
    intro p hp
    obtain ⟨t,ht⟩ := hv p hp
    refine ⟨t*‖v‖,?_⟩
    rw [ht,vadd_eq_add,show e=‖v‖⁻¹ • v from rfl,smul_smul,mul_assoc,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr vn),mul_one]
  choose! f hf using cover
  obtain ⟨w,hw,out⟩ : ∃ w ∈ A, ∀ t : ℝ, w ≠ t • e+z := by
    by_contra! bad
    apply ncol
    exact (collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨z,e,bad⟩
  let u := w-z
  let r : ℝ := ⟪e,u⟫
  have cp : 0 < ‖u‖^2-r^2 := by
    have ne : r • e - u ≠ 0 := by
      intro h
      have he : r • e = w-z := sub_eq_zero.mp h
      exact out r (by rw [he]; abel)
    have h := sq_pos_of_pos (norm_pos_iff.mpr ne)
    rw [norm_sub_sq_real,real_inner_smul_left,norm_smul,Real.norm_eq_abs,en,mul_one,sq_abs] at h
    dsimp [r] at h ⊢
    linarith
  refine ⟨w,hw,fun p => f p-r, ‖u‖^2-r^2,cp,?_,?_⟩
  · intro p hp
    rw [dist_eq_norm,show p-w=f p • e-u by unfold u; nth_rw 1 [hf p hp]; abel,
      norm_sub_sq_real,real_inner_smul_left,norm_smul,Real.norm_eq_abs,en,mul_one,sq_abs]
    dsimp [r]; ring
  · intro p hp q hq
    have diff : p-q=(f p-f q) • e := by
      rw [sub_smul]
      linear_combination (norm := abel) (hf p hp) - (hf q hq)
    rw [dist_eq_norm,diff,norm_smul,Real.norm_eq_abs,en,mul_one]
    congr 1
    ring

lemma contraction {x y a b c : ℝ} (hc : 0 < c)
    (ha : a^2=x^2+c) (hb : b^2=y^2+c) (an : 0 ≤ a) (bn : 0 ≤ b)
    (h : 0 < |x-y|) : |a-b| < |x-y| := by
  have ax := (sq_lt_sq₀ (abs_nonneg x) an).mp (by rw [sq_abs]; linarith)
  have by' := (sq_lt_sq₀ (abs_nonneg y) bn).mp (by rw [sq_abs]; linarith)
  have hs : |x+y| < a+b := (abs_add_le x y).trans_lt (by linarith)
  apply lt_of_mul_lt_mul_right _ (by linarith : 0 ≤ a+b)
  have eq : |a-b| * (a+b) = |x-y| * |x+y| := by
    rw [← abs_of_nonneg (show 0 ≤ a+b by linarith),← abs_mul,← abs_mul]
    congr 1
    linarith
  rw [eq]
  exact mul_lt_mul_of_pos_left hs h

lemma abs_inj {x y : ℝ} (h : x^2=y^2) (same : x < 0 ↔ y < 0) : x=y := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e | e
  · exact e
  · grind


lemma widening {x y : ℝ} (s : 1 ≤ |x-y|) (same : (x < 0 ↔ y < 0) → 2 ≤ |x-y|) :
    let f := fun t : ℝ => if t < 0 then t-1/2 else t+1/2
    2 ≤ |f x - f y| ∧ |f x - f y| ≤ |x-y|+1 := by
  intro f
  unfold f
  split_ifs <;> rw [le_abs,abs_le] <;> grind

lemma finite_spectrum (A : Finset ℝ²) :
    {d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q}.Finite := by
  apply ((A.finite_toSet.prod A.finite_toSet).image (fun z => dist z.1 z.2)).subset
  rintro d ⟨p,hp,q,hq,_,rfl⟩
  exact ⟨(p,q),⟨hp,hq⟩,rfl⟩

set_option maxHeartbeats 1400000 in
theorem line_bound {A S : Finset ℝ²} (sub : S ⊆ A) (s : DistancesSeparated A)
    (ncol : ¬ Collinear ℝ (A : Set ℝ²)) (col : Collinear ℝ (S : Set ℝ²)) :
    6*(S.card : ℝ) ≤ diam (A : Set ℝ²) +
      4*({d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q}.ncard : ℝ)+7 := by
  classical
  let D := diam (A : Set ℝ²)
  have dpos : 0 ≤ D := diam_nonneg
  let E := {d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q}
  change 6*(S.card : ℝ) ≤ D+4*(E.ncard : ℝ)+7
  by_cases hs : 1 < S.card
  case neg =>
    have lim : (S.card : ℝ) ≤ 1 := by exact_mod_cast le_of_not_gt hs
    linarith [Nat.cast_nonneg (α:=ℝ) E.ncard]
  obtain ⟨w,hw,X,c,hc,sq,line⟩ := coords ncol col hs
  have xi (p : ℝ²) (hp : p ∈ S) (q : ℝ²) (hq : q ∈ S) (eq : X p=X q) : p=q := by
    exact dist_eq_zero.mp (by rw [line p hp q hq,eq,sub_self,abs_zero])
  let f := fun p => dist p w
  obtain ⟨e,he,emin⟩ := S.exists_min_image X (card_pos.mp (by omega))
  let g := fun p => dist p e
  have ge (p : ℝ²) (hp : p ∈ S) : g p = X p-X e := by
    exact (line p hp e he).trans (abs_of_nonneg (sub_nonneg.mpr (emin p hp)))
  let F := S.image g
  have fsize : F.card = S.card := by
    apply card_image_of_injOn
    intro p hp q hq eq
    rw [ge p hp,ge q hq] at eq
    exact xi p hp q hq (by linarith)
  let G := S.filter (fun p => f p ∈ F)
  let T := S.filter (fun p => f p ∉ F)
  have counts : G.card + T.card = S.card := card_filter_add_card_filter_not _
  have inj (p : ℝ²) (hp : p ∈ S) (q : ℝ²) (hq : q ∈ S)
      (h : f p=f q) (sides : X p < 0 ↔ X q < 0) : p=q := by
    have hh := sq p hp
    unfold f at h
    rw [h,sq q hq] at hh
    exact xi p hp q hq (abs_inj (by linarith) sides)
  let B := T.image f
  have cb : T.card ≤ B.card*2 := by
    let code := fun p => (f p,decide (X p < 0))
    have into : Set.MapsTo code (T : Set ℝ²) (↑(B ×ˢ (univ : Finset Bool))) := by
      intro p hp
      exact mem_product.mpr ⟨mem_image_of_mem _ hp,mem_univ _⟩
    have one : Set.InjOn code (T : Set ℝ²) := by
      intro p hp q hq eq
      change (f p,decide (X p < 0)) = (f q,decide (X q < 0)) at eq
      simp only [Prod.mk.injEq,decide_eq_decide] at eq
      exact inj p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 eq.1 eq.2
    simpa using card_le_card_of_injOn code into one
  have dis : Disjoint F B := by
    rw [Finset.disjoint_left]
    intro r hr hB
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hB
    exact (mem_filter.mp hp).2 hr
  have union : F ∪ B ⊆ insert (0:ℝ) (finite_spectrum A).toFinset := by
    have add (p : ℝ²) (hp : p ∈ A) (q : ℝ²) (hq : q ∈ A) :
        dist p q ∈ insert (0:ℝ) (finite_spectrum A).toFinset := by
      by_cases same : p=q
      · rw [same,dist_self]; exact mem_insert_self _ _
      apply mem_insert_of_mem
      rw [Set.Finite.mem_toFinset]
      exact ⟨p,hp,q,hq,same,rfl⟩
    intro r hr
    rcases mem_union.mp hr with a|b
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp a
      exact add p (sub hp) e (sub he)
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp b
      exact add p (sub (mem_filter.mp hp).1) w hw
  have budget : S.card+B.card ≤ E.ncard+1 := by
    have h := (card_le_card union).trans (card_insert_le _ _)
    rw [card_union_of_disjoint dis,fsize] at h
    rw [Set.ncard_eq_toFinset_card E (finite_spectrum A)]
    exact h
  have missing : (T.card : ℝ)+2*S.card ≤ 2*(E.ncard : ℝ)+2 := by
    exact_mod_cast (show T.card + 2*S.card ≤ 2*E.ncard+2 by omega)
  have coordinate (p : ℝ²) (hp : p ∈ G) (q : ℝ²) (hq : q ∈ G) :
      ∃ x ∈ A, ∃ y ∈ A, dist x y = |f p-f q| := by
    obtain ⟨x,hx,ex⟩ := mem_image.mp (mem_filter.mp hp).2
    obtain ⟨y,hy,ey⟩ := mem_image.mp (mem_filter.mp hq).2
    exact ⟨x,sub hx,y,sub hy,by rw [line x hx y hy,← ex,← ey,ge x hx,ge y hy]; ring_nf⟩
  let W := fun p => if X p < 0 then X p-1/2 else X p+1/2
  have pair (p : ℝ²) (hp : p ∈ G) (q : ℝ²) (hq : q ∈ G) (ne : p ≠ q) :
      2 ≤ |W p-W q| ∧ |W p-W q| ≤ D+1 := by
    have ps : p ∈ S := (mem_filter.mp hp).1
    have qs : q ∈ S := (mem_filter.mp hq).1
    have dl := line p ps q qs
    have pos : 1 ≤ |X p-X q| := dl ▸ positive_gap s (sub ps) (sub qs) ne
    have up : |X p-X q| ≤ D := dl ▸ dist_le_diam_of_mem A.finite_toSet.isBounded
      (show p ∈ (A : Set ℝ²) from sub ps) (sub qs)
    have same (side : X p < 0 ↔ X q < 0) : 2 ≤ |X p-X q| := by
      have e : f p ≠ f q := fun h => ne (inj p ps q qs h side)
      have gap : 1 ≤ |f p-f q| := s p w q w (sub ps) hw (sub qs) hw e
      have lt : |f p-f q| < |X p-X q| :=
        contraction hc (sq p ps) (sq q qs) dist_nonneg dist_nonneg (by linarith)
      obtain ⟨x,hx,y,hy,ex⟩ := coordinate p hp q hq
      have diff := s p q x y (sub ps) (sub qs) hx hy (by rw [dl,ex]; exact lt.ne')
      rw [dl,ex,abs_of_pos (sub_pos.mpr lt)] at diff
      linarith
    have hh := widening pos same
    exact ⟨hh.1,hh.2.trans (by linarith)⟩
  have thick := pack G W (by norm_num : (0:ℝ)<2) (by linarith : 0 ≤ D+1)
    (fun p hp q hq ne => (pair p hp q hq ne).1) (by
      intro p hp q hq
      by_cases heq : p=q
      · rw [heq,sub_self,abs_zero]; linarith
      exact (pair p hp q hq heq).2)
  have cg : (G.card : ℝ)+T.card=S.card := by exact_mod_cast counts
  linarith


/-- Explicit corollary. A line covering five sixths of a separated set
forces the strong bound, without an asymptotic threshold. -/
theorem dense_line {A S : Finset ℝ²} (sub : S ⊆ A) (s : DistancesSeparated A)
    (col : Collinear ℝ (S : Set ℝ²)) (large : 5*A.card ≤ 6*S.card+2) :
    (A.card : ℝ)-1 ≤ diam (A : Set ℝ²) := by
  classical
  let D := diam (A : Set ℝ²)
  have dn : 0 ≤ D := diam_nonneg
  have top (p : ℝ²) (hp : p ∈ A) (q : ℝ²) (hq : q ∈ A) : dist p q ≤ D :=
    dist_le_diam_of_mem A.finite_toSet.isBounded hp hq
  change (A.card : ℝ)-1 ≤ D
  by_cases all : Collinear ℝ (A : Set ℝ²)
  · obtain ⟨z,v,h⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp all
    choose! t ht using h
    let f := fun p => t p * ‖v‖
    have eq (p : ℝ²) (hp : p ∈ A) (q : ℝ²) (hq : q ∈ A) : dist p q = |f p-f q| := by
      have subeq : p-q = (t p-t q) • v := by
        have h1 := ht p hp
        have h2 := ht q hq
        rw [vadd_eq_add] at h1 h2
        rw [sub_smul]
        linear_combination (norm := abel) h1 - h2
      unfold f
      rw [dist_eq_norm,subeq,norm_smul,Real.norm_eq_abs,← sub_mul,abs_mul,
        abs_of_nonneg (norm_nonneg _)]
    have card := pack A f (by norm_num : (0:ℝ)<1) dn
      (fun p hp q hq ne => (positive_gap s hp hq ne).trans_eq (eq p hp q hq))
      (fun p hp q hq => (eq p hp q hq).symm.trans_le (top p hp q hq))
    linarith
  let F := (finite_spectrum A).toFinset
  have ub : (F.card : ℝ) ≤ D := by
    have bound := interval F id (r:=1) (by norm_num) (by
      intro x hx y hy ne
      rw [Set.Finite.mem_toFinset] at hx hy
      obtain ⟨p,hp,q,hq,_,rfl⟩ := hx
      obtain ⟨u,hu,v,hv,_,rfl⟩ := hy
      exact s p q u v hp hq hu hv ne) 1 D (by linarith) (by
        intro x hx
        rw [Set.Finite.mem_toFinset] at hx
        obtain ⟨p,hp,q,hq,ne,rfl⟩ := hx
        exact ⟨positive_gap s hp hq ne,top p hp q hq⟩)
    linarith
  have h := line_bound sub s all col
  rw [Set.ncard_eq_toFinset_card _ (finite_spectrum A)] at h
  change 6*(S.card : ℝ) ≤ D+4*(F.card : ℝ)+7 at h
  by_contra! bad
  have k : F.card+1 < A.card := by
    exact_mod_cast (show (F.card : ℝ)+1 < A.card by linarith)
  have kk : (F.card : ℝ)+2 ≤ A.card := by
    exact_mod_cast (show F.card+2 ≤ A.card by omega)
  have ll : 5*(A.card : ℝ) ≤ 6*S.card+2 := by exact_mod_cast large
  linarith

lemma bisector_line (x y : ℝ²) (hne : x ≠ y) :
    Collinear ℝ {p : ℝ² | dist p x = dist p y} := by
  let a := y 0 - x 0
  let b := y 1 - x 1
  let z : ℝ² := !₂[(x 0+y 0)/2,(x 1+y 1)/2]
  let v : ℝ² := !₂[b,-a]
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨z,v,?_⟩
  intro p hp
  change dist p x = dist p y at hp
  have sq (q : ℝ²) : dist p q ^ 2 = (p 0-q 0)^2 + (p 1-q 1)^2 := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
      sq_abs, sq_abs, Real.sq_sqrt (by positivity)]
  have he : (p 0-z 0)*a + (p 1-z 1)*b = 0 := by
    have h := sq x
    rw [hp,sq y] at h
    simp [a,b,z]
    linarith
  have va : v 0=b := by simp [v]
  have vb : v 1= -a := by simp [v]
  by_cases ha : a=0
  · have hb : b ≠ 0 := by
      intro h
      apply hne
      apply PiLp.ext
      intro i
      fin_cases i
      · exact (sub_eq_zero.mp ha).symm
      · exact (sub_eq_zero.mp h).symm
    rw [ha,mul_zero,zero_add] at he
    have py := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hb)
    refine ⟨(p 0-z 0)/b, ?_⟩
    rw [vadd_eq_add]
    apply PiLp.ext
    intro i
    fin_cases i
    · change p 0 = (p 0-z 0)/b * v 0 + z 0
      rw [va,div_mul_cancel₀ _ hb]; ring
    · change p 1 = (p 0-z 0)/b * v 1 + z 1
      rw [vb,ha,py]; ring
  · refine ⟨(z 1-p 1)/a, ?_⟩
    rw [vadd_eq_add]
    apply PiLp.ext
    intro i
    fin_cases i
    · change p 0 = (z 1-p 1)/a * v 0 + z 0
      rw [va]; field_simp; linarith
    · change p 1 = (z 1-p 1)/a * v 1 + z 1
      rw [vb]; field_simp; ring
lemma sqdist (p q : ℝ²) :
    dist p q ^ 2 = (p 0-q 0)^2 + (p 1-q 1)^2 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq,
    sq_abs, sq_abs, Real.sq_sqrt (by positivity)]


/-- A rank certificate for any finite unit-separated positive spectrum. -/
lemma ranks (F : Finset ℝ) {a D : ℝ}
    (bounds : ∀ x ∈ F, 1 + a ≤ x ∧ x ≤ D)
    (sep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → 1 ≤ |x-y|) :
    ∃ J : ℝ → ℕ, ∃ E : ℝ → ℝ,
      (∀ x ∈ F, x = J x + E x ∧ a ≤ E x ∧ E x ≤ D - F.card) ∧
      (∀ x ∈ F, ∀ y ∈ F, x ≤ y → E x ≤ E y) ∧
      (∀ x ∈ F, ∀ y ∈ F, y < x+2 → y-x-1 ≤ E y-E x) := by
  classical
  let I := fun x => F.filter (· ≤ x)
  let J := fun x => (I x).card
  let E := fun x => x - (J x : ℝ)
  have count (S : Finset ℝ) (hs : S ⊆ F) (x u : ℝ) (hx : x ∈ F) (hu : x ≤ u)
      (h : ∀ z ∈ S, x < z ∧ z ≤ u) : (S.card : ℝ) ≤ u-x := by
    have c := interval S id (r:=1) one_pos
      (fun z hz w hw => sep z (hs hz) w (hs hw)) (x+1) u (by linarith) (by
        intro z hz
        obtain ⟨lt,le⟩ := h z hz
        have d := sep z (hs hz) x hx lt.ne'
        rw [abs_of_pos (sub_pos.mpr lt)] at d
        exact ⟨by dsimp; linarith, le⟩)
    linarith
  have pair (x y : ℝ) (hx : x ∈ F) (hy : y ∈ F) (h : x ≤ y) :
      (J y : ℝ) - J x ≤ y-x := by
    have sub : I x ⊆ I y := fun z hz => mem_filter.mpr
      ⟨(mem_filter.mp hz).1, ((mem_filter.mp hz).2 : z ≤ x).trans h⟩
    have c := count (I y \ I x)
      (fun z hz => (mem_filter.mp (mem_sdiff.mp hz).1).1) x y hx h (by
        intro z hz
        obtain ⟨hin,hout⟩ := mem_sdiff.mp hz
        obtain ⟨hz',le⟩ := mem_filter.mp hin
        exact ⟨lt_of_not_ge (fun he => hout (mem_filter.mpr ⟨hz',he⟩)),le⟩)
    have eq : ((I y \ I x).card : ℝ) + J x = J y := by
      exact_mod_cast card_sdiff_add_card_eq_card sub
    linarith
  refine ⟨J,E,?_,?_,?_⟩
  · intro x hx
    have c := interval (I x) id (r:=1) one_pos
      (fun z hz w hw => sep z (mem_filter.mp hz).1 w (mem_filter.mp hw).1)
      (1+a) x (by linarith [(bounds x hx).1]) (by
        intro z hz
        exact ⟨(bounds z (mem_filter.mp hz).1).1,(mem_filter.mp hz).2⟩)
    have d := count (F \ I x) sdiff_subset x D hx (bounds x hx).2 (by
      intro z hz
      obtain ⟨hin,hout⟩ := mem_sdiff.mp hz
      exact ⟨lt_of_not_ge (fun he => hout (mem_filter.mpr ⟨hin,he⟩)),(bounds z hin).2⟩)
    have eq : ((F \ I x).card : ℝ) + (I x).card = F.card := by
      exact_mod_cast card_sdiff_add_card_eq_card (show I x ⊆ F from filter_subset _ _)
    dsimp [E,J]
    exact ⟨by ring, by linarith, by linarith⟩
  · intro x hx y hy h
    dsimp only [E]
    linarith [pair x y hx hy h]
  · intro x hx y hy h
    have up : J y ≤ J x + 1 := by
      rcases le_total x y with hxy|hyx
      · have g : J y < J x + 2 := by
          exact_mod_cast (show (J y : ℝ) < J x + 2 by linarith [pair x y hx hy hxy])
        omega
      exact le_trans (card_le_card (show I y ⊆ I x from fun z hz => mem_filter.mpr
        ⟨(mem_filter.mp hz).1, ((mem_filter.mp hz).2 : z ≤ y).trans hyx⟩)) (Nat.le_succ _)
    have uu : (J y : ℝ) ≤ J x + 1 := by exact_mod_cast up
    dsimp only [E]
    linarith

lemma forbidden {i j k : ℕ} {z a : ℝ}
    (lo : (j : ℝ)-i ≤ z) (hi : z < (j : ℝ)-i+a)
    (klo : (k : ℝ)+a ≤ z) (khi : z < (k : ℝ)+1) : False := by
  have h₁ : k+i < j := by exact_mod_cast (show (k : ℝ)+i < j by linarith)
  have h₂ : j < k+i+1 := by exact_mod_cast (show (j : ℝ) < k+i+1 by linarith)
  omega

/-- Two-dimensional packing in the coordinates (excess, scaled projection).
Each fiber of the first binning has an ordinary one-dimensional packing bound. -/
lemma angular_pair {α : Type*} (S : Finset α) (E Z : α → ℝ) {n a : ℝ}
    (ha : 0 < a) (ha' : a < 1) (size : n ≤ 80 * S.card)
    (big : 1048576 ≤ n*a^2)
    (he : ∀ p ∈ S, 0 ≤ E p ∧ E p < 1)
    (hz : ∀ p ∈ S, n - 256 ≤ Z p ∧ Z p ≤ n + 128) :
    ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ |E p-E q| < a/2 ∧ |Z p-Z q| < a/8 := by
  classical
  let f := fun p => ⌊2*E p/a⌋₊
  let B := range (⌊2/a⌋₊ + 1)
  have mem (p) (hp : p ∈ S) : f p ∈ B := by
    apply mem_range.mpr
    exact Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right
      (by linarith [(he p hp).2] : 2*E p ≤ 2) ha.le))
  have cap : (B.card : ℝ)*a ≤ 3 := by
    simp only [B,card_range,Nat.cast_add,Nat.cast_one]
    linarith [(le_div_iff₀ ha).mp (Nat.floor_le (show (0:ℝ) ≤ 2/a by positivity))]
  have large : 1048576 ≤ 80*(S.card : ℝ)*a^2 :=
    big.trans (mul_le_mul_of_nonneg_right size (sq_nonneg _))
  have pc : B.card • ((4000:ℝ)/a) ≤ (S.card : ℝ) := by
    rw [nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ ha]
    apply le_of_mul_le_mul_right _ ha
    linarith
  obtain ⟨b,_,hb⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to mem
    (show B.Nonempty from ⟨0,mem_range.mpr (Nat.succ_pos _)⟩) pc
  let T := S.filter (fun p => f p = b)
  have lim : (4000:ℝ) ≤ T.card*a := (div_le_iff₀ ha).mp hb
  have et (p) (hp : p ∈ T) : (b : ℝ)*a ≤ 2*E p ∧ 2*E p < (b+1 : ℝ)*a := by
    obtain ⟨hs,eq⟩ := mem_filter.mp hp
    rw [← eq]
    exact ⟨(le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg
      (by linarith [(he p hs).1] : 0 ≤ 2*E p) ha.le)),
      (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one _)⟩
  by_contra! bad
  have packT := interval T Z (r:=a/8) (by positivity) (by
    intro p hp q hq ne
    apply bad p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 ne
    apply abs_lt.mpr
    obtain ⟨l,u⟩ := et p hp
    obtain ⟨v,w⟩ := et q hq
    constructor <;> linarith)
    (n-256) (n+128) (by linarith) (fun p hp => hz p (mem_filter.mp hp).1)
  linarith

/-- At least n/80 points in one sector have a large radius and a small radial gap. -/
lemma good_radii {α : Type*} (S : Finset α) (d b : α → ℝ) (E : ℝ → ℝ) {n : ℝ}
    (hn : 1024 ≤ n) (size : n ≤ 32*S.card)
    (info : ∀ p ∈ S, 0 ≤ d p ∧ 0 ≤ E (d p) ∧ E (d p) < 1 ∧ b p < d p+2 ∧
      b p-d p-1 ≤ E (b p)-E (d p))
    (sep : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → 1 ≤ |d p-d q|)
    (mono : ∀ p ∈ S, ∀ q ∈ S, d p < d q → E (b p) ≤ E (d q)) :
    ∃ T ⊆ S, n ≤ 80*T.card ∧
      ∀ p ∈ T, n/128 ≤ d p ∧ n*(b p-d p-1) ≤ 128 := by
  classical
  have pos : 0 < n := by linarith
  let U := S.filter (fun p => d p < n/128)
  have countU := interval U d (r:=1) one_pos (fun p hp q hq =>
    sep p (mem_filter.mp hp).1 q (mem_filter.mp hq).1) 0 (n/128) (by linarith)
    (fun p hp => ⟨(info p (mem_filter.mp hp).1).1,(mem_filter.mp hp).2.le⟩)
  let V := S.filter (fun p => 128 < n*(b p-d p-1))
  have inc (p) (hp : p ∈ V) (q) (hq : q ∈ V) (lt : d p < d q) :
      128 ≤ n*E (d q)-n*E (d p) := by
    obtain ⟨sp,lg⟩ := mem_filter.mp hp
    have he := (info p sp).2.2.2.2
    have hm := mono p sp q (mem_filter.mp hq).1 lt
    linarith [mul_le_mul_of_nonneg_left (show b p-d p-1 ≤ E (d q)-E (d p) by linarith) pos.le]
  have countV := interval V (fun p => n*E (d p)) (r:=128) (by norm_num) (by
    intro p hp q hq ne
    apply le_abs.mpr
    rcases lt_trichotomy (d p) (d q) with hl|eq|hl
    · right; linarith [inc p hp q hq hl]
    · have h := sep p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 ne
      simp [eq] at h; linarith
    · exact Or.inl (inc q hq p hp hl))
    0 n (by linarith) (by
      intro p hp
      obtain ⟨_,l,u,_⟩ := info p (mem_filter.mp hp).1
      exact ⟨mul_nonneg pos.le l,mul_le_of_le_one_right pos.le u.le⟩)
  let T := S \ (U ∪ V)
  refine ⟨T,sdiff_subset,?_,?_⟩
  · have sum := card_sdiff_add_card_eq_card (show U ∪ V ⊆ S from
      union_subset (filter_subset _ _) (filter_subset _ _))
    have c : (S.card : ℝ) ≤ T.card + (U.card + (V.card : ℝ)) := by
      exact_mod_cast (show S.card ≤ T.card + (U.card + V.card) by
        have h := card_union_le U V
        unfold T; omega)
    linarith
  · intro p hp
    obtain ⟨hs,hnot⟩ := mem_sdiff.mp hp
    exact ⟨le_of_not_gt (fun h => hnot (mem_union_left _ (mem_filter.mpr ⟨hs,h⟩))),
      le_of_not_gt (fun h => hnot (mem_union_right _ (mem_filter.mpr ⟨hs,h⟩)))⟩

lemma orient {P : Finset ℝ²} {u v : ℝ²} (hu : u ∈ P) (hv : v ∈ P)
    (hne : u ≠ v) (s : DistancesSeparated P) (hn : 1024 ≤ P.card)
    (bad : diam (P : Set ℝ²) < (P.card : ℝ)-1) :
    ∃ A ∈ P, ∃ B ∈ P, dist A B = dist u v ∧
      ∃ S ⊆ P, P.card ≤ 16*S.card ∧ ∀ p ∈ S, 0 < dist p A ∧ dist p A < dist p B := by
  classical
  let L := P.filter (fun p => dist p u = dist p v)
  have sub : L ⊆ P := filter_subset _ _
  have cl : Collinear ℝ (L : Set ℝ²) :=
    Collinear.subset (fun _ hp => (mem_filter.mp hp).2) (bisector_line u v hne)
  have few : 6*L.card+2 < 5*P.card := by
    by_contra! h
    exact bad.not_ge (dense_line sub s cl h)
  let T := ((P \ L).erase u).erase v
  have many : P.card ≤ 8*T.card := by
    have add := card_sdiff_add_card_eq_card sub
    unfold T
    simp only [card_erase_eq_ite]
    split_ifs <;> omega
  have facts (p) (hp : p ∈ T) : p ∈ P ∧ 0 < dist p u ∧ 0 < dist p v ∧ dist p u ≠ dist p v := by
    obtain ⟨nv,h⟩ := mem_erase.mp hp
    obtain ⟨nu,h'⟩ := mem_erase.mp h
    obtain ⟨hm,hl⟩ := mem_sdiff.mp h'
    exact ⟨hm,dist_pos.mpr nu,dist_pos.mpr nv, fun e => hl (mem_filter.mpr ⟨hm,e⟩)⟩
  let R := fun p => dist p u < dist p v
  have split := card_filter_add_card_filter_not (s:=T) R
  by_cases h : P.card ≤ 16*(T.filter R).card
  · refine ⟨u,hu,v,hv,rfl,T.filter R,fun p hp => (facts p (mem_filter.mp hp).1).1,h,?_⟩
    intro p hp
    exact ⟨(facts p (mem_filter.mp hp).1).2.1,(mem_filter.mp hp).2⟩
  · refine ⟨v,hv,u,hu,dist_comm _ _,T.filter (fun p => ¬R p),
      fun p hp => (facts p (mem_filter.mp hp).1).1,by omega,?_⟩
    intro p hp
    obtain ⟨ht,hno⟩ := mem_filter.mp hp
    obtain ⟨_,_,pv,ne⟩ := facts p ht
    exact ⟨pv,lt_of_le_of_ne (le_of_not_gt hno) ne.symm⟩

lemma same_side {α : Type*} (S : Finset α) (Y : α → ℝ) :
    ∃ T ⊆ S, S.card ≤ 2*T.card ∧ ∀ p ∈ T, ∀ q ∈ T, (Y p < 0 ↔ Y q < 0) := by
  classical
  let R := fun p => Y p < 0
  have split := card_filter_add_card_filter_not (s:=S) R
  by_cases h : S.card ≤ 2*(S.filter R).card
  · refine ⟨S.filter R,filter_subset _ _,h,?_⟩
    exact fun p hp q hq => iff_of_true (mem_filter.mp hp).2 (mem_filter.mp hq).2
  exact ⟨S.filter (fun p => ¬ R p),filter_subset _ _,by omega,fun p hp q hq =>
    iff_of_false (mem_filter.mp hp).2 (mem_filter.mp hq).2⟩

/-- Cartesian coordinates scaled by the base length, positive away from B. -/
lemma chart (A B : ℝ²) {r : ℝ} (hr : dist A B = r) :
    ∃ X Y : ℝ² → ℝ,
      (∀ p q, r^2*dist p q^2 = (X p-X q)^2+(Y p-Y q)^2) ∧
      (∀ p, (X p)^2+(Y p)^2 = r^2*dist p A^2) ∧
      ∀ p, 2*X p = dist p B^2-dist p A^2-r^2 := by
  have he := sqdist A B
  rw [hr] at he
  refine ⟨fun p => (p 0-A 0)*(A 0-B 0)+(p 1-A 1)*(A 1-B 1),
    fun p => (p 0-A 0)*(A 1-B 1)-(p 1-A 1)*(A 0-B 0),?_,?_,?_⟩
  · intro p q
    rw [sqdist,he]; ring
  · intro p
    rw [sqdist,he]; ring
  · intro p
    rw [sqdist,sqdist,he]; ring

lemma radial_unique {d b d' b' r x y x' y' w : ℝ}
    (lo : 1 ≤ b-d) (hi : b-d < 2) (lo' : 1 ≤ b'-d') (hi' : b'-d' < 2)
    (sep : b ≠ b' → 1 ≤ |b-b'|)
    (cx : 2*x = b^2-d^2-r^2) (cx' : 2*x' = b'^2-d'^2-r^2)
    (cy : x^2 + y^2 = r^2*d^2) (cy' : x'^2 + y'^2 = r^2*d'^2)
    (side : y < 0 ↔ y' < 0)
    (ch : r^2*w^2 = (x-x')^2 + (y-y')^2) (pr : 0 < r) (pw : 0 < w) : d ≠ d' := by
  rintro rfl
  have eq : b = b' := by
    by_contra ne
    rcases le_abs.mp (sep ne) with hh|hh <;> linarith
  subst b'
  have xx : x = x' := by linarith
  subst x'
  have yy : y = y' := abs_inj (by linarith) side
  rw [yy] at ch
  have pos : 0 < r^2*w^2 := by positivity
  linarith

/-- Work at scale n*r. This avoids square roots and inverse trigonometric functions. -/
lemma project {a n d b x y z q : ℝ}
    (ha : 0 < a) (ha' : a < 1) (hn : 1024 ≤ n) (hna : 1024 ≤ n*a)
    (far : n/128 ≤ d) (lo : 1 ≤ b-d) (hi : b-d ≤ 1+a)
    (little : n*(b-d-1) ≤ 128)
    (cx : 2*x = b^2-d^2-(1+a)^2) (cy : x^2+y^2 = (1+a)^2*d^2)
    (ex : z*d = n*x) (ey : q*d = n*y) :
    n-256 ≤ z ∧ z ≤ n+128 ∧ z^2+q^2 = n^2*(1+a)^2 ∧ n^2*a ≤ q^2 := by
  have pn : 0 < n := by linarith
  have pd : 0 < d := by linarith
  have eq : (n*(b-d)-z)*(2*d) = n*((1+a)^2-(b-d)^2) := by
    linear_combination -n*cx - 2*ex
  have rangeD : 0 ≤ (1+a)^2-(b-d)^2 ∧ (1+a)^2-(b-d)^2 ≤ 4 := by
    constructor
    · nlinarith
    · nlinarith [sq_nonneg (b-d)]
  have top : z ≤ n+128 := by
    have h := mul_nonneg pn.le rangeD.1
    rw [← eq] at h
    have h' := nonneg_of_mul_nonneg_left h (by linarith : 0 < 2*d)
    linarith
  have bot : n-256 ≤ z := by
    have h := mul_le_mul_of_nonneg_left rangeD.2 pn.le
    rw [← eq] at h
    have hh : n*(b-d)-z ≤ 256 := by
      apply le_of_mul_le_mul_right _ (by linarith : 0 < 2*d)
      linarith
    linarith [mul_le_mul_of_nonneg_left lo pn.le]
  have circ : z^2+q^2 = n^2*(1+a)^2 := by
    apply mul_right_cancel₀ (show d^2 ≠ 0 by positivity)
    linear_combination (z*d+n*x)*ex + (q*d+n*y)*ey + n^2*cy
  refine ⟨bot,top,circ,?_⟩
  have z2 := (sq_le_sq₀ (by linarith : 0 ≤ z) (by linarith : 0 ≤ n+128)).mpr top
  linarith [mul_le_mul_of_nonneg_left hna pn.le, sq_nonneg (n*a)]

lemma direction_close {n a z z' q q' : ℝ}
    (ha : 0 < a) (ha' : a < 1) (hn : 1024 ≤ n)
    (zl : n-256 ≤ z) (zu : z ≤ n+128) (zl' : n-256 ≤ z') (zu' : z' ≤ n+128)
    (c : z^2+q^2 = n^2*(1+a)^2) (c' : z'^2+q'^2 = n^2*(1+a)^2)
    (l : n^2*a ≤ q^2) (side : q < 0 ↔ q' < 0) (distZ : |z-z'| < a/8) :
    (z-z')^2+(q-q')^2 < a := by
  have side' : 0 ≤ q*q' := by
    by_cases h : q < 0
    · exact mul_nonneg_of_nonpos_of_nonpos h.le (side.mp h).le
    exact mul_nonneg (le_of_not_gt h) (le_of_not_gt (mt side.mpr h))
  have low : n^2*a ≤ (q+q')^2 := by linarith [sq_nonneg q']
  have up : (z+z')^2 ≤ (4*n)^2 := (sq_le_sq₀ (by linarith) (by linarith)).mpr (by linarith)
  have eq : (q-q')^2*(q+q')^2 = (z-z')^2*(z+z')^2 := by
    linear_combination (q^2-q'^2-z^2+z'^2)*(c-c')
  have v : a*(q-q')^2 ≤ 16*(z-z')^2 := by
    apply le_of_mul_le_mul_left _ (show 0 < n^2 from sq_pos_of_pos (by linarith))
    linarith [mul_le_mul_of_nonneg_left low (sq_nonneg (q-q')),
      mul_le_mul_of_nonneg_left up (sq_nonneg (z-z'))]
  have small := (sq_lt_sq₀ (abs_nonneg _) (by positivity : 0 ≤ a/8)).mpr distZ
  rw [sq_abs] at small
  apply lt_of_mul_lt_mul_left _ ha.le
  linarith [mul_le_mul_of_nonneg_right ha'.le (sq_nonneg (z-z')),sq_pos_of_pos ha]

lemma chord_eq {n r d e x y u v z q w t s : ℝ}
    (h : r^2*s^2 = (x-u)^2+(y-v)^2)
    (cx : z^2+q^2 = n^2*r^2) (cu : w^2+t^2 = n^2*r^2)
    (ex : z*d = n*x) (ey : q*d = n*y) (eu : w*e = n*u) (ev : t*e = n*v) :
    n^2*r^2*(s^2-(e-d)^2) = d*e*((z-w)^2+(q-t)^2) := by
  have g : n^2*r^2*s^2 = (z*d-w*e)^2+(q*d-t*e)^2 := by
    rw [ex,ey,eu,ev]
    linear_combination n^2*h
  linear_combination g + (d^2-d*e)*cx + (e^2-d*e)*cu

lemma chord_small {n a d e s C : ℝ}
    (ha : 0 < a) (pn : 0 < n) (pd : 0 ≤ d) (pd' : 0 ≤ e) (hd : d ≤ n) (he : e ≤ n)
    (gap : 1 ≤ e-d) (close : C < a)
    (ch : n^2*(1+a)^2*(s^2-(e-d)^2) = d*e*C) :
    s < e-d+a/2 := by
  by_contra! bad
  have H : a ≤ s^2-(e-d)^2 := by
    nlinarith [mul_nonneg
      (show 0 ≤ s-(e-d)-a/2 by linarith) (show 0 ≤ s+(e-d) by linarith),
      mul_le_mul_of_nonneg_left (show 2 ≤ s+(e-d) by linarith) ha.le]
  have up : d*e*C < n^2*a := by
    rcases lt_or_eq_of_le (mul_nonneg pd pd') with pos|zero
    · exact (mul_lt_mul_of_pos_left close pos).trans_le (mul_le_mul_of_nonneg_right
        (by rw [sq]; exact mul_le_mul hd he pd' pn.le) ha.le)
    rw [← zero,zero_mul]; positivity
  have nn : n^2 ≤ n^2*(1+a)^2 := le_mul_of_one_le_right (sq_nonneg _) (by nlinarith)
  exact up.not_ge (ch ▸ (mul_le_mul nn H ha.le (by positivity)))

set_option maxHeartbeats 1500000 in
theorem angular_bound {P : Finset ℝ²} {u v : ℝ²}
    (hu : u ∈ P) (hv : v ∈ P) (hne : u ≠ v) (s : DistancesSeparated P)
    (hmin : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → dist u v ≤ dist p q)
    (hk : {d : ℝ | ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ d = dist p q}.ncard = P.card-2)
    (bad : diam (P : Set ℝ²) < (P.card : ℝ)-1) :
    (P.card : ℝ)*(dist u v-1)^2 < 1048576 := by
  classical
  let F := (finite_spectrum P).toFinset
  let n := (P.card : ℝ)
  let a := dist u v-1
  let D := diam (P : Set ℝ²)
  have pn0 : 0 ≤ n := by unfold n; positivity
  have ha0 : 0 ≤ a := sub_nonneg.mpr (positive_gap s hu hv hne)
  have hc : 2 ≤ P.card := one_lt_card.mpr ⟨u,hu,v,hv,hne⟩
  have sc : (F.card : ℝ) = n-2 := by
    rw [Set.ncard_eq_toFinset_card _ (finite_spectrum P)] at hk
    change F.card = _ at hk
    rw [hk,Nat.cast_sub hc,Nat.cast_ofNat]
  have loss : D - F.card < 1 := by
    change D < n-1 at bad
    linarith
  have spec {p q : ℝ²} (hp : p ∈ P) (hq : q ∈ P) (ne : p ≠ q) : dist p q ∈ F := by
    unfold F
    rw [Set.Finite.mem_toFinset]
    exact ⟨p,hp,q,hq,ne,rfl⟩
  have bounds : ∀ x ∈ F, 1+a ≤ x ∧ x ≤ D := by
    intro x hx
    rw [Set.Finite.mem_toFinset] at hx
    obtain ⟨p,hp,q,hq,ne,rfl⟩ := hx
    exact ⟨by unfold a; linarith [hmin p hp q hq ne],
      dist_le_diam_of_mem P.finite_toSet.isBounded hp hq⟩
  have sep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → 1 ≤ |x-y| := by
    intro x hx y hy ne
    rw [Set.Finite.mem_toFinset] at hx hy
    obtain ⟨p,hp,q,hq,_,rfl⟩ := hx
    obtain ⟨i,hi,j,hj,_,rfl⟩ := hy
    exact s p q i j hp hq hi hj ne
  obtain ⟨J,E,rank,mono,small⟩ := ranks F bounds sep
  have ha' := (rank _ (spec hu hv hne)).2.1.trans_lt
    ((rank _ (spec hu hv hne)).2.2.trans_lt loss)
  change n*a^2 < 1048576
  by_contra! big
  have ha : 0 < a := by
    rcases ha0.eq_or_lt with e|e
    · rw [← e] at big; norm_num at big
    exact e
  have hna : 1024 ≤ n*a := by
    linarith only [big,mul_le_mul_of_nonneg_left (show a^2 ≤ a by nlinarith) pn0]
  have hn : 1024 ≤ n := hna.trans (mul_le_of_le_one_right pn0 ha'.le)
  have pn : 0 < n := by linarith
  obtain ⟨A,hA,B,hB,hAB,S,subS,manyS,closer⟩ := orient hu hv hne s (by unfold n at hn; exact_mod_cast hn) bad
  have hr : dist A B = 1+a := by unfold a; linarith
  obtain ⟨X,Y,metric,circ,proj⟩ := chart A B hr
  obtain ⟨U,subU,manyU,side⟩ := same_side S Y
  have sub : U ⊆ P := subU.trans subS
  let d := fun p => dist p A
  let b := fun p => dist p B
  have data (p) (hp : p ∈ U) : 0 < d p ∧ d p ∈ F ∧ b p ∈ F ∧
      1 ≤ b p-d p ∧ b p-d p ≤ 1+a ∧ b p < d p+2 := by
    obtain ⟨pd,lt⟩ := closer p (subU hp)
    have dm := spec (sub hp) hA (dist_pos.mp pd)
    have bm := spec (sub hp) hB (dist_pos.mp (pd.trans lt))
    have low := sep _ bm _ dm lt.ne'
    rw [abs_of_pos (sub_pos.mpr lt)] at low
    have high := dist_triangle p A B
    rw [hr] at high
    unfold d b
    exact ⟨pd,dm,bm,low,by linarith,by linarith⟩
  have gap (p) (hp : p ∈ U) (q) (hq : q ∈ U) (ne : p ≠ q) : 1 ≤ |d p-d q| := by
    obtain ⟨_,dm,bm,lb,ub,_⟩ := data p hp
    obtain ⟨_,dm',bm',lb',ub',_⟩ := data q hq
    apply sep _ dm _ dm'
    exact radial_unique lb (ub.trans_lt (by linarith)) lb' (ub'.trans_lt (by linarith))
      (sep _ bm _ bm') (proj p) (proj q) (circ p) (circ q) (side p hp q hq)
      (metric p q) (by linarith) (dist_pos.mpr ne)
  have many : n ≤ 32*U.card := by
    unfold n
    exact_mod_cast (show P.card ≤ 32*U.card by omega)
  obtain ⟨T,subT,manyT,good⟩ := good_radii U d b E hn many (by
    intro p hp
    obtain ⟨pd,dm,bm,_,_,lt⟩ := data p hp
    exact ⟨pd.le,ha0.trans (rank _ dm).2.1,(rank _ dm).2.2.trans_lt loss,lt,
      small _ dm _ bm lt⟩) gap (by
    intro p hp q hq lt
    obtain ⟨_,dm,bm,lb,_,up⟩ := data p hp
    obtain ⟨_,dm',_⟩ := data q hq
    apply mono _ bm _ dm'
    by_contra! h
    have one := sep _ bm _ dm' h.ne'
    have two := sep _ dm' _ dm lt.ne'
    rw [abs_of_pos (sub_pos.mpr h)] at one
    rw [abs_of_pos (sub_pos.mpr lt)] at two
    linarith)
  let Z := fun p => n*X p/d p
  let Q := fun p => n*Y p/d p
  have ex (p) (hp : p ∈ T) : Z p*d p = n*X p :=
    div_mul_cancel₀ _ (data p (subT hp)).1.ne'
  have ey (p) (hp : p ∈ T) : Q p*d p = n*Y p :=
    div_mul_cancel₀ _ (data p (subT hp)).1.ne'
  have profile (p) (hp : p ∈ T) : n-256 ≤ Z p ∧ Z p ≤ n+128 ∧
      Z p^2 + Q p^2 = n^2*(1+a)^2 ∧ n^2*a ≤ Q p^2 := by
    obtain ⟨_,_,_,lb,ub,_⟩ := data p (subT hp)
    exact project ha ha' hn hna (good p hp).1 lb ub (good p hp).2
      (proj p) (circ p) (ex p hp) (ey p hp)
  have qsign (p) (hp : p ∈ T) : Q p < 0 ↔ Y p < 0 := by
    rw [← mul_lt_mul_iff_left₀ (data p (subT hp)).1,ey p hp,zero_mul,
        ← mul_zero n, mul_lt_mul_iff_right₀ pn,mul_zero]
  have no (p) (hp : p ∈ T) (q) (hq : q ∈ T) (ne : p ≠ q) (lt : d p ≤ d q)
      (ec : |E (d p)-E (d q)| < a/2) (zc : |Z p-Z q| < a/8) : False := by
    obtain ⟨pd,dm,_⟩ := data p (subT hp)
    obtain ⟨pd',dm',_⟩ := data q (subT hq)
    obtain ⟨l,u',c,v'⟩ := profile p hp
    obtain ⟨l',u'',c',_⟩ := profile q hq
    have sc' := (qsign p hp).trans ((side p (subT hp) q (subT hq)).trans (qsign q hq).symm)
    have close := direction_close ha ha' hn l u' l' u'' c c' v' sc' zc
    have ch := chord_eq (metric p q) c c' (ex p hp) (ey p hp) (ex q hq) (ey q hq)
    have g := gap q (subT hq) p (subT hp) ne.symm
    rw [abs_of_nonneg (sub_nonneg.mpr lt)] at g
    have dn : D ≤ n := by change D < n-1 at bad; linarith
    have upper := chord_small ha pn pd.le pd'.le ((bounds _ dm).2.trans dn)
      ((bounds _ dm').2.trans dn) g close ch
    have low : d q ≤ dist p q + d p := dist_triangle_left q A p
    have mm := mono _ dm _ dm' lt
    have ee := (abs_lt.mp ec).1
    have rp := (rank _ dm).1
    have rq := (rank _ dm').1
    obtain ⟨rv,lv,uv⟩ := rank _ (spec (sub (subT hp)) (sub (subT hq)) ne)
    apply forbidden (i:=J (d p)) (j:=J (d q)) (k:=J (dist p q)) (z:=dist p q) (a:=a)
    · linarith only [rp,rq,low,mm]
    · linarith only [rp,rq,upper,ee]
    · linarith only [rv,lv]
    · linarith only [rv,uv,loss]
  obtain ⟨p,hp,q,hq,ne,ec,zc⟩ := angular_pair T (fun p => E (d p)) Z ha ha' manyT big
    (fun p hp => by
      have h := (rank _ (data p (subT hp)).2.1).2
      exact ⟨ha0.trans h.1,h.2.trans_lt loss⟩)
    (fun p hp => ⟨(profile p hp).1,(profile p hp).2.1⟩)
  rcases le_total (d p) (d q) with le|le
  · exact no p hp q hq ne le ec zc
  exact no q hq p hp ne.symm le (by rw [abs_sub_comm]; exact ec)
    (by rw [abs_sub_comm]; exact zc)

/-- The requested cubic estimate, with slack in the constant. -/
theorem cubic_bound {P : Finset ℝ²} {u v : ℝ²}
    (hu : u ∈ P) (hv : v ∈ P) (hne : u ≠ v) (s : DistancesSeparated P)
    (hmin : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → dist u v ≤ dist p q)
    (hk : {d : ℝ | ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ d = dist p q}.ncard = P.card-2)
    (bad : diam (P : Set ℝ²) < (P.card : ℝ)-1) :
    (P.card : ℝ)*(dist u v-1)^3 < 2^30 := by
  have b := angular_bound hu hv hne s hmin hk bad
  have hc : 2 ≤ P.card := one_lt_card.mpr ⟨u,hu,v,hv,hne⟩
  let F := (finite_spectrum P).toFinset
  rw [Set.ncard_eq_toFinset_card _ (finite_spectrum P)] at hk
  change F.card = P.card-2 at hk
  have top := interval F id (r:=1) one_pos (by
    intro x hx y hy ne
    rw [Set.Finite.mem_toFinset] at hx hy
    obtain ⟨p,hp,q,hq,_,rfl⟩ := hx
    obtain ⟨i,hi,j,hj,_,rfl⟩ := hy
    exact s p q i j hp hq hi hj ne) (dist u v) (diam (P : Set ℝ²))
    (by linarith [show dist u v ≤ diam (P : Set ℝ²) from
      dist_le_diam_of_mem P.finite_toSet.isBounded hu hv]) (by
      intro x hx
      rw [Set.Finite.mem_toFinset] at hx
      obtain ⟨p,hp,q,hq,ne,rfl⟩ := hx
      exact ⟨hmin p hp q hq ne, dist_le_diam_of_mem P.finite_toSet.isBounded hp hq⟩)
  rw [hk,Nat.cast_sub hc,Nat.cast_ofNat] at top
  have h : dist u v-1 ≤ 1 := by linarith
  have m := mul_le_mul_of_nonneg_left h (show 0 ≤ (P.card : ℝ)*(dist u v-1)^2 by positivity)
  linarith only [b,m]

-- The following circle estimates are independent of the spectrum deficit.
-- They also constrain both remaining cases of the angular argument.
lemma list_count {α : Type*} (P : Finset α) (L : α → Finset ℝ) (F : Finset ℝ)
    {n t : ℝ} (hn : 0 < n) (ht : 1 ≤ t) (bound : (F.card : ℝ) ≤ n)
    (sub : ∀ p ∈ P, L p ⊆ F) (large : ∀ p ∈ P, n ≤ t*(L p).card)
    (small : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 2*t^2*((L p ∩ L q).card : ℝ) ≤ n) :
    (P.card : ℝ) ≤ 2*t^2 := by
  classical
  let f := fun (p : α) (z : ℝ) => if z ∈ L p then (1 : ℝ) else 0
  let w := fun z => ∑ p ∈ P, f p z
  have count (S : Finset ℝ) (hs : S ⊆ F) :
      (∑ z ∈ F, if z ∈ S then (1 : ℝ) else 0) = (S.card : ℝ) := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs]
    simp
  have low : (P.card : ℝ)*n ≤ t * ∑ z ∈ F, w z := by
    unfold w
    rw [sum_comm,mul_sum]
    have h := sum_le_sum (s:=P) (f:=fun _ => n) (g:=fun p => t * ∑ z ∈ F, f p z)
      (fun p hp => by
        unfold f
        rw [count (L p) (sub p hp)]
        exact large p hp)
    simpa only [sum_const,nsmul_eq_mul] using h
  have cross (p) (hp : p ∈ P) (q) (hq : q ∈ P) :
      2*t^2 * (∑ z ∈ F, f p z * f q z) ≤ n + if p=q then 2*t^2*n else 0 := by
    have he : (∑ z ∈ F, f p z * f q z) = ((L p ∩ L q).card : ℝ) := by
      rw [← count (L p ∩ L q) ((inter_subset_left).trans (sub p hp))]
      apply sum_congr rfl
      intro z _
      simp only [f,mem_inter]
      split_ifs <;> simp_all only [and_self, and_true, and_false,
        mul_zero,mul_one,not_true_eq_false]
    rw [he]
    by_cases eq : p=q
    · subst q
      rw [if_pos rfl, inter_self]
      have cp : ((L p).card : ℝ) ≤ n :=
        (Nat.cast_le.mpr (card_le_card (sub p hp))).trans bound
      exact le_trans (mul_le_mul_of_nonneg_left cp (by positivity : 0 ≤ 2*t^2))
        (le_add_of_nonneg_left hn.le)
    rw [if_neg eq,add_zero]
    exact small p hp q hq eq
  have expansion : (∑ z ∈ F, w z ^ 2) = ∑ p ∈ P, ∑ q ∈ P, ∑ z ∈ F, f p z * f q z := by
    simp only [w,sq,sum_mul]
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl (fun _ _ => sum_comm)
  have up : 2*t^2 * (∑ z ∈ F, w z ^ 2) ≤ (P.card : ℝ)*(P.card*n+2*t^2*n) := by
    rw [expansion,mul_sum]
    have per (p) (hp : p ∈ P) :
        2*t^2 * (∑ q ∈ P, ∑ z ∈ F, f p z * f q z) ≤ P.card*n+2*t^2*n := by
      rw [mul_sum]
      have h := sum_le_sum (cross p hp)
      simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq,if_pos hp] using h
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum per
  have cs : (∑ z ∈ F, w z)^2 ≤ n * ∑ z ∈ F, w z^2 :=
    (sq_sum_le_card_mul_sum_sq (s:=F) (f:=w)).trans
      (mul_le_mul_of_nonneg_right bound (sum_nonneg fun _ _ => sq_nonneg _))
  by_cases h : P.card = 0
  · rw [h,Nat.cast_zero]; positivity
  have pm : (0:ℝ) < P.card := by exact_mod_cast (Nat.pos_of_ne_zero h)
  have h1 := pow_le_pow_left₀ (show 0 ≤ (P.card : ℝ)*n by positivity) low 2
  have h2 := mul_le_mul_of_nonneg_left cs (sq_nonneg t)
  have h3 := mul_le_mul_of_nonneg_left up hn.le
  apply le_of_mul_le_mul_left _ (show 0 < (P.card : ℝ)*n^2 by positivity)
  linarith only [h1,h2,h3]

lemma count_bins {α β : Type*} [DecidableEq β] (S : Finset α) (B : Finset β)
    (f : α → β) (maps : ∀ p ∈ S, f p ∈ B) {M : ℝ}
    (cnt : ∀ i ∈ B, ((S.filter (fun p => f p = i)).card : ℝ) ≤ M) :
    (S.card : ℝ) ≤ B.card*M := by
  have h := sum_le_sum cnt
  rw [← Nat.cast_sum,← card_eq_sum_card_fiberwise maps,sum_const,nsmul_eq_mul] at h
  exact h

lemma bucket {α β : Type*} [DecidableEq β] (S : Finset α) (B : Finset β) (nb : B.Nonempty)
    (f : α → β) (mem : ∀ p ∈ S, f p ∈ B) :
    ∃ T ⊆ S, S.card ≤ B.card*T.card ∧ ∃ b ∈ B, ∀ p ∈ T, f p = b := by
  classical
  obtain ⟨b,hb,m⟩ := B.exists_max_image (fun z => (S.filter (fun p => f p=z)).card) nb
  refine ⟨_,filter_subset _ S,?_,b,hb,fun p hp => (mem_filter.mp hp).2⟩
  rw [mul_comm]
  exact card_le_mul_card_image_of_maps_to mem _ m

lemma distance_records {P : Finset ℝ²} (s : DistancesSeparated P)
    (bad : diam (P : Set ℝ²) < (P.card : ℝ)-1) :
    ∃ F : Finset ℝ, F.card ≤ P.card ∧ (∀ x ∈ P, ∀ y ∈ P, dist x y ∈ F) ∧
      ∀ u ∈ F, ∀ v ∈ F, u ≠ v → 1 ≤ |u-v| := by
  classical
  let F := (P ×ˢ P).image (fun e => dist e.1 e.2)
  have sep (u) (hu : u ∈ F) (v) (hv : v ∈ F) (h : u ≠ v) : 1 ≤ |u-v| := by
    obtain ⟨⟨x,y⟩,a,rfl⟩ := mem_image.mp hu
    obtain ⟨⟨z,w⟩,b,rfl⟩ := mem_image.mp hv
    exact s x y z w (mem_product.mp a).1 (mem_product.mp a).2
      (mem_product.mp b).1 (mem_product.mp b).2 h
  refine ⟨F,?_,fun x hx y hy => mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩,sep⟩
  have cnt := interval F id zero_lt_one sep 0 (diam (P : Set ℝ²))
    (by linarith [show 0 ≤ diam (P : Set ℝ²) from diam_nonneg]) (by
      intro u hu
      obtain ⟨⟨x,y⟩,a,rfl⟩ := mem_image.mp hu
      exact ⟨dist_nonneg,dist_le_diam_of_mem P.finite_toSet.isBounded
        (mem_product.mp a).1 (mem_product.mp a).2⟩)
  exact_mod_cast (show (F.card : ℝ) ≤ P.card by linarith)

/-- Dot product and oriented area determine the image relative to a nonzero base. -/
lemma base_rotation {x y u v : ℝ} (h : 0 < x^2+y^2) (eq : u^2+v^2=x^2+y^2) :
    ∃ c s : ℝ, c^2+s^2=1 ∧ u=c*x-s*y ∧ v=s*x+c*y ∧
      ∀ X Y U V : ℝ, X^2+Y^2=U^2+V^2 → (X-x)^2+(Y-y)^2=(U-u)^2+(V-v)^2 →
      (x*Y-y*X<0 ↔ u*V-v*U<0) → U=c*X-s*Y ∧ V=s*X+c*Y := by
  let c := (x*u+y*v)/(x^2+y^2)
  let s := (x*v-y*u)/(x^2+y^2)
  have hc : c^2+s^2=1 := by
    unfold c s
    field_simp
    linear_combination (x^2+y^2)*eq
  have hu : u=c*x-s*y := by unfold c s; field_simp; ring
  have hv : v=s*x+c*y := by unfold c s; field_simp; ring
  refine ⟨c,s,hc,hu,hv,?_⟩
  intro X Y U V da db sign
  have dot : x*X+y*Y=u*U+v*V := by linarith only [eq,da,db]
  have det : x*Y-y*X=u*V-v*U := by
    apply abs_inj _ sign
    calc
      _ = (x^2+y^2)*(X^2+Y^2)-(x*X+y*Y)^2 := by ring
      _ = _ := by rw [← eq,da,dot]; ring
  constructor
  · unfold c s
    field_simp
    linear_combination -u*dot+v*det-U*eq
  · unfold c s
    field_simp
    linear_combination -v*dot-u*det-V*eq

lemma chord_ellipse {u v x y s L C : ℝ} (ps : 0 < s)
    (h : u^2+v^2=s^2*L) (k : x^2+y^2=s^2*C) (orth : u*x+v*y=0) :
    C*u^2 + L*x^2 = s^2*L*C := by
  have e : C*u^2=L*y^2 := by
    apply mul_left_cancel₀ (show s^2 ≠ 0 by positivity)
    linear_combination -u^2*k+y^2*h+(u*x-v*y)*orth
  rw [e]
  linear_combination L*k

lemma chord_record {o p a b : ℝ²} {R s : ℝ} (ps : 0 < s) (pin : dist o p=s)
    (ha : dist a o=R) (hb : dist b o=R) :
    (4*R^2-dist a b^2)*(dist a p^2-dist b p^2)^2 +
      dist a b^2*(dist a p^2+dist b p^2-2*(R^2+s^2))^2 =
      4*s^2*dist a b^2*(4*R^2-dist a b^2) := by
  obtain ⟨X,Y,xy,circ,proj⟩ := chart o p pin
  have ca := circ a
  have cb := circ b
  have ea := proj a
  have eb := proj b
  rw [ha] at ca ea
  rw [hb] at cb eb
  have h := chord_ellipse (x:=X a+X b) (y:=Y a+Y b) (C:=4*R^2-dist a b^2)
    ps (xy a b).symm (by linear_combination 2*ca+2*cb+xy a b)
    (by linear_combination ca-cb)
  rw [show dist a p^2-dist b p^2=2*(X a-X b) by linarith only [ea,eb],
    show dist a p^2+dist b p^2-2*(R^2+s^2)=2*(X a+X b) by linarith only [ea,eb]]
  linear_combination 4*h

lemma chord_secant {L M C E a b x y w z u v : ℝ} (ne : x ≠ y)
    (a1 : C*w + L*(x-a)^2 = u) (b1 : E*w + M*(x-b)^2 = v)
    (a2 : C*z + L*(y-a)^2 = u) (b2 : E*z + M*(y-b)^2 = v) :
    E*L*(x+y-2*a) = C*M*(x+y-2*b) := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  linear_combination E*(a1-a2)-C*(b1-b2)

lemma chord_unique {L C a x y u v k : ℝ} (pc : 0 < C)
    (px : 0 ≤ x) (py : 0 ≤ y) (xl : x < u) (yl : y < v)
    (h : C*(x^2-u^2)^2 + L*(x^2+u^2-a)^2 = k)
    (g : C*(y^2-v^2)^2 + L*(y^2+v^2-a)^2 = k)
    (e : x^2+u^2=y^2+v^2) : x=y := by
  rw [e] at h
  have z := mul_left_cancel₀ pc.ne' (add_right_cancel (h.trans g.symm))
  have d := (sq_eq_sq₀ (sub_nonneg.mpr (pow_le_pow_left₀ px xl.le 2))
    (sub_nonneg.mpr (pow_le_pow_left₀ py yl.le 2))).mp
    (show (u^2-x^2)^2=(v^2-y^2)^2 from by linear_combination z)
  exact (sq_eq_sq₀ px py).mp (by linarith only [e,d])

/-- A pair of fixed nonzero chord lengths occurs at most twice among
ordered common-distance records of pins of different positive radii. -/
lemma two_chords (F : Finset ℝ) (f : ℝ → ℝ)
    {L M C E a b u v : ℝ} (pl : 0 < L) (pe : 0 < E) (pc : 0 < C) (ne : a ≠ b)
    (records : ∀ x ∈ F, 0 ≤ x ∧ x < f x ∧
      C*(x^2-(f x)^2)^2+L*(x^2+(f x)^2-a)^2 = u ∧
      E*(x^2-(f x)^2)^2+M*(x^2+(f x)^2-b)^2 = v) :
    F.card ≤ 2 := by
  let g := fun x => x^2+(f x)^2
  have inj (x) (hx : x ∈ F) (y) (hy : y ∈ F) (d : x ≠ y) : g x ≠ g y := by
    obtain ⟨px,l,h,_⟩ := records x hx
    obtain ⟨py,m,k,_⟩ := records y hy
    exact fun e => d (chord_unique pc px py l m h k e)
  have sec (x) (hx : x ∈ F) (y) (hy : y ∈ F) (d : x ≠ y) :
      E*L*(g x+g y-2*a) = C*M*(g x+g y-2*b) := by
    obtain ⟨_,_,h,k⟩ := records x hx
    obtain ⟨_,_,r,s⟩ := records y hy
    exact chord_secant (inj x hx y hy d) h k r s
  by_contra! many
  obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := two_lt_card.mp many
  have h := sec x hx y hy xy
  have t : E*L=C*M := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr (inj y hy z hz yz))
    linarith only [h,sec x hx z hz xz]
  rw [← t] at h
  exact ne (by linarith only [mul_left_cancel₀ (mul_pos pe pl).ne' h])

lemma circle_order {o p : ℝ²} {X Y : ℝ² → ℝ} {s R n : ℝ}
    (ps : 0 < s) (nn : 0 ≤ n)
    (xy : ∀ a b, s^2*dist a b^2=(X a-X b)^2+(Y a-Y b)^2)
    (circ : ∀ a, (X a)^2+(Y a)^2=s^2*dist a o^2)
    (proj : ∀ a, 2*X a=dist a p^2-dist a o^2-s^2)
    (a b : ℝ²) (ha : dist a o=R) (hb : dist b o=R) (top : dist a b ≤ n)
    (sx : X a < 0 ↔ X b < 0) (sy : Y a < 0 ↔ Y b < 0)
    (lt : dist a p < dist b p) :
    dist a b ≤ (X b + (if X b < 0 then |Y b| else -|Y b|))/s -
      (X a + (if X a < 0 then |Y a| else -|Y a|))/s ∧
    (X b + (if X b < 0 then |Y b| else -|Y b|))/s -
      (X a + (if X a < 0 then |Y a| else -|Y a|))/s ≤ 2*n := by
  have ea := proj a
  have eb := proj b
  have ca := circ a
  have cb := circ b
  rw [ha] at ea ca
  rw [hb] at eb cb
  have le : X a ≤ X b := by
    linarith only [ea,eb,pow_le_pow_left₀ dist_nonneg lt.le 2]
  have up : ((X b-X a)+|Y a-Y b|)^2 ≤ (2*n*s)^2 := by
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg top 2) (sq_nonneg s)
    rw [xy a b] at h
    have g := sq_nonneg ((X b-X a)-|Y a-Y b|)
    have z := sq_abs (Y a-Y b)
    linarith only [g,h,z,sq_nonneg (n*s)]
  have low : (dist a b*s)^2 ≤ ((X b-X a)+|Y a-Y b|)^2 := by
    rw [mul_pow,mul_comm,xy]
    linarith only [sq_abs (Y a-Y b),mul_nonneg (sub_nonneg.mpr le) (abs_nonneg (Y a-Y b))]
  have po := add_nonneg (sub_nonneg.mpr le) (abs_nonneg (Y a-Y b))
  have l := (sq_le_sq₀ (mul_nonneg dist_nonneg ps.le) po).mp low
  have h := (sq_le_sq₀ po (by positivity)).mp up
  rw [div_sub_div_same,le_div_iff₀ ps,div_le_iff₀ ps]
  have yi : abs (|Y a|-|Y b|) = |Y a-Y b| := by
    by_cases z : Y a < 0
    · rw [abs_of_neg z,abs_of_neg (sy.mp z),show -Y a - -Y b= -(Y a-Y b) by ring,abs_neg]
    rw [abs_of_nonneg (le_of_not_gt z),abs_of_nonneg (le_of_not_gt (mt sy.mpr z))]
  by_cases t : X a < 0
  · rw [if_pos t,if_pos (sx.mp t)]
    have g : |Y a| ≤ |Y b| := by
      rw [← sq_le_sq₀ (abs_nonneg _) (abs_nonneg _),sq_abs,sq_abs]
      linarith only [ca,cb,mul_nonneg (sub_nonneg.mpr le) (show 0 ≤ -(X a+X b) by linarith [sx.mp t])]
    rw [abs_of_nonpos (sub_nonpos.mpr g)] at yi
    constructor <;> linarith only [yi,l,h]
  rw [if_neg t,if_neg (mt sx.mpr t)]
  have g : |Y b| ≤ |Y a| := by
    rw [← sq_le_sq₀ (abs_nonneg _) (abs_nonneg _),sq_abs,sq_abs]
    linarith only [ca,cb,pow_le_pow_left₀ (le_of_not_gt t) le 2]
  rw [abs_of_nonneg (sub_nonneg.mpr g)] at yi
  constructor <;> linarith only [yi,l,h]

lemma arc_count (F B : Finset ℝ) (a b : ℝ → ℝ²) (g : ℝ → ℝ)
    {o p q : ℝ²} {R n T : ℝ} (hn : 0 ≤ n) (pt : 0 < T) (rt : T < 2*R)
    (ne : dist o p ≠ dist o q) (ps : 0 < dist o p) (pq : 0 < dist o q)
    (short : ∀ z ∈ B, 0 < z ∧ z ≤ T)
    (rec : ∀ x ∈ F, dist (a x) o=R ∧ dist (b x) o=R ∧ dist (a x) p=x ∧ dist (b x) q=x)
    (inc : ∀ x ∈ F, ∀ y ∈ F, x < y → 0 ≤ g y-g x ∧ g y-g x ≤ 4*n ∧
      (g y-g x ≤ T → dist (a x) (a y) ∈ B ∧ dist (b x) (b y) ∈ B)) :
    T*F.card ≤ 4*n+T*(1+2*(B.card : ℝ)^2) := by
  classical
  let close := fun x => ∃ y ∈ F, x < y ∧ g y-g x ≤ T
  let D := F.filter close
  let G := F.filter (fun x => ¬close x)
  have sum : (D.card : ℝ)+G.card = F.card := by
    exact_mod_cast (show D.card+G.card=F.card from card_filter_add_card_filter_not close)
  have near (x) (hx : x ∈ D) : ∃ y ∈ F, x < y ∧
      (dist (a x) (a y),dist (b x) (b y)) ∈ B ×ˢ B := by
    obtain ⟨hx',y,hy,lt,h⟩ := mem_filter.mp hx
    exact ⟨y,hy,lt,mem_product.mpr ((inc x hx' y hy lt).2.2 h)⟩
  choose! f hf lt ok using near
  let code := fun x => (dist (a x) (a (f x)),dist (b x) (b (f x)))
  have dc : (D.card : ℝ) ≤ (B ×ˢ B).card*(2:ℝ) := by
    refine count_bins D _ code ok ?_
    rintro ⟨d,e⟩ hi
    obtain ⟨pd,dt⟩ := short d (mem_product.mp hi).1
    obtain ⟨pe,et⟩ := short e (mem_product.mp hi).2
    have right (u : ℝ) (pu : 0 < u) (ut : u ≤ T) : 0 < 4*R^2-u^2 := by
      have h := (sq_lt_sq₀ pu.le (pu.le.trans (ut.trans rt.le))).mpr (ut.trans_lt rt)
      linarith only [h]
    have diff : 2*(R^2+dist o p^2) ≠ 2*(R^2+dist o q^2) := by
      intro h
      exact ne ((sq_eq_sq₀ ps.le pq.le).mp (by linarith only [h]))
    norm_cast
    refine two_chords _ f (sq_pos_of_pos pd) (right _ pe et) (right _ pd dt) diff
      (M:=e^2) (u:=4*dist o p^2*d^2*(4*R^2-d^2))
      (v:=4*dist o q^2*e^2*(4*R^2-e^2)) ?_
    intro x hx
    obtain ⟨hd,he⟩ := mem_filter.mp hx
    obtain ⟨ex,ey⟩ := Prod.mk.inj he
    obtain ⟨ra,rb,xa,xb⟩ := rec x (mem_filter.mp hd).1
    obtain ⟨sa,sb,ya,yb⟩ := rec (f x) (hf x hd)
    have one := chord_record ps rfl ra sa
    have two := chord_record pq rfl rb sb
    rw [ex,xa,ya] at one
    rw [ey,xb,yb] at two
    exact ⟨xa ▸ dist_nonneg,lt x hd,one,two⟩
  have step (x) (hx : x ∈ G) (y) (hy : y ∈ G) (l : x < y) :
      T ≤ g y-g x ∧ g y-g x ≤ 4*n :=
    ⟨le_of_not_gt (fun h => (mem_filter.mp hx).2 ⟨y,(mem_filter.mp hy).1,l,h.le⟩),
      (inc x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 l).2.1⟩
  have gc := pack G g pt (show 0 ≤ 4*n by positivity) (by
    intro x hx y hy h
    rcases h.lt_or_gt with l|l
    · exact le_abs.mpr (Or.inr (by linarith only [(step x hx y hy l).1]))
    exact le_abs.mpr (Or.inl (step y hy x hx l).1)) (by
    intro x hx y hy
    rcases lt_trichotomy x y with l|l|l
    · obtain ⟨r,s⟩ := step x hx y hy l
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    · rw [l,sub_self,abs_zero]; positivity
    obtain ⟨r,s⟩ := step y hy x hx l
    exact abs_le.mpr ⟨by linarith,by linarith⟩)
  rw [card_product,Nat.cast_mul] at dc
  rw [← sum]
  linarith only [gc,mul_le_mul_of_nonneg_left dc pt.le]

/-- Two pins at different positive radii have few common distances to
a single circle. The estimate is independent of how close the radii are. -/
theorem circle_overlap {S : Finset ℝ²} (sep : DistancesSeparated S)
    {o p q : ℝ²} {R n T : ℝ} (hn : 0 ≤ n) (pt : 1 ≤ T) (rt : T < 2*R)
    (circle : ∀ x ∈ S, dist x o=R) (top : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ n)
    (ne : dist o p ≠ dist o q) (ps : 0 < dist o p) (pq : 0 < dist o q) :
    T*((S.image (dist p) ∩ S.image (dist q)).card : ℝ) ≤ 16*(4*n+T*(1+2*T^2)) := by
  classical
  let B := ((finite_spectrum S).toFinset).filter (· ≤ T)
  have tp : 0 < T := by linarith
  have inside (z) (hz : z ∈ B) : 1 ≤ z ∧ z ≤ T := by
    obtain ⟨h,l⟩ := mem_filter.mp hz
    rw [Set.Finite.mem_toFinset] at h
    obtain ⟨a,ha,b,hb,d,rfl⟩ := h
    exact ⟨positive_gap sep ha hb d,l⟩
  have bn : (B.card : ℝ) ≤ T := by
    have h := interval B id zero_lt_one (by
      intro x hx y hy d
      have h := (mem_filter.mp hx).1
      have k := (mem_filter.mp hy).1
      rw [Set.Finite.mem_toFinset] at h k
      obtain ⟨a,ha,b,hb,_,rfl⟩ := h
      obtain ⟨z,hz,w,hw,_,rfl⟩ := k
      exact sep a b z w ha hb hz hw d) 1 T (by linarith) inside
    linarith only [h]
  have mem (x) (hx : x ∈ S) (y) (hy : y ∈ S) (d : x ≠ y) (l : dist x y ≤ T) :
      dist x y ∈ B := by
    refine mem_filter.mpr ⟨?_,l⟩
    rw [Set.Finite.mem_toFinset]
    exact ⟨x,hx,y,hy,d,rfl⟩
  obtain ⟨X,Y,xy,c1,l1⟩ := chart o p rfl
  obtain ⟨U,V,uv,c2,l2⟩ := chart o q rfl
  let F := S.image (dist p) ∩ S.image (dist q)
  have source (x) (hx : x ∈ F) : ∃ a ∈ S, ∃ b ∈ S, dist a p=x ∧ dist b q=x := by
    obtain ⟨a,ha,ea⟩ := mem_image.mp (mem_inter.mp hx).1
    obtain ⟨b,hb,eb⟩ := mem_image.mp (mem_inter.mp hx).2
    exact ⟨a,ha,b,hb,by rw [dist_comm,ea],by rw [dist_comm,eb]⟩
  choose! a ha b hb d using source
  let tag := fun x => (decide (X (a x)<0),decide (Y (a x)<0),
    decide (U (b x)<0),decide (V (b x)<0))
  obtain ⟨G,sub,num,i,_,same⟩ := bucket F univ univ_nonempty tag (fun x _ => mem_univ _)
  have count : (F.card : ℝ) ≤ 16*G.card := by
    norm_num at num
    exact_mod_cast num
  let u := fun x => (X (a x)+(if X (a x)<0 then |Y (a x)| else -|Y (a x)|))/dist o p
  let v := fun x => (U (b x)+(if U (b x)<0 then |V (b x)| else -|V (b x)|))/dist o q
  have main := arc_count G B a b (fun x => u x+v x) hn tp rt ne ps pq
    (fun z hz => ⟨zero_lt_one.trans_le (inside z hz).1,(inside z hz).2⟩)
    (fun x hx => ⟨circle _ (ha x (sub hx)),circle _ (hb x (sub hx)),d x (sub hx)⟩) (by
      intro x hx y hy lt
      have h := (same x hx).trans (same y hy).symm
      unfold tag at h
      simp only [Prod.mk.injEq,decide_eq_decide] at h
      have ax := ha x (sub hx)
      have ay := ha y (sub hy)
      have bx := hb x (sub hx)
      have by' := hb y (sub hy)
      have e : dist (a x) p < dist (a y) p := by rw [(d x (sub hx)).1,(d y (sub hy)).1]; exact lt
      have f : dist (b x) q < dist (b y) q := by rw [(d x (sub hx)).2,(d y (sub hy)).2]; exact lt
      have r : dist (a x) (a y) ≤ u y-u x ∧ u y-u x ≤ 2*n :=
        circle_order ps hn xy c1 l1 _ _ (circle _ ax) (circle _ ay) (top _ ax _ ay) h.1 h.2.1 e
      have t : dist (b x) (b y) ≤ v y-v x ∧ v y-v x ≤ 2*n :=
        circle_order pq hn uv c2 l2 _ _ (circle _ bx) (circle _ by') (top _ bx _ by') h.2.2.1 h.2.2.2 f
      have ra := dist_nonneg.trans r.1
      have rb := dist_nonneg.trans t.1
      refine ⟨by linarith only [ra,rb],by linarith only [r.2,t.2],?_⟩
      intro step
      exact ⟨mem _ ax _ ay (fun j => e.ne (by rw [j])) (by linarith only [step,r.1,rb]),
        mem _ bx _ by' (fun j => f.ne (by rw [j])) (by linarith only [step,t.1,ra])⟩)
  change T*(F.card : ℝ) ≤ _
  linarith only [main,mul_le_mul_of_nonneg_left count tp.le,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) bn 2) tp.le]

lemma circle_list {S : Finset ℝ²} {o p : ℝ²} {R : ℝ}
    (circ : ∀ x ∈ S, dist x o=R) (pos : 0 < dist o p) :
    S.card ≤ 2*(S.image (dist p)).card := by
  classical
  obtain ⟨X,Y,xy,c,l⟩ := chart o p rfl
  let f := fun x => (decide (Y x < 0),dist p x)
  have inj : Set.InjOn f S := by
    intro x hx y hy e
    unfold f at e
    simp only [Prod.mk.injEq,decide_eq_decide] at e
    have a := l x
    have b := l y
    rw [dist_comm x p,e.2,dist_comm p y,circ _ hx] at a
    rw [circ _ hy] at b
    have ex : X x=X y := by linarith only [a,b]
    have d := c x
    have g := c y
    rw [circ _ hx,ex] at d
    rw [circ _ hy] at g
    have ey := abs_inj (show Y x^2=Y y^2 by linarith only [d,g]) e.1
    have z := xy x y
    rw [ex,ey,sub_self,sub_self] at z
    by_contra ne
    have h := dist_pos.mpr ne
    exact (show 0 < dist o p^2*dist x y^2 by positivity).ne' (by simpa using z)
  have h := card_le_card_of_injOn (s:=S) (t:=(univ : Finset Bool) ×ˢ S.image (dist p))
    f (fun x hx => mem_product.mpr ⟨mem_univ _,mem_image_of_mem _ hx⟩) inj
  simpa using h

lemma radius_count {A S : Finset ℝ²} (sub : S ⊆ A) (s : DistancesSeparated A)
    {o : ℝ²} {R n T t : ℝ} (hn : 0 < n) (pt : 1 ≤ T) (rt : T < 2*R)
    (circ : ∀ x ∈ S, dist x o=R) (top : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ n)
    (non : ∀ x ∈ A, 0 < dist o x)
    (ht : 1 ≤ t) (many : 2*n ≤ t*S.card)
    (size : 32*t^2*(4*n+T*(1+2*T^2)) ≤ T*n)
    {F : Finset ℝ} (cnt : (F.card : ℝ) ≤ n)
    (all : ∀ x ∈ A, ∀ y ∈ A, dist x y ∈ F) :
    ((A.image (dist o)).card : ℝ) ≤ 2*t^2 := by
  classical
  let I := A.image (dist o)
  have repr (r) (hr : r ∈ I) : ∃ p ∈ A, dist o p=r := mem_image.mp hr
  choose! p hp dp using repr
  let L := fun r => S.image (dist (p r))
  have ss : DistancesSeparated S := fun a b c d ha hb hc hd =>
    s a b c d (sub ha) (sub hb) (sub hc) (sub hd)
  refine list_count I L F hn ht cnt ?_ ?_ ?_
  · intro x hx z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    exact all _ (hp x hx) a (sub ha)
  · intro x hx
    have h : (S.card : ℝ) ≤ 2*(L x).card := by
      unfold L
      exact_mod_cast circle_list circ (non _ (hp _ hx))
    linarith only [many,mul_le_mul_of_nonneg_left h (zero_le_one.trans ht)]
  intro x hx y hy ne
  have d : dist o (p x) ≠ dist o (p y) := by rw [dp x hx,dp y hy]; exact ne
  have h := circle_overlap ss hn.le pt rt circ (fun a ha b hb => top a (sub ha) b (sub hb))
    d (non _ (hp _ hx)) (non _ (hp _ hy))
  unfold L
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le pt)
  linarith only [size,mul_le_mul_of_nonneg_left h (sq_nonneg t)]

/-- A farthest point from any one fixed anchor sees all anchors at
distinct distances when the occupied diameter is smaller than the radius. -/
lemma arc_endpoint {S : Finset ℝ²} (ne : S.Nonempty) {o : ℝ²} {R n : ℝ}
    (big : n < R) (circ : ∀ a ∈ S, dist a o=R)
    (top : ∀ a ∈ S, ∀ b ∈ S, dist a b ≤ n) :
    ∃ x ∈ S, (S.image (dist x)).card=S.card := by
  classical
  obtain ⟨y,hy⟩ := ne
  obtain ⟨x,hx,far⟩ := S.exists_max_image (dist y) ⟨y,hy⟩
  have rx := circ _ hx
  obtain ⟨X,Y,m,c,l⟩ := chart o x ((dist_comm _ _).trans rx)
  have pr := dist_nonneg.trans_lt ((top y hy x hx).trans_lt big)
  have cy := l y
  have cx := l x
  rw [circ _ hy] at cy
  rw [dist_self,rx] at cx
  have nx : X x= -R^2 := by linarith only [cx]
  have ny : X y < 0 := by
    linarith only [cy,(sq_lt_sq₀ dist_nonneg pr.le).mpr ((top y hy x hx).trans_lt big),sq_pos_of_pos pr]
  have zx : Y x=0 := by
    have h := c x
    rw [nx,rx] at h
    exact sq_eq_zero_iff.mp (by linarith only [h])
  refine ⟨x,hx,card_image_of_injOn ?_⟩
  intro a ha b hb e
  change dist x a=dist x b at e
  rw [dist_comm,dist_comm x b] at e
  have ca := c a
  have cb := c b
  have ea := l a
  have eb := l b
  rw [circ _ ha] at ca ea
  rw [circ _ hb] at cb eb
  have ex : X a=X b := by rw [e] at ea; linarith only [ea,eb]
  rw [← ex] at cb
  have ey : Y a^2=Y b^2 := by linarith only [ca,cb]
  by_contra ab
  have pos := dist_pos.mpr ab
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ey with d|d
  · have g := m a b
    rw [ex,d,sub_self,sub_self] at g
    exact (show 0 < R^2*dist a b^2 by positivity).ne' (by simpa using g)
  have p : 0 < dist a x := dist_pos.mpr (by
    intro j
    have k : b=x := dist_eq_zero.mp (by rw [← e,j,dist_self])
    exact ab (j.trans k.symm))
  have up (z) (hz : z ∈ S) :
      (X y-X z)^2+(Y y-Y z)^2 ≤ (X y+R^2)^2+(Y y)^2 := by
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (far z hz) 2) (sq_nonneg R)
    rwa [m,m,nx,zx,sub_neg_eq_add,sub_zero] at h
  have f := up b hb
  rw [←ex,←neg_eq_iff_eq_neg.mpr d] at f
  have h : 0 < X a+R^2 := by linarith only [ea,sq_pos_of_pos p]
  linarith only [mul_neg_of_neg_of_pos ny h,ca,f,up a ha]

lemma coord_bound {a b c d R : ℝ} (pr : 0 < R)
    (p : a^2+b^2=R^2*R^2) (q : c^2+d^2=R^2*R^2)
    (h : 2*a ≤ -R^2) (k : 2*c ≤ -R^2) : |a-c| ≤ 2*|b-d| := by
  have le : R^2 ≤ |a+c| := le_abs.mpr (Or.inr (by linarith only [h,k]))
  have t : |b+d| ≤ 2*R^2 := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs]
    linarith only [p,q,sq_nonneg (b-d),sq_nonneg a,sq_nonneg c]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos pr)
  calc
    _ ≤ |a+c| * |a-c| := mul_le_mul_of_nonneg_right le (abs_nonneg _)
    _ = |b+d| * |b-d| := by
      rw [← abs_mul,← abs_mul,show (a+c)*(a-c)= -((b+d)*(b-d)) by linarith only [p,q],abs_neg]
    _ ≤ 2*R^2*|b-d| := mul_le_mul_of_nonneg_right t (abs_nonneg _)
    _ = _ := by ring

lemma arc_projection {S : Finset ℝ²} (ne : S.Nonempty) {o : ℝ²} {R n : ℝ}
    (big : n < R) (circ : ∀ a ∈ S, dist a o=R)
    (top : ∀ a ∈ S, ∀ b ∈ S, dist a b ≤ n) :
    ∃ f : ℝ² → ℝ, ∀ a ∈ S, ∀ b ∈ S, dist a b ≤ |f a-f b| ∧ |f a-f b| ≤ 3*n := by
  obtain ⟨x,hx⟩ := ne
  have pr := dist_nonneg.trans_lt ((top x hx x hx).trans_lt big)
  obtain ⟨X,Y,m,c,l⟩ := chart o x ((dist_comm _ _).trans (circ _ hx))
  have pt (z) (hz : z ∈ S) : X z^2+Y z^2=R^2*R^2 ∧ 2*X z ≤ -R^2 := by
    have p := c z
    have h := l z
    rw [circ _ hz] at h p
    exact ⟨p,by linarith only [h,pow_le_pow_left₀ dist_nonneg ((top z hz x hx).trans big.le) 2]⟩
  refine ⟨fun a => 3*Y a/R,?_⟩
  intro a ha b hb
  have e := coord_bound pr (pt a ha).1 (pt b hb).1 (pt a ha).2 (pt b hb).2
  rw [div_sub_div_same,←mul_sub,abs_div,abs_of_pos pr,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<3),
    le_div_iff₀ pr,div_le_iff₀ pr]
  have nn := dist_nonneg.trans (top a ha b hb)
  have t := pow_le_pow_left₀ (abs_nonneg _) e 2
  rw [mul_pow,sq_abs,sq_abs] at t
  constructor
  · rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,mul_pow,sq_abs]
    linarith only [t,m a b,sq_nonneg (Y a-Y b)]
  rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,mul_pow,mul_pow,sq_abs]
  linarith only [m a b,sq_nonneg (X a-X b),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (top a ha b hb) 2) (sq_nonneg R)]

lemma scale_turn {o x y : ℝ²} {c t : ℝ} (ct : c^2+t^2=1)
    (u : y 0-o 0=c*(x 0-o 0)-t*(x 1-o 1))
    (v : y 1-o 1=t*(x 0-o 0)+c*(x 1-o 1)) :
    dist x y^2 = 2*(1-c)*dist x o^2 := by
  rw [sqdist,sqdist,show x 0-y 0=(x 0-o 0)-(y 0-o 0) by ring,
    show x 1-y 1=(x 1-o 1)-(y 1-o 1) by ring,u,v]
  linear_combination ((x 0-o 0)^2+(x 1-o 1)^2)*ct

lemma cross_ratio {a b x y o : ℝ²} {R r : ℝ} (pr : 0 < R) (sr : 0 < r)
    (ha : dist a o=R) (hb : dist b o=r) (hx : dist x o=R) (hy : dist y o=r)
    (h : dist a b=dist x y)
    (sign : (a 0-o 0)*(b 1-o 1)-(a 1-o 1)*(b 0-o 0)<0 ↔
      (x 0-o 0)*(y 1-o 1)-(x 1-o 1)*(y 0-o 0)<0) :
    dist a x*r=dist b y*R := by
  have pa : 0 < (a 0-o 0)^2+(a 1-o 1)^2 := by rw [←sqdist,ha]; positivity
  have e : (x 0-o 0)^2+(x 1-o 1)^2=(a 0-o 0)^2+(a 1-o 1)^2 := by
    rw [←sqdist,←sqdist,ha,hx]
  obtain ⟨c,t,ct,u,v,map⟩ := base_rotation pa e
  obtain ⟨l,k⟩ := map _ _ _ _ (by rw [←sqdist,←sqdist,hb,hy]) (by
    have g : dist a b^2=dist x y^2 := by rw [h]
    rw [sqdist,sqdist] at g
    linear_combination g) sign
  rw [← sq_eq_sq₀ (by positivity) (by positivity),mul_pow,mul_pow,scale_turn ct u v,
    scale_turn ct l k,ha,hb]
  ring

lemma cross_spacing {A : Finset ℝ²} (s : DistancesSeparated A)
    {o : ℝ²} {R r n m : ℝ} (pr : 0 < R) (_sr : 0 < r) (pos : 0 < n)
    (ne : R ≠ r) (big : m*n ≤ R)
    (top : ∀ p ∈ A, ∀ q ∈ A, dist p q ≤ n)
    {a b x y : ℝ²} (ha : a ∈ A) (hb : b ∈ A) (hx : x ∈ A) (hy : y ∈ A)
    (aa : dist a o=R) (bb : dist b o=r)
    (d : dist a x*r=dist b y*R) (sep : (a,b) ≠ (x,y)) :
    m ≤ dist a x := by
  have diff : dist a x ≠ dist b y := by
    intro h
    have z : dist a x=0 := by
      by_contra nz
      exact ne (mul_left_cancel₀ nz (by rw [d,←h]))
    exact sep (Prod.ext (dist_eq_zero.mp z) (dist_eq_zero.mp (h.symm.trans z)))
  have low := s a x b y ha hx hb hy diff
  have high : |R-r| ≤ n := by
    rw [←aa,←bb]
    exact (abs_dist_sub_le a b o).trans (top a ha b hb)
  have eq : R*(dist a x-dist b y)=dist a x*(R-r) := by linarith only [d]
  have z := congrArg abs eq
  rw [abs_mul,abs_mul,abs_of_pos pr,abs_of_nonneg dist_nonneg] at z
  apply le_of_mul_le_mul_right _ pos
  calc
    _ ≤ R := big
    _ ≤ R*|dist a x-dist b y| := le_mul_of_one_le_right pr.le low
    _ = _ := z
    _ ≤ _ := mul_le_mul_of_nonneg_left high dist_nonneg

lemma two_radii {A S U : Finset ℝ²} (s : DistancesSeparated A)
    (sub : S ⊆ A) (sub' : U ⊆ A) (non : S.Nonempty)
    {o : ℝ²} {R r n m : ℝ} (big : m*n ≤ R) (far : n < R) (sr : 0 < r)
    (pos : 0 < n) (pm : 0 < m) (ne : R ≠ r)
    (circ : ∀ a ∈ S, dist a o=R) (circ' : ∀ a ∈ U, dist a o=r)
    (top : ∀ p ∈ A, ∀ q ∈ A, dist p q ≤ n)
    {F : Finset ℝ} (cnt : (F.card : ℝ) ≤ n)
    (all : ∀ x ∈ A, ∀ y ∈ A, dist x y ∈ F) :
    m*S.card*U.card ≤ 2*n*(3*n+m) := by
  classical
  obtain ⟨f,ctrl⟩ := arc_projection non far circ (fun a ha b hb => top _ (sub ha) _ (sub hb))
  let code := fun z : ℝ² × ℝ² =>
    (dist z.1 z.2,decide ((z.1 0-o 0)*(z.2 1-o 1)-(z.1 1-o 1)*(z.2 0-o 0)<0))
  have pv : 0 < R := pos.trans far
  have bnd : ((S ×ˢ U).card : ℝ) ≤ ((F ×ˢ (univ : Finset Bool)).card : ℝ)*((3*n+m)/m) := by
    refine count_bins (S ×ˢ U) _ code (fun z hz => mem_product.mpr
      ⟨all _ (sub (mem_product.mp hz).1) _ (sub' (mem_product.mp hz).2),mem_univ _⟩) ?_
    intro i _
    rw [le_div_iff₀ pm,mul_comm]
    refine pack _ (fun z => f z.1) pm (show 0 ≤ 3*n by positivity) ?_ ?_
    · rintro ⟨a,b⟩ ha ⟨x,y⟩ hx diff
      obtain ⟨h,k⟩ := mem_filter.mp ha
      obtain ⟨j,l⟩ := mem_filter.mp hx
      obtain ⟨ap,bp⟩ := mem_product.mp h
      obtain ⟨xp,yp⟩ := mem_product.mp j
      have e := k.trans l.symm
      simp only [code,Prod.mk.injEq,decide_eq_decide] at e
      have eq := cross_ratio pv sr (circ a ap) (circ' b bp) (circ x xp) (circ' y yp) e.1 e.2
      exact (cross_spacing s pv sr pos ne big top (sub ap) (sub' bp) (sub xp) (sub' yp)
        (circ a ap) (circ' b bp) eq diff).trans (ctrl a ap x xp).1
    intro z hz w hw
    exact (ctrl _ (mem_product.mp (mem_filter.mp hz).1).1 _ (mem_product.mp (mem_filter.mp hw).1).1).2
  rw [card_product,card_product,Nat.cast_mul,Nat.cast_mul,card_univ,Fintype.card_bool,Nat.cast_ofNat,
    ← mul_div_assoc,le_div_iff₀ pm] at bnd
  linarith only [bnd,mul_le_mul_of_nonneg_right cnt (show 0 ≤ 3*n+m by positivity)]

lemma circle_mass {A S : Finset ℝ²} (s : DistancesSeparated A)
    (sub : S ⊆ A) (non : S.Nonempty)
    {o : ℝ²} {R n t : ℝ} (big : 100*t^3*n ≤ R) (far : n < R)
    (pos : 0 < n) (ht : 1 ≤ t) (size : 100*t^3 ≤ n)
    (circ : ∀ a ∈ S, dist a o=R) (full : ∀ x ∈ A, dist x o=R → x ∈ S)
    (none : ∀ x ∈ A, 0 < dist o x)
    (top : ∀ p ∈ A, ∀ q ∈ A, dist p q ≤ n)
    {F : Finset ℝ} (cnt : (F.card : ℝ) ≤ n)
    (all : ∀ x ∈ A, ∀ y ∈ A, dist x y ∈ F)
    (many : 2*n ≤ t*S.card) (num : ((A.image (dist o)).card : ℝ) ≤ 2*t^2)
    (an : (A.card : ℝ) = n) : 3*n ≤ 4*S.card := by
  classical
  have tp := zero_lt_one.trans_le ht
  obtain ⟨a,ha⟩ := non
  have ne : (A.image (dist o)).Nonempty := ⟨_,mem_image_of_mem _ (sub ha)⟩
  obtain ⟨U,inc,k,r,hr,cr⟩ := bucket (A \ S) _ ne (dist o)
    (fun x hx => mem_image_of_mem _ (mem_sdiff.mp hx).1)
  have su : U ⊆ A := inc.trans sdiff_subset
  have out : ((A \ S).card : ℝ) + S.card = n := by
    rw [←an,←Nat.cast_add,card_sdiff_add_card_eq_card sub]
  have up : ((A \ S).card : ℝ) ≤ 2*t^2*U.card :=
    (show ((A \ S).card : ℝ) ≤ (A.image (dist o)).card*(U.card : ℝ) by exact_mod_cast k).trans
      (mul_le_mul_of_nonneg_right num (Nat.cast_nonneg _))
  by_contra! small
  have lo : n ≤ 8*t^2*U.card := by linarith only [up,out,small]
  have un : U.Nonempty := by
    by_contra! h
    rw [h,card_empty,Nat.cast_zero,mul_zero] at lo
    exact pos.not_ge lo
  obtain ⟨x,hx⟩ := un
  have c (y) (hy : y ∈ U) : dist y o=r := (dist_comm _ _).trans (cr y hy)
  have pr : 0 < r := (none x (su hx)).trans_eq (cr x hx)
  have d : R ≠ r := fun e => (mem_sdiff.mp (inc hx)).2 (full x (su hx) ((c x hx).trans e.symm))
  have m := two_radii s sub su ⟨a,ha⟩ big far pr pos (by positivity) d circ c top cnt all
  have prod := mul_le_mul many lo pos.le (by positivity)
  linarith only [prod,m,mul_le_mul_of_nonneg_left size pos.le,sq_pos_of_pos pos]

lemma dominant_arc {A S : Finset ℝ²} (s : DistancesSeparated A)
    (sub : S ⊆ A) (non : S.Nonempty)
    {o : ℝ²} {R n T : ℝ} (big : n < R) (hn : 0 < n) (pt : 1 ≤ T) (rt : T < 2*R)
    (circ : ∀ x ∈ S, dist x o=R) (full : ∀ x ∈ A, dist x o=R → x ∈ S)
    (none : ∀ x ∈ A, 0 < dist o x)
    (top : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ n)
    {F : Finset ℝ} (cnt : (F.card : ℝ) ≤ n)
    (all : ∀ x ∈ A, ∀ y ∈ A, dist x y ∈ F)
    (mass : 3*n ≤ 4*S.card) (small : 128*(4*n+T*(1+2*T^2)) < T*n) :
    (A.card : ℝ)-1 ≤ diam (A : Set ℝ²) := by
  classical
  have ss : DistancesSeparated S := fun a b c d ha hb hc hd =>
    s a b c d (sub ha) (sub hb) (sub hc) (sub hd)
  have st := fun x (hx : x ∈ S) y (hy : y ∈ S) => top x (sub hx) y (sub hy)
  obtain ⟨x,hx,inj⟩ := arc_endpoint non big circ st
  let L := fun p => S.image (dist p)
  have lists (p) (hp : p ∈ A) : L p ⊆ F := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    exact all p hp w (sub hw)
  have ax := sub hx
  have eq : A=S := by
    refine Subset.antisymm ?_ sub
    intro y hy
    apply full y hy
    by_contra d
    have e : dist o x ≠ dist o y := by rw [dist_comm,dist_comm o y,circ _ hx]; exact fun h => d h.symm
    have h := circle_overlap ss hn.le pt rt circ st e (none x ax) (none y hy)
    have few : 8*((L x ∩ L y).card : ℝ) < n := by
      apply lt_of_mul_lt_mul_left _ (zero_le_one.trans pt)
      unfold L
      linarith only [small,h]
    have a : (L x).card = S.card := inj
    have b : (S.card : ℝ) ≤ 2*(L y).card := by exact_mod_cast circle_list circ (none _ hy)
    have c : ((L x ∪ L y).card : ℝ) ≤ n :=
      (Nat.cast_le.mpr (card_le_card (union_subset (lists x ax) (lists y hy)))).trans cnt
    have u := card_union_add_card_inter (L x) (L y)
    rw [a] at u
    have v : ((L x ∪ L y).card : ℝ)+(L x ∩ L y).card = (S.card : ℝ)+(L y).card := by
      exact_mod_cast u
    linarith only [b,c,few,mass,v]
  have li := interval (L x) id zero_lt_one (by
    intro u hu v hv d
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
    exact s x a x b ax (sub ha) ax (sub hb) d) 0 (diam (A : Set ℝ²))
    (by linarith [show 0 ≤ diam (A : Set ℝ²) from diam_nonneg]) (by
      intro z hz
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
      exact ⟨dist_nonneg,dist_le_diam_of_mem A.finite_toSet.isBounded ax (sub ha)⟩)
  change (A.card : ℝ)-1 ≤ _
  unfold L at li
  rw [inj,←eq] at li
  linarith only [li]

/-- Explicit large-circle exclusion. The number of points, the radius,
and the occupied proportion are allowed to vary simultaneously. -/
theorem large_circle {A : Finset ℝ²} (s : DistancesSeparated A)
    (o : ℝ²) {R t : ℝ} (ht : 1 ≤ t)
    (size : (1024*t^2)^3 ≤ (A.card : ℝ))
    (radius : 100*t^3*A.card ≤ R)
    (many : 2*(A.card : ℝ) ≤ t*(A.filter (fun p => dist p o=R)).card) :
    (A.card : ℝ)-1 ≤ diam (A : Set ℝ²) := by
  classical
  by_contra! bad
  let n := (A.card : ℝ)
  let S := A.filter (fun p => dist p o=R)
  let T := 1024*t^2
  have tp := zero_lt_one.trans_le ht
  have t2 : 1 ≤ t^2 := one_le_pow₀ ht
  have t3 : 1 ≤ t^3 := one_le_pow₀ ht
  have pt : 1 ≤ T := by unfold T; linarith only [t2]
  have tn : T ≤ n := (show T ≤ T^3 by simpa using pow_le_pow_right₀ pt (by decide : 1 ≤ 3)).trans size
  have pn := (zero_lt_one.trans_le pt).trans_le tn
  have far : n < R := lt_of_lt_of_le
    (show n < 100*t^3*n by linarith only [pn,mul_le_mul_of_nonneg_right t3 pn.le]) radius
  have rt : T < 2*R := by linarith only [tn,far,pn]
  have top (a) (ha : a ∈ A) (b) (hb : b ∈ A) : dist a b ≤ n := by
    change diam (A : Set ℝ²) < n-1 at bad
    exact (dist_le_diam_of_mem A.finite_toSet.isBounded ha hb).trans (by linarith only [bad])
  change 2*n ≤ t*S.card at many
  have non : S.Nonempty := by
    by_contra! h
    rw [h,card_empty,Nat.cast_zero,mul_zero] at many
    linarith only [many,pn]
  have sub : S ⊆ A := filter_subset _ _
  have circ (a) (ha : a ∈ S) := (mem_filter.mp ha).2
  have full (x) (hx : x ∈ A) (h : dist x o=R) : x ∈ S := mem_filter.mpr ⟨hx,h⟩
  have none (x) (hx : x ∈ A) : 0 < dist o x := by
    obtain ⟨a,ha⟩ := non
    apply dist_pos.mpr
    intro eq
    have h := top a (sub ha) x hx
    rw [← eq,circ a ha] at h
    exact far.not_ge h
  obtain ⟨F,count,all,_⟩ := distance_records s bad
  have cnt : (F.card : ℝ) ≤ n := Nat.cast_le.mpr count
  have z : T^3 ≤ n := size
  have up : 4*n+T*(1+2*T^2) ≤ 7*n := by linarith only [z,tn]
  have ratio : 32*t^2*(4*n+T*(1+2*T^2)) ≤ T*n := by
    have h := mul_le_mul_of_nonneg_left up (sq_nonneg t)
    change _ ≤ 1024*t^2*n
    linarith only [h,mul_nonneg (sq_nonneg t) pn.le]
  have num := radius_count sub s pn pt rt circ top none ht many ratio cnt all
  have aux : 100*t^3 ≤ n := by
    have g := pow_le_pow_right₀ ht (by decide : 3 ≤ 6)
    unfold T at z
    linarith only [z,g,t3]
  have mass := circle_mass s sub non radius far pn ht aux circ full none top cnt all many num rfl
  apply bad.not_ge
  apply dominant_arc s sub non far pn pt rt circ full none top cnt all mass
  have tt : 1024 ≤ T := by unfold T; linarith only [t2]
  linarith only [up,mul_le_mul_of_nonneg_right tt pn.le,pn]

-- Linear mass in a square-root strip forces rich translations. The proof
-- is self-contained, including the shared strip and rank lemmas from H3.
-- A single signed scalar projection bounds the length of a rich vector.
lemma many_bases {P A B : Finset ℝ²} {F : Finset ℝ}
    (sa : A ⊆ P) (sb : B ⊆ P)
    (bound : F.card ≤ P.card) (allF : ∀ x ∈ P, ∀ y ∈ P, dist x y ∈ F)
    (n : 0 < P.card) {t : ℕ} (a : P.card ≤ t*A.card) (b : P.card ≤ t*B.card) :
    ∃ U ⊆ A ×ˢ B, ∃ d : ℝ, (∀ e ∈ U, dist e.1 e.2 = d) ∧ P.card ≤ t^2 * U.card := by
  classical
  let E := A ×ˢ B
  let f := fun e : ℝ² × ℝ² => dist e.1 e.2
  have maps (e) (he : e ∈ E) : f e ∈ F :=
    allF _ (sa (mem_product.mp he).1) _ (sb (mem_product.mp he).2)
  obtain ⟨p,hp⟩ := card_pos.mp n
  obtain ⟨d,_,maxi⟩ := F.exists_max_image (fun d => (E.filter (fun e => f e=d)).card)
    ⟨_,allF p hp p hp⟩
  let U := E.filter (fun e => f e=d)
  have cnt : E.card ≤ U.card*F.card := card_le_mul_card_image_of_maps_to maps _ maxi
  refine ⟨U,filter_subset _ _,d,fun e he => (mem_filter.mp he).2,?_⟩
  apply Nat.le_of_mul_le_mul_right _ n
  calc
    _ ≤ t*A.card*(t*B.card) := Nat.mul_le_mul a b
    _ = t^2*E.card := by unfold E; rw [card_product]; ring
    _ ≤ t^2*(U.card*P.card) := Nat.mul_le_mul_left _ (cnt.trans (Nat.mul_le_mul_left _ bound))
    _ = _ := by ring

lemma triangle_book {F : Finset ℝ} (sep : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → 1 ≤ |u-v|)
    (d : ℝ) (K : ℕ) :
    ∃ T : Finset (ℝ × ℝ × Bool), T.card ≤ 2*(K+1)*F.card ∧
      ∀ u ∈ F, ∀ v ∈ F, d ≤ u+v → u+v ≤ d+K → ∀ b : Bool, (u,v,b) ∈ T := by
  classical
  let T := (F ×ˢ (F ×ˢ (univ : Finset Bool))).filter
    (fun z => d ≤ z.1+z.2.1 ∧ z.1+z.2.1 ≤ d+K)
  refine ⟨T,?_,fun u hu v hv l r b => mem_filter.mpr
    ⟨mem_product.mpr ⟨hu,mem_product.mpr ⟨hv,mem_univ b⟩⟩,l,r⟩⟩
  apply card_le_mul_card_image_of_maps_to (f:=Prod.fst)
    (fun _ h => (mem_product.mp (mem_filter.mp h).1).1)
  intro u _
  let S := F.filter (fun v => d ≤ u+v ∧ u+v ≤ d+K)
  have num : S.card ≤ K+1 := by
    have cnt := interval S id zero_lt_one (fun v hv w hw =>
      sep v (mem_filter.mp hv).1 w (mem_filter.mp hw).1) (d-u) (d+K-u)
      (by linarith [(Nat.cast_nonneg (α:=ℝ) K)]) (by
        intro v hv
        have a := (mem_filter.mp hv).2
        change _ ≤ v ∧ v ≤ _
        constructor <;> linarith)
    exact_mod_cast (show (S.card : ℝ) ≤ (K : ℝ)+1 by linarith)
  let B := T.filter (fun z => z.1 = u)
  have sub : B ⊆ {u} ×ˢ (S ×ˢ (univ : Finset Bool)) := by
    rintro ⟨x,y,i⟩ h
    obtain ⟨h,e⟩ := mem_filter.mp h
    change x=u at e
    subst x
    obtain ⟨mem,a⟩ := mem_filter.mp h
    exact mem_product.mpr ⟨mem_singleton_self _,mem_product.mpr
      ⟨mem_filter.mpr ⟨(mem_product.mp (mem_product.mp mem).2).1,a⟩,mem_univ _⟩⟩
  apply (card_le_card sub).trans
  simpa [card_product,mul_comm] using Nat.mul_le_mul_left 2 num

/-- A signed pair of distances to a directed base identifies a unique
point. Collinear witnesses use the nonnegative sign. -/
lemma rigid_code (p q : ℝ² × ℝ²) (d : 0 < dist p.1 p.2)
    (base : dist q.1 q.2 = dist p.1 p.2)
    (code : (ℝ² × ℝ²) → ℝ² → ℝ × ℝ × Bool)
    (spec : ∀ e z, code e z =
      (dist z e.1,dist z e.2,decide ((e.2 0-e.1 0)*(z 1-e.1 1)-(e.2 1-e.1 1)*(z 0-e.1 0)<0))) :
    ∃ g : ℝ² → ℝ², g p.1=q.1 ∧ g p.2=q.2 ∧
      (∃ c s a b : ℝ, c^2+s^2=1 ∧ ∀ z, g z 0 = c*z 0-s*z 1+a ∧ g z 1 = s*z 0+c*z 1+b) ∧
      ∀ z w, code p z=code q w → g z=w := by
  have e := congrArg (fun x : ℝ => x^2) base
  change dist q.1 q.2^2 = dist p.1 p.2^2 at e
  rw [dist_comm,dist_comm p.1,sqdist,sqdist] at e
  have pos : 0 < (p.2 0-p.1 0)^2+(p.2 1-p.1 1)^2 := by
    rw [← sqdist,dist_comm]; positivity
  obtain ⟨c,s,hc,hu,hv,act⟩ := base_rotation pos e
  let g := fun z : ℝ² => !₂[c*(z 0-p.1 0)-s*(z 1-p.1 1)+q.1 0,
    s*(z 0-p.1 0)+c*(z 1-p.1 1)+q.1 1]
  have apply_g (z w : ℝ²)
      (a : w 0-q.1 0=c*(z 0-p.1 0)-s*(z 1-p.1 1))
      (b : w 1-q.1 1=s*(z 0-p.1 0)+c*(z 1-p.1 1)) : g z=w := by
    apply PiLp.ext
    intro i
    fin_cases i
    · exact (eq_sub_iff_add_eq.mp a.symm)
    · exact (eq_sub_iff_add_eq.mp b.symm)
  refine ⟨g,apply_g _ _ (by ring) (by ring),apply_g _ _ hu hv,?_,?_⟩
  · refine ⟨c,s,q.1 0-c*p.1 0+s*p.1 1,q.1 1-s*p.1 0-c*p.1 1,hc,?_⟩
    intro z
    constructor
    · change c*(z 0-p.1 0)-s*(z 1-p.1 1)+q.1 0 = _
      ring
    · change s*(z 0-p.1 0)+c*(z 1-p.1 1)+q.1 1 = _
      ring
  intro z w same
  rw [spec,spec] at same
  simp only [Prod.mk.injEq,decide_eq_decide] at same
  have a := congrArg (fun x : ℝ => x^2) same.1
  have b := congrArg (fun x : ℝ => x^2) same.2.1
  rw [sqdist,sqdist] at a b
  have pair := act (z 0-p.1 0) (z 1-p.1 1) (w 0-q.1 0) (w 1-q.1 1) a
    (by linarith only [b]) same.2.2
  exact apply_g _ _ pair.1 pair.2

lemma residue_spacing {x y h : ℕ} (eq : x%h = y%h) (lt : x < y) : x+h ≤ y := by
  have a := Nat.mod_add_div x h
  have b := Nat.mod_add_div y h
  have u : x/h < y/h := by
    by_contra! bad
    have := Nat.mul_le_mul_left h bad
    omega
  have := Nat.mul_le_mul_left h u
  rw [Nat.mul_succ] at this
  omega

/-- The excess jumps on a disjoint collection of rank intervals are summable.
Keep a large family on which each jump is at most a constant divided by n. -/
lemma small_steps {α : Type*} (T : Finset α) (lo hi : α → ℝ) {n H M : ℝ}
    (ph : 1 ≤ H) (pm : 1 ≤ M) (bn : 4*M ≤ n) (many : n ≤ M*T.card)
    (span : ∀ p ∈ T, 0 ≤ lo p ∧ lo p ≤ H)
    (disjoint : ∀ p ∈ T, ∀ q ∈ T, p ≠ q → hi p ≤ lo q ∨ hi q ≤ lo p) :
    ∃ U ⊆ T, n ≤ 2*M*U.card ∧ ∀ p ∈ U, n*(hi p-lo p) ≤ 4*M*H := by
  classical
  have pn : 0 < n := by linarith
  have mm : 0 < M := by linarith
  have hh : 0 < H := by linarith
  let G := fun p => n*(hi p-lo p) ≤ 4*M*H
  let B := T.filter (fun p => ¬ G p)
  have bad (p) (hp : p ∈ B) : 4*M*H < n*(hi p-lo p) := lt_of_not_ge (mem_filter.mp hp).2
  have bound := interval B (fun p => n*lo p) (r:=4*M*H) (by positivity) (by
    intro p hp q hq ne
    rcases disjoint p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 ne with l|l
    · exact le_abs.mpr (Or.inr (by linarith only [bad p hp,mul_le_mul_of_nonneg_left l pn.le]))
    · exact le_abs.mpr (Or.inl (by linarith only [bad q hq,mul_le_mul_of_nonneg_left l pn.le])))
    0 (n*H) (by positivity) (by
      intro p hp
      have l := span p (mem_filter.mp hp).1
      exact ⟨mul_nonneg pn.le l.1,mul_le_mul_of_nonneg_left l.2 pn.le⟩)
  have lim : 2*M*B.card ≤ n := by
    apply le_of_mul_le_mul_right _ hh
    linarith only [bound,mul_le_mul_of_nonneg_right bn hh.le]
  refine ⟨T.filter G,filter_subset _ _,?_,fun p hp => (mem_filter.mp hp).2⟩
  have add : ((T.filter G).card : ℝ)+B.card=T.card := by
    exact_mod_cast card_filter_add_card_filter_not (s:=T) G
  linarith only [lim,many,congrArg (fun x : ℝ => M*x) add]

/-- A dense family of lists over a linear-size alphabet has a list
with substantial overlaps with a positive fraction of all the others. -/
lemma popular_lists {α β : Type*} [DecidableEq β] (P : Finset α) (L : α → Finset β)
    (F : Finset β) {n t : ℝ} (hn : 0 < n) (ht : 1 ≤ t)
    (ne : P.Nonempty) (bound : (F.card : ℝ) ≤ t*n)
    (sub : ∀ p ∈ P, L p ⊆ F) (large : ∀ p ∈ P, n ≤ t*(L p).card)
    (cap : ∀ p ∈ P, ((L p).card : ℝ) ≤ n) :
    ∃ p ∈ P, ∃ U ⊆ P, (P.card : ℝ) ≤ 2*t^3*U.card ∧
      ∀ q ∈ U, n ≤ 2*t^3*((L p ∩ L q).card : ℝ) := by
  classical
  have pt : 0 < t := by linarith
  have pm : (0:ℝ) < P.card := by exact_mod_cast card_pos.mpr ne
  let f := fun (p : α) (z : β) => if z ∈ L p then (1 : ℝ) else 0
  let w := fun z => ∑ p ∈ P, f p z
  have count (S : Finset β) (hs : S ⊆ F) :
      (∑ z ∈ F, if z ∈ S then (1 : ℝ) else 0) = (S.card : ℝ) := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hs]
    simp
  have low : (P.card : ℝ)*n ≤ t * ∑ z ∈ F, w z := by
    unfold w
    rw [sum_comm,mul_sum]
    have h := sum_le_sum (s:=P) (f:=fun _ => n) (g:=fun p => t * ∑ z ∈ F, f p z)
      (fun p hp => by
        unfold f
        rw [count (L p) (sub p hp)]
        exact large p hp)
    simpa only [sum_const,nsmul_eq_mul] using h
  have eq : (∑ z ∈ F, w z ^ 2) = ∑ p ∈ P, ∑ q ∈ P, ((L p ∩ L q).card : ℝ) := by
    have expn : (∑ z ∈ F, w z ^ 2) = ∑ p ∈ P, ∑ q ∈ P, ∑ z ∈ F, f p z * f q z := by
      simp only [w,sq,sum_mul]
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => sum_comm)
    rw [expn]
    refine sum_congr rfl fun p hp => sum_congr rfl fun q _ => ?_
    rw [← count (L p ∩ L q) ((inter_subset_left).trans (sub p hp))]
    apply sum_congr rfl
    intro z _
    simp only [f,mem_inter]
    split_ifs <;> simp_all only [and_self, and_true, and_false,
      mul_zero,mul_one,not_true_eq_false]
  have cs := (sq_sum_le_card_mul_sum_sq (s:=F) (f:=w)).trans
    (mul_le_mul_of_nonneg_right bound (sum_nonneg fun _ _ => sq_nonneg _))
  by_contra! no
  have per (p) (hp : p ∈ P) :
      2*t^3 * (∑ q ∈ P, ((L p ∩ L q).card : ℝ)) < P.card*(2*n) := by
    let B := fun q => n ≤ 2*t^3*((L p ∩ L q).card : ℝ)
    let U := P.filter B
    have few : 2*t^3*(U.card : ℝ) < P.card := by
      by_contra! many
      obtain ⟨q,hq,bad⟩ := no p hp U (filter_subset _ _) many
      exact bad.not_ge (mem_filter.mp hq).2
    have perq (q) (hq : q ∈ P) :
        2*t^3*((L p ∩ L q).card : ℝ) ≤ n + if B q then 2*t^3*n else 0 := by
      split_ifs with u
      · have h : ((L p ∩ L q).card : ℝ) ≤ n :=
          (Nat.cast_le.mpr (card_le_card inter_subset_left)).trans (cap p hp)
        exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*t^3)).trans
          (le_add_of_nonneg_left hn.le)
      · rw [add_zero]; exact (lt_of_not_ge u).le
    have sum := sum_le_sum perq
    rw [← mul_sum,sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at sum
    unfold U at few
    linarith only [sum,mul_lt_mul_of_pos_right few hn]
  have up := sum_lt_sum_of_nonempty ne per
  rw [← mul_sum,← eq,sum_const,nsmul_eq_mul] at up
  have a := pow_le_pow_left₀ (show 0 ≤ (P.card : ℝ)*n by positivity) low 2
  linarith only [a,mul_le_mul_of_nonneg_left cs (sq_nonneg t),mul_lt_mul_of_pos_right up hn]

/-- Three separated boxes suffice. For every target base in U a different
direct rigid motion maps the same source base to that target, and matches
a positive proportion of the points of C to C. K bounds the triangle excess. -/
theorem rich_motions {P A B C : Finset ℝ²} (s : DistancesSeparated P)
    (bad : diam (P : Set ℝ²) < (P.card : ℝ)-1)
    (sa : A ⊆ P) (sb : B ⊆ P) (sc : C ⊆ P)
    {K t : ℕ} (ht : 2*(K+1) ≤ t)
    (ha : P.card ≤ t*A.card) (hb : P.card ≤ t*B.card) (hc : P.card ≤ t*C.card)
    (apart : ∀ a ∈ A, ∀ b ∈ B, a ≠ b)
    (excess : ∀ a ∈ A, ∀ b ∈ B, ∀ z ∈ C,
      dist z a + dist z b ≤ dist a b + K) :
    ∃ p ∈ A ×ˢ B, ∃ U ⊆ A ×ˢ B, P.card ≤ 2*t^5*U.card ∧
      ∃ G : (ℝ² × ℝ²) → ℝ² → ℝ², Set.InjOn G (U : Set (ℝ² × ℝ²)) ∧ ∀ q ∈ U,
        G q p.1=q.1 ∧ G q p.2=q.2 ∧
        (∃ c s a b : ℝ, c^2+s^2=1 ∧ ∀ z, G q z 0=c*z 0-s*z 1+a ∧ G q z 1=s*z 0+c*z 1+b) ∧
        P.card ≤ 2*t^3*(C.filter (fun z => G q z ∈ C)).card := by
  classical
  have hn : 0 < (P.card : ℝ) := by linarith [show 0 ≤ diam (P : Set ℝ²) from diam_nonneg]
  have pos : 0 < P.card := by exact_mod_cast hn
  obtain ⟨F,bound,allF,sep⟩ := distance_records s bad
  obtain ⟨E,sub,d,base,large⟩ := many_bases sa sb bound allF pos ha hb
  have ne : E.Nonempty := card_pos.mp (Nat.pos_of_ne_zero fun h => by rw [h,mul_zero] at large; omega)
  let code := fun (e : ℝ² × ℝ²) (z : ℝ²) =>
    (dist z e.1,dist z e.2,decide ((e.2 0-e.1 0)*(z 1-e.1 1)-(e.2 1-e.1 1)*(z 0-e.1 0)<0))
  let L := fun e => C.image (code e)
  obtain ⟨T,small,member⟩ := triangle_book sep d K
  have tb : (T.card : ℝ) ≤ (t : ℝ)*P.card :=
    by exact_mod_cast small.trans (Nat.mul_le_mul ht bound)
  have ls (e) (he : e ∈ E) : L e ⊆ T := by
    obtain ⟨a,b⟩ := mem_product.mp (sub he)
    intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    apply member _ (allF _ (sc hz) _ (sa a)) _ (allF _ (sc hz) _ (sb b))
    · rw [← base e he,dist_comm z e.1]; exact dist_triangle _ _ _
    · rw [← base e he]; exact excess _ a _ b z hz
  have ep (e) (he : e ∈ E) : 0 < dist e.1 e.2 :=
    dist_pos.mpr (apart _ (mem_product.mp (sub he)).1 _ (mem_product.mp (sub he)).2)
  have lc (e) (he : e ∈ E) : (L e).card = C.card := by
    obtain ⟨g,_,_,_,act⟩ := rigid_code e e (ep e he) rfl code (fun _ _ => rfl)
    exact card_image_of_injOn (fun z _ w _ same => (act z z rfl).symm.trans (act z w same))
  obtain ⟨p,hp,U,subU,num,hits⟩ := popular_lists E L T hn
    (by exact_mod_cast (show 1 ≤ t by omega)) ne tb ls
    (fun e he => by rw [lc e he]; exact_mod_cast hc)
    (fun e he => by rw [lc e he]; exact_mod_cast card_le_card sc)
  have move (q) (hq : q ∈ U) := rigid_code p q (ep p hp)
    ((base q (subU hq)).trans (base p hp).symm) code (fun _ _ => rfl)
  choose! G first second rigid act using move
  refine ⟨p,sub hp,U,subU.trans sub,?_,G,?_,?_⟩
  · have c : E.card ≤ 2*t^3*U.card := by exact_mod_cast num
    apply large.trans
    exact (Nat.mul_le_mul_left _ c).trans_eq (by ring)
  · intro q hq z hz eq
    exact Prod.ext (by rw [← first q hq,← first z hz,eq])
      (by rw [← second q hq,← second z hz,eq])
  intro q hq
  refine ⟨first q hq,second q hq,rigid q hq,?_⟩
  let V := C.filter (fun z => G q z ∈ C)
  have inc : L p ∩ L q ⊆ V.image (code p) := by
    intro i hi
    obtain ⟨u,v⟩ := mem_inter.mp hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp u
    obtain ⟨y,hy,h⟩ := mem_image.mp v
    exact mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,by rw [act q hq z y h.symm]; exact hy⟩,rfl⟩
  exact (show P.card ≤ 2*t^3*(L p ∩ L q).card by exact_mod_cast hits q hq).trans
    (Nat.mul_le_mul_left _ ((card_le_card inc).trans card_image_le))

/-- Approximating a long distance by its horizontal projection in a strip. -/
lemma box_projection {X Y : ℝ² → ℝ} (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    {p q : ℝ²} {b W : ℝ} (yp : b ≤ Y p ∧ Y p ≤ b+W) (yq : b ≤ Y q ∧ Y q ≤ b+W)
    (far : 2*W^2 ≤ |X p-X q|) :
    |X p-X q| ≤ dist p q ∧ dist p q < |X p-X q|+1/4 := by
  have he : dist p q ^ 2 = |X p-X q|^2 + (Y p-Y q)^2 := by
    rw [sq_abs]; exact xy p q
  have v : (Y p-Y q)^2 ≤ W^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ W-(Y p-Y q) by linarith)
      (show 0 ≤ W+(Y p-Y q) by linarith)]
  have h0 := dist_nonneg (x:=p) (y:=q)
  have h1 := abs_nonneg (X p-X q)
  constructor
  · nlinarith only [he,h0,h1,sq_nonneg (Y p-Y q)]
  · nlinarith only [he,h0,h1,v,far]

lemma box_witness {A : Finset ℝ²} (s : DistancesSeparated A)
    {X Y : ℝ² → ℝ} (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    {b W : ℝ} (ys : ∀ p ∈ A, b ≤ Y p ∧ Y p ≤ b+W)
    {p q z : ℝ²} (hp : p ∈ A) (hq : q ∈ A) (hz : z ∈ A)
    (small : |X p-X q| ≤ 1/2) (far : 2*W^2+1/2 ≤ |X p-X z|) :
    dist p z = dist q z := by
  have t := abs_sub_abs_le_abs_sub (X p-X z) (X q-X z)
  have u := abs_sub_abs_le_abs_sub (X q-X z) (X p-X z)
  rw [sub_sub_sub_cancel_right] at t u
  rw [abs_sub_comm (X q) (X p)] at u
  have h := box_projection xy (ys p hp) (ys z hz) (by linarith)
  have g := box_projection xy (ys q hq) (ys z hz) (by linarith)
  by_contra ne
  have gap := s p z q z hp hz hq hz ne
  exact (not_lt.mpr gap) (abs_lt.mpr (by constructor <;> linarith))

lemma box_bins {A : Finset ℝ²} (X : ℝ² → ℝ) {l L : ℝ} (hL : 0 ≤ L)
    (xs : ∀ p ∈ A, l ≤ X p ∧ X p ≤ l+L)
    (few : ∀ p ∈ A, ∀ q ∈ A, ∀ z ∈ A, p ≠ q → p ≠ z → q ≠ z →
      |X p-X q| ≤ 1/2 → |X p-X z| ≤ 1/2 → |X q-X z| ≤ 1/2 → False) :
    (A.card : ℝ) ≤ 4*L+2 := by
  classical
  let f := fun p => ⌊2*(X p-l)⌋₊
  let B := range (⌊2*L⌋₊+1)
  have mem (p) (hp : p ∈ A) : f p ∈ B :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (by linarith [(xs p hp).2])))
  have bound (i : ℕ) (_ : i ∈ B) : (A.filter (fun p => f p = i)).card ≤ 2 := by
    by_contra! bad
    obtain ⟨p,hp,q,hq,z,hz,hpq,hpz,hqz⟩ := two_lt_card.mp bad
    have rng (a) (ha : a ∈ A.filter (fun p => f p = i)) :
        (i : ℝ) ≤ 2*(X a-l) ∧ 2*(X a-l) < i+1 := by
      obtain ⟨h,eq⟩ := mem_filter.mp ha
      rw [← eq]
      exact ⟨Nat.floor_le (by linarith [(xs a h).1]),Nat.lt_floor_add_one _⟩
    have u := rng p hp
    have v := rng q hq
    have w := rng z hz
    apply few p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 z (mem_filter.mp hz).1 hpq hpz hqz
    all_goals apply abs_le.mpr; constructor <;> linarith
  have num := card_le_mul_card_image_of_maps_to mem 2 bound
  rw [show B = _ from rfl,card_range] at num
  have num' : (A.card : ℝ) ≤ 2*((⌊2*L⌋₊ : ℝ)+1) := by exact_mod_cast num
  linarith [Nat.floor_le (show 0 ≤ 2*L by positivity)]

lemma box_fiber {A : Finset ℝ²} (s : DistancesSeparated A)
    {X Y : ℝ² → ℝ} (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    {b W : ℝ} (ys : ∀ p ∈ A, b ≤ Y p ∧ Y p ≤ b+W)
    (hw : W ≤ 1 ∨ ∀ p ∈ A, 1 < (A.filter (fun z => 2*W^2+1/2 ≤ |X p-X z|)).card)
    (p) (hp : p ∈ A) (q) (hq : q ∈ A) (z) (hz : z ∈ A)
    (pq : p ≠ q) (pz : p ≠ z) (qz : q ≠ z)
    (xq : |X p-X q| ≤ 1/2) (xz : |X p-X z| ≤ 1/2) (yz : |X q-X z| ≤ 1/2) : False := by
  rcases hw with hw|hw
  · have wide (i) (hi : i ∈ A) (j) (hj : j ∈ A) (ne : i ≠ j) (small : |X i-X j| ≤ 1/2) :
        Y i-Y j < -(1/2) ∨ 1/2 < Y i-Y j := by
      by_contra! h
      have h0 := positive_gap s hi hj ne
      have l := abs_le.mp small
      have h1 := mul_nonneg (show 0 ≤ 1/2-(X i-X j) by linarith)
        (show 0 ≤ 1/2+(X i-X j) by linarith)
      have h2 := mul_nonneg (show 0 ≤ 1/2-(Y i-Y j) by linarith)
        (show 0 ≤ 1/2+(Y i-Y j) by linarith)
      nlinarith only [h0,h1,h2,xy i j]
    have h1 := ys p hp
    have h2 := ys q hq
    have h3 := ys z hz
    rcases wide p hp q hq pq xq with a|a <;>
      rcases wide p hp z hz pz xz with c|c <;>
      rcases wide q hq z hz qz yz with d|d <;> linarith
  obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp (hw p hp)
  obtain ⟨hu,fu⟩ := mem_filter.mp hu
  obtain ⟨hv,fv⟩ := mem_filter.mp hv
  have h := EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
    finrank_euclideanSpace_fin ne pq rfl
    (box_witness s xy ys hp hq hu xq fu).symm (box_witness s xy ys hp hz hu xz fu).symm rfl
    (box_witness s xy ys hp hq hv xq fv).symm (box_witness s xy ys hp hz hv xz fv).symm
  exact h.elim (Ne.symm pz) (Ne.symm qz)

/-- A rectangular local growth bound. Only the transverse width enters quadratically. -/
theorem rectangle {A : Finset ℝ²} (s : DistancesSeparated A)
    (X Y : ℝ² → ℝ) (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    {l b L W : ℝ} (hL : 0 ≤ L) (hW : 0 ≤ W)
    (xs : ∀ p ∈ A, l ≤ X p ∧ X p ≤ l+L) (ys : ∀ p ∈ A, b ≤ Y p ∧ Y p ≤ b+W) :
    (A.card : ℝ) ≤ max (4*L+2) (100*W^2+2) := by
  classical
  suffices main : ∀ n : ℕ, W ≤ n → (A.card : ℝ) ≤ max (4*L+2) (100*W^2+2) from
    main _ (Nat.le_ceil _)
  intro n
  induction n generalizing A l b L W with
  | zero =>
    intro hn
    exact (box_bins X hL xs (box_fiber s xy ys (Or.inl (by simp at hn; linarith)))).trans
      (le_max_left _ _)
  | succ n ih =>
    intro hn
    by_cases ok : W ≤ 1 ∨ ∀ p ∈ A, 1 < (A.filter (fun z => 2*W^2+1/2 ≤ |X p-X z|)).card
    · exact (box_bins X hL xs (box_fiber s xy ys ok)).trans (le_max_left _ _)
    push Not at ok
    obtain ⟨big,p,hp,few⟩ := ok
    have next : W/2 ≤ n := by
      rw [Nat.cast_succ] at hn
      have pos : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by
        by_contra! z
        have : n=0 := by omega
        simp [this] at hn
        linarith)
      linarith
    let far := fun z => 2*W^2+1/2 ≤ |X p-X z|
    let S := A.filter (fun z => ¬far z)
    let low := fun z => Y z ≤ b+W/2
    have left (z) (hz : z ∈ S) : X p-4*W^2 ≤ X z ∧ X z ≤ X p-4*W^2+8*W^2 := by
      obtain ⟨_,h⟩ := mem_filter.mp hz
      have u := abs_lt.mp (lt_of_not_ge h)
      constructor <;> nlinarith only [u,big]
    have sub : S ⊆ A := filter_subset _ _
    have half (T : Finset ℝ²) (ht : T ⊆ S) (d : ℝ)
        (hh : ∀ z ∈ T, d ≤ Y z ∧ Y z ≤ d+W/2) : (T.card : ℝ) ≤ 32*W^2+2 := by
      have st : DistancesSeparated T := fun i j k l hi hj hk hl =>
        s i j k l (sub (ht hi)) (sub (ht hj)) (sub (ht hk)) (sub (ht hl))
      have h := ih st (show 0 ≤ 8*W^2 by positivity) (show 0 ≤ W/2 by positivity)
        (fun z hz => left z (ht hz)) hh next
      exact h.trans (max_le (by linarith) (by nlinarith only [sq_nonneg W]))
    have a := half (S.filter low) (filter_subset _ _) b (by
      intro z hz
      obtain ⟨h,u⟩ := mem_filter.mp hz
      exact ⟨(ys z (sub h)).1,u⟩)
    have c := half (S.filter (fun z => ¬low z)) (filter_subset _ _) (b+W/2) (by
      intro z hz
      obtain ⟨h,u⟩ := mem_filter.mp hz
      exact ⟨(lt_of_not_ge u).le,by linarith [(ys z (sub h)).2]⟩)
    have f : ((A.filter far).card : ℝ) ≤ 1 := by exact_mod_cast few
    have size : (A.card : ℝ) = (A.filter far).card + ((S.filter low).card : ℝ) +
        (S.filter (fun z => ¬low z)).card := by
      rw [add_assoc, ← Nat.cast_add,card_filter_add_card_filter_not, ← Nat.cast_add]
      exact_mod_cast (card_filter_add_card_filter_not (s:=A) far).symm
    apply le_trans _ (le_max_right _ _)
    nlinarith only [big,a,c,f,size]

/-- A cut leaving k points on one side and losing at most 2k on the other. -/
lemma sparse_cut {α : Type*} (S : Finset α) (X : α → ℝ) {G : ℝ}
    {k : ℕ} (positive : 1 ≤ k) (size : k ≤ S.card)
    (windows : ∀ l : ℝ, (S.filter (fun p => l ≤ X p ∧ X p ≤ l+G)).card ≤ k) :
    ∃ A ⊆ S, ∃ B ⊆ S, k ≤ A.card ∧ S.card ≤ B.card+2*k ∧
      ∀ a ∈ A, ∀ b ∈ B, X a+G < X b := by
  classical
  let pref := fun (p : α) => S.filter (fun z => X z ≤ X p)
  let good := S.filter (fun p => k ≤ (pref p).card)
  obtain ⟨u,hu,um⟩ := S.exists_max_image X (card_pos.mp (positive.trans size))
  have ok : u ∈ good := mem_filter.mpr ⟨hu,size.trans (card_le_card (fun z hz =>
    mem_filter.mpr ⟨hz,um z hz⟩))⟩
  obtain ⟨p,hp,low⟩ := good.exists_min_image X ⟨u,ok⟩
  let L := S.filter (fun z => X z < X p)
  have few : L.card < k := by
    by_contra! many
    obtain ⟨q,hq,hqm⟩ := L.exists_max_image X (card_pos.mp (positive.trans many))
    have inc : L ⊆ pref q := fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,hqm z hz⟩
    exact (mem_filter.mp hq).2.not_ge (low q (mem_filter.mpr
      ⟨(mem_filter.mp hq).1,many.trans (card_le_card inc)⟩))
  let B := S.filter (fun z => ¬ X z ≤ X p+G)
  refine ⟨pref p,filter_subset _ _,B,filter_subset _ _,(mem_filter.mp hp).2,?_,?_⟩
  · have inc : S.filter (fun z => X z ≤ X p+G) ⊆
        L ∪ S.filter (fun z => X p ≤ X z ∧ X z ≤ X p+G) := by
      intro z hz
      obtain ⟨hz,le⟩ := mem_filter.mp hz
      rcases lt_or_ge (X z) (X p) with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨hz,h⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hz,h,le⟩)
    have lim := (card_le_card inc).trans (card_union_le _ _)
    have sum := card_filter_add_card_filter_not (s:=S) (fun z => X z ≤ X p+G)
    have w := windows (X p)
    unfold B
    omega
  intro a ha b hb
  exact lt_of_le_of_lt (add_le_add_left (mem_filter.mp ha).2 G)
    (lt_of_not_ge (mem_filter.mp hb).2)

lemma height_slice {α : Type*} (S : Finset α) (Y : α → ℝ) {l W : ℝ}
    (pw : 0 < W) (ys : ∀ p ∈ S, l ≤ Y p ∧ Y p ≤ l+W)
    (j : ℕ) (hj : 1 ≤ j) :
    ∃ U ⊆ S, S.card ≤ 2*j*U.card ∧ ∃ u : ℝ, ∀ p ∈ U, u ≤ Y p ∧ Y p ≤ u+W/j := by
  classical
  have pj : 0 < (j : ℝ) := by exact_mod_cast hj
  let T := W/(j : ℝ)
  have pt : 0 < T := by unfold T; positivity
  let f := fun z => ⌊(Y z-l)/T⌋₊
  have mem (p) (hp : p ∈ S) : f p ∈ range (j+1) := by
    have le : (Y p-l)/T ≤ (j : ℝ) := by
      rw [div_le_iff₀ pt,show (j:ℝ)*T = W by unfold T; field_simp]
      linarith [(ys p hp).2]
    apply mem_range.mpr
    exact Nat.lt_succ_of_le ((Nat.floor_mono le).trans_eq (Nat.floor_natCast _))
  obtain ⟨i,hi,m⟩ := (range (j+1)).exists_max_image (fun i => (S.filter (fun z => f z = i)).card)
    ⟨0,mem_range.mpr (by omega)⟩
  let U := S.filter (fun z => f z = i)
  have cnt : S.card ≤ U.card*(range (j+1)).card := card_le_mul_card_image_of_maps_to mem _ m
  rw [card_range,mul_comm] at cnt
  refine ⟨U,filter_subset _ _,cnt.trans (Nat.mul_le_mul_right _ (by omega)),l+(i:ℝ)*T,?_⟩
  intro p hp
  obtain ⟨h,e⟩ := mem_filter.mp hp
  rw [← e]
  have low : (f p : ℝ)*T ≤ Y p-l := (le_div_iff₀ pt).mp
    (Nat.floor_le (div_nonneg (sub_nonneg.mpr (ys p h).1) pt.le))
  have high : Y p-l < (f p+1 : ℝ)*T := (div_lt_iff₀ pt).mp (Nat.lt_floor_add_one _)
  change _ ≤ _ ∧ _ ≤ _ + T
  constructor <;> linarith

/-- In a sufficiently narrow strip containing U one can extract three
large groups with horizontal separation greater than twice the squared width. -/
lemma separated_groups {U : Finset ℝ²} (s : DistancesSeparated U)
    (X Y : ℝ² → ℝ) (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    {l W : ℝ} (pw : 0 ≤ W) (ys : ∀ p ∈ U, l ≤ Y p ∧ Y p ≤ l+W)
    (thin : 1000*W^2+100 ≤ U.card) :
    ∃ A ⊆ U, ∃ B ⊆ U, ∃ C ⊆ U, U.card ≤ 10*A.card ∧ U.card ≤ 10*B.card ∧
      U.card ≤ 10*C.card ∧ (∀ a ∈ A, ∀ b ∈ B, a ≠ b) ∧
      (∀ a ∈ A, ∀ b ∈ B, ∀ z ∈ C, dist z a + dist z b ≤ dist a b + 1) ∧
      (∀ a ∈ A, ∀ b ∈ B, 4*W^2+(U.card : ℝ)/100 ≤ X b-X a) ∧
      ∀ a ∈ A, ∀ z ∈ C, 2*W^2 ≤ X z-X a := by
  classical
  let k := U.card / 5
  have N : 50 ≤ U.card := by exact_mod_cast (show 50 ≤ (U.card : ℝ) by nlinarith)
  have m : 1 ≤ k := by unfold k; omega
  let G := 2*W^2+1+(U.card : ℝ)/100
  have pg : 0 < G := by unfold G; positivity
  have windows (S) (sub : S ⊆ U) (a : ℝ) :
      (S.filter (fun p => a ≤ X p ∧ X p ≤ a+G)).card ≤ k := by
    let V := S.filter (fun p => a ≤ X p ∧ X p ≤ a+G)
    have incl : V ⊆ U := (filter_subset _ _).trans sub
    have vs : DistancesSeparated V := fun i j p q hi hj hp hq =>
      s i j p q (incl hi) (incl hj) (incl hp) (incl hq)
    have cnt := rectangle vs X Y xy pg.le pw (l:=a)
      (fun _ hp => (mem_filter.mp hp).2) (fun z hz => ys z (incl hz))
    have h : 5*(V.card : ℝ) ≤ U.card := by
      unfold G at cnt
      rcases max_choice (4*(2*W^2+1+(U.card : ℝ)/100)+2) (100*W^2+2) with e|e <;> rw [e] at cnt <;> nlinarith
    exact Nat.le_div_iff_mul_le (by decide : 0 < 5) |>.mpr
      (by rw [mul_comm]; exact_mod_cast h)
  obtain ⟨A,sa,D,sd,al,dl,ad⟩ := sparse_cut U X m (by unfold k; omega) (windows U (Subset.refl U))
  obtain ⟨C,cd,B,bd,cl,bl,cb⟩ := sparse_cut D X m (by unfold k at *; omega) (windows D sd)
  have sa' := cd.trans sd
  have sb := bd.trans sd
  refine ⟨A,sa,B,sb,C,sa',?_,?_,?_,?_,?_,?_,?_⟩
  · unfold k at al; omega
  · unfold k at dl bl; omega
  · unfold k at cl; omega
  · intro a ha b hb e
    have h := ad a ha b (bd hb)
    rw [e] at h
    linarith
  case refine_6 =>
    intro a ha b hb
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < C.card by omega)
    have h := ad a ha z (cd hz)
    have t := cb z hz b hb
    unfold G at h t
    linarith [Nat.cast_nonneg (α:=ℝ) U.card]
  case refine_7 =>
    intro a ha z hz
    have h := ad a ha z (cd hz)
    unfold G at h
    linarith [Nat.cast_nonneg (α:=ℝ) U.card]
  intro a ha b hb z hz
  have left := ad a ha z (cd hz)
  have right := cb z hz b hb
  have za : 2*W^2 ≤ X z-X a := by unfold G at left; linarith [Nat.cast_nonneg (α:=ℝ) U.card]
  have bz : 2*W^2 ≤ X b-X z := by unfold G at right; linarith [Nat.cast_nonneg (α:=ℝ) U.card]
  have ab : 2*W^2 ≤ X b-X a := by linarith only [za,bz,sq_nonneg W]
  have proj (u) (hu : u ∈ U) (v) (hv : v ∈ U) (gap : 2*W^2 ≤ X v-X u) :
      X v-X u ≤ dist v u ∧ dist v u < X v-X u+1/4 := by
    have nn : 0 ≤ X v-X u := by nlinarith
    have eq := abs_of_nonneg nn
    have h := box_projection xy (ys v hv) (ys u hu) (by rw [eq]; exact gap)
    rwa [eq] at h
  rw [dist_comm z b,dist_comm a b]
  linarith only [(proj a (sa ha) z (sa' hz) za).2,(proj z (sa' hz) b (sb hb) bz).2,
    (proj a (sa ha) b (sb hb) ab).1]

lemma turn_center (g : ℝ² → ℝ²)
    (act : ∃ c s a b : ℝ, c^2+s^2=1 ∧ ∀ z,
      g z 0=c*z 0-s*z 1+a ∧ g z 1=s*z 0+c*z 1+b) :
    (∃ v, ∀ z, g z=z+v) ∨
    (∃ o : ℝ², ∃ k : ℝ, 0 < k ∧ (∀ p, dist (g p) p=k*dist p o) ∧
      ∀ p q, dist (g p-p) (g q-q)=k*dist p q) := by
  obtain ⟨c,s,a,b,unit,eq⟩ := act
  by_cases e : c=1
  · have z : s=0 := sq_eq_zero_iff.mp (by rw [e] at unit; linarith only [unit])
    left
    refine ⟨!₂[a,b],?_⟩
    intro p
    apply PiLp.ext
    intro i
    fin_cases i
    · change g p 0=p 0+a
      rw [(eq p).1,e,z]
      ring
    change g p 1=p 1+b
    rw [(eq p).2,e,z]
    ring
  right
  let K := (1-c)^2+s^2
  have pos : 0 < K := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm e)))
    (sq_nonneg _)
  let o : ℝ² := !₂[((1-c)*a-s*b)/K,(s*a+(1-c)*b)/K]
  have fix : g o=o := by
    have h := eq o
    apply PiLp.ext
    intro i
    fin_cases i
    · change g o 0=o 0
      rw [h.1]
      change c*(((1-c)*a-s*b)/K)-s*((s*a+(1-c)*b)/K)+a=((1-c)*a-s*b)/K
      field_simp
      unfold K
      ring
    change g o 1=o 1
    rw [h.2]
    change s*(((1-c)*a-s*b)/K)+c*((s*a+(1-c)*b)/K)+b=(s*a+(1-c)*b)/K
    field_simp
    unfold K
    ring
  have scaled (p q) : dist (g p-p) (g q-q)=Real.sqrt K*dist p q := by
    rw [← sq_eq_sq₀ dist_nonneg (by positivity),mul_pow,Real.sq_sqrt pos.le,sqdist,sqdist]
    simp only [PiLp.sub_apply,(eq p).1,(eq p).2,(eq q).1,(eq q).2]
    unfold K
    ring
  refine ⟨o,Real.sqrt K,Real.sqrt_pos.mpr pos,?_,scaled⟩
  intro z
  have h := scaled z o
  rw [fix,sub_self,dist_zero_right,← dist_eq_norm] at h
  exact h

lemma turn_gap (X Y : ℝ² → ℝ) (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    (p q a b : ℝ²) :
    dist (a-p) (b-q)^2 =
      (X a-X p-(X b-X q))^2+(Y a-Y p-(Y b-Y q))^2 := by
  have e : dist (a-p) (b-q)^2 = dist a p^2+dist b q^2+
      dist a b^2+dist p q^2-dist a q^2-dist b p^2 := by
    simp only [sqdist,PiLp.sub_apply]
    ring
  rw [e,xy,xy,xy,xy,xy,xy]
  ring

lemma no_large_turn {P S : Finset ℝ²} (sep : DistancesSeparated P)
    (bad : diam (P : Set ℝ²) < (P.card : ℝ)-1) (sub : S ⊆ P)
    {g : ℝ² → ℝ²}
    (act : ∃ c s a b : ℝ, c^2+s^2=1 ∧ ∀ z,
      g z 0=c*z 0-s*z 1+a ∧ g z 1=s*z 0+c*z 1+b)
    {t d : ℝ} (ht : 1 ≤ t) (size : (1024*t^2)^3 ≤ (P.card : ℝ))
    (many : 2*(P.card : ℝ) ≤ t*S.card) (same : ∀ x ∈ S, dist (g x) x=d)
    {p q : ℝ²} (pq : p ≠ q)
    (big : 100*t^3*P.card*dist (g p-p) (g q-q) ≤ d*dist p q) :
    ∃ v, ∀ z, g z=z+v := by
  rcases turn_center g act with h|⟨o,k,pk,circ,scaled⟩
  · exact h
  exfalso
  rw [scaled,←mul_assoc] at big
  have r : 100*t^3*P.card ≤ d/k :=
    (le_div_iff₀ pk).mpr (le_of_mul_le_mul_right big (dist_pos.mpr pq))
  apply bad.not_ge
  apply large_circle sep o ht size r
  refine many.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card ?_)) (zero_le_one.trans ht))
  intro x hx
  refine mem_filter.mpr ⟨sub hx,(eq_div_iff pk.ne').mpr ?_⟩
  rw [mul_comm,←circ,same x hx]

lemma long_shift {P S : Finset ℝ²} (sep : DistancesSeparated P)
    (bad : diam (P : Set ℝ²) < (P.card : ℝ)-1) (sub : S ⊆ P)
    {g : ℝ² → ℝ²}
    (act : ∃ c s a b : ℝ, c^2+s^2=1 ∧ ∀ z,
      g z 0=c*z 0-s*z 1+a ∧ g z 1=s*z 0+c*z 1+b)
    (hit : ∀ z ∈ S, g z ∈ P)
    {n K W d : ℝ} (hn : (P.card : ℝ)=n) (hk : 1 ≤ K) (_pw : 0 ≤ W)
    (wide : 800*(10*K^2)^3*K^2*W ≤ n)
    (size : (1024*(10*K^2)^2)^3 ≤ n) (tiny : 2*K ≤ n)
    (many : n ≤ K*S.card) (far : n ≤ K*d)
    (same : ∀ x ∈ S, d-1 ≤ dist (g x) x ∧ dist (g x) x ≤ d+1+K)
    {p q : ℝ²} (gap : n ≤ K*dist p q)
    (turn : dist (g p-p) (g q-q) ≤ 4*W) :
    ∃ v, ∀ z, g z=z+v := by
  classical
  have pk := zero_lt_one.trans_le hk
  have pn : 0 < n := by linarith only [tiny,hk]
  let f := fun z => dist (g z) z
  let F := S.image f
  have non : S.Nonempty := by
    by_contra! h
    rw [h,card_empty,Nat.cast_zero,mul_zero] at many
    exact pn.not_ge many
  have cnt : (F.card : ℝ) ≤ 5*K := by
    have h := interval F id zero_lt_one (by
      intro x hx y hy e
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      exact sep _ _ _ _ (hit a ha) (sub ha) (hit b hb) (sub hb) e) (d-1) (d+1+K)
      (by linarith only [hk]) (by
        intro x hx
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
        exact same z hz)
    linarith only [h,hk]
  obtain ⟨U,inc,num,l,hl,eq⟩ := bucket S F (non.image _) f (fun x hx => mem_image_of_mem _ hx)
  have b : (S.card : ℝ) ≤ (F.card : ℝ)*U.card := by exact_mod_cast num
  have u : 2*(P.card : ℝ) ≤ 10*K^2*U.card := by
    rw [hn]
    have h := b.trans (mul_le_mul_of_nonneg_right cnt (Nat.cast_nonneg _))
    linarith only [many,mul_le_mul_of_nonneg_left h pk.le]
  obtain ⟨w,hw,ew⟩ := mem_image.mp hl
  have dl : d-1 ≤ l := (same w hw).1.trans_eq ew
  have lo : n ≤ 2*K*l := by
    linarith only [tiny,far,mul_le_mul_of_nonneg_left dl pk.le]
  have pq : p ≠ q := by
    intro e
    rw [e,dist_self,mul_zero] at gap
    exact pn.not_ge gap
  refine no_large_turn sep bad (inc.trans sub) act (by nlinarith only [hk,sq_nonneg (K-1)] :
    1 ≤ 10*K^2) (by rw [hn]; exact size) u eq (p:=p) (q:=q) pq ?_
  rw [hn]
  apply le_of_mul_le_mul_left _ (show 0 < 2*K^2 by positivity)
  have le := mul_le_mul_of_nonneg_left turn (show 0 ≤ 200*(10*K^2)^3*K^2*n by positivity)
  have h := mul_le_mul lo gap pn.le (pn.le.trans lo)
  linarith only [le,h,mul_le_mul_of_nonneg_right wide pn.le]

lemma shift_bounds {d u v w K : ℝ} (hd : 0 ≤ d) (hk : 1 ≤ K) (_hw : 0 ≤ w)
    (gap : 2 ≤ u) (thin : w^2 ≤ K*u)
    (h : v ≤ u+1) (l : u ≤ v+1) (pv : 0 ≤ v)
    (a : v^2 ≤ d^2) (b : d^2 ≤ v^2+w^2) : u-1 ≤ d ∧ d ≤ u+1+K := by
  have g := (sq_le_sq₀ pv hd).mp a
  have t := pow_le_pow_left₀ pv h 2
  refine ⟨by linarith only [g,l],?_⟩
  rw [← sq_le_sq₀ hd (by linarith only [hk,gap])]
  linarith only [t,b,thin,sq_nonneg K,hk,mul_nonneg (zero_le_one.trans hk)
    (show 0 ≤ u by linarith only [gap])]

lemma direct_length {g : ℝ² → ℝ²}
    (act : ∃ c s a b : ℝ, c^2+s^2=1 ∧ ∀ z,
      g z 0=c*z 0-s*z 1+a ∧ g z 1=s*z 0+c*z 1+b) (p q : ℝ²) :
    dist (g p) (g q)=dist p q := by
  obtain ⟨c,s,a,b,unit,eq⟩ := act
  rw [←sq_eq_sq₀ dist_nonneg dist_nonneg,sqdist,sqdist,(eq p).1,(eq p).2,(eq q).1,(eq q).2]
  linear_combination ((p 0-q 0)^2+(p 1-q 1)^2)*unit

lemma base_shift {P U S : Finset ℝ²} (sep : DistancesSeparated P)
    (bad : diam (P : Set ℝ²) < (P.card : ℝ)-1) (sub : S ⊆ U) (inc : U ⊆ P)
    (X Y : ℝ² → ℝ) (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    {g : ℝ² → ℝ²}
    (act : ∃ c s a b : ℝ, c^2+s^2=1 ∧ ∀ z,
      g z 0=c*z 0-s*z 1+a ∧ g z 1=s*z 0+c*z 1+b)
    (hit : ∀ z ∈ S, g z ∈ U)
    {n K W l : ℝ} (hn : (P.card : ℝ)=n) (hk : 1 ≤ K) (pw : 1 ≤ W)
    (ys : ∀ z ∈ U, l ≤ Y z ∧ Y z ≤ l+W)
    (wide : 800*(10*K^2)^3*K^2*W ≤ n) (thin : W^2 ≤ n)
    (size : (1024*(10*K^2)^2)^3 ≤ n) (tiny : 2*K ≤ n) (many : n ≤ K*S.card)
    {p q : ℝ²} (hp : p ∈ U) (hq : q ∈ U) (a : g p ∈ U) (b : g q ∈ U)
    (gap : n ≤ K*(X q-X p)) (far : n ≤ K*|X (g p)-X p|)
    (base : 2*W^2 ≤ X q-X p) (img : 2*W^2 ≤ X (g q)-X (g p))
    (apart : ∀ z ∈ S, 2*W^2 ≤ X z-X p ∧ 2*W^2 ≤ X (g z)-X (g p)) :
    ∃ v, ∀ z, g z=z+v := by
  have pk := zero_lt_one.trans_le hk
  have wp := zero_lt_one.trans_le pw
  have proj (x) (hx : x ∈ U) (y) (hy : y ∈ U) (l : 2*W^2 ≤ X x-X y) :
      X x-X y ≤ dist x y ∧ dist x y < X x-X y+1/4 := by
    have e := abs_of_nonneg (show 0 ≤ X x-X y from le_trans (by positivity) l)
    have r := box_projection xy (ys _ hx) (ys _ hy) (by rw [e];exact l)
    rwa [e] at r
  have matchx (z) (hz : z ∈ U) (gz : g z ∈ U) (l : 2*W^2 ≤ X z-X p)
      (r : 2*W^2 ≤ X (g z)-X (g p)) :
      |X (g z)-X z-(X (g p)-X p)| ≤ 1 := by
    have f := proj z hz p hp l
    have h := proj _ gz _ a r
    rw [direct_length act] at h
    exact abs_le.mpr (by constructor <;> linarith only [f.1,f.2,h.1,h.2])
  have two : 2 ≤ |X (g p)-X p| := le_of_mul_le_mul_left (by
    linarith only [tiny,far]) pk
  apply long_shift sep bad (sub.trans inc) act (fun z hz => inc (hit z hz))
    hn hk wp.le wide size tiny many far (p:=p) (q:=q) ?_ ?_ ?_
  · intro z hz
    have r := matchx _ (sub hz) (hit _ hz) (apart z hz).1 (apart z hz).2
    have t := (abs_sub_abs_le_abs_sub (X (g z)-X z) (X (g p)-X p)).trans r
    have h := abs_sub_abs_le_abs_sub (X (g p)-X p) (X (g z)-X z)
    rw [abs_sub_comm (X (g p)-X p)] at h
    have y : (Y (g z)-Y z)^2 ≤ W^2 := by
      rw [←sq_abs (Y (g z)-Y z)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (by
        constructor <;> linarith only [ys z (sub hz),ys (g z) (hit _ hz)])) 2
    apply shift_bounds (v:=|X (g z)-X z|) dist_nonneg hk wp.le two (thin.trans far)
      (by linarith only [t]) (by linarith only [h,r]) (abs_nonneg _)
    · rw [sq_abs,xy]; linarith only [sq_nonneg (Y (g z)-Y z)]
    rw [sq_abs,xy]; linarith only [y]
  · rw [dist_comm]
    exact gap.trans (mul_le_mul_of_nonneg_left (proj _ hq _ hp base).1 pk.le)
  rw [←sq_le_sq₀ dist_nonneg (by positivity),turn_gap X Y xy]
  have e := pow_le_pow_left₀ (abs_nonneg _) (matchx _ hq b base img) 2
  rw [sq_abs] at e
  have t : |Y (g p)-Y p-(Y (g q)-Y q)| ≤ 2*W :=
    abs_le.mpr (by constructor <;> linarith only [ys p hp,ys q hq,ys _ a,ys _ b])
  have h := pow_le_pow_left₀ (abs_nonneg _) t 2
  rw [sq_abs] at h
  linarith only [e,h,one_le_pow₀ (n:=2) pw]

lemma far_bases {U A B : Finset ℝ²} {E : Finset (ℝ² × ℝ²)}
    (sep : DistancesSeparated U) (left : A ⊆ U) (right : B ⊆ U)
    (X Y : ℝ² → ℝ) (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    {l W K n d : ℝ} (pw : 1 ≤ W) (ys : ∀ z ∈ U, l ≤ Y z ∧ Y z ≤ l+W)
    (ha : 1 < A.card) (hb : 1 < B.card) (gap : ∀ a ∈ A, ∀ b ∈ B, 4*W^2 ≤ X b-X a)
    (sub : E ⊆ A ×ˢ B) (same : ∀ e ∈ E, dist e.1 e.2=d)
    (pk : 0 < K) (big : 2*K ≤ n) (many : 100*n ≤ K*E.card) (x : ℝ) :
    ∃ F ⊆ E, n ≤ K*F.card ∧ ∀ e ∈ F, n ≤ K*|X e.1-x| := by
  classical
  let G := E.filter (fun e => K*|X e.1-x| < n)
  let F := E.filter (fun e => ¬ K*|X e.1-x| < n)
  have pn : 0 < n := by linarith only [big,pk]
  have wp : 1 ≤ W^2 := one_le_pow₀ pw
  have apart (a) (i : a ∈ A) (b) (j : b ∈ B) : 2*W^2+1/2 ≤ |X b-X a| :=
    le_abs.mpr (Or.inl (by linarith only [gap a i b j,wp]))
  have few (S T : Finset ℝ²) (su : S ⊆ U) (tu : T ⊆ U) (ht : 1 < T.card)
      (away : ∀ p ∈ S, ∀ z ∈ T, 2*W^2+1/2 ≤ |X p-X z|)
      {a b : ℝ} (positive : 0 ≤ b) (xs : ∀ p ∈ S, a ≤ X p ∧ X p ≤ a+b) :
      (S.card : ℝ) ≤ 4*b+2 := by
    apply box_bins X positive xs
    intro p hp q hq z hz pq pz qz xq xz _
    obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp ht
    have h := EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
      finrank_euclideanSpace_fin ne pq rfl
      (box_witness sep xy ys (su hp) (su hq) (tu hu) xq (away p hp u hu)).symm
      (box_witness sep xy ys (su hp) (su hz) (tu hu) xz (away p hp u hu)).symm rfl
      (box_witness sep xy ys (su hp) (su hq) (tu hv) xq (away p hp v hv)).symm
      (box_witness sep xy ys (su hp) (su hz) (tu hv) xz (away p hp v hv)).symm
    exact h.elim (Ne.symm pz) (Ne.symm qz)
  let I := G.image Prod.fst
  have ai : I ⊆ A := by
    intro z hz
    obtain ⟨e,he,rfl⟩ := mem_image.mp hz
    exact (mem_product.mp (sub (mem_filter.mp he).1)).1
  have bound : (I.card : ℝ) ≤ 4*(2*(n/K))+2 := by
    refine few I B (ai.trans left) right hb (fun p hp z hz => by
      rw [abs_sub_comm]; exact apart p (ai hp) z hz) (a:=x-n/K) (by positivity) ?_
    intro z hz
    obtain ⟨e,he,rfl⟩ := mem_image.mp hz
    have h := abs_lt.mp ((lt_div_iff₀ pk).mpr (by rw [mul_comm];exact (mem_filter.mp he).2) :
      |X e.1-x| < n/K)
    constructor <;> linarith only [h.1,h.2]
  have cap : (G.card : ℝ) ≤ (I.card : ℝ)*3 := by
    refine count_bins G I Prod.fst (fun e he => mem_image_of_mem _ he) ?_
    intro z hz
    let L := G.filter (fun e => e.1=z)
    have inj : Set.InjOn Prod.snd (L : Set (ℝ² × ℝ²)) := by
      intro e he f hf eq
      have a : e.1=z := (mem_filter.mp (show e ∈ L from he)).2
      have b : f.1=z := (mem_filter.mp (show f ∈ L from hf)).2
      exact Prod.ext (a.trans b.symm) eq
    have inc : L.image Prod.snd ⊆ B := by
      intro y hy
      obtain ⟨e,he,rfl⟩ := mem_image.mp hy
      exact (mem_product.mp (sub (mem_filter.mp (mem_filter.mp he).1).1)).2
    have c := few (L.image Prod.snd) A (inc.trans right) left ha
      (fun p hp u hu => apart u hu p (inc hp)) (a:=X z+d-1/4)
      (b:=1/4) (by norm_num) (by
        intro y hy
        have h := apart z (ai hz) y (inc hy)
        have h1 := box_projection xy (ys y (right (inc hy))) (ys z (left (ai hz))) (by linarith)
        have dy : dist y z=d := by
          obtain ⟨e,he,rfl⟩ := mem_image.mp hy
          rw [dist_comm,← (mem_filter.mp he).2]
          exact same e (mem_filter.mp (mem_filter.mp he).1).1
        rw [dy,abs_of_nonneg (show 0 ≤ X y-X z from le_trans (by positivity) (gap z (ai hz) y (inc hy)))] at h1
        constructor <;> linarith only [h1.1,h1.2])
    rw [card_image_of_injOn inj] at c
    change (L.card : ℝ) ≤ _
    linarith only [c]
  have sum : (G.card : ℝ)+F.card=E.card := by
    exact_mod_cast (show G.card+F.card=E.card from card_filter_add_card_filter_not _)
  refine ⟨F,filter_subset _ _,?_,fun e he => le_of_not_gt (mem_filter.mp he).2⟩
  have a := mul_le_mul_of_nonneg_left bound pk.le
  have b := mul_le_mul_of_nonneg_left cap pk.le
  linarith only [a,b,big,many,congrArg (fun y : ℝ => K*y) sum,
    mul_div_cancel₀ n pk.ne',pn]

/-- When the strip is thin relative to its population, a linear-sized
family of the motions can be chosen to be translations. -/
theorem translation_core {P U : Finset ℝ²} (s : DistancesSeparated P)
    (bad : diam (P : Set ℝ²) < (P.card : ℝ)-1) (inc : U ⊆ P)
    (X Y : ℝ² → ℝ) (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    {l W : ℝ} (pw : 1 ≤ W) (ys : ∀ p ∈ U, l ≤ Y p ∧ Y p ≤ l+W)
    (thin : 1000*W^2+100 ≤ U.card) {t : ℕ} (ht : 1 ≤ t) (many : P.card ≤ t*U.card)
    {K : ℝ} (low : 200*(10*(t : ℝ))^5 ≤ K)
    (wide : 800*(10*K^2)^3*K^2*W ≤ P.card)
    (size : (1024*(10*K^2)^2)^3 ≤ P.card) (tiny : 2*K ≤ P.card) :
    ∃ V : Finset ℝ², (P.card : ℝ) ≤ K*V.card ∧ ∀ v ∈ V,
      (P.card : ℝ) ≤ K*(U.filter (fun z => z+v ∈ U)).card := by
  classical
  have su : DistancesSeparated U := fun a b c d ha hb hc hd =>
    s a b c d (inc ha) (inc hb) (inc hc) (inc hd)
  obtain ⟨A,sa,B,sb,C,sc,a,b,c,apart,ex,gap,middle⟩ :=
    separated_groups su X Y xy (zero_le_one.trans pw) ys thin
  have big (m : ℕ) (u : U.card ≤ 10*m) : P.card ≤ 10*t*m :=
    (many.trans (Nat.mul_le_mul_left _ u)).trans_eq (by ring)
  obtain ⟨p,hp,E,sub,lim,G,inj,acts⟩ :=
    rich_motions s bad (sa.trans inc) (sb.trans inc) (sc.trans inc)
      (show 2*(1+1) ≤ 10*t by omega) (big _ a) (big _ b) (big _ c)
      apart (by simpa using ex)
  have pt : 1 ≤ (t : ℝ) := by exact_mod_cast ht
  have m : 1 ≤ 10*(t : ℝ) := by linarith only [pt]
  have t5 : 10*(t : ℝ) ≤ (10*(t : ℝ))^5 := by
    simpa using pow_le_pow_right₀ m (by decide : 1 ≤ 5)
  have hk : 1 ≤ K := by linarith only [m,t5,low]
  have pk := zero_lt_one.trans_le hk
  have ne := mem_product.mp hp
  have sizes : 100 ≤ U.card := by exact_mod_cast (show 100 ≤ (U.card : ℝ) by
    linarith only [thin,sq_nonneg W])
  have ag (x) (hx : x ∈ A) (y) (hy : y ∈ B) : 4*W^2 ≤ X y-X x :=
    le_trans (le_add_of_nonneg_right (by positivity)) (gap x hx y hy)
  have same (e) (he : e ∈ E) : dist e.1 e.2=dist p.1 p.2 := by
    obtain ⟨a',b',act,_⟩ := acts e he
    rw [←a',←b',direct_length act]
  have pop : 100*(P.card : ℝ) ≤ K*E.card := by
    have u : (P.card : ℝ) ≤ 2*(10*(t:ℝ))^5*E.card := by exact_mod_cast lim
    linarith only [u,mul_le_mul_of_nonneg_right low (Nat.cast_nonneg E.card)]
  obtain ⟨F,fe,bnd,far⟩ := far_bases su sa sb X Y xy pw ys (by omega) (by omega)
    ag sub same pk tiny pop (X p.1)
  have hl : W^2 ≤ P.card := by
    have u : (U.card : ℝ) ≤ P.card := Nat.cast_le.mpr (card_le_card inc)
    linarith only [u,thin,sq_nonneg W]
  have g0 : (P.card : ℝ) ≤ K*(X p.2-X p.1) := by
    have h := gap _ ne.1 _ ne.2
    have g : (U.card : ℝ)/100 ≤ X p.2-X p.1 := by linarith only [h,sq_nonneg W]
    have e : 100*(t:ℝ) ≤ K := by linarith only [t5,low,pt]
    have z : (P.card : ℝ) ≤ t*(U.card : ℝ) := by exact_mod_cast many
    linarith only [z,mul_le_mul_of_nonneg_right e (Nat.cast_nonneg U.card),
      mul_le_mul_of_nonneg_left g pk.le]
  have k3 : 2*(10*(t:ℝ))^3 ≤ K := by
    linarith only [low,pow_le_pow_right₀ m (by decide : 3 ≤ 5),one_le_pow₀ (n:=5) m]
  let v := fun e => G e p.1-p.1
  have trans (e) (he : e ∈ F) : (∀ z, G e z=z+v e) ∧
      (P.card : ℝ) ≤ K*(U.filter (fun z => z+v e ∈ U)).card := by
    obtain ⟨h1,h2,act,num⟩ := acts e (fe he)
    have d := mem_product.mp (sub (fe he))
    let Z := C.filter (fun z => G e z ∈ C)
    have count : (P.card : ℝ) ≤ K*Z.card :=
      (show (P.card : ℝ) ≤ 2*(10*(t:ℝ))^3*Z.card by unfold Z; exact_mod_cast num).trans
        (mul_le_mul_of_nonneg_right k3 (Nat.cast_nonneg _))
    have gz (z) (hz : z ∈ Z) := sc (mem_filter.mp hz).2
    have sz : Z ⊆ U := (filter_subset _ C).trans sc
    obtain ⟨w,hw⟩ := base_shift s bad sz inc X Y xy act gz rfl hk pw ys wide hl size tiny
      count (sa ne.1) (sb ne.2) (by rw [h1];exact sa d.1) (by rw [h2];exact sb d.2)
      g0 (by rw [h1];exact far e he)
      (by linarith only [ag _ ne.1 _ ne.2,sq_nonneg W])
      (by rw [h1,h2]; linarith only [ag _ d.1 _ d.2,sq_nonneg W]) (by
        intro z hz
        rw [h1]
        exact ⟨middle _ ne.1 z (mem_filter.mp hz).1,middle _ d.1 _ (mem_filter.mp hz).2⟩)
    have h : v e=w := by unfold v;rw [hw];abel
    rw [h]
    refine ⟨hw,count.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card ?_)) pk.le)⟩
    intro z hz
    exact mem_filter.mpr ⟨sz hz,by rw [←hw];exact gz _ hz⟩
  have unique : Set.InjOn v (F : Set (ℝ² × ℝ²)) := by
    intro e he f hf eq
    apply inj (fe he) (fe hf)
    funext z
    rw [(trans e he).1,(trans f hf).1,eq]
  refine ⟨F.image v,by rw [card_image_of_injOn unique];exact bnd,?_⟩
  intro w hw
  obtain ⟨e,he,rfl⟩ := mem_image.mp hw
  exact (trans _ he).2

/-- Rich translations from a strip of arbitrary square-root width.
The hypotheses are explicit to allow the parameters to vary with n. -/
theorem strip_translations {P S : Finset ℝ²} (s : DistancesSeparated P)
    (bad : diam (P : Set ℝ²) < (P.card : ℝ)-1) (sub : S ⊆ P)
    (X Y : ℝ² → ℝ) (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    {l W : ℝ} (pw : 0 < W) (ys : ∀ p ∈ S, l ≤ Y p ∧ Y p ≤ l+W)
    (t j : ℕ) (ht : 1 ≤ t) (hj : 1 ≤ j) (many : P.card ≤ t*S.card)
    (width : 8000*(t:ℝ)*W^2 ≤ (j:ℝ)*P.card) (num : 10000*t*j ≤ P.card)
    {K : ℝ} (low : 200*(20*(t : ℝ)*j)^5 ≤ K)
    (wide : (800*(10*K^2)^3*K^2)^2 ≤ P.card)
    (size : (1024*(10*K^2)^2)^3 ≤ P.card) (tiny : 2*K ≤ P.card) :
    ∃ V : Finset ℝ², (P.card : ℝ) ≤ K*V.card ∧ ∀ v ∈ V,
      (P.card : ℝ) ≤ K*(S.filter (fun z => z+v ∈ S)).card := by
  classical
  obtain ⟨U,inc,k,b,band⟩ := height_slice S Y pw ys j hj
  have h : P.card ≤ 2*t*j*U.card :=
    (many.trans (Nat.mul_le_mul_left _ k)).trans_eq (by ring)
  have un : 5000 ≤ U.card := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*t*j by positivity)
    exact le_trans (le_of_eq (by ring)) (num.trans h)
  have pt : 0 < (t:ℝ) := by exact_mod_cast ht
  have pj : 0 < (j:ℝ) := by exact_mod_cast hj
  have thin : 1000*(W/j+1)^2+100 ≤ U.card := by
    have h1 : (P.card : ℝ) ≤ 2*t*j*U.card := by exact_mod_cast h
    have m : 4000*(W/j)^2 ≤ U.card := by
      rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity)]
      apply le_of_mul_le_mul_left _ (show 0 < 2*(t:ℝ) by positivity)
      linarith only [width,mul_le_mul_of_nonneg_left h1 pj.le]
    linarith only [m,sq_nonneg (W/j-1),show 5000 ≤ (U.card:ℝ) by exact_mod_cast un]
  have kp : 0 < K := lt_of_lt_of_le (by positivity) low
  have c : (W/j+1)^2 ≤ P.card := by
    have y : (U.card : ℝ) ≤ P.card := Nat.cast_le.mpr (card_le_card (inc.trans sub))
    linarith only [thin,sq_nonneg (W/j+1),y]
  have z : 800*(10*K^2)^3*K^2*(W/j+1) ≤ P.card := by
    rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,sq (P.card : ℝ)]
    exact mul_le_mul wide c (sq_nonneg _) (Nat.cast_nonneg _)
  have d : 1 ≤ W/j+1 := le_add_of_nonneg_left (by positivity)
  obtain ⟨V,ct,acts⟩ := translation_core s bad (inc.trans sub) X Y xy d
    (l:=b) (fun x hx => ⟨(band x hx).1,by linarith only [(band x hx).2]⟩)
    thin (by exact Nat.succ_le_of_lt (by positivity : 0 < 2*t*j)) h
    (by push_cast; convert low using 1; ring) z size tiny
  refine ⟨V,ct,?_⟩
  intro v hv
  refine (acts v hv).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card ?_)) kp.le)
  intro x hx
  obtain ⟨q,r⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨inc q,inc r⟩

/-- Encode a two-dimensional family of translation starts by one scalar.
At a common projection level the perpendicular coordinate separates starts.
At different levels the projection dominates the transverse error. -/
lemma projection_gap {L x y a b d u v : ℝ}
    (pl : 1 ≤ L) (pd : 0 < d) (pu : 0 ≤ u) (pv : 0 ≤ v)
    (axis : a^2+b^2=L^2) (len : x^2+y^2=d^2)
    (left : u^2=(x+a)^2+(y+b)^2) (right : v^2=(x-a)^2+(y-b)^2)
    (away : u ≠ v → 1 ≤ |u-v|) (step : L ≠ u → 1 ≤ |L-u|) :
    Real.sqrt L ≤ |4*(a*x+b*y)+(a*y-b*x)/L| := by
  have ll := zero_lt_one.trans_le pl
  have r : Real.sqrt L ≤ L := by
    rw [←sq_le_sq₀ (Real.sqrt_nonneg _) ll.le,Real.sq_sqrt ll.le]
    nlinarith only [pl]
  have proj : ((a*y-b*x)/L)^2+((a*x+b*y)/L)^2=d^2 := by
    rw [div_pow,div_pow,←add_div,div_eq_iff (by positivity)]
    linear_combination (x^2+y^2)*axis+L^2*len
  by_cases h : u=v
  · have z : a*x+b*y=0 := by rw [←h] at right; linarith only [left,right]
    have e : u^2=L^2+d^2 := by linarith only [axis,len,left,z]
    have lt : L<u := (sq_lt_sq₀ ll.le pu).mp (by linarith only [e,sq_pos_of_pos pd])
    have g := step lt.ne
    rw [abs_of_neg (sub_neg.mpr lt)] at g
    have t := pow_le_pow_left₀ (show 0 ≤ L+1 by linarith) (show L+1 ≤ u by linarith) 2
    rw [z,div_eq_mul_inv (0:ℝ),zero_mul,zero_pow (by decide : 2 ≠ 0),add_zero] at proj
    rw [z,mul_zero,zero_add,←sq_le_sq₀ (Real.sqrt_nonneg _) (abs_nonneg _),sq_abs,Real.sq_sqrt ll.le]
    linarith only [proj,t,e,pl]
  have q := mul_le_mul_of_nonneg_right (away h) (add_nonneg pu pv)
  rw [one_mul,← abs_of_nonneg (add_nonneg pu pv),←abs_mul] at q
  have g : u+v ≤ |4*(a*x+b*y)| := by
    rw [abs_of_nonneg (add_nonneg pu pv),show (u-v)*(u+v)=4*(a*x+b*y) by
      linarith only [left,right]] at q
    exact q
  have e : L+d ≤ u+v := by
    rw [←sq_le_sq₀ (add_nonneg ll.le pd.le) (add_nonneg pu pv)]
    linarith only [sq_nonneg (L-d),mul_nonneg pu pv,axis,len,left,right]
  have t : |(a*y-b*x)/L| ≤ d := by
    rw [←sq_le_sq₀ (abs_nonneg _) pd.le,sq_abs]
    linarith only [proj,sq_nonneg ((a*x+b*y)/L)]
  have f := abs_sub_abs_le_abs_sub (4*(a*x+b*y)) (-((a*y-b*x)/L))
  rw [abs_neg,sub_neg_eq_add] at f
  linarith only [r,g,e,t,f]

lemma shifted_axes (X Y : ℝ² → ℝ) (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    (p v : ℝ²) : X (p+v)=X p+(X v-X 0) ∧ Y (p+v)=Y p+(Y v-Y 0) := by
  have h := turn_gap X Y xy p 0 (p+v) v
  rw [add_sub_cancel_left,sub_zero,dist_self] at h
  constructor
  · have e : X (p+v)-X p-(X v-X 0)=0 :=
      sq_eq_zero_iff.mp (by linarith only [h,sq_nonneg (X (p+v)-X p-(X v-X 0)),sq_nonneg (Y (p+v)-Y p-(Y v-Y 0))])
    linarith only [e]
  have e : Y (p+v)-Y p-(Y v-Y 0)=0 :=
    sq_eq_zero_iff.mp (by linarith only [h,sq_nonneg (X (p+v)-X p-(X v-X 0)),sq_nonneg (Y (p+v)-Y p-(Y v-Y 0))])
  linarith only [e]

lemma transverse_bound {a b x y L n : ℝ} (pos : 0 < L) (nn : 0 ≤ n)
    (len : a^2+b^2=L^2) (h : x^2+y^2 ≤ n^2) : |(a*y-b*x)/L| ≤ n := by
  rw [←sq_le_sq₀ (abs_nonneg _) nn,sq_abs,div_pow,div_le_iff₀ (by positivity)]
  have e : (a*y-b*x)^2+(a*x+b*y)^2=(x^2+y^2)*L^2 := by
    linear_combination (x^2+y^2)*len
  linarith only [e,sq_nonneg (a*x+b*y),mul_le_mul_of_nonneg_right h (sq_nonneg L)]

theorem projection_pack {P S : Finset ℝ²} (s : DistancesSeparated P)
    (sub : S ⊆ P) {v : ℝ²} (non : v ≠ 0) (hit : ∀ p ∈ S, p+v ∈ P)
    (X Y : ℝ² → ℝ) (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    {n R : ℝ} (nn : 0 ≤ n) (rr : 0 ≤ R)
    (top : ∀ p ∈ S, ∀ q ∈ S, dist p q ≤ n)
    (span : ∀ p ∈ S, ∀ q ∈ S, |(X v-X 0)*(X p-X q)+(Y v-Y 0)*(Y p-Y q)| ≤ R) :
    Real.sqrt (dist v 0)*S.card ≤ 4*R+n+Real.sqrt (dist v 0) := by
  classical
  rcases S.eq_empty_or_nonempty with h|⟨w,hw⟩
  · rw [h,card_empty,Nat.cast_zero,mul_zero]; positivity
  let a := X v-X 0
  let b := Y v-Y 0
  let L := dist v 0
  have axis : a^2+b^2=L^2 := (xy v 0).symm
  have tr (p : ℝ²) : dist (p+v) p = L := by
    rw [dist_eq_norm,add_sub_cancel_left]
    exact (dist_zero_right v).symm
  have pl : 1 ≤ L := (positive_gap s (hit w hw) (sub hw)
    (fun e => non (add_left_cancel (show w+v=w+0 by rw [e,add_zero])))).trans_eq (tr w)
  have ll := zero_lt_one.trans_le pl
  let f := fun p => 4*(a*X p+b*Y p)+(a*Y p-b*X p)/L
  have form (p q) : f p-f q = 4*(a*(X p-X q)+b*(Y p-Y q))+
      (a*(Y p-Y q)-b*(X p-X q))/L := by unfold f; ring
  refine pack S f (Real.sqrt_pos.mpr ll) (by positivity) ?_ ?_
  · intro p hp q hq ne
    rw [form]
    apply projection_gap pl (dist_pos.mpr ne) (dist_nonneg (x:=p+v) (y:=q))
      (dist_nonneg (x:=p) (y:=q+v)) axis (xy p q).symm
    · rw [xy,(shifted_axes X Y xy p v).1,(shifted_axes X Y xy p v).2]
      unfold a b; ring
    · rw [xy,(shifted_axes X Y xy q v).1,(shifted_axes X Y xy q v).2]
      unfold a b; ring
    · exact s _ _ _ _ (hit _ hp) (sub hq) (sub hp) (hit _ hq)
    rw [←tr w]
    exact s _ _ _ _ (hit w hw) (sub hw) (hit _ hp) (sub hq)
  intro p hp q hq
  rw [form]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
  exact add_le_add (mul_le_mul_of_nonneg_left (span p hp q hq) (by norm_num))
    (transverse_bound ll nn axis (by rw [←xy];exact pow_le_pow_left₀ dist_nonneg (top p hp q hq) 2))

lemma nearby_translations {S V : Finset ℝ²} (X Y : ℝ² → ℝ)
    (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    {n K : ℝ} (hn : 0 < n) (hk : 1 ≤ K)
    (size : 16*K^4 ≤ n) (cnt : (S.card : ℝ) ≤ n)
    (top : ∀ p ∈ S, ∀ q ∈ S, dist p q ≤ n) (num : n ≤ K*V.card)
    (many : ∀ v ∈ V, n ≤ K*(S.filter (fun z => z+v ∈ S)).card) :
    ∃ v : ℝ², v ≠ 0 ∧ |X v-X 0| ≤ 32*K^4 ∧
      ∃ Z ⊆ S, n ≤ 2*K^3*Z.card ∧ ∀ z ∈ Z, z+v ∈ S := by
  classical
  let L := fun v => S.filter (fun z => z+v ∈ S)
  have left (v) : L v ⊆ S := filter_subset _ _
  have right (v) (z) (h : z ∈ L v) : z+v ∈ S := (mem_filter.mp h).2
  have pk := zero_lt_one.trans_le hk
  have span (v) (hv : v ∈ V) : X 0-n ≤ X v ∧ X v ≤ X 0-n+2*n := by
    have ne : (L v).Nonempty := by
      have b : n ≤ K*(L v).card := many v hv
      by_contra! h
      rw [h,card_empty,Nat.cast_zero,mul_zero] at b
      exact hn.not_ge b
    obtain ⟨x,hx⟩ := ne
    have u := pow_le_pow_left₀ dist_nonneg (top (x+v) (right v x hx) x (left v hx)) 2
    rw [xy,(shifted_axes X Y xy x v).1,add_sub_cancel_left] at u
    have a : |X v-X 0| ≤ n := by
      rw [←sq_le_sq₀ (abs_nonneg _) hn.le,sq_abs]
      linarith only [u,sq_nonneg (Y (x+v)-Y x)]
    obtain ⟨d,e⟩ := abs_le.mp a
    constructor <;> linarith only [d,e]
  let j := ⌈n/(16*K^4)⌉₊
  have lo : n ≤ j*(16*K^4) := (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _)
  have pj : 0 < (j : ℝ) := pos_of_mul_pos_left (hn.trans_le lo) (by positivity)
  have hi : (j : ℝ)*(16*K^4) ≤ 2*n := by
    have h : (j : ℝ) < n/(16*K^4)+1 := Nat.ceil_lt_add_one (by positivity)
    have a := (lt_div_iff₀ (by positivity)).mp (show (j:ℝ)-1 < n/(16*K^4) by linarith only [h])
    linarith only [a,size]
  obtain ⟨T,tv,k,l,band⟩ := height_slice V X (show 0 < 2*n by positivity)
    span j (by exact_mod_cast pj)
  have mass : 4*K^3 ≤ T.card := by
    have h : (V.card : ℝ) ≤ 2*j*(T.card : ℝ) := by exact_mod_cast k
    have f : n ≤ 2*K*j*T.card := by linarith only [num,mul_le_mul_of_nonneg_left h pk.le]
    apply le_of_mul_le_mul_left _ (show 0 < 4*K*n by positivity)
    linarith only [mul_le_mul_of_nonneg_left f (show 0 ≤ 16*K^4 by positivity),
      mul_le_mul_of_nonneg_right hi (show 0 ≤ 2*K*T.card by positivity)]
  have ne : T.Nonempty := by
    by_contra! h
    rw [h,card_empty,Nat.cast_zero] at mass
    exact (show 0 < 4*K^3 by positivity).not_ge mass
  obtain ⟨p,hp,J,sub,m,good⟩ := popular_lists T L S hn hk ne
    (cnt.trans (le_mul_of_one_le_left hn.le hk)) (fun v _ => left v)
    (fun v hv => many v (tv hv)) (fun v _ => (Nat.cast_le.mpr (card_le_card (left v))).trans cnt)
  have j2 : 1 < J.card := by
    by_contra! h
    have h' : (J.card : ℝ) ≤ 1 := by exact_mod_cast h
    linarith only [m,mass,mul_le_mul_of_nonneg_left h' (show 0 ≤ 2*K^3 by positivity),
      show 0 < K^3 by positivity]
  obtain ⟨q,hq,qp⟩ : ∃ q ∈ J, q ≠ p := by
    obtain ⟨x,hx,y,hy,ne'⟩ := one_lt_card.mp j2
    by_cases h : x=p
    · exact ⟨y,hy,h ▸ ne'.symm⟩
    exact ⟨x,hx,h⟩
  let Z := (L p ∩ L q).image (·+p)
  refine ⟨q-p,sub_ne_zero.mpr qp,?_,Z,?_,?_,?_⟩
  · have a := (shifted_axes X Y xy p (q-p)).1
    rw [add_sub_cancel] at a
    have u : 2*n/j ≤ 32*K^4 := (div_le_iff₀ pj).mpr (by linarith only [lo])
    exact abs_le.mpr (by constructor <;> linarith only [a,u,band p hp,band q (sub hq)])
  · intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    exact right p _ (mem_inter.mp hw).1
  · unfold Z
    rw [card_image_of_injOn (by exact fun _ _ _ _ h => add_right_cancel h)]
    exact good q hq
  intro z hz
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
  rw [show w+p+(q-p)=w+q by abel]
  exact right q _ (mem_inter.mp hw).2

/-- A positive density of rich translations in a square-root strip forces
one bounded nonzero translation with a positive density of starts. -/
theorem short_vector {P S V : Finset ℝ²} (s : DistancesSeparated P)
    (bad : diam (P : Set ℝ²) < (P.card : ℝ)-1) (sub : S ⊆ P)
    (X Y : ℝ² → ℝ) (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    {l W K : ℝ} (ys : ∀ p ∈ S, l ≤ Y p ∧ Y p ≤ l+W) (hk : 1 ≤ K)
    (thin : W^2 ≤ K^4*P.card) (size : 16*K^4 ≤ P.card)
    (num : (P.card : ℝ) ≤ K*V.card)
    (many : ∀ v ∈ V, (P.card : ℝ) ≤ K*(S.filter (fun z => z+v ∈ S)).card) :
    ∃ v : ℝ², v ≠ 0 ∧ dist v 0 ≤ 300000*K^14 ∧
      (P.card : ℝ) ≤ 2*K^3*(S.filter (fun z => z+v ∈ S)).card := by
  classical
  let n := (P.card : ℝ)
  have pk := zero_lt_one.trans_le hk
  have pn : 0 < n := lt_of_lt_of_le (by positivity) size
  have top (p) (hp : p ∈ S) (q) (hq : q ∈ S) : dist p q ≤ n :=
    (dist_le_diam_of_mem P.finite_toSet.isBounded (sub hp) (sub hq)).trans
      (by unfold n;linarith only [bad])
  obtain ⟨v,ne,ax,Z,inc,ct,hit⟩ := nearby_translations X Y xy pn hk size
    (Nat.cast_le.mpr (card_le_card sub)) top num many
  have nz : Z.Nonempty := by
    by_contra! e
    rw [e,card_empty,Nat.cast_zero,mul_zero] at ct
    exact pn.not_ge ct
  obtain ⟨w,hw⟩ := nz
  have by' : |Y v-Y 0| ≤ W := by
    have h := (shifted_axes X Y xy w v).2
    exact abs_le.mpr (by constructor <;> linarith only [h,ys w (inc hw),ys _ (hit w hw)])
  have wp := (abs_nonneg _).trans by'
  have h := projection_pack s (inc.trans sub) ne (fun z hz => sub (hit z hz)) X Y xy
    pn.le (show 0 ≤ 33*K^4*n by positivity) (fun p hp q hq => top p (inc hp) q (inc hq)) (by
      intro p hp q hq
      have hx : |X p-X q| ≤ n := by
        rw [← sq_le_sq₀ (abs_nonneg _) pn.le,sq_abs]
        have d := pow_le_pow_left₀ dist_nonneg (top _ (inc hp) _ (inc hq)) 2
        rw [xy] at d
        linarith only [d,sq_nonneg (Y p-Y q)]
      have hy : |Y p-Y q| ≤ W := abs_le.mpr (by
        constructor <;> linarith only [ys p (inc hp),ys q (inc hq)])
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul]
      change W^2 ≤ K^4*n at thin
      linarith only [thin,mul_le_mul ax hx (abs_nonneg _) (by positivity),
        mul_le_mul by' hy (abs_nonneg _) wp])
  have z : n ≤ 4*K^3*((Z.card : ℝ)-1) := by
    change 16*K^4 ≤ n at size
    linarith only [ct,size,pow_le_pow_right₀ hk (by decide : 3 ≤ 4),one_le_pow₀ (n:=3) hk]
  have q : Real.sqrt (dist v 0)*((Z.card : ℝ)-1) ≤ 133*K^4*n := by
    linarith only [h,mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=4) hk) pn.le]
  have le : Real.sqrt (dist v 0) ≤ 532*K^7 := by
    apply le_of_mul_le_mul_right _ pn
    linarith only [mul_le_mul_of_nonneg_left q (show 0 ≤ 4*K^3 by positivity),
      mul_le_mul_of_nonneg_left z (Real.sqrt_nonneg (dist v 0))]
  refine ⟨v,ne,?_,ct.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card ?_)) (by positivity))⟩
  · have t := pow_le_pow_left₀ (Real.sqrt_nonneg _) le 2
    rw [Real.sq_sqrt dist_nonneg] at t
    linarith only [t,show 0 ≤ K^14 by positivity]
  exact fun x hx => mem_filter.mpr ⟨inc hx,hit x hx⟩

/-- A rank certificate for any finite unit-separated positive spectrum. -/
lemma ordered_ranks (F : Finset ℝ) {a D : ℝ}
    (bounds : ∀ x ∈ F, 1 + a ≤ x ∧ x ≤ D)
    (sep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → 1 ≤ |x-y|) :
    ∃ J : ℝ → ℕ, ∃ E : ℝ → ℝ,
      (∀ x ∈ F, x = J x + E x ∧ a ≤ E x ∧ E x ≤ D - F.card) ∧
      (∀ x ∈ F, ∀ y ∈ F, x ≤ y → E x ≤ E y) ∧
      ∀ x ∈ F, ∀ y ∈ F, x < y → J x < J y := by
  classical
  let I := fun x => F.filter (· ≤ x)
  let J := fun x => (I x).card
  let E := fun x => x - (J x : ℝ)
  have count (S : Finset ℝ) (hs : S ⊆ F) (x u : ℝ) (hx : x ∈ F) (hu : x ≤ u)
      (h : ∀ z ∈ S, x < z ∧ z ≤ u) : (S.card : ℝ) ≤ u-x := by
    have c := interval S id (r:=1) one_pos
      (fun z hz w hw => sep z (hs hz) w (hs hw)) (x+1) u (by linarith) (by
        intro z hz
        obtain ⟨lt,le⟩ := h z hz
        have d := sep z (hs hz) x hx lt.ne'
        rw [abs_of_pos (sub_pos.mpr lt)] at d
        exact ⟨by dsimp; linarith, le⟩)
    linarith
  have pair (x y : ℝ) (hx : x ∈ F) (hy : y ∈ F) (h : x ≤ y) :
      (J y : ℝ) - J x ≤ y-x := by
    have sub : I x ⊆ I y := fun z hz => mem_filter.mpr
      ⟨(mem_filter.mp hz).1, ((mem_filter.mp hz).2 : z ≤ x).trans h⟩
    have c := count (I y \ I x)
      (fun z hz => (mem_filter.mp (mem_sdiff.mp hz).1).1) x y hx h (by
        intro z hz
        obtain ⟨hin,hout⟩ := mem_sdiff.mp hz
        obtain ⟨hz',le⟩ := mem_filter.mp hin
        exact ⟨lt_of_not_ge (fun he => hout (mem_filter.mpr ⟨hz',he⟩)),le⟩)
    have eq : ((I y \ I x).card : ℝ) + J x = J y := by
      exact_mod_cast card_sdiff_add_card_eq_card sub
    linarith
  refine ⟨J,E,?_,?_,?_⟩
  · intro x hx
    have c := interval (I x) id (r:=1) one_pos
      (fun z hz w hw => sep z (mem_filter.mp hz).1 w (mem_filter.mp hw).1)
      (1+a) x (by linarith [(bounds x hx).1]) (by
        intro z hz
        exact ⟨(bounds z (mem_filter.mp hz).1).1,(mem_filter.mp hz).2⟩)
    have d := count (F \ I x) sdiff_subset x D hx (bounds x hx).2 (by
      intro z hz
      obtain ⟨hin,hout⟩ := mem_sdiff.mp hz
      exact ⟨lt_of_not_ge (fun he => hout (mem_filter.mpr ⟨hin,he⟩)),(bounds z hin).2⟩)
    have eq : ((F \ I x).card : ℝ) + (I x).card = F.card := by
      exact_mod_cast card_sdiff_add_card_eq_card (show I x ⊆ F from filter_subset _ _)
    dsimp [E,J]
    exact ⟨by ring, by linarith, by linarith⟩
  · intro x hx y hy h
    dsimp only [E]
    linarith [pair x y hx hy h]
  · intro x hx y hy h
    have inc : I x ⊆ I y := fun z hz => mem_filter.mpr
      ⟨(mem_filter.mp hz).1, ((mem_filter.mp hz).2 : z ≤ x).trans h.le⟩
    exact card_lt_card ⟨inc,fun rev => h.not_ge
      ((mem_filter.mp (rev (show y ∈ I y from mem_filter.mpr ⟨hy,le_rfl⟩))).2)⟩

lemma ray_width {x y t c r d b n K : ℝ}
    (pr : 1 ≤ r) (pd : 0 ≤ d) (dn : d ≤ n)
    (tt : 0 ≤ t) (gap : t ≤ b-d) (small : b-d ≤ r)
    (error : n*(b-d-t) ≤ K)
    (circle : x^2+y^2 = r^2*d^2) (proj : 2*x = b^2-d^2-r^2)
    (axis : t^2+c^2=r^2) (side : 0 ≤ y*c) :
    ((t*y-c*x)/r^2)^2 ≤ 4*n*(K+r^2) := by
  have pos : 0 < r := by linarith
  have nn : 0 ≤ n := pd.trans dn
  have kk : 0 ≤ K := le_trans
    (mul_nonneg nn (sub_nonneg.mpr gap)) error
  have tr : t ≤ r := gap.trans small
  have dx : |x-t*d| ≤ K+r^2 := by
    have a := mul_nonneg pd (sub_nonneg.mpr gap)
    have h := mul_le_mul_of_nonneg_right dn (sub_nonneg.mpr gap)
    have eq := pow_le_pow_left₀ (tt.trans gap) small 2
    apply abs_le.mpr
    constructor <;> linarith only [proj,sq_nonneg (b-d),sq_nonneg r,kk,a,h,error,eq]
  have xl : |x| ≤ r*n := by
    have h := mul_le_mul_of_nonneg_left dn pos.le
    refine le_trans ?_ h
    rw [← sq_le_sq₀ (abs_nonneg _) (mul_nonneg pos.le pd),sq_abs,mul_pow]
    linarith only [circle,sq_nonneg y]
  have tl : |t*d| ≤ r*n := by
    rw [abs_of_nonneg (mul_nonneg tt pd)]
    exact mul_le_mul tr dn pd pos.le
  have u : |x-t*d| ≤ 2*(r*n) := (abs_sub _ _).trans (by linarith only [xl,tl])
  have v : |x+t*d| ≤ 2*(r*n) := (abs_add_le _ _).trans (by linarith only [xl,tl])
  have xerr : (x-t*d)^2 ≤ (K+r^2)*(2*(r*n)) := by
    rw [← sq_abs,sq]
    exact mul_le_mul dx u (abs_nonneg _) (by positivity)
  have yerr : (y-c*d)^2 ≤ (K+r^2)*(2*(r*n)) := by
    have h := mul_le_mul dx v (abs_nonneg _) (by positivity : 0 ≤ K+r^2)
    rw [← abs_mul] at h
    have a : (x-t*d)*(x+t*d) = (c*d)^2-y^2 := by linear_combination circle-d^2*axis
    rw [a] at h
    have le : |y-c*d| ≤ |y+c*d| := by
      rw [← sq_le_sq₀ (abs_nonneg _) (abs_nonneg _),sq_abs,sq_abs]
      linarith only [mul_nonneg side pd]
    calc
      _ = |y-c*d| * |y-c*d| := by rw [← sq,sq_abs]
      _ ≤ |y-c*d| * |y+c*d| := mul_le_mul_of_nonneg_left le (abs_nonneg _)
      _ = |(c*d)^2-y^2| := by rw [← abs_mul, ← abs_neg ((c*d)^2-y^2)]; congr 1; ring
      _ ≤ _ := h
  rw [div_pow,div_le_iff₀ (by positivity)]
  have id : (t*y-c*x)^2+(t*(x-t*d)+c*(y-c*d))^2 =
      r^2*((x-t*d)^2+(y-c*d)^2) := by
    linear_combination ((x-t*d)^2+(y-c*d)^2)*axis
  have rle := mul_le_mul_of_nonneg_right (show r ≤ r^2 by nlinarith)
    (show 0 ≤ 4*n*(K+r^2)*r^2 by positivity)
  linarith only [id,sq_nonneg (t*(x-t*d)+c*(y-c*d)),rle,
    mul_le_mul_of_nonneg_left (add_le_add xerr yerr) (sq_nonneg r)]

/-- Pigeonhole the rank jump and the residue of its starting rank.
Distinct intervals in this class can touch but cannot overlap in their interiors. -/
lemma rank_group {α : Type*} (S : Finset α) (d b : α → ℝ)
    {J : ℝ → ℕ} {E : ℝ → ℝ} {F : Finset ℝ} {H : ℕ} {n r : ℝ}
    (pos : 1 ≤ H) (small : r < H)
    (large : 1024*(H : ℝ)^2 ≤ n) (count : n ≤ 32*S.card)
    (rank : ∀ x ∈ F, x = J x + E x ∧ 0 ≤ E x ∧ E x ≤ H)
    (mono : ∀ x ∈ F, ∀ y ∈ F, x ≤ y → E x ≤ E y)
    (strict : ∀ x ∈ F, ∀ y ∈ F, x < y → J x < J y)
    (rows : ∀ p ∈ S, d p ∈ F ∧ b p ∈ F ∧ d p < b p ∧ b p-d p ≤ r)
    (pair : ∀ p ∈ S, ∀ q ∈ S, d p = d q → b p = b q → p=q) :
    ∃ U ⊆ S, n ≤ 64*(H : ℝ)^2*U.card ∧
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ r ∧ ∀ p ∈ U, t ≤ b p-d p ∧
        n*(b p-d p-t) ≤ 128*(H : ℝ)^3 := by
  classical
  have ph : 1 ≤ (H : ℝ) := by exact_mod_cast pos
  let f := fun p => (J (b p)-J (d p), J (d p)%H)
  have data (p) (hp : p ∈ S) :
      J (d p) < J (b p) ∧ ((J (b p)-J (d p) : ℕ) : ℝ) ≤ b p-d p := by
    obtain ⟨a,c,l,_⟩ := rows p hp
    have h := strict _ a _ c l
    rw [Nat.cast_sub h.le]
    exact ⟨h,by linarith only [(rank _ a).1,(rank _ c).1,mono _ a _ c l.le]⟩
  have mem (p) (hp : p ∈ S) : f p ∈ range H ×ˢ range H := by
    have h := (data p hp).2.trans_lt ((rows p hp).2.2.2.trans_lt small)
    exact mem_product.mpr ⟨mem_range.mpr (by exact_mod_cast h),
      mem_range.mpr (Nat.mod_lt _ pos)⟩
  have ne : (range H ×ˢ range H).Nonempty :=
    ⟨(0,0),mem_product.mpr ⟨mem_range.mpr pos,mem_range.mpr pos⟩⟩
  obtain ⟨T,sub,many,⟨i,j⟩,tag,lab⟩ := bucket S _ ne f mem
  rw [card_product,card_range] at many
  have atT (p) (hp : p ∈ T) : J (b p) = J (d p)+i ∧ J (d p)%H = j := by
    have h := lab p hp
    unfold f at h
    rw [Prod.mk.injEq] at h
    have t := (data p (sub hp)).1
    omega
  have inj (x) (hx : x ∈ F) (y) (hy : y ∈ F) (e : J x=J y) : x=y := by
    rcases lt_trichotomy x y with h|h|h
    · exact False.elim ((strict x hx y hy h).ne e)
    · exact h
    exact False.elim ((strict y hy x hx h).ne e.symm)
  have ordered (p) (hp : p ∈ T) (q) (hq : q ∈ T) (lt : J (d p) < J (d q)) :
      E (b p) ≤ E (d q) := by
    have step := residue_spacing ((atT p hp).2.trans (atT q hq).2.symm) lt
    have bp := (rows p (sub hp)).2.1
    have dq := (rows q (sub hq)).1
    apply mono _ bp _ dq
    by_contra! flip
    have bad := strict _ dq _ bp flip
    have hi := mem_range.mp (mem_product.mp tag).1
    have l := (atT p hp).1
    omega
  have num : n ≤ (32*(H : ℝ)^2)*T.card := by
    have c : (S.card : ℝ) ≤ H*H*(T.card : ℝ) := by exact_mod_cast many
    linarith only [c,count]
  have mm : 1 ≤ 32*(H : ℝ)^2 := by nlinarith
  obtain ⟨U,ut,size,ok⟩ := small_steps T (fun p => E (d p)) (fun p => E (b p))
    ph mm (by linarith only [large,sq_nonneg (H : ℝ)]) num
    (fun p hp => (rank _ (rows p (sub hp)).1).2) (by
      intro p hp q hq ne'
      rcases lt_trichotomy (J (d p)) (J (d q)) with h|h|h
      · exact Or.inl (ordered p hp q hq h)
      · have p1 := rows p (sub hp)
        have q1 := rows q (sub hq)
        have e := inj _ p1.1 _ q1.1 h
        have e' := inj _ p1.2.1 _ q1.2.1 (by rw [(atT _ hp).1,(atT _ hq).1,h])
        exact False.elim (ne' (pair p (sub hp) q (sub hq) e e'))
      exact Or.inr (ordered q hq p hp h))
  have bound (p) (hp : p ∈ U) : (i : ℝ) ≤ b p-d p := by
    have h := (data p (sub (ut hp))).2
    rwa [(atT p (ut hp)).1,Nat.add_sub_cancel_left] at h
  have un : U.Nonempty := by
    by_contra! h
    rw [h,card_empty,Nat.cast_zero] at size
    nlinarith
  obtain ⟨z,hz⟩ := un
  refine ⟨U,ut.trans sub,by linarith only [size],i,Nat.cast_nonneg _,
    (bound _ hz).trans (rows z (sub (ut hz))).2.2.2,?_⟩
  intro p hp
  have a := rows p (sub (ut hp))
  have e : b p-d p-i = E (b p)-E (d p) := by
    have h := (rank _ a.2.1).1
    rw [(atT _ (ut hp)).1,Nat.cast_add] at h
    linarith only [h,(rank _ a.1).1]
  exact ⟨bound _ hp,by rw [e]; linarith only [ok p hp]⟩

lemma band_from_ray {S : Finset ℝ²} {A B : ℝ²} {n H t r : ℝ}
    (pr : 1 ≤ r) (small : r < H) (pn : 0 < n) (tt : 0 ≤ t) (tr : t ≤ r)
    (X Y : ℝ² → ℝ)
    (metric : ∀ p q, r^2*dist p q^2 = (X p-X q)^2+(Y p-Y q)^2)
    (circ : ∀ p, (X p)^2+(Y p)^2 = r^2*dist p A^2)
    (proj : ∀ p, 2*X p = dist p B^2-dist p A^2-r^2)
    (side : ∀ p ∈ S, ∀ q ∈ S, (Y p < 0 ↔ Y q < 0))
    (rows : ∀ p ∈ S, dist p A ≤ n ∧ dist p B-dist p A ≤ r ∧
      t ≤ dist p B-dist p A ∧ n*(dist p B-dist p A-t) ≤ 128*H^3) :
    ∃ X' Y' : ℝ² → ℝ, (∀ p q, dist p q^2 = (X' p-X' q)^2+(Y' p-Y' q)^2) ∧
      ∃ l W : ℝ, 0 < W ∧ W^2 ≤ 2064*H^3*n ∧ ∀ p ∈ S, l ≤ Y' p ∧ Y' p ≤ l+W := by
  have rr : 0 < r := by linarith
  have hh := rr.trans small
  let u := Real.sqrt (r^2-t^2)
  have uu : u^2=r^2-t^2 := Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ tt tr 2))
  have pu : 0 ≤ u := Real.sqrt_nonneg _
  obtain ⟨c,axis,sign⟩ : ∃ c : ℝ, t^2+c^2=r^2 ∧ ∀ p ∈ S, 0 ≤ Y p*c := by
    by_cases h : ∃ q ∈ S, Y q < 0
    · obtain ⟨q,hq,l⟩ := h
      exact ⟨-u, by rw [neg_sq,uu]; ring,fun p hp =>
        mul_nonneg_of_nonpos_of_nonpos ((side p hp q hq).mpr l).le (by linarith)⟩
    push Not at h
    exact ⟨u,by rw [uu]; ring,fun p hp => mul_nonneg (h _ hp) pu⟩
  let w := Real.sqrt (516*H^3*n)
  have ww : w^2=516*H^3*n := Real.sq_sqrt (by positivity)
  have pw : 0 < w := by unfold w; positivity
  refine ⟨fun p => (t*X p+c*Y p)/r^2, fun p => (t*Y p-c*X p)/r^2,?_,
    -w,2*w,by positivity,by rw [mul_pow,ww]; linarith,?_⟩
  · intro p q
    rw [div_sub_div_same,div_sub_div_same,div_pow,div_pow,← add_div,eq_div_iff (by positivity)]
    calc
      _ = (t^2+c^2)*((X p-X q)^2+(Y p-Y q)^2) := by rw [axis,← metric]; ring
      _ = _ := by ring
  intro p hp
  obtain ⟨dn,up,lo,err⟩ := rows p hp
  have e := ray_width pr dist_nonneg dn tt lo up err (circ p) (proj p) axis (sign p hp)
  have r3 : r^2 ≤ H^3 := (pow_le_pow_left₀ rr.le small.le 2).trans
    (pow_le_pow_right₀ (pr.trans small.le) (by decide))
  have b : |(t*Y p-c*X p)/r^2| ≤ w := by
    rw [← sq_le_sq₀ (abs_nonneg _) pw.le,sq_abs,ww]
    linarith only [e,mul_le_mul_of_nonneg_left r3 pn.le]
  rw [show -w+2*w=w by ring]
  exact abs_le.mp b

/-- A spectrum missing at most H-1 ranks forces a large strip subset.
The bound holds pointwise, including when H varies with the set. -/
theorem deficit_strip {P : Finset ℝ²} (s : DistancesSeparated P)
    (bad : diam (P : Set ℝ²) < (P.card : ℝ)-1)
    {H : ℕ} (pos : 1 ≤ H) (size : 1024*H^2 ≤ P.card)
    (hk : P.card ≤ {d : ℝ | ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ d = dist p q}.ncard + H) :
    ∃ U ⊆ P, P.card ≤ 64*H^2*U.card ∧
      ∃ X Y : ℝ² → ℝ, (∀ p q, dist p q^2 = (X p-X q)^2+(Y p-Y q)^2) ∧
      ∃ l W : ℝ, 0 < W ∧ W^2 ≤ 2064*(H : ℝ)^3*P.card ∧
        ∀ p ∈ U, l ≤ Y p ∧ Y p ≤ l+W := by
  classical
  have base : 1024 ≤ P.card := le_trans
    (Nat.le_mul_of_pos_right _ (pow_pos pos 2)) size
  obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp (show 1 < P.card by omega)
  let F := (finite_spectrum P).toFinset
  have spec {x y : ℝ²} (hx : x ∈ P) (hy : y ∈ P) (neq : x ≠ y) : dist x y ∈ F := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨x,hx,y,hy,neq,rfl⟩
  have neF : F.Nonempty := ⟨_,spec hp hq ne⟩
  have m := F.min'_mem neF
  rw [Set.Finite.mem_toFinset] at m
  obtain ⟨u,hu,v,hv,uv,eq⟩ := m
  let r := dist u v
  let n := (P.card : ℝ)
  let D := diam (P : Set ℝ²)
  have pr : 1 ≤ r := positive_gap s hu hv uv
  have pn : 0 < n := by unfold n; exact_mod_cast (show 0 < P.card by omega)
  have loss : D - F.card < (H : ℝ)-1 := by
    rw [Set.ncard_eq_toFinset_card _ (finite_spectrum P)] at hk
    change P.card ≤ F.card + H at hk
    have c : n ≤ F.card + (H : ℝ) := by unfold n; exact_mod_cast hk
    change D < n-1 at bad
    linarith only [bad,c]
  have bounds : ∀ x ∈ F, 1+(r-1) ≤ x ∧ x ≤ D := by
    intro x hx
    have mn := F.min'_le x hx
    rw [eq] at mn
    refine ⟨by unfold r; linarith only [mn],?_⟩
    rw [Set.Finite.mem_toFinset] at hx
    obtain ⟨a,ha,b,hb,_,rfl⟩ := hx
    exact dist_le_diam_of_mem P.finite_toSet.isBounded ha hb
  have sep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → 1 ≤ |x-y| := by
    intro x hx y hy neq
    rw [Set.Finite.mem_toFinset] at hx hy
    obtain ⟨a,ha,b,hb,_,rfl⟩ := hx
    obtain ⟨i,hi,j,hj,_,rfl⟩ := hy
    exact s a b i j ha hb hi hj neq
  obtain ⟨J,E,rank,mono,strict⟩ := ordered_ranks F bounds sep
  have small : r < H := by
    obtain ⟨_,e,f⟩ := rank _ (spec hu hv uv)
    linarith only [e,f,loss]
  obtain ⟨A,hA,B,hB,hAB,S,subS,manyS,closer⟩ := orient hu hv uv s base bad
  obtain ⟨X,Y,metric,circ,proj⟩ := chart A B (show dist A B=r from hAB)
  obtain ⟨V,subV,manyV,side⟩ := same_side S Y
  have sub : V ⊆ P := subV.trans subS
  let d := fun x => dist x A
  let b := fun x => dist x B
  have rows (x) (hx : x ∈ V) :
      d x ∈ F ∧ b x ∈ F ∧ d x < b x ∧ b x-d x ≤ r := by
    obtain ⟨pd,lt⟩ := closer x (subV hx)
    refine ⟨spec (sub hx) hA (dist_pos.mp pd),spec (sub hx) hB (dist_pos.mp (pd.trans lt)),lt,?_⟩
    have h := dist_triangle x A B
    rw [hAB] at h
    unfold b d r
    linarith only [h]
  have pair (x) (hx : x ∈ V) (y) (hy : y ∈ V) (a : d x = d y) (c : b x = b y) : x=y := by
    unfold d at a
    unfold b at c
    have h := proj x
    rw [a,c] at h
    have ex : X x=X y := by linarith only [h,proj y]
    have hh := circ x
    rw [ex,a] at hh
    have ey := abs_inj (show (Y x)^2=(Y y)^2 by linarith only [hh,circ y]) (side x hx y hy)
    have zero := metric x y
    rw [ex,ey,sub_self,sub_self] at zero
    by_contra neq
    have rr : 0 < r := by linarith only [pr]
    have dd := dist_pos.mpr neq
    exact (show 0 < r^2*dist x y^2 by positivity).ne' (by simpa using zero)
  have count : n ≤ 32*V.card := by
    unfold n
    exact_mod_cast (show P.card ≤ 32*V.card by omega)
  have large : 1024*(H : ℝ)^2 ≤ n := by unfold n; exact_mod_cast size
  obtain ⟨U,inc,num,t,tt,tr,good⟩ := rank_group V d b pos small large count (J:=J) (E:=E)
    (F:=F) (fun x hx => by
      obtain ⟨a,e,f⟩ := rank x hx
      exact ⟨a,by linarith only [pr,e],by linarith only [loss,f]⟩) mono strict rows pair
  refine ⟨U,inc.trans sub,by unfold n at num; exact_mod_cast num,?_⟩
  apply band_from_ray pr small pn tt tr X Y metric circ proj
    (fun x hx y hy => side x (inc hx) y (inc hy))
  intro x hx
  have le := (bounds _ (rows x (inc hx)).1).2
  change D < n-1 at bad
  exact ⟨le.trans (by linarith only [bad]),(rows _ (inc hx)).2.2.2,good _ hx⟩

/-- A bounded displacement occurs at a positive proportion of starts for
every fixed deficit. This finite version also covers growing parameters. -/
theorem deficit_vector {P : Finset ℝ²} (s : DistancesSeparated P)
    (bad : diam (P : Set ℝ²) < (P.card : ℝ)-1)
    {H : ℕ} (pos : 1 ≤ H)
    (hk : P.card ≤ {d : ℝ | ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ d = dist p q}.ncard + H)
    {K : ℝ} (low : 200*(2560000000000*(H : ℝ)^7)^5 ≤ K)
    (num : 1280000000000000*H^7 ≤ P.card)
    (wide : (800*(10*K^2)^3*K^2)^2 ≤ P.card)
    (size : (1024*(10*K^2)^2)^3 ≤ P.card) (tiny : 16*K^4 ≤ P.card) :
    ∃ v : ℝ², v ≠ 0 ∧ dist v 0 ≤ 300000*K^14 ∧
      (P.card : ℝ) ≤ 2*K^3*(P.filter (fun z => z+v ∈ P)).card := by
  classical
  have big : 1024*H^2 ≤ P.card := (Nat.mul_le_mul
    (by decide : 1024 ≤ 1280000000000000) (Nat.pow_le_pow_right pos (by decide : 2 ≤ 7))).trans num
  obtain ⟨U,inc,ct,X,Y,xy,l,W,pw,wd,ys⟩ := deficit_strip s bad pos big hk
  have ph : 1 ≤ (H : ℝ) := by exact_mod_cast pos
  have h3 : 2064*(H : ℝ)^3 ≤ K := by
    have z : (H : ℝ)^3 ≤ (H : ℝ)^35 := pow_le_pow_right₀ ph (by decide)
    linarith only [z,low,one_le_pow₀ (n:=3) ph]
  have kp : 1 ≤ K := by linarith only [h3,one_le_pow₀ (n:=3) ph]
  have kk : K ≤ K^4 := by simpa using pow_le_pow_right₀ kp (by decide : 1 ≤ 4)
  have e : 2*K ≤ P.card := by linarith only [kk,kp,tiny]
  have pn : 0 < H := pos
  obtain ⟨V,count,acts⟩ := strip_translations s bad inc X Y xy pw ys
    (64*H^2) (2000000000*H^5) (by exact Nat.succ_le_of_lt (by positivity))
    (by exact Nat.succ_le_of_lt (by positivity)) ct (by
      push_cast
      have h := mul_le_mul_of_nonneg_left wd (show 0 ≤ (H : ℝ)^2 by positivity)
      linarith only [h,show 0 ≤ (H : ℝ)^5*P.card by positivity])
    (le_trans (le_of_eq (by ring)) num) (by push_cast;convert low using 1; ring) wide size e
  have thin : W^2 ≤ K^4*P.card :=
    wd.trans (mul_le_mul_of_nonneg_right (h3.trans kk) (Nat.cast_nonneg _))
  obtain ⟨v,ne,short,rich⟩ := short_vector s bad inc X Y xy ys kp thin tiny count acts
  refine ⟨v,ne,short,rich.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card ?_))
    (by have := zero_lt_one.trans_le kp; positivity))⟩
  intro z hz
  obtain ⟨x,y⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨inc x,inc y⟩

theorem fixed_deficit (H : ℕ) (pos : 1 ≤ H) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∀ P : Finset ℝ², P.card=n → DistancesSeparated P →
        diam (P : Set ℝ²) < (n : ℝ)-1 →
        n ≤ {d : ℝ | ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ d = dist p q}.ncard + H →
        ∃ v : ℝ², v ≠ 0 ∧ dist v 0 ≤ B ∧
          (n : ℝ) ≤ B*(P.filter (fun z => z+v ∈ P)).card := by
  classical
  let K := 200*(2560000000000*(H : ℝ)^7)^5
  let B := max 1 (max (300000*K^14) (2*K^3))
  refine ⟨B,le_max_left _ _,?_⟩
  have grow (x : ℝ) : ∀ᶠ n : ℕ in Filter.atTop, x ≤ n := by
    filter_upwards [Filter.eventually_ge_atTop ⌈x⌉₊] with n hn
    exact (Nat.le_ceil x).trans (Nat.cast_le.mpr hn)
  filter_upwards [Filter.eventually_ge_atTop (1280000000000000*H^7),
    grow ((800*(10*K^2)^3*K^2)^2),grow ((1024*(10*K^2)^2)^3),grow (16*K^4)]
    with n num wide size tiny
  intro P h s bad hk
  subst n
  obtain ⟨v,ne,short,rich⟩ := deficit_vector s bad pos hk (K:=K) le_rfl num wide size tiny
  have ub : max (300000*K^14) (2*K^3) ≤ B := le_max_right _ _
  exact ⟨v,ne,short.trans ((le_max_left _ _).trans ub),
    rich.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans ub) (Nat.cast_nonneg _))⟩

open scoped Pointwise

/-- A repeated bounded vector controls the difference set of the entire
configuration, even if the starts occupy only a subset of it. -/
theorem difference_bound {P S : Finset ℝ²} (s : DistancesSeparated P)
    (bad : diam (P : Set ℝ²) < (P.card : ℝ)-1)
    (sub : S ⊆ P) {v : ℝ²} (non : v ≠ 0) (hit : ∀ x ∈ S, x+v ∈ P) :
    ((P-S).card : ℝ) ≤ (4*dist v 0+2)*P.card ∧
      ((P-P).card : ℝ)*S.card ≤ ((4*dist v 0+2)*P.card)^2 := by
  classical
  obtain ⟨F,num,all,sep⟩ := distance_records s bad
  have pos := dist_pos.mpr (Ne.symm non)
  have pair (z) (hz : z ∈ P-S) : dist z 0 ∈ F ∧ dist v z ∈ F := by
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_sub.mp hz
    have h : dist v (x-y)=dist (y+v) x := by
      rw [dist_eq_norm,dist_eq_norm,show v-(x-y)=y+v-x by abel]
    rw [dist_zero_right,←dist_eq_norm,h]
    exact ⟨all _ hx _ (sub hy),all _ (hit _ hy) _ hx⟩
  have cnt : ((P-S).card : ℝ) ≤ (F.card : ℝ)*(4*dist v 0+2) := by
    refine count_bins (P-S) F (fun z => dist z 0) (fun z hz => (pair z hz).1) ?_
    intro d _
    let T := (P-S).filter (fun z => dist z 0=d)
    have c := circle_list (S:=T) (o:=0) (p:=v) (R:=d) (fun z hz => (mem_filter.mp hz).2) pos
    have incl : T.image (dist v) ⊆ F := by
      intro u hu
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
      exact (pair z (mem_filter.mp hz).1).2
    have b := interval (T.image (dist v)) id zero_lt_one
      (fun x hx y hy => sep _ (incl hx) _ (incl hy)) (d-dist v 0) (d+dist v 0)
      (by linarith only [dist_nonneg (x:=v) (y:=(0:ℝ²))]) (by
        intro u hu
        obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
        have h := abs_dist_sub_le v 0 z
        rw [dist_comm (0:ℝ²) z,(mem_filter.mp hz).2] at h
        obtain ⟨l,k⟩ := abs_le.mp h
        change d-_ ≤ dist v z ∧ dist v z ≤ _
        constructor <;> linarith only [l,k])
    change (T.card : ℝ) ≤ _
    linarith only [b,show (T.card : ℝ) ≤ 2*(T.image (dist v)).card by exact_mod_cast c]
  have small : ((P-S).card : ℝ) ≤ (4*dist v 0+2)*P.card := cnt.trans (by
    rw [mul_comm];exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr num) (by positivity))
  refine ⟨small,le_trans ?_ (pow_le_pow_left₀ (Nat.cast_nonneg _) small 2)⟩
  rw [sq]
  exact_mod_cast Finset.ruzsa_triangle_inequality_sub_sub_sub P S P

theorem fixed_structure (H : ℕ) (pos : 1 ≤ H) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∀ P : Finset ℝ², P.card=n → DistancesSeparated P →
        diam (P : Set ℝ²) < (n : ℝ)-1 →
        n ≤ {d : ℝ | ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ d = dist p q}.ncard + H →
        ((P-P).card : ℝ) ≤ B*(4*B+2)^2*n ∧
        ∃ v : ℝ², v ≠ 0 ∧ dist v 0 ≤ B ∧
          (n : ℝ) ≤ B*(P.filter (fun z => z+v ∈ P)).card := by
  classical
  obtain ⟨B,hB,force⟩ := fixed_deficit H pos
  refine ⟨B,hB,?_⟩
  filter_upwards [force] with n h
  intro P hc s bad hk
  subst n
  obtain ⟨v,ne,small,many⟩ := h P rfl s bad hk
  refine ⟨?_,v,ne,small,many⟩
  have d := (difference_bound s bad (filter_subset (fun z => z+v ∈ P) P) ne
    (fun x hx => (mem_filter.mp hx).2)).2
  have pb := zero_le_one.trans hB
  have pn : (0:ℝ) < P.card := by linarith only [bad,show 0 ≤ diam (P : Set ℝ²) from diam_nonneg]
  have e := pow_le_pow_left₀ (by positivity : 0 ≤ (4*dist v 0+2)*P.card)
    (mul_le_mul_of_nonneg_right (show 4*dist v 0+2 ≤ 4*B+2 by linarith only [small]) pn.le) 2
  apply le_of_mul_le_mul_right _ pn
  linarith only [mul_le_mul_of_nonneg_left (d.trans e) pb,
    mul_le_mul_of_nonneg_left many (Nat.cast_nonneg (P-P).card)]

/-- A second pin controls the number of points in any single radial
window. No hypothesis about the number of occurrences of the base is used. -/
theorem pin_window {P S : Finset ℝ²} (s : DistancesSeparated P)
    (sub : S ⊆ P) {a b : ℝ²} (ha : a ∈ P) (hb : b ∈ P) (ne : a ≠ b)
    {R : ℝ} (pr : 0 ≤ R)
    (span : ∀ x ∈ S, ∀ y ∈ S, |dist a x-dist a y| ≤ R) :
    (S.card : ℝ) ≤ (R+1)*(4*dist a b+2) := by
  classical
  have list (T : Finset ℝ²) (inc : T ⊆ P) (x) (hx : x ∈ P) (u : ℝ) (hu : 0 ≤ u)
      (h : ∀ p ∈ T, ∀ q ∈ T, |dist x p-dist x q| ≤ u) :
      ((T.image (dist x)).card : ℝ) ≤ u+1 := by
    have g := pack (T.image (dist x)) id zero_lt_one hu (by
      intro i hi j hj d
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
      exact s _ _ _ _ hx (inc hp) hx (inc hq) d) (by
        intro i hi j hj
        obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
        obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
        exact h p hp q hq)
    simpa using g
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (list S sub a ha R pr span)
    (show 0 ≤ 4*dist a b+2 by positivity))
  refine count_bins S _ (dist a) (fun x hx => mem_image_of_mem _ hx) ?_
  intro i _
  let T := S.filter (fun x => dist a x=i)
  have e (x) (hx : x ∈ T) : dist a x=i := (mem_filter.mp hx).2
  have c := circle_list (o:=a) (p:=b) (R:=i) (S:=T)
    (fun x hx => (dist_comm _ _).trans (e _ hx)) (dist_pos.mpr ne)
  have d := list T ((filter_subset _ _).trans sub) b hb (2*dist a b) (by positivity) (by
    intro x hx y hy
    have h := abs_le.mp (abs_dist_sub_le a b x)
    have k := abs_le.mp (abs_dist_sub_le a b y)
    rw [e x hx] at h
    rw [e y hy] at k
    exact abs_le.mpr (by constructor <;> linarith only [h.1,h.2,k.1,k.2]))
  change (T.card : ℝ) ≤ _
  linarith only [d,show (T.card : ℝ) ≤ 2*(T.image (dist b)).card by exact_mod_cast c]

lemma local_growth {P S : Finset ℝ²} (s : DistancesSeparated P)
    (sub : S ⊆ P) {a b : ℝ²} (ha : a ∈ P) (hb : b ∈ P) (ne : a ≠ b)
    {R : ℝ} (pr : 0 ≤ R)
    (span : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ R) :
    (S.card : ℝ) ≤ (R+1)*(4*dist a b+2) := by
  apply pin_window s sub ha hb ne pr
  intro x hx y hy
  rw [dist_comm a x,dist_comm a y]
  exact (abs_dist_sub_le x y a).trans (span x hx y hy)

open scoped Pointwise

/-- Level sets of projection onto a rich vector have bounded occupancy
throughout the set, including points that are not translation starts. -/
theorem projection_levels {P S T : Finset ℝ²} (s : DistancesSeparated P)
    (bad : diam (P : Set ℝ²) < (P.card : ℝ)-1)
    (sub : S ⊆ P) {v : ℝ²} (non : v ≠ 0) (hit : ∀ x ∈ S, x+v ∈ P)
    (inc : T ⊆ P) {l : ℝ} (lvl : ∀ x ∈ T, v 0*x 0+v 1*x 1=l) :
    (T.card : ℝ)*S.card ≤ (4*dist v 0+2)^2*(dist v 0^2+1)*P.card := by
  classical
  rcases S.eq_empty_or_nonempty with emp|⟨w,hw⟩
  · rw [emp,card_empty,Nat.cast_zero,mul_zero]; positivity
  let f := fun x : ℝ² => v 0*x 0+v 1*x 1
  let L := dist v 0
  have tr (x : ℝ²) : dist (x+v) x=L := by
    rw [dist_eq_norm,add_sub_cancel_left]
    exact (dist_zero_right v).symm
  have diam (x) (hx : x ∈ S) (y) (hy : y ∈ S) (e : f x=f y) : dist x y ≤ L^2 := by
    by_cases d : x=y
    · rw [d,dist_self]; exact sq_nonneg _
    have u : dist (x+v) y^2=dist x y^2+L^2 := by
      unfold L
      simp only [sqdist,PiLp.add_apply,PiLp.zero_apply]
      unfold f at e
      linear_combination 2*e
    have lt : dist x y < dist (x+v) y := by
      rw [←sq_lt_sq₀ dist_nonneg dist_nonneg,u]
      exact lt_add_of_pos_right _ (sq_pos_of_pos (dist_pos.mpr non))
    have gap := s _ _ _ _ (sub hx) (sub hy) (hit x hx) (sub hy) lt.ne
    rw [abs_of_neg (sub_neg.mpr lt)] at gap
    have h := pow_le_pow_left₀ (show 0 ≤ dist x y+1 by positivity)
      (show dist x y+1 ≤ dist (x+v) y by linarith only [gap]) 2
    linarith only [u,h,dist_nonneg (x:=x) (y:=y)]
  let I := S.image f
  have counts : (S.card : ℝ) ≤ I.card*((L^2+1)*(4*L+2)) := by
    refine count_bins S I f (fun x hx => mem_image_of_mem _ hx) ?_
    intro i _
    have e : w+v ≠ w := fun e => non (add_left_cancel (show w+v=w+0 by rw [e,add_zero]))
    rw [←tr w]
    apply local_growth s ((filter_subset _ _).trans sub) (hit w hw) (sub hw) e (sq_nonneg _)
    intro x hx y hy
    rw [tr]
    have a : f x=i := (mem_filter.mp hx).2
    have b : f y=i := (mem_filter.mp hy).2
    exact diam x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 (a.trans b.symm)
  have pick (i) (hi : i ∈ I) : ∃ x ∈ S, f x=i := mem_image.mp hi
  choose! p hp dp using pick
  have d : (T ×ˢ I).card ≤ (P-S).card := by
    refine card_le_card_of_injOn (fun z => z.1-p z.2) ?_ ?_
    · rintro ⟨x,i⟩ h
      obtain ⟨a,b⟩ := mem_product.mp h
      exact Finset.mem_sub.mpr ⟨x,inc a,p i,hp i b,rfl⟩
    rintro ⟨x,i⟩ h ⟨y,j⟩ k e
    obtain ⟨a,b⟩ := mem_product.mp h
    obtain ⟨c,d⟩ := mem_product.mp k
    change x-p i=y-p j at e
    have subf (x y) : f (x-y)=f x-f y := by unfold f; simp only [PiLp.sub_apply];ring
    have u := congrArg f e
    rw [subf,subf,dp i b,dp j d,show f x=l from lvl x a,show f y=l from lvl y c] at u
    have ij := sub_right_inj.mp u
    rw [ij] at e
    exact Prod.ext (sub_left_inj.mp e) ij
  rw [card_product] at d
  have e : (T.card : ℝ)*I.card ≤ (4*L+2)*P.card :=
    (show (T.card : ℝ)*I.card ≤ (P-S).card by exact_mod_cast d).trans
      (difference_bound s bad sub non hit).1
  unfold L at counts e
  linarith only [mul_le_mul_of_nonneg_left counts (Nat.cast_nonneg T.card),
    mul_le_mul_of_nonneg_right e (show 0 ≤ (dist v 0^2+1)*(4*dist v 0+2) by positivity)]

/-- Number of points lost under one translation. -/
noncomputable def lost (T : Finset ℝ²) (v : ℝ²) : ℕ := by
  classical
  exact (T.filter (fun x => x+v ∉ T)).card

lemma lost_add (T : Finset ℝ²) (v w : ℝ²) :
    lost T (v+w) ≤ lost T v + lost T w := by
  classical
  let A := T.filter (fun x => x+(v+w) ∉ T)
  have a : (A.filter (fun x => x+v ∈ T)).card ≤ lost T w := by
    apply card_le_card_of_injOn (fun x => x+v)
    · intro x hx
      obtain ⟨h,k⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨k,by rw [add_assoc]; exact (mem_filter.mp h).2⟩
    · exact fun _ _ _ _ eq => add_right_cancel eq
  have b : (A.filter (fun x => x+v ∉ T)).card ≤ lost T v := by
    apply card_le_card
    intro x hx
    obtain ⟨h,k⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_filter.mp h).1,k⟩
  have e := card_filter_add_card_filter_not (s:=A) (fun x => x+v ∈ T)
  change A.card ≤ _
  exact le_trans e.symm.le ((Nat.add_le_add a b).trans_eq (Nat.add_comm _ _))

lemma many_periods (T V : Finset ℝ²) (pos : T.Nonempty)
    (h : ∀ v ∈ V, 2*lost T v ≤ T.card) : V.card ≤ 2*T.card := by
  classical
  let r : ℝ² → ℝ² × ℝ² → Prop := fun v p => p.1+v=p.2
  let : ∀ a b, Decidable (r a b) := fun _ _ => Classical.propDecidable _
  have bound : V.card*((T.card+1)/2) ≤ (T ×ˢ T).card*1 := by
    apply card_mul_le_card_mul r
    · intro v hv
      let A := T.filter (fun x => x+v ∈ T)
      have e : A.card + lost T v = T.card :=
        card_filter_add_card_filter_not (s:=T) (fun x => x+v ∈ T)
      refine le_trans (show (T.card+1)/2 ≤ A.card by have := h v hv; omega) ?_
      apply card_le_card_of_injOn (fun x => (x,x+v))
      · intro x hx
        exact (mem_bipartiteAbove r).mpr ⟨mem_product.mpr (mem_filter.mp hx),rfl⟩
      · exact fun _ _ _ _ eq => congr_arg Prod.fst eq
    · intro p _
      refine card_le_one.mpr fun u hu v hv => ?_
      exact add_left_cancel (((mem_bipartiteBelow r).mp hu).2.trans
        ((mem_bipartiteBelow r).mp hv).2.symm)
  rw [card_product,mul_one] at bound
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr pos)
  nlinarith [Nat.mul_le_mul_left V.card (show T.card ≤ 2*((T.card+1)/2) by omega)]

/-- Accumulate shifts with linearly growing projections and at most linear loss. -/
lemma make_shifts (T S : Finset ℝ²) (f : ℝ² →+ ℝ) (s : S.Nonempty)
    (l : ℕ) (h : ∀ x ∈ S, lost T x ≤ l) (k : ℕ) :
    ∃ V : Finset ℝ², 0 ∈ V ∧
      k*((S.image f).card-1)+1 ≤ (V.image f).card ∧
      (∀ x ∈ V, lost T x ≤ k*l) ∧
      (∀ g : ℝ² →+ ℝ, (∀ x ∈ S, g x=0) → ∀ x ∈ V, g x=0) := by
  classical
  induction k with
  | zero =>
    refine ⟨{0},by simp,by simp,?_,?_⟩
    · intro x hx
      have eq : x=0 := mem_singleton.mp hx
      simp [eq,lost]
    · simp
  | succ k ih =>
    obtain ⟨V,zero,cnt,loss,pres⟩ := ih
    refine ⟨insert 0 (V+S),mem_insert_self _ _,?_,?_,?_⟩
    · have a := cauchy_davenport_add_of_linearOrder_isCancelAdd
        ((show V.Nonempty from ⟨0,zero⟩).image f) (s.image f)
      rw [← image_add f] at a
      have inc := card_le_card (image_mono (f:=⇑f) (subset_insert 0 (V+S)))
      have pos := card_pos.mpr (s.image f)
      rw [Nat.succ_mul]
      omega
    · intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · have e : lost T 0=0 := by simp [lost]
        rw [e]; exact Nat.zero_le _
      obtain ⟨u,hu,w,hw,rfl⟩ := mem_add.mp hx
      rw [Nat.succ_mul]
      exact (lost_add T u w).trans (Nat.add_le_add (loss u hu) (h w hw))
    · intro g hg x hx
      rcases mem_insert.mp hx with rfl|hx
      · exact map_zero _
      obtain ⟨u,hu,w,hw,rfl⟩ := mem_add.mp hx
      rw [map_add,pres g hg u hu,hg w hw,add_zero]

lemma axes_for_sums (U : Finset ℝ²) (nc : ¬Collinear ℝ (U : Set ℝ²))
    (cnt : 1 < U.card) :
    ∃ f g : ℝ² →+ ℝ, (∀ x y, f x=f y → g x=g y → x=y) ∧
      1 < (U.image f).card ∧ ∃ a ∈ U, 1 < (U.filter (fun x => f x=f a)).card := by
  classical
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp cnt
  let v := b-a
  let f : ℝ² →+ ℝ :=
    { toFun := fun x => v 0*x 1-v 1*x 0
      map_zero' := by simp
      map_add' := by intros; simp; ring }
  let g : ℝ² →+ ℝ :=
    { toFun := fun x => v 0*x 0+v 1*x 1
      map_zero' := by simp
      map_add' := by intros; simp; ring }
  have d : 0 < v 0^2+v 1^2 := by
    have h := pow_pos (dist_pos.mpr ab.symm) 2
    rw [sqdist] at h
    exact h
  have inj (x y : ℝ²) (h : f x=f y) (k : g x=g y) : x=y := by
    change v 0*x 1-v 1*x 0=v 0*y 1-v 1*y 0 at h
    change v 0*x 0+v 1*x 1=v 0*y 0+v 1*y 1 at k
    apply PiLp.ext
    intro i
    apply mul_left_cancel₀ d.ne'
    fin_cases i
    · change _ * x 0 = _ * y 0
      linear_combination v 0*k-v 1*h
    · change _ * x 1 = _ * y 1
      linear_combination v 0*h+v 1*k
  have h : f b=f a := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    change v 0*v 1-v 1*v 0=0
    ring
  refine ⟨f,g,inj,?_,a,ha,one_lt_card.mpr ⟨a,mem_filter.mpr ⟨ha,rfl⟩,b,
    mem_filter.mpr ⟨hb,h⟩,ab⟩⟩
  by_contra! few
  apply nc
  refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨a,v,?_⟩
  intro x hx
  let t := (g x-g a)/(v 0^2+v 1^2)
  refine ⟨t,?_⟩
  rw [vadd_eq_add]
  apply inj
  · rw [map_add,card_le_one.mp few _ (mem_image_of_mem f hx) _ (mem_image_of_mem f ha)]
    have z : f (t • v)=0 := by
      change v 0*(t*v 1)-v 1*(t*v 0)=0
      ring
    rw [z,zero_add]
  · rw [map_add]
    have z : g (t • v)=g x-g a := by
      change v 0*(t*v 0)+v 1*(t*v 1)=_
      rw [show v 0*(t*v 0)+v 1*(t*v 1)=t*(v 0^2+v 1^2) by ring]
      exact div_mul_cancel₀ _ d.ne'
    rw [z,sub_add_cancel]

lemma combine_shifts (V W : Finset ℝ²) (f : ℝ² →+ ℝ) (h : ∀ v ∈ V, f v=0) :
    V.card*(W.image f).card ≤ (V+W).card := by
  classical
  let r : ℝ → ℝ² → Prop := fun y x => f x=y
  let : ∀ a b, Decidable (r a b) := fun _ _ => Classical.propDecidable _
  rw [mul_comm,← Nat.mul_one (V+W).card]
  apply card_mul_le_card_mul r
  · intro y hy
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    apply card_le_card_of_injOn (fun x => x+w)
    · intro x hx
      exact (mem_bipartiteAbove r).mpr ⟨add_mem_add hx hw,by
        change f (x+w)=f w
        rw [map_add,h x hx,zero_add]⟩
    · exact fun _ _ _ _ eq => add_right_cancel eq
  · intro z _
    refine card_le_one.mpr fun a ha b hb => ?_
    exact ((mem_bipartiteBelow r).mp ha).2.symm.trans ((mem_bipartiteBelow r).mp hb).2

/-- A noncollinear family of approximate periods of a finite planar set
must be small. The loss counts only points whose image is missing. -/
theorem period_bound (T U : Finset ℝ²) (pos : T.Nonempty)
    (nc : ¬Collinear ℝ (U : Set ℝ²)) (cnt : 1 < U.card)
    {l k : ℕ} (room : 4*k*l ≤ T.card)
    (h : ∀ x ∈ U, ∀ y ∈ U, lost T (x-y) ≤ l) :
    k^2*U.card ≤ 8*T.card := by
  classical
  obtain ⟨f,g,inj,b,a,ha,hfa⟩ := axes_for_sums U nc cnt
  let row := fun y : ℝ => U.filter (fun x => f x=y)
  obtain ⟨y,hy,hm⟩ := (U.image f).exists_max_image (fun z => (row z).card)
    ⟨_,mem_image_of_mem f ha⟩
  have big : 1 < (row y).card := hfa.trans_le (hm _ (mem_image_of_mem f ha))
  have total : U.card ≤ (row y).card*(U.image f).card := card_le_mul_card_image U _ hm
  obtain ⟨p,hp,fp⟩ := mem_image.mp hy
  let d := fun x : ℝ² => x-p
  let L := (row y).image d
  let S := U.image d
  have sn : S.Nonempty := ⟨_,mem_image_of_mem d hp⟩
  have ln : L.Nonempty := ⟨_,mem_image_of_mem d (mem_filter.mpr ⟨hp,fp⟩)⟩
  have ls : L ⊆ S := image_mono d (filter_subset _ _)
  have sl : ∀ x ∈ S, lost T x ≤ l := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact h x hx p hp
  have null : ∀ x ∈ L, f x=0 := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    dsimp [d]
    rw [map_sub,(mem_filter.mp hx).2,fp,sub_self]
  have gl : (L.image g).card=(row y).card := by
    have hg : Set.InjOn g (L : Set ℝ²) :=
      fun x hx z hz eq => inj x z ((null x hx).trans (null z hz).symm) eq
    rw [card_image_iff.mpr hg]
    exact card_image_iff.mpr fun _ _ _ _ eq => sub_left_inj.mp eq
  have fs : (U.image f).card ≤ (S.image f).card := by
    apply card_le_card_of_injOn (fun x => x-f p)
    · intro t ht
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
      exact mem_image.mpr ⟨d x,mem_image_of_mem d hx,map_sub f x p⟩
    · exact fun _ _ _ _ eq => sub_left_inj.mp eq
  obtain ⟨V,_,cv,lv,pv⟩ := make_shifts T L g ln l (fun x hx => sl x (ls hx)) k
  obtain ⟨W,_,cw,lw,_⟩ := make_shifts T S f sn l sl k
  have small : (V+W).card ≤ 2*T.card := by
    apply many_periods _ _ pos
    intro z hz
    obtain ⟨v,hv,w,hw,rfl⟩ := mem_add.mp hz
    have cost := (lost_add T v w).trans (Nat.add_le_add (lv v hv) (lw w hw))
    linarith only [cost,room]
  rw [gl] at cv
  have m : k*(row y).card ≤ 2*V.card := by
    have a' := card_image_le (s:=V) (f:=⇑g)
    have q := Nat.mul_le_mul_left k (show (row y).card ≤ 2*((row y).card-1) by omega)
    linarith only [q,a',cv]
  have j : k*(U.image f).card ≤ 2*(W.image f).card := by
    have q := Nat.mul_le_mul_left k (show (U.image f).card ≤ 2*((S.image f).card-1) by omega)
    linarith only [q,cw]
  have z := (combine_shifts V W f (pv f null)).trans small
  linarith only [Nat.mul_le_mul_left (k^2) total,Nat.mul_le_mul m j,z]

/-- Two distances recorded from the endpoints of the same directed segment. -/
noncomputable def reading (v p x : ℝ²) : ℝ × ℝ := (dist p x, dist (p+v) x)

lemma reflected_count (S T : Finset ℝ²) (u v x : ℝ²) (miss : x+u ∉ T)
    {m G : ℕ} (lines : ∀ A ⊆ S, Collinear ℝ (A : Set ℝ²) → A.card ≤ m)
    (cols : ∀ A ⊆ T, ∀ z : ℝ, (∀ a ∈ A, v 0*a 0+v 1*a 1=z) → A.card ≤ G) :
    (S.filter (fun p => reading v p x ∈ T.image (reading v (p+u)))).card ≤ m*G := by
  classical
  let z := v 0*(x+u) 0+v 1*(x+u) 1
  let A := T.filter (fun a => v 0*a 0+v 1*a 1=z)
  let R := S.filter (fun p => reading v p x ∈ T.image (reading v (p+u)))
  have az : A.card ≤ G := cols A (filter_subset _ _) z (fun _ hy => (mem_filter.mp hy).2)
  have pair (p : ℝ²) (hp : p ∈ R) : ∃ y ∈ A, dist p x=dist p (y-u) := by
    obtain ⟨y,hy,rec⟩ := mem_image.mp (mem_filter.mp hp).2
    rw [reading,reading,Prod.mk.injEq] at rec
    refine ⟨y,mem_filter.mpr ⟨hy,?_⟩,?_⟩
    · have a := congr_arg (fun r : ℝ => r^2) rec.1
      have b := congr_arg (fun r : ℝ => r^2) rec.2
      simp only [sqdist, PiLp.add_apply] at a b
      simp only [z,PiLp.add_apply]
      linarith only [a,b]
    · rw [← rec.1,dist_eq_norm,dist_eq_norm,show p+u-y=p-(y-u) by abel]
  choose! f hf he using pair
  refine le_trans (card_le_mul_card_image_of_maps_to hf m ?_) (Nat.mul_le_mul_left m az)
  intro y hy
  refine lines _ (fun p hp => (mem_filter.mp (mem_filter.mp hp).1).1) ?_
  have ne : x ≠ y-u := by
    intro eq
    apply miss
    rw [eq,sub_add_cancel]
    exact (mem_filter.mp hy).1
  apply Collinear.subset _ (bisector_line x (y-u) ne)
  intro p hp
  obtain ⟨hp,eq⟩ := mem_filter.mp hp
  rw [← eq]
  exact he p hp

lemma record_match (T : Finset ℝ²) (v p q : ℝ²) (F : Finset (ℝ × ℝ)) {e : ℕ}
    (cap : F.card ≤ T.card+e)
    (a : T.image (reading v p) ⊆ F) (b : T.image (reading v q) ⊆ F)
    (l : T.card ≤ (T.image (reading v p)).card+e)
    (r : T.card ≤ (T.image (reading v q)).card+e) :
    T.card ≤ (T.filter (fun x => reading v p x ∈ T.image (reading v q))).card+3*e := by
  classical
  let L := T.image (reading v p)
  let R := T.image (reading v q)
  let W := T.filter (fun x => reading v p x ∈ R)
  have z : L ∩ R ⊆ W.image (reading v p) := by
    intro y hy
    obtain ⟨h,k⟩ := mem_inter.mp hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hx,k⟩)
  have count : (L ∩ R).card ≤ W.card := (card_le_card z).trans card_image_le
  have total : (L ∪ R).card ≤ F.card := card_le_card (union_subset a b)
  change T.card ≤ L.card+e at l
  change T.card ≤ R.card+e at r
  change T.card ≤ W.card+3*e
  have := card_union_add_card_inter L R
  omega

lemma lost_symm (T : Finset ℝ²) (v : ℝ²) : lost T v=lost T (-v) := by
  classical
  have h : (T.filter (fun x => x+v ∈ T)).card=(T.filter (fun x => x+(-v) ∈ T)).card := by
    apply card_bij (fun x _ => x+v)
    · intro x hx
      obtain ⟨hx,hz⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hz,by simpa using hx⟩
    · exact fun _ _ _ _ eq => add_right_cancel eq
    · intro y hy
      obtain ⟨hy,hz⟩ := mem_filter.mp hy
      exact ⟨y+(-v),mem_filter.mpr ⟨hz,by simpa using hy⟩,by simp⟩
  unfold lost
  have a := card_filter_add_card_filter_not (s:=T) (fun x => x+v ∈ T)
  have b := card_filter_add_card_filter_not (s:=T) (fun x => x+(-v) ∈ T)
  omega

lemma force_period (S T : Finset ℝ²) (u v : ℝ²) {e m G : ℕ}
    (lines : ∀ A ⊆ S, Collinear ℝ (A : Set ℝ²) → A.card ≤ m)
    (cols : ∀ A ⊆ T, ∀ z : ℝ, (∀ a ∈ A, v 0*a 0+v 1*a 1=z) → A.card ≤ G)
    (large : 2*(m*G) < S.card)
    (agree : ∀ p ∈ S, T.card ≤
      (T.filter (fun x => reading v p x ∈ T.image (reading v (p+u)))).card+3*e) :
    lost T u ≤ 6*e := by
  classical
  let L := T.filter (fun x => x+u ∉ T)
  let r : ℝ² → ℝ² → Prop := fun x p => reading v p x ∉ T.image (reading v (p+u))
  let : ∀ x p, Decidable (r x p) := fun _ _ => Classical.propDecidable _
  have bd : L.card*(S.card-m*G) ≤ S.card*(3*e) := by
    apply card_mul_le_card_mul r
    · intro x hx
      have c := reflected_count S T u v x (mem_filter.mp hx).2 lines cols
      have sum := card_filter_add_card_filter_not (s:=S)
        (fun p => reading v p x ∈ T.image (reading v (p+u)))
      have eq : bipartiteAbove r S x = S.filter
          (fun p => reading v p x ∉ T.image (reading v (p+u))) := by
        ext p
        rw [mem_bipartiteAbove,mem_filter]
      rw [eq]
      omega
    · intro p hp
      have eq : bipartiteBelow r L p ⊆ T.filter
          (fun x => reading v p x ∉ T.image (reading v (p+u))) := by
        intro x hx
        obtain ⟨h,k⟩ := (mem_bipartiteBelow r).mp hx
        exact mem_filter.mpr ⟨(mem_filter.mp h).1,k⟩
      refine (card_le_card eq).trans ?_
      have sum := card_filter_add_card_filter_not (s:=T)
        (fun x => reading v p x ∈ T.image (reading v (p+u)))
      have := agree p hp
      omega
  change L.card ≤ 6*e
  apply Nat.le_of_mul_le_mul_right _ (show 0 < S.card by omega)
  linarith only [bd,Nat.mul_le_mul_left L.card (show S.card ≤ 2*(S.card-m*G) by omega)]

lemma trim_shifts (T U : Finset ℝ²) {l b : ℕ}
    (small : 8*b*(U-U).card < U.card^2)
    (few : ∀ u : ℝ², l < lost T u → (U.filter (fun p => p+u ∈ U)).card ≤ b) :
    ∃ W ⊆ U, U.card < 2*W.card ∧ ∀ x ∈ W, ∀ y ∈ W, lost T (x-y) ≤ 2*l := by
  classical
  let B := (U ×ˢ U).filter (fun p => l < lost T (p.2-p.1))
  let d := fun p : ℝ² × ℝ² => p.2-p.1
  have bound : B.card ≤ b*(U-U).card := by
    apply card_le_mul_card_image_of_maps_to (f:=d)
    · intro p hp
      obtain ⟨x,y⟩ := mem_product.mp (mem_filter.mp hp).1
      exact sub_mem_sub y x
    · intro u _
      by_cases h : l < lost T u
      · refine le_trans ?_ (few u h)
        apply card_le_card_of_injOn Prod.fst
        · intro p hp
          obtain ⟨hp,e⟩ := mem_filter.mp hp
          obtain ⟨x,y⟩ := mem_product.mp (mem_filter.mp hp).1
          exact mem_filter.mpr ⟨x,by rw [← e];simpa [d] using y⟩
        · intro p hp q hq eq
          have e := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
          dsimp [d] at e
          rw [eq] at e
          exact Prod.ext eq (sub_left_inj.mp e)
      · have a : B.filter (fun p => d p=u)=∅ := by
          refine eq_empty_iff_forall_notMem.mpr fun p hp => h ?_
          obtain ⟨hp,e⟩ := mem_filter.mp hp
          rw [← e]
          exact (mem_filter.mp hp).2
        rw [a,card_empty]
        exact Nat.zero_le _
  let N := fun x => U.filter (fun y => l < lost T (y-x))
  let F := U.filter (fun x => U.card < 4*(N x).card)
  let W := U.filter (fun x => ¬U.card < 4*(N x).card)
  have sum : F.card*(U.card/4+1) ≤ B.card*1 := by
    let r := fun x : ℝ² => fun p : ℝ² × ℝ² => x=p.1
    apply card_mul_le_card_mul r
    · intro x hx
      obtain ⟨hx,h⟩ := mem_filter.mp hx
      refine le_trans (show U.card/4+1 ≤ (N x).card by omega) ?_
      apply card_le_card_of_injOn (fun y => (x,y))
      · intro y hy
        obtain ⟨hy,k⟩ := mem_filter.mp hy
        exact (mem_bipartiteAbove r).mpr
          ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,k⟩,rfl⟩
      · exact fun _ _ _ _ eq => congr_arg Prod.snd eq
    · intro p _
      refine card_le_one.mpr fun x hx y hy => ?_
      exact ((mem_bipartiteBelow r).mp hx).2.trans ((mem_bipartiteBelow r).mp hy).2.symm
  have rem : 2*F.card < U.card := by
    by_contra! h
    have z := Nat.mul_le_mul h (show U.card ≤ 4*(U.card/4+1) by omega)
    linarith only [small,sum,bound,z]
  have e : F.card+W.card=U.card := card_filter_add_card_filter_not (s:=U) _
  refine ⟨W,filter_subset _ _,by omega,?_⟩
  intro x hx y hy
  have a := (mem_filter.mp hx).2
  have c := (mem_filter.mp hy).2
  have lack : ¬U ⊆ N x ∪ N y := by
    intro sub
    have z := (card_le_card sub).trans (card_union_le _ _)
    omega
  obtain ⟨p,hp,out⟩ := not_subset.mp lack
  have k (t : ℝ²) (ht : p ∉ N t) : lost T (p-t) ≤ l :=
    le_of_not_gt fun h => ht (mem_filter.mpr ⟨hp,h⟩)
  have d₁ := k x (fun h => out (mem_union_left _ h))
  have d₂ := k y (fun h => out (mem_union_right _ h))
  rw [lost_symm,neg_sub] at d₁
  rw [show x-y=(x-p)+(p-y) by abel,two_mul]
  exact (lost_add _ _ _).trans (Nat.add_le_add d₁ d₂)

/-- Too many starts of the same directed segment cannot all give nearly
complete lists in a common small set of two-distance records. -/
theorem paired_lists (U T : Finset ℝ²) (v : ℝ²) (F : Finset (ℝ × ℝ)) {m G e k : ℕ}
    (pos : T.Nonempty) (num : 2*(m+1) ≤ U.card)
    (lines : ∀ A ⊆ U, Collinear ℝ (A : Set ℝ²) → A.card ≤ m)
    (cols : ∀ A ⊆ T, ∀ z : ℝ, (∀ a ∈ A, v 0*a 0+v 1*a 1=z) → A.card ≤ G)
    (small : 16*(m*G)*(U-U).card < U.card^2)
    (cap : F.card ≤ T.card+e)
    (lists : ∀ p ∈ U, T.image (reading v p) ⊆ F ∧ T.card ≤ (T.image (reading v p)).card+e)
    (room : 48*k*e ≤ T.card) : k^2*U.card ≤ 16*T.card := by
  classical
  have few (u : ℝ²) (miss : 6*e < lost T u) :
      (U.filter (fun p => p+u ∈ U)).card ≤ 2*(m*G) := by
    by_contra! rich
    apply miss.not_ge
    refine force_period _ T u v (fun A ha => lines A (ha.trans (filter_subset _ _))) cols rich ?_
    intro p hp
    obtain ⟨a,b⟩ := mem_filter.mp hp
    exact record_match T v p (p+u) F cap (lists p a).1 (lists _ b).1
      (lists p a).2 (lists _ b).2
  obtain ⟨W,sub,large,loss⟩ := trim_shifts T U (by linarith only [small]) few
  have nc : ¬Collinear ℝ (W : Set ℝ²) := by
    intro yes
    have := lines W sub yes
    omega
  have bound := period_bound T W pos nc (by omega) (k:=k) (by linarith only [room]) loss
  linarith only [Nat.mul_le_mul_left (k^2) large.le,bound]

/-- Expansion of two-distance records. No bound on the multiplicity of
the original pinned lists is assumed. -/
theorem record_expansion (U T : Finset ℝ²) (v : ℝ²) (F : Finset (ℝ × ℝ))
    {m G e k : ℕ} (pos : T.Nonempty) (num : 4*(m+1) ≤ U.card)
    (lines : ∀ A ⊆ U, Collinear ℝ (A : Set ℝ²) → A.card ≤ m)
    (cols : ∀ A ⊆ T, ∀ z : ℝ, (∀ a ∈ A, v 0*a 0+v 1*a 1=z) → A.card ≤ G)
    (small : 64*(m*G)*(U-U).card < U.card^2)
    (ties : 2*T.card*(m*G) ≤ U.card*(e+1))
    (cap : F.card ≤ T.card+e)
    (cover : ∀ p ∈ U, ∀ x ∈ T, reading v p x ∈ F)
    (room : 48*k*e ≤ T.card) : k^2*U.card ≤ 32*T.card := by
  classical
  let r := fun p x : ℝ² => reading v p x ∈ (T.erase x).image (reading v p)
  let : ∀ p x, Decidable (r p x) := fun _ _ => Classical.propDecidable _
  let B := U.filter (fun p => e < (bipartiteAbove r T p).card)
  let V := U.filter (fun p => ¬e < (bipartiteAbove r T p).card)
  have bad : B.card*(e+1) ≤ T.card*(m*G) := by
    apply card_mul_le_card_mul r
    · intro p hp
      exact (mem_filter.mp hp).2
    · intro x _
      have count := reflected_count U (T.erase x) 0 v x (by simp) lines
        (fun A ha => cols A (ha.trans (erase_subset x T)))
      refine le_trans (card_le_card ?_) count
      intro p hp
      obtain ⟨a,b⟩ := (mem_bipartiteBelow r).mp hp
      exact mem_filter.mpr ⟨(mem_filter.mp a).1,by rw [add_zero]; exact b⟩
  have b : 2*B.card ≤ U.card := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos e)
    linarith only [bad,ties]
  have c : B.card+V.card=U.card := card_filter_add_card_filter_not (s:=U) _
  have big : U.card ≤ 2*V.card := by omega
  have sub : V ⊆ U := filter_subset _ _
  have small' : 16*(m*G)*(V-V).card < V.card^2 := by
    have d : V-V ⊆ U-U := by
      intro x hx
      obtain ⟨p,hp,q,hq,rfl⟩ := Finset.mem_sub.mp hx
      exact sub_mem_sub (sub hp) (sub hq)
    linarith only [small,Nat.mul_le_mul_left (64*(m*G)) (card_le_card d),Nat.pow_le_pow_left big 2]
  have bound : k^2*V.card ≤ 16*T.card := by
    refine paired_lists V T v F pos (by omega) (fun A ha => lines A (ha.trans sub))
      cols small' cap ?_ room
    intro p hp
    refine ⟨image_subset_iff.mpr (cover p (sub hp)),?_⟩
    let A := T.filter (fun x => ¬r p x)
    have inj : Set.InjOn (reading v p) (A : Set ℝ²) := by
      intro x hx y hy eq
      by_contra ne
      exact (mem_filter.mp hx).2 (mem_image.mpr ⟨y,
        mem_erase.mpr ⟨Ne.symm ne,(mem_filter.mp hy).1⟩,eq.symm⟩)
    have h : A.card ≤ (T.image (reading v p)).card :=
      (card_image_iff.mpr inj).symm.le.trans (card_le_card (image_mono _ (filter_subset _ _)))
    have j : (bipartiteAbove r T p).card+A.card=T.card :=
      card_filter_add_card_filter_not (s:=T) (r p)
    have := (mem_filter.mp hp).2
    omega
  linarith only [Nat.mul_le_mul_left (k^2) big,bound]

/-- A family of starts giving nearly the same distance change to every
far target forces extra room in their cross-distance interval. -/
theorem cross_expansion {P U T : Finset ℝ²} (s : DistancesSeparated P)
    (sub : U ⊆ P) (inc : T ⊆ P) {v : ℝ²} (hit : ∀ x ∈ U, x+v ∈ P)
    {m G e k : ℕ} (pos : T.Nonempty) (num : 4*(m+1) ≤ U.card)
    (lines : ∀ A ⊆ U, Collinear ℝ (A : Set ℝ²) → A.card ≤ m)
    (cols : ∀ A ⊆ T, ∀ z : ℝ, (∀ a ∈ A, v 0*a 0+v 1*a 1=z) → A.card ≤ G)
    (small : 64*(m*G)*(U-U).card < U.card^2)
    (ties : 2*T.card*(m*G) ≤ U.card*(e+1))
    (angle : ∀ p ∈ U, ∀ x ∈ T, ∀ q ∈ U, ∀ y ∈ T,
      |(dist (p+v) x-dist p x)-(dist (q+v) y-dist q y)| < 1)
    {L R : ℝ} (lo : L ≤ R) (span : ∀ p ∈ U, ∀ x ∈ T, L ≤ dist p x ∧ dist p x ≤ R)
    (cap : R-L+1 ≤ (T.card : ℝ)+e) (room : 48*k*e ≤ T.card) :
    k^2*U.card ≤ 32*T.card := by
  classical
  let F := (U ×ˢ T).image (fun p => reading v p.1 p.2)
  have code (z) (hz : z ∈ F) : ∃ p ∈ U, ∃ x ∈ T, reading v p x=z := by
    obtain ⟨⟨p,x⟩,a,rfl⟩ := mem_image.mp hz
    exact ⟨p,(mem_product.mp a).1,x,(mem_product.mp a).2,rfl⟩
  refine record_expansion U T v F pos num lines cols small ties ?_
    (fun p hp x hx => mem_image.mpr ⟨(p,x),mem_product.mpr ⟨hp,hx⟩,rfl⟩) room
  have c : 1*(F.card : ℝ) ≤ R-L+1 := by
    refine interval F Prod.fst zero_lt_one ?_ L R (by linarith) ?_
    · intro a ha b hb ne
      obtain ⟨p,hp,x,hx,rfl⟩ := code a ha
      obtain ⟨q,hq,y,hy,rfl⟩ := code b hb
      apply s p x q y (sub hp) (inc hx) (sub hq) (inc hy)
      intro eq
      apply ne
      refine Prod.ext eq ?_
      by_contra diff
      have h := angle p hp x hx q hq y hy
      rw [eq,sub_sub_sub_cancel_right] at h
      exact h.not_ge (s _ _ _ _ (hit p hp) (inc hx) (hit q hq) (inc hy) diff)
    intro a ha
    obtain ⟨p,hp,x,hx,rfl⟩ := code a ha
    exact span p hp x hx
  rw [one_mul] at c
  exact_mod_cast c.trans cap

lemma side_scalar {a y c d D E B W b : ℝ}
    (nd : 0 ≤ D) (ne : 0 ≤ E) (pb : 0 < b)
    (db : D^2=a^2+y^2) (eb : E^2=(a-c)^2+(y-d)^2)
    (cb : |c| ≤ B) (vb : |d| ≤ B) (dif : |E-D| ≤ B)
    (far : b ≤ a) (thin : |y| ≤ W)
    (wide : 1000*B*W ≤ b) (big : 1000*B^2 ≤ b) :
    a ≤ D ∧ D ≤ a+W ∧ |E-D+c| < 1/4 := by
  have na := (pb.trans_le far).le
  have nw := (abs_nonneg _).trans thin
  have nb := (abs_nonneg _).trans cb
  have low : a ≤ D := by
    rw [←sq_le_sq₀ na nd]
    linarith only [db,sq_nonneg y]
  have high : D ≤ a+W := by
    have t := pow_le_pow_left₀ (abs_nonneg _) thin 2
    rw [sq_abs] at t
    rw [←sq_le_sq₀ nd (add_nonneg na nw)]
    linarith only [db,t,mul_nonneg na nw]
  refine ⟨low,high,?_⟩
  have t : |D-a| ≤ W := by rw [abs_of_nonneg (sub_nonneg.mpr low)]; linarith only [high]
  have prod {r s u v : ℝ} (h : |r| ≤ u) (k : |s| ≤ v) : |r*s| ≤ u*v := by
    rw [abs_mul]
    exact mul_le_mul h k (abs_nonneg _) ((abs_nonneg _).trans h)
  have key : (E-D+c)*(E+D)=c*c+d*d-2*(d*y)+c*(E-D)+2*(c*(D-a)) := by
    linear_combination eb-db
  have pe : 0 < E+D := by linarith only [low,far,ne,pb]
  apply lt_of_mul_lt_mul_right _ pe.le
  rw [← abs_of_pos pe, ← abs_mul, key, abs_of_pos pe]
  apply abs_lt.mpr
  constructor <;> linarith only [abs_le.mp (prod cb cb), abs_le.mp (prod vb vb),
    abs_le.mp (prod vb thin), abs_le.mp (prod cb dif), abs_le.mp (prod cb t),
    low,far,pb,ne,wide,big]

theorem sides {P U A C : Finset ℝ²} (sub : U ⊆ P) (left : A ⊆ P) (right : C ⊆ P)
    (nu : U.Nonempty) (X Y : ℝ² → ℝ) (xy : ∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2)
    {v : ℝ²} {B W b n l : ℝ} (pb : 1 ≤ B) (len : dist v 0 ≤ B)
    (big : 1000*B^2 ≤ b) (pw : 0 ≤ W) (thin : 1000*B*W ≤ b)
    (width : ∀ x ∈ P, ∀ y ∈ P, |Y x-Y y| ≤ W)
    (top : ∀ x ∈ P, ∀ y ∈ P, dist x y ≤ n)
    (mid : ∀ p ∈ U, l ≤ X p ∧ X p ≤ l+b)
    (lhs : ∀ x ∈ A, X x ≤ l-b) (rhs : ∀ x ∈ C, l+2*b ≤ X x) :
    ∃ L R J K : ℝ, L ≤ R ∧ J ≤ K ∧ R-L+(K-J) ≤ n+4*b ∧
      (∀ p ∈ U, ∀ x ∈ A, L ≤ dist p x ∧ dist p x ≤ R) ∧
      (∀ p ∈ U, ∀ x ∈ C, J ≤ dist p x ∧ dist p x ≤ K) ∧
      (∀ p ∈ U, ∀ x ∈ A, ∀ q ∈ U, ∀ y ∈ A,
        |(dist (p+v) x-dist p x)-(dist (q+v) y-dist q y)| < 1) ∧
      (∀ p ∈ U, ∀ x ∈ C, ∀ q ∈ U, ∀ y ∈ C,
        |(dist (p+v) x-dist p x)-(dist (q+v) y-dist q y)| < 1)
    := by
  classical
  have np : P.Nonempty := nu.mono sub
  obtain ⟨u,hu⟩ := nu
  obtain ⟨r,hr,mini⟩ := P.exists_min_image X np
  obtain ⟨s,hs,maxi⟩ := P.exists_max_image X np
  have pB := zero_lt_one.trans_le pb
  have byz : 0 < b := lt_of_lt_of_le (by positivity) big
  have wb : W ≤ b := by linarith only [thin,pw,mul_le_mul_of_nonneg_right pb pw]
  have axis (x y : ℝ²) : |X x-X y| ≤ dist x y := by
    rw [←sq_le_sq₀ (abs_nonneg _) dist_nonneg,sq_abs,xy]
    linarith only [sq_nonneg (Y x-Y y)]
  have total := (le_abs_self _).trans ((axis s r).trans (top s hs r hr))
  have cx := (axis v 0).trans len
  have dy : |Y v-Y 0| ≤ B := by
    refine le_trans ?_ len
    rw [←sq_le_sq₀ (abs_nonneg _) dist_nonneg,sq_abs,xy]
    linarith only [sq_nonneg (X v-X 0)]
  have dif (p x : ℝ²) : |dist (p+v) x-dist p x| ≤ B := by
    refine (abs_dist_sub_le _ _ _).trans ?_
    rw [dist_eq_norm,add_sub_cancel_left]
    exact (dist_zero_right v).symm.le.trans len
  have lt (p) (hp : p ∈ U) (x) (hx : x ∈ A) :
      X p-X x ≤ dist p x ∧ dist p x ≤ X p-X x+W ∧
      |dist (p+v) x-dist p x+(-(X v-X 0))| < 1/4 := by
    refine side_scalar dist_nonneg dist_nonneg byz (xy p x) ?_
      (by rw [abs_neg]; exact cx) (show |-(Y v-Y 0)| ≤ B by rw [abs_neg]; exact dy)
      (dif p x) (by linarith only [mid p hp,lhs x hx])
      (width p (sub hp) x (left hx)) thin big
    rw [xy,(shifted_axes X Y xy p v).1,(shifted_axes X Y xy p v).2]
    ring
  have rt (p) (hp : p ∈ U) (x) (hx : x ∈ C) :
      X x-X p ≤ dist p x ∧ dist p x ≤ X x-X p+W ∧
      |dist (p+v) x-dist p x+(X v-X 0)| < 1/4 := by
    refine side_scalar dist_nonneg dist_nonneg byz ?_ ?_ cx dy (dif p x)
      (by linarith only [mid p hp,rhs x hx]) (width x (right hx) p (sub hp)) thin big
    · rw [xy]; ring
    rw [xy,(shifted_axes X Y xy p v).1,(shifted_axes X Y xy p v).2]
    ring
  refine ⟨0,l+b-X r+W,0,X s-l+W,?_,?_,?_,?_,?_,?_,?_⟩
  · linarith only [pw,mid u hu,mini u (sub hu)]
  · linarith only [pw,mid u hu,maxi u (sub hu)]
  · linarith only [total,wb,byz]
  · intro p hp x hx
    exact ⟨dist_nonneg,by
      linarith only [(lt p hp x hx).2.1,mid p hp,mini x (left hx)]⟩
  · intro p hp x hx
    exact ⟨dist_nonneg,by
      linarith only [(rt p hp x hx).2.1,mid p hp,maxi x (right hx)]⟩
  · intro p hp x hx q hq y hy
    apply abs_lt.mpr
    constructor <;> linarith only [abs_lt.mp (lt p hp x hx).2.2,abs_lt.mp (lt q hq y hy).2.2]
  · intro p hp x hx q hq y hy
    apply abs_lt.mpr
    constructor <;> linarith only [abs_lt.mp (rt p hp x hx).2.2,abs_lt.mp (rt q hq y hy).2.2]

lemma interval_budget {n a d H k b e : ℕ} {L R : ℝ}
    (h : 1 ≤ H) (hb : 1 ≤ b) (top : 0 ≤ L) (top' : 0 ≤ R)
    (cap : L+R ≤ (n:ℝ)+4*b)
    (loss : n ≤ a+d+50*H*b) (pe : 48*k*e ≤ b)
    (ne : e ≤ 200*H*b) (big : 100000*k*H*b ≤ n) (pk : 1 ≤ k)
    (la : ∀ t : ℕ, e ≤ t → 48*k*t ≤ a → (a:ℝ)+t < L+1)
    (ld : ∀ t : ℕ, e ≤ t → 48*k*t ≤ d → (d:ℝ)+t < R+1) :
    False := by
  have sm (x : ℕ) (Y : ℝ) (py : 0 ≤ Y)
      (bound : ∀ t : ℕ, e ≤ t → 48*k*t ≤ x → (x:ℝ)+t < Y+1) : (x:ℝ) ≤ Y+b := by
    have b1 : (1:ℝ) ≤ b := by exact_mod_cast hb
    rcases le_or_gt b x with bx|bx
    · linarith only [b1,bound e le_rfl (pe.trans bx),Nat.cast_nonneg (α:=ℝ) e]
    have lt : (x:ℝ) < b := by exact_mod_cast bx
    linarith
  have left := sm a L top la
  have right := sm d R top' ld
  have g : n ≤ a+d+50*H*b := loss
  have q : 50*H*b ≤ 50*k*H*b := by
    simpa only [mul_one] using Nat.mul_le_mul_right b
      (Nat.mul_le_mul_right H (Nat.mul_le_mul_left 50 pk))
  have hb' : 1 ≤ (b:ℝ) := by exact_mod_cast hb
  have h' : 1 ≤ (H:ℝ) := by exact_mod_cast h
  have hbH := mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg (α:=ℝ) b)
  have g' : (n:ℝ) ≤ a+(d:ℝ)+50*H*b := by exact_mod_cast g
  rcases le_total d a with le|le
  · have r := la (200*H*b) ne (by linarith only [big,le,g,q,Nat.zero_le (k*H*b)])
    push_cast at r
    linarith only [r,g',right,hbH,hb',cap]
  · have r := ld (200*H*b) ne (by linarith only [big,le,g,q,Nat.zero_le (k*H*b)])
    push_cast at r
    linarith only [r,g',left,hbH,hb',cap]

lemma far_sides {P U A C : Finset ℝ²} (s : DistancesSeparated P)
    (sub : U ⊆ P) (left : A ⊆ P) (right : C ⊆ P) {v : ℝ²} (hit : ∀ x ∈ U, x+v ∈ P)
    {m G e k H b : ℕ} (ph : 1 ≤ H) (hb : 1 ≤ b) (pk : 1 ≤ k)
    (num : 4*(m+1) ≤ U.card)
    (lines : ∀ T ⊆ P, Collinear ℝ (T : Set ℝ²) → T.card ≤ m)
    (cols : ∀ T ⊆ P, ∀ z : ℝ, (∀ a ∈ T, v 0*a 0+v 1*a 1=z) → T.card ≤ G)
    (small : 64*(m*G)*(U-U).card < U.card^2)
    (ties : 2*P.card*(m*G) ≤ U.card*(e+1))
    (many : 32*P.card < k^2*U.card)
    (loss : P.card ≤ A.card+C.card+50*H*b) (pe : 48*k*e ≤ b)
    (ne : e ≤ 200*H*b) (big : 100000*k*H*b ≤ P.card)
    {L R J K : ℝ} (lr : L ≤ R) (jk : J ≤ K)
    (cap : R-L+(K-J) ≤ (P.card:ℝ)+4*b)
    (al : ∀ p ∈ U, ∀ x ∈ A, L ≤ dist p x ∧ dist p x ≤ R)
    (cr : ∀ p ∈ U, ∀ x ∈ C, J ≤ dist p x ∧ dist p x ≤ K)
    (la : ∀ p ∈ U, ∀ x ∈ A, ∀ q ∈ U, ∀ y ∈ A,
      |(dist (p+v) x-dist p x)-(dist (q+v) y-dist q y)| < 1)
    (ra : ∀ p ∈ U, ∀ x ∈ C, ∀ q ∈ U, ∀ y ∈ C,
      |(dist (p+v) x-dist p x)-(dist (q+v) y-dist q y)| < 1) :
    False := by
  classical
  have side (T : Finset ℝ²) (inc : T ⊆ P) (l r : ℝ) (lo : l ≤ r)
      (span : ∀ p ∈ U, ∀ x ∈ T, l ≤ dist p x ∧ dist p x ≤ r)
      (angle : ∀ p ∈ U, ∀ x ∈ T, ∀ q ∈ U, ∀ y ∈ T,
        |(dist (p+v) x-dist p x)-(dist (q+v) y-dist q y)| < 1)
      (t : ℕ) (te : e ≤ t) (room : 48*k*t ≤ T.card) :
      (T.card:ℝ)+t < r-l+1 := by
    by_contra! low
    rcases T.eq_empty_or_nonempty with emp|non
    · rw [emp,card_empty] at room
      have z : t=0 := by by_contra a; exact (show 0 < 48*k*t by positivity).not_ge room
      rw [emp,card_empty,z] at low
      simp only [Nat.cast_zero] at low
      linarith only [lo,low]
    have count := card_le_card inc
    have bound := cross_expansion s sub inc hit non num
      (fun W hw => lines W (hw.trans sub)) (fun W hw => cols W (hw.trans inc)) small
      ((Nat.mul_le_mul_right (m*G) (Nat.mul_le_mul_left 2 count)).trans
        (ties.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right te 1))))
      angle lo span low room
    exact many.not_ge (bound.trans (Nat.mul_le_mul_left _ count))
  exact interval_budget ph hb (sub_nonneg.mpr lr) (sub_nonneg.mpr jk) cap loss pe ne big pk
    (side A left L R lr al la) (side C right J K jk cr ra)

lemma middle_set {P T S : Finset ℝ²} (inc : T ⊆ P) (sub : S ⊆ P)
    (X Y : ℝ² → ℝ) (xy : ∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2)
    {J H b : ℕ} (_ph : 1 ≤ H) (pj : 1 ≤ J) (pb : 1 ≤ b) (top : P.card ≤ J*b)
    (many : P.card ≤ H*S.card) (mass : 2*H*(P.card-T.card) ≤ P.card)
    (span : ∀ x ∈ P, ∀ y ∈ P, dist x y ≤ (P.card:ℝ)) (pos : 0 < P.card) :
    ∃ U ⊆ T, U ⊆ S ∧ P.card ≤ 4*H*J*U.card ∧ ∃ l : ℝ, ∀ p ∈ U, l ≤ X p ∧ X p ≤ l+b := by
  classical
  have b1 : S.card+T.card ≤ P.card+(S ∩ T).card := by
    rw [← card_union_add_card_inter]
    exact Nat.add_le_add_right (card_le_card (union_subset sub inc)) _
  have g : P.card ≤ 2*H*(S ∩ T).card := by
    have r : S.card ≤ (S ∩ T).card + (P.card-T.card) := by omega
    linarith only [Nat.mul_le_mul_left (2*H) r,mass,many]
  have live : (S ∩ T).Nonempty := card_pos.mp (by
    by_contra! h
    rw [show (S ∩ T).card=0 by omega,mul_zero] at g
    omega)
  obtain ⟨p,hp,lo⟩ := (S ∩ T).exists_min_image X live
  have b0 : 0 < (J:ℝ)*b := by positivity
  have rng (q) (hq : q ∈ S ∩ T) : X p ≤ X q ∧ X q ≤ X p+(J:ℝ)*b := by
    have sq := xy q p
    have a : |X q-X p| ≤ dist q p := by
      rw [← sq_le_sq₀ (abs_nonneg _) dist_nonneg,sq_abs,sq]
      exact le_add_of_nonneg_right (sq_nonneg _)
    have pq := span q (sub (mem_inter.mp hq).1) p (sub (mem_inter.mp hp).1)
    have lim : (P.card:ℝ) ≤ (J:ℝ)*b := by exact_mod_cast top
    exact ⟨lo q hq,by linarith only [lim,pq,(abs_le.mp a).2]⟩
  obtain ⟨U,incl,n,l,r⟩ := height_slice (S ∩ T) X b0 rng J pj
  refine ⟨U,incl.trans inter_subset_right,incl.trans inter_subset_left,?_,l,?_⟩
  · linarith only [g,Nat.mul_le_mul_left (2*H) n]
  have e : (J:ℝ)*b/J=b := mul_div_cancel_left₀ _ (by positivity)
  rw [e] at r
  exact r

lemma cut_far {P T : Finset ℝ²} (s : DistancesSeparated P) (inc : T ⊆ P)
    (X Y : ℝ² → ℝ) (xy : ∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2)
    {H b : ℕ} (ph : 1 ≤ H) (pb : 1 ≤ b) (loss : P.card-T.card ≤ b)
    (thin : ∀ x ∈ T, ∀ y ∈ T, |Y x-Y y| ≤ b)
    {p q : ℝ²} (hp : p ∈ P) (hq : q ∈ P) (ne : p ≠ q) (short : dist p q ≤ H)
    (l : ℝ) :
    ∃ A ⊆ T, ∃ C ⊆ T, P.card ≤ A.card+C.card+50*H*b ∧
      (∀ x ∈ A, X x ≤ l-b) ∧ (∀ x ∈ C, l+2*b ≤ X x) := by
  classical
  let A := T.filter (fun x => X x ≤ l-b)
  let C := T.filter (fun x => l+2*b ≤ X x)
  let M := T.filter (fun x => l-b ≤ X x ∧ X x ≤ l+2*b)
  have cov : T ⊆ (A ∪ C) ∪ M := by
    intro x hx
    by_cases h : X x ≤ l-b
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx,h⟩))
    by_cases g : l+2*b ≤ X x
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,g⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨hx,le_of_not_ge h,le_of_not_ge g⟩)
  have mid : (M.card:ℝ) ≤ (4*b+1)*(4*dist p q+2) := by
    apply local_growth s ((filter_subset _ T).trans inc) hp hq ne (by positivity)
    intro x hx y hy
    obtain ⟨a,b₁,c⟩ := mem_filter.mp hx
    obtain ⟨d,e,f⟩ := mem_filter.mp hy
    have r : |X x-X y| ≤ 3*(b:ℝ) := abs_le.mpr (by constructor <;> linarith)
    have w := thin x a y d
    rw [← sq_le_sq₀ dist_nonneg (by positivity),xy]
    have u := pow_le_pow_left₀ (abs_nonneg _) r 2
    have v := pow_le_pow_left₀ (abs_nonneg _) w 2
    rw [sq_abs] at u v
    linarith only [u,v,sq_nonneg (b:ℝ)]
  have lim : M.card ≤ 30*H*b := by
    have m : 4*(b:ℝ)+1 ≤ 5*b := by linarith only [show (1:ℝ) ≤ b by exact_mod_cast pb]
    have n : 4*dist p q+2 ≤ 6*H := by linarith only [short,show (1:ℝ) ≤ H by exact_mod_cast ph]
    have z := mid.trans (mul_le_mul m n (by positivity) (by positivity))
    exact_mod_cast (show (M.card:ℝ) ≤ 30*H*b by linarith only [z])
  refine ⟨A,filter_subset _ _,C,filter_subset _ _,?_,fun _ hx => (mem_filter.mp hx).2,
    fun _ hx => (mem_filter.mp hx).2⟩
  have r := (card_le_card cov).trans (card_union_le _ _)
  have z := card_union_le A C
  have pb' := Nat.mul_le_mul_right b ph
  have q : P.card ≤ T.card+b := by omega
  linarith only [r,z,q,pb',lim,Nat.zero_le b]

lemma period_parameters {H G J k b n u m D d : ℕ}
    (ph : 1 ≤ H) (pj : 1 ≤ J) (pk : 1 ≤ k) (pd : 1 ≤ d)
    (jump : 32*d < k^2) (many : n ≤ d*u) (pn : 8*d ≤ n)
    (diff : D ≤ G*n) (size : n ≤ J*b)
    (line : (8*d+64*G^2*d^2+200*G*d*k*J)*m < n) :
    4*(m+1) ≤ u ∧ 64*(m*G)*D < u^2 ∧ 32*n < k^2*u ∧
    ∃ e : ℕ, 2*n*(m*G) ≤ u*(e+1) ∧ 48*k*e ≤ b ∧ e ≤ 200*H*b := by
  have pos : 0 < n := by omega
  have pu : 0 < u := Nat.pos_of_mul_pos_left (pos.trans_le many)
  have l1 : 8*d*m ≤ n := by
    linarith only [line,Nat.zero_le (64*G^2*d^2*m),Nat.zero_le (200*G*d*k*J*m)]
  have l2 : 64*G^2*d^2*m < n := by
    linarith only [line,Nat.zero_le (8*d*m),Nat.zero_le (200*G*d*k*J*m)]
  have l3 : 200*G*d*k*J*m ≤ n := by
    linarith only [line,Nat.zero_le (8*d*m),Nat.zero_le (64*G^2*d^2*m)]
  refine ⟨?_,?_,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ pd
    linarith only [l1,pn,many]
  · apply Nat.lt_of_mul_lt_mul_left (a:=d^2)
    linarith only [Nat.mul_le_mul_left (64*(m*G)*d^2) diff,
      Nat.mul_lt_mul_of_pos_right l2 pos,Nat.pow_le_pow_left many 2]
  · linarith only [many,Nat.mul_lt_mul_of_pos_right jump pu]
  let e := b/(100*k)
  have lo : 100*k*e ≤ b := Nat.mul_div_le _ _
  have hi : b < 100*k*(e+1) := Nat.lt_mul_div_succ b (by positivity)
  have req : 2*G*d*m ≤ e+1 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 100*k*J by positivity)
    linarith only [l3,size,Nat.mul_lt_mul_of_pos_left hi pj]
  refine ⟨e,?_,?_,?_⟩
  · linarith only [Nat.mul_le_mul_right (2*m*G) many,Nat.mul_le_mul_right u req]
  · linarith only [lo,Nat.zero_le (k*e)]
  · linarith only [lo,Nat.mul_le_mul_right e pk,Nat.mul_le_mul_right b ph,Nat.zero_le b]

/-- A long thin strip containing nearly all points conflicts with a
positive density of starts for a bounded translation. -/
theorem strip_conflict {P S T : Finset ℝ²} (s : DistancesSeparated P)
    (bad : diam (P : Set ℝ²) < (P.card : ℝ)-1)
    (sub : S ⊆ P) (inc : T ⊆ P) {v : ℝ²} (nv : v ≠ 0) (hit : ∀ x ∈ S, x+v ∈ P)
    {H G J k b m : ℕ} (ph : 1 ≤ H) (pj : 1 ≤ J) (pk : 1 ≤ k) (pb : 1 ≤ b)
    (many : P.card ≤ H*S.card) (len : dist v 0 ≤ H)
    (diff : (P-P).card ≤ G*P.card)
    (cols : ∀ A ⊆ P, ∀ z : ℝ, (∀ a ∈ A, v 0*a 0+v 1*a 1=z) → A.card ≤ G)
    (lines : ∀ A ⊆ P, Collinear ℝ (A : Set ℝ²) → A.card ≤ m)
    (line : (8*(4*H*J)+64*G^2*(4*H*J)^2+200*G*(4*H*J)*k*J)*m < P.card)
    (jump : 32*(4*H*J) < k^2) (pn : 8*(4*H*J) ≤ P.card)
    (size : P.card ≤ J*b) (big : 100000*k*H*b ≤ P.card) (pad : 1000*H^2 ≤ b)
    (X Y : ℝ² → ℝ) (xy : ∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2)
    (mass : 1000*H*J*(P.card-T.card) ≤ P.card)
    (width : ∀ x ∈ T, ∀ y ∈ T, ((1000*H*J:ℕ):ℝ)*|Y x-Y y| ≤ (P.card:ℝ)) : False := by
  classical
  have pos : 0 < P.card := (Nat.zero_le _).trans_lt line
  have span (x) (hx : x ∈ P) (y) (hy : y ∈ P) : dist x y ≤ (P.card:ℝ) :=
    (dist_le_diam_of_mem P.finite_toSet.isBounded hx hy).trans (by linarith only [bad])
  have ms : 2*H*(P.card-T.card) ≤ P.card := by
    apply le_trans _ mass
    apply Nat.mul_le_mul_right
    linarith only [Nat.mul_le_mul_left H pj,Nat.zero_le H]
  have loss : P.card-T.card ≤ b := by
    apply Nat.le_of_mul_le_mul_left _ pj
    refine le_trans ?_ (mass.trans size)
    apply Nat.mul_le_mul_right
    linarith only [Nat.mul_le_mul_right J ph,Nat.zero_le J]
  obtain ⟨U,ut,us,manyU,l,mid⟩ := middle_set inc sub X Y xy ph pj pb size many ms span pos
  have up := us.trans sub
  have diffU : (U-U).card ≤ G*P.card := by
    apply le_trans _ diff
    apply card_le_card
    intro z hz
    obtain ⟨p,hp,q,hq,rfl⟩ := Finset.mem_sub.mp hz
    exact sub_mem_sub (up hp) (up hq)
  have pd : 0 < 4*H*J := by positivity
  obtain ⟨num,small,lim,e,ties,pe,ne⟩ := period_parameters ph pj pk pd jump manyU pn diffU size line
  have nu := card_pos.mp (show 0 < U.card by omega)
  obtain ⟨p,hp⟩ := nu
  have pq : p ≠ p+v := by simpa using nv
  have short : dist p (p+v) ≤ H := by
    rw [dist_comm,dist_eq_norm,add_sub_cancel_left,←dist_zero_right]
    exact len
  let W : ℝ := (b:ℝ)/(1000*H)
  have ph' : (1:ℝ) ≤ H := by exact_mod_cast ph
  have thin : 1000*(H:ℝ)*W ≤ b := (mul_div_cancel₀ _ (by positivity)).le
  have w (x) (hx : x ∈ T) (y) (hy : y ∈ T) : |Y x-Y y| ≤ W := by
    rw [show W = _ from rfl,le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ (show 0 < (J:ℝ) by positivity)
    have a := width x hx y hy
    push_cast at a
    linarith only [a,show (P.card:ℝ) ≤ (J:ℝ)*b by exact_mod_cast size]
  have wb : W ≤ b := by
    have ww : 0 ≤ W := by unfold W; positivity
    linarith only [thin,ww,mul_le_mul_of_nonneg_right ph' ww]
  obtain ⟨A,atT,C,ct,remain,aa,cc⟩ := cut_far s inc X Y xy ph pb loss
    (fun x hx y hy => (w x hx y hy).trans wb) (up hp) (hit p (us hp)) pq short l
  obtain ⟨L,R,I,K,lr,ik,cap,al,cr,la,ra⟩ :=
    sides ut atT ct (show U.Nonempty from ⟨p,hp⟩) X Y xy ph' len
      (show 1000*(H:ℝ)^2 ≤ b by exact_mod_cast pad) (by unfold W; positivity) thin w
      (fun x hx y hy => span x (inc hx) y (inc hy)) mid aa cc
  exact far_sides s up (atT.trans inc) (ct.trans inc) (fun x hx => hit x (us hx))
    ph pb pk num lines cols small ties lim remain pe ne big lr ik cap al cr la ra

lemma fiber_constants (H : ℕ) (ph : 1 ≤ H) :
    ∃ G : ℕ, 1 ≤ G ∧ ∀ P : Finset ℝ², DistancesSeparated P →
    diam (P : Set ℝ²) < (P.card : ℝ)-1 →
    ∀ v : ℝ², v ≠ 0 → dist v 0 < H → ∀ S ⊆ P,
    P.card ≤ H*S.card → (∀ p ∈ S, p+v ∈ P) →
    (P-P).card ≤ G*P.card ∧
    ∀ A ⊆ P, ∀ z : ℝ, (∀ a ∈ A, v 0*a 0+v 1*a 1=z) → A.card ≤ G
    := by
  classical
  let G := (4*H+2)^2*(H^2+1)*H
  have hp : 0 < H := ph
  refine ⟨G,show 0 < G by unfold G; positivity,?_⟩
  intro P sep bad v non short S sub many hit
  have pn : (0:ℝ) < P.card := by
    linarith only [bad,show 0 ≤ diam (P : Set ℝ²) from diam_nonneg]
  have much : (P.card : ℝ) ≤ (H : ℝ)*S.card := by exact_mod_cast many
  have d := dist_nonneg (x:=v) (y:=(0:ℝ²))
  have e : (4*dist v 0+2)^2*(dist v 0^2+1)*(H:ℝ) ≤ G := by
    unfold G
    push_cast
    gcongr
  have f : (4*dist v 0+2)^2*(H:ℝ) ≤ G := by
    refine le_trans ?_ e
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg H)
    exact le_mul_of_one_le_right (sq_nonneg _) (by linarith only [sq_nonneg (dist v 0)])
  constructor
  · have h := (difference_bound sep bad sub non hit).2
    have k : ((P-P).card : ℝ) ≤ (G:ℝ)*P.card := by
      apply le_of_mul_le_mul_right _ pn
      linarith only [mul_le_mul_of_nonneg_left much (Nat.cast_nonneg (P-P).card),
        mul_le_mul_of_nonneg_left h (Nat.cast_nonneg H),
        mul_le_mul_of_nonneg_right f (sq_nonneg (P.card : ℝ))]
    exact_mod_cast k
  intro A inc z level
  have h := projection_levels sep bad sub non hit inc level
  have k : (A.card : ℝ) ≤ G := by
    apply le_of_mul_le_mul_right _ pn
    linarith only [mul_le_mul_of_nonneg_left much (Nat.cast_nonneg A.card),
      mul_le_mul_of_nonneg_left h (Nat.cast_nonneg H),
      mul_le_mul_of_nonneg_right e pn.le]
  exact_mod_cast k

namespace LineOnly

lemma strip_horizontal {A : Finset ℝ²} (s : DistancesSeparated A)
    {X Y : ℝ² → ℝ} (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    {l W : ℝ} (hw : 0 ≤ W) (ys : ∀ p ∈ A, l ≤ Y p ∧ Y p ≤ l+W)
    (size : 1024 ≤ (A.card : ℝ)) (thin : 1024*W^2 ≤ A.card)
    (bad : diam (A : Set ℝ²) < (A.card : ℝ)-1)
    (p) (hp : p ∈ A) (q) (hq : q ∈ A) (ne : p ≠ q) :
    1/2 < |X p-X q| := by
  classical
  by_contra! small
  let far := fun z => 2*W^2+1/2 ≤ |X p-X z|
  let S := A.filter far
  let T := A.filter (fun z => ¬far z)
  have sub : T ⊆ A := filter_subset _ _
  have st : DistancesSeparated T := fun i j k m hi hj hk hm =>
    s i j k m (sub hi) (sub hj) (sub hk) (sub hm)
  have num := rectangle st X Y xy (l:=X p-(2*W^2+1/2)) (L:=4*W^2+1)
    (by positivity) hw (by
      intro z hz
      have u := abs_lt.mp (lt_of_not_ge (mem_filter.mp hz).2)
      constructor <;> linarith) (fun z hz => ys z (sub hz))
  have col : Collinear ℝ (S : Set ℝ²) := by
    apply (bisector_line p q ne).subset
    intro z hz
    obtain ⟨h,u⟩ := mem_filter.mp (show z ∈ S from hz)
    change dist z p = dist z q
    rw [dist_comm z p,dist_comm z q]
    exact box_witness s xy ys hp hq h small u
  have nt : 6*(T.card : ℝ) ≤ A.card := by
    rcases le_max_iff.mp num with h|h <;> linarith
  have nt' : 6*T.card ≤ A.card := by exact_mod_cast nt
  have sum : S.card+T.card = A.card := card_filter_add_card_filter_not far
  exact bad.not_ge (dense_line (S:=S) (filter_subset _ _) s col (by omega))

lemma strip_middle {A : Finset ℝ²} (s : DistancesSeparated A)
    {X Y : ℝ² → ℝ} (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    {a b : ℝ²} (ha : a ∈ A) (hb : b ∈ A) (xa : X a = 0) {D : ℝ} (xb : X b = D)
    (hd : dist a b = D) (pos : 0 < D)
    {p q : ℝ²} (hp : p ∈ A) (hq : q ∈ A) (sep : 1/2 < X q-X p)
    (ap : dist p a < X p+1/4) (aq : X q ≤ dist q a)
    (bp : D-X p ≤ dist p b) (bq : dist q b < D-X q+1/4) :
    1 ≤ X q-X p := by
  have ya : Y a = Y b := by
    have h := xy a b
    rw [xa,xb,hd] at h
    nlinarith only [h]
  have ge : 1 ≤ dist q a - dist p a := by
    have e : dist p a < dist q a := by linarith
    rw [← abs_of_pos (sub_pos.mpr e)]
    exact s q a p a hq ha hp ha (ne_of_gt e)
  have gf : 1 ≤ dist p b - dist q b := by
    have e : dist q b < dist p b := by linarith
    rw [← abs_of_pos (sub_pos.mpr e)]
    exact s p b q b hp hb hq hb (ne_of_gt e)
  have sum : dist q a^2-dist p a^2+dist p b^2-dist q b^2 = 2*D*(X q-X p) := by
    rw [xy q a,xy p a,xy p b,xy q b,xa,xb,ya]; ring
  have t (z : ℝ²) : D ≤ dist z a + dist z b := by
    rw [← hd,dist_comm z a]
    exact dist_triangle a z b
  have ea := mul_le_mul_of_nonneg_right ge (show 0 ≤ dist q a+dist p a by positivity)
  have eb := mul_le_mul_of_nonneg_right gf (show 0 ≤ dist p b+dist q b by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < 2*D by positivity)
  linarith only [sum,t p,t q,ea,eb]

theorem narrow {A : Finset ℝ²} (s : DistancesSeparated A)
    (X Y : ℝ² → ℝ) (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    {a b : ℝ²} (ha : a ∈ A) (hb : b ∈ A) (xa : X a = 0)
    (xb : X b = diam (A : Set ℝ²)) (hd : dist a b = diam (A : Set ℝ²))
    {l W : ℝ} (hw : 0 ≤ W) (ys : ∀ p ∈ A, l ≤ Y p ∧ Y p ≤ l+W)
    (size : 1024 ≤ (A.card : ℝ)) (thin : 1024*W^2 ≤ A.card) :
    (A.card : ℝ)-1 ≤ diam (A : Set ℝ²) := by
  classical
  by_contra! bad
  let D := diam (A : Set ℝ²)
  change X b = D at xb
  change dist a b = D at hd
  have dn : 0 ≤ D := diam_nonneg
  have top (p) (hp : p ∈ A) (q) (hq : q ∈ A) : dist p q ≤ D :=
    dist_le_diam_of_mem A.finite_toSet.isBounded hp hq
  have lower (p q) : |X p-X q| ≤ dist p q := by
    nlinarith only [xy p q, sq_abs (X p-X q), sq_nonneg (Y p-Y q),
      dist_nonneg (x:=p) (y:=q),abs_nonneg (X p-X q)]
  have xs (p) (hp : p ∈ A) : 0 ≤ X p ∧ X p ≤ 0+D := by
    have u := abs_le.mp ((lower p a).trans (top p hp a ha))
    have v := abs_le.mp ((lower p b).trans (top p hp b hb))
    constructor <;> linarith
  have long : 2*W^2+1 ≤ D/2 := by
    rcases le_max_iff.mp (rectangle s X Y xy dn hw xs ys) with h|h <;> linarith
  have pos : 0 < D := by linarith [sq_nonneg W]
  have projA (p) (hp : p ∈ A) (far : 2*W^2 ≤ X p) :
      X p ≤ dist p a ∧ dist p a < X p+1/4 := by
    have h : |X p-X a| = X p := by rw [xa,sub_zero,abs_of_nonneg (xs p hp).1]
    simpa only [h] using box_projection xy (ys p hp) (ys a ha) (by rwa [h])
  have projB (p) (hp : p ∈ A) (far : 2*W^2 ≤ D-X p) :
      D-X p ≤ dist p b ∧ dist p b < D-X p+1/4 := by
    have h : |X p-X b| = D-X p := by
      rw [abs_sub_comm,xb,abs_of_nonneg (by linarith [(xs p hp).2])]
    simpa only [h] using box_projection xy (ys p hp) (ys b hb) (by rwa [h])
  let left := fun p => X p ≤ D/2
  let L := A.filter left
  let R := A.filter (fun p => ¬left p)
  have lne : L.Nonempty := ⟨a,mem_filter.mpr ⟨ha,show X a ≤ D/2 by linarith⟩⟩
  have rne : R.Nonempty := ⟨b,mem_filter.mpr ⟨hb,show ¬X b ≤ D/2 by linarith⟩⟩
  obtain ⟨p,hp,pm⟩ := L.exists_max_image X lne
  obtain ⟨q,hq,qm⟩ := R.exists_min_image X rne
  have hp' := (mem_filter.mp hp).1
  have hq' := (mem_filter.mp hq).1
  have pl : X p ≤ D/2 := (mem_filter.mp hp).2
  have qr : D/2 < X q := lt_of_not_ge (mem_filter.mp hq).2
  have xgap := strip_horizontal s xy hw ys size thin bad
  have lk (u) (hu : u ∈ L) := projB u (mem_filter.mp hu).1 (by linarith [pm u hu])
  have rk (u) (hu : u ∈ R) := projA u (mem_filter.mp hu).1 (by linarith [qm u hu])
  have lc := interval L (fun z => dist z b) (r:=1) one_pos (by
    intro u hu v hv ne
    have a1 := (mem_filter.mp hu).1
    have a2 := (mem_filter.mp hv).1
    apply s u b v b a1 hb a2 hb
    intro eq
    have h := xgap u a1 v a2 ne
    apply h.not_ge
    apply abs_le.mpr
    constructor <;> linarith [lk u hu,lk v hv])
    (D-X p) D (by linarith [(xs p hp').1]) (by
      intro u hu
      exact ⟨by linarith [lk u hu,pm u hu],top u (mem_filter.mp hu).1 b hb⟩)
  have rc := interval R (fun z => dist z a) (r:=1) one_pos (by
    intro u hu v hv ne
    have a1 := (mem_filter.mp hu).1
    have a2 := (mem_filter.mp hv).1
    apply s u a v a a1 ha a2 ha
    intro eq
    have h := xgap u a1 v a2 ne
    apply h.not_ge
    apply abs_le.mpr
    constructor <;> linarith [rk u hu,rk v hv])
    (X q) D (by linarith [(xs q hq').2]) (by
      intro u hu
      exact ⟨by linarith [rk u hu,qm u hu],top u (mem_filter.mp hu).1 a ha⟩)
  have mid : 1 ≤ X q-X p := by
    by_contra! h
    have sep := xgap q hq' p hp' (by intro he; rw [he] at qr; linarith)
    rw [abs_of_pos (by linarith : 0 < X q-X p)] at sep
    exact h.not_ge (strip_middle s xy ha hb xa xb hd pos hp' hq' sep
      (projA p hp' (by linarith)).2 (rk q hq).1 (lk p hp).1 (projB q hq' (by linarith)).2)
  have sum : (L.card : ℝ) + R.card = A.card := by
    exact_mod_cast (show L.card+R.card=A.card from card_filter_add_card_filter_not left)
  change D < (A.card : ℝ)-1 at bad
  linarith only [sum,lc,rc,mid,bad]

/-- The diameter conjecture for a set in a strip in an arbitrary orthonormal frame. -/
theorem strip_bound {A : Finset ℝ²} (s : DistancesSeparated A)
    (X Y : ℝ² → ℝ) (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    {l W : ℝ} (hw : 0 ≤ W) (ys : ∀ p ∈ A, l ≤ Y p ∧ Y p ≤ l+W)
    (size : 1024 ≤ (A.card : ℝ)) (thin : W^2*4096 ≤ A.card) :
    (A.card : ℝ)-1 ≤ diam (A : Set ℝ²) := by
  classical
  let D := diam (A : Set ℝ²)
  have top (p) (hp : p ∈ A) (q) (hq : q ∈ A) : dist p q ≤ D :=
    dist_le_diam_of_mem A.finite_toSet.isBounded hp hq
  have big : 1024 ≤ A.card := by exact_mod_cast size
  obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp (show 1 < A.card by omega)
  have pos : 0 < D := (dist_pos.mpr ne).trans_le (top u hu v hv)
  have prod : (A ×ˢ A).Nonempty := ⟨(u,v),mem_product.mpr ⟨hu,hv⟩⟩
  obtain ⟨⟨a,b⟩,he,hm⟩ := (A ×ˢ A).exists_max_image (fun x => dist x.1 x.2) prod
  obtain ⟨ha,hb⟩ := mem_product.mp he
  have hd : dist a b = D := le_antisymm (top a ha b hb)
    (diam_le_of_forall_dist_le dist_nonneg (fun p hp q hq => hm (p,q) (mem_product.mpr ⟨hp,hq⟩)))
  let U := X b-X a
  let V := Y b-Y a
  have uv : D^2 = U^2+V^2 := by
    have h := xy b a
    rw [dist_comm b a,hd] at h
    exact h
  let F := fun p => ((X p-X a)*U+(Y p-Y a)*V)/D
  let G := fun p => ((Y p-Y a)*U-(X p-X a)*V)/D
  have fg (p q) : dist p q^2 = (F p-F q)^2+(G p-G q)^2 := by
    unfold F G
    rw [xy p q]
    field_simp
    rw [uv]
    ring
  have fa : F a = 0 := by simp [F]
  have fb : F b = D := by
    change (U*U+V*V)/D = D
    rw [div_eq_iff pos.ne']
    linarith only [uv]
  have hx (p) (hp : p ∈ A) (q) (hq : q ∈ A) : |X p-X q| ≤ D := by
    apply le_trans _ (top p hp q hq)
    nlinarith only [xy p q,sq_abs (X p-X q),sq_nonneg (Y p-Y q),
      abs_nonneg (X p-X q),dist_nonneg (x:=p) (y:=q)]
  have hy (p) (hp : p ∈ A) (q) (hq : q ∈ A) : |Y p-Y q| ≤ W := by
    apply abs_le.mpr
    constructor <;> linarith [(ys p hp).1,(ys p hp).2,(ys q hq).1,(ys q hq).2]
  obtain ⟨w,hw',low⟩ := A.exists_min_image G ⟨a,ha⟩
  have bounds (p) (hp : p ∈ A) : G w ≤ G p ∧ G p ≤ G w+2*W := by
    refine ⟨low p hp,?_⟩
    have c1 : |(Y p-Y w)*U| ≤ W*D := by
      rw [abs_mul]
      exact mul_le_mul (hy p hp w hw') (hx b hb a ha) (abs_nonneg _) hw
    have c2 : |(X p-X w)*V| ≤ D*W := by
      rw [abs_mul]
      exact mul_le_mul (hx p hp w hw') (hy b hb a ha) (abs_nonneg _) pos.le
    unfold G
    field_simp
    linarith only [(abs_le.mp c1).2,(abs_le.mp c2).1]
  exact narrow s F G fg ha hb fa fb hd (by positivity) bounds size (by linarith)

lemma walk_ball {α : Type*} [DecidableEq α] (A : Finset α) (X : α → ℝ)
    {G : ℝ} (pos : 0 ≤ G)
    (conn : ∀ U ⊆ A, U.Nonempty → U ≠ A → ∃ p ∈ U, ∃ q ∈ A, q ∉ U ∧ |X p-X q| ≤ G)
    {p : α} (hp : p ∈ A) (k : ℕ) (hk : k ≤ A.card) :
    k ≤ (A.filter (fun q => |X p-X q| ≤ k*G)).card := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    let U := A.filter (fun q => |X p-X q| ≤ k*G)
    let V := A.filter (fun q => |X p-X q| ≤ ((k+1 : ℕ) : ℝ)*G)
    have sub : U ⊆ V := by
      intro z hz
      obtain ⟨h,hz'⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨h,by push_cast; linarith⟩
    by_cases eq : U=A
    · exact le_trans hk (card_le_card (show A ⊆ V by rw [← eq]; exact sub))
    have ne : U.Nonempty := ⟨p,mem_filter.mpr ⟨hp,by rw [sub_self,abs_zero]; positivity⟩⟩
    obtain ⟨u,hu,v,hv,out,step⟩ := conn U (filter_subset _ _) ne eq
    have nv : v ∈ V := by
      have dub := (mem_filter.mp hu).2
      apply mem_filter.mpr
      refine ⟨hv,?_⟩
      push_cast
      linarith only [abs_sub_le (X p) (X u) (X v),dub,step]
    have strict : U ⊂ V := ⟨sub,fun rev => out (rev nv)⟩
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) (card_lt_card strict))

lemma walk_span {α : Type*} [DecidableEq α] (A : Finset α) (X : α → ℝ)
    {G : ℝ} (pos : 0 ≤ G)
    (conn : ∀ U ⊆ A, U.Nonempty → U ≠ A → ∃ p ∈ U, ∃ q ∈ A, q ∉ U ∧ |X p-X q| ≤ G)
    {p q : α} (hp : p ∈ A) (hq : q ∈ A) : |X p-X q| ≤ (A.image X).card * G := by
  classical
  let B := A.image X
  have linked : ∀ T ⊆ B, T.Nonempty → T ≠ B →
      ∃ x ∈ T, ∃ y ∈ B, y ∉ T ∧ |id x-id y| ≤ G := by
    intro T sub ne nt
    let U := A.filter (fun z => X z ∈ T)
    obtain ⟨x,hx⟩ := ne
    obtain ⟨a,ha,rfl⟩ := mem_image.mp (sub hx)
    have nu : U.Nonempty := ⟨a,mem_filter.mpr ⟨ha,hx⟩⟩
    have proper : U ≠ A := by
      intro eq
      apply nt
      apply Subset.antisymm sub
      intro y hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp (show z ∈ U by rw [eq]; exact hz)).2
    obtain ⟨u,hu,v,hv,nv,step⟩ := conn U (filter_subset _ _) nu proper
    exact ⟨X u,(mem_filter.mp hu).2,X v,mem_image_of_mem X hv,
      fun h => nv (mem_filter.mpr ⟨hv,h⟩),step⟩
  have cap := walk_ball B id pos linked (mem_image_of_mem X hp) B.card le_rfl
  have eq := eq_of_subset_of_card_le (filter_subset _ _) cap
  exact (mem_filter.mp (eq.symm ▸ (show X q ∈ B from mem_image_of_mem X hq) :
    X q ∈ B.filter (fun z => |id (X p)-id z| ≤ B.card*G))).2

/-- A horizontally short slab meeting two vertically distant rows has at most
two points per row. A witness on one of those rows sees each row at a single radius. -/
lemma sparse_slab {A : Finset ℝ²} (s : DistancesSeparated A)
    {X Y : ℝ² → ℝ} (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    {L : ℝ} (hL : 0 ≤ L) (span : ∀ p ∈ A, ∀ q ∈ A, |X p-X q| ≤ L)
    {p q : ℝ²} (hp : p ∈ A) (hq : q ∈ A) (far : 2*L^2+1 ≤ |Y p-Y q|) :
    A.card ≤ 2*(A.image Y).card := by
  classical
  have witness (y : ℝ) : ∃ w ∈ A, L^2 < |y-Y w| := by
    by_cases h : L^2 < |y-Y p|
    · exact ⟨p,hp,h⟩
    refine ⟨q,hq,?_⟩
    have t := abs_sub_le (Y p) y (Y q)
    rw [abs_sub_comm (Y p) y] at t
    linarith
  choose w hw farw using witness
  have bounds (y : ℝ) (a : ℝ²) (ha : a ∈ A) (ey : Y a = y) :
      |y-Y (w y)| ≤ dist a (w y) ∧ dist a (w y) < |y-Y (w y)|+1 := by
    have eq := xy a (w y)
    rw [ey, ← sq_abs (y-Y (w y))] at eq
    have ux : (X a-X (w y))^2 ≤ L^2 := by
      exact sq_le_sq.mpr ((span a ha (w y) (hw y)).trans_eq (abs_of_nonneg hL).symm)
    have h0 := dist_nonneg (x:=a) (y:=w y)
    have h1 := abs_nonneg (y-Y (w y))
    constructor
    · nlinarith only [eq,h0,h1,sq_nonneg (X a-X (w y))]
    · nlinarith only [eq,h0,h1,ux,farw y]
  let code := fun a => (Y a, decide (X a-X (w (Y a)) < 0))
  have into : Set.MapsTo code (A : Set ℝ²) (↑(A.image Y ×ˢ (univ : Finset Bool))) := by
    intro a ha
    exact mem_product.mpr ⟨mem_image_of_mem _ ha,mem_univ _⟩
  have inj : Set.InjOn code (A : Set ℝ²) := by
    intro a ha b hb eq
    unfold code at eq
    simp only [Prod.mk.injEq,decide_eq_decide] at eq
    obtain ⟨ey,side⟩ := eq
    rw [ey] at side
    have da := bounds (Y b) a ha ey
    have db := bounds (Y b) b hb rfl
    have de : dist a (w (Y b)) = dist b (w (Y b)) := by
      by_contra ne
      have gap := s a _ b _ ha (hw (Y b)) hb (hw (Y b)) ne
      exact (not_lt.mpr gap) (abs_lt.mpr (by constructor <;> linarith))
    have eq1 := xy a (w (Y b))
    rw [de, xy b (w (Y b)), ey] at eq1
    have ex : X a = X b :=
      sub_left_inj.mp (abs_inj (add_right_cancel eq1).symm side)
    exact dist_eq_zero.mp (by
      have e := xy a b
      rw [ex,ey,sub_self,sub_self] at e
      nlinarith only [e])
  simpa [mul_comm] using card_le_card_of_injOn code into inj

lemma interval_chain {α : Type*} [DecidableEq α] (A : Finset α) (X : α → ℝ) {G : ℝ}
    (_pos : 0 ≤ G)
    (no_gap : ∀ p ∈ A, ∀ q ∈ A, X p + G < X q →
      ∃ r ∈ A, X p < X r ∧ X r < X q) :
    ∀ U ⊆ A, U.Nonempty → U ≠ A → ∃ p ∈ U, ∃ q ∈ A, q ∉ U ∧ |X p-X q| ≤ G := by
  classical
  intro U sub un ne
  have out : (A \ U).Nonempty := by
    by_contra! e
    exact ne (Subset.antisymm sub (sdiff_eq_empty_iff_subset.mp e))
  obtain ⟨⟨p,q⟩,h,minim⟩ := (U ×ˢ (A \ U)).exists_min_image
    (fun pq => |X pq.1-X pq.2|) (un.product out)
  obtain ⟨hp,hq⟩ := mem_product.mp h
  obtain ⟨qa,qu⟩ := mem_sdiff.mp hq
  refine ⟨p,hp,q,qa,qu,?_⟩
  by_contra! big
  have imp (r) (hr : r ∈ A) (hp' : |X p-X r| < |X p-X q|) (hq' : |X r-X q| < |X p-X q|) :
      False := by
    by_cases m : r ∈ U
    · exact hq'.not_ge (minim (r,q) (mem_product.mpr ⟨m,hq⟩))
    exact hp'.not_ge (minim (p,r) (mem_product.mpr ⟨hp,mem_sdiff.mpr ⟨hr,m⟩⟩))
  rcases lt_or_ge (X p) (X q) with le|le
  · rw [abs_of_neg (by linarith : X p-X q < 0)] at big
    obtain ⟨r,hr,ha,hb⟩ := no_gap p (sub hp) q qa (by linarith)
    apply imp r hr <;> rw [abs_of_neg (by linarith : X p-X q < 0)] <;>
      apply abs_lt.mpr <;> constructor <;> linarith
  rw [abs_of_nonneg (sub_nonneg.mpr le)] at big
  obtain ⟨r,hr,ha,hb⟩ := no_gap q qa p (sub hp) (by linarith)
  apply imp r hr <;> rw [abs_of_nonneg (sub_nonneg.mpr le)] <;>
    apply abs_lt.mpr <;> constructor <;> linarith

lemma split_interval {α : Type*} (A : Finset α) (X : α → ℝ)
    {l u K : ℝ} (pos : 0 ≤ K) (x : ∀ p ∈ A, l ≤ X p ∧ X p ≤ u)
    (small : ∀ S ⊂ A, ∀ a b : ℝ, a ≤ b → (∀ p ∈ S, a ≤ X p ∧ X p ≤ b) →
      (S.card : ℝ) ≤ b-a+K)
    (fail : u-l < (A.card : ℝ)) :
    ∀ p ∈ A, ∀ q ∈ A, X p + 2*K < X q → ∃ r ∈ A, X p < X r ∧ X r < X q := by
  classical
  intro p hp q hq gap
  by_contra! h
  by_cases g : X p < X q
  · let L := A.filter (fun t => X t ≤ X p)
    let R := A.filter (fun t => ¬ X t ≤ X p)
    have ls : L ⊂ A := ⟨filter_subset _ _,fun sub => g.not_ge (mem_filter.mp (sub hq)).2⟩
    have rs : R ⊂ A := ⟨filter_subset _ _,fun sub => (mem_filter.mp (sub hp)).2 le_rfl⟩
    have nl := small L ls l (X p) (x p hp).1 (by
      intro t ht
      exact ⟨(x t (mem_filter.mp ht).1).1,(mem_filter.mp ht).2⟩)
    have nr := small R rs (X q) u (x q hq).2 (by
      intro t ht
      obtain ⟨ht',e⟩ := mem_filter.mp ht
      exact ⟨h t ht' (lt_of_not_ge e),(x t ht').2⟩)
    have c : (L.card : ℝ)+R.card = A.card := by
      exact_mod_cast (show L.card+R.card=A.card from card_filter_add_card_filter_not
        (fun t => X t ≤ X p))
    linarith
  exact g (by linarith)

lemma row_width {A : Finset ℝ²} (s : DistancesSeparated A)
    {X Y : ℝ² → ℝ} (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    {m : ℕ} (rows : (A.image Y).card ≤ m) (size : 2*m+1 ≤ A.card)
    {K : ℝ} (pos : 0 ≤ K)
    (no_gap : ∀ p ∈ A, ∀ q ∈ A, X p + 2*K < X q →
      ∃ r ∈ A, X p < X r ∧ X r < X q)
    (p) (hp : p ∈ A) (q) (hq : q ∈ A) :
    |Y p-Y q| ≤ m*(2*(2*((2*m+1 : ℕ) : ℝ)*(2*K))^2+1) := by
  classical
  let k := 2*m+1
  let G := 2*K
  let L := 2*(k : ℝ)*G
  have pp : 0 ≤ G := by unfold G; positivity
  have posL : 0 ≤ L := by unfold L; positivity
  have conn := interval_chain A X pp no_gap
  have edge (u) (hu : u ∈ A) (v) (hv : v ∈ A) (near : |X u-X v| ≤ G) :
      |Y u-Y v| ≤ 2*L^2+1 := by
    let B := A.filter (fun z => |X u-X z| ≤ k*G)
    have sub : B ⊆ A := filter_subset _ _
    have count : k ≤ B.card := walk_ball A X pp conn hu k size
    have bu : u ∈ B := mem_filter.mpr ⟨hu,by rw [sub_self,abs_zero]; positivity⟩
    have bv : v ∈ B := mem_filter.mpr ⟨hv,near.trans
      (le_mul_of_one_le_left pp (by exact_mod_cast (show 1 ≤ k by unfold k; omega)))⟩
    have small : ∀ a ∈ B, ∀ b ∈ B, |X a-X b| ≤ L := by
      intro a ha b hb
      have tri := abs_sub_le (X a) (X u) (X b)
      rw [abs_sub_comm (X a) (X u)] at tri
      unfold L
      linarith [(mem_filter.mp ha).2,(mem_filter.mp hb).2]
    have sb : DistancesSeparated B := fun a b c d ha hb hc hd =>
      s a b c d (sub ha) (sub hb) (sub hc) (sub hd)
    by_contra! far
    have thin := sparse_slab sb xy posL small bu bv far.le
    have comp := (card_le_card (image_mono (f:=Y) sub)).trans rows
    unfold k at count; omega
  have pc : 0 ≤ 2*L^2+1 := by positivity
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr rows) pc)
  apply walk_span A Y pc _ hp hq
  intro U sub ne proper
  obtain ⟨a,ha,b,hb,nb,e⟩ := conn U sub ne proper
  exact ⟨a,ha,b,hb,nb,edge a (sub ha) b hb e⟩

/-- If the full collection of rows has a large vertical span, any subset
using all rows either has few points or has horizontal span at least its cardinality. -/
lemma row_induct {P : Finset ℝ²} (s : DistancesSeparated P)
    {X Y : ℝ² → ℝ} (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    {m : ℕ} (rows : (P.image Y).card ≤ m) {K : ℝ} (hk : 2*(m : ℝ) ≤ K)
    (small : ∀ S ⊆ P, (S.image Y).card < m → ∀ a b : ℝ, a ≤ b →
      (∀ p ∈ S, a ≤ X p ∧ X p ≤ b) → (S.card : ℝ) ≤ b-a+K)
    {p q : ℝ²} (hp : p ∈ P) (hq : q ∈ P)
    (big : m*(2*(2*((2*m+1 : ℕ) : ℝ)*(2*K))^2+1) < |Y p-Y q|)
    (A) (sub : A ⊆ P) (l u : ℝ) (hl : l ≤ u) (rangeX : ∀ a ∈ A, l ≤ X a ∧ X a ≤ u) :
    (A.card : ℝ) ≤ u-l+K ∧ ((A.image Y).card = m → 2*m+1 ≤ A.card → (A.card : ℝ) ≤ u-l) := by
  classical
  have pos : 0 ≤ K := le_trans (by positivity) hk
  induction A using Finset.strongInductionOn generalizing l u with
  | _ A ih =>
    have incl := image_mono (f:=Y) sub
    rcases lt_or_eq_of_le ((card_le_card incl).trans rows) with less|eq
    · exact ⟨small A sub less l u hl rangeX, fun e => False.elim (less.ne e)⟩
    by_cases sz : 2*m+1 ≤ A.card
    · have bound : (A.card : ℝ) ≤ u-l := by
        by_contra! fail
        have chain := split_interval A X pos rangeX (fun B ss a b le inside =>
          (ih B ss (ss.1.trans sub) a b le inside).1) fail
        have same := eq_of_subset_of_card_le incl (show (P.image Y).card ≤ (A.image Y).card
          by omega)
        have hmem (w) (hw : w ∈ P) : Y w ∈ A.image Y := same.symm ▸ mem_image_of_mem Y hw
        obtain ⟨a,ha,ea⟩ := mem_image.mp (hmem p hp)
        obtain ⟨b,hb,eb⟩ := mem_image.mp (hmem q hq)
        have sa : DistancesSeparated A := fun i j k t hi hj he ht =>
          s i j k t (sub hi) (sub hj) (sub he) (sub ht)
        have lim := row_width sa xy eq.le sz pos chain a ha b hb
        rw [ea,eb] at lim
        exact big.not_ge lim
      exact ⟨by linarith, fun _ _ => bound⟩
    have ct : (A.card : ℝ) ≤ 2*m := by exact_mod_cast (show A.card ≤ 2*m by omega)
    exact ⟨by linarith,fun _ h => False.elim (sz h)⟩

lemma flat_span {P : Finset ℝ²} (s : DistancesSeparated P)
    {X Y : ℝ² → ℝ} (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    {W : ℝ} (pw : 0 ≤ W)
    (small : ∀ p ∈ P, ∀ q ∈ P, |Y p-Y q| ≤ W)
    {l u : ℝ} (hl : l ≤ u) (rangeX : ∀ p ∈ P, l ≤ X p ∧ X p ≤ u)
    (large : 1024 ≤ (P.card : ℝ)) (thin : W^2*4096 ≤ P.card) :
    (P.card : ℝ)-1 ≤ diam (P : Set ℝ²) ∧ (P.card : ℝ) ≤ u-l+W+1 := by
  have ne : P.Nonempty := card_pos.mp (by
    exact_mod_cast (show (0:ℝ) < P.card by linarith))
  obtain ⟨v,hv,minim⟩ := P.exists_min_image Y ne
  have good := strip_bound s X Y xy (l:=Y v) pw (fun p hp =>
    ⟨minim p hp,by linarith [(abs_le.mp (small p hp v hv)).2]⟩) large thin
  have bd : diam (P : Set ℝ²) ≤ u-l+W := by
    apply diam_le_of_forall_dist_le (by linarith)
    intro p hp q hq
    have hor : |X p-X q| ≤ u-l := by
      obtain ⟨a,b⟩ := rangeX p hp
      obtain ⟨c,d⟩ := rangeX q hq
      apply abs_le.mpr; constructor <;> linarith
    have vert := small p hp q hq
    have h := (sq_le_sq₀ (abs_nonneg _) (by linarith)).mpr hor
    have v' := (sq_le_sq₀ (abs_nonneg _) pw).mpr vert
    rw [sq_abs] at h v'
    nlinarith only [h,v',xy p q,dist_nonneg (x:=p) (y:=q),pw,hl,
      mul_nonneg (sub_nonneg.mpr hl) pw]
  exact ⟨good,by linarith⟩

/- The sharp bound eventually holds on every fixed number of parallel lines.
We also control the horizontal span with an additive constant depending only
on the number of lines, which is required for the induction. -/
set_option maxHeartbeats 1300000 in
theorem parallel_rows (m : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧
    ∀ P : Finset ℝ², DistancesSeparated P → ∀ X Y : ℝ² → ℝ,
      (∀ p q, dist p q^2 = (X p-X q)^2+(Y p-Y q)^2) →
      (P.image Y).card ≤ m →
      (∀ l u : ℝ, l ≤ u → (∀ p ∈ P, l ≤ X p ∧ X p ≤ u) → (P.card : ℝ) ≤ u-l+K) ∧
      (K < P.card → (P.card : ℝ)-1 ≤ diam (P : Set ℝ²)) := by
  classical
  induction m with
  | zero =>
    refine ⟨1,le_rfl,?_⟩
    intro P s X Y xy rows
    have e : P = ∅ := by simpa using rows
    subst P
    simp only [card_empty,Nat.cast_zero]
    exact ⟨fun l u le _ => by linarith, fun h => by linarith⟩
  | succ k ih =>
    obtain ⟨H,ph,ih⟩ := ih
    let m := k+1
    let K := H+2*(m : ℝ)
    let W := (m : ℝ)*(2*(2*((2*m+1 : ℕ) : ℝ)*(2*K))^2+1)
    have hk : 2*(m : ℝ) ≤ K := by unfold K; linarith
    have hk' : H ≤ K := by unfold K; simp
    have pw : 0 ≤ W := by unfold W; positivity
    let R := K+1024+W+W^2*4096
    have r₁ : K ≤ R := by unfold R; nlinarith [sq_nonneg W]
    have r₂ : W+1 ≤ R := by unfold R; nlinarith [sq_nonneg W]
    have r₃ : 1024 ≤ R := by unfold R; nlinarith [sq_nonneg W]
    have r₄ : W^2*4096 ≤ R := by unfold R; linarith
    refine ⟨R,by linarith,?_⟩
    intro P s X Y xy rows
    change (P.image Y).card ≤ m at rows
    by_cases narrow' : ∀ p ∈ P, ∀ q ∈ P, |Y p-Y q| ≤ W
    · constructor
      · intro l u le x
        rcases le_or_gt (P.card : ℝ) R with sz|sz
        · linarith
        have h := (flat_span s xy pw narrow' le x (r₃.trans sz.le) (r₄.trans sz.le)).2
        linarith
      · intro sz
        have np : P.Nonempty := card_pos.mp (by
          exact_mod_cast (show (0:ℝ) < P.card by linarith))
        obtain ⟨p,hp,lo⟩ := P.exists_min_image X np
        obtain ⟨q,hq,hi⟩ := P.exists_max_image X np
        exact (flat_span s xy pw narrow' (lo q hq) (fun a ha => ⟨lo a ha,hi a ha⟩)
          (r₃.trans sz.le) (r₄.trans sz.le)).1
    push Not at narrow'
    obtain ⟨p,hp,q,hq,far⟩ := narrow'
    have lower : ∀ S ⊆ P, (S.image Y).card < m → ∀ a b : ℝ, a ≤ b →
        (∀ z ∈ S, a ≤ X z ∧ X z ≤ b) → (S.card : ℝ) ≤ b-a+K := by
      intro S sub few a b le x
      have sep : DistancesSeparated S := fun i j t d hi hj ht hd =>
        s i j t d (sub hi) (sub hj) (sub ht) (sub hd)
      have h := (ih S sep X Y xy (Nat.le_of_lt_succ few)).1 a b le x
      linarith
    have steps := row_induct s xy rows hk lower hp hq far P (Subset.refl P)
    constructor
    · intro l u le x; exact ((steps l u le x).1.trans (by linarith))
    intro sz
    rcases lt_or_eq_of_le rows with less|eq
    · exact (ih P s X Y xy (Nat.le_of_lt_succ less)).2 (by linarith)
    have size : 2*m+1 ≤ P.card := by
      have h : 2*m < P.card := by exact_mod_cast (show 2*(m : ℝ) < P.card by linarith)
      omega
    let D := diam (P : Set ℝ²)
    obtain ⟨a,ha,minim⟩ := P.exists_min_image X ⟨p,hp⟩
    have lim := steps (X a) (X a+D) (le_add_of_nonneg_right diam_nonneg) (by
      intro z hz
      have d : dist z a ≤ D := dist_le_diam_of_mem P.finite_toSet.isBounded hz ha
      have u : |X z-X a| ≤ dist z a := by
        nlinarith only [xy z a,sq_abs (X z-X a),dist_nonneg (x:=z) (y:=a),
          abs_nonneg (X z-X a),sq_nonneg (Y z-Y a)]
      exact ⟨minim z hz,by linarith [(abs_le.mp u).2]⟩)
    change _ ≤ D
    linarith [(lim.2 eq size)]

lemma hyper_unique {x y u v d e : ℝ} (_hx : 0 ≤ x) (hy : 0 ≤ y) (_hu : 0 ≤ u)
    (hv : 0 ≤ v) (hd : 0 < d) (he : 0 < e) (hne : x^2 - y^2 ≠ 0)
    (eq : x^2 - y^2 = u^2 - v^2)
    (a : (x+d)^2 - (y+e)^2 = x^2 - y^2)
    (b : (u+d)^2 - (v+e)^2 = u^2 - v^2) : x = u := by
  by_contra h
  have sub : d * (x-u) = e * (y-v) := by linarith
  have sm : e * (x+u) = d * (y+v) := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr h)
    linear_combination e * eq - (y+v) * sub
  have prod : (d-e) * ((d+e) * (y+v+e)) = 0 := by
    linear_combination (e/2) * a + (e/2) * b - d * sm
  have de := sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right (by positivity))
  subst e
  have xy : x = y := by
    apply mul_left_cancel₀ hd.ne'
    linarith
  exact hne (by rw [xy, sub_self])

/-- On the hyperbola u²-v²=c, a positive step in both coordinates
determines its starting point. Other points are separated in u+v. -/
lemma curve_count (F B : Finset ℝ) (u v : ℝ → ℝ) {c n T : ℝ}
    (hc : c ≠ 0) (hn : 0 ≤ n) (pt : 0 < T)
    (h : ∀ x ∈ F, 0 ≤ u x ∧ u x ≤ n ∧ 0 ≤ v x ∧ v x ≤ n ∧ (u x)^2 - (v x)^2 = c)
    (inc : ∀ x ∈ F, ∀ y ∈ F, x < y → u x < u y ∧ v x < v y ∧
      (u y-u x ≤ T → u y-u x ∈ B) ∧ (v y-v x ≤ T → v y-v x ∈ B)) :
    T*F.card ≤ 2*n + T*(1+(B.card : ℝ)^2) := by
  classical
  let R := fun x => ∃ y ∈ F, x < y ∧ u y-u x ≤ T ∧ v y-v x ≤ T
  let D := F.filter R
  let G := F.filter (fun x => ¬R x)
  have sum : (D.card : ℝ)+G.card = F.card := by
    exact_mod_cast (show D.card+G.card=F.card from card_filter_add_card_filter_not R)
  have close (x) (hx : x ∈ D) : ∃ d e : ℝ, (d,e) ∈ B ×ˢ B ∧ 0 < d ∧ 0 < e ∧
      (u x+d)^2-(v x+e)^2 = c := by
    obtain ⟨hx',y,hy,lt,l,r⟩ := mem_filter.mp hx
    obtain ⟨hu,hv,mu,mv⟩ := inc x hx' y hy lt
    refine ⟨u y-u x,v y-v x,mem_product.mpr ⟨mu l,mv r⟩,sub_pos.mpr hu,sub_pos.mpr hv,?_⟩
    simpa using (h y hy).2.2.2.2
  choose! d e he using close
  have Dcard : D.card ≤ (B ×ˢ B).card := by
    apply card_le_card_of_injOn (fun x => (d x,e x)) (fun x hx => (he x hx).1)
    intro x hx y hy same
    have dx := congrArg Prod.fst same
    have dy := congrArg Prod.snd same
    change d x = d y at dx
    change e x = e y at dy
    obtain ⟨_,hd,hp,fx⟩ := he x hx
    obtain ⟨_,_,_,fy⟩ := he y hy
    rw [← dx,← dy] at fy
    have xf := (mem_filter.mp (show x ∈ D from hx)).1
    have yf := (mem_filter.mp (show y ∈ D from hy)).1
    obtain ⟨a,_,b,_,f⟩ := h x xf
    obtain ⟨a',_,b',_,g⟩ := h y yf
    have eq := hyper_unique a b a' b' hd hp (f.trans_ne hc) (f.trans g.symm)
      (fx.trans f.symm) (fy.trans g.symm)
    exact le_antisymm (le_of_not_gt (fun h' => (inc y yf x xf h').1.ne eq.symm))
      (le_of_not_gt (fun h' => (inc x xf y yf h').1.ne eq))
  have dc : (D.card : ℝ) ≤ (B.card : ℝ)^2 := by
    rw [card_product] at Dcard
    rw [sq]; exact_mod_cast Dcard
  have apart (x) (hx : x ∈ G) (y) (hy : y ∈ G) (lt : x < y) :
      T ≤ u y+v y-(u x+v x) := by
    obtain ⟨hs,nr⟩ := mem_filter.mp hx
    have hy' := (mem_filter.mp hy).1
    obtain ⟨a,b,_⟩ := inc x hs y hy' lt
    by_contra! no
    exact nr ⟨y,hy',lt,by linarith,by linarith⟩
  have gc := interval G (fun x => u x+v x) pt (by
    intro x hx y hy ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact le_abs.mpr (Or.inr (by linarith [apart x hx y hy lt]))
    exact le_abs.mpr (Or.inl (apart y hy x hx gt)))
    0 (2*n) (by linarith) (by
      intro x hx
      obtain ⟨l,r,k,m,_⟩ := h x (mem_filter.mp hx).1
      constructor <;> linarith)
  rw [← sum]
  linarith [mul_le_mul_of_nonneg_left dc pt.le]

/-- On one side of the perpendicular foot, increasing radii force increasing
horizontal distances. Their increments are realized distances on the line. -/
lemma match_step {S : Finset ℝ²} {X Y : ℝ² → ℝ}
    (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    (line : ∀ w ∈ S, Y w = 0) {T : ℝ} {B : Finset ℝ}
    (mem : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → dist p q ≤ T → dist p q ∈ B)
    {p a b : ℝ²} (ha : a ∈ S) (hb : b ∈ S)
    (lt : dist p a < dist p b) (side : X p-X a < 0 ↔ X p-X b < 0) :
    |X p-X a| < |X p-X b| ∧
    (|X p-X b| - |X p-X a| ≤ T → |X p-X b| - |X p-X a| ∈ B) := by
  have inc := (sq_lt_sq₀ dist_nonneg dist_nonneg).mpr lt
  rw [xy,xy,line a ha,line b hb] at inc
  have step : |X p-X a| < |X p-X b| := by
    rw [← sq_lt_sq₀ (abs_nonneg _) (abs_nonneg _),sq_abs,sq_abs]
    linarith only [inc]
  have eq : |X p-X b| - |X p-X a| = dist a b := by
    apply (sq_eq_sq₀ (sub_nonneg.mpr step.le) dist_nonneg).mp
    rw [xy,line a ha,line b hb]
    by_cases h : X p-X a < 0
    · rw [abs_of_neg h,abs_of_neg (side.mp h)]
      ring
    · rw [abs_of_nonneg (le_of_not_gt h),abs_of_nonneg (le_of_not_gt (mt side.mpr h))]
      ring
  refine ⟨step,?_⟩
  rw [eq]
  exact mem a ha b hb (fun e => lt.ne (by rw [e]))

/-- Common pinned radii to a line, split by the two sides of each perpendicular foot. -/
lemma match_count {A S : Finset ℝ²} (sub : S ⊆ A)
    {X Y : ℝ² → ℝ} (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    (line : ∀ w ∈ S, Y w = 0) {n T : ℝ} (hn : 0 ≤ n) (pt : 0 < T)
    (top : ∀ p ∈ A, ∀ q ∈ A, dist p q ≤ n) {B : Finset ℝ}
    (mem : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → dist p q ≤ T → dist p q ∈ B)
    {p q : ℝ²} (hp : p ∈ A) (hq : q ∈ A) (ne : (Y p)^2 ≠ (Y q)^2) :
    T*((S.image (dist p) ∩ S.image (dist q)).card : ℝ) ≤ 4*(2*n + T*(1+(B.card : ℝ)^2)) := by
  classical
  let F := S.image (dist p) ∩ S.image (dist q)
  have lp (x) (hx : x ∈ F) : ∃ a ∈ S, dist p a = x :=
    mem_image.mp (mem_inter.mp hx).1
  have lq (x) (hx : x ∈ F) : ∃ b ∈ S, dist q b = x :=
    mem_image.mp (mem_inter.mp hx).2
  choose! a ha da using lp
  choose! b hb db using lq
  let u := fun x => |X p-X (a x)|
  let v := fun x => |X q-X (b x)|
  let code := fun x => (decide (X p-X (a x) < 0),decide (X q-X (b x) < 0))
  let G := fun i => F.filter (fun x => code x = i)
  have single (i : Bool × Bool) :
      T*((G i).card : ℝ) ≤ 2*n + T*(1+(B.card : ℝ)^2) := by
    refine curve_count (G i) B u v (sub_ne_zero.mpr ne.symm) hn pt ?_ ?_
    · intro x hx
      have fx := (mem_filter.mp hx).1
      have ea := xy p (a x)
      have eb := xy q (b x)
      rw [line _ (ha x fx),sub_zero,da x fx] at ea
      rw [line _ (hb x fx),sub_zero,db x fx] at eb
      have xn : x ≤ n := (da x fx).symm.trans_le (top p hp _ (sub (ha x fx)))
      have xn' : x ≤ n := (db x fx).symm.trans_le (top q hq _ (sub (hb x fx)))
      unfold u v
      refine ⟨abs_nonneg _,?_,abs_nonneg _,?_,?_⟩
      · apply (sq_le_sq₀ (abs_nonneg _) hn).mp
        rw [sq_abs]
        nlinarith only [ea,xn,hn,sq_nonneg (Y p),show 0 ≤ x by rw [← da x fx]; exact dist_nonneg]
      · apply (sq_le_sq₀ (abs_nonneg _) hn).mp
        rw [sq_abs]
        nlinarith only [eb,xn',hn,sq_nonneg (Y q),show 0 ≤ x by rw [← db x fx]; exact dist_nonneg]
      · rw [sq_abs,sq_abs]
        linarith only [ea,eb]
    · intro x hx y hy lt
      obtain ⟨fx,cx⟩ := mem_filter.mp hx
      obtain ⟨fy,cy⟩ := mem_filter.mp hy
      have eq := cx.trans cy.symm
      unfold code at eq
      simp only [Prod.mk.injEq,decide_eq_decide] at eq
      have l := match_step xy line mem (ha x fx) (ha y fy) (p:=p)
        (by rw [da x fx,da y fy]; exact lt) eq.1
      have r := match_step xy line mem (hb x fx) (hb y fy) (p:=q)
        (by rw [db x fx,db y fy]; exact lt) eq.2
      exact ⟨l.1,r.1,l.2,r.2⟩
  have sumF : F.card = ∑ i : Bool × Bool, (G i).card :=
    card_eq_sum_card_fiberwise (f:=code) (s:=F) (t:=univ) (fun x _ => mem_univ _)
  change T*(F.card : ℝ) ≤ _
  rw [sumF,Nat.cast_sum,Finset.mul_sum]
  calc
    _ ≤ ∑ _i : Bool × Bool, (2*n + T*(1+(B.card : ℝ)^2)) := sum_le_sum (fun i _ => single i)
    _ = _ := by norm_num; ring

lemma line_list {S : Finset ℝ²} {X Y : ℝ² → ℝ}
    (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    (line : ∀ w ∈ S, Y w = 0) (p : ℝ²) :
    S.card ≤ 2*(S.image (dist p)).card := by
  classical
  apply card_le_mul_card_image_of_maps_to (fun z hz => mem_image_of_mem (dist p) hz)
  intro r _
  let F := S.filter (fun z => dist p z = r)
  have eq (u) (hu : u ∈ F) (v) (hv : v ∈ F) (side : X p-X u < 0 ↔ X p-X v < 0) :
      u = v := by
    obtain ⟨a,b⟩ := mem_filter.mp hu
    obtain ⟨c,d⟩ := mem_filter.mp hv
    have u1 := xy p u
    have v1 := xy p v
    rw [b,line u a] at u1
    rw [d,line v c] at v1
    have h : X p-X u = X p-X v := abs_inj (by linarith only [u1,v1]) side
    have he := xy u v
    rw [line u a,line v c,show X u = X v by linarith only [h]] at he
    exact dist_eq_zero.mp (by nlinarith only [he])
  let neg := fun z => X p-X z < 0
  have a : (F.filter neg).card ≤ 1 := card_le_one.mpr fun u hu v hv =>
    eq u (mem_filter.mp hu).1 v (mem_filter.mp hv).1
      (iff_of_true (mem_filter.mp hu).2 (mem_filter.mp hv).2)
  have b : (F.filter (fun z => ¬neg z)).card ≤ 1 := card_le_one.mpr fun u hu v hv =>
    eq u (mem_filter.mp hu).1 v (mem_filter.mp hv).1
      (iff_of_false (mem_filter.mp hu).2 (mem_filter.mp hv).2)
  have sum := card_filter_add_card_filter_not (s:=F) neg
  change F.card ≤ 2
  omega

lemma row_frame {S : Finset ℝ²} (col : Collinear ℝ (S : Set ℝ²)) (hs : 1 < S.card) :
    ∃ X Y : ℝ² → ℝ, (∀ p q, dist p q^2 = (X p-X q)^2+(Y p-Y q)^2) ∧
      ∀ w ∈ S, Y w = 0 := by
  obtain ⟨z,v,hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp col
  have vn : v ≠ 0 := by
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp hs
    obtain ⟨t,ht⟩ := hv x hx
    obtain ⟨u,hu⟩ := hv y hy
    intro vz
    exact ne (by rw [ht,hu,vz,smul_zero,smul_zero])
  have en : ‖v‖^2 = v 0^2+v 1^2 := by simpa using sqdist v 0
  have pos := norm_pos_iff.mpr vn
  refine ⟨fun p => ((p 0-z 0)*v 0+(p 1-z 1)*v 1)/‖v‖,
    fun p => ((p 0-z 0)*v 1-(p 1-z 1)*v 0)/‖v‖,?_,?_⟩
  · intro p q
    rw [sqdist]
    field_simp
    rw [en]; ring
  · intro w hw
    obtain ⟨t,eq⟩ := hv w hw
    rw [eq,vadd_eq_add]
    apply div_eq_zero_iff.mpr; left; simp; ring

/-- If the projected line holds a fraction at least 2/t of the points,
the whole configuration uses at most 4t² rows, once n dominates a polynomial in t. -/
lemma rich_rows {A S : Finset ℝ²} (s : DistancesSeparated A) (sub : S ⊆ A)
    {X Y : ℝ² → ℝ} (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    (line : ∀ w ∈ S, Y w = 0)
    {t n : ℝ} (ht : 1 ≤ t) (hn : 0 < n)
    (sz : 32*t^2*(1+(32*t^2)^2) ≤ n) (big : 2*n ≤ t*S.card)
    (bad : diam (A : Set ℝ²) < n-1) : ((A.image Y).card : ℝ) ≤ 4*t^2 := by
  classical
  let D := diam (A : Set ℝ²)
  let F := (A ×ˢ A).image (fun x => dist x.1 x.2)
  let T := 32*t^2
  let B := F.filter (fun z => 1 ≤ z ∧ z ≤ T)
  have pt : 0 < T := by unfold T; nlinarith
  have top (p) (hp : p ∈ A) (q) (hq : q ∈ A) : dist p q ≤ D :=
    dist_le_diam_of_mem A.finite_toSet.isBounded hp hq
  have dn : 0 ≤ D := diam_nonneg
  change D < n-1 at bad
  have fd (x) (hx : x ∈ F) : ∃ p ∈ A, ∃ q ∈ A, x = dist p q := by
    obtain ⟨⟨p,q⟩,hpq,rfl⟩ := mem_image.mp hx
    exact ⟨p,(mem_product.mp hpq).1,q,(mem_product.mp hpq).2,rfl⟩
  have fs (x) (hx : x ∈ F) (y) (hy : y ∈ F) (ne : x ≠ y) : 1 ≤ |x-y| := by
    obtain ⟨p,hp,q,hq,rfl⟩ := fd x hx
    obtain ⟨i,hi,j,hj,rfl⟩ := fd y hy
    exact s p q i j hp hq hi hj ne
  have fc : (F.card : ℝ) ≤ n := by
    have g := interval F id one_pos fs 0 D (by linarith) (by
      intro z hz
      obtain ⟨p,hp,q,hq,rfl⟩ := fd z hz
      exact ⟨dist_nonneg,top p hp q hq⟩)
    linarith
  have bc : (B.card : ℝ) ≤ T := by
    have g := interval B id one_pos (fun p hp q hq => fs p (mem_filter.mp hp).1
      q (mem_filter.mp hq).1) 1 T (by linarith) (fun z hz => (mem_filter.mp hz).2)
    linarith
  have mem (p) (hp : p ∈ A) (q) (hq : q ∈ A) : dist p q ∈ F :=
    mem_image.mpr ⟨(p,q),mem_product.mpr ⟨hp,hq⟩,rfl⟩
  have bm (p) (hp : p ∈ S) (q) (hq : q ∈ S) (ne : p ≠ q) (lo : dist p q ≤ T) :
      dist p q ∈ B := mem_filter.mpr
    ⟨mem p (sub hp) q (sub hq),positive_gap s (sub hp) (sub hq) ne,lo⟩
  let Z := (A.image Y).image (fun y => y^2)
  have pick (z) (hz : z ∈ Z) : ∃ p ∈ A, (Y p)^2 = z := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    exact ⟨p,hp,rfl⟩
  choose! f hf ef using pick
  let L := fun z => S.image (dist (f z))
  have count : (Z.card : ℝ) ≤ 2*t^2 := by
    apply list_count Z L F hn ht fc
    · intro z hz d hd
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
      exact mem _ (hf z hz) _ (sub hp)
    · intro z hz
      have h : (S.card : ℝ) ≤ 2*(L z).card := by exact_mod_cast line_list xy line (f z)
      linarith [mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ t)]
    intro z hz w hw ne
    have g := match_count sub xy line hn.le pt (fun p hp q hq =>
      (top p hp q hq).trans (show D ≤ n by linarith)) bm (hf z hz) (hf w hw)
      (by rw [ef z hz,ef w hw]; exact ne)
    have u := mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (by positivity : 0 ≤ (B.card : ℝ)) pt.le).mpr bc) pt.le
    change T*(1+T^2) ≤ n at sz
    change T*((L z ∩ L w).card : ℝ) ≤ _ at g
    unfold T at g u sz
    linarith only [hn,g,u,sz]
  have sizes : (A.image Y).card ≤ 2*Z.card := by
    apply card_le_mul_card_image (f:=fun y : ℝ => y^2)
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    apply le_trans _ (card_le_two (a:=p) (b:= -p))
    apply card_le_card
    intro y hy
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (mem_filter.mp hy).2 with h|h <;> simp [h]
  have zc : ((A.image Y).card : ℝ) ≤ 2*Z.card := by exact_mod_cast sizes
  linarith only [zc,count]

/-- No positive limiting proportion of the points of a counterexample can be collinear. -/
theorem positive_proportion (c : ℕ) (hc : 1 ≤ c) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℝ², A.card = n → DistancesSeparated A →
      diam (A : Set ℝ²) < (n : ℝ)-1 →
      ∀ S ⊆ A, Collinear ℝ (S : Set ℝ²) → c*S.card < n := by
  classical
  let t : ℝ := 2*c
  have ht : 1 ≤ t := by
    have h : (1:ℝ) ≤ c := by exact_mod_cast hc
    unfold t; linarith
  let m := 4*(2*c)^2
  obtain ⟨K,pk,hK⟩ := parallel_rows m
  obtain ⟨N,Nhigh⟩ := exists_nat_gt (max K (32*t^2*(1+(32*t^2)^2)))
  filter_upwards [Filter.eventually_ge_atTop N,Filter.eventually_gt_atTop c] with n hn cn
  intro A hA s bad S sub col
  have lim := Nhigh.trans_le (Nat.cast_le (α:=ℝ) |>.mpr hn)
  obtain ⟨kl,ll⟩ := max_lt_iff.mp lim
  by_contra! big
  have ns : 1 < S.card := by
    by_contra! one
    exact cn.not_ge (big.trans (by simpa using Nat.mul_le_mul_left c one))
  obtain ⟨X,Y,xy,line⟩ := row_frame col ns
  have huge : 2*(n : ℝ) ≤ t*S.card := by
    have b : (n : ℝ) ≤ (c : ℝ)*S.card := by exact_mod_cast big
    unfold t; linarith
  have bd := rich_rows s sub xy line ht (by linarith : 0 < (n : ℝ)) ll.le huge bad
  have mc : (A.image Y).card ≤ m := by
    unfold t at bd
    unfold m
    exact_mod_cast bd
  have sharp := (hK A s X Y xy mc).2 (by rw [hA]; exact kl)
  rw [hA] at sharp
  exact bad.not_ge sharp

end LineOnly

lemma pen_orient {P W : Finset ℝ²} {u v : ℝ²} {M : ℕ} (hu : u ∈ P) (hv : v ∈ P)
    (hne : u ≠ v) (subW : W ⊆ P) (manyW : P.card ≤ M*W.card) (hn : 1024 ≤ W.card)
    (pm : 1 ≤ M) (lines : ∀ A ⊆ P, Collinear ℝ (A : Set ℝ²) → 4*M*A.card < P.card) :
    ∃ A ∈ P, ∃ B ∈ P, dist A B = dist u v ∧ dist u A ≤ dist u v ∧
      ∃ S ⊆ W, W.card ≤ 16*S.card ∧ ∀ p ∈ S, 0 < dist p A ∧ dist p A < dist p B := by
  classical
  let L := W.filter (fun p => dist p u = dist p v)
  have sub : L ⊆ W := filter_subset _ _
  have cl : Collinear ℝ (L : Set ℝ²) :=
    Collinear.subset (fun _ hp => (mem_filter.mp hp).2) (bisector_line u v hne)
  have few : 4*L.card < W.card := by
    have l := (lines L (sub.trans subW) cl).trans_le manyW
    rw [show 4*M*L.card = M*(4*L.card) by ring] at l
    exact (Nat.mul_lt_mul_left pm).mp l
  let T := ((W \ L).erase u).erase v
  have many : W.card ≤ 8*T.card := by
    have add := card_sdiff_add_card_eq_card sub
    unfold T
    simp only [card_erase_eq_ite]
    split_ifs <;> omega
  have facts (p) (hp : p ∈ T) : p ∈ W ∧ 0 < dist p u ∧ 0 < dist p v ∧ dist p u ≠ dist p v := by
    obtain ⟨nv,h⟩ := mem_erase.mp hp
    obtain ⟨nu,h'⟩ := mem_erase.mp h
    obtain ⟨hm,hl⟩ := mem_sdiff.mp h'
    exact ⟨hm,dist_pos.mpr nu,dist_pos.mpr nv, fun e => hl (mem_filter.mpr ⟨hm,e⟩)⟩
  let R := fun p => dist p u < dist p v
  have split := card_filter_add_card_filter_not (s:=T) R
  by_cases h : W.card ≤ 16*(T.filter R).card
  · refine ⟨u,hu,v,hv,rfl,by rw [dist_self]; exact dist_nonneg,T.filter R,fun p hp => (facts p (mem_filter.mp hp).1).1,h,?_⟩
    intro p hp
    exact ⟨(facts p (mem_filter.mp hp).1).2.1,(mem_filter.mp hp).2⟩
  · refine ⟨v,hv,u,hu,dist_comm _ _,le_rfl,T.filter (fun p => ¬R p),
      fun p hp => (facts p (mem_filter.mp hp).1).1,by omega,?_⟩
    intro p hp
    obtain ⟨ht,hno⟩ := mem_filter.mp hp
    obtain ⟨_,_,pv,ne⟩ := facts p ht
    exact ⟨pv,lt_of_le_of_ne (le_of_not_gt hno) ne.symm⟩


lemma pen_band {S : Finset ℝ²} {A B : ℝ²} {n H t r : ℝ}
    (pr : 1 ≤ r) (small : r < H) (pn : 0 < n) (tt : 0 ≤ t) (tr : t ≤ r)
    (X Y : ℝ² → ℝ)
    (metric : ∀ p q, r^2*dist p q^2 = (X p-X q)^2+(Y p-Y q)^2)
    (circ : ∀ p, (X p)^2+(Y p)^2 = r^2*dist p A^2)
    (proj : ∀ p, 2*X p = dist p B^2-dist p A^2-r^2)
    (side : ∀ p ∈ S, ∀ q ∈ S, (Y p < 0 ↔ Y q < 0))
    (rows : ∀ p ∈ S, dist p A ≤ n ∧ dist p B-dist p A ≤ r ∧
      t ≤ dist p B-dist p A ∧ n*(dist p B-dist p A-t) ≤ 128*H^3) :
    ∃ X' Y' : ℝ² → ℝ, (∀ p q, dist p q^2 = (X' p-X' q)^2+(Y' p-Y' q)^2) ∧
      ∃ w : ℝ, 0 < w ∧ w^2 = 516*H^3*n ∧ ∀ p ∈ S, |Y' p-Y' A| ≤ w := by
  have rr : 0 < r := by linarith
  have hh := rr.trans small
  let u := Real.sqrt (r^2-t^2)
  have uu : u^2=r^2-t^2 := Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ tt tr 2))
  have pu : 0 ≤ u := Real.sqrt_nonneg _
  obtain ⟨c,axis,sign⟩ : ∃ c : ℝ, t^2+c^2=r^2 ∧ ∀ p ∈ S, 0 ≤ Y p*c := by
    by_cases h : ∃ q ∈ S, Y q < 0
    · obtain ⟨q,hq,l⟩ := h
      exact ⟨-u, by rw [neg_sq,uu]; ring,fun p hp =>
        mul_nonneg_of_nonpos_of_nonpos ((side p hp q hq).mpr l).le (by linarith)⟩
    push Not at h
    exact ⟨u,by rw [uu]; ring,fun p hp => mul_nonneg (h _ hp) pu⟩
  let w := Real.sqrt (516*H^3*n)
  have ww : w^2=516*H^3*n := Real.sq_sqrt (by positivity)
  have pw : 0 < w := by unfold w; positivity
  refine ⟨fun p => (t*X p+c*Y p)/r^2, fun p => (t*Y p-c*X p)/r^2,?_,
    w,pw,ww,?_⟩
  · intro p q
    rw [div_sub_div_same,div_sub_div_same,div_pow,div_pow,← add_div,eq_div_iff (by positivity)]
    calc
      _ = (t^2+c^2)*((X p-X q)^2+(Y p-Y q)^2) := by rw [axis,← metric]; ring
      _ = _ := by ring
  intro p hp
  obtain ⟨dn,up,lo,err⟩ := rows p hp
  have e := ray_width pr dist_nonneg dn tt lo up err (circ p) (proj p) axis (sign p hp)
  have r3 : r^2 ≤ H^3 := (pow_le_pow_left₀ rr.le small.le 2).trans
    (pow_le_pow_right₀ (pr.trans small.le) (by decide))
  have b : |(t*Y p-c*X p)/r^2| ≤ w := by
    rw [← sq_le_sq₀ (abs_nonneg _) pw.le,sq_abs,ww]
    linarith only [e,mul_le_mul_of_nonneg_left r3 pn.le]
  have za := circ A
  rw [dist_self] at za
  have xa : X A = 0 := by nlinarith [sq_nonneg (Y A)]
  have ya : Y A = 0 := by nlinarith [sq_nonneg (X A)]
  simpa only [xa,ya,mul_zero,sub_zero,zero_div] using b

lemma pen_area_id (a b c d l m u v w : ℝ)
    (hu : u=(a-l)^2+(b-m)^2) (hv : v=(c-l)^2+(d-m)^2) (hw : w=(a-c)^2+(b-d)^2) :
    4*((a-l)*(d-m)-(b-m)*(c-l))^2 = 4*u*v-(u+v-w)^2 := by
  rw [hu,hv,hw]; ring

lemma pen_area_bound {A p x y : ℝ²} {n H w : ℝ}
    (X Y : ℝ² → ℝ) (metric : ∀ p q, dist p q^2 = (X p-X q)^2+(Y p-Y q)^2)
    (xa : |Y x-Y A| ≤ w) (ya : |Y y-Y A| ≤ w) (pa : dist p A ≤ H)
    (xn : dist x p ≤ n) (yn : dist y p ≤ n) :
    |(x 0-p 0)*(y 1-p 1)-(x 1-p 1)*(y 0-p 0)| ≤ 2*n*(w+H) := by
  have eq : |(x 0-p 0)*(y 1-p 1)-(x 1-p 1)*(y 0-p 0)| =
      |(X x-X p)*(Y y-Y p)-(Y x-Y p)*(X y-X p)| := by
    rw [← sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _),sq_abs,sq_abs]
    have h := pen_area_id _ _ _ _ _ _ _ _ _ (sqdist x p) (sqdist y p) (sqdist x y)
    have k := pen_area_id _ _ _ _ _ _ _ _ _ (metric x p) (metric y p) (metric x y)
    linarith only [h,k]
  have s (a b : ℝ²) : |X a-X b| ≤ dist a b ∧ |Y a-Y b| ≤ dist a b := by
    constructor <;> rw [← sq_le_sq₀ (abs_nonneg _) dist_nonneg,sq_abs,metric]
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  have t (a : ℝ²) (ha : |Y a-Y A| ≤ w) : |Y a-Y p| ≤ w+H := by
    calc
      _ = |Y a-Y A-(Y p-Y A)| := by ring_nf
      _ ≤ |Y a-Y A|+|Y p-Y A| := abs_sub _ _
      _ ≤ _ := add_le_add ha ((s p A).2.trans pa)
  have pn := dist_nonneg.trans xn
  have wh := (abs_nonneg _).trans (t x xa)
  rw [eq]
  calc
    _ ≤ |(X x-X p)*(Y y-Y p)| + |(Y x-Y p)*(X y-X p)| := abs_sub _ _
    _ ≤ n*(w+H)+(w+H)*n := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul ((s x p).1.trans xn) (t y ya) (abs_nonneg _) pn)
        (mul_le_mul (t x xa) ((s y p).1.trans yn) (abs_nonneg _) wh)
    _ = _ := by ring

lemma pen_area_small {n H M w Z : ℝ} (pn : 0 < n) (pz : 0 ≤ Z)
    (z1 : 4*Z*H ≤ n) (z2 : 8256*(H*M)^3*Z^2 ≤ n)
    (ww : w^2 = 516*(H*M)^3*n) : Z*(2*n*(w+H)) ≤ n^2 := by
  have small : 4*Z*w ≤ n := by
    apply le_of_sq_le_sq _ pn.le
    calc
      _ = 8256*(H*M)^3*Z^2*n := by rw [mul_pow,ww]; ring
      _ ≤ n*n := mul_le_mul_of_nonneg_right z2 pn.le
      _ = n^2 := by ring
  calc
    _ = (2*Z*(w+H))*n := by ring
    _ ≤ n*n := mul_le_mul_of_nonneg_right (by linarith only [small,z1]) pn.le
    _ = _ := by ring

lemma pen_strip {H M : ℕ} (pos : 1 ≤ H) (pm : 1 ≤ M) {P W : Finset ℝ²}
    (s : DistancesSeparated P) (bad : diam (P : Set ℝ²) < (P.card : ℝ)-1)
    (hk : P.card ≤ {d : ℝ | ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ d = dist p q}.ncard + H)
    (lines : ∀ A ⊆ P, Collinear ℝ (A : Set ℝ²) → 4*M*A.card < P.card)
    {u v : ℝ²} (hu : u ∈ P) (hv : v ∈ P) (uv : u ≠ v) (small : dist u v < H)
    (subW : W ⊆ P) (manyW : P.card ≤ M*W.card) (size : 1024*H^2 ≤ W.card) :
    ∃ U ⊆ W, W.card ≤ 64*H^2*U.card ∧
      ∃ A : ℝ², dist u A ≤ H ∧ ∃ X Y : ℝ² → ℝ,
        (∀ p q, dist p q^2 = (X p-X q)^2+(Y p-Y q)^2) ∧
        ∃ w : ℝ, 0 < w ∧ w^2 = 516*((H:ℝ)*M)^3*P.card ∧ ∀ p ∈ U, |Y p-Y A| ≤ w := by
  classical
  have base : 1024 ≤ W.card := le_trans
    (Nat.le_mul_of_pos_right _ (pow_pos pos 2)) size
  have subcard := card_le_card subW
  let F := (finite_spectrum P).toFinset
  have spec {x y : ℝ²} (hx : x ∈ P) (hy : y ∈ P) (neq : x ≠ y) : dist x y ∈ F := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨x,hx,y,hy,neq,rfl⟩
  let r := dist u v
  let n := (P.card : ℝ)
  let D := diam (P : Set ℝ²)
  have pr : 1 ≤ r := positive_gap s hu hv uv
  have pn : 0 < n := by unfold n; exact_mod_cast (show 0 < P.card by omega)
  have loss : D - F.card < (H : ℝ)-1 := by
    rw [Set.ncard_eq_toFinset_card _ (finite_spectrum P)] at hk
    change P.card ≤ F.card + H at hk
    have c : n ≤ F.card + (H : ℝ) := by unfold n; exact_mod_cast hk
    change D < n-1 at bad
    linarith only [bad,c]
  have bounds : ∀ x ∈ F, 1+(0:ℝ) ≤ x ∧ x ≤ D := by
    intro x hx
    rw [Set.Finite.mem_toFinset] at hx
    obtain ⟨a,ha,b,hb,neq,rfl⟩ := hx
    rw [add_zero]
    exact ⟨positive_gap s ha hb neq,dist_le_diam_of_mem P.finite_toSet.isBounded ha hb⟩
  have sep : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → 1 ≤ |x-y| := by
    intro x hx y hy neq
    rw [Set.Finite.mem_toFinset] at hx hy
    obtain ⟨a,ha,b,hb,_,rfl⟩ := hx
    obtain ⟨i,hi,j,hj,_,rfl⟩ := hy
    exact s a b i j ha hb hi hj neq
  obtain ⟨J,E,rank,mono,strict⟩ := ordered_ranks F bounds sep
  obtain ⟨A,hA,B,hB,hAB,nearA,S,subS,manyS,closer⟩ :=
    pen_orient hu hv uv subW manyW base pm lines
  obtain ⟨X,Y,metric,circ,proj⟩ := chart A B (show dist A B=r from hAB)
  obtain ⟨V,subV,manyV,side⟩ := same_side S Y
  have sub : V ⊆ P := (subV.trans subS).trans subW
  let d := fun x => dist x A
  let b := fun x => dist x B
  have rows (x) (hx : x ∈ V) :
      d x ∈ F ∧ b x ∈ F ∧ d x < b x ∧ b x-d x ≤ r := by
    obtain ⟨pd,lt⟩ := closer x (subV hx)
    refine ⟨spec (sub hx) hA (dist_pos.mp pd),spec (sub hx) hB (dist_pos.mp (pd.trans lt)),lt,?_⟩
    have h := dist_triangle x A B
    rw [hAB] at h
    unfold b d r
    linarith only [h]
  have pair (x) (hx : x ∈ V) (y) (hy : y ∈ V) (a : d x = d y) (c : b x = b y) : x=y := by
    unfold d at a
    unfold b at c
    have h := proj x
    rw [a,c] at h
    have ex : X x=X y := by linarith only [h,proj y]
    have hh := circ x
    rw [ex,a] at hh
    have ey := abs_inj (show (Y x)^2=(Y y)^2 by linarith only [hh,circ y]) (side x hx y hy)
    have zero := metric x y
    rw [ex,ey,sub_self,sub_self] at zero
    by_contra neq
    have rr : 0 < r := by linarith only [pr]
    have dd := dist_pos.mpr neq
    exact (show 0 < r^2*dist x y^2 by positivity).ne' (by simpa using zero)
  have count : (W.card:ℝ) ≤ 32*V.card := by
    exact_mod_cast (show W.card ≤ 32*V.card by omega)
  have large : 1024*(H : ℝ)^2 ≤ W.card := by exact_mod_cast size
  obtain ⟨U,inc,num,t,tt,tr,good⟩ := rank_group V d b pos small large count (J:=J) (E:=E)
    (F:=F) (fun x hx => by
      obtain ⟨a,e,f⟩ := rank x hx
      exact ⟨a,e,by linarith only [loss,f]⟩) mono strict rows pair
  refine ⟨U,(inc.trans subV).trans subS,by exact_mod_cast num,A,nearA.trans small.le,?_⟩
  have pm' : (1:ℝ) ≤ M := by exact_mod_cast pm
  have small' : r < (H:ℝ)*M := small.trans_le (le_mul_of_one_le_right (by positivity) pm')
  apply pen_band pr small' pn tt tr X Y metric circ proj
    (fun x hx y hy => side x (inc hx) y (inc hy))
  intro x hx
  have le := (bounds _ (rows x (inc hx)).1).2
  change D < n-1 at bad
  obtain ⟨low,gap⟩ := good x hx
  refine ⟨le.trans (by linarith only [bad]),(rows _ (inc hx)).2.2.2,low,?_⟩
  have mn : n ≤ (M:ℝ)*W.card := by unfold n; exact_mod_cast manyW
  have mc : (M:ℝ) ≤ (M:ℝ)^3 := by
    simpa using pow_le_pow_right₀ pm' (show 1 ≤ 3 by decide)
  change n*(b x-d x-t) ≤ 128*((H:ℝ)*M)^3
  calc
    _ ≤ ((M:ℝ)*W.card)*(b x-d x-t) := mul_le_mul_of_nonneg_right mn (sub_nonneg.mpr low)
    _ = (M:ℝ)*(W.card*(b x-d x-t)) := by ring
    _ ≤ (M:ℝ)*(128*(H:ℝ)^3) := mul_le_mul_of_nonneg_left gap (by positivity)
    _ ≤ (M:ℝ)^3*(128*(H:ℝ)^3) := mul_le_mul_of_nonneg_right mc (by positivity)
    _ = _ := by ring

theorem pencil (H M : ℕ) (ph : 1 ≤ H) (pm : 1 ≤ M) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ Z : ℕ, 1 ≤ Z → ∀ᶠ n : ℕ in Filter.atTop,
      ∀ P : Finset ℝ², P.card=n → DistancesSeparated P →
      diam (P : Set ℝ²) < (n : ℝ)-1 →
      n ≤ {d : ℝ | ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ d = dist p q}.ncard + H →
      (∀ A ⊆ P, Collinear ℝ (A : Set ℝ²) → 4*M*A.card < n) →
      ∀ p ∈ P, ∀ v : ℝ², v ≠ 0 → dist v 0 < H → p+v ∈ P →
      ∀ T ⊆ P, n ≤ M*T.card →
      ∃ U ⊆ T, n ≤ C*U.card ∧ ∀ x ∈ U, ∀ y ∈ U,
        (Z:ℝ)*|(x 0-p 0)*(y 1-p 1)-(x 1-p 1)*(y 0-p 0)| ≤ (n:ℝ)^2 := by
  classical
  refine ⟨M*(64*H^2), Nat.mul_pos pm (Nat.mul_pos (by decide) (pow_pos ph 2)), ?_⟩
  intro Z pz
  filter_upwards [Filter.eventually_ge_atTop (M*(1024*H^2)),
    Filter.eventually_ge_atTop (4*Z*H), Filter.eventually_ge_atTop (8256*(H*M)^3*Z^2)]
      with n size z1 z2
  intro P hn sep bad hk lines p hp v nv small hv T sub many
  subst n
  have st : 1024*H^2 ≤ T.card := Nat.le_of_mul_le_mul_left (size.trans many) pm
  have uv : p ≠ p+v := by simpa using nv
  have short : dist p (p+v) < H := by
    rw [dist_comm]
    simpa [dist_eq_norm] using small
  obtain ⟨U,inc,num,A,ap,X,Y,metric,w,_,ww,band⟩ :=
    pen_strip ph pm sep bad hk lines hp hv uv short sub many st
  refine ⟨U,inc,?_,?_⟩
  · rw [mul_assoc M]
    exact many.trans (Nat.mul_le_mul_left M num)
  intro x hx y hy
  have dn (a) (ha : a ∈ U) : dist a p ≤ P.card := by
    have h := dist_le_diam_of_mem P.finite_toSet.isBounded (sub (inc ha)) hp
    linarith only [h,bad]
  have pn : 0 < (P.card:ℝ) := by exact_mod_cast card_pos.mpr ⟨p,hp⟩
  exact (mul_le_mul_of_nonneg_left
    (pen_area_bound X Y metric (band x hx) (band y hy) ap (dn x hx) (dn y hy))
    (Nat.cast_nonneg Z)).trans (pen_area_small pn (by positivity)
      (by exact_mod_cast z1) (by exact_mod_cast z2) ww)

lemma bulk_det_estimate (p q x y : ℝ²) {n t : ℝ} (hn : 0 ≤ n) (ht : 0 ≤ t)
    (px : dist x p ≤ n) (qx : dist x q ≤ n)
    (dp : |(x 0-p 0)*(y 1-p 1)-(x 1-p 1)*(y 0-p 0)| ≤ t)
    (dq : |(x 0-q 0)*(y 1-q 1)-(x 1-q 1)*(y 0-q 0)| ≤ t) :
    dist x y * |(q 0-p 0)*(x 1-p 1)-(q 1-p 1)*(x 0-p 0)| ≤ 2*n*t := by
  let D := (q 0-p 0)*(x 1-p 1)-(q 1-p 1)*(x 0-p 0)
  let A := (x 0-p 0)*(y 1-p 1)-(x 1-p 1)*(y 0-p 0)
  let C := (x 0-q 0)*(y 1-q 1)-(x 1-q 1)*(y 0-q 0)
  have eq (i : Fin 2) : (x i-y i)*D=(x i-p i)*C-(x i-q i)*A := by
    unfold D A C
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> ring
  have aux (a b : ℝ) : (a*C-b*A)^2 ≤ (a^2+b^2)*(A^2+C^2) := by
    linarith only [sq_nonneg (a*A+b*C)]
  have dual (i : Fin 2) : ((x i-y i)*D)^2 ≤ ((x i-p i)^2+(x i-q i)^2)*(A^2+C^2) := by
    rw [eq]
    exact aux _ _
  have h : dist x y ^ 2 * D^2 ≤ (dist x p^2+dist x q^2)*(A^2+C^2) := by
    rw [sqdist,sqdist,sqdist]
    linarith only [dual 0,dual 1]
  have a : A^2 ≤ t^2 := (sq_le_sq.mpr (by rwa [abs_of_nonneg ht] : |A| ≤ |t|))
  have c : C^2 ≤ t^2 := (sq_le_sq.mpr (by rwa [abs_of_nonneg ht] : |C| ≤ |t|))
  have h' := h.trans (mul_le_mul
    (add_le_add (pow_le_pow_left₀ dist_nonneg px 2) (pow_le_pow_left₀ dist_nonneg qx 2))
    (add_le_add a c) (by positivity) (by positivity))
  change dist x y * |D| ≤ _
  rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow (dist x y),sq_abs]
  linarith only [h']

lemma bulk_far {P T : Finset ℝ²} (s : DistancesSeparated P) (sub : T ⊆ P)
    {a b : ℝ²} (ha : a ∈ P) (hb : b ∈ P) (ne : a ≠ b)
    {H M n : ℕ} (short : dist a b < H) (pm : 1 ≤ M)
    (many : n ≤ M*T.card) (big : 4*M*(4*H+2) ≤ n) :
    ∃ x ∈ T, ∃ y ∈ T, (n:ℝ) ≤ (↑(4*M*(4*H+2)):ℝ)*dist x y := by
  let A := 4*M*(4*H+2)
  have mp : 0 < M := pm
  have ap : 0 < (A:ℝ) := by unfold A; positivity
  have an : (A:ℝ) ≤ n := by exact_mod_cast (show A ≤ n from big)
  by_contra! h
  have z := local_growth s sub ha hb ne (R:=(n:ℝ)/A) (by positivity)
    (fun x hx y hy => (le_div_iff₀' ap).mpr (h x hx y hy).le)
  have one : 1 ≤ (n:ℝ)/A := (one_le_div ap).mpr an
  have c := z.trans (mul_le_mul
    (show (n:ℝ)/A+1 ≤ 2*((n:ℝ)/A) by linarith only [one])
    (show 4*dist a b+2 ≤ 4*(H:ℝ)+2 by linarith only [short])
    (by positivity) (by positivity))
  have mn : (n:ℝ) ≤ M*(T.card:ℝ) := by exact_mod_cast many
  have zz := mn.trans (mul_le_mul_of_nonneg_left c (Nat.cast_nonneg M))
  have eq : 2*((M:ℝ)*(2*((n:ℝ)/A)*(4*(H:ℝ)+2)))=n := by
    rw [show 2*((M:ℝ)*(2*((n:ℝ)/A)*(4*(H:ℝ)+2))) =
      (n:ℝ)/A*A by unfold A; push_cast; ring]
    exact div_mul_cancel₀ _ ap.ne'
  linarith only [zz,eq,an,ap]

lemma bulk_chart (p q : ℝ²) (h : 0 < dist p q) {T : Finset ℝ²} {Z n : ℕ}
    (thin : ∀ x ∈ T, 2*(Z:ℝ)*|(q 0-p 0)*(x 1-p 1)-(q 1-p 1)*(x 0-p 0)| ≤ n*dist p q) :
    ∃ X Y : ℝ² → ℝ, (∀ x y, dist x y^2=(X x-X y)^2+(Y x-Y y)^2) ∧
      ∀ x ∈ T, ∀ y ∈ T, (Z:ℝ)*|Y x-Y y| ≤ (n:ℝ) := by
  let U := fun x : ℝ² => (q 0-p 0)*(x 0-p 0)+(q 1-p 1)*(x 1-p 1)
  let V := fun x : ℝ² => (q 0-p 0)*(x 1-p 1)-(q 1-p 1)*(x 0-p 0)
  refine ⟨fun x => U x/dist p q,fun x => V x/dist p q,?_,?_⟩
  · intro x y
    rw [← sub_div,← sub_div,div_pow,div_pow,← add_div,eq_div_iff (by positivity),sqdist,sqdist]
    unfold U V
    ring
  intro x hx y hy
  rw [← sub_div,abs_div,abs_of_pos h,← mul_div_assoc,div_le_iff₀ h]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_sub _ _) (Nat.cast_nonneg Z))
  have hx' : 2*(Z:ℝ)*|V x| ≤ n*dist p q := thin x hx
  have hy' : 2*(Z:ℝ)*|V y| ≤ n*dist p q := thin y hy
  linarith only [hx',hy']

lemma bulk_two_pencils (p q x y : ℝ²) {n A B Z : ℕ}
    (pn : 0 < n) (pa : 0 < A) (pb : 0 < B) (pz : 0 < Z)
    (px : dist x p ≤ n) (qx : dist x q ≤ n)
    (far : (n:ℝ) ≤ A*dist p q) (far' : (n:ℝ) ≤ B*dist x y)
    (dp : (↑(4*A*B*Z):ℝ)*|(x 0-p 0)*(y 1-p 1)-(x 1-p 1)*(y 0-p 0)| ≤ (n:ℝ)^2)
    (dq : (↑(4*A*B*Z):ℝ)*|(x 0-q 0)*(y 1-q 1)-(x 1-q 1)*(y 0-q 0)| ≤ (n:ℝ)^2) :
    2*(Z:ℝ)*|(q 0-p 0)*(x 1-p 1)-(q 1-p 1)*(x 0-p 0)| ≤ n*dist p q := by
  let L := (↑(4*A*B*Z):ℝ)
  have pl : 0 < L := by unfold L; positivity
  let t := (n:ℝ)^2/L
  let D := |(q 0-p 0)*(x 1-p 1)-(q 1-p 1)*(x 0-p 0)|
  have pt : 0 ≤ t := by unfold t; positivity
  have det : dist x y*D ≤ 2*(n:ℝ)*t :=
    bulk_det_estimate p q x y (Nat.cast_nonneg n) pt px qx
      ((le_div_iff₀' pl).mpr dp) ((le_div_iff₀' pl).mpr dq)
  have bound : D ≤ 2*B*t := by
    apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) by positivity)
    have aux := mul_le_mul_of_nonneg_right far' (show 0 ≤ D from abs_nonneg _)
    linarith only [aux,mul_le_mul_of_nonneg_left det (Nat.cast_nonneg B)]
  apply le_of_mul_le_mul_left _ (show 0 < (A:ℝ) by positivity)
  calc
    _ ≤ (A:ℝ)*(2*Z*(2*B*t)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left bound (by positivity)) (by positivity)
    _ = L*t := by unfold L; push_cast; ring
    _ = (n:ℝ)^2 := mul_div_cancel₀ _ pl.ne'
    _ ≤ (A:ℝ)*(n*dist p q) := by
      linarith only [mul_le_mul_of_nonneg_left far (Nat.cast_nonneg n)]

theorem pencil_bulk (H Z : ℕ) (ph : 1 ≤ H) (pz : 1 ≤ Z)
    (pencil : ∀ (H M : ℕ), 1 ≤ H → 1 ≤ M →
    ∃ C : ℕ, 1 ≤ C ∧ ∀ Z : ℕ, 1 ≤ Z → ∀ᶠ n : ℕ in Filter.atTop,
      ∀ P : Finset ℝ², P.card=n → DistancesSeparated P →
      diam (P : Set ℝ²) < (n : ℝ)-1 →
      n ≤ {d : ℝ | ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ d = dist p q}.ncard + H →
      (∀ A ⊆ P, Collinear ℝ (A : Set ℝ²) → 4*M*A.card < n) →
      ∀ p ∈ P, ∀ v : ℝ², v ≠ 0 → dist v 0 < H → p+v ∈ P →
      ∀ T ⊆ P, n ≤ M*T.card →
      ∃ U ⊆ T, n ≤ C*U.card ∧ ∀ x ∈ U, ∀ y ∈ U,
        (Z:ℝ)*|(x 0-p 0)*(y 1-p 1)-(x 1-p 1)*(y 0-p 0)| ≤ (n:ℝ)^2) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∀ P : Finset ℝ², P.card=n → DistancesSeparated P →
      diam (P : Set ℝ²) < (n : ℝ)-1 →
      n ≤ {d : ℝ | ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ d = dist p q}.ncard + H →
      (∀ A ⊆ P, Collinear ℝ (A : Set ℝ²) → c*A.card < n) →
      ∀ v : ℝ², v ≠ 0 → dist v 0 < H →
      ∀ S ⊆ P, n ≤ H*S.card → (∀ p ∈ S, p+v ∈ P) →
      ∃ X Y : ℝ² → ℝ, (∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2) ∧
      ∃ T ⊆ P, Z*(n-T.card) ≤ n ∧
        ∀ x ∈ T, ∀ y ∈ T, (Z:ℝ)*|Y x-Y y| ≤ (n:ℝ) := by
  classical
  obtain ⟨C,pc,first⟩ := pencil H Z ph pz
  obtain ⟨E,pe,second⟩ := pencil H C ph pc
  let A := 4*H*(4*H+2)
  let B := 4*E*(4*H+2)
  let L := 4*A*B*Z
  have ph' : 0 < H := ph
  have pe' : 0 < E := pe
  have pz' : 0 < Z := pz
  have pa : 0 < A := by unfold A; positivity
  have pb : 0 < B := by unfold B; positivity
  have pl : 0 < L := by unfold L; positivity
  refine ⟨max (4*Z) (4*C),le_trans (show 1 ≤ 4*Z by omega) (le_max_left _ _),?_⟩
  filter_upwards [first L pl,second L pl,Filter.eventually_ge_atTop A,
    Filter.eventually_ge_atTop B] with n f g na nb
  intro P eq s bad gap line v nv short S sp many hit
  have pn : 0 < n := pa.trans_le na
  have ps : S.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (pn.trans_le many))
  obtain ⟨a,ha⟩ := ps
  have ne : a ≠ a+v := by simpa using nv
  have av : dist a (a+v) < H := by
    rw [dist_comm, dist_eq_norm,add_sub_cancel_left,← dist_zero_right]
    exact short
  obtain ⟨p,hp,q,hq,far⟩ := bulk_far s sp (sp ha) (hit a ha) ne av ph many na
  change (n:ℝ) ≤ (A:ℝ)*dist p q at far
  have ppq : 0 < dist p q := pos_of_mul_pos_right
    ((show 0 < (n:ℝ) by positivity).trans_le far) (Nat.cast_nonneg _)
  let R := fun x : ℝ² => 2*(Z:ℝ)*|(q 0-p 0)*(x 1-p 1)-(q 1-p 1)*(x 0-p 0)| ≤ n*dist p q
  let T := P.filter R
  obtain ⟨X,Y,xy,wd⟩ := bulk_chart p q ppq (T:=T) (Z:=Z) (n:=n)
    (fun x hx => (mem_filter.mp hx).2)
  refine ⟨X,Y,xy,T,filter_subset _ _,?_,wd⟩
  by_contra! small
  have inc : P \ T ⊆ P := sdiff_subset
  have count : n ≤ Z*(P \ T).card := by
    rw [card_sdiff_of_subset (show T ⊆ P from filter_subset _ _),eq]
    exact small.le
  obtain ⟨U,sub,cu,du⟩ := f P eq s bad gap (fun W hW col => lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (le_max_left _ _)) (line W hW col)) p (sp hp) v nv short
      (hit p hp) (P \ T) inc count
  obtain ⟨V,sub',cv,dv⟩ := g P eq s bad gap (fun W hW col => lt_of_le_of_lt
    (Nat.mul_le_mul_right _ (le_max_right _ _)) (line W hW col)) q (sp hq) v nv short
      (hit q hq) U (sub.trans inc) cu
  have vp := sub'.trans (sub.trans inc)
  obtain ⟨x,hx,y,hy,separated⟩ := bulk_far s vp (sp ha) (hit a ha) ne av pe cv nb
  have upper (z) (hz : z ∈ P) : dist x z ≤ n :=
    (dist_le_diam_of_mem P.finite_toSet.isBounded (vp hx) hz).trans
      (by linarith only [bad])
  have close : R x := bulk_two_pencils p q x y pn pa pb pz'
    (upper p (sp hp)) (upper q (sp hq)) far separated
    (du x (sub' hx) y (sub' hy)) (dv x hx y hy)
  exact (mem_sdiff.mp (sub (sub' hx))).2 (mem_filter.mpr ⟨vp hx,close⟩)

/-- A fixed positive density of copies of a bounded segment rules out
concentration of all but a sufficiently small fraction in a thin strip.
The width and the exceptional fraction are both linear in the size. -/
theorem strip_exclusion (H : ℕ) (ph : 1 ≤ H) :
    ∃ Z : ℕ, 1 ≤ Z ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∀ P : Finset ℝ², P.card=n → DistancesSeparated P →
      diam (P : Set ℝ²) < (n : ℝ)-1 →
      ∀ v : ℝ², v ≠ 0 → dist v 0 < H →
      ∀ S ⊆ P, n ≤ H*S.card → (∀ p ∈ S, p+v ∈ P) →
      ∀ X Y : ℝ² → ℝ, (∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2) →
      ∀ T ⊆ P, Z*(n-T.card) ≤ n →
        (∀ x ∈ T, ∀ y ∈ T, (Z:ℝ)*|Y x-Y y| ≤ (n:ℝ)) → False := by
  classical
  obtain ⟨G,pg,fib⟩ := fiber_constants H ph
  let k := 10000000000*H^2
  let J := 1000000*k*H
  let d := 4*H*J
  let c := 8*d+64*G^2*d^2+200*G*d*k*J
  have pk : 0 < k := by unfold k; positivity
  have pj : 0 < J := by unfold J; positivity
  have pd : 0 < d := by unfold d; positivity
  have pc : 0 < c := by unfold c; positivity
  have jump : 32*d < k^2 := by
    unfold d J k
    linarith only [show 0 < H^4 by positivity]
  refine ⟨1000*H*J,show 0 < 1000*H*J by positivity,?_⟩
  filter_upwards [LineOnly.positive_proportion c pc,Filter.eventually_ge_atTop (8*d),
    Filter.eventually_ge_atTop (J*(1000*H^2)),Filter.eventually_ge_atTop J]
    with n line nd nH nj
  intro P eq s bad v nv short S sp many hit X Y xy T inc mass width
  subst n
  obtain ⟨dif,cols⟩ := fib P s bad v nv short S sp many hit
  let b := P.card/J+1
  have pb : 1 ≤ b := Nat.succ_pos _
  have size : P.card ≤ J*b := (Nat.lt_mul_div_succ P.card pj).le
  have big : 100000*k*H*b ≤ P.card := by
    have a : J*b ≤ 2*P.card := by
      unfold b
      linarith only [nj,Nat.mul_div_le P.card J]
    unfold J at a
    linarith only [a,Nat.zero_le P.card]
  have pad : 1000*H^2 ≤ b :=
    Nat.le_of_mul_le_mul_left (nH.trans size) pj
  have pn := (show 0 < 8*d by positivity).trans_le nd
  let m := (P.card-1)/c
  have limit : c*m < P.card := by
    have : c*m ≤ P.card-1 := Nat.mul_div_le _ _
    omega
  have lines (A) (ha : A ⊆ P) (cl : Collinear ℝ (A : Set ℝ²)) : A.card ≤ m := by
    apply (Nat.le_div_iff_mul_le pc).mpr
    rw [mul_comm]
    have := line P rfl s bad A ha cl
    omega
  exact strip_conflict s bad sp inc nv hit ph pj pk pb many short.le dif cols lines limit jump nd
    size big pad X Y xy mass width

/-- The sharp bound for every fixed upper bound on the distance-count deficit. -/
theorem bounded_deficit (h : ℕ) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ P : Finset ℝ², P.card=n → DistancesSeparated P →
      n ≤ {d : ℝ | ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ d = dist p q}.ncard + h+1 →
      diam (P : Set ℝ²) ≥ (n : ℝ)-1 := by
  classical
  obtain ⟨B,pb,rich⟩ := fixed_deficit (h+1) (by omega)
  obtain ⟨H,hu⟩ := exists_nat_gt (max B ((h:ℝ)+1))
  obtain ⟨less,lt⟩ := max_lt_iff.mp hu
  have hb : h+1 < H := by exact_mod_cast lt
  have ph : 1 ≤ H := by omega
  obtain ⟨Z,pz,impossible⟩ := strip_exclusion H ph
  obtain ⟨c,pc,concentrate⟩ := pencil_bulk H Z ph pz pencil
  filter_upwards [rich,impossible,concentrate,LineOnly.positive_proportion c pc]
    with n seg clash band lines
  intro P eq s gap
  by_contra! bad
  obtain ⟨v,nv,short,many⟩ := seg P eq s bad (by omega)
  let S := P.filter (fun z => z+v ∈ P)
  have sp : S ⊆ P := filter_subset _ _
  have hit (x) (hx : x ∈ S) := (mem_filter.mp hx).2
  have len := short.trans_lt less
  have ct : n ≤ H*S.card := by
    have d : (n:ℝ) ≤ H*(S.card:ℝ) :=
      many.trans (mul_le_mul_of_nonneg_right less.le (Nat.cast_nonneg _))
    exact_mod_cast d
  obtain ⟨X,Y,xy,T,inc,mass,width⟩ := band P eq s bad (by omega)
    (lines P eq s bad) v nv len S sp ct hit
  exact clash P eq s bad v nv len S sp ct hit X Y xy T inc mass width

lemma row_pair_close {P : Finset ℝ²} (s : DistancesSeparated P)
    {X Y : ℝ² → ℝ} (xy : ∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2)
    {p q w : ℝ²} (hp : p ∈ P) (hq : q ∈ P) (hw : w ∈ P)
    {H : ℝ} (ph : 0 ≤ H) (height : |Y p-Y q| ≤ H) (lo : X p ≤ X q) (hi : X q < X p+1)
    (row : Y w=Y p) (far : X p+H^2+2 ≤ X w) :
    (X w-X p)^2=(X w-X q)^2+(Y p-Y q)^2 := by
  have step : H^2+1 < X w-X q := by linarith only [far,hi]
  have wd : 0 ≤ X w-X q := by linarith only [step,pow_nonneg ph 2]
  have eq : dist w p=X w-X p := by
    apply (sq_eq_sq₀ dist_nonneg (by linarith only [lo,wd] : 0 ≤ X w-X p)).mp
    rw [xy,row,sub_self]
    ring
  have bound := xy w q
  rw [row] at bound
  have near : X w-X q ≤ dist w q := by
    rw [←sq_le_sq₀ wd dist_nonneg]
    linarith only [bound,sq_nonneg (Y p-Y q)]
  have up : dist w q < X w-X q+1 := by
    have y := pow_le_pow_left₀ (abs_nonneg _) height 2
    rw [sq_abs] at y
    rw [←sq_lt_sq₀ dist_nonneg (by linarith only [wd] : 0 ≤ X w-X q+1)]
    linarith only [bound,step,y,wd]
  have e : dist w p=dist w q := by
    by_contra ne
    exact (s w p w q hw hp hw hq ne).not_gt
      (abs_lt.mpr (by constructor <;> linarith only [eq,up,near,lo,hi]))
  rw [←eq,e]
  exact bound

lemma row_pair {P : Finset ℝ²} (s : DistancesSeparated P)
    {X Y : ℝ² → ℝ} (xy : ∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2)
    {H : ℝ} (ph : 0 ≤ H) {p q : ℝ²} (hp : p ∈ P) (hq : q ∈ P) (ne : p ≠ q)
    (lo : X p ≤ X q) (hi : X q < X p+1) (height : |Y p-Y q| ≤ H)
    (good : 1 < (P.filter (fun x => Y x=Y p ∧ X p+H^2+2 ≤ X x)).card) : False
    := by
  obtain ⟨x,hx,z,hz,xz⟩ := one_lt_card.mp good
  obtain ⟨px,yx,fx⟩ := mem_filter.mp hx
  obtain ⟨pz,yz,fz⟩ := mem_filter.mp hz
  have a := row_pair_close s xy hp hq px ph height lo hi yx fx
  have b := row_pair_close s xy hp hq pz ph height lo hi yz fz
  have xz' : X x-X z ≠ 0 := by
    intro e
    apply xz
    have d := xy x z
    rw [yx,yz,e] at d
    exact dist_eq_zero.mp (sq_eq_zero_iff.mp (by linarith only [d]))
  have e : (X x-X z)*(X q-X p)=0 := by
    linear_combination (a-b)/2
  have t := (mul_eq_zero.mp e).resolve_left xz'
  have yp : (Y p-Y q)^2=0 := by
    rw [sub_eq_zero.mp t] at a
    linarith only [a]
  apply ne
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [xy,yp,sub_eq_zero.mp t]
  ring

lemma row_bad {P : Finset ℝ²} (s : DistancesSeparated P)
    {X Y : ℝ² → ℝ} (xy : ∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2)
    {H : ℝ} (ph : 0 ≤ H) {m : ℕ} (rows : (P.image Y).card ≤ m) :
    ((P.filter (fun p => ¬1 < (P.filter (fun x => Y x=Y p ∧ X p+H^2+2 ≤ X x)).card)).card : ℝ)
      ≤ (m:ℝ)*(H^2+4) := by
  classical
  let B := P.filter (fun p => ¬1 < (P.filter (fun x => Y x=Y p ∧ X p+H^2+2 ≤ X x)).card)
  have sub : B ⊆ P := filter_subset _ _
  change (B.card:ℝ) ≤ _
  let R := fun y => B.filter (fun p => Y p = y)
  have single (y : ℝ) : ((R y).card:ℝ) ≤ H^2+4 := by
    rcases (R y).eq_empty_or_nonempty with e|ne
    · rw [e,card_empty,Nat.cast_zero]; positivity
    obtain ⟨a,ha,mn⟩ := (R y).exists_min_image X ne
    let far := fun p => X a+H^2+2 ≤ X p
    let F := (R y).filter far
    let N := (R y).filter (fun p => ¬far p)
    have total : F.card+N.card = (R y).card := card_filter_add_card_filter_not far
    have near : 1*(N.card:ℝ) ≤ (X a+H^2+2)-X a+1 := by
      refine interval N X one_pos ?_ _ _ (by linarith [sq_nonneg H]) ?_
      · intro p hp q hq neq
        obtain ⟨bp,py⟩ := mem_filter.mp (show p ∈ B.filter (fun p => Y p = y) from (mem_filter.mp hp).1)
        obtain ⟨bq,qy⟩ := mem_filter.mp (show q ∈ B.filter (fun p => Y p = y) from (mem_filter.mp hq).1)
        have d := xy p q
        rw [py,qy,sub_self] at d
        have eq : |X p-X q| = dist p q := by
          rw [←sq_eq_sq₀ (abs_nonneg _) dist_nonneg,sq_abs,d]
          ring
        rw [eq]
        exact positive_gap s (sub bp) (sub bq) neq
      · intro p hp
        exact ⟨mn p (mem_filter.mp hp).1,(lt_of_not_ge (mem_filter.mp hp).2).le⟩
    have bound : F.card ≤ 1 := by
      obtain ⟨ba,ay⟩ := mem_filter.mp (show a ∈ B.filter (fun p => Y p = y) from ha)
      refine le_trans (card_le_card ?_) (le_of_not_gt (mem_filter.mp ba).2)
      intro p hp
      obtain ⟨ry,fp⟩ := mem_filter.mp hp
      obtain ⟨bp,py⟩ := mem_filter.mp (show p ∈ B.filter (fun p => Y p = y) from ry)
      exact mem_filter.mpr ⟨sub bp,py.trans ay.symm,fp⟩
    rw [←total,Nat.cast_add]
    have b : (F.card:ℝ) ≤ 1 := by exact_mod_cast bound
    linarith only [near,b]
  have sumB : B.card = ∑ y ∈ P.image Y, (R y).card :=
    card_eq_sum_card_fiberwise (f:=Y) (s:=B) (t:=P.image Y) (fun p hp => mem_image_of_mem Y (sub hp))
  rw [sumB,Nat.cast_sum]
  calc
    _ ≤ ∑ _y ∈ P.image Y, (H^2+4) := sum_le_sum (fun y _ => single y)
    _ = ((P.image Y).card:ℝ)*(H^2+4) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr rows) (by positivity)

lemma row_clean_slice {A : Finset ℝ²} (s : DistancesSeparated A)
    {X Y : ℝ² → ℝ} (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    {m : ℕ} (pm : 1 ≤ m) (rows : (A.image Y).card ≤ m)
    (gap : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → X p ≤ X q → X q < X p+1 →
      2*(4*(m:ℝ))^2+1 < |Y p-Y q|)
    {p : ℝ²} (hp : p ∈ A) (lo : ∀ q ∈ A, X p ≤ X q) :
    ∃ L : ℝ, 0 < L ∧ ((A.filter (fun z => X z < X p+L)).card:ℝ) ≤ L ∧
      (A.filter (fun z => X z < X p+L)).card ≤ 2*m := by
  classical
  have pm' : 1 ≤ (m:ℝ) := by exact_mod_cast pm
  by_cases good : ∀ q ∈ A, X q < X p+1 → q = p
  · have few : (A.filter (fun z => X z < X p+1)).card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      exact (good x (mem_filter.mp hx).1 (mem_filter.mp hx).2).trans
        (good y (mem_filter.mp hy).1 (mem_filter.mp hy).2).symm
    exact ⟨1,one_pos,by exact_mod_cast few,by omega⟩
  push Not at good
  obtain ⟨q,hq,small,ne⟩ := good
  let L := 4*(m:ℝ)
  let T := A.filter (fun z => X z < X p+L)
  have sub : T ⊆ A := filter_subset _ _
  have st : DistancesSeparated T := fun a b c d ha hb hc hd =>
    s a b c d (sub ha) (sub hb) (sub hc) (sub hd)
  have pl : 0 < L := by unfold L; linarith only [pm']
  have ip : p ∈ T := mem_filter.mpr ⟨hp,lt_add_of_pos_right _ pl⟩
  have iq : q ∈ T := mem_filter.mpr ⟨hq,by unfold L; linarith only [small,pm']⟩
  have high := (gap p hp q hq ne.symm (lo q hq) small).le
  have bound : T.card ≤ 2*m := by
    apply le_trans (LineOnly.sparse_slab st xy pl.le _ ip iq high)
      (Nat.mul_le_mul_left 2 ((card_le_card (image_mono (f:=Y) sub)).trans rows))
    intro x hx y hy
    obtain ⟨xa,xl⟩ := mem_filter.mp hx
    obtain ⟨ya,yl⟩ := mem_filter.mp hy
    apply abs_le.mpr
    constructor <;> linarith only [xl,yl,lo x xa,lo y ya]
  have count : (T.card:ℝ) ≤ 2*m := by exact_mod_cast bound
  refine ⟨L,pl,?_,bound⟩
  change (T.card:ℝ) ≤ L
  unfold L
  linarith only [count,pm']

lemma row_clean {P : Finset ℝ²} (s : DistancesSeparated P)
    {X Y : ℝ² → ℝ} (xy : ∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2)
    {m : ℕ} (pm : 1 ≤ m) (rows : (P.image Y).card ≤ m)
    (gap : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → X p ≤ X q → X q < X p+1 →
      2*(4*(m:ℝ))^2+1 < |Y p-Y q|)
    {l u : ℝ} (le : l ≤ u) (xs : ∀ p ∈ P, l ≤ X p ∧ X p ≤ u) :
    (P.card : ℝ) ≤ u-l+2*m := by
  classical
  have bound (A : Finset ℝ²) (sub : A ⊆ P) (a : ℝ) (au : a ≤ u)
      (span : ∀ p ∈ A, a ≤ X p ∧ X p ≤ u) : (A.card:ℝ) ≤ u-a+2*m := by
    induction A using Finset.strongInductionOn generalizing a with
    | _ A ih =>
      by_cases few : A.card ≤ 2*m
      · have c : (A.card:ℝ) ≤ 2*m := by exact_mod_cast few
        linarith only [au,c]
      obtain ⟨p,hp,lo⟩ := A.exists_min_image X (card_pos.mp (by omega))
      have sa : DistancesSeparated A := fun i j t d hi hj ht hd =>
        s i j t d (sub hi) (sub hj) (sub ht) (sub hd)
      obtain ⟨L,pl,cardL,size⟩ := row_clean_slice sa xy pm
        ((card_le_card (image_mono (f:=Y) sub)).trans rows)
        (fun x hx y hy => gap x (sub hx) y (sub hy)) hp lo
      let T := A.filter (fun z => X z < X p+L)
      let B := A.filter (fun z => ¬ X z < X p+L)
      have sum : T.card+B.card=A.card := card_filter_add_card_filter_not (fun z => X z < X p+L)
      have strict : B ⊂ A := ⟨filter_subset _ _,fun rev =>
        (mem_filter.mp (rev hp)).2 (lt_add_of_pos_right _ pl)⟩
      have inB (z) (hz : z ∈ B) : X p+L ≤ X z ∧ X z ≤ u :=
        ⟨not_lt.mp (mem_filter.mp hz).2,(span z (strict.1 hz)).2⟩
      change T.card ≤ 2*m at size
      obtain ⟨z,hz⟩ := card_pos.mp (show 0 < B.card by omega)
      have right := ih B strict (strict.1.trans sub) (X p+L)
        ((inB z hz).1.trans (inB z hz).2) inB
      have total : (T.card:ℝ)+B.card=A.card := by exact_mod_cast sum
      change (T.card:ℝ) ≤ L at cardL
      linarith only [right,total,cardL,(span p hp).1]
  exact bound P (Subset.refl P) l le xs

lemma row_occupancy {P : Finset ℝ²} (s : DistancesSeparated P)
    {X Y : ℝ² → ℝ} (xy : ∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2)
    {m : ℕ} (pm : 1 ≤ m) (rows : (P.image Y).card ≤ m)
    {l u : ℝ} (le : l ≤ u) (xs : ∀ p ∈ P, l ≤ X p ∧ X p ≤ u) :
    (P.card:ℝ) ≤ u-l+m*((2*(4*(m:ℝ))^2+1)^2+6) := by
  classical
  let H := 2*(4*(m:ℝ))^2+1
  have ph : 0 ≤ H := by unfold H; positivity
  let keep := fun p => 1 < (P.filter (fun x => Y x=Y p ∧ X p+H^2+2 ≤ X x)).card
  let A := P.filter keep
  have sub : A ⊆ P := filter_subset _ _
  have sy : DistancesSeparated A := fun p q r t hp hq hr ht =>
    s p q r t (sub hp) (sub hq) (sub hr) (sub ht)
  have few := (card_le_card (image_mono (f:=Y) sub)).trans rows
  have a : (A.card:ℝ) ≤ u-l+2*m := by
    apply row_clean sy xy pm few _ le (fun p hp => xs p (sub hp))
    intro p hp q hq ne lo hi
    exact lt_of_not_ge (fun height => row_pair s xy ph (sub hp) (sub hq)
      ne lo hi height (mem_filter.mp hp).2)
  have cnt : (A.card:ℝ)+(P.filter (fun x => ¬keep x)).card = P.card := by
    exact_mod_cast card_filter_add_card_filter_not (s:=P) keep
  have b : ((P.filter (fun x => ¬keep x)).card:ℝ) ≤ m*(H^2+4) := row_bad s xy ph rows
  change _ ≤ u-l+m*(H^2+6)
  linarith only [cnt,b,a]

lemma row_polynomial {P : Finset ℝ²} (s : DistancesSeparated P)
    {X Y : ℝ² → ℝ} (xy : ∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2)
    {m : ℕ} (pm : 1 ≤ m) (rows : (P.image Y).card ≤ m)
    (num : 2*m+1 ≤ P.card) (large : 1024 ≤ (P.card:ℝ))
    {K : ℝ} (pk : (m:ℝ)*((2*(4*(m:ℝ))^2+1)^2+6) ≤ K)
    (thin : ((m:ℝ)*(2*(2*((2*m+1 : ℕ) : ℝ)*(2*K))^2+1))^2*4096 ≤ P.card) :
    diam (P : Set ℝ²) ≥ (P.card:ℝ)-1 := by
  classical
  by_contra! bad
  obtain ⟨z,hz,lo⟩ := P.exists_min_image X (card_pos.mp (by omega))
  let D := diam (P : Set ℝ²)
  have span (p) (hp : p ∈ P) : X z ≤ X p ∧ X p ≤ X z+D := by
    have d : dist p z ≤ D := dist_le_diam_of_mem P.finite_toSet.isBounded hp hz
    have u : |X p-X z| ≤ dist p z := by
      rw [← sq_le_sq₀ (abs_nonneg _) dist_nonneg,sq_abs,xy]
      exact le_add_of_nonneg_right (sq_nonneg _)
    exact ⟨lo p hp,by linarith only [(abs_le.mp u).2,d]⟩
  have pos : 0 ≤ K := le_trans (by positivity) pk
  have chain := LineOnly.split_interval P X pos span (fun A ha a b h r => by
    have sa : DistancesSeparated A := fun i j t d hi hj ht hd =>
      s i j t d (ha.1 hi) (ha.1 hj) (ha.1 ht) (ha.1 hd)
    have f := row_occupancy sa xy pm ((card_le_card (image_mono (f:=Y) ha.1)).trans rows) h r
    exact f.trans (add_le_add_right pk _)) (by unfold D; linarith only [bad])
  have w := LineOnly.row_width s xy rows num pos chain
  have ub := LineOnly.flat_span s xy (by positivity) w (le_add_of_nonneg_right diam_nonneg)
    span large thin
  exact bad.not_ge ub.1

lemma row_scale {c : ℝ} (hc : 10^20 ≤ c) :
    let m := 4*(2*c)^2
    let K := c^12
    32*(2*c)^2*(1+(32*(2*c)^2)^2) ≤ c^100 ∧
    2*m+1 ≤ c^100 ∧ m*((2*(4*m)^2+1)^2+6) ≤ K ∧
    (m*(2*(2*(2*m+1)*(2*K))^2+1))^2*4096 ≤ c^100 := by
  dsimp only
  have h : 1 ≤ c := by linarith only [hc]
  have pw (a b : ℕ) (ab : a ≤ b) : c^a ≤ c^b := pow_le_pow_right₀ h ab
  have q (a b : ℕ) (e : b=a+1) : 10^20*c^a ≤ c^b := by
    rw [e]
    rw [pow_succ,mul_comm]
    exact mul_le_mul_of_nonneg_left hc (pow_nonneg (by linarith only [h]) _)
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [pw 2 6 (by decide),q 6 7 rfl,pw 7 100 (by decide),one_le_pow₀ (n:=6) h]
  · linarith only [q 2 3 rfl,pw 3 100 (by decide),one_le_pow₀ (n:=2) h]
  · linarith only [pw 2 10 (by decide),pw 6 10 (by decide),q 10 11 rfl,pw 11 12 (by decide),
      one_le_pow₀ (n:=10) h]
  · linarith only [pw 4 60 (by decide),pw 28 60 (by decide),pw 30 60 (by decide),
      pw 32 60 (by decide),pw 52 60 (by decide),pw 54 60 (by decide),
      pw 56 60 (by decide),pw 58 60 (by decide),q 60 61 rfl,pw 61 100 (by decide),
      one_le_pow₀ (n:=60) h]

/-- Polynomial line exclusion. A counterexample with c^100 ≤ n and c ≥ 10^20
has strictly fewer than n/c points on any one line. -/
theorem power_lines {c : ℕ} (hc : 10^20 ≤ c) {P : Finset ℝ²} (s : DistancesSeparated P)
    (size : c^100 ≤ P.card) (bad : diam (P : Set ℝ²) < (P.card:ℝ)-1)
    (S : Finset ℝ²) (sub : S ⊆ P) (col : Collinear ℝ (S : Set ℝ²)) :
    c*S.card < P.card := by
  classical
  have h : (10:ℝ)^20 ≤ c := by exact_mod_cast hc
  have h1 : (1:ℝ) ≤ c := by linarith only [h]
  have cl : (c:ℝ)^100 ≤ P.card := by exact_mod_cast size
  have cn : (c:ℝ) < P.card := by
    have d : (c:ℝ)^2 ≤ (c:ℝ)^100 := pow_le_pow_right₀ h1 (by decide)
    nlinarith only [d,cl,h,h1]
  have pn : 0 < (P.card:ℝ) := by linarith
  obtain ⟨sz,mn,kb,thin⟩ := row_scale h
  by_contra! big
  have ns : 1 < S.card := by
    by_contra! g
    have lim : P.card ≤ c := big.trans (by simpa using Nat.mul_le_mul_left c g)
    exact cn.not_ge (Nat.cast_le.mpr lim)
  obtain ⟨X,Y,xy,line⟩ := LineOnly.row_frame col ns
  have b : (P.card:ℝ) ≤ (c:ℝ)*S.card := by exact_mod_cast big
  have n := LineOnly.rich_rows s sub xy line (show (1:ℝ) ≤ 2*c by linarith)
    pn (sz.trans cl) (by linarith only [b]) bad
  let m := 4*(2*c)^2
  have pm : 1 ≤ m := by
    have : 0 < c := by omega
    change 0 < 4*(2*c)^2
    positivity
  have few : (P.image Y).card ≤ m := by unfold m; exact_mod_cast n
  have num : 2*m+1 ≤ P.card := by unfold m; exact_mod_cast mn.trans cl
  have pl : 1024 ≤ (P.card:ℝ) := by linarith only [h,cn]
  apply bad.not_ge
  apply row_polynomial s xy pm few num pl (K:=(c:ℝ)^12)
  · unfold m
    push_cast
    exact kb
  · unfold m
    push_cast
    exact thin.trans cl

lemma powp_mul {H i j x y : ℕ} (u : x ≤ H^i) (v : y ≤ H^j) : x*y ≤ H^(i+j) := by
  rw [pow_add]
  exact Nat.mul_le_mul u v

lemma powp_pow {H i x : ℕ} (u : x ≤ H^i) (j : ℕ) : x^j ≤ H^(i*j) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left u j

lemma powp_pencil {H M Z n : ℕ} (base : 8256 ≤ H) (pm : 1 ≤ M)
    (ms : M ≤ H^13) (zs : Z ≤ H^40) (big : H^1000 ≤ n) :
      ∀ P : Finset ℝ², P.card=n → DistancesSeparated P →
      diam (P : Set ℝ²) < (n : ℝ)-1 →
      n ≤ {d : ℝ | ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ d = dist p q}.ncard + H →
      (∀ A ⊆ P, Collinear ℝ (A : Set ℝ²) → H^20*A.card < n) →
      ∀ p ∈ P, ∀ v : ℝ², v ≠ 0 → dist v 0 < H → p+v ∈ P →
      ∀ T ⊆ P, n ≤ M*T.card →
      ∃ U ⊆ T, n ≤ (M*(64*H^2))*U.card ∧ ∀ x ∈ U, ∀ y ∈ U,
        (Z:ℝ)*|(x 0-p 0)*(y 1-p 1)-(x 1-p 1)*(y 0-p 0)| ≤ (n:ℝ)^2 := by
  classical
  have ph : 1 ≤ H := by omega
  have ho : H ≤ H^1 := by rw [pow_one]
  have sm (a : ℕ) (h : a ≤ 8256) : a ≤ H^1 := ((h.trans base).trans ho)
  have size : M*(1024*H^2) ≤ n :=
    (powp_mul ms (powp_mul (sm 1024 (by decide)) (le_refl (H^2)))).trans
      ((Nat.pow_le_pow_right ph (by decide : 16 ≤ 1000)).trans big)
  have z1 : 4*Z*H ≤ n :=
    (powp_mul (powp_mul (sm 4 (by decide)) zs) ho).trans
      ((Nat.pow_le_pow_right ph (by decide : 42 ≤ 1000)).trans big)
  have z2 : 8256*(H*M)^3*Z^2 ≤ n :=
    (powp_mul (powp_mul (sm 8256 le_rfl) (powp_pow (powp_mul ho ms) 3)) (powp_pow zs 2)).trans
      ((Nat.pow_le_pow_right ph (by decide : 123 ≤ 1000)).trans big)
  have smallM : 4*M ≤ H^20 := (powp_mul (sm 4 (by decide)) ms).trans
    (Nat.pow_le_pow_right ph (by decide : 14 ≤ 20))
  intro P hn sep bad hk lines p hp v nv small hv T sub many
  subst n
  have st : 1024*H^2 ≤ T.card := Nat.le_of_mul_le_mul_left (size.trans many) pm
  have uv : p ≠ p+v := by simpa using nv
  have short : dist p (p+v) < H := by
    rw [dist_comm]
    simpa [dist_eq_norm] using small
  obtain ⟨U,inc,num,A,ap,X,Y,metric,w,_,ww,band⟩ :=
    pen_strip ph pm sep bad hk (fun A hA cl =>
      lt_of_le_of_lt (Nat.mul_le_mul_right _ smallM) (lines A hA cl)) hp hv uv short sub many st
  refine ⟨U,inc,?_,?_⟩
  · rw [mul_assoc M]
    exact many.trans (Nat.mul_le_mul_left M num)
  intro x hx y hy
  have dn (a) (ha : a ∈ U) : dist a p ≤ P.card := by
    have h := dist_le_diam_of_mem P.finite_toSet.isBounded (sub (inc ha)) hp
    linarith only [h,bad]
  have pn : 0 < (P.card:ℝ) := by exact_mod_cast card_pos.mpr ⟨p,hp⟩
  exact (mul_le_mul_of_nonneg_left
    (pen_area_bound X Y metric (band x hx) (band y hy) ap (dn x hx) (dn y hy))
    (Nat.cast_nonneg Z)).trans (pen_area_small pn (by positivity)
      (by exact_mod_cast z1) (by exact_mod_cast z2) ww)

theorem power_bulk {Q : ℕ} (pq : 10^20 ≤ Q) (P : Finset ℝ²)
    (size : Q^1000 ≤ P.card) (s : DistancesSeparated P)
    (bad : diam (P : Set ℝ²) < (P.card : ℝ)-1)
    (gap : P.card ≤ {d : ℝ | ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ d = dist p q}.ncard + Q)
    (lines : ∀ A ⊆ P, Collinear ℝ (A : Set ℝ²) → Q^20*A.card < P.card)
    (v : ℝ²) (nv : v ≠ 0) (short : dist v 0 < Q)
    (S : Finset ℝ²) (sp : S ⊆ P) (many : P.card ≤ Q*S.card) (hit : ∀ p ∈ S, p+v ∈ P) :
    ∃ X Y : ℝ² → ℝ, (∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2) ∧
      ∃ T ⊆ P, Q^10*(P.card-T.card) ≤ P.card ∧
        ∀ x ∈ T, ∀ y ∈ T, ((Q^10:ℕ):ℝ)*|Y x-Y y| ≤ (P.card:ℝ) := by
  classical
  let n := P.card
  let Z := Q^10
  let C := Z*(64*Q^2)
  let E := C*(64*Q^2)
  let A := 4*Q*(4*Q+2)
  let B := 4*E*(4*Q+2)
  let L := 4*A*B*Z
  have base : 8256 ≤ Q := (show 8256 ≤ 10^20 by decide).trans pq
  have ph : 1 ≤ Q := by omega
  have ho : Q ≤ Q^1 := by rw [pow_one]
  have four : 4 ≤ Q^1 := (show 4 ≤ Q by omega).trans ho
  have factor : 64*Q^2 ≤ Q^3 :=
    powp_mul ((show 64 ≤ Q by omega).trans ho) (le_refl (Q^2))
  have tail : 4*Q+2 ≤ Q^2 :=
    (show 4*Q+2 ≤ 6*Q by omega).trans (powp_mul ((show 6 ≤ Q by omega).trans ho) ho)
  have c : C ≤ Q^13 := powp_mul (le_refl (Q^10)) factor
  have e : E ≤ Q^16 := powp_mul c factor
  have a : A ≤ Q^4 := powp_mul (powp_mul four ho) tail
  have b : B ≤ Q^19 := powp_mul (powp_mul four e) tail
  have l : L ≤ Q^40 :=
    (powp_mul (powp_mul (powp_mul four a) b) (le_refl (Q^10))).trans
      (Nat.pow_le_pow_right ph (by decide : 34 ≤ 40))
  have na : A ≤ n := a.trans ((Nat.pow_le_pow_right ph (by decide : 4 ≤ 1000)).trans size)
  have nb : B ≤ n := b.trans ((Nat.pow_le_pow_right ph (by decide : 19 ≤ 1000)).trans size)
  have pz' : 0 < Z := pow_pos ph 10
  have pF : 0 < 64*Q^2 := Nat.mul_pos (by decide) (pow_pos ph 2)
  have pc : 0 < C := Nat.mul_pos pz' pF
  have pe : 0 < E := Nat.mul_pos pc pF
  have pa : 0 < A := by unfold A; positivity
  have pb : 0 < B := by unfold B; positivity
  have pn : 0 < n := pa.trans_le na
  have ps : S.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (pn.trans_le many))
  obtain ⟨a,ha⟩ := ps
  have ne : a ≠ a+v := by simpa using nv
  have av : dist a (a+v) < Q := by
    rw [dist_comm, dist_eq_norm,add_sub_cancel_left,← dist_zero_right]
    exact short
  obtain ⟨p,hp,q,hq,far⟩ := bulk_far s sp (sp ha) (hit a ha) ne av ph many na
  change (n:ℝ) ≤ (A:ℝ)*dist p q at far
  have ppq : 0 < dist p q := pos_of_mul_pos_right
    ((show 0 < (n:ℝ) by positivity).trans_le far) (Nat.cast_nonneg _)
  let R := fun x : ℝ² => 2*(Z:ℝ)*|(q 0-p 0)*(x 1-p 1)-(q 1-p 1)*(x 0-p 0)| ≤ n*dist p q
  let T := P.filter R
  obtain ⟨X,Y,xy,wd⟩ := bulk_chart p q ppq (T:=T) (Z:=Z) (n:=n)
    (fun x hx => (mem_filter.mp hx).2)
  refine ⟨X,Y,xy,T,filter_subset _ _,?_,wd⟩
  by_contra! small
  have inc : P \ T ⊆ P := sdiff_subset
  have count : n ≤ Z*(P \ T).card := by
    rw [card_sdiff_of_subset (show T ⊆ P from filter_subset _ _)]
    exact small.le
  obtain ⟨U,sub,cu,du⟩ := powp_pencil base pz' (Nat.pow_le_pow_right ph (by decide : 10 ≤ 13))
    l size P rfl s bad gap lines p (sp hp) v nv short (hit p hp) (P \ T) inc count
  obtain ⟨V,sub',cv,dv⟩ := powp_pencil base pc c l size P rfl s bad gap lines q (sp hq)
    v nv short (hit q hq) U (sub.trans inc) cu
  have vp := sub'.trans (sub.trans inc)
  obtain ⟨x,hx,y,hy,separated⟩ := bulk_far s vp (sp ha) (hit a ha) ne av pe cv nb
  have upper (z) (hz : z ∈ P) : dist x z ≤ n :=
    (dist_le_diam_of_mem P.finite_toSet.isBounded (vp hx) hz).trans
      (by linarith only [bad])
  have close : R x := bulk_two_pencils p q x y pn pa pb pz'
    (upper p (sp hp)) (upper q (sp hq)) far separated
    (du x (sub' hx) y (sub' hy)) (dv x hx y hy)
  exact (mem_sdiff.mp (sub (sub' hx))).2 (mem_filter.mpr ⟨vp hx,close⟩)

lemma power_short {r Q : ℝ} (hr : 1 ≤ r) (huge : 10^2000 ≤ Q) (small : r^1000 ≤ Q) :
    300000*(200*(2560000000000*r^7)^5)^14 < Q := by
  let D := 100*r
  have pd : 100 ≤ D := by unfold D; linarith only [hr]
  have nd : 0 ≤ D := by linarith only [pd]
  have nq : 0 ≤ Q := (pow_nonneg (by norm_num : (0:ℝ) ≤ 10) 2000).trans huge
  have k : 200*(2560000000000*r^7)^5 ≤ D^35 := by
    unfold D
    linarith only [one_le_pow₀ (n:=35) hr]
  have d : D^500 ≤ Q := by
    rw [←sq_le_sq₀ (pow_nonneg nd 500) nq,←pow_mul,sq]
    change D^1000 ≤ _
    unfold D
    rw [mul_pow,show (100:ℝ)^1000=10^2000 by
      rw [show (100:ℝ)=10^2 by norm_num,←pow_mul]]
    exact mul_le_mul huge small (by positivity) nq
  calc
    _ < D^10*(D^35)^14 := by
      have c : 300000 < D^10 := lt_of_lt_of_le (by norm_num : (300000:ℝ)<100^10)
        (pow_le_pow_left₀ (by norm_num) pd 10)
      exact mul_lt_mul_of_lt_of_le_of_pos_of_nonneg c (pow_le_pow_left₀ (by positivity) k 14)
        (by positivity) (by positivity)
    _ = D^500 := by rw [←pow_mul,←pow_add]
    _ ≤ _ := d

theorem power_vector {Q r : ℕ} (pq : 10^2000 ≤ Q) (pr : 1 ≤ r) (rq : r^1000 ≤ Q)
    (P : Finset ℝ²) (size : Q^1000 ≤ P.card) (s : DistancesSeparated P)
    (bad : diam (P : Set ℝ²) < (P.card : ℝ)-1)
    (gap : P.card ≤ {d : ℝ | ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ d = dist p q}.ncard + r) :
    ∃ v : ℝ², v ≠ 0 ∧ dist v 0 < Q ∧ ∃ S ⊆ P, P.card ≤ Q*S.card ∧ ∀ p ∈ S, p+v ∈ P
    := by
  classical
  let K := 200*(2560000000000*(r:ℝ)^7)^5
  have p : 1 ≤ (r:ℝ) := by exact_mod_cast pr
  have k : 1 ≤ K := by unfold K; linarith only [one_le_pow₀ (n:=35) p]
  have pk : 0 < K := zero_lt_one.trans_le k
  have step (t : ℕ) (ht : 16 ≤ t) (h : 10^t ≤ Q) : 1280000000000000 ≤ Q :=
    (show 1280000000000000 ≤ (10:ℕ)^16 by decide).trans
      ((Nat.pow_le_pow_right (by decide : 1 ≤ 10) ht).trans h)
  have qn := step 2000 (by decide) pq
  have pn : 1 ≤ Q := (by decide : 1 ≤ 1280000000000000).trans qn
  have high : 1280000000000000 ≤ (Q:ℝ) := by exact_mod_cast qn
  have qp : 1 ≤ (Q:ℝ) := by exact_mod_cast pn
  have small : 300000*K^14 < (Q:ℝ) :=
    power_short p (by exact_mod_cast pq) (by exact_mod_cast rq)
  have kq : K ≤ (Q:ℝ) := by
    have h : K ≤ K^14 := by simpa using (pow_le_pow_right₀ k (by decide : 1 ≤ 14))
    linarith only [h,k,small]
  have num : 1280000000000000*r^7 ≤ P.card := by
    have growth (t : ℕ) (ht : 7 ≤ t) (h : r^t ≤ Q) (s : Q^t ≤ P.card) :
        1280000000000000*r^7 ≤ P.card := by
      calc
        _ ≤ Q*Q := Nat.mul_le_mul qn ((Nat.pow_le_pow_right pr ht).trans h)
        _ ≤ Q^t := by rw [←sq]; exact Nat.pow_le_pow_right pn ((by decide : 2 ≤ 7).trans ht)
        _ ≤ _ := s
    exact growth 1000 (by decide) rq size
  have high' : (Q:ℝ)^1000 ≤ P.card := by exact_mod_cast size
  have wide : (800*(10*K^2)^3*K^2)^2 ≤ P.card := by
    calc
      _ ≤ ((Q:ℝ)*(Q*Q^2 : ℝ)^3*Q^2)^2 := by gcongr <;> linarith only [high]
      _ = (Q:ℝ)^24 := by ring
      _ ≤ (Q:ℝ)^1000 := pow_le_pow_right₀ qp (by decide)
      _ ≤ _ := high'
  have enough : (1024*(10*K^2)^2)^3 ≤ P.card := by
    calc
      _ ≤ ((Q:ℝ)*(Q*Q^2 : ℝ)^2)^3 := by gcongr <;> linarith only [high]
      _ = (Q:ℝ)^21 := by ring
      _ ≤ (Q:ℝ)^1000 := pow_le_pow_right₀ qp (by decide)
      _ ≤ _ := high'
  have tiny : 16*K^4 ≤ P.card := by
    calc
      _ ≤ (Q:ℝ)*Q^4 := by gcongr; linarith only [high]
      _ = (Q:ℝ)^5 := by ring
      _ ≤ (Q:ℝ)^1000 := pow_le_pow_right₀ qp (by decide)
      _ ≤ _ := high'
  obtain ⟨v,ne,short,rich⟩ := deficit_vector s bad pr gap (K:=K) le_rfl num wide enough tiny
  let S := P.filter (fun z => z+v ∈ P)
  refine ⟨v,ne,short.trans_lt small,S,filter_subset _ _,?_,fun p hp => (mem_filter.mp hp).2⟩
  have c : 2*K^3 ≤ (Q:ℝ) := by
    linarith only [small,pow_le_pow_right₀ k (by decide : 3 ≤ 14),one_le_pow₀ (n:=3) k]
  have total : (P.card : ℝ) ≤ (Q:ℝ)*S.card :=
    rich.trans (mul_le_mul_of_nonneg_right c (Nat.cast_nonneg _))
  exact_mod_cast total

lemma fiber_explicit (H : ℕ) :
    let G := (4*H+2)^2*(H^2+1)*H
    ∀ P : Finset ℝ², DistancesSeparated P →
    diam (P : Set ℝ²) < (P.card : ℝ)-1 →
    ∀ v : ℝ², v ≠ 0 → dist v 0 < H → ∀ S ⊆ P,
    P.card ≤ H*S.card → (∀ p ∈ S, p+v ∈ P) →
    (P-P).card ≤ G*P.card ∧
    ∀ A ⊆ P, ∀ z : ℝ, (∀ a ∈ A, v 0*a 0+v 1*a 1=z) → A.card ≤ G
    := by
  classical
  intro G P sep bad v non short S sub many hit
  have pn : (0:ℝ) < P.card := by
    linarith only [bad,show 0 ≤ diam (P : Set ℝ²) from diam_nonneg]
  have much : (P.card : ℝ) ≤ (H : ℝ)*S.card := by exact_mod_cast many
  have d := dist_nonneg (x:=v) (y:=(0:ℝ²))
  have e : (4*dist v 0+2)^2*(dist v 0^2+1)*(H:ℝ) ≤ G := by
    unfold G
    push_cast
    gcongr
  have f : (4*dist v 0+2)^2*(H:ℝ) ≤ G := by
    refine le_trans ?_ e
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg H)
    exact le_mul_of_one_le_right (sq_nonneg _) (by linarith only [sq_nonneg (dist v 0)])
  constructor
  · have h := (difference_bound sep bad sub non hit).2
    have k : ((P-P).card : ℝ) ≤ (G:ℝ)*P.card := by
      apply le_of_mul_le_mul_right _ pn
      linarith only [mul_le_mul_of_nonneg_left much (Nat.cast_nonneg (P-P).card),
        mul_le_mul_of_nonneg_left h (Nat.cast_nonneg H),
        mul_le_mul_of_nonneg_right f (sq_nonneg (P.card : ℝ))]
    exact_mod_cast k
  intro A inc z level
  have h := projection_levels sep bad sub non hit inc level
  have k : (A.card : ℝ) ≤ G := by
    apply le_of_mul_le_mul_right _ pn
    linarith only [mul_le_mul_of_nonneg_left much (Nat.cast_nonneg A.card),
      mul_le_mul_of_nonneg_left h (Nat.cast_nonneg H),
      mul_le_mul_of_nonneg_right e pn.le]
  exact_mod_cast k

theorem power_strip {Q : ℕ} (pq : 10^20 ≤ Q) (P : Finset ℝ²)
    (size : Q^1000 ≤ P.card) (s : DistancesSeparated P)
    (bad : diam (P : Set ℝ²) < (P.card : ℝ)-1)
    (lines : ∀ A ⊆ P, Collinear ℝ (A : Set ℝ²) → Q^40*A.card < P.card)
    (v : ℝ²) (nv : v ≠ 0) (short : dist v 0 < Q)
    (S : Finset ℝ²) (sp : S ⊆ P) (many : P.card ≤ Q*S.card) (hit : ∀ p ∈ S, p+v ∈ P)
    (X Y : ℝ² → ℝ) (xy : ∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2)
    (T : Finset ℝ²) (tp : T ⊆ P) (mass : Q^10*(P.card-T.card) ≤ P.card)
    (width : ∀ x ∈ T, ∀ y ∈ T, ((Q^10:ℕ):ℝ)*|Y x-Y y| ≤ (P.card:ℝ)) : False := by
  classical
  have q : 200000 ≤ Q := (by decide : (200000:ℕ) ≤ 10^20).trans pq
  have q0 : 0 < Q := by omega
  have power (a b : ℕ) (ab : a ≤ b) : Q^a ≤ Q^b := Nat.pow_le_pow_right q0 ab
  let G := (4*Q+2)^2*(Q^2+1)*Q
  let k := Q^4
  let J := Q^6
  let d := 4*Q*J
  let c := 8*d+64*G^2*d^2+200*G*d*k*J
  have pk : 0 < k := by unfold k; positivity
  have pj : 0 < J := by unfold J; positivity
  have pd : 0 < d := by unfold d; positivity
  have pc : 0 < c := by unfold c; positivity
  have gb : G ≤ Q^8 := by
    have a : 4*Q+2 ≤ Q^2 := by linarith only [Nat.mul_le_mul_right Q q,q]
    have e : Q^2+1 ≤ Q^3 := by
      linarith only [Nat.mul_le_mul_right (Q^2) q,show 0 < Q^2 by positivity]
    calc
      G ≤ (Q^2)^2*Q^3*Q := Nat.mul_le_mul_right Q
        (Nat.mul_le_mul (Nat.pow_le_pow_left a 2) e)
      _ = Q^8 := by ring
  have cb : c ≤ Q^40 := by
    calc
      c ≤ 8*d+64*(Q^8)^2*d^2+200*Q^8*d*k*J := by unfold c; gcongr
      _ ≤ 1856*Q^30 := by
        unfold d J k
        linarith only [power 7 30 (by decide),power 25 30 (by decide)]
      _ ≤ Q^31 := by linarith only [Nat.mul_le_mul_right (Q^30) q,Nat.zero_le (Q^30)]
      _ ≤ Q^40 := power _ _ (by decide)
  have jump : 32*d < k^2 := by
    unfold d J k
    linarith only [Nat.mul_le_mul_right (Q^7) q,show 0 < Q^7 by positivity]
  have z : 1000*Q*J ≤ Q^10 := by
    unfold J
    linarith only [Nat.mul_le_mul_right (Q^7) q,power 8 10 (by decide),Nat.zero_le (Q^7)]
  have nd : 8*d ≤ P.card := by
    refine le_trans ?_ ((power 10 1000 (by decide)).trans size)
    unfold d
    linarith only [z,Nat.zero_le (Q*J)]
  have nH : J*(1000*Q^2) ≤ P.card := by
    refine le_trans ?_ ((power 9 1000 (by decide)).trans size)
    unfold J
    linarith only [Nat.mul_le_mul_right (Q^8) q,Nat.zero_le (Q^8)]
  have nj : J ≤ P.card := (power 6 1000 (by decide)).trans size
  obtain ⟨dif,cols⟩ := fiber_explicit Q P s bad v nv short S sp many hit
  let b := P.card/J+1
  have pb : 1 ≤ b := Nat.succ_pos _
  have cover : P.card ≤ J*b := (Nat.lt_mul_div_succ P.card pj).le
  have big : 100000*k*Q*b ≤ P.card := by
    have a : J*b ≤ 2*P.card := by
      unfold b
      linarith only [nj,Nat.mul_div_le P.card J]
    unfold J at a
    unfold k
    linarith only [a,Nat.mul_le_mul_right (Q^5*b) q]
  have pad : 1000*Q^2 ≤ b := Nat.le_of_mul_le_mul_left (nH.trans cover) pj
  have pn := pj.trans_le nj
  let m := (P.card-1)/c
  have limit : c*m < P.card := by
    have : c*m ≤ P.card-1 := Nat.mul_div_le _ _
    omega
  have cap (A) (ha : A ⊆ P) (cl : Collinear ℝ (A : Set ℝ²)) : A.card ≤ m := by
    apply (Nat.le_div_iff_mul_le pc).mpr
    rw [mul_comm]
    have := (Nat.mul_le_mul_right A.card cb).trans_lt (lines A ha cl)
    omega
  refine strip_conflict s bad sp tp nv hit q0 pj pk pb many short.le
    (G:=G) dif cols cap limit jump nd cover big pad X Y xy
    ((Nat.mul_le_mul_right _ z).trans mass) ?_
  intro x hx y hy
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr z) (abs_nonneg _)).trans (width x hx y hy)

/-- Every counterexample with n ≥ Q^4000 has fewer than n/Q^40 points on each line. -/
lemma power_line_scale {Q : ℕ} (pq : 10^20 ≤ Q)
    (P : Finset ℝ²) (size : Q^4000 ≤ P.card) (s : DistancesSeparated P)
    (bad : diam (P : Set ℝ²) < (P.card : ℝ)-1) :
    ∀ A ⊆ P, Collinear ℝ (A : Set ℝ²) → Q^40*A.card < P.card := by
  have h : 1 ≤ Q := by omega
  apply power_lines (pq.trans (Nat.le_self_pow (by decide : 40 ≠ 0) Q)) s _ bad
  rw [← pow_mul]
  exact size

/-- Power saving for the distance deficit. Here r bounds n-k,
one more than the deficit relative to the sharp distance count. -/
theorem power_deficit (r : ℕ) (pr : 100 ≤ r) (P : Finset ℝ²)
    (size : r^4000000 ≤ P.card) (s : DistancesSeparated P)
    (gap : P.card ≤ {d : ℝ | ∃ p ∈ P, ∃ q ∈ P, p ≠ q ∧ d = dist p q}.ncard + r) :
    diam (P : Set ℝ²) ≥ (P.card : ℝ)-1 := by
  classical
  by_contra! bad
  let Q := r^1000
  have pq : 10^2000 ≤ Q := by
    have h := Nat.pow_le_pow_left pr 1000
    rw [show (100:ℕ)=10^2 by decide,← pow_mul] at h
    exact h
  have small : 10^20 ≤ Q := (Nat.pow_le_pow_right (by decide : 0 < 10)
    (by decide : 20 ≤ 2000)).trans pq
  have h : 1 ≤ Q := by omega
  have big : Q^4000 ≤ P.card := by unfold Q; rw [←pow_mul]; exact size
  have n := (Nat.pow_le_pow_right h (show 1000 ≤ 4000 by decide)).trans big
  have line := power_line_scale small P big s bad
  obtain ⟨v,nv,len,S,sp,many,hit⟩ := power_vector pq (by omega : 1 ≤ r) le_rfl P n s bad gap
  have hq := gap.trans (Nat.add_le_add_left (Nat.le_self_pow (by decide : 1000 ≠ 0) r) _)
  obtain ⟨X,Y,xy,T,tp,mass,width⟩ := power_bulk small P n s bad hq
    (fun A ha col => lt_of_le_of_lt
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right h (by decide : 20 ≤ 40))) (line A ha col))
    v nv len S sp many hit
  exact power_strip small P n s bad line v nv len S sp many hit X Y xy T tp mass width

/-- Finite version with all size and motion parameters explicit.
The motion starts and ends remain inside the specified strip subset. -/
theorem strip_motion_bound {t j K H : ℕ} (ht : 1 ≤ t) (hj : 1 ≤ j)
    (low : 200*(20*t*(8000*t*j))^5 ≤ K) (ge : j ≤ K)
    (long : 300000*K^14 < H) (freq : 2*K^3 ≤ H)
    {P S : Finset ℝ²} (s : DistancesSeparated P)
    (bad : diam (P : Set ℝ²) < (P.card : ℝ)-1)
    (num : 10000*t*(8000*t*j) ≤ P.card)
    (wide : (800*(10*K^2)^3*K^2)^2 ≤ P.card)
    (size : (1024*(10*K^2)^2)^3 ≤ P.card) (tiny : 16*K^4 ≤ P.card)
    (sub : S ⊆ P) (many : P.card ≤ t*S.card)
    (X Y : ℝ² → ℝ) (xy : ∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2)
    {l W : ℝ} (pw : 0 < W) (width : W^2 ≤ (j:ℝ)*P.card)
    (ys : ∀ p ∈ S, l ≤ Y p ∧ Y p ≤ l+W) :
    ∃ v : ℝ², v ≠ 0 ∧ dist v 0 < H ∧
      ∃ A ⊆ S, P.card ≤ H*A.card ∧ ∀ p ∈ A, p+v ∈ S := by
  classical
  have tk : 0 < t := ht
  have jk : 0 < j := hj
  have pk : 1 ≤ (K:ℝ) := by exact_mod_cast hj.trans ge
  have kk : K ≤ K^4 := by
    simpa using Nat.pow_le_pow_right (show 0 < K from hj.trans ge) (by decide : 1 ≤ 4)
  have k2 : 2*(K:ℝ) ≤ P.card := by
    exact_mod_cast (show 2*K ≤ P.card by omega)
  have md : 8000*(t:ℝ)*W^2 ≤ (↑(8000*t*j):ℝ)*P.card := by
    push_cast
    linarith only [mul_le_mul_of_nonneg_left width (show 0 ≤ 8000*(t:ℝ) by positivity)]
  obtain ⟨V,count,acts⟩ := strip_translations s bad sub X Y xy pw ys t (8000*t*j) ht
    (show 0 < 8000*t*j by positivity) many md num (K:=(K:ℝ))
    (by exact_mod_cast low) (by exact_mod_cast wide) (by exact_mod_cast size) k2
  have thin : W^2 ≤ (K:ℝ)^4*P.card := width.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast ge.trans kk) (Nat.cast_nonneg _))
  obtain ⟨v,nv,small,rich⟩ := short_vector s bad sub X Y xy ys pk thin
    (by exact_mod_cast tiny) count acts
  let A := S.filter (fun z => z+v ∈ S)
  refine ⟨v,nv,small.trans_lt (by exact_mod_cast long),A,filter_subset _ _,?_,
    fun p hp => (mem_filter.mp hp).2⟩
  exact (show P.card ≤ 2*K^3*A.card by exact_mod_cast rich).trans
    (Nat.mul_le_mul_right _ freq)

/-- A positive fraction of points in a square-root strip yields a common
bounded displacement with a positive fraction of starts in that strip. -/
theorem wide_motion (t j : ℕ) (ht : 1 ≤ t) (hj : 1 ≤ j) :
    ∃ H : ℕ, 1 ≤ H ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∀ P : Finset ℝ², P.card=n → DistancesSeparated P →
      diam (P : Set ℝ²) < (n : ℝ)-1 →
      ∀ S ⊆ P, n ≤ t*S.card →
      ∀ X Y : ℝ² → ℝ, (∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2) →
      ∀ l W : ℝ, W^2 ≤ (j:ℝ)*n → (∀ p ∈ S, l ≤ Y p ∧ Y p ≤ l+W) →
      ∃ v : ℝ², v ≠ 0 ∧ dist v 0 < H ∧
        ∃ A ⊆ S, n ≤ H*A.card ∧ ∀ p ∈ A, p+v ∈ S := by
  let K := 200*(20*t*(8000*t*j))^5+j
  let H := 300000*K^14+1+2*K^3
  have h0 : 1 ≤ H := by unfold H; omega
  refine ⟨H,h0,?_⟩
  filter_upwards [Filter.eventually_ge_atTop (10000*t*(8000*t*j)),
    Filter.eventually_ge_atTop ((800*(10*K^2)^3*K^2)^2),
    Filter.eventually_ge_atTop ((1024*(10*K^2)^2)^3),
    Filter.eventually_ge_atTop (16*K^4),Filter.eventually_ge_atTop 1]
    with n num wide size tiny pn
  intro P eq s bad S sub many X Y xy l W wd ys
  subst n
  have top : (max W 1)^2 ≤ (j:ℝ)*P.card := by
    rcases le_total W 1 with le|le
    · rw [max_eq_right le,one_pow]
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos hj pn).ne')
    rw [max_eq_left le]
    exact wd
  refine strip_motion_bound ht hj (K:=K) (H:=H) (by unfold K; omega)
    (by unfold K; omega) (by unfold H; omega) (by unfold H; omega)
    s bad num wide size tiny sub many X Y xy (l:=l) (W:=max W 1)
    (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) top ?_
  intro p hp
  exact ⟨(ys p hp).1,(ys p hp).2.trans (add_le_add_right (le_max_left _ _) _)⟩

lemma wide_horizontal {S : Finset ℝ²} {Y : ℝ² → ℝ} {n j Z : ℕ}
    {l W : ℝ} (num : Z^2*j ≤ n) (wd : W^2 ≤ (j:ℝ)*n)
    (ys : ∀ p ∈ S, l ≤ Y p ∧ Y p ≤ l+W)
    (p) (hp : p ∈ S) (q) (hq : q ∈ S) : (Z:ℝ)*|Y p-Y q| ≤ n := by
  have lim : |Y p-Y q| ≤ W := by
    obtain ⟨a,b⟩ := ys p hp
    obtain ⟨c,d⟩ := ys q hq
    apply abs_le.mpr
    constructor <;> linarith only [a,b,c,d]
  apply le_trans (mul_le_mul_of_nonneg_left lim (Nat.cast_nonneg Z))
  have h : (Z:ℝ)^2*j ≤ n := by exact_mod_cast num
  have pw := (abs_nonneg _).trans lim
  rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow]
  linarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left wd (sq_nonneg (Z:ℝ))]

/-- For each fixed strip-width factor, a fixed positive proportion of
exceptional points may lie anywhere without affecting the conclusion. -/
theorem wide_strip (j : ℕ) (hj : 1 ≤ j) :
    ∃ Z : ℕ, 1 ≤ Z ∧ ∀ᶠ n : ℕ in Filter.atTop,
      ∀ P : Finset ℝ², P.card=n → DistancesSeparated P →
      ∀ S ⊆ P, Z*(n-S.card) ≤ n →
      ∀ X Y : ℝ² → ℝ, (∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2) →
      ∀ l W : ℝ, W^2 ≤ (j:ℝ)*n → (∀ p ∈ S, l ≤ Y p ∧ Y p ≤ l+W) →
      diam (P : Set ℝ²) ≥ (n:ℝ)-1 := by
  obtain ⟨H,ph,motion⟩ := wide_motion 2 j (by decide) hj
  obtain ⟨Z,pz,clash⟩ := strip_exclusion H ph
  refine ⟨max 2 Z,pz.trans (le_max_right _ _),?_⟩
  filter_upwards [motion,clash,Filter.eventually_ge_atTop (Z^2*j)] with n m c num
  intro P eq s S sub mass X Y xy l W wd ys
  by_contra! bad
  have half := (Nat.mul_le_mul_right _ (le_max_left 2 Z)).trans mass
  have many : n ≤ 2*S.card := by omega
  obtain ⟨v,nv,len,A,inc,count,hit⟩ := m P eq s bad S sub many X Y xy l W wd ys
  exact c P eq s bad v nv len A (inc.trans sub) count (fun p hp => sub (hit p hp))
    X Y xy S sub ((Nat.mul_le_mul_right _ (le_max_right 2 Z)).trans mass)
      (wide_horizontal num wd ys)

/-- A square-root strip with growing width factor and a controlled number
of exceptional points suffices under a polynomial line estimate. -/
theorem power_wide_strip {Q j : ℕ} (pq : 10^2000 ≤ Q) (hj : 1 ≤ j) (jq : j^1000 ≤ Q)
    (P : Finset ℝ²) (size : Q^1000 ≤ P.card) (s : DistancesSeparated P)
    (lines : ∀ A ⊆ P, Collinear ℝ (A : Set ℝ²) → Q^40*A.card < P.card)
    (S : Finset ℝ²) (sub : S ⊆ P) (mass : Q^10*(P.card-S.card) ≤ P.card)
    (X Y : ℝ² → ℝ) (xy : ∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2)
    (l W : ℝ) (wd : W^2 ≤ (j:ℝ)*P.card) (ys : ∀ p ∈ S, l ≤ Y p ∧ Y p ≤ l+W) :
    diam (P : Set ℝ²) ≥ (P.card:ℝ)-1 := by
  by_contra! bad
  let K := 200*(2560000000000*j^7)^5
  have j7 : j ≤ j^7 := by simpa using Nat.pow_le_pow_right hj (by decide : 1 ≤ 7)
  have j35 : j ≤ j^35 := by simpa using Nat.pow_le_pow_right hj (by decide : 1 ≤ 35)
  have low : 200*(20*2*(8000*2*j))^5 ≤ K := by
    unfold K
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    linarith only [j7,hj]
  have ge : j ≤ K := by
    unfold K
    linarith only [j35,hj]
  have k0 : 0 < K := hj.trans ge
  have long : 300000*K^14 < Q := by
    have h := power_short (r:=(j:ℝ)) (Q:=(Q:ℝ)) (by exact_mod_cast hj)
      (by exact_mod_cast pq) (by exact_mod_cast jq)
    unfold K
    exact_mod_cast h
  have freq : 2*K^3 ≤ Q := by
    linarith only [long,Nat.pow_le_pow_right k0 (by decide : 3 ≤ 14),Nat.zero_le (K^3)]
  have kq : K ≤ Q := by
    have b : K ≤ K^3 := by simpa using Nat.pow_le_pow_right k0 (by decide : 1 ≤ 3)
    linarith only [freq,b,k0]
  have jle := ge.trans kq
  have q20 : 10^20 ≤ Q := (Nat.pow_le_pow_right (by decide : 0 < 10) (by decide : 20 ≤ 2000)).trans pq
  have high := (show 320000000 ≤ (10:ℕ)^20 by decide).trans q20
  have q0 : 0 < Q := (show 0 < 320000000 by decide).trans_le high
  have large (a : ℕ) (h : a ≤ 1000) : Q^a ≤ P.card := (Nat.pow_le_pow_right q0 h).trans size
  have num : 10000*2*(8000*2*j) ≤ P.card := by
    calc
      _ = 320000000*j := by ring
      _ ≤ Q*Q := Nat.mul_le_mul high jle
      _ ≤ P.card := by rw [← sq]; exact large 2 (by decide)
  have wide : (800*(10*K^2)^3*K^2)^2 ≤ P.card := by
    calc
      _ ≤ (Q*(Q*Q^2)^3*Q^2)^2 := by gcongr <;> linarith only [high]
      _ = Q^24 := by ring
      _ ≤ _ := large 24 (by decide)
  have enough : (1024*(10*K^2)^2)^3 ≤ P.card := by
    calc
      _ ≤ (Q*(Q*Q^2)^2)^3 := by gcongr <;> linarith only [high]
      _ = Q^21 := by ring
      _ ≤ _ := large 21 (by decide)
  have tiny : 16*K^4 ≤ P.card := by
    calc
      _ ≤ Q*Q^4 := by gcongr <;> linarith only [high]
      _ = Q^5 := by ring
      _ ≤ _ := large 5 (by decide)
  have two : 2 ≤ Q^10 := by
    have x : Q ≤ Q^10 := by simpa using Nat.pow_le_pow_right q0 (by decide : 1 ≤ 10)
    exact ((show 2 ≤ 320000000 by decide).trans high).trans x
  have half := (Nat.mul_le_mul_right _ two).trans mass
  have many : P.card ≤ 2*S.card := by omega
  have pn : 0 < P.card := (pow_pos q0 1000).trans_le size
  have top : (max W 1)^2 ≤ (j:ℝ)*P.card := by
    rcases le_total W 1 with le|le
    · rw [max_eq_right le,one_pow]
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos hj pn).ne')
    rw [max_eq_left le]
    exact wd
  obtain ⟨v,nv,short,A,inc,count,hit⟩ :=
    strip_motion_bound (by decide : 1 ≤ 2) hj low ge long freq s bad num wide enough tiny
      sub many X Y xy (l:=l) (W:=max W 1) (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) top
      (fun p hp => ⟨(ys p hp).1,(ys p hp).2.trans (add_le_add_right (le_max_left _ _) _)⟩)
  have scale : (Q^10)^2*j ≤ P.card := by
    calc
      _ ≤ (Q^10)^2*Q := Nat.mul_le_mul_left _ jle
      _ = Q^21 := by ring
      _ ≤ P.card := large 21 (by decide)
  exact power_strip q20 P size s bad lines v nv short A (inc.trans sub) count
    (fun p hp => sub (hit p hp)) X Y xy S sub mass (wide_horizontal scale wd ys)

/-- Strip of growing width with exceptions. No hypothesis on distance count
or maximum line occupancy is required. -/
theorem power_strip_diameter (j : ℕ) (pj : 100 ≤ j) (P : Finset ℝ²)
    (size : j^4000000 ≤ P.card) (s : DistancesSeparated P)
    (S : Finset ℝ²) (sub : S ⊆ P) (mass : j^10000*(P.card-S.card) ≤ P.card)
    (X Y : ℝ² → ℝ) (xy : ∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2)
    (l W : ℝ) (wd : W^2 ≤ (j:ℝ)*P.card) (ys : ∀ p ∈ S, l ≤ Y p ∧ Y p ≤ l+W) :
    diam (P : Set ℝ²) ≥ (P.card:ℝ)-1 := by
  by_contra! bad
  let Q := j^1000
  have pq : 10^2000 ≤ Q := by
    have h := Nat.pow_le_pow_left pj 1000
    rw [show (100:ℕ)=10^2 by decide,← pow_mul] at h
    exact h
  have small : 10^20 ≤ Q := (Nat.pow_le_pow_right (by decide : 0 < 10)
    (by decide : 20 ≤ 2000)).trans pq
  have h : 1 ≤ Q := by omega
  have big : Q^4000 ≤ P.card := by unfold Q; rw [←pow_mul]; exact size
  have n := (Nat.pow_le_pow_right h (show 1000 ≤ 4000 by decide)).trans big
  have line := power_line_scale small P big s bad
  have good : Q^10*(P.card-S.card) ≤ P.card := by unfold Q; rw [←pow_mul]; exact mass
  exact bad.not_ge (power_wide_strip pq (show 1 ≤ j by omega) le_rfl P n s line S sub good
    X Y xy l W wd ys)

lemma basis_det_bound (x y : ℝ²) :
    |x 0*y 1-x 1*y 0| ≤ dist x 0*dist y 0 := by
  rw [←sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs,mul_pow,sqdist,sqdist]
  simp only [PiLp.zero_apply,sub_zero]
  linarith only [sq_nonneg (x 0*y 0+x 1*y 1)]

lemma basis_cross (e f : ℝ²) (i j k l : ℤ) :
    let x := i • e + j • f
    let y := k • e + l • f
    x 0*y 1-x 1*y 0=(((i*l-j*k:ℤ):ℝ))*(e 0*f 1-e 1*f 0) := by
  dsimp only
  simp only [PiLp.add_apply,PiLp.smul_apply,zsmul_eq_mul,Int.cast_sub,Int.cast_mul]
  ring

lemma basis_coefficients (e f : ℝ²) (ind : e 0*f 1-e 1*f 0 ≠ 0) :
    ∃ C : ℤ, ∀ i j : ℤ, dist (i • e + j • f) 0 ≤ dist e 0 →
      i ∈ Icc (-C) C ∧ j ∈ Icc (-C) C := by
  have pos := abs_pos.mpr ind
  obtain ⟨C,hC⟩ := exists_int_gt
    (dist e 0*(dist e 0+dist f 0)/|e 0*f 1-e 1*f 0|)
  rw [div_lt_iff₀ pos] at hC
  have inB (m : ℤ) (h : |(m:ℝ)*(e 0*f 1-e 1*f 0)| ≤ dist e 0*(dist e 0+dist f 0)) :
      m ∈ Icc (-C) C := by
    rw [abs_mul] at h
    have hm : |(m:ℝ)| ≤ C := (lt_of_mul_lt_mul_right (h.trans_lt hC) pos.le).le
    rw [← Int.cast_abs] at hm
    exact mem_Icc.mpr (abs_le.mp (Int.cast_le.mp hm))
  refine ⟨C,?_⟩
  intro i j le
  let x := i • e + j • f
  have h₁ : x 0*f 1-x 1*f 0=(i:ℝ)*(e 0*f 1-e 1*f 0) := by
    simpa [x] using (basis_cross e f i j 0 1)
  have h₂ : e 0*x 1-e 1*x 0=(j:ℝ)*(e 0*f 1-e 1*f 0) := by
    simpa [x] using (basis_cross e f 1 0 i j)
  constructor
  · apply inB
    rw [←h₁]
    exact (basis_det_bound x f).trans (mul_le_mul le
      (le_add_of_nonneg_left dist_nonneg) dist_nonneg dist_nonneg)
  apply inB
  rw [←h₂]
  exact (basis_det_bound e x).trans (mul_le_mul_of_nonneg_left
    (le.trans (le_add_of_nonneg_right dist_nonneg)) dist_nonneg)

/-- Minimize the length of the first vector among pairs of lattice vectors
having the prescribed positive area. A nearest-integer shear and interchange
of the vectors preserve this admissibility. -/
lemma basis_minimize (e f : ℝ²) (ind : e 0*f 1-e 1*f 0 ≠ 0) :
    ∃ w v : ℝ², (∃ i j : ℤ, i • e + j • f=w) ∧
      (∃ i j : ℤ, i • e + j • f=v) ∧
      w 0*v 1-w 1*v 0=|e 0*f 1-e 1*f 0| ∧
      ∀ m : ℤ, dist w 0 ≤ dist (v-m • w) 0 := by
  classical
  obtain ⟨C,box⟩ := basis_coefficients e f ind
  let D := |e 0*f 1-e 1*f 0|
  let L := fun w : ℝ² => ∃ i j : ℤ, i • e + j • f=w
  let A := fun w : ℝ² => ∃ v : ℝ², L v ∧ w 0*v 1-w 1*v 0=D
  let I := Icc (-C) C
  let T := (I ×ˢ I).image (fun p : ℤ × ℤ => p.1 • e + p.2 • f)
  let S := T.filter A
  have mem (w : ℝ²) (hw : L w) (ha : A w) (le : dist w 0 ≤ dist e 0) : w ∈ S := by
    obtain ⟨i,j,rfl⟩ := hw
    exact mem_filter.mpr ⟨mem_image.mpr ⟨(i,j),mem_product.mpr (box i j le),rfl⟩,ha⟩
  have he : e ∈ S := by
    refine mem e ⟨1,0,by simp⟩ ?_ le_rfl
    rcases lt_or_gt_of_ne ind with neg|pos
    · refine ⟨-f,⟨0,-1,by simp⟩,?_⟩
      unfold D
      rw [abs_of_neg neg]
      simp only [PiLp.neg_apply]
      ring
    exact ⟨f,⟨0,1,by simp⟩,(abs_of_pos pos).symm⟩
  obtain ⟨w,hw,best⟩ := S.exists_min_image (fun x => dist x 0) ⟨e,he⟩
  obtain ⟨wt,v,hv,area⟩ := mem_filter.mp hw
  have lw : L w := by
    obtain ⟨⟨i,j⟩,_,eq⟩ := mem_image.mp wt
    exact ⟨i,j,eq⟩
  refine ⟨w,v,lw,hv,area,?_⟩
  intro m
  rcases le_total (dist (v-m • w) 0) (dist e 0) with le|le
  · apply best
    refine mem _ ?_ ⟨-w,?_,?_⟩ le
    · obtain ⟨i,j,rfl⟩ := lw
      obtain ⟨k,l,rfl⟩ := hv
      refine ⟨k-m*i,l-m*j,?_⟩
      rw [smul_add,sub_smul,sub_smul,mul_smul,mul_smul]
      abel
    · obtain ⟨i,j,rfl⟩ := lw
      exact ⟨-i,-j,by rw [neg_smul,neg_smul]; abel⟩
    simp only [PiLp.sub_apply,PiLp.neg_apply,PiLp.smul_apply,zsmul_eq_mul]
    linear_combination area
  exact (best e he).trans le

lemma basis_coordinates (w : ℝ²) (r : ℝ) (pr : 0 < r) (len : dist w 0=r) :
    ∃ X Y : ℝ² →+ ℝ, (∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2) ∧
      X w=r ∧ Y w=0 ∧ ∀ x, Y x=(w 0*x 1-w 1*x 0)/r := by
  let X : ℝ² →+ ℝ :=
    { toFun := fun x => (w 0*x 0+w 1*x 1)/r
      map_zero' := by simp
      map_add' := by intros; simp only [PiLp.add_apply]; ring }
  let Y : ℝ² →+ ℝ :=
    { toFun := fun x => (w 0*x 1-w 1*x 0)/r
      map_zero' := by simp
      map_add' := by intros; simp only [PiLp.add_apply]; ring }
  have eq : r^2=w 0^2+w 1^2 := by rw [←len,sqdist]; simp
  refine ⟨X,Y,?_,?_,?_,fun _ => rfl⟩
  · intro p q
    rw [sqdist]
    change _=((w 0*p 0+w 1*p 1)/r-(w 0*q 0+w 1*q 1)/r)^2+
      ((w 0*p 1-w 1*p 0)/r-(w 0*q 1-w 1*q 0)/r)^2
    field_simp
    linear_combination ((p 0-q 0)^2+(p 1-q 1)^2)*eq
  · change (w 0*w 0+w 1*w 1)/r=r
    rw [div_eq_iff pr.ne']
    linarith only [eq]
  change (w 0*w 1-w 1*w 0)/r=0
  ring

lemma basis_pitch (w v : ℝ²) (X Y : ℝ² →+ ℝ)
    (xy : ∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2)
    {r H : ℝ} (pr : 0 < r) (len : dist w 0=r) (xw : X w=r)
    (yw : Y w=0) (yv : Y v=H) (best : ∀ m : ℤ, dist w 0 ≤ dist (v-m • w) 0) :
    3*r^2 ≤ 4*H^2 := by
  let m := round (X v/r)
  have h := abs_sub_round (X v/r)
  have bound : |X v-(m:ℝ)*r| ≤ r/2 := by
    have e := mul_le_mul_of_nonneg_right h pr.le
    rw [←abs_of_pos pr,←abs_mul] at e
    rw [abs_of_pos pr,sub_mul,div_mul_cancel₀ _ pr.ne'] at e
    exact e.trans_eq (by ring)
  have small := pow_le_pow_left₀ (abs_nonneg _) bound 2
  rw [sq_abs] at small
  have big := pow_le_pow_left₀ dist_nonneg (best m) 2
  rw [len,xy,map_sub,map_sub,map_zero,map_zero,map_zsmul,map_zsmul,
      xw,yw,yv,zsmul_eq_mul,zsmul_eq_mul,mul_zero,sub_zero,sub_zero,sub_zero] at big
  linarith only [small,big]

theorem reduced_basis (e f : ℝ²) (ind : e 0*f 1-e 1*f 0 ≠ 0) :
    ∃ X Y : ℝ² →+ ℝ, (∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2) ∧
    ∃ r H : ℝ, 0 < r ∧ 0 < H ∧ r*H=|e 0*f 1-e 1*f 0| ∧ 3*r^2 ≤ 4*H^2 ∧
      (∀ i j : ℤ, ∃ z : ℤ, Y (i • e + j • f)=(z:ℝ)*H) ∧
      (∃ i j : ℤ, X (i • e + j • f)=r ∧ Y (i • e + j • f)=0) ∧
      (∃ i j : ℤ, Y (i • e + j • f)=H)
    := by
  obtain ⟨w,v,lw,lv,area,best⟩ := basis_minimize e f ind
  have wn : w ≠ 0 := by
    intro eq
    rw [eq] at area
    simp only [PiLp.zero_apply,zero_mul,sub_zero] at area
    exact (abs_pos.mpr ind).ne area
  let r := dist w 0
  let H := |e 0*f 1-e 1*f 0|/r
  have pr : 0 < r := dist_pos.mpr wn
  have ph : 0 < H := div_pos (abs_pos.mpr ind) pr
  obtain ⟨X,Y,xy,xw,yw,form⟩ := basis_coordinates w r pr rfl
  have yv : Y v=H := by rw [form,area]
  refine ⟨X,Y,xy,r,H,pr,ph,mul_div_cancel₀ _ pr.ne',
    basis_pitch w v X Y xy pr rfl xw yw yv best,?_,?_,?_⟩
  · intro i j
    obtain ⟨a,b,ab⟩ := lw
    have cross : w 0*(i • e+j • f) 1-w 1*(i • e+j • f) 0=
        ((a*j-b*i:ℤ):ℝ)*(e 0*f 1-e 1*f 0) := by
      rw [←ab]
      exact basis_cross e f a b i j
    rw [form,cross]
    unfold H
    rcases lt_or_gt_of_ne ind with neg|pos
    · refine ⟨-(a*j-b*i),?_⟩
      rw [Int.cast_neg,abs_of_neg neg]
      ring
    refine ⟨a*j-b*i,?_⟩
    rw [abs_of_pos pos]
    ring
  · obtain ⟨i,j,eq⟩ := lw
    exact ⟨i,j,by rw [eq]; exact xw,by rw [eq]; exact yw⟩
  obtain ⟨i,j,eq⟩ := lv
  exact ⟨i,j,by rw [eq]; exact yv⟩

lemma grid_overlap {P : Finset ℝ²} {M N : ℕ} (F : ℕ × ℕ → ℝ²)
    (fill : ∀ p ∈ P, ∃ i < M, ∃ j < N, p = F (i,j))
    (dense : 11*(M*N) ≤ 12*P.card) (pos : 0 < P.card)
    (u v : ℤ) (gu : 100*u.natAbs ≤ 59*M) (gv : 100*v.natAbs ≤ 59*N) :
    ∃ i j : ℕ, F (i+u.toNat,j+v.toNat) ∈ P ∧ F (i+(-u).toNat,j+(-v).toNat) ∈ P := by
  classical
  let G := range M ×ˢ range N
  let good := fun z => F z ∈ P
  let U := G.filter good
  let W := G.filter (fun z => ¬ good z)
  have cov : P ⊆ U.image F := by
    intro p hp
    obtain ⟨i,hi,j,hj,e⟩ := fill p hp
    refine mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_range.mpr hi,mem_range.mpr hj⟩,?_⟩,e.symm⟩
    change F (i,j) ∈ P
    exact e ▸ hp
  have card := (card_le_card cov).trans card_image_le
  have tot : U.card+W.card=M*N := by
    rw [show U.card+W.card=G.card from card_filter_add_card_filter_not good]
    simp [G]
  let S := range (M-u.natAbs) ×ˢ range (N-v.natAbs)
  have large : 2*W.card < S.card := by
    have hu : 41*M ≤ 100*(M-u.natAbs) := by omega
    have hv : 41*N ≤ 100*(N-v.natAbs) := by omega
    have mul : 1681*(M*N) ≤ 10000*((M-u.natAbs)*(N-v.natAbs)) := by
      calc
        _ = 41*M*(41*N) := by ring
        _ ≤ 100*(M-u.natAbs)*(100*(N-v.natAbs)) := Nat.mul_le_mul hu hv
        _ = _ := by ring
    simp only [S,card_product,card_range]
    omega
  have lost (T : Finset (ℕ × ℕ)) (sub : T ⊆ S) (a b : ℕ)
      (ha : a ≤ u.natAbs) (hb : b ≤ v.natAbs)
      (h : ∀ z ∈ T, F (z.1+a,z.2+b) ∉ P) : T.card ≤ W.card := by
    apply card_le_card_of_injOn (fun z => (z.1+a,z.2+b))
    · intro z hz
      obtain ⟨hi,hj⟩ := mem_product.mp (sub hz)
      have xi := mem_range.mp hi
      have xj := mem_range.mp hj
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr ?_,mem_range.mpr ?_⟩,h z hz⟩
      · change z.1+a < M
        omega
      · change z.2+b < N
        omega
    · intro z _ w _ eq
      exact Prod.ext (Nat.add_right_cancel (congrArg Prod.fst eq))
        (Nat.add_right_cancel (congrArg Prod.snd eq))
  let R := fun z : ℕ × ℕ => F (z.1+u.toNat,z.2+v.toNat) ∈ P
  by_contra no
  have l := lost (S.filter R) (filter_subset _ _) (-u).toNat (-v).toNat
    (by omega) (by omega) (fun z hz p => no ⟨z.1,z.2,(mem_filter.mp hz).2,p⟩)
  have r := lost (S.filter (fun z => ¬R z)) (filter_subset _ _) u.toNat v.toNat
    (by omega) (by omega) (fun z hz => (mem_filter.mp hz).2)
  have split := card_filter_add_card_filter_not (s:=S) R
  omega

lemma grid_row {P : Finset ℝ²} (o e f : ℝ²) {M N : ℕ} (pn : 1 ≤ N)
    (grid : ∀ p ∈ P, ∃ i : ℕ, i < M ∧ ∃ j : ℕ, j < N ∧ p = o+i • e+j • f)
    (pos : 0 < P.card) (bad : diam (P : Set ℝ²) < (P.card : ℝ)-1)
    (lines : ∀ A ⊆ P, Collinear ℝ (A : Set ℝ²) → 10000*A.card < P.card) :
    10000 < N ∧ ∃ k : ℕ, P.card ≤ N*k ∧ ((k:ℝ)-1)*‖e‖ ≤ P.card := by
  classical
  let g := fun j i : ℕ => o+i • e+j • f
  let I := fun j => (range M).filter (fun i => g j i ∈ P)
  let R := fun j => (I j).image (g j)
  have cov : P ⊆ (range N).biUnion R := by
    intro p hp
    obtain ⟨i,hi,j,hj,eq⟩ := grid p hp
    have h : g j i ∈ P := by change o+i • e+j • f ∈ P; exact eq ▸ hp
    exact mem_biUnion.mpr ⟨j,mem_range.mpr hj,mem_image.mpr
      ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,h⟩,eq.symm⟩⟩
  obtain ⟨j,_,maximal⟩ := (range N).exists_max_image (fun j => (R j).card)
    (show (range N).Nonempty from ⟨0,mem_range.mpr pn⟩)
  have lower := (card_le_card cov).trans (card_biUnion_le_card_mul (range N) R _ maximal)
  rw [card_range] at lower
  have sub : R j ⊆ P := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact (mem_filter.mp hi).2
  have line : Collinear ℝ (R j : Set ℝ²) := by
    refine (collinear_iff_exists_forall_eq_smul_vadd _).mpr ⟨o+j • f,e,?_⟩
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (show p ∈ R j from hp)
    refine ⟨(i:ℝ),?_⟩
    rw [vadd_eq_add,Nat.cast_smul_eq_nsmul]
    unfold g
    abel
  refine ⟨?_,(R j).card,lower,?_⟩
  · by_contra! h
    exact (lines _ sub line).not_ge (lower.trans (Nat.mul_le_mul_right _ h))
  have ri : (R j).card ≤ (I j).card := card_image_le
  have ne : (I j).Nonempty := card_pos.mp
    ((Nat.pos_of_mul_pos_left (pos.trans_le lower)).trans_le ri)
  let a := (I j).min' ne
  let b := (I j).max' ne
  have ha : a ∈ I j := min'_mem _ _
  have hb : b ∈ I j := max'_mem _ _
  have ab : a ≤ b := min'_le _ _ hb
  have box : I j ⊆ Icc a b := fun i hi => mem_Icc.mpr ⟨min'_le _ _ hi,le_max' _ _ hi⟩
  have num := ri.trans (card_le_card box)
  rw [Nat.card_Icc] at num
  have cnt : ((R j).card : ℝ)+a ≤ (b:ℝ)+1 := by
    exact_mod_cast (show (R j).card+a ≤ b+1 by omega)
  have delta : dist (g j b) (g j a) = ((b:ℝ)-a)*‖e‖ := by
    have eq : g j b-g j a = ((b:ℝ)-a) • e := by
      rw [sub_smul,Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul]
      unfold g
      abel
    rw [dist_eq_norm,eq,norm_smul,Real.norm_eq_abs,abs_of_nonneg
      (sub_nonneg.mpr (Nat.cast_le.mpr ab))]
  have st : dist (g j b) (g j a) ≤ diam (P : Set ℝ²) :=
    dist_le_diam_of_mem P.finite_toSet.isBounded (mem_filter.mp hb).2 (mem_filter.mp ha).2
  calc
    _ ≤ ((b:ℝ)-a)*‖e‖ := mul_le_mul_of_nonneg_right (by linarith only [cnt]) (norm_nonneg _)
    _ ≤ _ := by linarith only [delta,st,bad]

lemma grid_step {n M N k : ℕ} {r : ℝ} (pn : 1 ≤ N) (lm : 10000 < M)
    (occ : 11*M*N ≤ 12*n) (many : n ≤ N*k) (span : ((k:ℝ)-1)*r ≤ n) :
    r ≤ 1.001*(N:ℝ) := by
  have sz : 1001*N ≤ n := by
    have c : (11*10000)*N ≤ 12*n :=
      (Nat.mul_le_mul_right N (Nat.mul_le_mul_left 11 lm.le)).trans occ
    omega
  have kpos : 1001 ≤ k := Nat.le_of_mul_le_mul_left
    (show N*1001 ≤ N*k by rw [mul_comm N 1001]; exact sz.trans many) pn
  have c : 1001*(N:ℝ) ≤ n := by exact_mod_cast sz
  have d : (n:ℝ) ≤ (N:ℝ)*k := by exact_mod_cast many
  have q : (1001:ℝ) ≤ k := by exact_mod_cast kpos
  apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ)-1 by linarith only [q])
  linarith only [span,c,d]

lemma grid_to_abs {z : ℤ} {M : ℕ} (g : |(z:ℝ)| ≤ 0.59*(M:ℝ)) :
    100*z.natAbs ≤ 59*M := by
  have h : 100*(z.natAbs:ℝ) ≤ 59*(M:ℝ) := by
    rw [Nat.cast_natAbs,Int.cast_abs]
    linarith only [g]
  exact_mod_cast h

lemma index_delta (i : ℕ) (u : ℤ) (e : ℝ²) :
    (i+u.toNat) • e - (i+(-u).toNat) • e = u • e := by
  have eq : ((i+u.toNat:ℕ):ℤ)-((i+(-u).toNat:ℕ):ℤ)=u := by omega
  exact (by simpa only [sub_smul,natCast_zsmul] using congrArg (fun a : ℤ => a • e) eq)

theorem grid_realize {P : Finset ℝ²} (o e f : ℝ²) {M N : ℕ} (pm : 1 ≤ M) (pn : 1 ≤ N)
    (grid : ∀ p ∈ P, ∃ i : ℕ, i < M ∧ ∃ j : ℕ, j < N ∧ p = o+i • e+j • f)
    (occ : 11*M*N ≤ 12*P.card) (sz : 10^100 ≤ P.card)
    (bad : diam (P : Set ℝ²) < (P.card : ℝ)-1)
    (lines : ∀ A ⊆ P, Collinear ℝ (A : Set ℝ²) → 10000*A.card < P.card) :
    ‖e‖ ≤ 1.001*(N:ℝ) ∧ ‖f‖ ≤ 1.001*(M:ℝ) ∧
    ∀ i j : ℤ, |(i:ℝ)| ≤ 0.59*(M:ℝ) → |(j:ℝ)| ≤ 0.59*(N:ℝ) →
      ∃ p ∈ P, ∃ q ∈ P, p-q=i • e+j • f := by
  classical
  have pos : 0 < P.card := (show 0 < (10:ℕ)^100 by positivity).trans_le sz
  have swap : ∀ p ∈ P, ∃ j : ℕ, j < N ∧ ∃ i : ℕ, i < M ∧ p = o+j • f+i • e := by
    intro p hp
    obtain ⟨i,hi,j,hj,eq⟩ := grid p hp
    exact ⟨j,hj,i,hi,eq.trans (add_right_comm _ _ _)⟩
  obtain ⟨nn,k,k1,k2⟩ := grid_row o e f pn grid pos bad lines
  obtain ⟨mm,l,l1,l2⟩ := grid_row o f e pm swap pos bad lines
  have occ' : 11*N*M ≤ 12*P.card := by rw [mul_right_comm]; exact occ
  refine ⟨grid_step pn mm occ k1 k2,grid_step pm nn occ' l1 l2,?_⟩
  intro u v gu gv
  let F := fun z : ℕ × ℕ => o+z.1 • e+z.2 • f
  rw [mul_assoc] at occ
  obtain ⟨i,j,hp,hq⟩ := grid_overlap F grid occ pos u v (grid_to_abs gu) (grid_to_abs gv)
  refine ⟨_,hp,_,hq,?_⟩
  change (o+(i+u.toNat) • e+(j+v.toNat) • f) -
    (o+(i+(-u).toNat) • e+(j+(-v).toNat) • f) = u • e+v • f
  rw [←index_delta i u e,←index_delta j v f]
  abel

lemma phase_near (x : ℝ) {r : ℝ} (pr : 0 < r) (j : ℤ) :
    ∃ i : ℤ, 0 ≤ i*r+j*x ∧ i*r+j*x < r := by
  let t := (j:ℝ)*x/r
  refine ⟨-⌊t⌋,?_⟩
  push_cast
  have lo : (⌊t⌋:ℝ)*r ≤ j*x := (le_div_iff₀ pr).mp (Int.floor_le t)
  have hi : (j:ℝ)*x < ((⌊t⌋:ℝ)+1)*r := (div_lt_iff₀ pr).mp (Int.lt_floor_add_one t)
  constructor <;> linarith only [lo,hi]

lemma phase_rows {R H : ℝ} (ph : 0 < H) (small : 1000*H ≤ R) :
    ∃ j : ℤ, 58*R ≤ 100*(j:ℝ)*H ∧ 200*((j+1:ℤ):ℝ)*H ≤ 117*R := by
  let t := (58*R/100)/H
  refine ⟨⌈t⌉,?_⟩
  have lo : 58*R/100 ≤ (⌈t⌉:ℝ)*H := (div_le_iff₀ ph).mp (Int.le_ceil t)
  have hi : ((⌈t⌉:ℝ)-1)*H < 58*R/100 := (lt_div_iff₀ ph).mp
    (show (⌈t⌉:ℝ)-1 < t by linarith only [Int.ceil_lt_add_one t])
  push_cast
  constructor <;> linarith only [lo,hi,ph,small]

lemma phase_incompatible {x r : ℝ} (pr : 0 < r) (j : ℤ)
    (first : ∃ i : ℤ, 2*(i*r+j*x)=r)
    (next : ∃ k : ℤ, 2*(k*r+((j+1:ℤ):ℝ)*x)=r) : False := by
  obtain ⟨i,hi⟩ := first
  obtain ⟨k,hk⟩ := next
  push_cast at hk
  have eq : ((2*(i-j*(k-i)):ℤ):ℝ) = 1 := by
    apply mul_right_cancel₀ pr.ne'
    push_cast
    linear_combination ((j:ℝ)+1)*hi-(j:ℝ)*hk
  have one : 2*(i-j*(k-i))=1 := by exact_mod_cast eq
  omega

lemma phase_reduced {r H R : ℝ} (pr : 0 < r) (ph : 0 < H)
    (size : 10^10 ≤ R) (vol : r*H ≤ 1.001*R) (red : 3*r^2 ≤ 4*H^2) :
    r^2 ≤ 1.16*R := by
  have pos : 0 < R := by linarith only [size]
  rw [←sq_le_sq₀ (sq_nonneg _) (by positivity)]
  have e := pow_le_pow_left₀ (mul_nonneg pr.le ph.le) vol 2
  linarith only [e,mul_le_mul_of_nonneg_right red (sq_nonneg r),sq_nonneg R]

lemma phase_radii {r R y a : ℝ}
    (size : 10^10 ≤ R) (red : r^2 ≤ 1.16*R)
    (low : 58*R ≤ 100*y) (high : 200*y ≤ 117*R) (short : a^2 ≤ r^2) :
    y ≤ Real.sqrt (a^2+y^2) ∧ Real.sqrt (a^2+y^2) < y+1 ∧
      Real.sqrt (a^2+y^2) ≤ 0.59*R := by
  have py : 0 ≤ y := by linarith only [size,low]
  have e := Real.sq_sqrt (show 0 ≤ a^2+y^2 by positivity)
  have ps := Real.sqrt_nonneg (a^2+y^2)
  have l : y ≤ Real.sqrt (a^2+y^2) :=
    (sq_le_sq₀ py ps).mp (by linarith only [e,sq_nonneg a])
  have h : Real.sqrt (a^2+y^2) < y+1 :=
    (sq_lt_sq₀ ps (by positivity)).mp (by linarith only [e,red,low,short])
  exact ⟨l,h,by linarith only [size,high,h]⟩

theorem phase_bound {r H R x : ℝ} (pr : 0 < r) (ph : 0 < H)
    (size : 10^10 ≤ R) (vol : r*H ≤ 1.001*R) (red : 3*r^2 ≤ 4*H^2)
    (sep : ∀ i j i' j' : ℤ, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      a^2=((i:ℝ)*r+(j:ℝ)*x)^2+((j:ℝ)*H)^2 →
      b^2=((i':ℝ)*r+(j':ℝ)*x)^2+((j':ℝ)*H)^2 →
      a ≤ 0.59*R → b ≤ 0.59*R → a ≠ b → 1 ≤ |a-b|) :
    R/1000 < H := by
  have red' := phase_reduced pr ph size vol red
  have mid (j : ℤ) (low : 58*R ≤ 100*((j:ℝ)*H)) (high : 200*((j:ℝ)*H) ≤ 117*R) :
      ∃ i : ℤ, 2*(i*r+j*x)=r := by
    obtain ⟨i,lo,hi⟩ := phase_near x pr j
    let a := (i:ℝ)*r+(j:ℝ)*x
    let y := (j:ℝ)*H
    change 0 ≤ a at lo
    change a < r at hi
    have near := phase_radii size red' low high (pow_le_pow_left₀ lo hi.le 2)
    have near' := phase_radii size red' low high (a:=a-r) (by
      rw [show (a-r)^2=(r-a)^2 by ring]
      exact pow_le_pow_left₀ (sub_nonneg.mpr hi.le) (sub_le_self _ lo) 2)
    have one := Real.sq_sqrt (show 0 ≤ a^2+y^2 by positivity)
    have two := Real.sq_sqrt (show 0 ≤ (a-r)^2+y^2 by positivity)
    have step : ((i-1:ℤ):ℝ)*r+(j:ℝ)*x=a-r := by unfold a; push_cast; ring
    have eq : Real.sqrt (a^2+y^2) = Real.sqrt ((a-r)^2+y^2) := by
      by_contra ne
      have gap := sep i j (i-1) j _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) one
        (by rw [step];exact two) near.2.2 near'.2.2 ne
      apply gap.not_gt
      apply abs_lt.mpr
      unfold y a
      constructor <;> linarith only [near.1,near.2.1,near'.1,near'.2.1]
    rw [eq] at one
    refine ⟨i,?_⟩
    change 2*a=r
    apply mul_right_cancel₀ pr.ne'
    linarith only [one,two]
  by_contra! small
  obtain ⟨j,left,right⟩ := phase_rows ph (show 1000*H ≤ R by linarith only [small])
  push_cast at right
  apply phase_incompatible (x:=x) pr j
  · apply mid j <;> linarith only [left,right,ph]
  apply mid (j+1)
  · push_cast
    linarith only [left,ph]
  push_cast
  linarith only [right]

/-- The short projected pair can always be found near many other points,
uniformly in the projection and in the chosen local population. -/
theorem projected_cluster {P : Finset ℝ²} (X : ℝ² → ℝ)
    (lip : ∀ p q, |X p-X q| ≤ dist p q)
    (bad : diam (P : Set ℝ²) < (P.card : ℝ)-1) (k : ℕ) (pos : 1 ≤ k) (size : k ≤ P.card) :
    ∃ B ⊆ P, k ≤ B.card ∧ (∀ p ∈ B, ∀ q ∈ B, |X p-X q| ≤ 4*(k : ℝ)^2) ∧
      ∃ p ∈ B, ∃ q ∈ B, p ≠ q ∧ |X p-X q| < 1 := by
  classical
  by_contra! none
  have count (A : Finset ℝ²) (sub : A ⊆ P) (l u : ℝ) (le : l ≤ u)
      (x : ∀ p ∈ A, l ≤ X p ∧ X p ≤ u) :
      (A.card : ℝ) ≤ u-l+k ∧ (k ≤ A.card → (A.card : ℝ) ≤ u-l+1) := by
    induction A using Finset.strongInductionOn generalizing l u with
    | _ A ih =>
      by_cases sz : k ≤ A.card
      · suffices bound : (A.card : ℝ) ≤ u-l+1 by
          exact ⟨by linarith [show 1 ≤ (k : ℝ) by exact_mod_cast pos], fun _ => bound⟩
        by_contra! fail
        have nk : 1 ≤ (k : ℝ) := by exact_mod_cast pos
        have pp : 0 ≤ 2*(k : ℝ) := by positivity
        have conn := LineOnly.interval_chain A X pp (LineOnly.split_interval A X (K:=(k : ℝ))
          (by positivity) x (fun S ss a b h r => (ih S ss (ss.1.trans sub) a b h r).1)
          (by linarith))
        have sep (p) (hp : p ∈ A) (q) (hq : q ∈ A) (ne : p ≠ q) : 1 ≤ |X p-X q| := by
          by_contra! gap
          let B := A.filter (fun z => |X p-X z| ≤ (k : ℝ)*(2*k))
          have num : k ≤ B.card := LineOnly.walk_ball A X pp conn hp k sz
          have small (a) (ha : a ∈ B) (b) (hb : b ∈ B) :
              |X a-X b| ≤ 4*(k : ℝ)^2 := by
            have tri := abs_sub_le (X a) (X p) (X b)
            rw [abs_sub_comm (X a) (X p)] at tri
            linarith only [tri,(mem_filter.mp ha).2,(mem_filter.mp hb).2]
          have bp : p ∈ B := mem_filter.mpr ⟨hp,by rw [sub_self,abs_zero]; positivity⟩
          have bq : q ∈ B := mem_filter.mpr ⟨hq,by nlinarith⟩
          exact gap.not_ge (none B ((filter_subset _ A).trans sub) num small p bp q bq ne)
        linarith [interval A X zero_lt_one sep l u (by linarith) x]
      · have lt : (A.card : ℝ) < k := by exact_mod_cast Nat.lt_of_not_ge sz
        exact ⟨by linarith,fun h => False.elim (sz h)⟩
  obtain ⟨a,ha,low⟩ := P.exists_min_image X (card_pos.mp (pos.trans size))
  let D := diam (P : Set ℝ²)
  have lim := count P (Subset.refl P) (X a) (X a+D) (le_add_of_nonneg_right diam_nonneg)
    (by
      intro z hz
      have d : dist z a ≤ D := dist_le_diam_of_mem P.finite_toSet.isBounded hz ha
      exact ⟨low z hz,by linarith [(abs_le.mp (lip z a)).2]⟩)
  change D < _ at bad
  linarith [(lim.2 size)]

/-- Any number of parallel rows, with at most two occupied locally in projection. -/
theorem local_rows {P : Finset ℝ²} (s : DistancesSeparated P)
    (X Y : ℝ² → ℝ) (xy : ∀ p q, dist p q ^ 2 = (X p-X q)^2+(Y p-Y q)^2)
    (size : 5 ≤ P.card)
    (gap : ∀ p ∈ P, ∀ q ∈ P, Y p ≠ Y q → 20001 ≤ |Y p-Y q|)
    (few : ∀ B ⊆ P, (∀ p ∈ B, ∀ q ∈ B, |X p-X q| ≤ 100) → (B.image Y).card ≤ 2) :
    (P.card : ℝ)-1 ≤ diam (P : Set ℝ²) := by
  classical
  by_contra! bad
  have lip (p q) : |X p-X q| ≤ dist p q := by
    nlinarith only [xy p q,sq_abs (X p-X q),sq_nonneg (Y p-Y q),
      abs_nonneg (X p-X q),dist_nonneg (x:=p) (y:=q)]
  obtain ⟨B,sub,num,small,p,hp,q,hq,ne,h⟩ := projected_cluster X lip bad 5 (by decide) size
  norm_num at small
  have diff : Y p ≠ Y q := by
    intro e
    have t := xy p q
    rw [e,sub_self,← sq_abs (X p-X q)] at t
    nlinarith only [t,positive_gap s (sub hp) (sub hq) ne,h,abs_nonneg (X p-X q)]
  have sb : DistancesSeparated B := fun a b c d ha hb hc hd =>
    s a b c d (sub ha) (sub hb) (sub hc) (sub hd)
  have cap := LineOnly.sparse_slab sb xy (by norm_num : (0:ℝ) ≤ 100) small hp hq
    (by linarith [gap p (sub hp) q (sub hq) diff])
  have bound := few B sub small
  omega

/-- A large row spacing and the short-projection condition force the
sharp diameter bound, regardless of the total number of rows used. -/
theorem phase_rows_bound {P : Finset ℝ²} (s : DistancesSeparated P)
    (X Y : ℝ² →+ ℝ) (xy : ∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2)
    (size : 5 ≤ P.card) {H : ℝ} (high : 20001 ≤ H)
    (rows : ∀ p ∈ P, ∀ q ∈ P, ∃ d : ℤ, Y (p-q)=(d:ℝ)*H ∧
      (|X (p-q)| ≤ 100 → |(d:ℝ)| < 2)) :
    (P.card:ℝ)-1 ≤ diam (P : Set ℝ²) := by
  classical
  have ph : 0 < H := by linarith only [high]
  refine local_rows s X Y xy size ?_ ?_
  · intro p hp q hq ne
    obtain ⟨d,eq,_⟩ := rows p hp q hq
    rw [map_sub] at eq
    have nd : d ≠ 0 := by
      intro z
      apply ne
      rw [z,Int.cast_zero,zero_mul] at eq
      exact sub_eq_zero.mp eq
    have ad : (1:ℝ) ≤ |(d:ℝ)| := by
      have ad0 : (0:ℤ) < |d| := abs_pos.mpr nd
      have k : (1:ℤ) ≤ |d| := by omega
      exact_mod_cast k
    rw [eq,abs_mul,abs_of_pos ph]
    exact high.trans (le_mul_of_one_le_left ph.le ad)
  intro B inc span
  rcases B.eq_empty_or_nonempty with e|pos
  · simp [e]
  obtain ⟨p,hp,minim⟩ := B.exists_min_image Y pos
  apply le_trans _ (card_le_two (a:=Y p) (b:=Y p+H))
  apply card_le_card
  intro t ht
  obtain ⟨q,hq,rfl⟩ := mem_image.mp ht
  obtain ⟨d,eq,bnd⟩ := rows q (inc hq) p (inc hp)
  rw [map_sub] at eq bnd
  have d0 : 0 ≤ (d:ℝ) := nonneg_of_mul_nonneg_left
    (eq ▸ (sub_nonneg.mpr (minim q hq))) ph
  have d2 := (abs_lt.mp (bnd (span q hq p hp))).2
  have k : 0 ≤ d := by exact_mod_cast d0
  have k' : d < 2 := by exact_mod_cast d2
  rcases (show d=0 ∨ d=1 by omega) with e|e
  · rw [e,Int.cast_zero,zero_mul] at eq
    exact mem_insert.mpr (Or.inl (sub_eq_zero.mp eq))
  rw [e,Int.cast_one,one_mul] at eq
  exact mem_insert.mpr (Or.inr (mem_singleton.mpr (by linarith only [eq])))

lemma phase_small {r H R x : ℝ} (pr : 0 < r) (ph : 0 < H)
    (size : 10^10 ≤ R) (vol : r*H ≤ 1.001*R) (large : R/1000 < H)
    (sep : ∀ i i' : ℤ, |(i:ℝ)*r+x| ≤ 3000 → |(i':ℝ)*r+x| ≤ 3000 →
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      a^2=((i:ℝ)*r+x)^2+H^2 → b^2=((i':ℝ)*r+x)^2+H^2 →
      a ≠ b → 1 ≤ |a-b|) : False := by
  have small : r < 1001 := by
    apply lt_of_mul_lt_mul_right _ ph.le
    linarith only [vol,large]
  obtain ⟨i,lo,hi⟩ := phase_near x pr 1
  rw [Int.cast_one,one_mul] at lo hi
  let u := (i:ℝ)*r+x
  let v := ((i+1:ℤ):ℝ)*r+x
  have uv : u < v := by
    unfold u v
    push_cast
    linarith only [pr]
  have top : v ≤ 3000 := by
    unfold v
    push_cast
    linarith only [hi,small]
  have fu : |u| ≤ 3000 := by rw [abs_of_nonneg lo]; exact uv.le.trans top
  have fv : |v| ≤ 3000 := by rw [abs_of_pos (lo.trans_lt uv)]; exact top
  let a := Real.sqrt (u^2+H^2)
  let b := Real.sqrt (v^2+H^2)
  have pa : 0 ≤ a := Real.sqrt_nonneg _
  have pb : 0 ≤ b := Real.sqrt_nonneg _
  have ea : a^2=u^2+H^2 := Real.sq_sqrt (by positivity)
  have eb : b^2=v^2+H^2 := Real.sq_sqrt (by positivity)
  have lt : a < b := by
    rw [←sq_lt_sq₀ pa pb,ea,eb]
    exact add_lt_add_left ((sq_lt_sq₀ lo (lo.trans uv.le)).mpr uv) _
  have low : H ≤ a := (sq_le_sq₀ ph.le pa).mp (by linarith only [ea,sq_nonneg u])
  have high : b < H+1 := by
    rw [← sq_lt_sq₀ pb (by positivity)]
    linarith only [eb,size,large,pow_le_pow_left₀ (lo.trans uv.le) top 2]
  have gap := sep i (i+1) fu fv a b pa pb ea eb lt.ne
  rw [abs_of_neg (sub_neg.mpr lt)] at gap
  linarith only [low,high,gap]

/-- Area projection onto an arbitrary generator. -/
lemma cross_frame (f : ℝ²) (nf : f ≠ 0) :
    ∃ X Y : ℝ² →+ ℝ, (∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2) ∧
    ∀ p, ‖f‖*Y p = p 0*f 1-p 1*f 0 := by
  have pos := norm_pos_iff.mpr nf
  let X : ℝ² →+ ℝ :=
    { toFun := fun p => (p 0*f 0+p 1*f 1)/‖f‖
      map_zero' := by simp
      map_add' := by intros; simp; ring }
  let Y : ℝ² →+ ℝ :=
    { toFun := fun p => (p 0*f 1-p 1*f 0)/‖f‖
      map_zero' := by simp
      map_add' := by intros; simp; ring }
  refine ⟨X,Y,?_,fun p => mul_div_cancel₀ _ pos.ne'⟩
  intro p q
  have e : ‖f‖^2=f 0^2+f 1^2 := by simpa using sqdist f 0
  simp only [X,Y, AddMonoidHom.coe_mk, ZeroHom.coe_mk, sqdist]
  field_simp
  rw [e]
  ring

lemma grid_delta {P : Finset ℝ²} {o e f : ℝ²} {M N : ℕ}
    (grid : ∀ p ∈ P, ∃ i : ℕ, i < M ∧ ∃ j : ℕ, j < N ∧ p = o+i • e+j • f)
    (p) (hp : p ∈ P) (q) (hq : q ∈ P) :
    ∃ i j : ℤ, |(i:ℝ)| ≤ M ∧ |(j:ℝ)| ≤ N ∧ p-q=i • e+j • f := by
  obtain ⟨i,hi,j,hj,rfl⟩ := grid p hp
  obtain ⟨a,ha,b,hb,rfl⟩ := grid q hq
  have hi' : (i:ℝ) < M := by exact_mod_cast hi
  have ha' : (a:ℝ) < M := by exact_mod_cast ha
  have hj' : (j:ℝ) < N := by exact_mod_cast hj
  have hb' : (b:ℝ) < N := by exact_mod_cast hb
  refine ⟨(i:ℤ)-a,(j:ℤ)-b,?_,?_,?_⟩
  · push_cast
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i,Nat.cast_nonneg (α:=ℝ) a,Nat.cast_nonneg (α:=ℝ) j,Nat.cast_nonneg (α:=ℝ) b]
  · push_cast
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i,Nat.cast_nonneg (α:=ℝ) a,Nat.cast_nonneg (α:=ℝ) j,Nat.cast_nonneg (α:=ℝ) b]
  · rw [sub_smul,sub_smul]
    simp only [natCast_zsmul]
    abel

lemma grid_axis_width {P : Finset ℝ²} (s : DistancesSeparated P)
    (large : 10^100 ≤ P.card) (bad : diam (P : Set ℝ²) < (P.card:ℝ)-1)
    {X Y : ℝ² → ℝ} (xy : ∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2) :
    ∃ p ∈ P, ∃ q ∈ P, (10:ℝ)^10 < |Y p-Y q| := by
  classical
  by_contra! slim
  have sz : (10:ℝ)^100 ≤ P.card := by exact_mod_cast large
  obtain ⟨x,hx,lo⟩ := P.exists_min_image X (card_pos.mp (by omega))
  obtain ⟨y,hy,hi⟩ := P.exists_max_image X (show P.Nonempty from ⟨x,hx⟩)
  have lim := LineOnly.flat_span s xy (by norm_num : 0 ≤ (10:ℝ)^10) slim
    (lo y hy) (fun p hp => ⟨lo p hp,hi p hp⟩) (by linarith only [sz]) (by linarith only [sz])
  exact bad.not_ge lim.1

lemma grid_axis_control {P : Finset ℝ²} (s : DistancesSeparated P)
    (large : 10^100 ≤ P.card) (bad : diam (P : Set ℝ²) < (P.card:ℝ)-1)
    (e f : ℝ²) (nf : f ≠ 0) (M : ℕ)
    (grid : ∀ p ∈ P, ∀ q ∈ P, ∃ i j : ℤ, |(i:ℝ)| ≤ M ∧ p-q=i • e+j • f) :
    (10:ℝ)^10 < M*|e 0*f 1-e 1*f 0|/‖f‖ ∧
    ∀ i j : ℤ, |(i:ℝ)| *|e 0*f 1-e 1*f 0| ≤ ‖f‖*‖i • e+j • f‖ := by
  obtain ⟨X,Y,xy,proj⟩ := cross_frame f nf
  have ev (i j : ℤ) :
      ‖f‖*|Y (i • e+j • f)|=|(i:ℝ)| *|e 0*f 1-e 1*f 0| := by
    rw [←abs_of_nonneg (norm_nonneg f),←abs_mul,proj,←abs_mul]
    congr 1
    simp
    ring
  constructor
  · obtain ⟨p,hp,q,hq,far⟩ := grid_axis_width s large bad xy
    obtain ⟨i,j,h,eq⟩ := grid p hp q hq
    rw [← map_sub,eq] at far
    have pos := norm_pos_iff.mpr nf
    rw [lt_div_iff₀ pos,mul_comm]
    exact (mul_lt_mul_of_pos_left far pos).trans_le
      ((ev i j).le.trans (mul_le_mul_of_nonneg_right h (abs_nonneg _)))
  intro i j
  rw [←ev i j]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have a (z) : |Y z| ≤ ‖z‖ := by
    rw [←sq_le_sq₀ (abs_nonneg _) (norm_nonneg _),sq_abs]
    have h := xy z 0
    simp only [dist_zero_right,map_zero,sub_zero] at h
    linarith only [h,sq_nonneg (X z)]
  apply a

lemma lattice_control {P : Finset ℝ²} (s : DistancesSeparated P)
    (large : 10^100 ≤ P.card) (bad : diam (P : Set ℝ²) < (P.card:ℝ)-1)
    {o e f : ℝ²} {M N : ℕ}
    (grid : ∀ p ∈ P, ∃ i : ℕ, i < M ∧ ∃ j : ℕ, j < N ∧ p = o+i • e+j • f)
    (ind : e 0*f 1-e 1*f 0 ≠ 0) (ae : ‖e‖ ≤ 1.001*(N:ℝ)) (af : ‖f‖ ≤ 1.001*(M:ℝ)) :
    ∃ R : ℝ, 10^10 ≤ R ∧ |e 0*f 1-e 1*f 0| ≤ 1.001*R ∧
      ∀ i j : ℤ, |(i:ℝ)| * R ≤ M*‖i • e+j • f‖ ∧ |(j:ℝ)| * R ≤ N*‖i • e+j • f‖ := by
  have ne : e ≠ 0 := fun z => ind (by simp [z])
  have nf : f ≠ 0 := fun z => ind (by simp [z])
  have pe := norm_pos_iff.mpr ne
  have pf := norm_pos_iff.mpr nf
  obtain ⟨a,A⟩ := grid_axis_control s large bad e f nf M (by
    intro p hp q hq
    obtain ⟨i,j,l,_,eq⟩ := grid_delta grid p hp q hq
    exact ⟨i,j,l,eq⟩)
  obtain ⟨b,B⟩ := grid_axis_control s large bad f e ne N (by
    intro p hp q hq
    obtain ⟨i,j,_,l,eq⟩ := grid_delta grid p hp q hq
    exact ⟨j,i,l,eq.trans (add_comm _ _)⟩)
  rw [show f 0*e 1-f 1*e 0= -(e 0*f 1-e 1*f 0) by ring,abs_neg] at b B
  let D := |e 0*f 1-e 1*f 0|
  let R := min ((M:ℝ)*D/‖f‖) ((N:ℝ)*D/‖e‖)
  have low : 10^10 ≤ R := le_min a.le b.le
  refine ⟨R,low,?_,?_⟩
  · unfold R
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1.001)]
    apply le_min
    · rw [←mul_div_assoc,le_div_iff₀ pf]
      unfold D
      linarith only [mul_le_mul_of_nonneg_right af (abs_nonneg (e 0*f 1-e 1*f 0))]
    · rw [←mul_div_assoc,le_div_iff₀ pe]
      unfold D
      linarith only [mul_le_mul_of_nonneg_right ae (abs_nonneg (e 0*f 1-e 1*f 0))]
  intro i j
  constructor
  · apply le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg _))
    rw [←mul_div_assoc,div_le_iff₀ pf]
    unfold D
    linarith only [mul_le_mul_of_nonneg_left (A i j) (Nat.cast_nonneg (α:=ℝ) M)]
  · apply le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg _))
    rw [←mul_div_assoc,div_le_iff₀ pe]
    unfold D
    have t := B j i
    rw [add_comm (j • f)] at t
    linarith only [mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α:=ℝ) N)]

lemma grid_inner {r R c a b D : ℝ} (pr : 10^10 ≤ R) (pc : 0 ≤ c)
    (pd : 2 ≤ |D|) (ha : |a| ≤ c)
    (lim : |D*b-a| * R ≤ c*r) (small : r ≤ |D| * 3100) : |b| ≤ 0.59*c := by
  have h : |D*b-a| * R ≤ c*(|D| * 3100) := lim.trans (mul_le_mul_of_nonneg_left small pc)
  have u : |D*b-a| ≤ c*(|D| * 0.09) := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < 10^10 by norm_num)
    have g := (mul_le_mul_of_nonneg_left pr (abs_nonneg (D*b-a))).trans h
    linarith only [g,mul_nonneg pc (abs_nonneg D)]
  have v : |D| * |b| ≤ |D*b-a|+|a| := by
    rw [←abs_mul]
    simpa using abs_add_le (D*b-a) a
  apply le_of_mul_le_mul_left _ (show 0 < |D| by linarith)
  linarith only [v,u,ha,mul_le_mul_of_nonneg_right pd pc]

lemma grid_boundary {e f : ℝ²} {M N : ℕ} {R H : ℝ} (pr : 10^10 ≤ R)
    (ctrl : ∀ i j : ℤ, |(i:ℝ)| * R ≤ M*‖i • e+j • f‖ ∧ |(j:ℝ)| * R ≤ N*‖i • e+j • f‖)
    (X Y : ℝ² →+ ℝ) (xy : ∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2)
    {z : ℝ²} {a b d : ℤ} (za : z=a • e+b • f) (ma : |(a:ℝ)| ≤ M) (mb : |(b:ℝ)| ≤ N)
    (zx : |X z| ≤ 100) (zy : Y z=(d:ℝ)*H) (pd : 2 ≤ |(d:ℝ)|)
    {w : ℝ²} {i j : ℤ} (wi : w=i • e+j • f) (wx : |X w| ≤ 3000) (wy : Y w=H) :
    |(i:ℝ)| ≤ 0.59*(M:ℝ) ∧ |(j:ℝ)| ≤ 0.59*(N:ℝ) := by
  let u := d • w-z
  have eq : u=(d*i-a) • e+(d*j-b) • f := by
    rw [show u=d • w-z from rfl,wi,za,smul_add,smul_smul,smul_smul,sub_smul,sub_smul]
    abel
  have h : ‖u‖ ≤ |(d:ℝ)| * 3100 := by
    have y : Y u=0 := by simp [u,wy,zy]
    have len := xy u 0
    simp only [map_zero,dist_zero_right,y,sub_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,add_zero] at len
    have r := (sq_eq_sq₀ (norm_nonneg u) (abs_nonneg (X u))).mp (by rw [sq_abs];exact len)
    rw [r,show u=d • w-z from rfl,map_sub,map_zsmul, zsmul_eq_mul]
    have k := abs_sub ((d:ℝ)*X w) (X z)
    rw [abs_mul] at k
    linarith only [k,mul_le_mul_of_nonneg_left wx (abs_nonneg (d:ℝ)),zx,pd]
  obtain ⟨p,q⟩ := ctrl (d*i-a) (d*j-b)
  rw [←eq] at p q
  push_cast at p q
  exact ⟨grid_inner pr (Nat.cast_nonneg _) pd ma p h,
    grid_inner pr (Nat.cast_nonneg _) pd mb q h⟩

/-- The sharp diameter bound in every oblique grid with at most a
twelfth of its sites missing. The generators need not be orthogonal,
and both the angle and the aspect ratio may vary with the size. -/
theorem oblique_grid {P : Finset ℝ²} (s : DistancesSeparated P) (large : 10^2000 ≤ P.card)
    (o e f : ℝ²) (ind : e 0*f 1-e 1*f 0 ≠ 0) {M N : ℕ} (pm : 1 ≤ M) (pn : 1 ≤ N)
    (grid : ∀ p ∈ P, ∃ i : ℕ, i < M ∧ ∃ j : ℕ, j < N ∧ p = o+i • e+j • f)
    (occ : 11*M*N ≤ 12*P.card) : diam (P : Set ℝ²) ≥ (P.card:ℝ)-1 := by
  classical
  by_contra! bad
  have big : 10^100 ≤ P.card :=
    (Nat.pow_le_pow_right (by decide : 0 < 10) (by decide : 100 ≤ 2000)).trans large
  have lines (A) (ha : A ⊆ P) (cl : Collinear ℝ (A : Set ℝ²)) : 10000*A.card < P.card :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (show 10000 ≤ (10:ℕ)^20 by decide))
      (power_lines le_rfl s (by rw [←pow_mul];exact large) bad A ha cl)
  obtain ⟨ae,af,realize⟩ := grid_realize o e f pm pn grid occ big bad lines
  obtain ⟨R,huge,volume,ctrl⟩ := lattice_control s big bad grid ind ae af
  obtain ⟨X,Y,xy,r,H,pr,ph,eq,red,heights,⟨i₀,j₀,xw,yw⟩,i₁,j₁,yv⟩ := reduced_basis e f ind
  have vol := eq.le.trans volume
  let w := i₀ • e+j₀ • f
  let v := i₁ • e+j₁ • f
  let g := fun i j : ℤ => i • w+j • v
  let x := X v
  have ax (i j : ℤ) : X (g i j)=(i:ℝ)*r+(j:ℝ)*x ∧ Y (g i j)=(j:ℝ)*H := by
    simp only [g,map_add,map_zsmul,zsmul_eq_mul,show X w=r from xw,
      show Y w=0 from yw,show Y v=H from yv,mul_zero,zero_add,x]
    exact ⟨trivial,trivial⟩
  have lattice (i j : ℤ) : ∃ a b : ℤ, g i j=a • e+b • f := by
    refine ⟨i*i₀+j*i₁,i*j₀+j*j₁,?_⟩
    unfold g w v
    rw [smul_add,smul_add,smul_smul,smul_smul,smul_smul,smul_smul,add_smul,add_smul]
    abel
  have length (i j : ℤ) (a : ℝ) (pa : 0 ≤ a)
      (sq : a^2=((i:ℝ)*r+(j:ℝ)*x)^2+((j:ℝ)*H)^2) : ‖g i j‖=a := by
    have h := xy (g i j) 0
    simp only [map_zero,sub_zero,dist_zero_right,(ax i j).1,(ax i j).2] at h
    exact (sq_eq_sq₀ (norm_nonneg _) pa).mp (h.trans sq.symm)
  have sep (z z' : ℝ²)
      (h : ∃ p ∈ P, ∃ q ∈ P, p-q=z) (h' : ∃ p ∈ P, ∃ q ∈ P, p-q=z')
      {a b : ℝ} (az : ‖z‖=a) (bz : ‖z'‖=b) (ne : a ≠ b) : 1 ≤ |a-b| := by
    obtain ⟨p,hp,q,hq,rfl⟩ := h
    obtain ⟨u,hu,t,ht,rfl⟩ := h'
    rw [←dist_eq_norm] at az bz
    rw [←az,←bz] at ne ⊢
    exact s p q u t hp hq hu ht ne
  have inside (i j : ℤ) (small : ‖g i j‖ ≤ 0.59*R) : ∃ p ∈ P, ∃ q ∈ P, p-q=g i j := by
    obtain ⟨a,b,eab⟩ := lattice i j
    rw [eab] at small ⊢
    obtain ⟨l,u⟩ := ctrl a b
    have pp : 0 < R := by linarith only [huge]
    apply realize
    · apply le_of_mul_le_mul_right _ pp
      linarith only [l,mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α:=ℝ) M)]
    · apply le_of_mul_le_mul_right _ pp
      linarith only [u,mul_le_mul_of_nonneg_left small (Nat.cast_nonneg (α:=ℝ) N)]
  have high : R/1000 < H := by
    apply phase_bound (x:=x) pr ph huge vol red
    intro i j k l a b pa pb da db sa sb ne
    have aa := length i j a pa da
    have bb := length k l b pb db
    exact sep _ _ (inside i j (aa.le.trans sa)) (inside k l (bb.le.trans sb)) aa bb ne
  apply bad.not_ge
  apply phase_rows_bound s X Y xy (by omega) (show 20001 ≤ H by linarith only [huge,high])
  intro p hp q hq
  obtain ⟨i,j,ai,aj,delta⟩ := grid_delta grid p hp q hq
  obtain ⟨d,hd⟩ := heights i j
  rw [←delta] at hd
  refine ⟨d,hd,?_⟩
  intro near
  by_contra! far
  have layer (k : ℤ) (low : |(k:ℝ)*r+x| ≤ 3000) :
      ∃ u ∈ P, ∃ t ∈ P, u-t=g k 1 := by
    obtain ⟨a,b,eq⟩ := lattice k 1
    obtain ⟨axk,ayk⟩ := ax k 1
    simp only [Int.cast_one,one_mul] at axk ayk
    rw [←axk] at low
    obtain ⟨l,t⟩ := grid_boundary huge ctrl X Y xy delta ai aj near hd far eq low ayk
    rw [eq]
    exact realize a b l t
  apply phase_small (x:=x) pr ph huge vol high
  intro k l sk sl a b pa pb da db ne
  exact sep _ _ (layer k sk) (layer l sl)
    (length k 1 a pa (by simpa using da)) (length l 1 b pb (by simpa using db)) ne


/- Bounded translations repeated at positive density, and arbitrary
positive-density strips of square-root width. No rank bound is assumed.
The argument uses a short local segment at three different densities.
In particular the slack in the final obstruction must be independent
of the size of the patch chosen in straight_patch. -/
namespace E100Local
open scoped Classical

open scoped NNRat

lemma three_bound {P : Finset ℝ²} (ne : P.Nonempty)
    {G : ℕ} (small : (P-P).card ≤ G*P.card) :
    (P+P-P).card ≤ G^3*P.card := by
  have h := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub ne P 2 1
  rw [two_nsmul,one_nsmul,show 2+1=(3:ℕ) by decide] at h
  have p : (0:ℚ≥0) < P.card := by exact_mod_cast card_pos.mpr ne
  have q : ((P-P).card:ℚ≥0) / P.card ≤ G := by
    rw [div_le_iff₀ p]
    exact_mod_cast small
  have k : ((P+P-P).card:ℚ≥0) ≤ (G:ℚ≥0)^3*P.card :=
    h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) q 3) p.le)
  exact_mod_cast k

/-- An arbitrary bounded portion of P−P obeys a one-dimensional
packing estimate. The fibers of addition inject into a subset of P
of the same diameter, so local_growth applies. -/
theorem local_difference {P : Finset ℝ²} (sep : DistancesSeparated P)
    {u v : ℝ²} (hu : u ∈ P) (hv : v ∈ P) (ne : u ≠ v)
    {G : ℕ} (small : (P-P).card ≤ G*P.card)
    {D : Finset ℝ²} (sub : D ⊆ P-P) {d : ℝ} (pd : 0 ≤ d)
    (bound : ∀ x ∈ D, ∀ y ∈ D, dist x y ≤ d) :
    (D.card:ℝ) ≤ (G:ℝ)^3*((d+1)*(4*dist u v+2)) := by
  let f := fun z : ℝ² × ℝ² => z.1+z.2
  have into (z) (hz : z ∈ D ×ˢ P) : f z ∈ P+P-P := by
    obtain ⟨hd,hp⟩ := mem_product.mp hz
    obtain ⟨a,ha,b,hb,e⟩ := Finset.mem_sub.mp (sub hd)
    exact Finset.mem_sub.mpr ⟨a+z.2,add_mem_add ha hp,b,hb,by unfold f; rw [←e]; abel⟩
  have cost (x) (_hx : x ∈ P+P-P) :
      (((D ×ˢ P).filter (fun z => f z=x)).card:ℝ) ≤ (d+1)*(4*dist u v+2) := by
    let K := (D ×ˢ P).filter (fun z => f z=x)
    have same {p q} (hp : p ∈ K) (hq : q ∈ K) : p.1+p.2=q.1+q.2 :=
      (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
    have inj : Set.InjOn Prod.snd (K : Set (ℝ² × ℝ²)) := by
      intro p hp q hq e
      have h := same hp hq
      rw [e] at h
      exact Prod.ext (add_right_cancel h) e
    have inc : K.image Prod.snd ⊆ P := by
      intro y hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      exact (mem_product.mp (mem_filter.mp hz).1).2
    change (K.card:ℝ) ≤ _
    rw [←card_image_of_injOn inj]
    refine local_growth sep inc hu hv ne pd ?_
    intro a ha b hb
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ha
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
    have e : p.2-q.2=q.1-p.1 := sub_eq_sub_iff_add_eq_add.mpr (by
      rw [add_comm p.2,same hp hq])
    rw [dist_eq_norm,e,←dist_eq_norm]
    exact bound _ (mem_product.mp (mem_filter.mp hq).1).1 _
      (mem_product.mp (mem_filter.mp hp).1).1
  have b := count_bins (D ×ˢ P) (P+P-P) f into cost
  rw [card_product,Nat.cast_mul] at b
  have pp : 0 < (P.card:ℝ) := by exact_mod_cast card_pos.mpr (show P.Nonempty from ⟨u,hu⟩)
  have h : ((P+P-P).card:ℝ) ≤ (G:ℝ)^3*P.card := by
    exact_mod_cast three_bound ⟨u,hu⟩ small
  apply le_of_mul_le_mul_right _ pp
  exact b.trans ((mul_le_mul_of_nonneg_right h (by positivity)).trans_eq (by ring))


lemma interval_cell {S : Finset ℝ²} (f : ℝ² → ℝ)
    {k Q : ℕ} (pk : 0 < k) (pq : 0 < Q) (bound : k*Q ≤ S.card)
    {W : ℝ} (pw : 0 < W) (span : ∀ x ∈ S, ∀ y ∈ S, f x-f y < k*W) :
    ∃ T ⊆ S, T.card = Q ∧ ∀ x ∈ T, ∀ y ∈ T, |f x-f y| ≤ W := by
  classical
  obtain ⟨a,ha,mn⟩ := S.exists_min_image f (card_pos.mp ((Nat.mul_pos pk pq).trans_le bound))
  let g := fun x => ⌊(f x-f a)/W⌋₊
  have lo (x) (hx : x ∈ S) : (g x : ℝ)*W ≤ f x-f a :=
    (le_div_iff₀ pw).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr (mn x hx)) pw.le))
  have into (x) (hx : x ∈ S) : g x ∈ range k := by
    have u : (g x:ℝ) < k := lt_of_mul_lt_mul_right
      ((lo x hx).trans_lt (span x hx a ha)) pw.le
    exact mem_range.mpr (by exact_mod_cast u)
  obtain ⟨V,sub,many,t,_,hg⟩ := bucket S (range k) ⟨0,mem_range.mpr pk⟩ g into
  rw [card_range] at many
  obtain ⟨T,inc,eq⟩ := exists_subset_card_eq (Nat.le_of_mul_le_mul_left (bound.trans many) pk)
  have area (x) (hx : x ∈ T) : (t:ℝ)*W ≤ f x-f a ∧ f x-f a < (t+1:ℝ)*W := by
    rw [←hg x (inc hx)]
    exact ⟨lo x (sub (inc hx)),(div_lt_iff₀ pw).mp (Nat.lt_floor_add_one _)⟩
  refine ⟨T,inc.trans sub,eq,?_⟩
  intro x hx y hy
  obtain ⟨l,h⟩ := area x hx
  obtain ⟨r,k'⟩ := area y hy
  exact abs_le.mpr (by constructor <;> linarith only [l,h,r,k'])

lemma starts_close {P S : Finset ℝ²} (sep : DistancesSeparated P)
    (inc : S ⊆ P) {v : ℝ²} (nv : v ≠ 0) (hit : ∀ x ∈ S, x+v ∈ P)
    (x) (hx : x ∈ S) (y) (hy : y ∈ S)
    {d : ℝ} (low : 0 ≤ v 0*x 0+v 1*x 1-(v 0*y 0+v 1*y 1))
    (high : v 0*x 0+v 1*x 1-(v 0*y 0+v 1*y 1) ≤ d) :
    dist x y ≤ d+dist v 0^2 := by
  have e : dist (x+v) y^2=dist x y^2+dist v 0^2+
      2*(v 0*x 0+v 1*x 1-(v 0*y 0+v 1*y 1)) := by
    simp only [sqdist,PiLp.add_apply,PiLp.zero_apply]
    ring
  have lt : dist x y < dist (x+v) y := by
    rw [←sq_lt_sq₀ dist_nonneg dist_nonneg]
    linarith only [e,low,sq_pos_of_pos (dist_pos.mpr nv)]
  have gap := sep _ _ _ _ (hit x hx) (inc hy) (inc hx) (inc hy) lt.ne'
  rw [abs_of_pos (sub_pos.mpr lt)] at gap
  have next := pow_le_pow_left₀ (show 0 ≤ dist x y+1 by positivity)
    (show dist x y+1 ≤ dist (x+v) y by linarith only [gap]) 2
  linarith only [next,e,high,sq_nonneg (dist v 0)]

lemma patch {P S : Finset ℝ²} (sep : DistancesSeparated P)
    (bad : diam (P : Set ℝ²) < (P.card : ℝ)-1)
    (inc : S ⊆ P) {v : ℝ²} (nv : v ≠ 0) (hit : ∀ x ∈ S, x+v ∈ P)
    {H Q : ℕ} (ph : 0 < H) (pq : 0 < Q)
    (short : dist v 0 < H) (many : P.card ≤ H*S.card) (large : Q ≤ S.card) :
    ∃ T ⊆ S, T.card = Q ∧
      ∀ x ∈ T, ∀ y ∈ T, dist x y ≤ 2*(H:ℝ)^2*Q+(H:ℝ)^2 := by
  let f := fun x : ℝ² => v 0*x 0+v 1*x 1
  have lip (x y) : |f x-f y| ≤ dist v 0*dist x y := by
    rw [←sq_le_sq₀ (abs_nonneg _) (by positivity),sq_abs,mul_pow]
    simp only [f,sqdist,PiLp.zero_apply]
    linarith only [sq_nonneg (v 0*(x 1-y 1)-v 1*(x 0-y 0))]
  let k := S.card/Q
  have pk : 0 < k := Nat.div_pos large pq
  have n : P.card ≤ H*(2*(k*Q)) := by
    have d : S.card < Q*(k+1) := Nat.lt_mul_div_succ _ pq
    have qle : Q ≤ k*Q := Nat.le_mul_of_pos_left _ pk
    rw [mul_add,mul_one,mul_comm Q k] at d
    exact many.trans (Nat.mul_le_mul_left _ (by omega))
  have span (x) (hx : x ∈ S) (y) (hy : y ∈ S) :
      f x-f y < k*(2*(H:ℝ)^2*Q) := by
    have m : dist x y < H*(2*((k:ℝ)*Q)) :=
      (dist_le_diam_of_mem P.finite_toSet.isBounded (inc hx) (inc hy)).trans_lt
        ((show diam (P : Set ℝ²) < (P.card:ℝ) by linarith only [bad]).trans_le
          (by exact_mod_cast n))
    calc
      _ ≤ dist v 0*dist x y := (le_abs_self _).trans (lip x y)
      _ ≤ (H:ℝ)*dist x y := mul_le_mul_of_nonneg_right short.le dist_nonneg
      _ < (H:ℝ)*(H*(2*((k:ℝ)*Q))) := mul_lt_mul_of_pos_left m (by positivity)
      _ = _ := by ring
  obtain ⟨T,sub,eq,close⟩ := interval_cell f pk pq (Nat.div_mul_le_self _ _)
    (by positivity) span
  refine ⟨T,sub,eq,?_⟩
  intro x hx y hy
  have b := pow_le_pow_left₀ dist_nonneg short.le 2
  have near := abs_le.mp (close x hx y hy)
  refine le_trans ?_ (add_le_add le_rfl b)
  rcases le_total (f y) (f x) with e|e
  · exact starts_close sep inc nv hit x (sub hx) y (sub hy) (sub_nonneg.mpr e) near.2
  rw [dist_comm]
  exact starts_close sep inc nv hit y (sub hy) x (sub hx) (sub_nonneg.mpr e)
    (by change f y-f x ≤ _; linarith only [near.1])


/-- A patch T with more anchors than the local difference constant
forces a repeated nonzero displacement in B itself. -/
lemma repeat_of_patch (B T : Finset ℝ²) (pos : 0 < B.card)
    (many : (B-T).card + B.card ≤ B.card*T.card)
    {L : ℝ} (short : ∀ p ∈ T, ∀ q ∈ T, dist p q ≤ L) :
    ∃ w : ℝ², w ≠ 0 ∧ dist w 0 ≤ L ∧
      ∃ U ⊆ B, B.card ≤ T.card^2*U.card ∧ (∀ x ∈ U, x+w ∈ B) := by
  classical
  let E := B ×ˢ T
  let f := fun z : ℝ² × ℝ² => z.1-z.2
  let R := fun z => ∃ y ∈ E, z ≠ y ∧ f z=f y
  let D := E.filter R
  let I := E.filter (fun z => ¬R z)
  have bound : I.card ≤ (B-T).card := by
    refine card_le_card_of_injOn f ?_ ?_
    · intro z hz
      obtain ⟨a,b⟩ := mem_product.mp (mem_filter.mp hz).1
      exact sub_mem_sub a b
    intro z hz y hy eq
    exact Classical.byContradiction (fun ne => (mem_filter.mp hz).2
      ⟨y,(mem_filter.mp hy).1,ne,eq⟩)
  have count : B.card ≤ D.card := by
    have sum : D.card+I.card=E.card := card_filter_add_card_filter_not R
    rw [show E.card = B.card*T.card from card_product _ _] at sum
    omega
  have ns : T.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left
    (lt_of_lt_of_le (show 0 < (B-T).card+B.card by omega) many))
  have source (z) (hz : z ∈ D) : ∃ y ∈ E, z ≠ y ∧ f z=f y := (mem_filter.mp hz).2
  choose! g hg neq eq using source
  let key := fun z => (z.2,(g z).2)
  obtain ⟨V,sub,num,⟨t,u⟩,member,constant⟩ := bucket D (T ×ˢ T) (ns.product ns) key
    (fun z hz => mem_product.mpr ⟨(mem_product.mp (mem_filter.mp hz).1).2,
      (mem_product.mp (hg z hz)).2⟩)
  rw [card_product,←sq] at num
  have ne : V.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (pos.trans_le (count.trans num)))
  have val (z) (hz : z ∈ V) : z.2=t ∧ (g z).2=u := Prod.mk.inj (constant z hz)
  have dif : u ≠ t := by
    obtain ⟨z,hz⟩ := ne
    obtain ⟨a,b⟩ := val z hz
    intro ut
    have e : z.2=(g z).2 := by rw [a,b,ut]
    have out := eq z (sub hz)
    unfold f at out
    rw [e] at out
    exact neq z (sub hz) (Prod.ext (sub_left_inj.mp out) e)
  refine ⟨u-t,sub_ne_zero.mpr dif,?_,V.image Prod.fst,?_,?_,?_⟩
  · rw [dist_zero_right,←dist_eq_norm]
    exact short u (mem_product.mp member).2 t (mem_product.mp member).1
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact (mem_product.mp (mem_filter.mp (sub hz)).1).1
  · have inj : Set.InjOn Prod.fst (V : Set (ℝ² × ℝ²)) :=
      fun z hz y hy e => Prod.ext e ((val z hz).1.trans (val y hy).1.symm)
    rw [card_image_of_injOn inj]
    exact count.trans num
  intro x hx
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  have e := eq z (sub hz)
  unfold f at e
  rw [(val z hz).1,(val z hz).2] at e
  rw [show z.1+(u-t)=(g z).1 by
    calc
      _ = (z.1-t)+u := by abel
      _ = _ := by rw [e,sub_add_cancel]]
  exact (mem_product.mp (hg z (sub hz))).1


/-- Bounded displacement repeated at positive density forces another
bounded displacement at density bounded below inside every sufficiently
populated subset of controlled diameter. The constants are independent
of the relative size of the subset. -/
theorem local_vector (H : ℕ) (ph : 1 ≤ H) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ P : Finset ℝ², DistancesSeparated P →
      diam (P : Set ℝ²) < (P.card:ℝ)-1 →
      ∀ v : ℝ², v ≠ 0 → dist v 0 < H → ∀ S ⊆ P, P.card ≤ H*S.card →
      (∀ p ∈ S, p+v ∈ P) → ∀ B ⊆ P, C ≤ B.card →
      (∀ x ∈ B, ∀ y ∈ B, dist x y ≤ (H:ℝ)*(B.card:ℝ)) →
      ∃ w : ℝ², w ≠ 0 ∧ dist w 0 < C ∧ ∃ U ⊆ B, B.card ≤ C*U.card ∧
        (∀ p ∈ U, p+w ∈ B) := by
  classical
  obtain ⟨G,pg,control⟩ := fiber_constants H ph
  let K := G^3*(H+2)*(4*H+2)
  let Q := K+1
  let L := 2*H^2*Q+H^2
  let C := H*Q+Q^2+L+1
  have pq : 0 < Q := Nat.succ_pos _
  have pc : 0 < C := Nat.succ_pos _
  have cq : H*Q ≤ C := by unfold C; omega
  have cl : L < C := by unfold C; omega
  have qc : Q^2 ≤ C := by unfold C; omega
  refine ⟨C,pc,?_⟩
  intro P sep bad v nv short S sub many hit B inc big span
  have pB : 0 < B.card := pc.trans_le big
  have large : Q ≤ S.card := Nat.le_of_mul_le_mul_left
    (cq.trans (big.trans ((card_le_card inc).trans many))) ph
  obtain ⟨T,tS,nt,close⟩ := patch sep bad sub nv hit ph pq short many large
  have diamT (u) (hu : u ∈ T) (w) (hw : w ∈ T) : dist u w ≤ L := by
    unfold L
    push_cast
    exact close u hu w hw
  have dif := (control P sep bad v nv short S sub many hit).1
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < T.card by rw [nt]; exact pq)
  have ne : t+v ≠ t := by simpa using nv
  have bound : (B-T).card ≤ K*B.card := by
    have into : B-T ⊆ P-P := by
      intro x hx
      obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_sub.mp hx
      exact sub_mem_sub (inc ha) (sub (tS hb))
    have distD (x) (hx : x ∈ B-T) (y) (hy : y ∈ B-T) :
        dist x y ≤ (H:ℝ)*B.card+L := by
      obtain ⟨a,ha,u,hu,rfl⟩ := Finset.mem_sub.mp hx
      obtain ⟨b,hb,w,hw,rfl⟩ := Finset.mem_sub.mp hy
      rw [dist_eq_norm,show (a-u)-(b-w)=(a-b)-(u-w) by abel]
      exact (norm_sub_le _ _).trans (by
        rw [←dist_eq_norm,←dist_eq_norm]
        exact add_le_add (span a ha b hb) (diamT u hu w hw))
    have localD := local_difference sep (hit t (tS ht)) (sub (tS ht)) ne dif into
      (by positivity) distD
    have len : dist (t+v) t ≤ H := by
      rw [dist_eq_norm,add_sub_cancel_left,←dist_zero_right]
      exact short.le
    have e : (L:ℝ)+1 ≤ B.card := by exact_mod_cast (show L+1 ≤ B.card by omega)
    have cost : ((B-T).card:ℝ) ≤ (K:ℝ)*B.card := by
      calc
        _ ≤ (G:ℝ)^3*(((H:ℝ)*B.card+(L:ℝ)+1)*(4*dist (t+v) t+2)) := localD
        _ ≤ (G:ℝ)^3*(((H:ℝ)+2)*B.card*(4*(H:ℝ)+2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul (by linarith only [e,Nat.cast_nonneg (α:=ℝ) B.card])
            (by linarith only [len]) (by positivity) (by positivity)
        _ = _ := by unfold K; push_cast; ring
    exact_mod_cast cost
  have extra : (B-T).card + B.card ≤ B.card*T.card := by
    rw [nt,show Q=K+1 by rfl,mul_add,mul_one,mul_comm B.card K]
    omega
  obtain ⟨w,nw,len,U,us,ct,good⟩ := repeat_of_patch B T pB extra diamT
  rw [nt] at ct
  exact ⟨w,nw,len.trans_lt (by exact_mod_cast cl),U,us,ct.trans (Nat.mul_le_mul_right _ qc),good⟩


/-- A collection of dense vertical bins can be covered by a bounded
number of intervals. Representatives separated by more than four
width units have disjoint neighborhoods of radius two width units. -/
theorem dense_cover {T : Finset ℝ²} (Y : ℝ² → ℝ) {H G : ℕ} {L W : ℝ}
    (pl : 0 < L) (pw : 0 ≤ W) (ph : 1 ≤ H)
    (bound : (T.card : ℝ) ≤ (G:ℝ)*L)
    (rich : ∀ p ∈ T, ∃ B ⊆ T, p ∈ B ∧ L ≤ (H:ℝ)*B.card ∧
      ∀ x ∈ B, ∀ y ∈ B, |Y x-Y y| ≤ 2*W) :
    ∃ I ⊆ T, I.card ≤ G*H ∧ ∀ p ∈ T, ∃ i ∈ I, |Y p-Y i| ≤ 4*W := by
  classical
  let apart := fun I : Finset ℝ² => ∀ i ∈ I, ∀ j ∈ I, i ≠ j → 4*W < |Y i-Y j|
  let F := T.powerset.filter apart
  have non : F.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [apart]⟩⟩
  obtain ⟨I,hI,mx⟩ := F.exists_max_image card non
  obtain ⟨a,b⟩ := mem_filter.mp hI
  have sub := mem_powerset.mp a
  refine ⟨I,sub,?_,?_⟩
  · let B := fun i => T.filter (fun p => |Y i-Y p| ≤ 2*W)
    have ds : (I : Set ℝ²).PairwiseDisjoint B := by
      intro i hi j hj ne
      refine disjoint_left.mpr ?_
      intro p hp hq
      have z := abs_sub_le (Y i) (Y p) (Y j)
      rw [abs_sub_comm (Y p) (Y j)] at z
      linarith only [b i hi j hj ne,z,(mem_filter.mp hp).2,(mem_filter.mp hq).2]
    have mass (i) (hi : i ∈ I) : L ≤ (H:ℝ)*(B i).card := by
      obtain ⟨U,inc,hu,large,width⟩ := rich i (sub hi)
      have into : U ⊆ B i := fun x hx => mem_filter.mpr ⟨inc hx,width i hu x hx⟩
      exact large.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card into))
        (Nat.cast_nonneg H))
    have cov : I.biUnion B ⊆ T := by
      intro x hx
      obtain ⟨i,_,k⟩ := mem_biUnion.mp hx
      exact (mem_filter.mp k).1
    have cnt := sum_le_sum mass
    rw [sum_const,nsmul_eq_mul,←mul_sum,←Nat.cast_sum,←card_biUnion ds] at cnt
    have size : (I.card:ℝ) ≤ (G:ℝ)*H := by
      apply le_of_mul_le_mul_right _ pl
      calc
        _ ≤ (H:ℝ)*(I.biUnion B).card := cnt
        _ ≤ (H:ℝ)*(G*L) := mul_le_mul_of_nonneg_left
          ((Nat.cast_le.mpr (card_le_card cov)).trans bound) (Nat.cast_nonneg H)
        _ = _ := by ring
    exact_mod_cast size
  intro p hp
  by_contra! h
  have missing : p ∉ I := by
    intro hx
    have z := h p hx
    rw [sub_self,abs_zero] at z
    linarith only [z,pw]
  have ins : insert p I ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨hp,sub⟩),?_⟩
    intro x hx y hy ne
    rcases mem_insert.mp hx with rfl|xs <;> rcases mem_insert.mp hy with rfl|ys
    · exact False.elim (ne rfl)
    · exact h y ys
    · rw [abs_sub_comm]
      exact h x xs
    exact b x xs y ys ne
  have c := mx _ ins
  rw [card_insert_of_notMem missing] at c
  omega

end E100Local

namespace E100Slack
open scoped Classical

lemma starts_axes {P S : Finset ℝ²} (sep : DistancesSeparated P)
    (inc : S ⊆ P) {v : ℝ²} (nv : v ≠ 0) (hit : ∀ x ∈ S, x+v ∈ P)
    {H : ℕ} (short : dist v 0 < H) :
    ∃ X Y : ℝ² → ℝ, (∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2) ∧
      ∀ p ∈ S, ∀ q ∈ S, dist p q ≤ H*|X p-X q|+(H:ℝ)^2 := by
  let r := dist v 0
  have pr : 0 < r := dist_pos.mpr nv
  let f := fun x : ℝ² => v 0*x 0+v 1*x 1
  let g := fun x : ℝ² => v 0*x 1-v 1*x 0
  refine ⟨fun x => f x/r,fun x => g x/r,?_,?_⟩
  · intro p q
    rw [div_sub_div_same,div_sub_div_same,div_pow,div_pow,←add_div,eq_div_iff (by positivity)]
    simp only [f,g,r,sqdist,PiLp.zero_apply]
    ring
  intro p hp q hq
  have step (x) (hx : x ∈ S) (y) (hy : y ∈ S) (le : f y ≤ f x) :
      dist x y ≤ f x-f y+r^2 :=
    E100Local.starts_close sep inc nv hit x hx y hy (sub_nonneg.mpr le) le_rfl
  have u : dist p q ≤ |f p-f q|+r^2 := by
    rcases le_total (f q) (f p) with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact step p hp q hq h
    rw [dist_comm,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h)]
    exact step q hq p hp h
  refine u.trans (add_le_add ?_ (pow_le_pow_left₀ pr.le short.le 2))
  rw [div_sub_div_same,abs_div,abs_of_pos pr,←mul_div_assoc,le_div_iff₀ pr,mul_comm]
  exact mul_le_mul_of_nonneg_right short.le (abs_nonneg _)

lemma separated_cover (S : Finset ℝ²) (X : ℝ² → ℝ) :
    ∃ A ⊆ S, (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ |X p-X q|) ∧
      ∀ p ∈ S, ∃ q ∈ A, |X p-X q| < 1 := by
  classical
  let R := fun T : Finset ℝ² => ∀ p ∈ T, ∀ q ∈ T, p ≠ q → 1 ≤ |X p-X q|
  let G := S.powerset.filter R
  have non : G.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [R]⟩⟩
  obtain ⟨A,ha,mx⟩ := G.exists_max_image card non
  obtain ⟨a,b⟩ := mem_filter.mp ha
  have sub := mem_powerset.mp a
  refine ⟨A,sub,b,?_⟩
  intro p hp
  by_contra! h
  have absent : p ∉ A := by
    intro hx
    have w := h p hx
    rw [sub_self,abs_zero] at w
    exact one_pos.not_ge w
  have ins : insert p A ∈ G := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset_iff.mpr ⟨hp,sub⟩),?_⟩
    intro x hx y hy ne
    rcases mem_insert.mp hx with rfl|xs <;> rcases mem_insert.mp hy with rfl|ys
    · exact False.elim (ne rfl)
    · exact h y ys
    · rw [abs_sub_comm]
      exact h x xs
    exact b x xs y ys ne
  have c := mx _ ins
  rw [card_insert_of_notMem absent] at c
  omega


/-- Retain a positive proportion of translation starts on a Lipschitz
graph with projections separated by one in the direction of the shift. -/
theorem separated_starts (H : ℕ) (ph : 1 ≤ H) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ P : Finset ℝ², DistancesSeparated P →
      diam (P : Set ℝ²) < (P.card:ℝ)-1 →
      ∀ v : ℝ², v ≠ 0 → dist v 0 < H → ∀ S ⊆ P, P.card ≤ H*S.card →
      (∀ p ∈ S, p+v ∈ P) →
      ∃ X Y : ℝ² → ℝ, (∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2) ∧
        ∃ A ⊆ S, P.card ≤ L*A.card ∧ ∀ p ∈ A, ∀ q ∈ A,
          |Y p-Y q| ≤ L*|X p-X q| ∧ (p ≠ q → 1 ≤ |X p-X q|) := by
  classical
  let K := (2*H+H^2+1)*(4*H+2)
  let L := H*K+(H+H^2)
  have pl : 1 ≤ L := by unfold L; omega
  have kl : H*K ≤ L := Nat.le_add_right _ _
  have hl : (H:ℝ)+(H:ℝ)^2 ≤ L := by exact_mod_cast (show H+H^2 ≤ L from Nat.le_add_left _ _)
  refine ⟨L,pl,?_⟩
  intro P sep _ v nv short S inc many hit
  obtain ⟨X,Y,metric,lip⟩ := starts_axes sep inc nv hit short
  obtain ⟨A,sub,gap,cov⟩ := separated_cover S X
  let W := fun q => S.filter (fun x => |X x-X q| < 1)
  have all : S ⊆ A.biUnion W := by
    intro x hx
    obtain ⟨y,hy,e⟩ := cov x hx
    exact mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨hx,e⟩⟩
  have count (q) (hq : q ∈ A) : (W q).card ≤ K := by
    have span (x) (hx : x ∈ W q) (y) (hy : y ∈ W q) : dist x y ≤ 2*H+(H:ℝ)^2 := by
      obtain ⟨xp,xa⟩ := mem_filter.mp hx
      obtain ⟨yp,ya⟩ := mem_filter.mp hy
      have a : |X x-X y| ≤ 2 := by
        have t := abs_sub_le (X x) (X q) (X y)
        rw [abs_sub_comm (X q) (X y)] at t
        linarith only [t,xa,ya]
      exact (lip x xp y yp).trans (add_le_add
        (by rw [mul_comm 2]; exact mul_le_mul_of_nonneg_left a (Nat.cast_nonneg _)) le_rfl)
    have ne : q+v ≠ q := by simpa using nv
    have b := local_growth sep (show W q ⊆ P from (filter_subset _ _).trans inc)
      (hit q (sub hq)) (inc (sub hq)) ne (by positivity) span
    rw [dist_eq_norm,add_sub_cancel_left,←dist_zero_right] at b
    have cap : ((W q).card:ℝ) ≤ K := by
      refine b.trans ?_
      unfold K
      push_cast
      exact mul_le_mul_of_nonneg_left (by linarith only [short]) (by positivity)
    exact_mod_cast cap
  have c := (card_le_card all).trans (card_biUnion_le_card_mul A W K count)
  refine ⟨X,Y,metric,A,sub,?_,?_⟩
  · exact many.trans ((Nat.mul_le_mul_left H c).trans (by
      rw [mul_comm A.card K,←mul_assoc]
      exact Nat.mul_le_mul_right _ kl))
  intro p hp q hq
  refine ⟨?_,gap p hp q hq⟩
  by_cases e : p=q
  · rw [e,sub_self,sub_self,abs_zero,mul_zero]
  have b : |Y p-Y q| ≤ dist p q := by
    rw [←sq_le_sq₀ (abs_nonneg _) dist_nonneg,sq_abs,metric]
    exact le_add_of_nonneg_left (sq_nonneg _)
  refine b.trans ((lip p (sub hp) q (sub hq)).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hl (abs_nonneg _))
  rw [add_mul]
  exact add_le_add le_rfl (le_mul_of_one_le_right (sq_nonneg _) (gap p hp q hq e))

end E100Slack
namespace E100Slack

lemma slack_middle {P S : Finset ℝ²} (sub : S ⊆ P)
    (X Y : ℝ² → ℝ) (xy : ∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2)
    {J H b : ℕ} (pj : 1 ≤ J) (pb : 1 ≤ b) (top : P.card ≤ J*b)
    (many : P.card ≤ H*S.card)
    (span : ∀ x ∈ P, ∀ y ∈ P, dist x y ≤ (P.card:ℝ)+b) (pos : 0 < P.card) :
    ∃ U ⊆ S, P.card ≤ 4*H*J*U.card ∧ ∃ l : ℝ, ∀ p ∈ U, l ≤ X p ∧ X p ≤ l+b := by
  classical
  have live : S.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (pos.trans_le many))
  obtain ⟨p,hp,lo⟩ := S.exists_min_image X live
  have b0 : 0 < ((2*J:ℕ):ℝ)*b := by positivity
  have rng (q) (hq : q ∈ S) : X p ≤ X q ∧ X q ≤ X p+((2*J:ℕ):ℝ)*b := by
    have a : |X q-X p| ≤ dist q p := by
      rw [← sq_le_sq₀ (abs_nonneg _) dist_nonneg,sq_abs,xy]
      exact le_add_of_nonneg_right (sq_nonneg _)
    have lim : P.card+b ≤ 2*J*b := by linarith only [top,Nat.mul_le_mul_right b pj]
    have lim' : (P.card:ℝ)+b ≤ ((2*J:ℕ):ℝ)*b := by exact_mod_cast lim
    exact ⟨lo q hq,by linarith only [lim',span q (sub hq) p (sub hp),(abs_le.mp a).2]⟩
  obtain ⟨U,incl,n,l,r⟩ := height_slice S X b0 rng (2*J) (by omega)
  refine ⟨U,incl,?_,l,?_⟩
  · linarith only [many,Nat.mul_le_mul_left H n]
  have e : ((2*J:ℕ):ℝ)*b/((2*J:ℕ):ℝ)=b := mul_div_cancel_left₀ _ (by positivity)
  rw [e] at r
  exact r

/-- A local strip obstruction allowing a small excess in the diameter. -/
lemma slack_conflict {P S : Finset ℝ²} (s : DistancesSeparated P)
    (sub : S ⊆ P) {v : ℝ²} (nv : v ≠ 0) (hit : ∀ x ∈ S, x+v ∈ P)
    {H G J k b m : ℕ} (ph : 1 ≤ H) (pj : 1 ≤ J) (pk : 1 ≤ k) (pb : 1 ≤ b)
    (many : P.card ≤ H*S.card) (len : dist v 0 ≤ H)
    (diff : (P-P).card ≤ G*P.card)
    (cols : ∀ A ⊆ P, ∀ z : ℝ, (∀ a ∈ A, v 0*a 0+v 1*a 1=z) → A.card ≤ G)
    (lines : ∀ A ⊆ P, Collinear ℝ (A : Set ℝ²) → A.card ≤ m)
    (line : (8*(4*H*J)+64*G^2*(4*H*J)^2+200*G*(4*H*J)*k*J)*m < P.card)
    (jump : 32*(4*H*J) < k^2) (pn : 8*(4*H*J) ≤ P.card)
    (size : P.card ≤ J*b) (big : 100000*k*H*(2*b) ≤ P.card) (pad : 1000*H^2 ≤ b)
    (X Y : ℝ² → ℝ) (xy : ∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2)
    (span : ∀ x ∈ P, ∀ y ∈ P, dist x y ≤ (P.card:ℝ)+b)
    (width : ∀ x ∈ P, ∀ y ∈ P, ((1000*H*J:ℕ):ℝ)*|Y x-Y y| ≤ (P.card:ℝ)) : False := by
  classical
  have pos : 0 < P.card := (Nat.zero_le _).trans_lt line
  obtain ⟨U,us,manyU,l,mid⟩ := slack_middle sub X Y xy pj pb size many span pos
  have up := us.trans sub
  have diffU : (U-U).card ≤ G*P.card := by
    apply le_trans _ diff
    apply card_le_card
    intro z hz
    obtain ⟨p,hp,q,hq,rfl⟩ := Finset.mem_sub.mp hz
    exact sub_mem_sub (up hp) (up hq)
  have pd : 0 < 4*H*J := by positivity
  obtain ⟨num,small,lim,e,ties,pe,ne⟩ := period_parameters ph pj pk pd jump manyU pn diffU size line
  have nu := card_pos.mp (show 0 < U.card by omega)
  obtain ⟨p,hp⟩ := nu
  have pq : p ≠ p+v := by simpa using nv
  have short : dist p (p+v) ≤ H := by
    rw [dist_comm,dist_eq_norm,add_sub_cancel_left,←dist_zero_right]
    exact len
  let W : ℝ := (b:ℝ)/(1000*H)
  have ph' : (1:ℝ) ≤ H := by exact_mod_cast ph
  have thin : 1000*(H:ℝ)*W ≤ b := (mul_div_cancel₀ _ (by positivity)).le
  have w (x) (hx : x ∈ P) (y) (hy : y ∈ P) : |Y x-Y y| ≤ W := by
    rw [show W = _ from rfl,le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ (show 0 < (J:ℝ) by positivity)
    have a := width x hx y hy
    push_cast at a
    linarith only [a,show (P.card:ℝ) ≤ (J:ℝ)*b by exact_mod_cast size]
  have wb : W ≤ b := by
    have ww : 0 ≤ W := by unfold W; positivity
    linarith only [thin,ww,mul_le_mul_of_nonneg_right ph' ww]
  obtain ⟨A,atT,C,ct,remain,aa,cc⟩ := cut_far s (Finset.Subset.refl P) X Y xy ph pb (by omega)
    (fun x hx y hy => (w x hx y hy).trans wb) (up hp) (hit p (us hp)) pq short l
  obtain ⟨L,R,I,K,lr,ik,cap,al,cr,la,ra⟩ :=
    sides up atT ct (show U.Nonempty from ⟨p,hp⟩) X Y xy ph' len
      (show 1000*(H:ℝ)^2 ≤ b by exact_mod_cast pad) (by unfold W; positivity) thin w
      span mid aa cc
  exact far_sides s up atT ct (fun x hx => hit x (us hx))
    ph (show 1 ≤ 2*b by omega) pk num lines cols small ties lim
    (by linarith only [remain,Nat.zero_le (H*b)]) (by omega)
    (by linarith only [ne,Nat.zero_le (H*b)]) big lr ik
    (by push_cast; linarith only [cap,Nat.cast_nonneg (α:=ℝ) b]) al cr la ra

end E100Slack

namespace E100Slack

/-- The width and allowed excess are uniform in the relative size of the local set. -/
theorem slack_large (H : ℕ) (ph : 1 ≤ H) :
    ∃ Z : ℕ, 100 ≤ Z ∧ ∀ J : ℕ, 1 ≤ J → ∀ᶠ n : ℕ in Filter.atTop,
      ∀ P : Finset ℝ², P.card=n → DistancesSeparated P →
      diam (P : Set ℝ²) < (n : ℝ)-1 →
      ∀ B ⊆ P, n ≤ J*B.card →
      ∀ v : ℝ², v ≠ 0 → dist v 0 < H →
      ∀ S ⊆ B, B.card ≤ H*S.card → (∀ p ∈ S, p+v ∈ B) →
      ∀ X Y : ℝ² → ℝ, (∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2) →
      (∀ x ∈ B, ∀ y ∈ B, (Z:ℝ)*|Y x-Y y| ≤ (B.card:ℝ)) →
      (∀ x ∈ B, ∀ y ∈ B, (Z:ℝ)*|X x-X y| ≤ ((Z:ℝ)+1)*B.card) → False := by
  classical
  let k := 10000000000*H^2
  let J := 1000000*k*H
  let d := 4*H*J
  have pk : 0 < k := by unfold k; positivity
  have pj : 0 < J := by unfold J; positivity
  have pd : 0 < d := by unfold d; positivity
  have jump : 32*d < k^2 := by
    unfold d J k
    linarith only [show 0 < H^4 by positivity]
  refine ⟨1000*H*J,?_,?_⟩
  · linarith only [show 0 < H*J by positivity]
  intro t pt
  obtain ⟨g,pg,fib⟩ := fiber_constants (t*H) (show 0 < t*H by positivity)
  let G := g*t
  let c := 8*d+64*G^2*d^2+200*G*d*k*J
  have pc : 0 < c := by unfold c; positivity
  filter_upwards [LineOnly.positive_proportion (t*c) (show 0 < t*c by positivity),
    Filter.eventually_ge_atTop (t*(8*d)),Filter.eventually_ge_atTop (t*(J*(1000*H^2))),
    Filter.eventually_ge_atTop (t*J)] with n line nd' nH' nj'
  intro P eq s bad B bp large v nv short S sb many hit X Y xy width along
  subst n
  have bs : DistancesSeparated B := fun a b c d ha hb hc hd =>
    s a b c d (bp ha) (bp hb) (bp hc) (bp hd)
  have nd : 8*d ≤ B.card := Nat.le_of_mul_le_mul_left (nd'.trans large) pt
  have nH : J*(1000*H^2) ≤ B.card := Nat.le_of_mul_le_mul_left (nH'.trans large) pt
  have nj : J ≤ B.card := Nat.le_of_mul_le_mul_left (nj'.trans large) pt
  have larger : P.card ≤ (t*H)*S.card := by
    rw [mul_assoc]
    exact large.trans (Nat.mul_le_mul_left _ many)
  have sh : dist v 0 < ((t*H:ℕ):ℝ) := by
    apply lt_of_lt_of_le short
    exact_mod_cast (show H ≤ t*H by simpa using Nat.mul_le_mul_right H pt)
  obtain ⟨dif,cols⟩ := fib P s bad v nv sh S (sb.trans bp) larger (fun p hp => bp (hit p hp))
  have diff : (B-B).card ≤ G*B.card := by
    refine le_trans ?_ (dif.trans ?_)
    · apply card_le_card
      intro z hz
      obtain ⟨p,hp,q,hq,rfl⟩ := Finset.mem_sub.mp hz
      exact sub_mem_sub (bp hp) (bp hq)
    unfold G
    rw [mul_assoc]
    exact Nat.mul_le_mul_left g large
  have col (A) (ha : A ⊆ B) (z : ℝ) (hz : ∀ a ∈ A, v 0*a 0+v 1*a 1=z) : A.card ≤ G := by
    exact (cols A (ha.trans bp) z hz).trans (by simpa [G] using Nat.mul_le_mul_left g pt)
  let b := B.card/J+1
  have pb : 1 ≤ b := Nat.succ_pos _
  have size : B.card ≤ J*b := (Nat.lt_mul_div_succ B.card pj).le
  have big : 100000*k*H*(2*b) ≤ B.card := by
    have a : J*b ≤ 2*B.card := by
      unfold b
      linarith only [nj,Nat.mul_div_le B.card J]
    unfold J at a
    linarith only [a,Nat.zero_le B.card]
  have pad : 1000*H^2 ≤ b :=
    Nat.le_of_mul_le_mul_left (nH.trans size) pj
  have pn := (show 0 < 8*d by positivity).trans_le nd
  let m := (B.card-1)/c
  have limit : c*m < B.card := by
    have : c*m ≤ B.card-1 := Nat.mul_div_le _ _
    omega
  have lines (A) (ha : A ⊆ B) (cl : Collinear ℝ (A : Set ℝ²)) : A.card ≤ m := by
    apply (Nat.le_div_iff_mul_le pc).mpr
    rw [mul_comm]
    have ca : c*A.card < B.card := by
      apply Nat.lt_of_mul_lt_mul_left (a:=t)
      rw [← mul_assoc]
      exact lt_of_lt_of_le (line P rfl s bad A (ha.trans bp) cl) large
    omega
  have span (x) (hx : x ∈ B) (y) (hy : y ∈ B) : dist x y ≤ (B.card:ℝ)+b := by
    have l1 : dist x y ≤ |X x-X y|+|Y x-Y y| := by
      rw [←sq_le_sq₀ dist_nonneg (by positivity),xy,add_sq,sq_abs,sq_abs]
      linarith only [mul_nonneg (abs_nonneg (X x-X y)) (abs_nonneg (Y x-Y y))]
    refine l1.trans ?_
    apply le_of_mul_le_mul_left _ (show 0 < ((1000*H*J:ℕ):ℝ) by positivity)
    have lim : 2*B.card ≤ 1000*H*J*b := by
      linarith only [size,Nat.mul_le_mul_right (J*b) ph,Nat.zero_le (J*b)]
    have realLimit : 2*(B.card:ℝ) ≤ ((1000*H*J:ℕ):ℝ)*b := by exact_mod_cast lim
    linarith only [width x hx y hy,along x hx y hy,realLimit]
  exact slack_conflict bs sb nv hit ph pj pk pb many short.le diff col lines limit jump nd
    size big pad X Y xy span width

theorem slack (H : ℕ) (ph : 1 ≤ H) :
    ∃ Z : ℕ, 1 ≤ Z ∧ ∀ J : ℕ, 1 ≤ J → ∀ᶠ n : ℕ in Filter.atTop,
      ∀ P : Finset ℝ², P.card=n → DistancesSeparated P →
      diam (P : Set ℝ²) < (n : ℝ)-1 →
      ∀ B ⊆ P, n ≤ J*B.card →
      ∀ v : ℝ², v ≠ 0 → dist v 0 < H →
      ∀ S ⊆ B, B.card ≤ H*S.card → (∀ p ∈ S, p+v ∈ B) →
      ∀ X Y : ℝ² → ℝ, (∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2) →
      (∀ x ∈ B, ∀ y ∈ B, (Z:ℝ)*|Y x-Y y| ≤ (B.card:ℝ)) →
      (∀ x ∈ B, ∀ y ∈ B, (Z:ℝ)*|X x-X y| ≤ ((Z:ℝ)+1)*B.card) → False := by
  obtain ⟨Z,pz,h⟩ := slack_large H ph
  exact ⟨Z,by omega,h⟩

end E100Slack

namespace E100Slack

/-- Splitting at a large deviation gives one long child with increased score. -/
lemma score_split {a b u v w C L η : ℝ}
    (pa : 0 < a) (pb : 0 < b) (pc : 0 < C) (pη : 0 < η)
    (hu : |u| ≤ L) (hv : |v| ≤ L) (hw : |w| ≤ L)
    (balance : a*u+b*v=(a+b)*w)
    (dev : η*(a+b) < |a*(u-w)|) (A B : ℝ) :
    η*(a+b) < 2*L*a ∧ η*(a+b) < 2*L*b ∧
    ((A+B)/(a+b)+C*w^2+C*η^2 < A/a+C*u^2 ∨
     (A+B)/(a+b)+C*w^2+C*η^2 < B/b+C*v^2) := by
  have pab := add_pos pa pb
  have ed : a*(u-w) = -(b*(v-w)) := by linarith only [balance]
  have la : η*(a+b) < a*|u-w| := by simpa only [abs_mul,abs_of_pos pa] using dev
  have lb : η*(a+b) < b*|v-w| := by
    rw [ed,abs_neg,abs_mul,abs_of_pos pb] at dev
    exact dev
  refine ⟨?_,?_,?_⟩
  · have bound : |u-w| ≤ 2*L := by
      linarith only [abs_sub u w,hu,hw]
    linarith only [la,mul_le_mul_of_nonneg_left bound pa.le]
  · have bound : |v-w| ≤ 2*L := by
      linarith only [abs_sub v w,hv,hw]
    linarith only [lb,mul_le_mul_of_nonneg_left bound pb.le]
  have ua : η < |u-w| := by
    apply lt_of_mul_lt_mul_left _ pa.le
    linarith only [la,mul_pos pη pb]
  have vb : η < |v-w| := by
    apply lt_of_mul_lt_mul_left _ pb.le
    linarith only [lb,mul_pos pη pa]
  have sa : η^2 < (u-w)^2 := by
    rw [←sq_abs (u-w)]
    exact (sq_lt_sq₀ pη.le (abs_nonneg _)).mpr ua
  have sb : η^2 < (v-w)^2 := by
    rw [←sq_abs (v-w)]
    exact (sq_lt_sq₀ pη.le (abs_nonneg _)).mpr vb
  have score : (a+b)*(w^2+η^2) < a*u^2+b*v^2 := by
    have r := congrArg (fun x : ℝ => 2*w*x) balance
    linarith only [r,mul_lt_mul_of_pos_left sa pa,mul_lt_mul_of_pos_left sb pb]
  by_contra! low
  have left := mul_le_mul_of_nonneg_left low.1 pa.le
  have right := mul_le_mul_of_nonneg_left low.2 pb.le
  rw [mul_add a (A/a),mul_div_cancel₀ _ pa.ne'] at left
  rw [mul_add b (B/b),mul_div_cancel₀ _ pb.ne'] at right
  have center : (a+b)*((A+B)/(a+b))=A+B := mul_div_cancel₀ _ pab.ne'
  linarith only [left,right,center,mul_lt_mul_of_pos_left score pc]

end E100Slack

namespace E100Slack

lemma score_child {α : Type*} (A : Finset α) (X Y : α → ℝ)
    (F : α → α → Finset α)
    (ff : ∀ p q, F p q = A.filter (fun x => X p ≤ X x ∧ X x < X q))
    (s : α → α → ℝ) (ss : ∀ p q, s p q = (Y q-Y p)/(X q-X p))
    {C L η : ℝ} (pc : 0 < C) (pl : 0 < L) (pe : 0 < η)
    (tie : ∀ p ∈ A, ∀ q ∈ A, X p = X q → p = q)
    (slope : ∀ p ∈ A, ∀ q ∈ A, X p < X q → |s p q| ≤ L)
    {p q z : α} (hp : p ∈ A) (hq : q ∈ A) (hz : z ∈ F p q)
    (dev : η*(X q-X p) < |Y z-Y p-(X z-X p)*s p q|) :
    ∃ r ∈ A, ∃ t ∈ A, X r < X t ∧ η/(2*L)*(X q-X p) ≤ X t-X r ∧
      (F p q).card/(X q-X p) + C*(s p q)^2 + C*η^2 <
      (F r t).card/(X t-X r) + C*(s r t)^2 := by
  classical
  rw [ff] at hz
  obtain ⟨hz,lo,hi⟩ := mem_filter.mp hz
  have pq := lo.trans_lt hi
  have pz : X p < X z := by
    by_contra! h
    have yz : Y z=Y p := by
      exact congrArg Y (tie z hz p hp (h.antisymm lo))
    simp only [yz,h.antisymm lo,sub_self,zero_mul,sub_zero,abs_zero] at dev
    exact (mul_pos pe (sub_pos.mpr pq)).not_ge dev.le
  have bal (x y : α) (h : X x < X y) : (X y-X x)*s x y=Y y-Y x := by
    rw [ss,mul_div_cancel₀ _ (sub_pos.mpr h).ne']
  have split : (F p q).card=(F p z).card+(F z q).card := by
    have divs : F p q = F p z ∪ F z q := by
      ext x
      simp only [ff,mem_union,mem_filter]
      constructor
      · rintro ⟨a,b,c⟩
        rcases lt_or_ge (X x) (X z) with h|h
        · exact Or.inl ⟨a,b,h⟩
        exact Or.inr ⟨a,h,c⟩
      rintro (⟨a,b,c⟩|⟨a,b,c⟩)
      · exact ⟨a,b,c.trans hi⟩
      exact ⟨a,lo.trans b,c⟩
    rw [divs,card_union_of_disjoint]
    apply disjoint_left.mpr
    intro x hx hy
    rw [ff] at hx hy
    exact (mem_filter.mp hx).2.2.not_ge (mem_filter.mp hy).2.1
  have add : X z-X p+(X q-X z)=X q-X p := by ring
  have eq : (X z-X p)*s p z+(X q-X z)*s z q = (X z-X p+(X q-X z))*s p q := by
    rw [add,bal p z pz,bal z q hi,bal p q pq]
    ring
  have big : η*(X z-X p+(X q-X z)) < |(X z-X p)*(s p z-s p q)| := by
    rw [add,mul_sub (X z-X p),bal p z pz]
    exact dev
  obtain ⟨left,right,best⟩ := score_split (sub_pos.mpr pz) (sub_pos.mpr hi) pc pe
    (slope p hp z hz pz) (slope z hz q hq hi) (slope p hp q hq pq)
    eq big ((F p z).card:ℝ) ((F z q).card:ℝ)
  rw [add] at left right best
  rw [← Nat.cast_add,← split] at best
  rcases best with h|h
  · refine ⟨p,hp,z,hz,pz,?_,h⟩
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [left]
  refine ⟨z,hz,q,hq,hi,?_,h⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [right]

end E100Slack

namespace E100Slack

/-- A bounded number of score increments suffices for a straight subinterval. -/
lemma patch_search {α : Type*} (A : Finset α) (X Y : α → ℝ)
    (F : α → α → Finset α)
    (ff : ∀ p q, F p q = A.filter (fun x => X p ≤ X x ∧ X x < X q))
    (s : α → α → ℝ) (ss : ∀ p q, s p q = (Y q-Y p)/(X q-X p))
    {C L η ρ : ℝ} (pc : 0 < C) (pl : 0 < L) (pe : 0 < η) (pu : η ≤ 2*L)
    (pr : 0 < ρ) (lim : C*L^2 ≤ ρ)
    (sep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ |X p-X q|)
    (slope : ∀ p ∈ A, ∀ q ∈ A, X p < X q → |s p q| ≤ L)
    {p q : α} (hp : p ∈ A) (hq : q ∈ A) (pq : X p < X q)
    (dense : 2*ρ*(X q-X p) ≤ (F p q).card)
    (k : ℕ) (steps : 2 ≤ (k:ℝ)*C*η^2) :
    ∃ r ∈ A, ∃ t ∈ A, X r < X t ∧ (η/(2*L))^k*(X q-X p) ≤ X t-X r ∧
      ρ*(X t-X r) ≤ (F r t).card ∧
      ∀ z ∈ F r t, |Y z-Y r-(X z-X r)*s r t| ≤ η*(X t-X r) := by
  classical
  have tie (r) (hr : r ∈ A) (t) (ht : t ∈ A) (h : X r=X t) : r=t := by
    by_contra ne
    simpa only [h,sub_self,abs_zero,not_le.mpr zero_lt_one] using sep r hr t ht ne
  have small (r) (hr : r ∈ A) (t) (ht : t ∈ A) (rt : X r < X t) : C*(s r t)^2 ≤ ρ := by
    have sq := pow_le_pow_left₀ (abs_nonneg _) (slope r hr t ht rt) 2
    rw [sq_abs] at sq
    exact (mul_le_mul_of_nonneg_left sq pc.le).trans lim
  by_contra fail
  have iter (i : ℕ) (ik : i ≤ k) :
      ∃ r ∈ A, ∃ t ∈ A, X r < X t ∧ (η/(2*L))^i*(X q-X p) ≤ X t-X r ∧
        2*ρ+(i:ℝ)*C*η^2 ≤ (F r t).card/(X t-X r)+C*(s r t)^2 := by
    induction i with
    | zero =>
      refine ⟨p,hp,q,hq,pq,by simp,?_⟩
      simp only [Nat.cast_zero,zero_mul,add_zero]
      exact le_add_of_le_of_nonneg ((le_div_iff₀ (sub_pos.mpr pq)).mpr dense) (by positivity)
    | succ i ih =>
      obtain ⟨r,hr,t,ht,rt,len,best⟩ := ih (by omega)
      have minlen : (η/(2*L))^k*(X q-X p) ≤ X t-X r := by
        have frac : η/(2*L) ≤ 1 := (div_le_one (by positivity)).mpr pu
        exact le_trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one (by positivity) frac (show i ≤ k by omega))
          (sub_pos.mpr pq).le) len
      have mass : ρ*(X t-X r) ≤ (F r t).card := by
        apply (le_div_iff₀ (sub_pos.mpr rt)).mp
        linarith only [best,small r hr t ht rt,show 0 ≤ (i:ℝ)*C*η^2 by positivity]
      have bad : ¬∀ z ∈ F r t, |Y z-Y r-(X z-X r)*s r t| ≤ η*(X t-X r) :=
        fun h => fail ⟨r,hr,t,ht,rt,minlen,mass,h⟩
      push Not at bad
      obtain ⟨z,hz,dev⟩ := bad
      obtain ⟨u,hu,v,hv,uv,span,sum⟩ :=
        score_child A X Y F ff s ss pc pl pe tie slope hr ht hz dev
      refine ⟨u,hu,v,hv,uv,?_,?_⟩
      · rw [pow_succ',mul_assoc]
        exact (mul_le_mul_of_nonneg_left len (by positivity)).trans span
      push_cast
      linarith only [best,sum]
  obtain ⟨r,hr,t,ht,rt,_,best⟩ := iter k le_rfl
  have unit : 1 ≤ X t-X r := by
    have gt := sep t ht r hr (fun h => rt.ne' (congrArg X h))
    rwa [abs_of_pos (sub_pos.mpr rt)] at gt
  have num : ((F r t).card:ℝ) ≤ X t-X r+1 := by
    rw [ff]
    have cap := interval (A.filter (fun x => X r ≤ X x ∧ X x < X t)) X zero_lt_one
      (fun a ha b hb => sep a (mem_filter.mp ha).1 b (mem_filter.mp hb).1)
      (X r) (X t) (by linarith only [rt])
      (fun _ h => ⟨(mem_filter.mp h).2.1,(mem_filter.mp h).2.2.le⟩)
    simpa only [one_mul] using cap
  have ratio : (F r t).card/(X t-X r) ≤ (2:ℝ) := by
    rw [div_le_iff₀ (sub_pos.mpr rt)]
    linarith only [num,unit]
  linarith only [ratio,small r hr t ht rt,best,steps,pr]

end E100Slack

namespace E100Slack

lemma patch_scale {L J₀ : ℕ} (pl : 1 ≤ L) {n d : ℝ}
    (pd : 0 < d) (low : d ≤ n) (high : n ≤ J₀*d) :
    ∃ J : ℕ, 1 ≤ J ∧ J ≤ J₀ ∧ (J:ℝ)*d ≤ n ∧
      n ≤ 2*J*(L+1:ℝ)*d ∧ (J=1 ∨ (J:ℝ)*(L+1:ℝ)*d ≤ n) := by
  have pn := pd.trans_le low
  let t := ((L:ℝ)+1)*d
  have pt : 0 < t := by unfold t; positivity
  have dt : d ≤ t := by unfold t; linarith only [show 0 ≤ (L:ℝ)*d by positivity]
  let j := ⌊n/t⌋₊
  have top : n < ((j:ℝ)+1)*t := (div_lt_iff₀ pt).mp (Nat.lt_floor_add_one (n/t))
  have bot : (j:ℝ)*t ≤ n := (le_div_iff₀ pt).mp (Nat.floor_le (by positivity : 0 ≤ n/t))
  let J := max 1 j
  have pj : 1 ≤ J := le_max_left _ _
  have opt : J=1 ∨ (J:ℝ)*(L+1:ℝ)*d ≤ n := by
    rcases le_total j 1 with h|h
    · exact Or.inl (max_eq_left h)
    right
    rw [show J=j from max_eq_right h,mul_assoc]
    exact bot
  have fit : (J:ℝ)*d ≤ n := by
    rcases opt with e|e
    · simpa only [e,Nat.cast_one,one_mul] using low
    rw [mul_assoc] at e
    exact (mul_le_mul_of_nonneg_left dt (by positivity : 0 ≤ (J:ℝ))).trans e
  have up : J ≤ J₀ := by
    exact_mod_cast (le_of_mul_le_mul_right (fit.trans high) pd)
  refine ⟨J,pj,up,fit,?_,opt⟩
  have sum : (j:ℝ)+1 ≤ 2*J := by
    exact_mod_cast (show j+1 ≤ 2*J by unfold J; omega)
  rw [mul_assoc (2*(J:ℝ))]
  exact top.le.trans (mul_le_mul_of_nonneg_right sum pt.le)

lemma patch_rotate {X Y : ℝ² → ℝ} (xy : ∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2)
    (s : ℝ) :
    ∃ U V : ℝ² → ℝ, (∀ p q, dist p q^2=(U p-U q)^2+(V p-V q)^2) ∧
      ∀ p q, |V p-V q| ≤ |Y p-Y q-(X p-X q)*s| := by
  let D := Real.sqrt (1+s^2)
  have d2 : D^2=1+s^2 := Real.sq_sqrt (by positivity)
  have pd : 0 < D := by unfold D; positivity
  have one : 1 ≤ D := by
    rw [← sq_le_sq₀ (by norm_num : (0:ℝ) ≤ 1) pd.le,d2]
    linarith only [sq_nonneg s]
  refine ⟨fun p => (X p+Y p*s)/D,fun p => (Y p-X p*s)/D,?_,?_⟩
  · intro p q
    rw [xy,←sub_div,←sub_div,div_pow,div_pow,←add_div,eq_div_iff (by positivity),d2]
    ring
  intro p q
  rw [←sub_div,abs_div,abs_of_pos pd]
  have eq : Y p-X p*s-(Y q-X q*s) = Y p-Y q-(X p-X q)*s := by ring
  rw [eq,div_le_iff₀ pd]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left one (abs_nonneg (Y p-Y q-(X p-X q)*s))

end E100Slack

namespace E100Slack

lemma patch_output {L E J₀ : ℕ} (pl : 1 ≤ L) (pe : 1 ≤ E)
    {B : Finset ℝ²} {n d : ℝ} (pd : 0 < d) (low : d ≤ n) (high : n ≤ J₀*d)
    (mass : d ≤ 4*L*(B.card:ℝ))
    {X Y : ℝ² → ℝ} (xy : ∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2)
    (span : ∀ p ∈ B, ∀ q ∈ B, dist p q ≤ n)
    (wide : ∀ p ∈ B, ∀ q ∈ B, |X p-X q| ≤ d)
    (lip : ∀ p ∈ B, ∀ q ∈ B, |Y p-Y q| ≤ L*|X p-X q|)
    {r : ℝ²} {s : ℝ} (thin : ∀ p ∈ B, |Y p-Y r-(X p-X r)*s| ≤ 1/(2*(E:ℝ))*d) :
    ∃ J : ℕ, 1 ≤ J ∧ J ≤ J₀ ∧ n ≤ 8*L*(L+1:ℝ)*J*(B.card:ℝ) ∧
      ∃ U V : ℝ² → ℝ, (∀ p q, dist p q^2=(U p-U q)^2+(V p-V q)^2) ∧
        ∀ p ∈ B, ∀ q ∈ B, (J:ℝ)*|U p-U q| ≤ n ∧ (E:ℝ)*J*|V p-V q| ≤ n := by
  obtain ⟨J,j,up,fit,size,opt⟩ := patch_scale pl pd low high
  obtain ⟨U,V,uv,small⟩ := patch_rotate xy s
  refine ⟨J,j,up,?_,U,V,uv,?_⟩
  · linarith only [size,mul_le_mul_of_nonneg_left mass
      (by positivity : 0 ≤ 2*(J:ℝ)*(L+1:ℝ))]
  intro p hp q hq
  constructor
  · have axis : |U p-U q| ≤ dist p q := by
      rw [←sq_le_sq₀ (abs_nonneg _) dist_nonneg,sq_abs,uv]
      exact le_add_of_nonneg_right (sq_nonneg _)
    rcases opt with e|e
    · rw [e,Nat.cast_one,one_mul]
      exact axis.trans (span p hp q hq)
    have l1 : dist p q ≤ |X p-X q|+|Y p-Y q| := by
      rw [←sq_le_sq₀ dist_nonneg (by positivity),xy,add_sq,sq_abs,sq_abs]
      linarith only [mul_nonneg (abs_nonneg (X p-X q)) (abs_nonneg (Y p-Y q))]
    have bound : |U p-U q| ≤ (L+1:ℝ)*d := by
      linarith only [axis,l1,lip p hp q hq,wide p hp q hq,
        mul_le_mul_of_nonneg_left (wide p hp q hq) (Nat.cast_nonneg (α:=ℝ) L)]
    rw [mul_assoc] at e
    exact (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _)).trans e
  have dia : |V p-V q| ≤ 1/(2*(E:ℝ))*d + 1/(2*(E:ℝ))*d := by
    have a := (small p r).trans (thin p hp)
    have b := (small q r).trans (thin q hq)
    refine (abs_sub_le (V p) (V r) (V q)).trans (add_le_add a ?_)
    rwa [abs_sub_comm]
  have h : 1/(2*(E:ℝ))*d + 1/(2*(E:ℝ))*d = d/E := by
    field_simp
    <;> ring
  rw [h,le_div_iff₀ (by positivity)] at dia
  linarith only [fit,mul_le_mul_of_nonneg_left dia (Nat.cast_nonneg (α:=ℝ) J)]

end E100Slack

namespace E100Slack

lemma patch_initial {L n : ℕ} (pl : 1 ≤ L) (big : 2*L ≤ n)
    {A : Finset ℝ²} (mass : n ≤ L*A.card) (X : ℝ² → ℝ)
    (F : ℝ² → ℝ² → Finset ℝ²)
    (ff : ∀ p q, F p q = A.filter (fun x => X p ≤ X x ∧ X x < X q))
    (axis : ∀ p ∈ A, ∀ q ∈ A, X q-X p ≤ n)
    (sep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ |X p-X q|) :
    ∃ p ∈ A, ∃ q ∈ A, X p < X q ∧ (n:ℝ) ≤ 2*L*(X q-X p) ∧
      2*(1/(4*(L:ℝ)))*(X q-X p) ≤ (F p q).card := by
  classical
  have two : 2 ≤ A.card := Nat.le_of_mul_le_mul_left
    (show L*2 ≤ L*A.card by rw [mul_comm L 2]; exact big.trans mass) pl
  have live := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨p,hp,lo⟩ := A.exists_min_image X live
  obtain ⟨q,hq,hi⟩ := A.exists_max_image X live
  have r2 : (2:ℝ) ≤ A.card := by exact_mod_cast two
  have cap := interval A X zero_lt_one sep (X p) (X q) (by linarith only [hi p hp])
    (fun x hx => ⟨lo x hx,hi x hx⟩)
  have pq : X p < X q := by linarith only [cap,r2]
  have init : F p q = A.erase q := by
    rw [ff]
    ext x
    simp only [mem_filter,mem_erase]
    constructor
    · rintro ⟨a,_,h⟩
      exact ⟨fun e => h.ne (congrArg X e),a⟩
    rintro ⟨e,a⟩
    refine ⟨a,lo x a,lt_of_le_of_ne (hi x a) ?_⟩
    intro eq
    have g := sep x a q hq e
    rw [eq,sub_self,abs_zero] at g
    exact zero_lt_one.not_ge g
  have nr : (n:ℝ) ≤ (L:ℝ)*A.card := by exact_mod_cast mass
  refine ⟨p,hp,q,hq,pq,?_,?_⟩
  · have lim : (A.card:ℝ) ≤ 2*(X q-X p) := by linarith only [cap,r2]
    linarith only [nr,mul_le_mul_of_nonneg_left lim (Nat.cast_nonneg (α:=ℝ) L)]
  rw [init,card_erase_of_mem hq,Nat.cast_sub (show 1 ≤ A.card by omega),Nat.cast_one]
  have lim := mul_le_mul_of_nonneg_left r2 (Nat.cast_nonneg (α:=ℝ) L)
  field_simp
  linarith only [nr,lim,axis p hp q hq]

end E100Slack

namespace E100Slack

/-- A positive density of copies of a bounded translation gives a long straight
patch at one of a bounded number of scales. The density constant is independent
of the requested transverse precision. -/
theorem straight_patch (H : ℕ) (ph : 1 ≤ H) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ E : ℕ, 1 ≤ E → ∃ J₀ : ℕ, 1 ≤ J₀ ∧
    ∀ᶠ n : ℕ in Filter.atTop, ∀ P : Finset ℝ², P.card=n → DistancesSeparated P →
      diam (P:Set ℝ²) < (n:ℝ)-1 → ∀ v : ℝ², v ≠ 0 → dist v 0 < H →
      ∀ S ⊆ P, n ≤ H*S.card → (∀ p ∈ S, p+v ∈ P) →
      ∃ J : ℕ, 1 ≤ J ∧ J ≤ J₀ ∧ ∃ X Y : ℝ² → ℝ,
        (∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2) ∧
        ∃ A ⊆ P, n ≤ K*J*A.card ∧ ∀ p ∈ A, ∀ q ∈ A,
          (J:ℝ)*|X p-X q| ≤ n ∧ (E:ℝ)*J*|Y p-Y q| ≤ n := by
  classical
  obtain ⟨L,pl,starts⟩ := separated_starts H ph
  refine ⟨8*L*(L+1),show 0 < 8*L*(L+1) by positivity,?_⟩
  intro E pe
  let η : ℝ := 1/(2*(E:ℝ))
  let ρ : ℝ := 1/(4*(L:ℝ))
  let C := ρ/(L:ℝ)^2
  have pη : 0 < η := by unfold η; positivity
  have pρ : 0 < ρ := by unfold ρ; positivity
  have pc : 0 < C := by unfold C; positivity
  have lim : C*(L:ℝ)^2 ≤ ρ := (div_mul_cancel₀ _ (by positivity)).le
  have pl' : (1:ℝ) ≤ L := by exact_mod_cast pl
  have pe' : (1:ℝ) ≤ E := by exact_mod_cast pe
  have pu : η ≤ 2*(L:ℝ) := by
    unfold η
    rw [div_le_iff₀ (by positivity)]
    linarith only [one_le_mul_of_one_le_of_one_le pl' pe']
  obtain ⟨k,hk⟩ := exists_nat_gt (2/(C*η^2))
  have steps : 2 ≤ (k:ℝ)*C*η^2 := by
    rw [mul_assoc]
    exact ((div_lt_iff₀ (by positivity)).mp hk).le
  obtain ⟨J₀,hj⟩ := exists_nat_gt (max 1 (2*L/(η/(2*(L:ℝ)))^k))
  have pj : 1 ≤ J₀ := by exact_mod_cast (max_lt_iff.mp hj).1.le
  have big : 2*(L:ℝ) ≤ (J₀:ℝ)*(η/(2*(L:ℝ)))^k :=
    ((div_lt_iff₀ (by positivity)).mp (max_lt_iff.mp hj).2).le
  refine ⟨J₀,pj,?_⟩
  filter_upwards [Filter.eventually_ge_atTop (2*L)] with n hn
  intro P eq sep bad v nv short S sub many hit
  subst n
  obtain ⟨X,Y,xy,A,inc,mass,gap⟩ := starts P sep bad v nv short S sub many hit
  have ap := inc.trans sub
  have span (p) (hp : p ∈ A) (q) (hq : q ∈ A) : dist p q ≤ (P.card:ℝ) :=
    (dist_le_diam_of_mem P.finite_toSet.isBounded (ap hp) (ap hq)).trans (by linarith only [bad])
  have axis (p) (hp : p ∈ A) (q) (hq : q ∈ A) : X q-X p ≤ (P.card:ℝ) := by
    refine (le_abs_self _).trans (le_trans ?_ (span q hq p hp))
    rw [←sq_le_sq₀ (abs_nonneg _) dist_nonneg,sq_abs,xy]
    exact le_add_of_nonneg_right (sq_nonneg _)
  let F := fun p q => A.filter (fun x => X p ≤ X x ∧ X x < X q)
  let s := fun p q => (Y q-Y p)/(X q-X p)
  have sf (p) (hp : p ∈ A) (q) (hq : q ∈ A) := (gap p hp q hq).2
  have slope (p) (hp : p ∈ A) (q) (hq : q ∈ A) (pq : X p < X q) : |s p q| ≤ L := by
    unfold s
    rw [abs_div,div_le_iff₀ (abs_pos.mpr (sub_pos.mpr pq).ne')]
    exact (gap q hq p hp).1
  obtain ⟨p,hp,q,hq,pq,length,dense⟩ := patch_initial pl hn mass X F
    (fun _ _ => rfl) axis sf
  obtain ⟨r,hr,t,ht,rt,long,count,thin⟩ := patch_search A X Y F (fun _ _ => rfl)
    s (fun _ _ => rfl) pc (by positivity : 0 < (L:ℝ)) pη pu pρ lim sf slope
    hp hq pq dense k steps
  have high : (P.card:ℝ) ≤ (J₀:ℝ)*(X t-X r) := by
    linarith only [length,mul_le_mul_of_nonneg_right big (sub_pos.mpr pq).le,
      mul_le_mul_of_nonneg_left long (Nat.cast_nonneg (α:=ℝ) J₀)]
  have num : X t-X r ≤ 4*L*((F r t).card:ℝ) := by
    unfold ρ at count
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)] at count
    linarith only [count]
  have wide (x) (hx : x ∈ F r t) (y) (hy : y ∈ F r t) : |X x-X y| ≤ X t-X r := by
    apply abs_le.mpr
    constructor <;> linarith only [(mem_filter.mp hx).2,(mem_filter.mp hy).2]
  have fa : F r t ⊆ A := filter_subset _ _
  obtain ⟨J,j,up,card,U,V,uv,w⟩ := patch_output pl pe (sub_pos.mpr rt) (axis r hr t ht)
    high num xy (fun a ha b hb => span a (fa ha) b (fa hb)) wide
    (fun a ha b hb => (gap a (fa ha) b (fa hb)).1) thin
  exact ⟨J,j,up,U,V,uv,F r t,fa.trans ap,by exact_mod_cast card,w⟩

end E100Slack
namespace E100Wide

lemma height_shift (X Y : ℝ² → ℝ) (xy : ∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2)
    {p q a b : ℝ²} (eq : p-a=q-b) : Y p-Y q = Y a-Y b := by
  have m : p-q=a-b := by rw [sub_eq_sub_iff_add_eq_add] at *; simpa [add_comm] using eq
  have n : p-b=(p-a)+(a-b) := by abel
  have o : q-a=(p-a)-(a-b) := by rw [eq]; abel
  have g : dist p b^2+dist q a^2=2*dist p a^2+2*dist a b^2 := by
    simp only [dist_eq_norm,n,o]
    simpa only [sq,mul_add] using
      parallelogram_law_with_norm ℝ (p-a) (a-b)
  have f : dist p q=dist a b := by rw [dist_eq_norm,m,←dist_eq_norm]
  have h : dist p a=dist q b := by rw [dist_eq_norm,eq,←dist_eq_norm]
  have e : (X p-X q-(X a-X b))^2+(Y p-Y q-(Y a-Y b))^2=0 := by
    linear_combination xy p b + xy q a - xy p a - xy q b - xy p q - xy a b -
      g - (dist p a + dist q b)*h + (dist p q+dist a b)*f
  nlinarith [sq_nonneg (X p-X q-(X a-X b))]

end E100Wide

namespace E100Parent
open scoped EuclideanGeometry RealInnerProductSpace Pointwise Classical
open Metric Finset Erdos100

lemma parent_bins {P : Finset ℝ²} (bad : diam (P:Set ℝ²) < (P.card:ℝ)-1)
    {J : ℕ} (X Y : ℝ² → ℝ)
    (xy : ∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2)
    {L : ℝ} (pl : 0 < L) (eq : J*L=(P.card:ℝ)) :
    ∃ f : ℝ² → ℕ, (∀ p ∈ P, f p ∈ range J) ∧
      (∀ p ∈ P, ∀ q ∈ P, f p=f q → |X p-X q| ≤ L) ∧
      (∀ p ∈ P, ∀ q ∈ P, |X p-X q| ≤ L → f p%2 = f q%2 → f p=f q) := by
  have np : 0 < P.card := by
    have : 0 < (P.card : ℝ) := by linarith [diam_nonneg (s := (P:Set ℝ²))]
    exact_mod_cast this
  obtain ⟨o,ho,bot⟩ := P.exists_min_image X (card_pos.mp np)
  let f := fun p => ⌊(X p-X o)/L⌋₊
  have bounds : ∀ p ∈ P, (f p:ℝ)*L ≤ X p-X o ∧ X p-X o < ((f p:ℝ)+1)*L := by
    intro p hp
    exact ⟨(le_div_iff₀ pl).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr (bot p hp)) pl.le)),
      (div_lt_iff₀ pl).mp (Nat.lt_floor_add_one _)⟩
  have step : ∀ p ∈ P, ∀ q ∈ P, X p-X q ≤ L → f p ≤ f q+1 := by
    intro p hp q hq gap
    by_contra! no
    have t : (f q:ℝ)+2 ≤ f p := by exact_mod_cast show f q+2 ≤ f p by omega
    linarith only [gap, (bounds p hp).1, (bounds q hq).2, mul_le_mul_of_nonneg_right t pl.le]
  refine ⟨f, ?_, ?_, ?_⟩
  · intro p hp
    have d := dist_le_diam_of_mem P.finite_toSet.isBounded hp ho
    have h : X p-X o ≤ dist p o := by
      nlinarith only [xy p o, sq_nonneg (Y p-Y o), dist_nonneg (x := p) (y := o)]
    rw [mem_range]
    change ⌊(X p-X o)/L⌋₊ < J
    rw [Nat.floor_lt (div_nonneg (sub_nonneg.mpr (bot p hp)) pl.le), div_lt_iff₀ pl]
    linarith
  · intro p hp q hq same
    have bp := bounds p hp
    rw [same] at bp
    obtain ⟨b₁,b₂⟩ := bp
    obtain ⟨b₃,b₄⟩ := bounds q hq
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro p hp q hq gap parity
    have a := step p hp q hq (abs_le.mp gap).2
    have b := step q hq p hp (by linarith [(abs_le.mp gap).1])
    omega
lemma parent_cover {P A : Finset ℝ²} (sub : A ⊆ P) (np : 0 < P.card)
    {G K J : ℕ} (diff : (P-P).card ≤ G*P.card) (many : P.card ≤ K*J*A.card)
    (X Y : ℝ² → ℝ) (xy : ∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2)
    {L W : ℝ} (pw : 0 ≤ W)
    (patch : ∀ p ∈ A, ∀ q ∈ A, |X p-X q| ≤ L ∧ |Y p-Y q| ≤ W)
    (f : ℝ² → ℕ) (parity : ∀ p ∈ P, ∀ q ∈ P, |X p-X q| ≤ L → f p%2 = f q%2 → f p=f q) :
    ∃ R ⊆ P, R.card ≤ 2*G*K*J ∧
      ∀ p ∈ P, ∃ i ∈ R, f p = f i ∧ |Y p-Y i| ≤ W := by
  let clear := fun I : Finset ℝ² => ∀ x ∈ I, ∀ y ∈ I, x ≠ y → f x=f y → W < |Y x-Y y|
  let C := P.powerset.filter clear
  obtain ⟨R,hr,top⟩ := C.exists_max_image Finset.card ⟨∅,by simp [C,clear]⟩
  obtain ⟨u,c⟩ := mem_filter.mp hr
  have rp := mem_powerset.mp u
  refine ⟨R,rp,?_,?_⟩
  · have size : (R ×ˢ A).card ≤ ((P-P) ×ˢ range 2).card := by
      apply card_le_card_of_injOn (fun e => (e.1-e.2, f e.1%2))
      · intro e h
        exact mem_product.mpr ⟨sub_mem_sub (rp (mem_product.mp h).1) (sub (mem_product.mp h).2),
          mem_range.mpr (Nat.mod_lt _ (by decide))⟩
      intro e he g hg v
      obtain ⟨i,a⟩ := mem_product.mp he
      obtain ⟨j,b⟩ := mem_product.mp hg
      obtain ⟨d,pc⟩ := Prod.mk.inj v
      have eq : e.1=g.1 := by
        by_contra ne
        have gap := parity _ (rp i) _ (rp j) (by
          rw [E100Wide.height_shift Y X (by intro p q; rw [xy, add_comm]) d]
          exact (patch _ a _ b).1) pc
        have large := c _ i _ j ne gap
        rw [E100Wide.height_shift X Y xy d] at large
        exact large.not_ge (patch _ a _ b).2
      exact Prod.ext eq (by exact sub_right_inj.mp (by rw [eq] at d; exact d))
    rw [card_product,card_product,card_range] at size
    apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_mul_pos_left (np.trans_le many))
    exact size.trans (calc
      (P-P).card*2 ≤ G*(K*J*A.card)*2 :=
        Nat.mul_le_mul_right 2 (diff.trans (Nat.mul_le_mul_left _ many))
      _ = _ := by ring)
  intro p hp
  by_contra! no
  have ns : p ∉ R := by
    intro pp
    simpa using (no p pp rfl).not_ge (by simpa using pw)
  have more := top (insert p R) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hp rp),by
    intro a ha b hb ne same
    rcases mem_insert.mp ha with rfl|aa <;> rcases mem_insert.mp hb with rfl|bb
    · contradiction
    · exact no b bb same
    · rw [abs_sub_comm]; exact no a aa same.symm
    · exact c _ aa _ bb ne same⟩)
  rw [card_insert_of_notMem ns] at more
  omega
lemma parent_mass (P R : Finset ℝ²) (r : ℝ² → ℝ²)
    (map : ∀ p ∈ P, r p ∈ R) (H : ℕ) {L : ℝ} (pl : 0 < L) :
    ∃ U ⊆ P, (H:ℝ)*(P.card-(U.card:ℝ)) ≤ R.card*L ∧
      ∀ p ∈ U, ∃ B ⊆ U, p ∈ B ∧ L ≤ (H:ℝ)*B.card ∧ ∀ x ∈ B, r x = r p := by
  let F := fun i => P.filter (fun p => r p=i)
  let good := fun p => L ≤ (H:ℝ)*(F (r p)).card
  let U := P.filter good
  let V := P.filter fun p => ¬ good p
  have vsub : V ⊆ P := filter_subset _ _
  refine ⟨U, filter_subset _ _, ?_, ?_⟩
  · have cards : P.card-(U.card:ℝ) = (V.card:ℝ) := by
      rw [sub_eq_iff_eq_add', ← Nat.cast_add]
      exact_mod_cast (card_filter_add_card_filter_not (s:=P) good).symm
    have maps : Set.MapsTo r (V:Set ℝ²) (R:Set ℝ²) := fun p hp => map _ (vsub hp)
    rw [cards, card_eq_sum_card_fiberwise maps, Nat.cast_sum, mul_sum]
    calc
      _ ≤ ∑ _i ∈ R, L := by
        apply sum_le_sum
        intro i _
        by_cases h : L ≤ (H:ℝ)*(F i).card
        · have z : (V.filter fun p => r p=i)=∅ := by
            apply eq_empty_of_forall_notMem
            intro p hp
            obtain ⟨hv,eq⟩ := mem_filter.mp hp
            apply (mem_filter.mp hv).2
            unfold good
            rw [eq]
            exact h
          rw [z,card_empty,Nat.cast_zero,mul_zero]
          exact pl.le
        · have small : (V.filter fun p => r p=i) ⊆ F i := by
            intro p hp
            obtain ⟨hv,eq⟩ := mem_filter.mp hp
            exact mem_filter.mpr ⟨vsub hv,eq⟩
          exact le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card small))
            (by positivity)) (le_of_not_ge h)
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  · intro p hp
    obtain ⟨pp,g⟩ := mem_filter.mp hp
    refine ⟨F (r p), ?_, mem_filter.mpr ⟨pp,rfl⟩, g, fun x hx => (mem_filter.mp hx).2⟩
    intro x hx
    obtain ⟨xp,e⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨xp, by unfold good; rw [e]; exact g⟩
lemma parent_count {G K J Z H n m q C : ℕ} {L : ℝ}
    (pg : 1 ≤ G) (pk : 1 ≤ K) (pj : 1 ≤ J) (pz : 1 ≤ Z) (big : 100*G*K*Z ≤ H)
    (pl : 0 < L) (eq : J*L=(n:ℝ)) (low : (H:ℝ)*(n-(m:ℝ)) ≤ C*L)
    (rep : C ≤ 2*G*K*J) (top : m ≤ J*q) : L ≤ (q:ℝ) + L/Z := by
  have j : 0 < (J:ℝ) := by exact_mod_cast pj
  have z : 0 < (Z:ℝ) := by exact_mod_cast pz
  have h : 0 < (H:ℝ) := by
    have hp : 0 < H := lt_of_lt_of_le (by positivity) big
    exact_mod_cast hp
  have charge : C*Z ≤ H*J := calc
    _ ≤ 2*G*K*J*Z := Nat.mul_le_mul_right _ rep
    _ = 2*G*K*Z*J := by ring
    _ ≤ H*J := Nat.mul_le_mul_right _ (le_trans (by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))))
      big)
  have ch : (C:ℝ)*Z ≤ H*J := by exact_mod_cast charge
  have b : (m:ℝ) ≤ J*(q:ℝ) := by exact_mod_cast top
  rw [← eq] at low
  rw [← sub_le_iff_le_add', le_div_iff₀ z]
  apply le_of_mul_le_mul_left _ (mul_pos h j)
  linarith only [mul_le_mul_of_nonneg_right low z.le,
    mul_le_mul_of_nonneg_right ch pl.le, mul_le_mul_of_nonneg_right b (mul_pos h z).le]

lemma good_cell {P A : Finset ℝ²} (sub : A ⊆ P) (bad : diam (P:Set ℝ²) < (P.card:ℝ)-1)
    {G K J Z H : ℕ} (pg : 1 ≤ G) (pk : 1 ≤ K) (pj : 1 ≤ J) (pz : 1 ≤ Z)
    (big : 100*G*K*Z ≤ H) (diff : (P-P).card ≤ G*P.card) (many : P.card ≤ K*J*A.card)
    (X Y : ℝ² → ℝ) (xy : ∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2)
    {L W : ℝ} (pw : 0 ≤ W) (eq : J*L=(P.card:ℝ))
    (patch : ∀ p ∈ A, ∀ q ∈ A, |X p-X q| ≤ L ∧ |Y p-Y q| ≤ W) :
    ∃ T ⊆ P, L ≤ (T.card:ℝ)+L/Z ∧ (∀ x ∈ T, ∀ y ∈ T, |X x-X y| ≤ L) ∧
      ∀ p ∈ T, ∃ B ⊆ T, p ∈ B ∧ L ≤ (H:ℝ)*B.card ∧ ∀ x ∈ B, ∀ y ∈ B, |Y x-Y y| ≤ 2*W := by
  have np : 0 < (P.card : ℝ) := by linarith [diam_nonneg (s := (P:Set ℝ²))]
  have pl : 0 < L := pos_of_mul_pos_right (eq.symm ▸ np : 0 < (J:ℝ)*L) (by positivity)
  obtain ⟨f,mf,span,parity⟩ := parent_bins bad X Y xy pl eq
  obtain ⟨R,_,rep,cover⟩ := parent_cover sub (by exact_mod_cast np) diff many X Y xy pw patch f parity
  choose! r mr fr wr using cover
  obtain ⟨U,up,low,rich⟩ := parent_mass P R r mr H pl
  let F := fun i => U.filter (fun p => f p=i)
  obtain ⟨i,_,high⟩ := (range J).exists_max_image (fun i => (F i).card)
    ⟨0,mem_range.mpr pj⟩
  have top : U.card ≤ J*(F i).card := by
    have map : Set.MapsTo f (U:Set ℝ²) (range J:Set ℕ) := fun p hp => mf _ (up hp)
    rw [card_eq_sum_card_fiberwise map]
    calc
      _ ≤ ∑ _i ∈ range J, (F i).card := sum_le_sum high
      _ = _ := by rw [sum_const,card_range,smul_eq_mul]
  have ts : F i ⊆ P := Subset.trans (filter_subset _ _) up
  refine ⟨F i,ts,parent_count pg pk pj pz big pl eq low rep top,?_,?_⟩
  · intro x hx y hy
    exact span _ (ts hx) _ (ts hy) ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
  intro p hp
  obtain ⟨pu,pi⟩ := mem_filter.mp hp
  obtain ⟨B,bu,pb,large,common⟩ := rich p pu
  refine ⟨B,?_,pb,large,?_⟩
  · intro x hx
    refine mem_filter.mpr ⟨bu hx,?_⟩
    rw [fr x (up (bu hx)),common x hx,←fr p (up pu),pi]
  intro x hx y hy
  have ax := wr x (up (bu hx))
  have ay := wr y (up (bu hy))
  rw [common x hx] at ax
  rw [common y hy] at ay
  obtain ⟨a,b⟩ := abs_le.mp ax
  obtain ⟨c,d⟩ := abs_le.mp ay
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end E100Parent
namespace E100Wide

lemma choose_scale (I : Finset ℝ²) (Y : ℝ² → ℝ) {K M : ℕ} (pk : 2 ≤ K) (sm : I.card ≤ M)
    {L : ℝ} (pl : 0 < L) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ (K^2)^(M^2) ∧
    ∀ x ∈ I, ∀ y ∈ I, (K:ℝ)*j*|Y x-Y y| ≤ L ∨ (K:ℝ)*L ≤ j*|Y x-Y y| := by
  classical
  have p : 1 ≤ K := by omega
  let q : ℕ → ℕ := fun i => (K^2)^i
  have large (i) : 1 ≤ q i := one_le_pow₀ (one_le_pow₀ p)
  by_contra! no
  let V := range (M^2+1)
  have miss (i) (hi : i ∈ V) :
      ∃ a ∈ I ×ˢ I, (q i:ℝ)*|Y a.1-Y a.2| < K*L ∧ L < (K:ℝ)*q i*|Y a.1-Y a.2| := by
    obtain ⟨x,hx,y,hy,u,v⟩ := no (q i) (large i)
      (Nat.pow_le_pow_right (one_le_pow₀ p) (Nat.le_of_lt_succ (mem_range.mp hi)))
    exact ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,v,u⟩
  choose! f sub uv using miss
  have bad (i) (hi : i ∈ V) (j) (hj : j ∈ V) (lt : i < j) (e : f i=f j) : False := by
    have l : (K:ℝ)^2*(q i:ℝ) ≤ (q j:ℝ) := by
      exact_mod_cast (show K^2*q i ≤ q j by
        dsimp only [q]; rw [mul_comm,←pow_succ]
        exact Nat.pow_le_pow_right (one_le_pow₀ p) lt)
    have a := (uv i hi).2
    rw [e] at a
    have h := mul_lt_mul_of_pos_left a (show 0 < (K:ℝ) by exact_mod_cast (show 0<K by omega))
    linarith only [h,(uv j hj).1,mul_le_mul_of_nonneg_right l (abs_nonneg (Y (f j).1-Y (f j).2))]
  have fit := card_le_card_of_injOn f (s:=V) (t:=I ×ˢ I) (fun i hi => sub i hi) (by
    intro i hi j hj e
    exact le_antisymm (not_lt.mp (fun l => bad j hj i hi l e.symm)) (not_lt.mp (fun l => bad i hi j hj l e)))
  change (range (M^2+1)).card ≤ _ at fit
  rw [card_range,card_product] at fit
  nlinarith

lemma rich_slice (T : Finset ℝ²) (X : ℝ² → ℝ) {L : ℝ} (pl : 0 < L)
    (span : ∀ x ∈ T, ∀ y ∈ T, |X x-X y| ≤ L) (j : ℕ) (pj : 1 ≤ j)
    (nt : 0 < T.card) :
    ∃ U ⊆ T, T.card ≤ j*U.card ∧ ∀ x ∈ U, ∀ y ∈ U, |X x-X y| ≤ L/j := by
  classical
  have jj : 0 < (j:ℝ) := by exact_mod_cast pj
  let h := L/(j:ℝ)
  have pos : 0 < h := by unfold h; positivity
  obtain ⟨a,ha,minx⟩ := T.exists_min_image X (card_pos.mp nt)
  let f := fun p => min (j-1) ⌊(X p-X a)/h⌋₊
  obtain ⟨U,sub,m,k,hk,same⟩ := bucket T (range j) (nonempty_range_iff.mpr (by omega)) f
    (by intro p _; rw [mem_range]; exact lt_of_le_of_lt (min_le_left _ _) (by omega))
  rw [card_range] at m
  have bounds (x) (hx : x ∈ U) : k*h ≤ X x-X a ∧ X x-X a ≤ (k+1:ℝ)*h := by
    have gx := minx x (sub hx)
    have v := same x hx
    unfold f at v
    have c := Nat.floor_le (div_nonneg (sub_nonneg.mpr gx) pos.le)
    have u := Nat.lt_floor_add_one ((X x-X a)/h)
    rcases le_total (j-1) ⌊(X x-X a)/h⌋₊ with d|d
    · rw [min_eq_left d] at v
      have l : k+1=j := by omega
      have g : (k:ℝ)+1=j := by exact_mod_cast l
      rw [g,show (j:ℝ)*h=L from mul_div_cancel₀ L jj.ne']
      exact ⟨(le_div_iff₀ pos).mp ((Nat.cast_le.mpr (v ▸ d : k ≤ _)).trans c),
        (le_abs_self _).trans (span _ (sub hx) _ ha)⟩
    rw [min_eq_right d] at v
    rw [←v]
    exact ⟨(le_div_iff₀ pos).mp c,((div_lt_iff₀ pos).mp u).le⟩
  refine ⟨U,sub,m,?_⟩
  intro x hx y hy
  exact abs_le.mpr ⟨by change -h ≤ _; linarith [bounds x hx,bounds y hy],
    by change _ ≤ h; linarith [bounds x hx,bounds y hy]⟩
end E100Wide

namespace E100Wide

lemma far_span {a x y L k : ℝ} (pk : 1 ≤ k) (pl : 0 < L)
    (eq : a^2=x^2+y^2) (pa : 0 ≤ a) (hx : |x| ≤ L) (hy : k*L ≤ |y|) :
    |y| ≤ a ∧ a ≤ |y|+L/k := by
  have h : |y| ≤ a := by nlinarith [sq_abs y,sq_nonneg x,abs_nonneg y]
  refine ⟨h,?_⟩
  rw [←sub_le_iff_le_add',le_div_iff₀ (by linarith)]
  apply le_of_mul_le_mul_left _ pl
  have le : k*L ≤ a+|y| := by linarith
  nlinarith only [eq,sq_abs y,sq_abs x,mul_le_mul_of_nonneg_right le (sub_nonneg.mpr h),
    pow_le_pow_left₀ (abs_nonneg _) hx 2]

lemma far_throw {P T : Finset ℝ²} (s : DistancesSeparated P) (sub : T ⊆ P)
    {p q : ℝ²} (hp : p ∈ P) (hq : q ∈ P) (ne : p ≠ q)
    {C k L : ℝ} (pc : 1 ≤ C) (len : dist p q ≤ C)
    (pk : 1 ≤ k) (pl : k ≤ L)
    (X Y : ℝ² → ℝ) (xy : ∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2)
    (hx : ∀ x ∈ T, |X p-X x| ≤ L)
    (hy : ∀ x ∈ T, k*L ≤ |Y p-Y x|)
    (thin : ∀ x ∈ T, ∀ y ∈ T, k*|Y x-Y y| ≤ L) :
    k*T.card ≤ 20*C*L := by
  have kp : 0 < k := by linarith
  have lp : 0 < L := by linarith
  have one (x) (a : x ∈ T) (y) (b : y ∈ T) : dist p x-dist p y ≤ 2*L/k := by
    have z := far_span pk lp (xy p x) dist_nonneg (hx _ a) (hy _ a)
    have v := far_span pk lp (xy p y) dist_nonneg (hx _ b) (hy _ b)
    have t : |Y p-Y x| ≤ |Y p-Y y|+|Y x-Y y| := by
      rw [abs_sub_comm (Y x)]
      exact abs_sub_le _ _ _
    rw [mul_div_assoc]
    linarith only [t,z,v,(le_div_iff₀' kp).mpr (thin _ a _ b)]
  have u := pin_window s sub hp hq ne (show 0 ≤ 2*L/k by positivity)
    (fun x a y b => abs_le.mpr ⟨by linarith only [one y b x a],one x a y b⟩)
  have r := mul_le_mul_of_nonneg_left u kp.le
  rw [←mul_assoc,mul_add k (2*L/k),mul_div_cancel₀ _ kp.ne',mul_one] at r
  nlinarith only [r,mul_le_mul_of_nonneg_right pl (show 0 ≤ 4*dist p q+2 from
    by linarith [dist_nonneg (x:=p) (y:=q)]),mul_le_mul_of_nonneg_right len lp.le,
    mul_le_mul_of_nonneg_right pc lp.le,lp]

lemma pair_inside {P : Finset ℝ²} {C H : ℕ}
    (acts : ∀ B ⊆ P, C ≤ B.card →
      (∀ x ∈ B, ∀ y ∈ B, dist x y ≤ (H:ℝ)*(B.card:ℝ)) →
      ∃ w : ℝ², w ≠ 0 ∧ dist w 0 < C ∧ ∃ U ⊆ B, B.card ≤ C*U.card ∧
        (∀ p ∈ U, p+w ∈ B))
    {B : Finset ℝ²} (sub : B ⊆ P) (pc : 1 ≤ C)
    {L : ℝ} (big : C ≤ (B.card:ℝ)) (lb : 2*L ≤ (H:ℝ)*B.card)
    (X Y : ℝ² → ℝ) (xy : ∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2)
    (xs : ∀ x ∈ B, ∀ y ∈ B, |X x-X y| ≤ L)
    (ys : ∀ x ∈ B, ∀ y ∈ B, |Y x-Y y| ≤ L) :
    ∃ p ∈ B, ∃ q ∈ B, p ≠ q ∧ dist p q ≤ C := by
  have b : C ≤ B.card := by exact_mod_cast big
  obtain ⟨w,nw,short,U,u,card,h⟩ := acts B sub b (by
    intro x a y d
    apply le_trans _ lb
    have g := xs x a y d
    have v := ys x a y d
    nlinarith only [xy x y,sq_abs (X x-X y),sq_abs (Y x-Y y),
      pow_le_pow_left₀ (abs_nonneg _) g 2,pow_le_pow_left₀ (abs_nonneg _) v 2,
      (abs_nonneg _).trans g,sq_nonneg L])
  obtain ⟨p,hp⟩ := card_pos.mp (Nat.pos_of_mul_pos_left ((pc.trans b).trans card))
  refine ⟨p,u hp,p+w,h _ hp,by simpa using nw,?_⟩
  rw [dist_comm,dist_eq_norm,add_sub_cancel_left,←dist_zero_right]
  exact short.le
end E100Wide

namespace E100Wide
lemma coarse_bound {P T : Finset ℝ²} (sep : DistancesSeparated P) (sub : T ⊆ P)
    {C H k : ℕ} (pc : 1 ≤ C) (ph : 1 ≤ H) (pk : 100*H*C ≤ k)
    (acts : ∀ B ⊆ P, C ≤ B.card →
      (∀ x ∈ B, ∀ y ∈ B, dist x y ≤ (2*H:ℕ)*(B.card:ℝ)) →
      ∃ w : ℝ², w ≠ 0 ∧ dist w 0 < C ∧ ∃ U ⊆ B, B.card ≤ C*U.card ∧
        (∀ p ∈ U, p+w ∈ B))
    (X Y : ℝ² → ℝ) (xy : ∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2)
    {L W : ℝ} (pl : (k:ℝ) ≤ L) (thin : k*(2*W) ≤ L) (pw : 0 ≤ W)
    (span : ∀ p ∈ T, ∀ q ∈ T, |X p-X q| ≤ L)
    (rich : ∀ p ∈ T, ∃ B ⊆ T, p ∈ B ∧ L ≤ (H:ℝ)*B.card ∧
      ∀ x ∈ B, ∀ y ∈ B, |Y x-Y y| ≤ 2*W) :
    (T.card:ℝ) ≤ (((k+10)*(4*C+2):ℕ):ℝ)*L := by
  classical
  have k1 : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k from le_trans (show 0 < 100*H*C by positivity) pk)
  have ck : (100:ℝ)*H*C ≤ k := by exact_mod_cast pk
  have c1 : (1:ℝ) ≤ C := by exact_mod_cast pc
  have h1 : (1:ℝ) ≤ H := by exact_mod_cast ph
  have l : 1 ≤ L := k1.trans pl
  have wl : 2*W ≤ L := le_trans (le_mul_of_one_le_left (by positivity) k1) thin
  have find (x) (hx : x ∈ T) : ∃ p ∈ T, ∃ q ∈ T, p ≠ q ∧ dist p q ≤ C ∧ |Y p-Y x| ≤ 2*W := by
    obtain ⟨B,bt,xb,sz,w⟩ := rich x hx
    have c : (C:ℝ) ≤ B.card := by
      apply le_of_mul_le_mul_left _ (show 0 < (H:ℝ) by positivity)
      nlinarith only [ck,pl,sz,show 0 ≤ (H:ℝ)*C by positivity]
    obtain ⟨p,hp,q,hq,ne,len⟩ := pair_inside acts (bt.trans sub) pc c
      (L:=L) (by push_cast; linarith) X Y xy (fun i hi j hj => span _ (bt hi) _ (bt hj))
      (fun i hi j hj => (w _ hi _ hj).trans wl)
    exact ⟨p,bt hp,q,bt hq,ne,len,w p hp x xb⟩
  have diamT (x) (hx : x ∈ T) (y) (hy : y ∈ T) : dist x y ≤ ((k:ℝ)+8)*L := by
    obtain ⟨p,hp,q,hq,ne,len,w⟩ := find _ hx
    obtain ⟨B,bt,by',sz,wide⟩ := rich y hy
    have h : |Y x-Y y| ≤ ((k:ℝ)+5)*L := by
      by_contra! many
      have z := far_throw sep (bt.trans sub) (sub hp) (sub hq) ne c1 len k1 pl X Y xy
        (fun i hi => span _ hp _ (bt hi)) (by
          intro i hi
          have a := abs_sub_le (Y x) (Y p) (Y y)
          rw [abs_sub_comm (Y x) (Y p)] at a
          linarith only [many,a,w,wide i hi y by',wl,l,abs_sub_le (Y p) (Y i) (Y y)])
        (fun i hi j hj => (mul_le_mul_of_nonneg_left (wide i hi j hj) (Nat.cast_nonneg k)).trans thin)
      have ct := mul_le_mul_of_nonneg_left z (Nat.cast_nonneg (α:=ℝ) H)
      have d := mul_le_mul_of_nonneg_left sz (Nat.cast_nonneg (α:=ℝ) k)
      have e := mul_le_mul_of_nonneg_left ck (by linarith : 0 ≤ L)
      linarith only [ct,d,e,show 0 < L*H*C by positivity]
    have tri : dist x y ≤ |X x-X y|+|Y x-Y y| := by
      nlinarith [xy x y,sq_abs (X x-X y),sq_abs (Y x-Y y),abs_nonneg (X x-X y),
        abs_nonneg (Y x-Y y),mul_nonneg (abs_nonneg (X x-X y)) (abs_nonneg (Y x-Y y))]
    linarith [span _ hx _ hy]
  rcases T.eq_empty_or_nonempty with em|⟨x,hx⟩
  · rw [em,card_empty,Nat.cast_zero]; positivity
  obtain ⟨p,hp,q,hq,ne,len,_⟩ := find _ hx
  have count := local_growth sep sub (sub hp) (sub hq) ne (by positivity) diamT
  apply le_trans count
  push_cast
  rw [mul_right_comm ((k:ℝ)+10) _ L]
  exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
end E100Wide

namespace E100Wide
lemma fine_block {P U I : Finset ℝ²} (sep : DistancesSeparated P) (sub : U ⊆ P)
    {C M k Z : ℕ} (pc : 1 ≤ C) (pm : 1 ≤ M) (pz : 100 ≤ Z) (pk : 2000*C*M*Z ≤ k)
    (acts : ∀ B ⊆ P, C ≤ B.card →
      (∀ x ∈ B, ∀ y ∈ B, dist x y ≤ (4*M:ℕ)*(B.card:ℝ)) →
      ∃ w : ℝ², w ≠ 0 ∧ dist w 0 < C ∧ ∃ V ⊆ B, B.card ≤ C*V.card ∧
        (∀ p ∈ V, p+w ∈ B))
    (X Y : ℝ² → ℝ) (xy : ∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2)
    {L w : ℝ} (pl : (k:ℝ) ≤ L) (thin : k*(2*w) ≤ L) (pw : 0 ≤ w)
    (span : ∀ p ∈ U, ∀ q ∈ U, |X p-X q| ≤ L)
    (rich : (100:ℝ)*Z*L ≤ 100*Z*U.card + L)
    (sm : I.card ≤ M)
    (cover : ∀ p ∈ U, ∃ i ∈ I, |Y p-Y i| ≤ w)
    (scale : ∀ x ∈ I, ∀ y ∈ I, 4*(k:ℝ)*|Y x-Y y| ≤ L ∨ 4*(k:ℝ)*L ≤ |Y x-Y y|) :
    ∃ B ⊆ U, L ≤ 2*(B.card:ℝ) ∧
      (∀ p ∈ B, ∀ q ∈ B, (Z:ℝ)*|Y p-Y q| ≤ B.card) ∧
      (∀ p ∈ B, ∀ q ∈ B, (Z:ℝ)*|X p-X q| ≤ (Z+1:ℝ)*B.card) := by
  classical
  have ck : (2000:ℝ)*C*M*Z ≤ k := by exact_mod_cast pk
  have c1 : (1:ℝ) ≤ C := by exact_mod_cast pc
  have m1 : (1:ℝ) ≤ M := by exact_mod_cast pm
  have z1 : (100:ℝ) ≤ Z := by exact_mod_cast pz
  have cm : 1 ≤ (C:ℝ)*M := one_le_mul_of_one_le_of_one_le c1 m1
  have zk : (2000:ℝ)*Z ≤ k := by nlinarith only [ck,mul_le_mul_of_nonneg_right cm (Nat.cast_nonneg Z)]
  have k1 : (1:ℝ) ≤ k := by linarith
  have lp : 0 < L := by linarith
  have wl : 2*w ≤ L := le_trans (le_mul_of_one_le_left (by positivity) k1) thin
  have dense : L ≤ 2*(U.card:ℝ) := by
    by_contra! lt
    nlinarith only [rich, mul_lt_mul_of_pos_left lt (show 0 < (Z:ℝ) by linarith),
      mul_le_mul_of_nonneg_right z1 lp.le,lp]
  choose! f fi fw using cover
  have ne : I.Nonempty := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by exact_mod_cast (show (0:ℝ) < U.card by linarith))
    exact ⟨_,fi x hx⟩
  have same (x) (hx : x ∈ U) (y) (hy : y ∈ U) (e : f x = f y) : |Y x-Y y| ≤ 2*w := by
    have h := fw x hx
    rw [e] at h
    have g := fw y hy
    rw [abs_sub_comm] at g
    linarith only [h,g,abs_sub_le (Y x) (Y (f y)) (Y y)]
  obtain ⟨A,au,ma,i,hi,a⟩ := bucket U I ne f fi
  have am : (U.card:ℝ) ≤ M*(A.card:ℝ) := by exact_mod_cast ma.trans (Nat.mul_le_mul_right _ sm)
  have ca : (C:ℝ) ≤ A.card := by
    apply le_of_mul_le_mul_left _ (show 0 < (M:ℝ) by linarith)
    nlinarith only [dense,am,ck,pl,mul_le_mul_of_nonneg_left z1 (show 0 ≤ (C:ℝ)*M by positivity),cm]
  obtain ⟨p,hp,q,hq,neq,len⟩ := pair_inside acts (au.trans sub) pc ca
    (L:=L) (by push_cast; linarith only [dense,am]) X Y xy (fun x hx y hy => span x (au hx) y (au hy))
    (fun x hx y hy => (same x (au hx) y (au hy) ((a x hx).trans (a y hy).symm)).trans wl)
  let B := U.filter (fun x => 4*(k:ℝ)*|Y (f x)-Y i| ≤ L)
  let V := U \ B
  have bu : B ⊆ U := filter_subset _ _
  have vu : V ⊆ U := sdiff_subset
  obtain ⟨T,tv,mt,j,hj,t⟩ := bucket V I ne f (fun x hx => fi x (vu hx))
  have tu := tv.trans vu
  have tv' : (V.card:ℝ) ≤ M*(T.card:ℝ) := by exact_mod_cast mt.trans (Nat.mul_le_mul_right _ sm)
  have far (x) (hx : x ∈ T) : k*L ≤ |Y p-Y x| := by
    have g := (scale _ (fi x (tu hx)) _ hi).resolve_left (fun e =>
      (mem_sdiff.mp (tv hx)).2 (mem_filter.mpr ⟨tu hx,e⟩))
    have h := fw p (au hp)
    rw [a p hp] at h
    have v := fw x (tu hx)
    rw [abs_sub_comm] at v
    have y := abs_sub_le (Y (f x)) (Y x) (Y i)
    have yy := abs_sub_le (Y x) (Y p) (Y i)
    rw [abs_sub_comm (Y x) (Y p)] at yy
    linarith only [v,y,yy,h,g,wl,le_mul_of_one_le_left lp.le k1,lp]
  have bound := far_throw sep (tu.trans sub) (sub (au hp)) (sub (au hq)) neq c1 len k1 pl X Y xy
    (fun x hx => span _ (au hp) _ (tu hx)) far
    (fun x hx y hy => (mul_le_mul_of_nonneg_left
      (same x (tu hx) y (tu hy) ((t _ hx).trans (t _ hy).symm)) (Nat.cast_nonneg k)).trans thin)
  have small : (100:ℝ)*Z*V.card ≤ L := by
    apply le_of_mul_le_mul_left _ (show 0 < (C:ℝ) by linarith)
    linarith only [bound, mul_le_mul_of_nonneg_right ck (Nat.cast_nonneg T.card),
      mul_le_mul_of_nonneg_left tv' (show 0 ≤ (C:ℝ)*Z by positivity)]
  have count : (V.card:ℝ)+B.card=U.card := by exact_mod_cast card_sdiff_add_card_eq_card bu
  have mass : (Z:ℝ)*L ≤ (Z:ℝ)*B.card+L/50 := by
    linarith only [small,rich,congrArg (fun x : ℝ => (Z:ℝ)*x) count]
  have full : L ≤ 2*(B.card:ℝ) := by
    by_contra! lt
    nlinarith only [mass,mul_lt_mul_of_pos_left lt (show 0 < (Z:ℝ) by linarith),
      mul_le_mul_of_nonneg_right z1 lp.le,lp]
  refine ⟨B,bu,full,?_,fun x hx y hy => ?_⟩
  · have close (x) (hx : x ∈ B) : (k:ℝ)*|Y x-Y i| ≤ L := by
      linarith only [(mem_filter.mp hx).2, thin,lp,
        mul_le_mul_of_nonneg_left (fw _ (bu hx)) (Nat.cast_nonneg k),
        mul_le_mul_of_nonneg_left (abs_sub_le (Y x) (Y (f x)) (Y i)) (Nat.cast_nonneg k)]
    intro x hx y hy
    have g := close y hy
    rw [abs_sub_comm] at g
    linarith only [g,close x hx,full,lp,mul_le_mul_of_nonneg_right zk (abs_nonneg (Y x-Y y)),
      mul_le_mul_of_nonneg_left (abs_sub_le (Y x) (Y i) (Y y)) (Nat.cast_nonneg k)]
  · linarith only [mass,full,lp,mul_le_mul_of_nonneg_left (span _ (bu hx) _ (bu hy)) (Nat.cast_nonneg Z)]
end E100Wide

namespace E100Wide
lemma extract {P A : Finset ℝ²} (sep : DistancesSeparated P)
    (bad : diam (P:Set ℝ²) < (P.card:ℝ)-1)
    {G K J Z H C₀ k₀ C M k R E : ℕ}
    (pg : 1 ≤ G) (pK : 1 ≤ K) (pj : 1 ≤ J) (pz : 100 ≤ Z)
    (ph : 1 ≤ H) (pc₀ : 1 ≤ C₀) (pc : 1 ≤ C) (pm : 1 ≤ M)
    (big : 100*G*K*(100*Z) ≤ H) (pk₀ : 100*H*C₀ ≤ k₀)
    (mm : (k₀+10)*(4*C₀+2)*H ≤ M) (pk : 2000*C*M*Z ≤ k) (kk : k₀ ≤ k)
    (rr : ((4*k)^2)^(M^2) ≤ R) (ee : 8*k*R ≤ E) (large : E*J ≤ P.card)
    (diff : (P-P).card ≤ G*P.card)
    (acts₀ : ∀ B ⊆ P, C₀ ≤ B.card →
      (∀ x ∈ B, ∀ y ∈ B, dist x y ≤ (2*H:ℕ)*(B.card:ℝ)) →
      ∃ w : ℝ², w ≠ 0 ∧ dist w 0 < C₀ ∧ ∃ V ⊆ B, B.card ≤ C₀*V.card ∧
        (∀ p ∈ V, p+w ∈ B))
    (acts : ∀ B ⊆ P, C ≤ B.card →
      (∀ x ∈ B, ∀ y ∈ B, dist x y ≤ (4*M:ℕ)*(B.card:ℝ)) →
      ∃ w : ℝ², w ≠ 0 ∧ dist w 0 < C ∧ ∃ V ⊆ B, B.card ≤ C*V.card ∧
        (∀ p ∈ V, p+w ∈ B))
    (X Y : ℝ² → ℝ) (xy : ∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2)
    (sub : A ⊆ P) (many : P.card ≤ K*J*A.card)
    (patch : ∀ p ∈ A, ∀ q ∈ A, (J:ℝ)*|X p-X q| ≤ P.card ∧
      (E:ℝ)*J*|Y p-Y q| ≤ P.card) :
    ∃ B ⊆ P, P.card ≤ 2*J*R*B.card ∧ k ≤ 2*B.card ∧
      (∀ p ∈ B, ∀ q ∈ B, (Z:ℝ)*|Y p-Y q| ≤ B.card) ∧
      (∀ p ∈ B, ∀ q ∈ B, (Z:ℝ)*|X p-X q| ≤ (Z+1:ℝ)*B.card) := by
  classical
  have k1 : 1 ≤ k := (show 0 < 2000*C*M*Z by positivity).trans_le pk
  have pr : 1 ≤ R := (show 0 < ((4*k)^2)^(M^2) by positivity).trans_le rr
  have pe : 1 ≤ E := (show 0 < 8*k*R by positivity).trans_le ee
  let L : ℝ := P.card/(J:ℝ)
  let W : ℝ := L/(E:ℝ)
  have zp : (1:ℝ) ≤ Z := by exact_mod_cast (show 1 ≤ Z by omega)
  have jp : (0:ℝ) < J := by positivity
  have ep : (0:ℝ) < E := by positivity
  have eq : J*L=(P.card:ℝ) := mul_div_cancel₀ _ jp.ne'
  have eL : (E:ℝ) ≤ L := (le_div_iff₀ jp).mpr (by exact_mod_cast large)
  have lp : 0 < L := ep.trans_le eL
  have pw : 0 ≤ W := by unfold W; positivity
  have we : (E:ℝ)*W = L := mul_div_cancel₀ _ ep.ne'
  have ke : 8*(k:ℝ)*R ≤ E := by exact_mod_cast ee
  have k0 : (k₀:ℝ) ≤ k := by exact_mod_cast kk
  have kr : (k:ℝ) ≤ (k:ℝ)*R := le_mul_of_one_le_right (by positivity) (by exact_mod_cast pr)
  obtain ⟨T,tp,rich,span,near⟩ := E100Parent.good_cell sub bad pg pK pj
    (show 1 ≤ 100*Z by omega) big diff many X Y xy pw eq (by
      intro x hx y hy
      obtain ⟨u,v⟩ := patch x hx y hy
      rw [←eq] at u v
      exact ⟨le_of_mul_le_mul_left u jp, (le_div_iff₀ ep).mpr
        (le_of_mul_le_mul_left (by linarith only [v]) jp)⟩)
  have bound := coarse_bound sep tp pc₀ ph pk₀ acts₀ X Y xy (L:=L) (W:=W)
    (by linarith only [eL,ke,kr,k0,show 0 ≤ (k:ℝ) by positivity])
    (by linarith only [we,pw,mul_le_mul_of_nonneg_right (show 2*(k₀:ℝ) ≤ E by linarith only [ke,kr,k0,show 0 ≤ (k:ℝ) by positivity]) pw]) pw span near
  obtain ⟨I,_,small,cover⟩ := E100Local.dense_cover Y lp pw ph bound near
  obtain ⟨j,j1,jr,sc⟩ := choose_scale I Y (show 2 ≤ 4*k by omega) (small.trans mm) lp
  have jR := jr.trans rr
  have pos : (0:ℝ) < j := by positivity
  have je : 8*(k:ℝ)*j ≤ E := by exact_mod_cast (Nat.mul_le_mul_left (8*k) jR).trans ee
  push_cast at rich
  have mass : (100:ℝ)*Z*L ≤ 100*Z*T.card+L := by
    have g := (le_div_iff₀ (show 0 < (100:ℝ)*Z by positivity)).mp (sub_le_iff_le_add'.mpr rich)
    linarith only [g]
  have nt : 0 < T.card := by
    by_contra! no
    have z : (T.card:ℝ)=0 := by exact_mod_cast Nat.eq_zero_of_le_zero no
    rw [z] at mass
    linarith only [lp,mass,mul_le_mul_of_nonneg_right zp lp.le]
  obtain ⟨U,ut,tu,xu⟩ := rich_slice T X lp span j j1 nt
  have low : (k:ℝ) ≤ L/j := (le_div_iff₀ pos).mpr (by linarith only [je,eL,lp])
  have thin : (k:ℝ)*(2*(4*W)) ≤ L/j := (le_div_iff₀ pos).mpr
    (by linarith only [we,mul_le_mul_of_nonneg_right je pw])
  have mu : (100:ℝ)*Z*(L/j) ≤ 100*Z*U.card+L/j := by
    apply le_of_mul_le_mul_right _ pos
    have tu' : (T.card:ℝ) ≤ j*(U.card:ℝ) := by exact_mod_cast tu
    rw [mul_assoc, div_mul_cancel₀ _ pos.ne',add_mul,div_mul_cancel₀ _ pos.ne']
    linarith only [mass,mul_le_mul_of_nonneg_left tu' (Nat.cast_nonneg Z)]
  obtain ⟨B,bu,full,yb,xb⟩ := fine_block sep (ut.trans tp) pc pm pz pk acts X Y xy low thin
    (by positivity) xu mu (small.trans mm) (fun x hx => cover x (ut hx)) (by
      intro x hx y hy
      have h := sc x hx y hy
      push_cast at h
      rcases h with h|h
      · exact Or.inl ((le_div_iff₀ pos).mpr (by linarith only [h]))
      · right
        apply le_of_mul_le_mul_right _ pos
        rw [mul_assoc,div_mul_cancel₀ _ pos.ne']
        linarith only [h])
  refine ⟨B,bu.trans (ut.trans tp),?_,by exact_mod_cast low.trans full,yb,xb⟩
  have b := (div_le_iff₀ pos).mp full
  have jr' : (j:ℝ) ≤ R := by exact_mod_cast jR
  have goal : (P.card:ℝ) ≤ 2*J*R*(B.card:ℝ) := by
    linarith only [eq,mul_le_mul_of_nonneg_left b jp.le,
      mul_le_mul_of_nonneg_left jr' (show 0 ≤ (J:ℝ)*B.card by positivity)]
  exact_mod_cast goal
end E100Wide

namespace E100Wide
lemma recluster (H : ℕ) (ph : 1 ≤ H) (D : ℕ) (hd : H ≤ D) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ P : Finset ℝ², DistancesSeparated P →
      diam (P:Set ℝ²) < (P.card:ℝ)-1 →
      ∀ v : ℝ², v ≠ 0 → dist v 0 < H → ∀ S ⊆ P, P.card ≤ H*S.card →
      (∀ p ∈ S, p+v ∈ P) → ∀ B ⊆ P, C ≤ B.card →
      (∀ x ∈ B, ∀ y ∈ B, dist x y ≤ (D:ℝ)*(B.card:ℝ)) →
      ∃ w : ℝ², w ≠ 0 ∧ dist w 0 < C ∧ ∃ V ⊆ B, B.card ≤ C*V.card ∧
        (∀ p ∈ V, p+w ∈ B) := by
  obtain ⟨C,pc,h⟩ := E100Local.local_vector D (ph.trans hd)
  exact ⟨C,pc,fun P s bad v nv len S sub many hit =>
    h P s bad v nv (len.trans_le (by exact_mod_cast hd)) S sub
      (many.trans (Nat.mul_le_mul_right _ hd)) hit⟩

/-- A bounded displacement cannot occur with positive density even
when the distance spectrum is sparse. -/
theorem no_translation (H : ℕ) (ph : 1 ≤ H) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ P : Finset ℝ², P.card=n → DistancesSeparated P →
      diam (P:Set ℝ²) < (n:ℝ)-1 → ∀ v : ℝ², v ≠ 0 → dist v 0 < H →
      ∀ S ⊆ P, n ≤ H*S.card → (∀ p ∈ S, p+v ∈ P) → False := by
  obtain ⟨C₁,pc₁,finish⟩ := recluster H ph (H+4) (by omega)
  obtain ⟨Z,pz,slack⟩ := E100Slack.slack_large C₁ pc₁
  obtain ⟨G,pg,fib⟩ := fiber_constants H ph
  obtain ⟨K,pK,patch⟩ := E100Slack.straight_patch H ph
  let h := 100*G*K*(100*Z)+H
  have big : 100*G*K*(100*Z) ≤ h := Nat.le_add_right _ _
  have hh : H ≤ h := Nat.le_add_left _ _
  have hh' := ph.trans hh
  obtain ⟨C₀,pc₀,coarse⟩ := recluster H ph (2*h) (by omega)
  let k₀ := 100*h*C₀
  let M := (k₀+10)*(4*C₀+2)*h+H
  have mm : (k₀+10)*(4*C₀+2)*h ≤ M := Nat.le_add_right _ _
  have mh : H ≤ M := Nat.le_add_left _ _
  have pm := ph.trans mh
  obtain ⟨C,pc,fine⟩ := recluster H ph (4*M) (by omega)
  let k := 2000*C*M*Z+k₀+2*C₁
  have pk : 2000*C*M*Z ≤ k := (Nat.le_add_right _ k₀).trans (Nat.le_add_right _ _)
  have kk : k₀ ≤ k := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have endk : 2*C₁ ≤ k := Nat.le_add_left _ _
  have pos : 1 ≤ k := by omega
  let R := ((4*k)^2)^(M^2)
  have pr : 1 ≤ R := by change 0 < ((4*k)^2)^(M^2); positivity
  let E := 8*k*R
  have pe : 1 ≤ E := by change 0 < 8*k*R; positivity
  obtain ⟨J₀,pj₀,get⟩ := patch E pe
  filter_upwards [get,slack (2*J₀*R) (show 0 < 2*J₀*R by positivity),
    Filter.eventually_ge_atTop (E*J₀)] with n g stop large
  intro P eq sep bad v nv len S sub many hit
  subst n
  obtain ⟨J,pj,jb,X,Y,xy,A,ap,ma,thin⟩ := g P rfl sep bad v nv len S sub many hit
  have diff := (fib P sep bad v nv len S sub many hit).1
  obtain ⟨B,bp,mb,kb,yb,xb⟩ := extract sep bad pg pK pj pz hh' pc₀ pc pm big
    (show 100*h*C₀ ≤ k₀ from le_rfl) mm pk kk (show ((4*k)^2)^(M^2) ≤ R from le_rfl)
    (show 8*k*R ≤ E from le_rfl) ((Nat.mul_le_mul_left E jb).trans large) diff
    (coarse P sep bad v nv len S sub many hit) (fine P sep bad v nv len S sub many hit)
    X Y xy ap ma thin
  have sm : C₁ ≤ B.card := by omega
  have diamB (x) (a : x ∈ B) (y) (b : y ∈ B) : dist x y ≤ ((H+4:ℕ):ℝ)*B.card := by
    have z : (1:ℝ) ≤ Z := by exact_mod_cast (show 1 ≤ Z by omega)
    have t : |Y x-Y y| ≤ B.card :=
      (le_mul_of_one_le_left (abs_nonneg _) z).trans (yb x a y b)
    have u : |X x-X y| ≤ 2*B.card := by
      apply le_of_mul_le_mul_left _ (show 0 < (Z:ℝ) by linarith)
      linarith only [xb x a y b,mul_le_mul_of_nonneg_right z (Nat.cast_nonneg B.card)]
    have d : dist x y ≤ |X x-X y|+|Y x-Y y| := by
      nlinarith only [xy x y,sq_abs (X x-X y),sq_abs (Y x-Y y),abs_nonneg (X x-X y),
        abs_nonneg (Y x-Y y),mul_nonneg (abs_nonneg (X x-X y)) (abs_nonneg (Y x-Y y))]
    push_cast
    linarith only [d,u,t,show 0 ≤ (B.card:ℝ) by positivity,show 0 ≤ (H:ℝ)*B.card by positivity]
  obtain ⟨w,nw,short,V,vb,dense,move⟩ :=
    finish P sep bad v nv len S sub many hit B bp sm diamB
  exact stop P rfl sep bad B bp (mb.trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 jb)))) w nw short V vb dense move X Y xy yb xb

/-- Every fixed multiple of a square-root width captures a vanishing
fraction of the points, uniformly in the strip direction. -/
theorem no_strip (t j : ℕ) (ht : 1 ≤ t) (hj : 1 ≤ j) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ P : Finset ℝ², P.card=n → DistancesSeparated P →
      diam (P : Set ℝ²) < (n : ℝ)-1 →
      ∀ S ⊆ P, n ≤ t*S.card →
      ∀ X Y : ℝ² → ℝ, (∀ p q, dist p q^2=(X p-X q)^2+(Y p-Y q)^2) →
      ∀ l W : ℝ, W^2 ≤ (j:ℝ)*n → (∀ p ∈ S, l ≤ Y p ∧ Y p ≤ l+W) → False := by
  obtain ⟨H,ph,yes⟩ := wide_motion t j ht hj
  filter_upwards [yes,no_translation H ph] with n force exclude
  intro P eq sep bad S sub sz X Y xy l W pw thin
  obtain ⟨v,nv,len,A,as',ma,hit⟩ := force P eq sep bad S sub sz X Y xy l W pw thin
  exact exclude P eq sep bad v nv len A (as'.trans sub) ma (fun p hp => sub (hit p hp))
end E100Wide


end E100Fixed

theorem OMA.solution : OMA.R_Erdos100_erdos_100_variants_strong_R4.H2 := by
  filter_upwards [Filter.eventually_ge_atTop ((100:ℕ)^4000000)] with n bound
  intro P eq s h _
  subst n
  refine E100Fixed.power_deficit 100 le_rfl P bound s ?_
  clear bound
  omega
